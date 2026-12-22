module

public import PaperLib.Combinatorics.Digraph.AntiTraceable

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grünbaum's Anti-Directed Hamiltonian Path Theorem for Tournaments

This module proves Grünbaum's classification of anti-traceable finite tournaments under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Digraph.paleyThreeIsoCycThree`: isomorphism from `paleyTournament (ZMod 3)` to
  `cycTournamentFinThree`.
- `Digraph.not_isAntiTraceable_paleyThree`: `paleyTournament (ZMod 3)` is not anti-traceable.
- `Digraph.not_isAntiTraceable_rotationalFive`: `rotationalTournament 2` is not anti-traceable.
- `Digraph.not_isAntiTraceable_paleySeven`: `paleyTournament (ZMod 7)` is not anti-traceable.
- `Digraph.isKAntiTraceable_paleySeven_four`: `paleyTournament (ZMod 7)` is `4`-anti-traceable.
- `Digraph.IsTournament.isAntiTraceable_of_eight_le`: every finite tournament of order at least `8`
  is anti-traceable.
- `Digraph.IsTournament.isAntiTraceable_iff_not_iso_grunbaum`: a nonempty finite tournament is
  anti-traceable if and only if it is isomorphic to none of `paleyTournament (ZMod 3)`,
  `rotationalTournament 2`, or `paleyTournament (ZMod 7)`.
- `Digraph.antiTraceableThreshold_two`: `antiTraceableThreshold 2 = 8`.

## References

* Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, et al., *On the
  $k$-anti-traceability Conjecture*, arXiv:2403.19312 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Exceptional Regular Tournaments of Orders `3`, `5`, and `7` -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma isSquare_zmod3_iff_val (x : ZMod 3) : IsSquare x ↔ x.val ≤ 1 := by
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> decide, ?_⟩
  fin_cases x <;> intro h <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd h (by decide)

private lemma isSquare_zmod7_iff_val (x : ZMod 7) :
    IsSquare x ↔ x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 4 := by
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> decide, ?_⟩
  fin_cases x <;> intro h
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
    exact absurd h (by decide)

/-- Canonical isomorphism from the `3`-vertex Paley tournament `paleyTournament (ZMod 3)` to
`cycTournamentFinThree`. -/
def paleyThreeIsoCycThree :
    (paleyTournament (ZMod 3)).Iso cycTournamentFinThree where
  toEquiv := (ZMod.finEquiv 3).symm.toEquiv
  map_rel_iff' := by
    intro i j; rw [cycTournamentFinThree_adj, paleyTournament_adj, isSquare_zmod3_iff_val,
      ← (ZMod.val_injective (n := 3)).ne_iff]
    fin_cases i <;> fin_cases j <;> decide

/-- The `3`-vertex Paley tournament `paleyTournament (ZMod 3)` is not anti-traceable. -/
theorem not_isAntiTraceable_paleyThree : ¬ (paleyTournament (ZMod 3)).IsAntiTraceable := by
  rw [paleyThreeIsoCycThree.isAntiTraceable_iff,
    isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  rintro ⟨P, hP, hlen⟩
  have h1 : 1 + 1 < P.length := by rw [hlen, Fintype.card_fin]; decide
  have hdeg := hP.two_le_outDegree_or_inDegree (by decide : 0 < 1) h1
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter] at hdeg
  generalize P[1]'(by omega) = v at hdeg; fin_cases v <;> revert hdeg <;> decide

/-- Computable DFS detecting alternating paths of length `k + 1` in a digraph on `Fin n`. -/
private def altDfs {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ℕ → Bool → Fin n → List (Fin n) → Bool
  | 0, _, _, _ => true
  | k + 1, b, u, rem =>
      rem.any fun v ↦ (if b then adj u v else adj v u) && altDfs adj k (!b) v (rem.erase v)

private lemma altDfs_of_alt {n : ℕ} {D : Digraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj : ∀ u v, D.Adj u v → adj u v = true) {b : Bool} {u : Fin n} {tl rem : List (Fin n)}
    (hnd : (u :: tl).Nodup) (hsub : ∀ x ∈ tl, x ∈ rem)
    (hb : D.IsAlternatingDirs b (u :: tl)) : altDfs adj tl.length b u rem = true := by
  induction tl generalizing b u rem with
  | nil => rfl
  | cons v rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd_rest⟩
    rcases List.nodup_cons.mp hnd_rest with ⟨hv_not_rest, _⟩
    have hsub' : ∀ x ∈ rest, x ∈ rem.erase v := fun x hx ↦
      (List.mem_erase_of_ne fun (h : x = v) ↦ hv_not_rest (h ▸ hx)).mpr
        (hsub x (List.mem_cons_of_mem v hx))
    have hstep : (if b then adj u v else adj v u) = true := by cases b <;> exact hadj _ _ hb.1
    simp only [List.length_cons, altDfs, List.any_eq_true]
    exact ⟨v, hsub v List.mem_cons_self, by simp [hstep, ih hnd_rest hsub' hb.2]⟩

private lemma not_isAntiTraceable_of_dfs {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin n)}
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, D.Adj u v → adj u v = true)
    (univL : List (Fin n)) (hall : ∀ x : Fin n, x ∈ univL)
    (hdfs : (univL.all fun u ↦
      !altDfs adj (n - 1) true u (univL.erase u) &&
      !altDfs adj (n - 1) false u (univL.erase u)) = true) : ¬ D.IsAntiTraceable := by
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  rintro ⟨P, ⟨_, hnd, b, hb⟩, hlen⟩; rw [Fintype.card_fin] at hlen
  rcases P with _ | ⟨u, tl⟩; · simp at hlen; omega
  rcases List.nodup_cons.mp hnd with ⟨hu, _⟩
  have hdf := altDfs_of_alt hadj hnd
    (fun x hx ↦ (List.mem_erase_of_ne fun (h : x = u) ↦ hu (h ▸ hx)).mpr (hall x)) hb
  rw [show tl.length = n - 1 by simp at hlen; omega] at hdf
  have hno := (List.all_eq_true.mp hdfs) u (hall u); cases b <;> simp [hdf] at hno

private def rotFiveFin : Digraph (Fin 5) where
  Adj i j := let d := (j.val + 5 - i.val) % 5; 1 ≤ d ∧ d ≤ 2
private def rotFiveIsoFin : (rotationalTournament' 2).Iso rotFiveFin where
  toEquiv := (ZMod.finEquiv 5).symm.toEquiv
  map_rel_iff' := by
    intro i j; change rotFiveFin.Adj ((ZMod.finEquiv 5).symm i) ((ZMod.finEquiv 5).symm j) ↔
      (rotationalTournament' 2).Adj i j
    rw [rotationalTournament_adj']; unfold rotFiveFin; fin_cases i <;> fin_cases j <;> decide

/-- The `5`-vertex rotational tournament `rotationalTournament 2` is not anti-traceable. -/
theorem not_isAntiTraceable_rotationalFive : ¬ (rotationalTournament' 2).IsAntiTraceable := by
  rw [rotFiveIsoFin.isAntiTraceable_iff]
  exact not_isAntiTraceable_of_dfs (by decide)
    (fun u v ↦ let d := (v.val + 5 - u.val) % 5; decide (1 ≤ d ∧ d ≤ 2))
    (fun _ _ h ↦ decide_eq_true h) [0, 1, 2, 3, 4] (fun x ↦ by fin_cases x <;> decide) (by decide)

private def paleySevenFin : Digraph (Fin 7) where
  Adj i j := let d := (j.val + 7 - i.val) % 7; d = 1 ∨ d = 2 ∨ d = 4
private def paleySevenIsoFin : (paleyTournament (ZMod 7)).Iso paleySevenFin where
  toEquiv := (ZMod.finEquiv 7).symm.toEquiv
  map_rel_iff' := by
    intro i j; change paleySevenFin.Adj ((ZMod.finEquiv 7).symm i) ((ZMod.finEquiv 7).symm j) ↔
      (paleyTournament (ZMod 7)).Adj i j
    rw [paleyTournament_adj, isSquare_zmod7_iff_val, ← (ZMod.val_injective (n := 7)).ne_iff]
    unfold paleySevenFin; fin_cases i <;> fin_cases j <;> decide

/-- The `7`-vertex Paley tournament `paleyTournament (ZMod 7)` is not anti-traceable. -/
theorem not_isAntiTraceable_paleySeven : ¬ (paleyTournament (ZMod 7)).IsAntiTraceable := by
  rw [paleySevenIsoFin.isAntiTraceable_iff]
  exact not_isAntiTraceable_of_dfs (by decide)
    (fun u v ↦ let d := (v.val + 7 - u.val) % 7; decide (d = 1 ∨ d = 2 ∨ d = 4))
    (fun _ _ h ↦ decide_eq_true h) [0, 1, 2, 3, 4, 5, 6]
    (fun x ↦ by fin_cases x <;> decide) (by decide)

/-- Every tournament of order `4` is anti-traceable. -/
private theorem IsTournament.isAntiTraceable_of_card_eq_four {V : Type*} [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V = 4) : D.IsAntiTraceable := by
  let f : Fin 4 ≃ V := ((Fintype.equivFin V).trans (finCongr hcard)).symm
  obtain ⟨f₁, h01⟩ : ∃ f₁ : Fin 4 ≃ V, D.Adj (f₁ 0) (f₁ 1) := by
    rcases hT.adj_or_adj (f.injective.ne (by decide : (0 : Fin 4) ≠ 1)) with h | h
    · exact ⟨f, h⟩
    · exact ⟨(Equiv.swap 0 1).trans f, by simpa using h⟩
  obtain ⟨g, hab, hcd⟩ : ∃ g : Fin 4 ≃ V, D.Adj (g 0) (g 1) ∧ D.Adj (g 2) (g 3) := by
    rcases hT.adj_or_adj (f₁.injective.ne (by decide : (2 : Fin 4) ≠ 3)) with h | h
    · exact ⟨f₁, h01, h⟩
    · exact ⟨(Equiv.swap 2 3).trans f₁,
        by simpa [Equiv.swap_apply_of_ne_of_ne] using h01, by simpa using h⟩
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath, hcard]
  have mk4 : ∀ (L : List (Fin 4)) (b0 : Bool), L.Nodup ∧ L.length = 4 →
      D.IsAlternatingDirs b0 (L.map g) → ∃ P : List V, D.IsAntiDirectedPath P ∧ P.length = 4 :=
    fun L b0 h halt ↦ ⟨L.map g, ⟨fun hn ↦ by have := congrArg List.length hn; simp [h.2] at this,
      h.1.map g.injective, b0, halt⟩, by simp [h.2]⟩
  rcases hT.adj_or_adj (g.injective.ne (by decide : (2 : Fin 4) ≠ 1)) with hcb | hbc
  · exact mk4 [0, 1, 2, 3] true (by decide) (by simp [hab, hcb, hcd])
  rcases hT.adj_or_adj (g.injective.ne (by decide : (0 : Fin 4) ≠ 3)) with had | hda
  · exact mk4 [2, 3, 0, 1] true (by decide) (by simp [hcd, had, hab])
  rcases hT.adj_or_adj (g.injective.ne (by decide : (0 : Fin 4) ≠ 2)) with hac | hca
  · rcases hT.adj_or_adj (g.injective.ne (by decide : (1 : Fin 4) ≠ 3)) with hbd | hdb
    · exact mk4 [0, 2, 1, 3] true (by decide) (by simp [hac, hbc, hbd])
    · exact mk4 [2, 0, 1, 3] false (by decide) (by simp [hac, hab, hdb])
  · rcases hT.adj_or_adj (g.injective.ne (by decide : (3 : Fin 4) ≠ 1)) with hdb | hbd
    · exact mk4 [2, 0, 3, 1] true (by decide) (by simp [hca, hda, hdb])
    · exact mk4 [0, 2, 3, 1] false (by decide) (by simp [hca, hcd, hbd])

/-- The `7`-vertex Paley tournament `paleyTournament (ZMod 7)` is `4`-anti-traceable. -/
theorem isKAntiTraceable_paleySeven_four : (paleyTournament (ZMod 7)).IsKAntiTraceable 4 := by
  have hcard7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hT : (paleyTournament (ZMod 7)).IsTournament := isTournament_paleyTournament _ (by omega)
  exact ⟨by omega, fun S hS ↦
    (hT.induce (S : Set (ZMod 7))).isAntiTraceable_of_card_eq_four ((Fintype.card_coe S).trans hS)⟩

/-! ### Section 2: Path Combinators, Odd-Path Extension, and Vertex Deletions -/

private lemma IsTournament.of_iso {A B : Type*} {D₁ : Digraph A} {D₂ : Digraph B}
    (h₁ : D₁.IsTournament) (φ : D₁.Iso D₂) : D₂.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne] at h₁ ⊢
  refine ⟨fun v h ↦ h₁.1.not_adj_self (φ.symm v) (φ.symm.map_rel_iff.mpr h), fun u v huv ↦ ?_⟩
  simpa [← φ.symm.map_rel_iff] using h₁.2 (φ.symm.injective.ne huv)

private def IsTournament.isoOfMapAdj {A B : Type*} {D₁ : Digraph A} {D₂ : Digraph B}
    (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) (e : A ≃ B)
    (hmap : ∀ i j, D₁.Adj i j → D₂.Adj (e i) (e j)) : D₁.Iso D₂ where
  toEquiv := e
  map_rel_iff' := by
    intro i j; refine ⟨fun h ↦ ?_, hmap i j⟩
    by_cases hij : i = j
    · subst hij; exact (h₂.isLoopless.not_adj_self _ h).elim
    · rcases h₁.adj_or_adj hij with h1 | h1
      · exact h1
      · exact (h₂.isOriented.not_adj_symm (hmap j i h1) h).elim

private noncomputable def IsTournament.isoOfFinInj {V : Type*} [Fintype V] {n : ℕ}
    {F : Digraph (Fin n)} {D : Digraph V} (hF : F.IsTournament) (hT : D.IsTournament)
    (hcard : Fintype.card V = n) (g : Fin n → V) (hginj : Injective g)
    (hmap : ∀ i j, F.Adj i j → D.Adj (g i) (g j)) : F.Iso D :=
  hF.isoOfMapAdj hT (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩)) hmap

private lemma isAlternatingDirs_snoc {V : Type*} {D : Digraph V} {b : Bool} {P : List V}
    {u w : V} (hne : P ≠ []) (hlast : P.getLast hne = u) (hP : D.IsAlternatingDirs b P)
    (hw : if (b ^^ decide ((P.length - 1) % 2 = 1)) then D.Adj u w else D.Adj w u) :
    D.IsAlternatingDirs b (P ++ [w]) := by
  rw [isAlternatingDirs_iff_forall_getElem] at hP ⊢
  intro i hi; rw [List.length_append, List.length_singleton] at hi
  by_cases hik : i + 1 < P.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hik]; exact hP i hik
  · have hpos := List.length_pos_iff.mpr hne
    have hi_eq : i = P.length - 1 := by omega
    subst hi_eq
    have h1 : (P ++ [w])[P.length - 1] = u := by
      rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hne, hlast]
    have h2 : (P ++ [w])[P.length - 1 + 1] = w := by simp [Nat.sub_add_cancel hpos]
    rw [h1, h2]; exact hw

private lemma isAlternatingDirs_cons_of_head {V : Type*} {D : Digraph V} {b : Bool}
    {x y : V} {P : List V} (hne : P ≠ []) (hhead : P.head hne = y)
    (hxy : if b then D.Adj x y else D.Adj y x) (hP : D.IsAlternatingDirs (!b) P) :
    D.IsAlternatingDirs b (x :: P) := by
  rcases P with _ | ⟨z, zs⟩; · exact (hne rfl).elim
  simp only [List.head_cons] at hhead; subst hhead
  exact (isAlternatingDirs_cons_cons D b x z zs).mpr ⟨hxy, hP⟩

private lemma nodup_snoc {V : Type*} {P : List V} {z : V} (hnd : P.Nodup) (hz : z ∉ P) :
    (P ++ [z]).Nodup :=
  List.nodup_append.mpr ⟨hnd, List.nodup_singleton z, fun x hx y hy hxy ↦ by
    rcases List.mem_singleton.mp hy with rfl; subst hxy; exact hz hx⟩

private lemma isAntiTraceable_of_alt_list {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 1 ≤ n) {P : List V} (hnd : P.Nodup) (hlen : P.length = n)
    (b : Bool) (halt : D.IsAlternatingDirs b P) : D.IsAntiTraceable := by
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath, hcard]
  exact ⟨P, ⟨fun h ↦ by simp [h] at hlen; omega, hnd, b, halt⟩, hlen⟩

/-- Extending an odd-length anti-directed path `P` (`P.length = 2 * r + 1`, `r ≥ 1`) by an outside
vertex `w ∉ P` in a tournament yields an anti-directed path of length `2 * r + 2`. -/
private lemma extend_odd_isAntiDirectedPath {V : Type*} {D : Digraph V} (hT : D.IsTournament)
    {P : List V} (hP : D.IsAntiDirectedPath P) {r : ℕ} (hr : 1 ≤ r) (hlen : P.length = 2 * r + 1)
    {w : V} (hw : w ∉ P) :
    ∃ Q : List V, D.IsAntiDirectedPath Q ∧ Q.length = 2 * r + 2 := by
  suffices htrue : ∀ {E : Digraph V}, E.IsTournament → E.IsAlternatingDirs true P →
      ∃ Q : List V, E.IsAntiDirectedPath Q ∧ Q.length = 2 * r + 2 by
    rcases hP.2.2 with ⟨b, hb⟩; cases b
    · obtain ⟨Q, hQ, hQlen⟩ := htrue (isTournament_reverse_iff.mpr hT)
        (by simpa [isAlternatingDirs_reverse_digraph] using hb)
      exact ⟨Q, (isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ, hQlen⟩
    · exact htrue hT hb
  intro E hTE hb; have hne : P ≠ [] := hP.ne_nil
  let v₀ := P[0]'(by omega); let vₗ := P[2 * r]'(by omega)
  have hne0w : v₀ ≠ w := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hnelw : vₗ ≠ w := fun h ↦ hw (h ▸ List.getElem_mem _)
  rcases hTE.adj_or_adj hne0w with hv0w | hwv0
  · exact ⟨w :: P, ⟨by simp, List.nodup_cons.mpr ⟨hw, hP.nodup⟩, false,
      isAlternatingDirs_cons_of_head hne (List.head_eq_getElem_zero hne) hv0w hb⟩, by simp [hlen]⟩
  rcases hTE.adj_or_adj hnelw with hvlw | hwvl
  · have hlast : P.getLast hne = vₗ := by rw [List.getLast_eq_getElem hne]; simp [vₗ, hlen]
    have hpar : (true ^^ decide ((P.length - 1) % 2 = 1)) = true := by rw [hlen]; simp
    exact ⟨P ++ [w], ⟨by simp, nodup_snoc hP.nodup hw, true,
      isAlternatingDirs_snoc hne hlast hb (by simpa [hpar] using hvlw)⟩, by simp [hlen]⟩
  have hne0l : v₀ ≠ vₗ := fun h ↦ by have := (List.Nodup.getElem_inj_iff hP.nodup).mp h; omega
  rcases hTE.adj_or_adj hne0l with h0l | hl0
  · let P' := P.take (2 * r)
    have hP'len : P'.length = 2 * r := by simp [P', hlen]
    have hP'ne : P' ≠ [] := fun h ↦ by simp [h] at hP'len; omega
    have hP_split : P = P' ++ [vₗ] := by
      have hdrop : P.drop (2 * r) = [vₗ] := List.ext_getElem (by simp [hlen]) fun i _ hi2 ↦ by
        rcases Nat.lt_one_iff.mp (by simpa using hi2) with rfl; simp [vₗ]
      rw [← List.take_append_drop (2 * r) P, hdrop]
    have hnd_eq := hP.nodup; rw [hP_split, List.nodup_append] at hnd_eq
    have hvl_not : vₗ ∉ P' := fun hm ↦ hnd_eq.2.2 vₗ hm vₗ (by simp) rfl
    have hw_not : w ∉ vₗ :: P' := by
      simp only [List.mem_cons, not_or]; exact ⟨hnelw.symm, fun hm ↦ hw (List.mem_of_mem_take hm)⟩
    exact ⟨w :: vₗ :: P', ⟨by simp,
      List.nodup_cons.mpr ⟨hw_not, List.nodup_cons.mpr ⟨hvl_not, hnd_eq.1⟩⟩, true,
      (isAlternatingDirs_cons_cons _ _ _ _ _).mpr ⟨hwvl,
        isAlternatingDirs_cons_of_head hP'ne (by rw [List.head_eq_getElem_zero]; simp [P', v₀])
          h0l (hb.take (2 * r))⟩⟩, by simp [hP'len]⟩
  · rcases hp : P with _ | ⟨y, tl⟩; · exact (hne hp).elim
    have hy : y = v₀ := by simp [v₀, hp]
    have htl_len : tl.length = 2 * r := by simp [hp] at hlen; omega
    have htl_ne : tl ≠ [] := fun h ↦ by simp [h] at htl_len; omega
    have htl_alt : E.IsAlternatingDirs false tl := by
      rcases htl : tl with _ | ⟨z, zs⟩; · exact (htl_ne htl).elim
      exact (by simpa [hp, htl] using hb : E.IsAlternatingDirs true (y :: z :: zs)).2
    have hrev_alt : E.IsAlternatingDirs true tl.reverse := by
      simpa [show decide (tl.length % 2 = 0) = true by simp [htl_len]] using htl_alt.reverse_list
    have hrev_ne : tl.reverse ≠ [] := by simp [htl_ne]
    have hrev_head : tl.reverse.head hrev_ne = vₗ := by
      rw [List.head_reverse, List.getLast_eq_getElem htl_ne]
      have h1 : (y :: tl)[2 * r]'(by simp [htl_len]) = tl[2 * r - 1]'(by omega) := by
        rcases r with _ | r'; · omega
        simp [Nat.mul_succ]
      rw [show vₗ = (y :: tl)[2 * r]'(by simp [htl_len]) by simp [vₗ, hp], h1]; congr 1; omega
    rcases List.nodup_cons.mp (hp ▸ hP.nodup : (y :: tl).Nodup) with ⟨hy_tl, htl_nd⟩
    exact ⟨w :: y :: tl.reverse, ⟨by simp,
      List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, List.mem_reverse, not_or]
        exact ⟨(hy.symm ▸ hne0w).symm, fun hm ↦ hw (hp ▸ List.mem_cons_of_mem y hm)⟩,
        List.nodup_cons.mpr ⟨by simpa using hy_tl, List.nodup_reverse.mpr htl_nd⟩⟩, true,
      (isAlternatingDirs_cons_cons _ _ _ _ _).mpr ⟨hy.symm ▸ hwv0,
        isAlternatingDirs_cons_of_head hrev_ne hrev_head (hy.symm ▸ hl0) hrev_alt⟩⟩,
      by simp [htl_len]⟩

/-- In any tournament of positive even order `2 * m + 2`, some single-vertex deletion is not
`m`-regular. -/
private lemma exists_erase_not_regular {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hT : D.IsTournament) {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 2) :
    ∃ w : V, ¬ ∀ x : (univ.erase w : Finset V),
      (D.induce (univ.erase w : Set V)).outDegree x = m := by
  classical
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hall; push Not at hall
  have hdeg_del : ∀ (w : V) (hxw : x ≠ w),
      (D.induce (univ.erase w : Set V)).outDegree ⟨x, mem_erase.mpr ⟨hxw, mem_univ x⟩⟩ +
        (if D.Adj x w then 1 else 0) = D.outDegree x := by
    intro w hxw
    let x' : (univ.erase w : Finset V) := ⟨x, mem_erase.mpr ⟨hxw, mem_univ x⟩⟩
    change (D.induce (univ.erase w : Set V)).outDegree x' +
      (if D.Adj x w then 1 else 0) = D.outDegree x
    rw [outDegree_eq_ncard, outDegree_eq_ncard]
    have himg : Subtype.val '' ((D.induce (univ.erase w : Set V)).outNeighborSet x') =
        D.outNeighborSet x \ {w} := by
      ext u; simp only [Set.mem_image, mem_outNeighborSet_iff, induce_adj,
        Set.mem_sdiff, Set.mem_singleton_iff, x']
      exact ⟨fun ⟨⟨y, hy⟩, hxy, hyu⟩ ↦ ⟨hyu ▸ hxy, hyu ▸ (mem_erase.mp hy).1⟩,
        fun ⟨hxu, huw⟩ ↦ ⟨⟨u, mem_erase.mpr ⟨huw, mem_univ u⟩⟩, hxu, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    by_cases hxw_adj : D.Adj x w
    · simp only [hxw_adj, ↓reduceIte]
      exact Set.ncard_sdiff_singleton_add_one hxw_adj (Set.toFinite _)
    · simp only [hxw_adj, ↓reduceIte, add_zero]
      rw [show D.outNeighborSet x \ {w} = D.outNeighborSet x from by
        ext u; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hxu rfl; exact hxw_adj hxu]
  have hsum := hT.outDegree_add_inDegree x; rw [hcard] at hsum
  by_cases hout : m + 1 ≤ D.outDegree x
  · by_cases hin0 : D.inDegree x = 0
    · obtain ⟨w, hxw_adj⟩ := outDegree_pos_iff.mp (by omega : 0 < D.outDegree x)
      have h2 := hdeg_del w (hT.isLoopless.ne_of_adj hxw_adj)
      rw [hall w _] at h2; simp only [hxw_adj, ↓reduceIte] at h2; omega
    · obtain ⟨w, hwx_adj⟩ := inDegree_pos_iff.mp (Nat.pos_of_ne_zero hin0)
      have h2 := hdeg_del w (hT.isLoopless.ne_of_adj hwx_adj).symm; rw [hall w _] at h2
      simp only [hT.isOriented.not_adj_symm hwx_adj, ↓reduceIte, add_zero] at h2; omega
  · by_cases hout0 : D.outDegree x = 0
    · obtain ⟨w, hwx_adj⟩ := inDegree_pos_iff.mp (by omega : 0 < D.inDegree x)
      have h2 := hdeg_del w (hT.isLoopless.ne_of_adj hwx_adj).symm
      rw [hall w _, hout0] at h2; omega
    · obtain ⟨w, hxw_adj⟩ := outDegree_pos_iff.mp (Nat.pos_of_ne_zero hout0)
      have h2 := hdeg_del w (hT.isLoopless.ne_of_adj hxw_adj); rw [hall w _] at h2
      simp only [hxw_adj, ↓reduceIte] at h2; omega

private instance instDecidableRelRotFiveFinAdj : DecidableRel rotFiveFin.Adj :=
  fun i j ↦ by unfold rotFiveFin; infer_instance
private instance instDecidableRelPaleySevenFinAdj : DecidableRel paleySevenFin.Adj :=
  fun i j ↦ by unfold paleySevenFin; infer_instance
private lemma outDegree_rotationalFive (v : ZMod 5) : (rotationalTournament' 2).outDegree v = 2 :=
    by
  rw [← rotFiveIsoFin.outDegree_eq v, outDegree_eq_card_filter]
  generalize rotFiveIsoFin v = u; fin_cases u <;> decide
private lemma outDegree_paleySeven (v : ZMod 7) : (paleyTournament (ZMod 7)).outDegree v = 3 := by
  rw [← paleySevenIsoFin.outDegree_eq v, outDegree_eq_card_filter]
  generalize paleySevenIsoFin v = u; fin_cases u <;> decide

private lemma card_coe_erase_univ {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card (univ.erase w : Set V) = Fintype.card V - 1 := by
  change Fintype.card (univ.erase w : Finset V) = Fintype.card V - 1
  rw [Fintype.card_coe, card_erase_of_mem (mem_univ w), card_univ]
private lemma exists_path_erase {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (w : V) (hAT : (D.induce (univ.erase w : Set V)).IsAntiTraceable) :
    ∃ P : List V, D.IsAntiDirectedPath P ∧ P.length = Fintype.card V - 1 ∧ w ∉ P := by
  obtain ⟨Q, hQ, hQlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp hAT
  refine ⟨Q.map Subtype.val, hQ.induce_map, by rw [List.length_map, hQlen, card_coe_erase_univ], ?_⟩
  intro hm; obtain ⟨⟨x, hx⟩, _, hxw⟩ := List.mem_map.mp hm; exact (mem_erase.mp hx).1 hxw

/-- Linear `true`-alternating orientation on `Fin s`. -/
private def IsAltFin {V : Type*} (D : Digraph V) {s : ℕ} (v : Fin s → V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < s),
    if i % 2 = 0 then D.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)
    else D.Adj (v ⟨i + 1, hi⟩) (v ⟨i, by omega⟩)

private lemma exists_even_alt_fin_of_erase {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {m : ℕ} (hcard : Fintype.card V = 2 * m + 1) (w : V)
    (hAT : (D.induce (univ.erase w : Set V)).IsAntiTraceable) :
    ∃ v : Fin (2 * m) → V, Injective v ∧ (∀ i, v i ≠ w) ∧ IsAltFin D v := by
  obtain ⟨P, hP, hlen, hw⟩ := exists_path_erase w hAT
  have hlen' : P.length = 2 * m := by omega
  obtain ⟨Q, hQnd, hQb, hQlen, hQw⟩ :
      ∃ Q : List V, Q.Nodup ∧ D.IsAlternatingDirs true Q ∧ Q.length = 2 * m ∧ w ∉ Q := by
    rcases hP.2.2 with ⟨b, hb⟩
    cases b
    · exact ⟨P.reverse, List.nodup_reverse.mpr hP.nodup,
        by simpa [show decide (P.length % 2 = 0) = true by simp [hlen']] using hb.reverse_list,
        by simp [hlen'], by simpa using hw⟩
    · exact ⟨P, hP.nodup, hb, hlen', hw⟩
  let v : Fin (2 * m) → V := fun i ↦ Q[i.val]'(by omega)
  refine ⟨v, fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hQnd).mp hij),
    fun i h ↦ hQw (h ▸ List.getElem_mem _), fun i hi ↦ ?_⟩
  have h := (isAlternatingDirs_iff_forall_getElem.mp hQb) i (by omega)
  cases Nat.mod_two_eq_zero_or_one i with
  | inl hp => simpa [v, hp] using h
  | inr hp => simpa [v, hp] using h

private lemma injective_snoc {V : Type*} {k : ℕ} {v : Fin k → V} {w : V}
    (hinj : Injective v) (hvw : ∀ i, v i ≠ w) : Injective (Fin.snoc v w) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · rfl
  · exact (hvw j' (by simpa using hij.symm)).elim
  · exact (hvw i' (by simpa using hij)).elim
  · exact congrArg Fin.castSucc (hinj (by simpa using hij))

private lemma isAntiTraceable_of_perm_list {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 1 ≤ n) {base : Fin n → V} (hbase : Injective base)
    {idxs : List (Fin n)} (hnd : idxs.Nodup) (hlen : idxs.length = n) {dir : Bool}
    (halt : D.IsAlternatingDirs dir (idxs.map base)) : D.IsAntiTraceable :=
  isAntiTraceable_of_alt_list hcard hn (hnd.map hbase) (by simp [hlen]) dir halt

/-! ### Section 3: Small-Order Classifications (`n ≤ 7`) -/

private lemma IsTournament.isAntiTraceable_of_card_le_two {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V ≤ 2) : D.IsAntiTraceable := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  rcases eq_or_ne (Fintype.card V) 1 with h1 | hne1
  · obtain ⟨x⟩ := ‹Nonempty V›; exact ⟨[x], isAntiDirectedPath_singleton D x, by simp [h1]⟩
  · have h2 : Fintype.card V = 2 := by omega
    let f : Fin 2 ≃ V := ((Fintype.equivFin V).trans (finCongr h2)).symm
    have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
    rcases hT.adj_or_adj h01 with h | h
    · exact ⟨[f 0, f 1], ⟨by simp, by simp [h01], true, by simp [h]⟩, by simp [h2]⟩
    · exact ⟨[f 0, f 1], ⟨by simp, by simp [h01], false, by simp [h]⟩, by simp [h2]⟩

private lemma IsTournament.isAntiTraceable_or_iso_paleyThree {V : Type*} [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V = 3) :
    D.IsAntiTraceable ∨ Nonempty (D.Iso (paleyTournament (ZMod 3))) := by
  let f : Fin 3 ≃ V := ((Fintype.equivFin V).trans (finCongr hcard)).symm
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have mk3 : ∀ (x y z : V) (b : Bool), x ≠ y → x ≠ z → y ≠ z →
      D.IsAlternatingDirs b [x, y, z] → D.IsAntiTraceable := fun x y z b hxy hxz hyz halt ↦
    isAntiTraceable_of_alt_list hcard (by decide) (by simp [hxy, hxz, hyz]) rfl b halt
  have mkIso : ∀ (x y z : V), x ≠ y → x ≠ z → y ≠ z →
      D.Adj x y → D.Adj y z → D.Adj z x → Nonempty (D.Iso (paleyTournament (ZMod 3))) := by
    intro x y z hxy hxz hyz h1 h2 h3
    let g : Fin 3 → V := ![x, y, z]
    have hginj : Injective g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [g] at hij
      all_goals first | rfl | exact absurd hij hxy | exact absurd hij hxy.symm |
        exact absurd hij hxz | exact absurd hij hxz.symm |
        exact absurd hij hyz | exact absurd hij hyz.symm
    let φ := ((isTournament_paleyTournament (ZMod 3) (by decide)).of_iso
      paleyThreeIsoCycThree).isoOfFinInj hT hcard g hginj fun i j hij ↦ by
      rw [cycTournamentFinThree_adj] at hij; fin_cases i <;> fin_cases j <;> simp_all [g]
    exact ⟨φ.symm.trans paleyThreeIsoCycThree.symm⟩
  rcases hT.adj_or_adj h01 with a01 | a10 <;>
    rcases hT.adj_or_adj h12 with a12 | a21 <;> rcases hT.adj_or_adj h02 with a02 | a20
  · left; exact mk3 (f 1) (f 0) (f 2) false h01.symm h12 h02 (by simp [a01, a02])
  · right; exact mkIso (f 0) (f 1) (f 2) h01 h02 h12 a01 a12 a20
  · left; exact mk3 (f 0) (f 1) (f 2) true h01 h02 h12 (by simp [a01, a21])
  · left; exact mk3 (f 0) (f 1) (f 2) true h01 h02 h12 (by simp [a01, a21])
  · left; exact mk3 (f 0) (f 1) (f 2) false h01 h02 h12 (by simp [a10, a12])
  · left; exact mk3 (f 0) (f 1) (f 2) false h01 h02 h12 (by simp [a10, a12])
  · right; exact mkIso (f 0) (f 2) (f 1) h02 h01 h12.symm a02 a21 a10
  · left; exact mk3 (f 1) (f 2) (f 0) false h12 h01.symm h02.symm (by simp [a21, a20])

private lemma IsTournament.isAntiTraceable_or_iso_rotationalFive {V : Type*} [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V = 5) :
    D.IsAntiTraceable ∨ Nonempty (D.Iso (rotationalTournament' 2)) := by
  classical
  obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hAT4 : (D.induce (univ.erase w : Set V)).IsAntiTraceable :=
    (hT.induce _).isAntiTraceable_of_card_eq_four (by rw [card_coe_erase_univ, hcard])
  obtain ⟨v, hinj, hvw, halt⟩ := exists_even_alt_fin_of_erase (m := 2) hcard w hAT4
  obtain ⟨h01, h21, h23⟩ : D.Adj (v 0) (v 1) ∧ D.Adj (v 2) (v 1) ∧ D.Adj (v 2) (v 3) :=
    ⟨by simpa using halt 0 (by decide), by simpa using halt 1 (by decide),
     by simpa using halt 2 (by decide)⟩
  have hne_v : ∀ {i j : Fin 4}, i ≠ j → v i ≠ v j := fun hij h ↦ hij (hinj h)
  let b5 : Fin 5 → V := Fin.snoc v w
  have hb_inj : Injective b5 := injective_snoc hinj hvw
  obtain ⟨e0, e1, e2, e3, e4⟩ : b5 0 = v 0 ∧ b5 1 = v 1 ∧ b5 2 = v 2 ∧ b5 3 = v 3 ∧ b5 4 = w :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have mk5 : ∀ (idxs : List (Fin 5)) (dir : Bool) (_ : idxs.Nodup ∧ idxs.length = 5 := by decide)
      (h' : D.IsAlternatingDirs dir (idxs.map b5)),
      D.IsAntiTraceable ∨ Nonempty (D.Iso (rotationalTournament' 2)) :=
    fun idxs dir h h' ↦ .inl (isAntiTraceable_of_perm_list hcard (by decide) hb_inj h.1 h.2 h')
  rcases hT.adj_or_adj (hvw 0) with h0w | hw0
  · exact mk5 [4, 0, 1, 2, 3] false (h' := by simp [e0, e1, e2, e3, e4, h0w, h01, h21, h23])
  rcases hT.adj_or_adj (hvw 3) with h3w | hw3; swap
  · exact mk5 [0, 1, 2, 3, 4] true (h' := by simp [e0, e1, e2, e3, e4, h01, h21, h23, hw3])
  rcases hT.adj_or_adj (hvw 1) with h1w | hw1; swap
  · exact mk5 [0, 4, 1, 2, 3] false (h' := by simp [e0, e1, e2, e3, e4, hw0, hw1, h21, h23])
  rcases hT.adj_or_adj (hvw 2) with h2w | hw2
  · exact mk5 [0, 1, 2, 4, 3] true (h' := by simp [e0, e1, e2, e3, e4, h01, h21, h2w, h3w])
  rcases hT.adj_or_adj (hne_v (by decide : (0 : Fin 4) ≠ 2)) with h02 | h20
  · rcases hT.adj_or_adj (hne_v (by decide : (1 : Fin 4) ≠ 3)) with h13 | h31
    · rcases hT.adj_or_adj (hne_v (by decide : (0 : Fin 4) ≠ 3)) with h03 | h30
      · exact mk5 [1, 3, 0, 2, 4] true (h' := by simp [e0, e1, e2, e3, e4, h13, h03, h02, hw2])
      · right
        let g : Fin 5 → V := b5 ∘ ![0, 2, 1, 3, 4]
        have hginj : Injective g := hb_inj.comp
          (fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide)
        let φ := ((isTournament_rotationalTournament' 2).of_iso rotFiveIsoFin).isoOfFinInj
          hT hcard g hginj fun i j hij ↦ by
            unfold rotFiveFin at hij; fin_cases i <;> fin_cases j <;> simp_all [g]
        exact ⟨φ.symm.trans rotFiveIsoFin.symm⟩
    · rcases hT.adj_or_adj (hne_v (by decide : (0 : Fin 4) ≠ 3)) with h03 | h30
      · exact mk5 [2, 0, 1, 3, 4] false (h' := by simp [e0, e1, e2, e3, e4, h02, h01, h31, h3w])
      · exact mk5 [1, 3, 0, 4, 2] false (h' := by simp [e0, e1, e2, e3, e4, h31, h30, hw0, hw2])
  · rcases hT.adj_or_adj (hne_v (by decide : (1 : Fin 4) ≠ 3)) with h13 | h31
    · exact mk5 [0, 2, 3, 1, 4] false (h' := by simp [e0, e1, e2, e3, e4, h20, h23, h13, h1w])
    · exact mk5 [0, 2, 1, 3, 4] false (h' := by simp [e0, e1, e2, e3, e4, h20, h21, h31, h3w])

private lemma IsTournament.isAntiTraceable_of_odd_erase {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hT : D.IsTournament) (r : ℕ) (hr : 1 ≤ r) (hcard : Fintype.card V = 2 * r + 2)
    (w : V) (hAT : (D.induce (univ.erase w : Set V)).IsAntiTraceable) : D.IsAntiTraceable := by
  obtain ⟨P, hP, hPlen, hw⟩ := exists_path_erase w hAT
  obtain ⟨Q, hQ, hQlen⟩ := extend_odd_isAntiDirectedPath hT hP hr (by omega) hw
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath, hcard]
  exact ⟨Q, hQ, hQlen⟩

private lemma IsTournament.isAntiTraceable_of_card_eq_six {V : Type*} [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V = 6) : D.IsAntiTraceable := by
  classical
  obtain ⟨w, hnot_reg⟩ := exists_erase_not_regular hT (m := 2) (by decide) hcard
  have h5 : Fintype.card (univ.erase w : Set V) = 5 := by rw [card_coe_erase_univ, hcard]
  rcases (hT.induce (univ.erase w : Set V)).isAntiTraceable_or_iso_rotationalFive h5 with
    hAT5 | hIso
  · exact hT.isAntiTraceable_of_odd_erase 2 (by decide) hcard w hAT5
  · obtain ⟨φ⟩ := hIso
    exact (hnot_reg fun x ↦ by rw [← φ.outDegree_eq x]; exact outDegree_rotationalFive (φ x)).elim

/-! ### Section 4: Segments, Order `7`, and Inductive Step (`n ≥ 8`) -/

private lemma list_head_append_left {V : Type*} {P Q : List V} (hne : P ≠ []) :
    (P ++ Q).head (by simp [hne]) = P.head hne := by
  rcases P with _ | ⟨x, xs⟩; · exact (hne rfl).elim
  rfl

/-- Contiguous ascending and descending segments of `v : Fin s → V`. -/
private def segAsc {V : Type*} {s : ℕ} (v : Fin s → V) (a len : ℕ) (h : a + len ≤ s) : List V :=
  List.ofFn fun i : Fin len ↦ v ⟨a + i.val, by omega⟩
private def segDesc {V : Type*} {s : ℕ} (v : Fin s → V) (a len : ℕ) (h : a + len ≤ s) : List V :=
  (segAsc v a len h).reverse

private lemma segAsc_length {V : Type*} {s : ℕ} (v : Fin s → V) (a len : ℕ) (h : a + len ≤ s) :
    (segAsc v a len h).length = len := List.length_ofFn
private lemma segDesc_length {V : Type*} {s : ℕ} (v : Fin s → V) (a len : ℕ) (h : a + len ≤ s) :
    (segDesc v a len h).length = len := by simp [segDesc, segAsc_length]

private lemma segAsc_ne_nil {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) : segAsc v a len h ≠ [] := fun hn ↦ by
  have := congrArg List.length hn; rw [segAsc_length, List.length_nil] at this; omega
private lemma segDesc_ne_nil {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) : segDesc v a len h ≠ [] := fun hn ↦ by
  have := congrArg List.length hn; rw [segDesc_length, List.length_nil] at this; omega

private lemma segAsc_nodup {V : Type*} {s : ℕ} {v : Fin s → V} (hv : Injective v) (a len : ℕ)
    (h : a + len ≤ s) : (segAsc v a len h).Nodup :=
  List.nodup_ofFn.mpr fun _ _ hij ↦ Fin.ext <| by
    have := congrArg Fin.val (hv hij); dsimp only at this; omega
private lemma segDesc_nodup {V : Type*} {s : ℕ} {v : Fin s → V} (hv : Injective v) (a len : ℕ)
    (h : a + len ≤ s) : (segDesc v a len h).Nodup :=
  List.nodup_reverse.mpr (segAsc_nodup hv a len h)

private lemma mem_segAsc_iff {V : Type*} {s : ℕ} {v : Fin s → V} (hv : Injective v) {a len : ℕ}
    (h : a + len ≤ s) (k : Fin s) : v k ∈ segAsc v a len h ↔ a ≤ k.val ∧ k.val < a + len := by
  simp only [segAsc, List.mem_ofFn]
  exact ⟨fun ⟨_, hi⟩ ↦ by have := congrArg Fin.val (hv hi); dsimp only at this; omega,
    fun ⟨_, _⟩ ↦ ⟨⟨k.val - a, by omega⟩, congrArg v (Fin.ext (by dsimp only; omega))⟩⟩
private lemma mem_segDesc_iff {V : Type*} {s : ℕ} {v : Fin s → V} (hv : Injective v) {a len : ℕ}
    (h : a + len ≤ s) (k : Fin s) : v k ∈ segDesc v a len h ↔ a ≤ k.val ∧ k.val < a + len := by
  rw [segDesc, List.mem_reverse, mem_segAsc_iff hv]

private lemma not_mem_segAsc_of_ne {V : Type*} {s : ℕ} {v : Fin s → V} {w : V}
    (hvw : ∀ i, v i ≠ w) {a len : ℕ} (h : a + len ≤ s) : w ∉ segAsc v a len h := by
  simp only [segAsc, List.mem_ofFn, not_exists]; exact fun i ↦ hvw _
private lemma not_mem_segDesc_of_ne {V : Type*} {s : ℕ} {v : Fin s → V} {w : V}
    (hvw : ∀ i, v i ≠ w) {a len : ℕ} (h : a + len ≤ s) : w ∉ segDesc v a len h := by
  rw [segDesc, List.mem_reverse]; exact not_mem_segAsc_of_ne hvw h

private lemma segAsc_head {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) : (segAsc v a len h).head (segAsc_ne_nil v h hp) = v ⟨a, by omega⟩ := by
  rw [List.head_eq_getElem_zero]; simp [segAsc]
private lemma segAsc_getLast {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) :
    (segAsc v a len h).getLast (segAsc_ne_nil v h hp) = v ⟨a + len - 1, by omega⟩ := by
  rw [List.getLast_eq_getElem]; simp only [segAsc, List.length_ofFn, List.getElem_ofFn]
  exact congrArg v (Fin.ext (by dsimp only; omega))
private lemma segDesc_head {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) :
    (segDesc v a len h).head (segDesc_ne_nil v h hp) = v ⟨a + len - 1, by omega⟩ := by
  simp [segDesc, List.head_reverse, segAsc_getLast v h hp]
private lemma segDesc_getLast {V : Type*} {s : ℕ} (v : Fin s → V) {a len : ℕ} (h : a + len ≤ s)
    (hp : 1 ≤ len) : (segDesc v a len h).getLast (segDesc_ne_nil v h hp) = v ⟨a, by omega⟩ := by
  simp [segDesc, List.getLast_reverse, segAsc_head v h hp]

private lemma segAsc_alt {V : Type*} {D : Digraph V} {s : ℕ} {v : Fin s → V}
    (halt : IsAltFin D v) (a len : ℕ) (h : a + len ≤ s) :
    D.IsAlternatingDirs (decide (a % 2 = 0)) (segAsc v a len h) := by
  rw [isAlternatingDirs_iff_forall_getElem]
  intro i hi
  simp only [segAsc, List.length_ofFn, List.getElem_ofFn] at hi ⊢
  have hc := halt (a + i) (by omega)
  have hpar : (decide (a % 2 = 0) ^^ decide (i % 2 = 1)) = decide ((a + i) % 2 = 0) := by
    cases Nat.mod_two_eq_zero_or_one a <;> cases Nat.mod_two_eq_zero_or_one i <;>
      simp_all [Nat.add_mod]
  rw [hpar]
  by_cases hp : (a + i) % 2 = 0 <;> simpa [hp, show a + i + 1 = a + (i + 1) by omega] using hc

private lemma segDesc_alt_eq {V : Type*} {D : Digraph V} {s : ℕ} {v : Fin s → V}
    (halt : IsAltFin D v) {a len : ℕ} (h : a + len ≤ s) (hpos : 1 ≤ len) {b : Bool}
    (hb : decide ((a + len - 1) % 2 = 0) = b) : D.IsAlternatingDirs b (segDesc v a len h) := by
  subst hb
  have hrev := (segAsc_alt halt a len h).reverse_list
  rw [segAsc_length] at hrev
  have hpar : (decide (a % 2 = 0) ^^ decide (len % 2 = 0)) = decide ((a + len - 1) % 2 = 0) := by
    cases Nat.mod_two_eq_zero_or_one a <;> cases Nat.mod_two_eq_zero_or_one len <;>
      simp_all [show (a + len - 1) % 2 = (a + len + 1) % 2 by omega, Nat.add_mod]
  simpa [segDesc, hpar] using hrev

/-- Build an anti-directed Hamiltonian path from index prefix `pre`, middle segment `seg`, and
index suffix `suf` (`none ↦ w`, `some k ↦ v k`). -/
private lemma isAntiTraceable_of_parts {V : Type*} [Fintype V] {D : Digraph V} {s : ℕ}
    (hcard : Fintype.card V = s + 1) {v : Fin s → V} {w : V}
    (hinj : Injective v) (hvw : ∀ i, v i ≠ w) {pre suf : List (Option (Fin s))} {seg : List V}
    (hseg_nd : seg.Nodup) (hseg_mem : ∀ k : Fin s, v k ∈ seg → some k ∉ pre ∧ some k ∉ suf)
    (hseg_w : w ∉ seg) (hpre_suf_nd : (pre ++ suf).Nodup)
    (hlen : pre.length + seg.length + suf.length = s + 1) (dir : Bool)
    (halt : D.IsAlternatingDirs dir
      (pre.map (Option.elim' w v) ++ seg ++ suf.map (Option.elim' w v))) :
    D.IsAntiTraceable := by
  let f : Option (Fin s) → V := Option.elim' w v
  have hf : Injective f := fun a b hab ↦ by
    cases a <;> cases b
    · rfl
    · exact (hvw _ hab.symm).elim
    · exact (hvw _ hab).elim
    · exact congrArg some (hinj hab)
  have hnot_seg : ∀ x ∈ pre ++ suf, f x ∉ seg := fun x hx hm ↦ by
    cases x with
    | none => exact hseg_w hm
    | some k => rcases List.mem_append.mp hx with h | h
                · exact (hseg_mem k hm).1 h
                · exact (hseg_mem k hm).2 h
  have hps_nd : (pre.map f).Nodup ∧ (suf.map f).Nodup ∧
      ∀ x ∈ pre.map f, ∀ y ∈ suf.map f, x ≠ y := by
    have h := hpre_suf_nd.map hf; rw [List.map_append, List.nodup_append] at h; exact h
  have hnd : (pre.map f ++ seg ++ suf.map f).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hps_nd.1, hseg_nd, fun x hx y hy hxy ↦ ?_⟩, hps_nd.2.1,
      fun x hx y hy hxy ↦ ?_⟩
    · rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact hnot_seg a (List.mem_append_left _ ha) (hxy ▸ hy)
    · rcases List.mem_append.mp hx with hx1 | hx2
      · exact hps_nd.2.2 x hx1 y hy hxy
      · rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact hnot_seg b (List.mem_append_right _ hb) (hxy ▸ hx2)
  exact isAntiTraceable_of_alt_list hcard (by omega) hnd (by simp; omega) dir halt

private lemma isAntiTraceable_of_segDesc {V : Type*} [Fintype V] {D : Digraph V} {s : ℕ}
    (hcard : Fintype.card V = s + 1) {v : Fin s → V} {w : V}
    (hinj : Injective v) (hvw : ∀ i, v i ≠ w) {pre suf : List (Option (Fin s))}
    (a len : ℕ) (h : a + len ≤ s) (hpre_suf_nd : (pre ++ suf).Nodup)
    (hdisj : ∀ k : Fin s, a ≤ k.val → k.val < a + len → some k ∉ pre ∧ some k ∉ suf)
    (hlen : pre.length + len + suf.length = s + 1) (dir : Bool)
    (halt : D.IsAlternatingDirs dir
      (pre.map (Option.elim' w v) ++ segDesc v a len h ++ suf.map (Option.elim' w v))) :
    D.IsAntiTraceable :=
  isAntiTraceable_of_parts hcard hinj hvw (segDesc_nodup hinj a len h)
    (fun k hk ↦ let hk' := (mem_segDesc_iff hinj h k).mp hk; hdisj k hk'.1 hk'.2)
    (not_mem_segDesc_of_ne hvw h) hpre_suf_nd (by simpa [segDesc_length] using hlen) dir halt

private lemma isAntiTraceable_of_adj_zero_w {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1) {v : Fin (2 * m) → V} {w : V}
    (hinj : Injective v) (hvw : ∀ i, v i ≠ w) (halt : IsAltFin D v)
    (h0w : D.Adj (v ⟨0, by omega⟩) w) : D.IsAntiTraceable :=
  isAntiTraceable_of_alt_list hcard (by omega)
    (List.nodup_cons.mpr ⟨not_mem_segAsc_of_ne hvw (a := 0) (len := 2 * m) (by omega),
      segAsc_nodup hinj 0 (2 * m) (by omega)⟩)
    (by rw [List.length_cons, segAsc_length]) false
    (isAlternatingDirs_cons_of_head (segAsc_ne_nil v (a := 0) (len := 2 * m) (by omega) (by omega))
      (segAsc_head v (a := 0) (len := 2 * m) (by omega) (by omega)) h0w
      (by simpa using segAsc_alt halt 0 (2 * m) (by omega)))

private lemma isAntiTraceable_of_adj_w_last {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m + 1) {v : Fin (2 * m) → V} {w : V}
    (hinj : Injective v) (hvw : ∀ i, v i ≠ w) (halt : IsAltFin D v)
    (hwl : D.Adj w (v ⟨2 * m - 1, by omega⟩)) : D.IsAntiTraceable :=
  isAntiTraceable_of_alt_list hcard (by omega)
    (nodup_snoc (segAsc_nodup hinj 0 (2 * m) (by omega)) (not_mem_segAsc_of_ne hvw _))
    (by rw [List.length_append, segAsc_length, List.length_singleton]) true
    (isAlternatingDirs_snoc (segAsc_ne_nil v (a := 0) (len := 2 * m) (by omega) (by omega))
      (segAsc_getLast v (a := 0) (len := 2 * m) (by omega) (by omega))
      (by simpa using segAsc_alt halt 0 (2 * m) (by omega))
      (by simpa [segAsc_length, show (2 * m - 1) % 2 = 1 by omega] using hwl))

/-- Cyclic alternating orientation on `ZMod (2 * m)`. -/
private def IsCycAlt {V : Type*} (D : Digraph V) {m : ℕ} (v : ZMod (2 * m) → V) : Prop :=
  ∀ i : ZMod (2 * m),
    if i.val % 2 = 0 then D.Adj (v i) (v (i + 1)) else D.Adj (v (i + 1)) (v i)

private lemma zmod_val_mod_two_nat {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((k : ℕ) : ZMod (2 * m)).val % 2 = k % 2 := by
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hm)⟩
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]
private lemma zmod_val_mod_two_add {m : ℕ} (hm : 1 ≤ m) (x y : ZMod (2 * m)) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hm)⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]
private lemma zmod_val_mod_two_sub {m : ℕ} (hm : 1 ≤ m) (x y : ZMod (2 * m)) :
    (x - y).val % 2 = (x.val + y.val) % 2 := by
  have hneg : (-y).val % 2 = y.val % 2 := by
    have h := zmod_val_mod_two_add hm y (-y); rw [add_neg_cancel, ZMod.val_zero] at h; omega
  rw [sub_eq_add_neg, zmod_val_mod_two_add hm, Nat.add_mod, hneg, ← Nat.add_mod]

private def cycToFin {V : Type*} {m : ℕ} (v : ZMod (2 * m) → V) : Fin (2 * m) → V :=
  fun i ↦ v (i.val : ZMod (2 * m))
private lemma cycToFin_inj {V : Type*} {m : ℕ} {v : ZMod (2 * m) → V}
    (hv : Injective v) : Injective (cycToFin v) := fun a b hab ↦ Fin.ext <| by
  have : NeZero (2 * m) := ⟨by have := a.isLt; omega⟩
  have h := congrArg ZMod.val (hv hab)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact h
private lemma IsCycAlt.isAltFin {V : Type*} {D : Digraph V} {m : ℕ}
    {v : ZMod (2 * m) → V} (hc : IsCycAlt D v) : IsAltFin D (cycToFin v) := fun i hi ↦ by
  simpa [cycToFin, zmod_val_mod_two_nat (by omega : 1 ≤ m), Nat.cast_add, Nat.cast_one] using
    hc (i : ZMod (2 * m))
private lemma IsCycAlt.adj_zero_last {V : Type*} {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    {v : ZMod (2 * m) → V} (hc : IsCycAlt D v) :
    D.Adj (cycToFin v ⟨0, by omega⟩) (cycToFin v ⟨2 * m - 1, by omega⟩) := by
  have h := hc ((2 * m - 1 : ℕ) : ZMod (2 * m))
  have hodd : ((2 * m - 1 : ℕ) : ZMod (2 * m)).val % 2 = 1 := by
    rw [zmod_val_mod_two_nat hm]; omega
  have h0 : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + 1 = 0 := by
    have : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + ((1 : ℕ) : ZMod (2 * m)) =
        (((2 * m - 1) + 1 : ℕ) : ZMod (2 * m)) := (Nat.cast_add _ _).symm
    rw [show (2 * m - 1) + 1 = 2 * m by omega, ZMod.natCast_self] at this; simpa using this
  rw [hodd, h0] at h; simpa [cycToFin] using h
private lemma IsCycAlt.shift_even {V : Type*} {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    {v : ZMod (2 * m) → V} (hc : IsCycAlt D v) (j : ℕ) :
    IsCycAlt D (fun i ↦ v (i + ((2 * j : ℕ) : ZMod (2 * m)))) := fun i ↦ by
  have hp : (i + ((2 * j : ℕ) : ZMod (2 * m))).val % 2 = i.val % 2 := by
    rw [zmod_val_mod_two_add hm, Nat.add_mod, zmod_val_mod_two_nat hm]; omega
  have h := hc (i + ((2 * j : ℕ) : ZMod (2 * m))); rw [hp] at h; simpa [add_right_comm] using h
private lemma IsCycAlt.reflect {V : Type*} {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    {v : ZMod (2 * m) → V} (hc : IsCycAlt D v) :
    IsCycAlt D (fun i ↦ v ((2 : ZMod (2 * m)) - i)) := fun i ↦ by
  have h1v : (1 : ZMod (2 * m)).val % 2 = 1 := by simpa using zmod_val_mod_two_nat hm 1
  have hp : ((1 : ZMod (2 * m)) - i).val % 2 = (1 + i.val) % 2 := by
    rw [zmod_val_mod_two_sub hm, Nat.add_mod, h1v]; omega
  have h := hc ((1 : ZMod (2 * m)) - i)
  rw [show (1 : ZMod (2 * m)) - i + 1 = 2 - i by ring, hp] at h
  simp only [show (2 : ZMod (2 * m)) - (i + 1) = 1 - i by ring]
  by_cases hi : i.val % 2 = 0
  · simpa [hi, show (1 + i.val) % 2 = 1 by omega] using h
  · simpa [hi, show (1 + i.val) % 2 = 0 by omega] using h

private def finToCyc {V : Type*} {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m) → V) : ZMod (2 * m) → V :=
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hm)⟩
  fun x ↦ v ⟨x.val, ZMod.val_lt x⟩
private lemma finToCyc_spec {V : Type*} {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (2 * m) → V} {w : V} (hv : Injective v) (hvw : ∀ i, v i ≠ w) (halt : IsAltFin D v)
    (hclose : D.Adj (v ⟨0, by omega⟩) (v ⟨2 * m - 1, by omega⟩)) :
    Injective (finToCyc hm v) ∧ (∀ x, finToCyc hm v x ≠ w) ∧ IsCycAlt D (finToCyc hm v) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  refine ⟨fun a b h ↦ (ZMod.val_injective (2 * m)) (congrArg Fin.val (hv h)),
    fun _ ↦ hvw _, fun i ↦ ?_⟩
  have h1val : (1 : ZMod (2 * m)).val = 1 := by
    simpa using (ZMod.val_natCast_of_lt (a := 1) (n := 2 * m) (by omega))
  by_cases hil : i.val + 1 = 2 * m
  · have h0 : (i + 1).val = 0 := by rw [ZMod.val_add, h1val, hil, Nat.mod_self]
    rw [ite_eq_right_iff.mpr (by omega)]; simpa [finToCyc, h0, show i.val = 2 * m - 1 by omega]
  · have hlt : i.val + 1 < 2 * m := by have := ZMod.val_lt i; omega
    have hval : (i + 1).val = i.val + 1 := by rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    simpa [finToCyc, hval] using halt i.val hlt

/-- Shared Case-1 reduction for all `m ≥ 3` (`2 * m + 1 ≥ 7`). -/
private lemma IsTournament.reduce_even_case1 {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 3 ≤ m) (hT : D.IsTournament) (hcard : Fintype.card V = 2 * m + 1)
    (v : ZMod (2 * m) → V) (w : V) (hinj : Injective v) (hvw : ∀ x, v x ≠ w)
    (hcyc : IsCycAlt D v) :
    D.IsAntiTraceable ∨
      ∃ u : ZMod (2 * m) → V, Injective u ∧ (∀ x, u x ≠ w) ∧ IsCycAlt D u ∧
        (∀ i : ZMod (2 * m), i.val % 2 = 0 → D.Adj w (u i)) ∧
        (∀ i : ZMod (2 * m), i.val % 2 = 1 → D.Adj (u i) w) ∧
        (∀ j : ℕ, D.Adj (u ((2 * j : ℕ) : ZMod (2 * m))) (u ((2 * j + 2 : ℕ) : ZMod (2 * m))) ∧
          D.Adj (u ((2 * j + 3 : ℕ) : ZMod (2 * m))) (u ((2 * j + 1 : ℕ) : ZMod (2 * m)))) := by
  have hm1 : 1 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have hweven : (∀ i : ZMod (2 * m), i.val % 2 = 0 → D.Adj w (v i)) ∨ D.IsAntiTraceable := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨i₀, hev0, hnot_w⟩, hnotAT⟩ := hnot
    have h0w : D.Adj (v i₀) w := (hT.adj_or_adj (hvw i₀)).resolve_right hnot_w
    let j := i₀.val / 2
    have hj : ((2 * j : ℕ) : ZMod (2 * m)) = i₀ := by
      rw [show 2 * j = i₀.val by omega, ZMod.natCast_zmod_val]
    exact hnotAT (isAntiTraceable_of_adj_zero_w hm1 hcard
      (cycToFin_inj fun a b h ↦ add_right_cancel (hinj h)) (fun _ ↦ hvw _)
      (hcyc.shift_even hm1 j).isAltFin (by simpa [cycToFin, hj] using h0w))
  rcases hweven with hwev | hAT; swap; · exact .inl hAT
  have hwodd : (∀ i : ZMod (2 * m), i.val % 2 = 1 → D.Adj (v i) w) ∨ D.IsAntiTraceable := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨i₀, hodd0, hnot_w⟩, hnotAT⟩ := hnot
    have hw0 : D.Adj w (v i₀) := (hT.adj_or_adj (hvw i₀).symm).resolve_right hnot_w
    let j := (i₀.val + 1) / 2
    have hj : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + ((2 * j : ℕ) : ZMod (2 * m)) = i₀ := by
      rw [← Nat.cast_add, show (2 * m - 1) + 2 * j = 2 * m + i₀.val by omega,
        Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
    exact hnotAT (isAntiTraceable_of_adj_w_last hm1 hcard
      (cycToFin_inj fun a b h ↦ add_right_cancel (hinj h)) (fun _ ↦ hvw _)
      (hcyc.shift_even hm1 j).isAltFin (by dsimp only [cycToFin]; rwa [hj]))
  rcases hwodd with hwod | hAT; swap; · exact .inl hAT
  obtain ⟨u, hu_inj, hu_vw, hu_cyc, hu_ev, hu_od, hu02⟩ :
      ∃ u : ZMod (2 * m) → V, Injective u ∧ (∀ x, u x ≠ w) ∧ IsCycAlt D u ∧
        (∀ i : ZMod (2 * m), i.val % 2 = 0 → D.Adj w (u i)) ∧
        (∀ i : ZMod (2 * m), i.val % 2 = 1 → D.Adj (u i) w) ∧ D.Adj (u 0) (u 2) := by
    have hne02 : v 0 ≠ v 2 := fun h ↦ by
      have := congrArg ZMod.val (hinj h)
      rw [ZMod.val_zero, show (2 : ZMod (2 * m)).val = 2 by
        simpa using (ZMod.val_natCast_of_lt (a := 2) (n := 2 * m) (by omega))] at this
      omega
    rcases hT.adj_or_adj hne02 with h02 | h20
    · exact ⟨v, hinj, hvw, hcyc, hwev, hwod, h02⟩
    · refine ⟨fun i ↦ v (2 - i), fun a b h ↦ sub_right_inj.mp (hinj h), fun _ ↦ hvw _,
        hcyc.reflect hm1, ?_, ?_, by simpa using h20⟩ <;>
      (intro i hi; have h2v : (2 : ZMod (2 * m)).val % 2 = 0 := by
        simpa using zmod_val_mod_two_nat hm1 2)
      · exact hwev _ (by rw [zmod_val_mod_two_sub hm1]; omega)
      · exact hwod _ (by rw [zmod_val_mod_two_sub hm1]; omega)
  have hstep : ∀ (g : ZMod (2 * m) → V), Injective g → (∀ x, g x ≠ w) → IsCycAlt D g →
      (∀ i : ZMod (2 * m), i.val % 2 = 0 → D.Adj w (g i)) →
      (∀ i : ZMod (2 * m), i.val % 2 = 1 → D.Adj (g i) w) →
      D.Adj (g 0) (g 2) → D.IsAntiTraceable ∨ (D.Adj (g 3) (g 1) ∧ D.Adj (g 2) (g 4)) := by
    intro g hg_inj hg_vw hg_cyc hg_ev hg_od hg02
    let gF := cycToFin g
    have hgF_inj : Injective gF := cycToFin_inj hg_inj
    have hgF_vw : ∀ i, gF i ≠ w := fun i ↦ hg_vw _
    have hgF_alt : IsAltFin D gF := hg_cyc.isAltFin
    have hne : ∀ {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m), a ≠ b →
        gF ⟨a, ha⟩ ≠ gF ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val (hgF_inj h))
    have hw2 : D.Adj w (gF ⟨2, by omega⟩) := by
      simpa [gF, cycToFin] using hg_ev 2 (by simpa using zmod_val_mod_two_nat hm1 2)
    have h3w : D.Adj (gF ⟨3, by omega⟩) w := by
      simpa [gF, cycToFin] using hg_od 3 (by simpa using zmod_val_mod_two_nat hm1 3)
    have hg02F : D.Adj (gF ⟨0, by omega⟩) (gF ⟨2, by omega⟩) := by simpa [gF, cycToFin] using hg02
    rcases hT.adj_or_adj (hne (by omega : 1 < 2 * m) (by omega : 3 < 2 * m) (by omega)) with
        hg13 | hg31
    · left
      let seg := segDesc gF 3 (2 * m - 3) (by omega)
      have htail_alt : D.IsAlternatingDirs false (seg ++ [gF ⟨1, by omega⟩]) :=
        isAlternatingDirs_snoc (segDesc_ne_nil gF _ (by omega)) (segDesc_getLast gF _ (by omega))
          (segDesc_alt_eq hgF_alt (by omega) (by omega) (decide_eq_false (by omega)))
          (by simp [seg, segDesc_length, show (2 * m - 3 - 1) % 2 = 0 by omega, hg13])
      refine isAntiTraceable_of_segDesc hcard hgF_inj hgF_vw 3 (2 * m - 3) (by omega)
        (pre := [none, some ⟨2, by omega⟩, some ⟨0, by omega⟩]) (suf := [some ⟨1, by omega⟩])
        (by
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, reduceCtorEq, or_self, not_false_eq_true, Option.some.injEq,
            Fin.ext_iff, not_or, List.nodup_nil, and_true, true_and]
          omega)
        (fun k _ _ ↦ by
          simp only [List.mem_cons, reduceCtorEq, Option.some.injEq, Fin.ext_iff, List.not_mem_nil,
            or_false, false_or, not_or]
          omega)
        (by simp; omega) true ?_
      simp only [List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
        List.cons_append, List.nil_append, isAlternatingDirs_cons_cons,
        Bool.not_true, Bool.not_false, ↓reduceIte]
      exact ⟨hw2, hg02F, isAlternatingDirs_cons_of_head (by simp)
        (by rw [list_head_append_left (segDesc_ne_nil gF _ (by omega)),
          segDesc_head gF _ (by omega)])
        (by simpa [show 3 + (2 * m - 3) - 1 = 2 * m - 1 by omega] using
          hg_cyc.adj_zero_last hm1) htail_alt⟩
    · rcases hT.adj_or_adj (hne (by omega : 4 < 2 * m) (by omega : 2 < 2 * m) (by omega)) with
          hg42 | hg24
      · left
        let seg := segDesc gF 4 (2 * m - 4) (by omega)
        have htail_alt : D.IsAlternatingDirs false (seg ++ [gF ⟨2, by omega⟩]) :=
          isAlternatingDirs_snoc (segDesc_ne_nil gF _ (by omega)) (segDesc_getLast gF _ (by omega))
            (segDesc_alt_eq hgF_alt (by omega) (by omega) (decide_eq_false (by omega)))
            (by simp [seg, segDesc_length, show (2 * m - 4 - 1) % 2 = 1 by omega, hg42])
        refine isAntiTraceable_of_segDesc hcard hgF_inj hgF_vw 4 (2 * m - 4) (by omega)
          (pre := [none, some ⟨3, by omega⟩, some ⟨1, by omega⟩, some ⟨0, by omega⟩])
          (suf := [some ⟨2, by omega⟩])
          (by
            simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, reduceCtorEq, or_self, not_false_eq_true,
              Option.some.injEq, Fin.ext_iff, not_or, List.nodup_nil, and_true, true_and]
            omega)
          (fun k _ _ ↦ by
            simp only [List.mem_cons, reduceCtorEq, Option.some.injEq, Fin.ext_iff,
              List.not_mem_nil, or_false, false_or, not_or]
            omega)
          (by simp; omega) false ?_
        simp only [List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
          List.cons_append, List.nil_append, isAlternatingDirs_cons_cons,
          Bool.not_true, Bool.not_false, ↓reduceIte]
        exact ⟨h3w, hg31, by simpa using hgF_alt 0 (by omega),
          isAlternatingDirs_cons_of_head (by simp)
            (by rw [list_head_append_left (segDesc_ne_nil gF _ (by omega)),
              segDesc_head gF _ (by omega)])
            (by simpa [show 4 + (2 * m - 4) - 1 = 2 * m - 1 by omega] using
              hg_cyc.adj_zero_last hm1) htail_alt⟩
      · exact .inr ⟨by simpa [gF, cycToFin] using hg31, by simpa [gF, cycToFin] using hg24⟩
  by_cases hAT : D.IsAntiTraceable
  · exact .inl hAT
  · right
    have hshift : ∀ j : ℕ, D.Adj (u ((2 * j : ℕ) : ZMod (2 * m)))
        (u ((2 * j + 2 : ℕ) : ZMod (2 * m))) →
        D.Adj (u ((2 * j + 3 : ℕ) : ZMod (2 * m))) (u ((2 * j + 1 : ℕ) : ZMod (2 * m))) ∧
        D.Adj (u ((2 * (j + 1) : ℕ) : ZMod (2 * m)))
          (u ((2 * (j + 1) + 2 : ℕ) : ZMod (2 * m))) := by
      intro j hj
      let g : ZMod (2 * m) → V := fun x ↦ u (x + ((2 * j : ℕ) : ZMod (2 * m)))
      have hge : ∀ i : ZMod (2 * m), i.val % 2 = 0 → D.Adj w (g i) := fun i hi ↦ by
        apply hu_ev; rw [zmod_val_mod_two_add hm1, Nat.add_mod, zmod_val_mod_two_nat hm1]; omega
      have hgo : ∀ i : ZMod (2 * m), i.val % 2 = 1 → D.Adj (g i) w := fun i hi ↦ by
        apply hu_od; rw [zmod_val_mod_two_add hm1, Nat.add_mod, zmod_val_mod_two_nat hm1]; omega
      rcases hstep g (fun a b h ↦ add_right_cancel (hu_inj h)) (fun _ ↦ hu_vw _)
          (hu_cyc.shift_even hm1 j) hge hgo (by simpa [g, Nat.cast_add, add_comm] using hj) with
        h | ⟨h31, h24⟩
      · exact (hAT h).elim
      · exact ⟨by convert h31 using 2 <;> push_cast <;> ring,
          by convert h24 using 2 <;> push_cast <;> ring⟩
    have hrec : ∀ j : ℕ, D.Adj (u ((2 * j : ℕ) : ZMod (2 * m)))
        (u ((2 * j + 2 : ℕ) : ZMod (2 * m))) := fun j ↦ by
      induction j with
      | zero => simpa using hu02
      | succ j ih => exact (hshift j ih).2
    exact ⟨u, hu_inj, hu_vw, hu_cyc, hu_ev, hu_od, fun j ↦ ⟨hrec j, (hshift j (hrec j)).1⟩⟩

/-- Case 1 for `m ≥ 4` (`2 * m + 1 ≥ 9`): always anti-traceable. -/
private lemma IsTournament.solve_even_case1 {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 4 ≤ m) (hT : D.IsTournament) (hcard : Fintype.card V = 2 * m + 1)
    (v : ZMod (2 * m) → V) (w : V) (hinj : Injective v) (hvw : ∀ x, v x ≠ w)
    (hcyc : IsCycAlt D v) : D.IsAntiTraceable := by
  have hm1 : 1 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  rcases hT.reduce_even_case1 (by omega) hcard v w hinj hvw hcyc with
    hAT | ⟨u, hu_inj, hu_vw, hu_cyc, _, hu_od, hall⟩
  · exact hAT
  let uF := cycToFin u
  have huF_inj : Injective uF := cycToFin_inj hu_inj
  have huF_vw : ∀ i, uF i ≠ w := fun i ↦ hu_vw _
  have huF_alt : IsAltFin D uF := hu_cyc.isAltFin
  have hne : ∀ {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m), a ≠ b →
      uF ⟨a, ha⟩ ≠ uF ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val (huF_inj h))
  obtain ⟨h24, h31, h53⟩ : D.Adj (uF ⟨2, by omega⟩) (uF ⟨4, by omega⟩) ∧
      D.Adj (uF ⟨3, by omega⟩) (uF ⟨1, by omega⟩) ∧ D.Adj (uF ⟨5, by omega⟩) (uF ⟨3, by omega⟩) :=
    ⟨by simpa [uF, cycToFin] using (hall 1).1, by simpa [uF, cycToFin] using (hall 0).2,
     by simpa [uF, cycToFin] using (hall 1).2⟩
  have hodF : ∀ (k : ℕ) (hk : k < 2 * m), k % 2 = 1 → D.Adj (uF ⟨k, hk⟩) w := fun k _ hk1 ↦ by
    simpa [uF, cycToFin] using hu_od k (by rw [zmod_val_mod_two_nat hm1]; exact hk1)
  have h1_last : D.Adj (uF ⟨1, by omega⟩) (uF ⟨2 * m - 1, by omega⟩) := by
    have h := (hall (m - 1)).2
    have h1 : ((2 * (m - 1) + 3 : ℕ) : ZMod (2 * m)) = 1 := by
      rw [show 2 * (m - 1) + 3 = 2 * m + 1 by omega, Nat.cast_add, ZMod.natCast_self]; simp
    rw [h1, show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at h; simpa [uF, cycToFin] using h
  have hlast_3 : D.Adj (uF ⟨2 * m - 1, by omega⟩) (uF ⟨2 * m - 3, by omega⟩) := by
    have h := (hall (m - 2)).2
    rw [show 2 * (m - 2) + 3 = 2 * m - 1 by omega, show 2 * (m - 2) + 1 = 2 * m - 3 by omega] at h
    simpa [uF, cycToFin] using h
  have hlast2_0 : D.Adj (uF ⟨2 * m - 2, by omega⟩) (uF ⟨0, by omega⟩) := by
    have h := (hall (m - 1)).1
    rw [show ((2 * (m - 1) + 2 : ℕ) : ZMod (2 * m)) = 0 by
      rw [show 2 * (m - 1) + 2 = 2 * m by omega, ZMod.natCast_self],
      show 2 * (m - 1) = 2 * m - 2 by omega] at h; simpa [uF, cycToFin] using h
  rcases hT.adj_or_adj (hne (by omega : 0 < 2 * m) (by omega : 4 < 2 * m) (by omega)) with
      hu04 | hu40
  · refine isAntiTraceable_of_segDesc hcard huF_inj huF_vw 6 (2 * m - 6) (by omega)
      (pre := [some ⟨0, by omega⟩, some ⟨4, by omega⟩, some ⟨2, by omega⟩, some ⟨3, by omega⟩,
        some ⟨5, by omega⟩, none, some ⟨1, by omega⟩]) (suf := [])
      (by
        simp only [List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_or, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        repeat' (first | exact True.intro | omega | refine ⟨?_, ?_⟩))
      (fun k _ _ ↦ by
        simp only [List.mem_cons, Option.some.injEq, Fin.ext_iff, reduceCtorEq, List.not_mem_nil,
          or_false, false_or, not_or, not_false_eq_true, and_true]
        omega)
      (by simp; omega) true ?_
    simp only [List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
      List.cons_append, List.nil_append, List.append_nil, isAlternatingDirs_cons_cons,
      Bool.not_true, Bool.not_false, ↓reduceIte]
    exact ⟨hu04, h24, by simpa using huF_alt 2 (by omega), h53, hodF 5 _ (by omega),
      hodF 1 _ (by omega), isAlternatingDirs_cons_of_head (segDesc_ne_nil uF _ (by omega))
        (segDesc_head uF _ (by omega))
        (by simpa [show 6 + (2 * m - 6) - 1 = 2 * m - 1 by omega] using h1_last)
        (segDesc_alt_eq huF_alt (by omega) (by omega) (decide_eq_false (by omega)))⟩
  · let seg := segDesc uF 4 (2 * m - 6) (by omega)
    have hseg1_alt : D.IsAlternatingDirs false (seg ++ [uF ⟨0, by omega⟩]) :=
      isAlternatingDirs_snoc (segDesc_ne_nil uF _ (by omega)) (segDesc_getLast uF _ (by omega))
        (segDesc_alt_eq huF_alt (by omega) (by omega) (decide_eq_false (by omega)))
        (by simpa [seg, segDesc_length, show (2 * m - 6 - 1) % 2 = 1 by omega] using hu40)
    have hseg2_alt :
        D.IsAlternatingDirs false ((seg ++ [uF ⟨0, by omega⟩]) ++ [uF ⟨2 * m - 2, by omega⟩]) :=
      isAlternatingDirs_snoc (by simp) (List.getLast_append_singleton seg) hseg1_alt
        (by simpa [seg, segDesc_length, show (2 * m - 6) % 2 = 0 by omega] using hlast2_0)
    refine isAntiTraceable_of_segDesc hcard huF_inj huF_vw 4 (2 * m - 6) (by omega)
      (pre := [some ⟨2, by omega⟩, some ⟨1, by omega⟩, some ⟨3, by omega⟩, none,
        some ⟨2 * m - 1, by omega⟩])
      (suf := [some ⟨0, by omega⟩, some ⟨2 * m - 2, by omega⟩])
      (by
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_or,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        repeat' (first | exact True.intro | omega | refine ⟨?_, ?_⟩))
      (fun k _ _ ↦ by
        simp only [List.mem_cons, Option.some.injEq, Fin.ext_iff, reduceCtorEq, List.not_mem_nil,
          or_false, false_or, not_or]
        omega)
      (by simp; omega) true ?_
    simp only [List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
      List.cons_append, List.nil_append, isAlternatingDirs_cons_cons,
      Bool.not_true, Bool.not_false, ↓reduceIte]
    exact ⟨by simpa using huF_alt 1 (by omega), h31, hodF 3 _ (by omega),
      hodF (2 * m - 1) _ (by omega), isAlternatingDirs_cons_of_head (by simp)
        (by rw [list_head_append_left (segDesc_ne_nil uF _ (by omega)),
          segDesc_head uF _ (by omega)])
        (by simpa [show 4 + (2 * m - 6) - 1 = 2 * m - 3 by omega] using hlast_3)
        (by simpa [List.append_assoc] using hseg2_alt)⟩

/-- Case 1 for `m = 3` (`n = 7`): anti-traceable or isomorphic to `paleyTournament (ZMod 7)`. -/
private lemma IsTournament.solve_seven_case1 {V : Type*} [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hcard : Fintype.card V = 7)
    (v : ZMod (2 * 3) → V) (w : V) (hinj : Injective v) (hvw : ∀ x, v x ≠ w) (hcyc : IsCycAlt D v) :
    D.IsAntiTraceable ∨ Nonempty (D.Iso (paleyTournament (ZMod 7))) := by
  rcases hT.reduce_even_case1 (m := 3) (by decide) hcard v w hinj hvw hcyc with
    hAT | ⟨u, hu_inj, hu_vw, hu_cyc, hu_ev, hu_od, hall⟩
  · exact .inl hAT
  let uF := cycToFin u
  have huF_inj : Injective uF := cycToFin_inj hu_inj
  have huF_alt : IsAltFin D uF := hu_cyc.isAltFin
  have hne_u : ∀ {i j : Fin 6}, i ≠ j → uF i ≠ uF j := fun hij h ↦ hij (huF_inj h)
  let c7 : Fin 7 → V := Fin.snoc uF w
  have hc_inj : Injective c7 := injective_snoc huF_inj (fun _ ↦ hu_vw _)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ : c7 0 = uF 0 ∧ c7 1 = uF 1 ∧ c7 2 = uF 2 ∧ c7 3 = uF 3 ∧
      c7 4 = uF 4 ∧ c7 5 = uF 5 ∧ c7 6 = w := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have mk7 : ∀ (idxs : List (Fin 7)) (dir : Bool), idxs.Nodup ∧ idxs.length = 7 →
      D.IsAlternatingDirs dir (idxs.map c7) →
      D.IsAntiTraceable ∨ Nonempty (D.Iso (paleyTournament (ZMod 7))) :=
    fun idxs dir h h' ↦ .inl (isAntiTraceable_of_perm_list hcard (by decide) hc_inj h.1 h.2 h')
  obtain ⟨u01, u21, u23, u43, u45, u05⟩ :
      D.Adj (uF 0) (uF 1) ∧ D.Adj (uF 2) (uF 1) ∧ D.Adj (uF 2) (uF 3) ∧
      D.Adj (uF 4) (uF 3) ∧ D.Adj (uF 4) (uF 5) ∧ D.Adj (uF 0) (uF 5) :=
    ⟨by simpa using huF_alt 0 (by decide), by simpa using huF_alt 1 (by decide),
     by simpa using huF_alt 2 (by decide), by simpa using huF_alt 3 (by decide),
     by simpa using huF_alt 4 (by decide), hu_cyc.adj_zero_last (by decide)⟩
  obtain ⟨uw0, uw2, uw4, u1w, u3w, u5w⟩ :
      D.Adj w (uF 0) ∧ D.Adj w (uF 2) ∧ D.Adj w (uF 4) ∧
      D.Adj (uF 1) w ∧ D.Adj (uF 3) w ∧ D.Adj (uF 5) w :=
    ⟨by simpa [uF, cycToFin] using hu_ev 0 (by decide),
     by simpa [uF, cycToFin] using hu_ev 2 (by decide),
     by simpa [uF, cycToFin] using hu_ev 4 (by decide),
     by simpa [uF, cycToFin] using hu_od 1 (by decide),
     by simpa [uF, cycToFin] using hu_od 3 (by decide),
     by simpa [uF, cycToFin] using hu_od 5 (by decide)⟩
  obtain ⟨u02, u24, u31, u53⟩ :
      D.Adj (uF 0) (uF 2) ∧ D.Adj (uF 2) (uF 4) ∧ D.Adj (uF 3) (uF 1) ∧ D.Adj (uF 5) (uF 3) :=
    ⟨by simpa [uF, cycToFin] using (hall 0).1, by simpa [uF, cycToFin] using (hall 1).1,
     by simpa [uF, cycToFin] using (hall 0).2, by simpa [uF, cycToFin] using (hall 1).2⟩
  have u40 : D.Adj (uF 4) (uF 0) := by
    have h := (hall 2).1; rw [show ((2 * 2 + 2 : ℕ) : ZMod (2 * 3)) = 0 by decide] at h
    simpa [uF, cycToFin] using h
  have u15 : D.Adj (uF 1) (uF 5) := by
    have h := (hall 2).2; rw [show ((2 * 2 + 3 : ℕ) : ZMod (2 * 3)) = 1 by decide] at h
    simpa [uF, cycToFin] using h
  rcases hT.adj_or_adj (hne_u (by decide : (0 : Fin 6) ≠ 3)) with u03 | u30
  · exact mk7 [1, 5, 0, 3, 2, 4, 6] true (by decide)
      (by simp [c0, c1, c2, c3, c4, c5, c6, u15, u05, u03, u23, u24, uw4])
  rcases hT.adj_or_adj (hne_u (by decide : (2 : Fin 6) ≠ 5)) with u25 | u52
  · exact mk7 [3, 1, 2, 5, 4, 0, 6] true (by decide)
      (by simp [c0, c1, c2, c3, c4, c5, c6, u31, u21, u25, u45, u40, uw0])
  rcases hT.adj_or_adj (hne_u (by decide : (4 : Fin 6) ≠ 1)) with u41 | u14
  · exact mk7 [5, 3, 4, 1, 0, 2, 6] true (by decide)
      (by simp [c0, c1, c2, c3, c4, c5, c6, u53, u43, u41, u01, u02, uw2])
  right
  let g : Fin 7 → V := c7 ∘ ![0, 1, 5, 6, 2, 4, 3]
  have hginj : Injective g := hc_inj.comp
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide)
  let φ := ((isTournament_paleyTournament (ZMod 7) (by decide)).of_iso paleySevenIsoFin).isoOfFinInj
    hT hcard g hginj fun i j hij ↦ by
      unfold paleySevenFin at hij; fin_cases i <;> fin_cases j <;> simp_all [g]
  exact ⟨φ.symm.trans paleySevenIsoFin.symm⟩

/-- Right-shift transform `qrFin hs v w = [w, v (s - 2), v 0, ..., v (s - 3)]`. -/
private def qrFin {V : Type*} {s : ℕ} (hs : 4 ≤ s) (v : Fin s → V) (w : V) : Fin s → V := fun i ↦
  if i.val = 0 then w else if i.val = 1 then v ⟨s - 2, by omega⟩ else v ⟨i.val - 2, by omega⟩
private lemma qrFin_zero {V : Type*} {s : ℕ} (hs : 4 ≤ s) (v : Fin s → V) (w : V) (h0 : 0 < s) :
    qrFin hs v w ⟨0, h0⟩ = w := rfl
private lemma qrFin_of_two_le {V : Type*} {s : ℕ} (hs : 4 ≤ s) (v : Fin s → V) (w : V)
    (k : ℕ) (hk : k < s) (h2 : 2 ≤ k) : qrFin hs v w ⟨k, hk⟩ = v ⟨k - 2, by omega⟩ := by
  simp [qrFin, show k ≠ 0 by omega, show k ≠ 1 by omega]
private lemma qrFin_last {V : Type*} {s : ℕ} (hs : 4 ≤ s) (v : Fin s → V) (w : V) :
    qrFin hs v w ⟨s - 1, by omega⟩ = v ⟨s - 3, by omega⟩ := by
  rw [qrFin_of_two_le hs v w (s - 1) (by omega) (by omega)]
  exact congrArg v (Fin.ext (by dsimp only; omega))
private lemma qrFin_inj {V : Type*} {s : ℕ} (hs : 4 ≤ s) {v : Fin s → V} {w : V}
    (hv : Injective v) (hvw : ∀ i, v i ≠ w) : Injective (qrFin hs v w) := fun a b hab ↦
  Fin.ext <| by
    dsimp only [qrFin] at hab
    split_ifs at hab <;> first | omega | exact (hvw _ hab.symm).elim | exact (hvw _ hab).elim |
      (have := congrArg Fin.val (hv hab); dsimp only at this; omega)
private lemma qrFin_ne_last {V : Type*} {s : ℕ} (hs : 4 ≤ s) {v : Fin s → V} {w : V}
    (hv : Injective v) (hvw : ∀ i, v i ≠ w) (i : Fin s) :
    qrFin hs v w i ≠ v ⟨s - 1, by omega⟩ := fun h ↦ by
  dsimp only [qrFin] at h; split_ifs at h
  · exact hvw _ h.symm
  all_goals (have := congrArg Fin.val (hv h); dsimp only at this; omega)
private lemma qrFin_alt {V : Type*} {D : Digraph V} {s : ℕ} (hs : 4 ≤ s) {v : Fin s → V} {w : V}
    (halt : IsAltFin D v) (hwl2 : D.Adj w (v ⟨s - 2, by omega⟩))
    (h0l2 : D.Adj (v ⟨0, by omega⟩) (v ⟨s - 2, by omega⟩)) : IsAltFin D (qrFin hs v w) :=
  fun i hi ↦ by
    by_cases h0 : i = 0; · subst h0; simpa [qrFin] using hwl2
    by_cases h1 : i = 1; · subst h1; simpa [qrFin] using h0l2
    have hc := halt (i - 2) (by omega); rw [show (i - 2) % 2 = i % 2 by omega] at hc
    simp only [qrFin, h0, h1, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega, ↓reduceIte]
    by_cases hp : i % 2 = 0 <;> simpa [hp, show i - 2 + 1 = i + 1 - 2 by omega] using hc
private lemma isAlternatingDirs_cons3 {V : Type*} {D : Digraph V} {b : Bool}
    {x y z t : V} {P : List V} (hne : P ≠ []) (hhead : P.head hne = t)
    (h1 : if b then D.Adj x y else D.Adj y x) (h2 : if !b then D.Adj y z else D.Adj z y)
    (h3 : if b then D.Adj z t else D.Adj t z) (hP : D.IsAlternatingDirs (!b) P) :
    D.IsAlternatingDirs b (x :: y :: z :: P) := by
  cases b <;> exact (isAlternatingDirs_cons_cons _ _ _ _ _).mpr ⟨h1,
    (isAlternatingDirs_cons_cons _ _ _ _ _).mpr ⟨h2,
      isAlternatingDirs_cons_of_head hne hhead h3 hP⟩⟩

/-- Shared Case-2 single step for all `m ≥ 3` (`2 * m + 1 ≥ 7`). -/
private lemma IsTournament.step_even_case2_gen {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 3 ≤ m) (hT : D.IsTournament) (hcard : Fintype.card V = 2 * m + 1)
    (v : Fin (2 * m) → V) (w : V) (hinj : Injective v) (hvw : ∀ i, v i ≠ w)
    (halt : IsAltFin D v) (hlast0 : D.Adj (v ⟨2 * m - 1, by omega⟩) (v ⟨0, by omega⟩)) :
    (D.IsAntiTraceable ∨
      ∃ (u : ZMod (2 * m) → V) (out : V), Injective u ∧ (∀ x, u x ≠ out) ∧ IsCycAlt D u) ∨
      (D.Adj (v ⟨2 * m - 1, by omega⟩) w ∧ D.Adj (v ⟨1, by omega⟩) w ∧
       D.Adj w (v ⟨2 * m - 2, by omega⟩) ∧ D.Adj (v ⟨0, by omega⟩) (v ⟨2 * m - 2, by omega⟩) ∧
       D.Adj (v ⟨2 * m - 3, by omega⟩) w ∧
       D.Adj (v ⟨2 * m - 3, by omega⟩) (v ⟨2 * m - 1, by omega⟩) ∧
       D.Adj w (v ⟨2, by omega⟩) ∧ D.Adj (v ⟨0, by omega⟩) (v ⟨2, by omega⟩)) := by
  obtain ⟨hm1, hs4⟩ : 1 ≤ m ∧ 4 ≤ 2 * m := ⟨by omega, by omega⟩
  have hne : ∀ {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m), a ≠ b →
      v ⟨a, ha⟩ ≠ v ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val (hinj h))
  rcases hT.adj_or_adj (hvw ⟨0, by omega⟩) with h0w | hw0
  · exact .inl (.inl (isAntiTraceable_of_adj_zero_w hm1 hcard hinj hvw halt h0w))
  rcases hT.adj_or_adj (hvw ⟨2 * m - 1, by omega⟩) with hlw | hwl; swap
  · exact .inl (.inl (isAntiTraceable_of_adj_w_last hm1 hcard hinj hvw halt hwl))
  let segA := segAsc v 1 (2 * m - 2) (by omega); let segD := segDesc v 1 (2 * m - 2) (by omega)
  have hsegA_alt : D.IsAlternatingDirs false segA := by
    simpa [segA] using segAsc_alt halt 1 (2 * m - 2) (by omega)
  have hsegD_alt : D.IsAlternatingDirs true segD :=
    segDesc_alt_eq halt (by omega) (by omega) (decide_eq_true (by omega))
  have h_mk : ∀ (x y z : Option (Fin (2 * m))) (asc dir : Bool),
      x ≠ y → x ≠ z → y ≠ z →
      (∀ k : Fin (2 * m), 1 ≤ k.val → k.val < 2 * m - 1 → some k ≠ x ∧ some k ≠ y ∧ some k ≠ z) →
      D.IsAlternatingDirs dir ([x, y, z].map (Option.elim' w v) ++ (if asc then segA else segD)) →
      D.IsAntiTraceable := fun x y z asc dir hxy hxz hyz hdisj haltL ↦
    isAntiTraceable_of_parts hcard hinj hvw (pre := [x, y, z]) (suf := [])
      (seg := if asc then segA else segD)
      (by cases asc <;> simp [segA, segD, segAsc_nodup hinj, segDesc_nodup hinj])
      (fun k hk ↦ by
        have hk' : 1 ≤ k.val ∧ k.val < 2 * m - 1 := by
          cases asc
          · simpa [segD, show 1 + (2 * m - 2) = 2 * m - 1 by omega] using
              (mem_segDesc_iff hinj (a := 1) (len := 2 * m - 2) (by omega) k).mp hk
          · simpa [segA, show 1 + (2 * m - 2) = 2 * m - 1 by omega] using
              (mem_segAsc_iff hinj (a := 1) (len := 2 * m - 2) (by omega) k).mp hk
        obtain ⟨d1, d2, d3⟩ := hdisj k hk'.1 hk'.2; simp [d1, d2, d3])
      (by cases asc <;> simp [segA, segD, not_mem_segAsc_of_ne hvw, not_mem_segDesc_of_ne hvw])
      (by simp [hxy, hxz, hyz])
      (by cases asc <;> (simp [segA, segD, segAsc_length, segDesc_length]; omega))
      dir (by simpa using haltL)
  have h0_ne_l : (some ⟨0, by omega⟩ : Option (Fin (2 * m))) ≠ some ⟨2 * m - 1, by omega⟩ :=
    fun h ↦ by injection h with h'; have := congrArg Fin.val h'; dsimp only at this; omega
  have hdisj0 : ∀ k : Fin (2 * m), 1 ≤ k.val → k.val < 2 * m - 1 →
      (some k : Option (Fin (2 * m))) ≠ some ⟨0, by omega⟩ :=
    fun k _ _ h ↦ by injection h with h'; have := congrArg Fin.val h'; dsimp only at this; omega
  have hdisjl : ∀ k : Fin (2 * m), 1 ≤ k.val → k.val < 2 * m - 1 →
      (some k : Option (Fin (2 * m))) ≠ some ⟨2 * m - 1, by omega⟩ :=
    fun k _ _ h ↦ by injection h with h'; have := congrArg Fin.val h'; dsimp only at this; omega
  rcases hT.adj_or_adj (hne (by omega : 2 * m - 1 < 2 * m) (by omega : 1 < 2 * m) (by omega)) with
      hl1 | h1l
  · exact .inl (.inl (h_mk none (some ⟨0, by omega⟩) (some ⟨2 * m - 1, by omega⟩) true true
      (by simp) (by simp) h0_ne_l (fun k h1 h2 ↦ ⟨by simp, hdisj0 k h1 h2, hdisjl k h1 h2⟩)
      (isAlternatingDirs_cons3 (segAsc_ne_nil v (by omega) (by omega))
        (segAsc_head v (by omega) (by omega)) hw0 hlast0 hl1 hsegA_alt)))
  rcases hT.adj_or_adj (hne (by omega : 2 * m - 2 < 2 * m) (by omega : 0 < 2 * m) (by omega)) with
      hl20 | h0l2
  · exact .inl (.inl (h_mk none (some ⟨2 * m - 1, by omega⟩) (some ⟨0, by omega⟩) false false
      (by simp) (by simp) h0_ne_l.symm (fun k h1 h2 ↦ ⟨by simp, hdisjl k h1 h2, hdisj0 k h1 h2⟩)
      (isAlternatingDirs_cons3 (segDesc_ne_nil v (by omega) (by omega))
        (segDesc_head v (by omega) (by omega)) hlw hlast0
        (by simpa [show 1 + (2 * m - 2) - 1 = 2 * m - 2 by omega] using hl20) hsegD_alt)))
  rcases hT.adj_or_adj (hvw ⟨1, by omega⟩) with h1w | hw1; swap
  · exact .inl (.inl (h_mk (some ⟨2 * m - 1, by omega⟩) (some ⟨0, by omega⟩) none true true
      h0_ne_l.symm (by simp) (by simp) (fun k h1 h2 ↦ ⟨hdisjl k h1 h2, hdisj0 k h1 h2, by simp⟩)
      (isAlternatingDirs_cons3 (segAsc_ne_nil v (by omega) (by omega))
        (segAsc_head v (by omega) (by omega)) hlast0 hw0 hw1 hsegA_alt)))
  rcases hT.adj_or_adj (hvw ⟨2 * m - 2, by omega⟩) with hl2w | hwl2
  · exact .inl (.inl (h_mk (some ⟨0, by omega⟩) (some ⟨2 * m - 1, by omega⟩) none false false
      h0_ne_l (by simp) (by simp) (fun k h1 h2 ↦ ⟨hdisj0 k h1 h2, hdisjl k h1 h2, by simp⟩)
      (isAlternatingDirs_cons3 (segDesc_ne_nil v (by omega) (by omega))
        (segDesc_head v (by omega) (by omega)) hlast0 hlw
        (by simpa [show 1 + (2 * m - 2) - 1 = 2 * m - 2 by omega] using hl2w) hsegD_alt)))
  have hqr_alt : IsAltFin D (qrFin hs4 v w) := qrFin_alt hs4 halt hwl2 h0l2
  rcases hT.adj_or_adj (hvw ⟨2 * m - 3, by omega⟩) with hl3w | hwl3; swap
  · obtain ⟨hz, ho, hcyc⟩ := finToCyc_spec hm1 (qrFin_inj hs4 hinj hvw)
      (qrFin_ne_last hs4 hinj hvw) hqr_alt (by rwa [qrFin_zero, qrFin_last])
    exact .inl (.inr ⟨_, _, hz, ho, hcyc⟩)
  rcases hT.adj_or_adj (hne (by omega : 2 * m - 1 < 2 * m) (by omega : 2 * m - 3 < 2 * m)
      (by omega)) with hll3 | hl3l
  · exact .inl (.inl (isAntiTraceable_of_adj_w_last hm1 hcard (qrFin_inj hs4 hinj hvw)
      (qrFin_ne_last hs4 hinj hvw) hqr_alt (by rwa [qrFin_last])))
  let ql : Fin (2 * m) → V := fun i ↦
    if hl : i.val < 2 * m - 2 then v ⟨i.val + 2, by omega⟩
    else if i.val = 2 * m - 2 then v ⟨1, by omega⟩ else w
  have hql_inj : Injective ql := fun a b hab ↦ Fin.ext <| by
    dsimp only [ql] at hab
    split_ifs at hab <;> first | omega | exact (hvw _ hab.symm).elim | exact (hvw _ hab).elim |
      (have := congrArg Fin.val (hinj hab); dsimp only at this; omega)
  have hql_ne : ∀ i, ql i ≠ v ⟨0, by omega⟩ := fun i h ↦ by
    dsimp only [ql] at h; split_ifs at h <;>
      first | exact hvw _ h.symm | (have := congrArg Fin.val (hinj h); dsimp only at this; omega)
  have hql_alt : IsAltFin D ql := fun i hi ↦ by
    by_cases hl3 : i = 2 * m - 3
    · subst hl3
      simpa [ql, show (2 * m - 3) % 2 = 1 by omega, show 2 * m - 3 + 1 = 2 * m - 2 by omega,
        show 2 * m - 3 + 2 = 2 * m - 1 by omega, show 2 * m - 3 < 2 * m - 2 by omega] using h1l
    by_cases hl2 : i = 2 * m - 2
    · subst hl2
      simpa [ql, show (2 * m - 2) % 2 = 0 by omega, show ¬ (2 * m - 2 + 1 < 2 * m - 2) by omega,
        show 2 * m - 2 + 1 ≠ 2 * m - 2 by omega] using h1w
    have hc := halt (i + 2) (by omega); rw [show (i + 2) % 2 = i % 2 by omega] at hc
    simp only [ql, show i < 2 * m - 2 by omega, show i + 1 < 2 * m - 2 by omega, ↓reduceDIte]
    by_cases hp : i % 2 = 0 <;> simpa [hp, show i + 1 + 2 = i + 2 + 1 by omega] using hc
  rcases hT.adj_or_adj (hvw ⟨2, by omega⟩) with h2w | hw2
  · have hclose : D.Adj (ql ⟨0, by omega⟩) (ql ⟨2 * m - 1, by omega⟩) := by
      simpa [ql, show 0 < 2 * m - 2 by omega, show ¬ (2 * m - 1 < 2 * m - 2) by omega,
        show 2 * m - 1 ≠ 2 * m - 2 by omega] using h2w
    obtain ⟨hz, ho, hcyc⟩ := finToCyc_spec hm1 hql_inj hql_ne hql_alt hclose
    exact .inl (.inr ⟨_, _, hz, ho, hcyc⟩)
  rcases hT.adj_or_adj (hne (by omega : 2 < 2 * m) (by omega : 0 < 2 * m) (by omega)) with
      h20 | h02
  · exact .inl (.inl (isAntiTraceable_of_adj_zero_w hm1 hcard hql_inj hql_ne hql_alt
      (by simpa [ql, show 0 < 2 * m - 2 by omega] using h20)))
  exact .inr ⟨hlw, h1w, hwl2, h0l2, hl3w, hl3l, hw2, h02⟩

/-- Order `7`: anti-traceable or isomorphic to `paleyTournament (ZMod 7)`. -/
private lemma IsTournament.isAntiTraceable_or_iso_paleySeven {V : Type*} [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hcard : Fintype.card V = 7) :
    D.IsAntiTraceable ∨ Nonempty (D.Iso (paleyTournament (ZMod 7))) := by
  classical
  obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hAT6 : (D.induce (univ.erase w : Set V)).IsAntiTraceable :=
    (hT.induce _).isAntiTraceable_of_card_eq_six (by rw [card_coe_erase_univ, hcard])
  obtain ⟨v, hinj, hvw, halt⟩ := exists_even_alt_fin_of_erase (m := 3) hcard w hAT6
  have h43 : D.Adj (v 4) (v 3) := by simpa using halt 3 (by decide)
  rcases hT.adj_or_adj (fun h ↦ absurd (hinj h) (by decide) : v 0 ≠ v 5) with h05 | h50
  · obtain ⟨hz, ho, hcyc⟩ := finToCyc_spec (by decide) hinj hvw halt h05
    exact hT.solve_seven_case1 hcard _ w hz ho hcyc
  rcases hT.step_even_case2_gen (m := 3) (by decide) hcard v w hinj hvw halt h50 with
    (hAT | ⟨u, out, hu, hout, hcyc⟩) | ⟨h5w, h1w, hw4, h04, h3w, _, _, h02⟩
  · exact .inl hAT
  · exact hT.solve_seven_case1 hcard u out hu hout hcyc
  let p1 := qrFin (by decide : 4 ≤ 6) v w
  rcases hT.step_even_case2_gen (m := 3) (by decide) hcard p1 (v 5)
      (qrFin_inj (by decide) hinj hvw) (qrFin_ne_last (by decide) hinj hvw)
      (qrFin_alt (by decide) halt hw4 h04) (by simpa [p1, qrFin] using h3w) with
    (hAT | ⟨u, out, hu, hout, hcyc⟩) | ⟨_, _, h52, _, _, h13, _, _⟩
  · exact .inl hAT
  · exact hT.solve_seven_case1 hcard u out hu hout hcyc
  let b7 : Fin 7 → V := Fin.snoc v w
  have hb_inj : Injective b7 := injective_snoc hinj hvw
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ : b7 0 = v 0 ∧ b7 1 = v 1 ∧ b7 2 = v 2 ∧ b7 3 = v 3 ∧
      b7 4 = v 4 ∧ b7 5 = v 5 ∧ b7 6 = w := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h02', h5w', h1w', h52', h13'⟩ :
      D.Adj (v 0) (v 2) ∧ D.Adj (v 5) w ∧ D.Adj (v 1) w ∧ D.Adj (v 5) (v 2) ∧ D.Adj (v 1) (v 3) :=
    ⟨by simpa using h02, by simpa using h5w, by simpa using h1w,
     by simpa [p1, qrFin] using h52, by simpa [p1, qrFin] using h13⟩
  exact .inl (isAntiTraceable_of_perm_list hcard (by decide) hb_inj
    (idxs := [0, 2, 5, 6, 1, 3, 4]) (by decide) rfl (dir := true)
    (by simp [e0, e1, e2, e3, e4, e5, e6, h02', h52', h5w', h1w', h13', h43]))

/-- Iterating `step_even_case2_gen` `t` times for `m ≥ 4` yields
`u (2m - 3 - 2t) → u (2m - 1 - 2t)`. -/
private lemma IsTournament.iter_even_case2 {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 4 ≤ m) (hT : D.IsTournament) (hcard : Fintype.card V = 2 * m + 1) (t : ℕ)
    (ht : 2 * t + 3 ≤ 2 * m) :
    ∀ (u : Fin (2 * m) → V) (out : V), Injective u → (∀ i, u i ≠ out) → IsAltFin D u →
      D.Adj (u ⟨2 * m - 1, by omega⟩) (u ⟨0, by omega⟩) →
      D.IsAntiTraceable ∨
        D.Adj (u ⟨2 * m - 3 - 2 * t, by omega⟩) (u ⟨2 * m - 1 - 2 * t, by omega⟩) := by
  have hs4 : 4 ≤ 2 * m := by omega
  induction t with
  | zero =>
    intro u out hu_inj hu_ne hu_alt hlast
    rcases hT.step_even_case2_gen (by omega) hcard u out hu_inj hu_ne hu_alt hlast with
      (hAT | ⟨z, o, hz, ho, hcyc⟩) | h
    · exact .inl hAT
    · exact .inl (hT.solve_even_case1 hm hcard z o hz ho hcyc)
    · exact .inr (by simpa using h.2.2.2.2.2.1)
  | succ t ih =>
    intro u out hu_inj hu_ne hu_alt hlast
    rcases hT.step_even_case2_gen (by omega) hcard u out hu_inj hu_ne hu_alt hlast with
      (hAT | ⟨z, o, hz, ho, hcyc⟩) | ⟨_, _, hwl2, h0l2, _, _, _, _⟩
    · exact .inl hAT
    · exact .inl (hT.solve_even_case1 hm hcard z o hz ho hcyc)
    · rcases ih (by omega) (qrFin hs4 u out) (u ⟨2 * m - 1, by omega⟩)
          (qrFin_inj hs4 hu_inj hu_ne) (qrFin_ne_last hs4 hu_inj hu_ne)
          (qrFin_alt hs4 hu_alt hwl2 h0l2) (by rwa [qrFin_last, qrFin_zero]) with hAT | hstep
      · exact .inl hAT
      · right
        rw [qrFin_of_two_le hs4 u out (2 * m - 3 - 2 * t) (by omega) (by omega),
          qrFin_of_two_le hs4 u out (2 * m - 1 - 2 * t) (by omega) (by omega)] at hstep
        simpa [show 2 * m - 3 - 2 * t - 2 = 2 * m - 3 - 2 * (t + 1) by omega,
          show 2 * m - 1 - 2 * t - 2 = 2 * m - 1 - 2 * (t + 1) by omega] using hstep

/-- Odd-order inductive step, Case 2 (`v (2m - 1) → v 0`), `m ≥ 4`. -/
private lemma IsTournament.solve_even_case2 {V : Type*} [Fintype V] {D : Digraph V} {m : ℕ}
    (hm : 4 ≤ m) (hT : D.IsTournament) (hcard : Fintype.card V = 2 * m + 1)
    (v : Fin (2 * m) → V) (w : V) (hinj : Injective v) (hvw : ∀ i, v i ≠ w)
    (halt : IsAltFin D v) (hlast0 : D.Adj (v ⟨2 * m - 1, by omega⟩) (v ⟨0, by omega⟩)) :
    D.IsAntiTraceable := by
  obtain ⟨hm1, hs4⟩ : 1 ≤ m ∧ 4 ≤ 2 * m := ⟨by omega, by omega⟩
  rcases hT.step_even_case2_gen (by omega) hcard v w hinj hvw halt hlast0 with
    (hAT | ⟨z, o, hz, ho, hcyc⟩) | ⟨_, _, hwl2, h0l2, _, _, hw2, h02⟩
  · exact hAT
  · exact hT.solve_even_case1 hm hcard z o hz ho hcyc
  have hp1_inj : Injective (qrFin hs4 v w) := qrFin_inj hs4 hinj hvw
  have hp1_ne : ∀ i, qrFin hs4 v w i ≠ v ⟨2 * m - 1, by omega⟩ := qrFin_ne_last hs4 hinj hvw
  have hp1_alt : IsAltFin D (qrFin hs4 v w) := qrFin_alt hs4 halt hwl2 h0l2
  have hp1_last : D.Adj (qrFin hs4 v w ⟨2 * m - 1, by omega⟩) (qrFin hs4 v w ⟨0, by omega⟩) := by
    rwa [qrFin_last, qrFin_zero]
  rcases hT.iter_even_case2 hm hcard (m - 2) (by omega) (qrFin hs4 v w) (v ⟨2 * m - 1, by omega⟩)
      hp1_inj hp1_ne hp1_alt hp1_last with hAT | hl2_1; · exact hAT
  rcases hT.iter_even_case2 hm hcard (m - 4) (by omega) (qrFin hs4 v w) (v ⟨2 * m - 1, by omega⟩)
      hp1_inj hp1_ne hp1_alt hp1_last with hAT | h35_raw; · exact hAT
  have h_l2_1 : D.Adj (v ⟨2 * m - 2, by omega⟩) (v ⟨1, by omega⟩) := by
    simpa [qrFin, show 2 * m - 3 - 2 * (m - 2) = 1 by omega,
      show 2 * m - 1 - 2 * (m - 2) = 3 by omega] using hl2_1
  have h_3_5 : D.Adj (v ⟨3, by omega⟩) (v ⟨5, by omega⟩) := by
    simpa [qrFin, show 2 * m - 3 - 2 * (m - 4) = 5 by omega,
      show 2 * m - 1 - 2 * (m - 4) = 7 by omega] using h35_raw
  let p2 : Fin (2 * m) → V := fun i ↦
    if h0 : i.val = 0 then w else if h1 : i.val = 1 then v ⟨2, by omega⟩
    else if h2 : i.val = 2 then v ⟨0, by omega⟩ else if h3 : i.val = 3 then v ⟨1, by omega⟩
    else v ⟨2 * m + 2 - i.val, by omega⟩
  have hp2_ge4 : ∀ (k : ℕ) (hk : k < 2 * m) (hk4 : 4 ≤ k),
      p2 ⟨k, hk⟩ = v ⟨2 * m + 2 - k, by omega⟩ := fun k hk hk4 ↦ by
    simp [p2, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hp2_last : p2 ⟨2 * m - 1, by omega⟩ = v ⟨3, by omega⟩ := by
    rw [hp2_ge4 (2 * m - 1) (by omega) (by omega)]
    exact congrArg v (Fin.ext (by dsimp only; omega))
  have hp2_inj : Injective p2 := fun a b hab ↦ Fin.ext <| by
    dsimp only [p2] at hab
    split_ifs at hab <;> first | omega | exact (hvw _ hab.symm).elim | exact (hvw _ hab).elim |
      (have := congrArg Fin.val (hinj hab); dsimp only at this; omega)
  have hp2_ne : ∀ i, p2 i ≠ v ⟨2 * m - 1, by omega⟩ := fun i h ↦ by
    dsimp only [p2] at h; split_ifs at h
    · exact hvw _ h.symm
    all_goals (have := congrArg Fin.val (hinj h); dsimp only at this; omega)
  have hp2_alt : IsAltFin D p2 := fun i hi ↦ by
    by_cases h0 : i = 0; · subst h0; simpa [p2] using hw2
    by_cases h1 : i = 1; · subst h1; simpa [p2] using h02
    by_cases h2 : i = 2; · subst h2; simpa [p2] using halt 0 (by omega)
    by_cases h3 : i = 3
    · subst h3; simpa [p2, show 2 * m + 2 - 4 = 2 * m - 2 by omega] using h_l2_1
    have hc := halt (2 * m + 1 - i) (by omega)
    have ha : 2 * m + 1 - i + 1 = 2 * m + 2 - i := by omega
    have hb : 2 * m + 2 - (i + 1) = 2 * m + 1 - i := by omega
    simp only [p2, h0, h1, h2, h3, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
      show i + 1 ≠ 2 by omega, show i + 1 ≠ 3 by omega, ↓reduceDIte, hb]
    by_cases hp : i % 2 = 0
    · simpa [hp, show (2 * m + 1 - i) % 2 = 1 by omega, ha] using hc
    · simpa [hp, show (2 * m + 1 - i) % 2 = 0 by omega, ha] using hc
  rcases hT.adj_or_adj (hvw ⟨3, by omega⟩) with h3w | hw3
  · rcases hT.step_even_case2_gen (by omega) hcard p2 (v ⟨2 * m - 1, by omega⟩) hp2_inj hp2_ne
        hp2_alt (by simpa [p2, hp2_last] using h3w) with
      (hAT | ⟨z, o, hz, ho, hcyc⟩) | ⟨_, _, _, _, _, h53_raw, _, _⟩
    · exact hAT
    · exact hT.solve_even_case1 hm hcard z o hz ho hcyc
    · rw [hp2_last, hp2_ge4 (2 * m - 3) (by omega) (by omega)] at h53_raw
      exact (hT.isOriented.not_adj_symm h_3_5
        (by simpa [show 2 * m + 2 - (2 * m - 3) = 5 by omega] using h53_raw)).elim
  · obtain ⟨hz, ho, hcyc⟩ := finToCyc_spec hm1 hp2_inj hp2_ne hp2_alt
      (by simpa [p2, hp2_last] using hw3)
    exact hT.solve_even_case1 hm hcard _ _ hz ho hcyc

/-- **Grünbaum's theorem (asymptotic form)**: every finite tournament on at least `8` vertices is
anti-traceable (admits an anti-directed Hamiltonian path). -/
theorem IsTournament.isAntiTraceable_of_eight_le {V : Type*} [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hcard : 8 ≤ Fintype.card V) : D.IsAntiTraceable := by
  suffices h : ∀ n : ℕ, 8 ≤ n → ∀ {W : Type _} [Fintype W] {E : Digraph W},
      E.IsTournament → Fintype.card W = n → E.IsAntiTraceable from
    h (Fintype.card V) hcard hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn W _ E hTE hW
    classical
    rcases eq_or_ne n 8 with rfl | hne8
    · obtain ⟨w, hnot_reg⟩ := exists_erase_not_regular hTE (m := 3) (by decide) hW
      have h7 : Fintype.card (univ.erase w : Set W) = 7 := by rw [card_coe_erase_univ, hW]
      rcases (hTE.induce (univ.erase w : Set W)).isAntiTraceable_or_iso_paleySeven h7 with
        hAT7 | hIso
      · exact hTE.isAntiTraceable_of_odd_erase 3 (by decide) hW w hAT7
      · obtain ⟨φ⟩ := hIso
        exact (hnot_reg fun x ↦ by rw [← φ.outDegree_eq x]; exact outDegree_paleySeven (φ x)).elim
    · obtain ⟨w⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hAT_del : (E.induce (univ.erase w : Set W)).IsAntiTraceable :=
        ih (n - 1) (by omega) (by omega) (hTE.induce _) (by rw [card_coe_erase_univ, hW])
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
      · exact hTE.isAntiTraceable_of_odd_erase (k - 1) (by omega) (by omega) w hAT_del
      · have hW' : Fintype.card W = 2 * m + 1 := by omega
        obtain ⟨v, hv_inj, hvw, hv_alt⟩ := exists_even_alt_fin_of_erase hW' w hAT_del
        have hne0l : v ⟨0, by omega⟩ ≠ v ⟨2 * m - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        rcases hTE.adj_or_adj hne0l with h0l | hl0
        · obtain ⟨hz, ho, hcyc⟩ := finToCyc_spec (by omega) hv_inj hvw hv_alt h0l
          exact hTE.solve_even_case1 (by omega) hW' _ w hz ho hcyc
        · exact hTE.solve_even_case2 (by omega) hW' v w hv_inj hvw hv_alt hl0

/-! ### Section 5: Complete Classification and `antiTraceableThreshold 2 = 8` -/

/-- **Grünbaum's classification theorem** (1971): a nonempty finite tournament is anti-traceable
if and only if it is isomorphic to none of the three exceptional regular tournaments
`paleyTournament (ZMod 3)`, `rotationalTournament 2`, and `paleyTournament (ZMod 7)`. -/
theorem IsTournament.isAntiTraceable_iff_not_iso_grunbaum {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) :
    D.IsAntiTraceable ↔
      IsEmpty (D.Iso (paleyTournament (ZMod 3))) ∧
      IsEmpty (D.Iso (rotationalTournament' 2)) ∧
      IsEmpty (D.Iso (paleyTournament (ZMod 7))) := by
  refine ⟨fun hAT ↦
    ⟨⟨fun φ ↦ not_isAntiTraceable_paleyThree (φ.isAntiTraceable_iff.mp hAT)⟩,
     ⟨fun φ ↦ not_isAntiTraceable_rotationalFive (φ.isAntiTraceable_iff.mp hAT)⟩,
     ⟨fun φ ↦ not_isAntiTraceable_paleySeven (φ.isAntiTraceable_iff.mp hAT)⟩⟩, ?_⟩
  rintro ⟨h3, h5, h7⟩
  match hc : Fintype.card V with
  | 0 | 1 | 2 => exact hT.isAntiTraceable_of_card_le_two (by omega)
  | 3 => exact (hT.isAntiTraceable_or_iso_paleyThree hc).resolve_right fun ⟨φ⟩ ↦ h3.elim φ
  | 4 => exact hT.isAntiTraceable_of_card_eq_four hc
  | 5 => exact (hT.isAntiTraceable_or_iso_rotationalFive hc).resolve_right fun ⟨φ⟩ ↦ h5.elim φ
  | 6 => exact hT.isAntiTraceable_of_card_eq_six hc
  | 7 => exact (hT.isAntiTraceable_or_iso_paleySeven hc).resolve_right fun ⟨φ⟩ ↦ h7.elim φ
  | _ + 8 => exact hT.isAntiTraceable_of_eight_le (by omega)

/-- The `2`-anti-traceability threshold is `f(2) = 8`: every tournament on at least `8` vertices
is anti-traceable, while the `7`-vertex Paley tournament is `2`-anti-traceable yet not
anti-traceable. -/
theorem antiTraceableThreshold_two : antiTraceableThreshold 2 = 8 := by
  refine le_antisymm ?_ ?_
  · refine antiTraceableThreshold_le (by decide) fun {N} hN D hO h2 ↦ ?_
    have hT : D.IsTournament :=
      (isKAntiTraceable_two_iff_isTournament hO
        (by rw [Fintype.card_fin]; exact le_trans (by decide : 2 ≤ 8) hN)).mp h2
    exact hT.isAntiTraceable_of_eight_le (by rw [Fintype.card_fin]; exact hN)
  · refine le_antiTraceableThreshold fun n hn hN ↦ ?_
    by_contra hlt; push Not at hlt
    have hT7 : paleySevenFin.IsTournament :=
      (isTournament_paleyTournament (ZMod 7) (by decide)).of_iso paleySevenIsoFin
    have h2at : paleySevenFin.IsKAntiTraceable 2 :=
      (isKAntiTraceable_two_iff_isTournament hT7.isOriented (by decide)).mpr hT7
    have hAT7 : paleySevenFin.IsAntiTraceable :=
      hN (by omega : n ≤ 7) paleySevenFin hT7.isOriented h2at
    exact not_isAntiTraceable_paleySeven (paleySevenIsoFin.isAntiTraceable_iff.mpr hAT7)

end Digraph
