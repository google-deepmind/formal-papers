/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A maximal clique beside an antitwin pair

This file shows that in a minimally imperfect graph, for distinct vertices `u` and `v`, some
nonempty clique of neighbours of `v` cannot be extended by any other vertex adjacent to `u` or `v`.
It is the second of the two sets used to show that a minimally imperfect graph has no antitwins.

## Main results

* `exists_maximal_clique_of_antitwins`: the clique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A graph that is not perfect, but whose proper induced subgraphs are all perfect, cannot be
coloured with as many colours as its clique number. Otherwise the whole graph would also have
chromatic number equal to clique number, and so it would be perfect. -/
private theorem not_colorable_cliqueNum_of_minimal {W : Type*} [Finite W] (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect) :
    ¬ K.Colorable K.cliqueNum := by
  have := Fintype.ofFinite W
  classical
  set ω := K.cliqueNum with hω
  intro hcolor
  apply hKnonperfect
  intro X _
  by_cases hX : X = Set.univ
  · subst X
    have htransport : (K.induce Set.univ).Colorable ω :=
      SimpleGraph.Colorable.of_hom (SimpleGraph.induceUnivIso K).toHom hcolor
    have homega : (K.induce Set.univ).cliqueNum = ω := by
      simpa [ω] using
        SimpleGraph.cliqueNum_congr
          (SimpleGraph.induceUnivIso K)
    have hIcolor : (K.induce Set.univ).Colorable
        (K.induce Set.univ).cliqueNum := by
      simpa only [homega] using htransport
    exact le_antisymm hIcolor.chromaticNumber_le
      SimpleGraph.cliqueNum_le_chromaticNumber
  · exact chromaticNumber_eq_cliqueNum_of_isPerfect
      (K.induce X) (hKproper X hX)

/-- A nonempty graph that cannot be coloured with as many colours as its clique number has clique
number at least two. With clique number one there are no edges, so one colour is enough. -/
private theorem two_le_cliqueNum_of_not_colorable {W : Type*} [Finite W] {K : SimpleGraph W}
    (hnotcolor : ¬ K.Colorable K.cliqueNum) (u : W) : 2 ≤ K.cliqueNum := by
  have := Fintype.ofFinite W
  classical
  set ω := K.cliqueNum with hω
  have hωpos : 0 < ω := by
    have hclique : K.IsClique (↑({u} : Finset W) : Set W) := by simp
    have hle := hclique.card_le_cliqueNum
    simpa [ω, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hle
  by_contra h
  have hωone : ω = 1 := by omega
  apply hnotcolor
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (⟨0, hωpos⟩ : Fin ω)) ?_⟩
  intro a b hab
  exfalso
  have hclique : K.IsClique (↑({a, b} : Finset W) : Set W) := by
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
    intro _
    exact hab
  have hle := hclique.card_le_cliqueNum
  have habne : a ≠ b := K.ne_of_adj hab
  rw [Finset.card_pair habne] at hle
  have : 2 ≤ ω := by simpa [ω] using hle
  omega

/-- Let `K` be a graph that cannot be coloured with as many colours as its clique number `ω ≥ 1`,
and let `T` be a stable set whose complement induces a perfect graph. Then the complement of `T`
still has clique number `ω`. Otherwise it could be coloured with `ω - 1` colours, and one more
colour for `T` would colour `K` with `ω` colours. -/
private theorem cliqueNum_compl_eq_of_stable {W : Type*} [Finite W] {K : SimpleGraph W}
    (hnotcolor : ¬ K.Colorable K.cliqueNum) {T : Set W}
    (hTstable : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ K.Adj a b) (hperf : (K.induce Tᶜ).IsPerfect)
    (hωpos : 1 ≤ K.cliqueNum) : (K.induce Tᶜ).cliqueNum = K.cliqueNum := by
  have := Fintype.ofFinite W
  classical
  set ω := K.cliqueNum with hω
  have hTcolor : (K.induce T).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
    intro a b hab
    exact (hTstable a a.2 b b.2 (K.ne_of_adj hab) hab).elim
  have hle : (K.induce Tᶜ).cliqueNum ≤ ω := by
    obtain ⟨Q, -, hQclique, hQcard⟩ := exists_clique_card_eq_cliqueNum K Tᶜ
    rw [← hQcard]
    simpa [ω] using hQclique.card_le_cliqueNum
  have hnotlow : ¬ (K.induce Tᶜ).Colorable (ω - 1) := by
    intro hlow
    have hcov : T ∪ Tᶜ = Set.univ := by simp
    have hjoined := SimpleGraph.colorable_of_union_induce
      (fun x => Set.eq_univ_iff_forall.mp hcov x) hTcolor hlow
    have hsum : 1 + (ω - 1) = ω := by omega
    apply hnotcolor
    simpa [hsum] using hjoined
  refine le_antisymm hle ?_
  by_contra h
  have hsmall : (K.induce Tᶜ).cliqueNum ≤ ω - 1 := by omega
  exact hnotlow ((colorable_cliqueNum_of_isPerfect (K.induce Tᶜ) hperf).mono hsmall)

/-- Let `c` color the graph `K - v` with `ω` colors, and let `T` be the class of the color `i₀`.
Then the graph induced on the vertices outside `T ∪ {v}` has clique number at most `ω - 1`, since
`c` colors it with the other `ω - 1` colors. -/
private theorem cliqueNum_induce_compl_colorClass_le {W : Type*} {K : SimpleGraph W}
    {v : W} {ω : ℕ} (c : (K.induce {x | x ≠ v}).Coloring (Fin ω)) (i₀ : Fin ω) :
    (K.induce ({x | ∃ hx : x ∈ {x : W | x ≠ v}, c ⟨x, hx⟩ = i₀} ∪ {v})ᶜ).cliqueNum ≤ ω - 1 := by
  classical
  let Xv : Set W := {x | x ≠ v}
  let T : Set W := {x | ∃ hx : x ∈ Xv, c ⟨x, hx⟩ = i₀}
  let Y : Set W := (T ∪ {v})ᶜ
  let C₀ := {i : Fin ω // i ≠ i₀}
  have hYcolor : (K.induce Y).Colorable (ω - 1) := by
    have hYXv : Y ⊆ Xv := by
      intro z hz
      have hzv : z ≠ v := by
        intro hzv
        apply hz
        exact Or.inr (by simp [hzv])
      simpa [Xv] using hzv
    let liftY : Y → Xv := fun z => ⟨z.1, hYXv z.2⟩
    let cy : (K.induce Y).Coloring C₀ := SimpleGraph.Coloring.mk
      (fun z => ⟨c (liftY z), by
        intro heq
        apply z.2
        apply Or.inl
        exact ⟨hYXv z.2, heq⟩⟩)
      (by
        intro a b hab heq
        apply c.valid (show (K.induce Xv).Adj (liftY a) (liftY b) from hab)
        exact congrArg Subtype.val heq)
    have hcard : Fintype.card C₀ = ω - 1 := by
      simp [C₀]
    simpa [C₀, hcard] using cy.colorable
  obtain ⟨Q, hQ⟩ := (K.induce Y).exists_isNClique_cliqueNum
  rw [← hQ.card_eq]
  exact hQ.isClique.card_le_of_colorable hYcolor

/-- A clique `D ⊆ Y` with `n` vertices, where `n` bounds the clique number of `K[Y]`, cannot be
extended inside `Y`: every other vertex of `Y` has a non-neighbour in `D`. -/
private theorem exists_nonadj_of_clique_card_eq {W : Type*} [Finite W]
    {K : SimpleGraph W} {Y : Set W} {D : Finset W} {z : W} {n : ℕ}
    (hYomega : (K.induce Y).cliqueNum ≤ n) (hDY : (D : Set W) ⊆ Y)
    (hDclique : K.IsClique (D : Set W)) (hDcard : D.card = n) (hzY : z ∈ Y) (hznotD : z ∉ D) :
    ∃ d ∈ D, ¬ K.Adj z d := by
  classical
  by_contra hnone
  push Not at hnone
  have hinsertY : (↑(insert z D) : Set W) ⊆ Y := by
    rw [Finset.coe_insert]
    exact Set.insert_subset_iff.mpr ⟨hzY, hDY⟩
  have hinsertClique : K.IsClique (↑(insert z D) : Set W) := by
    rw [Finset.coe_insert]
    exact K.isClique_insert_of_notMem hznotD |>.2 ⟨hDclique, fun d hd => hnone d hd⟩
  have hle := card_le_cliqueNum_induce K hinsertY hinsertClique
  rw [Finset.card_insert_of_notMem hznotD, hDcard] at hle
  omega

/-- A clique `D` with `ω(K)` vertices cannot be extended: a neighbour `z ≠ v` of `v` that is not in
`D` minus `v` has a non-neighbour in `D` other than `v`. -/
private theorem exists_nonadj_of_maximum_clique {W : Type*} [Finite W] [DecidableEq W]
    {K : SimpleGraph W} {D : Finset W} {v z : W} (hDclique : K.IsClique (D : Set W))
    (hDcard : D.card = K.cliqueNum) (hzv : z ≠ v) (hzadj : K.Adj z v)
    (hznotD : z ∉ D.erase v) : ∃ d ∈ D.erase v, ¬ K.Adj z d := by
  by_contra hnone
  push Not at hnone
  have hznotplus : z ∉ D := fun hzD => hznotD (Finset.mem_erase.mpr ⟨hzv, hzD⟩)
  have hinsertClique : K.IsClique (↑(insert z D) : Set W) := by
    rw [Finset.coe_insert]
    refine K.isClique_insert_of_notMem hznotplus |>.2 ⟨hDclique, ?_⟩
    intro d hd
    by_cases hdv : d = v
    · subst d
      exact hzadj
    · exact hnone d (Finset.mem_erase.mpr ⟨hdv, hd⟩)
  have hle := hinsertClique.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hznotplus, hDcard] at hle
  omega

/-- Let `K` be a graph that is not perfect while all its proper induced subgraphs are perfect, and
let `u ≠ v`. Then there is a nonempty clique `D` of neighbours of `v`, other than `u`, such that
every vertex outside `D ∪ {u, v}` that is adjacent to `u` or `v` has a nonneighbour in `D`. -/
theorem exists_maximal_clique_of_antitwins
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect)
    (u v : W) (huv : u ≠ v) :
    ∃ D : Set W,
      D ⊆ {z : W | z ≠ u ∧ z ≠ v ∧ K.Adj z v} ∧
      D.Nonempty ∧
      K.IsClique D ∧
      ∀ z : W,
        z ∈ (({x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x u} ∪
          {x : W | x ≠ u ∧ x ≠ v ∧ K.Adj x v}) \ D) →
        ∃ d ∈ D, ¬ K.Adj z d := by
  have := Fintype.ofFinite W
  classical
  let ω := K.cliqueNum
  have hnotcolor : ¬ K.Colorable ω := not_colorable_cliqueNum_of_minimal K hKnonperfect hKproper
  have hωtwo : 2 ≤ ω := two_le_cliqueNum_of_not_colorable hnotcolor u
  let Xv : Set W := {x | x ≠ v}
  have hXvproper : Xv ≠ Set.univ := by
    intro h
    have : v ∈ Xv := h.symm ▸ Set.mem_univ v
    exact this rfl
  have hXvperfect : (K.induce Xv).IsPerfect := hKproper Xv hXvproper
  have hinduce_le : ∀ X : Set W, (K.induce X).cliqueNum ≤ ω := by
    intro X
    obtain ⟨Q, hQX, hQclique, hQcard⟩ :=
      exists_clique_card_eq_cliqueNum K X
    rw [← hQcard]
    simpa [ω] using hQclique.card_le_cliqueNum
  have hXvomega : (K.induce Xv).cliqueNum ≤ ω := by
    exact hinduce_le Xv
  obtain ⟨c⟩ :=
    (colorable_cliqueNum_of_isPerfect
      (K.induce Xv) hXvperfect).mono hXvomega
  have huXv : u ∈ Xv := by simpa [Xv] using huv
  let i₀ : Fin ω := c ⟨u, huXv⟩
  let T : Set W := {x | ∃ hx : x ∈ Xv, c ⟨x, hx⟩ = i₀}
  have huT : u ∈ T := ⟨huXv, rfl⟩
  have hvnotT : v ∉ T := by
    rintro ⟨hvXv, -⟩
    exact hvXv rfl
  have hTstable : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ K.Adj a b := by
    rintro a ⟨haXv, ha⟩ b ⟨hbXv, hb⟩ habne hab
    exact c.valid ((SimpleGraph.induce_adj).mpr hab) (ha.trans hb.symm)
  let XT : Set W := Tᶜ
  have hXTproper : XT ≠ Set.univ := by
    intro h
    have : u ∈ XT := h.symm ▸ Set.mem_univ u
    exact this huT
  have hXTomega : (K.induce XT).cliqueNum = ω :=
    cliqueNum_compl_eq_of_stable hnotcolor hTstable (hKproper XT hXTproper) (by omega)
  obtain ⟨Dplus, hDplusXT, hDplusClique, hDplusCard⟩ :=
    exists_clique_card_eq_cliqueNum K XT
  rw [hXTomega] at hDplusCard
  let Y : Set W := (T ∪ {v})ᶜ
  have hYomega_le : (K.induce Y).cliqueNum ≤ ω - 1 := cliqueNum_induce_compl_colorClass_le c i₀
  have hvDplus : v ∈ Dplus := by
    by_contra hv
    have hDplusY : (↑Dplus : Set W) ⊆ Y := by
      intro d hd
      have hdXT := hDplusXT hd
      have hdnotT : d ∉ T := hdXT
      have hdv : d ≠ v := by
        intro hdv
        subst d
        exact hv hd
      simp [Y, hdnotT, hdv]
    have hcardle := card_le_cliqueNum_induce
      K hDplusY hDplusClique
    omega
  let Dfin := Dplus.erase v
  let D : Set W := ↑Dfin
  have hDcard : Dfin.card = ω - 1 := by
    dsimp [Dfin]
    rw [Finset.card_erase_of_mem hvDplus, hDplusCard]
  have hDnonempty : D.Nonempty := by
    have hpos : 0 < Dfin.card := by omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, hd⟩
  have hDclique : K.IsClique D := by
    apply hDplusClique.subset
    intro d hd
    exact (Finset.mem_erase.mp hd).2
  have hDsub : D ⊆ {z : W | z ≠ u ∧ z ≠ v ∧ K.Adj z v} := by
    intro d hd
    have hdplus : d ∈ Dplus := (Finset.mem_erase.mp hd).2
    have hdnotv : d ≠ v := (Finset.mem_erase.mp hd).1
    have hdnotT : d ∉ T := hDplusXT hdplus
    have hdnotu : d ≠ u := by
      intro hdu
      subst d
      exact hdnotT huT
    exact ⟨hdnotu, hdnotv,
      hDplusClique hdplus hvDplus hdnotv⟩
  refine ⟨D, hDsub, hDnonempty, hDclique, ?_⟩
  intro z hz
  rcases hz.1 with hzP | hzQ
  · have hznotT : z ∉ T := by
      rintro ⟨hzXv, hzc⟩
      exact c.valid ((SimpleGraph.induce_adj).mpr hzP.2.2) (hzc.trans rfl.symm)
    have hDY : D ⊆ Y := by
      intro x hx
      have hxnotT : x ∉ T := hDplusXT (Finset.mem_erase.mp hx).2
      simp [Y, hxnotT, (Finset.mem_erase.mp hx).1]
    exact exists_nonadj_of_clique_card_eq hYomega_le hDY hDclique hDcard
      (by simp [Y, hznotT, hzP.2.1]) hz.2
  · exact exists_nonadj_of_maximum_clique hDplusClique hDplusCard hzQ.2.1 hzQ.2.2 hz.2

end PaperLib.PerfectGraph
