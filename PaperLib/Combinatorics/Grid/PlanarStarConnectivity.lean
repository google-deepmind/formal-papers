module

public import PaperLib.Combinatorics.Grid.StarBoundary

import Mathlib.Tactic.FinCases

/-!
# Planar Square Coboundaries and Punctured Outer-Boundary Star-Connectivity

This module develops planar $\mathbb{F}_2$ unit-square coboundary geometry on $\mathbb{Z}^2$
(`Fin 2 → ℤ`) and applies it to establish punctured outer-boundary $*$-connectivity on the planar
square lattice (Kesten 1982; Deuschel–Pisztora 1996; Grimmett 1999; Timár 2013):

1. **Planar unit-square $\mathbb{F}_2$ coboundary toolkit**:
   `Combinatorics.Grid.planarSquareBoundary`,
   $\mathbb{F}_2$-linearity under `symmDiff`, horizontal and vertical edge membership criteria,
   surjectivity onto finite even-degree edge sets of `SimpleGraph.intLatticeGraph 2`, local
   $4$-square constancy along untouched $*$-preconnected sets, and box-flip normalization via
   `Combinatorics.Grid.boxSquares`.
2. **Punctured outer-boundary $*$-connectivity**: for a finite nearest-neighbor preconnected subset
   $D \subseteq \mathbb{Z}^2$ whose exterior boundary $B = \partial^{\mathrm{out}}_{C_\infty(D)} D$
   satisfies $\partial^{\mathrm{in}}_{C_\infty(D \cup B)}(D \cup B) = B$, removing any boundary
   vertex $z \in B$ leaves $B \setminus \{z\}$ $*$-preconnected
   (`isPreconnected_intStarGraph_outerVertexBoundary_sdiff_singleton`).

## Main declarations

- `Combinatorics.Grid.planarSquareBoundary`, `Combinatorics.Grid.boxSquares`: $\mathbb{F}_2$
  coboundary of a finite set of unit squares in $\mathbb{Z}^2$ and $[-R, R]^2$ tiling squares.
- `Combinatorics.Grid.isPreconnected_intStarGraph_outerVertexBoundary_sdiff_singleton`: punctured
  outer-boundary $*$-connectivity on $\mathbb{Z}^2$.

## References

* Zhenhao Cai, Gady Kozma, Eviatar B. Procaccia, Yuan Zhang, *Vertex-removal stability and the
  least positive value of harmonic measures*, arXiv:2311.03670 (2023) (source licensed under CC
  BY 4.0).
-/

open SimpleGraph

namespace Combinatorics.Grid

private def induceMono {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    G.induce A →g G.induce B :=
  ⟨fun z ↦ ⟨z.val, h z.property⟩, fun hadj ↦ hadj⟩

private lemma intLatticeGraph_adj_add_unit {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (intLatticeGraph d).Adj x (x + intAxisPoint d i 1) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]; simp

private lemma coord_of_mem_unitSquareEdges {q : Fin 2 → ℤ} {ed : Sym2 (Fin 2 → ℤ)}
    (hed : ed ∈ unitSquareEdges q 0 1 (by decide)) {v : Fin 2 → ℤ} (hv : v ∈ ed) (t : Fin 2) :
    v t = q t ∨ v t = q t + 1 := by
  rw [unitSquareEdges_def] at hed; simp only [Finset.mem_insert, Finset.mem_singleton] at hed
  rcases hed with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
    rcases hv with rfl | rfl <;> fin_cases t <;> simp

section PlanarSquareCoboundary

/-- The $\mathbb{F}_2$ coboundary of a finite set of planar unit squares $F \subseteq \mathbb{Z}^2$,
formed by folding symmetric difference over the $4$-edge boundary cycles
`unitSquareEdges q 0 1` for $q \in F$. -/
@[expose]
public def planarSquareBoundary (F : Finset (Fin 2 → ℤ)) : Finset (Sym2 (Fin 2 → ℤ)) :=
  F.fold symmDiff ∅ (fun q ↦ unitSquareEdges q 0 1 (by decide))

/-- Definitional unfolding of `Combinatorics.Grid.planarSquareBoundary`. -/
public lemma planarSquareBoundary_def (F : Finset (Fin 2 → ℤ)) :
    planarSquareBoundary F = F.fold symmDiff ∅ (fun q ↦ unitSquareEdges q 0 1 (by decide)) := rfl

@[simp, grind =]
public lemma planarSquareBoundary_empty : planarSquareBoundary ∅ = ∅ := rfl

@[simp, grind =]
public lemma planarSquareBoundary_singleton (q : Fin 2 → ℤ) :
    planarSquareBoundary {q} = unitSquareEdges q 0 1 (by decide) := by
  rw [planarSquareBoundary_def, Finset.fold_singleton]
  ext e; simp [Finset.mem_symmDiff]

/-- Insertion step for `Combinatorics.Grid.planarSquareBoundary` when $q \notin F$. -/
public lemma planarSquareBoundary_insert_of_notMem {q : Fin 2 → ℤ} {F : Finset (Fin 2 → ℤ)}
    (hq : q ∉ F) :
    planarSquareBoundary (insert q F) =
      symmDiff (unitSquareEdges q 0 1 (by decide)) (planarSquareBoundary F) :=
  Finset.fold_insert hq

/-- **$\mathbb{F}_2$-Linearity of `planarSquareBoundary`**: symmetric difference of square sets
maps to symmetric difference of their edge coboundaries. -/
public theorem planarSquareBoundary_symmDiff (F₁ F₂ : Finset (Fin 2 → ℤ)) :
    planarSquareBoundary (symmDiff F₁ F₂) =
      symmDiff (planarSquareBoundary F₁) (planarSquareBoundary F₂) := by
  have htoggle : ∀ (q : Fin 2 → ℤ) (F : Finset (Fin 2 → ℤ)),
      planarSquareBoundary (symmDiff {q} F) =
        symmDiff (unitSquareEdges q 0 1 (by decide)) (planarSquareBoundary F) := by
    intro q F; by_cases hq : q ∈ F
    · have hsd_eq : symmDiff {q} F = F.erase q := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (h1.2 (h1.1 ▸ hq)))
          (fun h2 ↦ ⟨h2.2, h2.1⟩), fun ⟨hne, hx⟩ ↦ Or.inr ⟨hx, hne⟩⟩
      have hins : F = insert q (F.erase q) := (Finset.insert_erase hq).symm
      rw [hsd_eq, hins, planarSquareBoundary_insert_of_notMem (Finset.notMem_erase q F),
        ← symmDiff_assoc, symmDiff_self]
      ext e; simp [Finset.mem_symmDiff]
    · have hsd_eq : symmDiff {q} F = insert q F := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ hq⟩)
            (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ hq (h1 ▸ h2)⟩)⟩
      rw [hsd_eq, planarSquareBoundary_insert_of_notMem hq]
  induction F₁ using Finset.induction_on with
  | empty =>
    rw [planarSquareBoundary_empty]
    have h1 : symmDiff (∅ : Finset (Fin 2 → ℤ)) F₂ = F₂ := by ext x; simp [Finset.mem_symmDiff]
    have h2 : symmDiff (∅ : Finset (Sym2 (Fin 2 → ℤ))) (planarSquareBoundary F₂) =
        planarSquareBoundary F₂ := by ext e; simp [Finset.mem_symmDiff]
    rw [h1, h2]
  | @insert q F₁ hq ih =>
    have hins : insert q F₁ = symmDiff {q} F₁ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ hq⟩)
        (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ hq (h1 ▸ h2)⟩),
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)⟩
    rw [hins, symmDiff_assoc, htoggle, htoggle, ih, symmDiff_assoc]

private lemma mem_unitSquareEdges_horiz_iff (p q : Fin 2 → ℤ) :
    s(p, p + intAxisPoint 2 0 1) ∈ unitSquareEdges q 0 1 (by decide) ↔
      q = p ∨ q = p - intAxisPoint 2 1 1 := by
  rw [unitSquareEdges_def]; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hEq ↦ hEq ▸ Or.inl (Or.inl ⟨rfl, rfl⟩)) fun hEq ↦ ?_⟩
  · rintro ((⟨h1, _⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, _⟩) |
        ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h1.symm
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
    · exact Or.inr (by ext i; have := congr_fun h1 i; fin_cases i <;> simp at this ⊢ <;> omega)
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
    · exfalso; have := congr_fun h1 0; have := congr_fun h2 0; simp at *; omega
  · subst hEq; right; right; left; right
    exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

private lemma mem_unitSquareEdges_vert_iff (p q : Fin 2 → ℤ) :
    s(p, p + intAxisPoint 2 1 1) ∈ unitSquareEdges q 0 1 (by decide) ↔
      q = p ∨ q = p - intAxisPoint 2 0 1 := by
  rw [unitSquareEdges_def]; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  refine ⟨?_, fun h ↦ h.elim
    (fun hEq ↦ hEq ▸ Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) fun hEq ↦ ?_⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        ⟨h1, h2⟩ | ⟨_, h2⟩)
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exact Or.inr (by ext i; have := congr_fun h1 i; fin_cases i <;> simp at this ⊢ <;> omega)
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exfalso; have := congr_fun h1 1; have := congr_fun h2 1; simp at *; omega
    · exact Or.inl (add_right_cancel h2).symm
  · subst hEq; right; left; left
    exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

/-- **Horizontal Edge Membership in `planarSquareBoundary`**: the horizontal unit edge
$s(p, p + e_0)$ lies in $\partial_{\square}(F)$ iff exactly one of $p$ and $p - e_1$ belongs to
$F$. -/
@[simp, grind =]
public theorem mem_planarSquareBoundary_horiz_iff {F : Finset (Fin 2 → ℤ)} {p : Fin 2 → ℤ} :
    s(p, p + intAxisPoint 2 0 1) ∈ planarSquareBoundary F ↔
      (p ∈ F ↔ p - intAxisPoint 2 1 1 ∉ F) := by
  have hne : p ≠ p - intAxisPoint 2 1 1 := fun h ↦ by have := congr_fun h 1; simp at this; omega
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q F hq ih =>
    rw [planarSquareBoundary_insert_of_notMem hq, Finset.mem_symmDiff,
      mem_unitSquareEdges_horiz_iff]
    simp only [ih, Finset.mem_insert]
    by_cases h1 : q = p <;> by_cases h2 : q = p - intAxisPoint 2 1 1
    · exact False.elim (hne (h1.symm.trans h2))
    · subst h1; simp [hq, Ne.symm hne]
    · subst h2; simp [hq, hne]
    · have hp1 : p ≠ q := Ne.symm h1
      have hp2 : p - intAxisPoint 2 1 1 ≠ q := Ne.symm h2
      simp [h1, h2, hp1, hp2]

/-- **Vertical Edge Membership in `planarSquareBoundary`**: the vertical unit edge $s(p, p + e_1)$
lies in $\partial_{\square}(F)$ iff exactly one of $p$ and $p - e_0$ belongs to $F$. -/
@[simp, grind =]
public theorem mem_planarSquareBoundary_vert_iff {F : Finset (Fin 2 → ℤ)} {p : Fin 2 → ℤ} :
    s(p, p + intAxisPoint 2 1 1) ∈ planarSquareBoundary F ↔
      (p ∈ F ↔ p - intAxisPoint 2 0 1 ∉ F) := by
  have hne : p ≠ p - intAxisPoint 2 0 1 := fun h ↦ by have := congr_fun h 0; simp at this; omega
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q F hq ih =>
    rw [planarSquareBoundary_insert_of_notMem hq, Finset.mem_symmDiff, mem_unitSquareEdges_vert_iff]
    simp only [ih, Finset.mem_insert]
    by_cases h1 : q = p <;> by_cases h2 : q = p - intAxisPoint 2 0 1
    · exact False.elim (hne (h1.symm.trans h2))
    · subst h1; simp [hq, Ne.symm hne]
    · subst h2; simp [hq, hne]
    · have hp1 : p ≠ q := Ne.symm h1
      have hp2 : p - intAxisPoint 2 0 1 ≠ q := Ne.symm h2
      simp [h1, h2, hp1, hp2]

/-- Every edge of `planarSquareBoundary F` belongs to `(intLatticeGraph 2).edgeSet`. -/
public theorem planarSquareBoundary_subset_edgeSet (F : Finset (Fin 2 → ℤ)) :
    (planarSquareBoundary F : Set (Sym2 (Fin 2 → ℤ))) ⊆ (intLatticeGraph 2).edgeSet := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q F hq ih =>
    intro e he
    rw [Finset.mem_coe, planarSquareBoundary_insert_of_notMem hq, Finset.mem_symmDiff] at he
    rcases he with ⟨heq, _⟩ | ⟨heF, _⟩
    · obtain ⟨w, hwEq, _⟩ := unitSquareEdges_eq_walkEdgeXor q 0 1 (by decide)
      rw [hwEq] at heq
      exact w.edges_subset_edgeSet (walkEdgeXor_subset_edges w heq)
    · exact ih heF

/-- **Planar Cycle-Space Surjectivity**: every finite even-degree edge set $C$ of
`SimpleGraph.intLatticeGraph 2` equals `planarSquareBoundary F` for some finite set of unit squares
$F \subseteq \mathbb{Z}^2$. -/
public theorem exists_planarSquareBoundary_eq_of_even_edges (C : Finset (Sym2 (Fin 2 → ℤ)))
    (hsub : (C : Set (Sym2 (Fin 2 → ℤ))) ⊆ (intLatticeGraph 2).edgeSet)
    (heven : ∀ v : Fin 2 → ℤ, Even (C.filter (v ∈ ·)).card) :
    ∃ F : Finset (Fin 2 → ℤ), C = planarSquareBoundary F := by
  obtain ⟨L, hLsq, hCeq⟩ := exists_unitSquare_symmDiff_of_even_edges C hsub heven
  have hsq01 : ∀ (q : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j),
      unitSquareEdges q i j hij = unitSquareEdges q 0 1 (by decide) := by
    intro q i j hij; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
    · exact False.elim (hij rfl)
    · ext ed; rw [unitSquareEdges_def, unitSquareEdges_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [show q + intAxisPoint 2 1 1 + intAxisPoint 2 0 1 =
        q + intAxisPoint 2 0 1 + intAxisPoint 2 1 1 by ext t; simp [add_right_comm]]
      simp only [Sym2.eq_swap]; tauto
    · exact False.elim (hij rfl)
  rw [hCeq]; clear hCeq hsub heven
  induction L with
  | nil => exact ⟨∅, rfl⟩
  | cons S L ih =>
    obtain ⟨q, i, j, hij, rfl⟩ := hLsq S List.mem_cons_self
    obtain ⟨F', hF'⟩ := ih fun T hT ↦ hLsq T (List.mem_cons_of_mem _ hT)
    refine ⟨symmDiff {q} F', ?_⟩
    rw [List.foldr_cons, hsq01 q i j hij, hF', planarSquareBoundary_symmDiff,
      planarSquareBoundary_singleton]

/-- Local $4$-square constancy around an untouched vertex $u \in \mathbb{Z}^2$: if no edge of
`planarSquareBoundary F` contains $u$, then all four unit squares having $u$ as a corner share the
same membership in $F$ as $u$. -/
public theorem mem_iff_of_incident_disjoint_planarSquareBoundary {F : Finset (Fin 2 → ℤ)}
    {u q : Fin 2 → ℤ} (hinc : ∀ i : Fin 2, u i - 1 ≤ q i ∧ q i ≤ u i)
    (hdisj : ∀ e ∈ planarSquareBoundary F, u ∉ e) :
    q ∈ F ↔ u ∈ F := by
  have he_E : s(u, u + intAxisPoint 2 0 1) ∉ planarSquareBoundary F :=
    fun h ↦ hdisj _ h (Sym2.mem_mk_left _ _)
  have he_N : s(u, u + intAxisPoint 2 1 1) ∉ planarSquareBoundary F :=
    fun h ↦ hdisj _ h (Sym2.mem_mk_left _ _)
  have he_W : s(u - intAxisPoint 2 0 1, u - intAxisPoint 2 0 1 + intAxisPoint 2 0 1) ∉
      planarSquareBoundary F := fun h ↦
    hdisj _ h (by rw [sub_add_cancel]; exact Sym2.mem_mk_right _ _)
  rw [mem_planarSquareBoundary_horiz_iff] at he_E he_W
  rw [mem_planarSquareBoundary_vert_iff] at he_N
  have h0 := hinc 0; have h1 := hinc 1
  have hcases : q = u ∨ q = u - intAxisPoint 2 0 1 ∨ q = u - intAxisPoint 2 1 1 ∨
      q = u - intAxisPoint 2 0 1 - intAxisPoint 2 1 1 := by
    rcases (by omega : q 0 = u 0 ∨ q 0 = u 0 - 1) with hq0 | hq0
    · rcases (by omega : q 1 = u 1 ∨ q 1 = u 1 - 1) with hq1 | hq1
      · exact Or.inl (by ext i; fin_cases i <;> simp [hq0, hq1])
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hq0, hq1])))
    · rcases (by omega : q 1 = u 1 ∨ q 1 = u 1 - 1) with hq1 | hq1
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hq0, hq1]))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hq0, hq1])))
  rcases hcases with rfl | rfl | rfl | rfl <;> tauto

/-- **Constancy of Unit-Square Membership Along Untouched $*$-Connected Sets**: if
$S \subseteq \mathbb{Z}^2$ is $*$-preconnected and no edge of `planarSquareBoundary F` touches $S$,
then for any $u_1, u_2 \in S$ and any unit squares $q_1, q_2$ incident to $u_1, u_2$ respectively,
$q_1 \in F \iff q_2 \in F$. -/
public theorem mem_iff_of_starPreconnected_disjoint_planarSquareBoundary {F : Finset (Fin 2 → ℤ)}
    {S : Set (Fin 2 → ℤ)} (hS : ((intStarGraph 2).induce S).Preconnected)
    (hdisj : ∀ u ∈ S, ∀ e ∈ planarSquareBoundary F, u ∉ e)
    {u₁ u₂ q₁ q₂ : Fin 2 → ℤ} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hq₁ : ∀ i : Fin 2, u₁ i - 1 ≤ q₁ i ∧ q₁ i ≤ u₁ i)
    (hq₂ : ∀ i : Fin 2, u₂ i - 1 ≤ q₂ i ∧ q₂ i ≤ u₂ i) :
    q₁ ∈ F ↔ q₂ ∈ F := by
  have hwalk : ∀ {a b : ↥S} (p : ((intStarGraph 2).induce S).Walk a b),
      a.val ∈ F ↔ b.val ∈ F := by
    intro a b p; induction p with
    | nil => rfl
    | @cons x y _ hadj_s _ ih =>
      have hadj' : (intStarGraph 2).Adj x.val y.val := hadj_s
      let qm : Fin 2 → ℤ := fun i ↦ min (x.val i) (y.val i)
      have hqm_x : ∀ i : Fin 2, x.val i - 1 ≤ qm i ∧ qm i ≤ x.val i := fun i ↦ by
        have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj').le) i
        simp only [qm]; omega
      have hqm_y : ∀ i : Fin 2, y.val i - 1 ≤ qm i ∧ qm i ≤ y.val i := fun i ↦ by
        have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj').le) i
        simp only [qm]; omega
      exact (mem_iff_of_incident_disjoint_planarSquareBoundary hqm_x
          (hdisj x.val x.property)).symm.trans
        ((mem_iff_of_incident_disjoint_planarSquareBoundary hqm_y
          (hdisj y.val y.property)).trans ih)
  obtain ⟨p⟩ := hS ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  exact (mem_iff_of_incident_disjoint_planarSquareBoundary hq₁ (hdisj u₁ hu₁)).trans
    ((hwalk p).trans (mem_iff_of_incident_disjoint_planarSquareBoundary hq₂ (hdisj u₂ hu₂)).symm)

/-- The $(2R)^2$ unit squares tiling $[-R, R]^2$, indexed by lower-left corners
$q \in [-R, R - 1]^2$. -/
@[expose]
public def boxSquares (R : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)

/-- Definitional unfolding of `Combinatorics.Grid.boxSquares`. -/
public lemma boxSquares_def (R : ℕ) :
    boxSquares R = Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1) := rfl

public lemma mem_boxSquares_iff {R : ℕ} {q : Fin 2 → ℤ} :
    q ∈ boxSquares R ↔ ∀ i : Fin 2, -(R : ℤ) ≤ q i ∧ q i ≤ (R : ℤ) - 1 := by
  simp [boxSquares_def]

/-- Every unit square incident to a vertex $u$ strictly inside $(-R, R)^2$ ($\|u\|_\infty < R$)
belongs to `boxSquares R`. -/
public lemma mem_boxSquares_of_intLInfNorm_lt {R : ℕ} {u q : Fin 2 → ℤ}
    (hu : intLInfNorm u < R) (hinc : ∀ i : Fin 2, u i - 1 ≤ q i ∧ q i ≤ u i) :
    q ∈ boxSquares R := by
  rw [mem_boxSquares_iff]; intro i
  have hui : (u i).natAbs ≤ R - 1 := (natAbs_le_intLInfNorm u i).trans (by omega)
  have hqi := hinc i; omega

/-- Every edge of `planarSquareBoundary (boxSquares R)` lies on the outer perimeter
$\|v\|_\infty = R$ of $[-R, R]^2$. -/
public theorem intLInfNorm_eq_of_mem_planarSquareBoundary_boxSquares {R : ℕ}
    {e : Sym2 (Fin 2 → ℤ)} (he : e ∈ planarSquareBoundary (boxSquares R))
    {v : Fin 2 → ℤ} (hv : v ∈ e) :
    intLInfNorm v = R := by
  have hedge : e ∈ (intLatticeGraph 2).edgeSet :=
    planarSquareBoundary_subset_edgeSet (boxSquares R) he
  rcases e with ⟨a, b⟩
  change s(a, b) ∈ planarSquareBoundary (boxSquares R) at he
  change v ∈ s(a, b) at hv
  change s(a, b) ∈ (intLatticeGraph 2).edgeSet at hedge
  have hadj : (intLatticeGraph 2).Adj a b := hedge
  obtain ⟨i₀, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  let p : Fin 2 → ℤ := if a i₀ < b i₀ then a else b
  have hs_eq : s(a, b) = s(p, p + intAxisPoint 2 i₀ 1) := by
    dsimp only [p]; split_ifs with hlt
    · congr 1; ext j; by_cases hj : j = i₀
      · subst hj; simp only [Pi.add_apply, intAxisPoint_apply_self]
        simp only [← Int.natCast_natAbs] at habs; omega
      · have := heq j hj; simp [hj, this]
    · rw [Sym2.eq_swap]; congr 1; ext j; by_cases hj : j = i₀
      · subst hj; simp only [Pi.add_apply, intAxisPoint_apply_self]
        simp only [← Int.natCast_natAbs] at habs; omega
      · have := heq j hj; simp [hj, this]
  rw [hs_eq] at he hv
  fin_cases i₀
  · change s(p, p + intAxisPoint 2 0 1) ∈ planarSquareBoundary (boxSquares R) at he
    change v ∈ s(p, p + intAxisPoint 2 0 1) at hv
    rw [mem_planarSquareBoundary_horiz_iff, mem_boxSquares_iff, mem_boxSquares_iff,
      Fin.forall_fin_two, Fin.forall_fin_two] at he
    simp only [Pi.sub_apply, intAxisPoint_apply_self,
      intAxisPoint_apply_of_ne 2 1 (by decide : (0 : Fin 2) ≠ 1), sub_zero] at he
    have hp0 : -(R : ℤ) ≤ p 0 ∧ p 0 ≤ (R : ℤ) - 1 := by omega
    have hp1 : 1 ≤ R ∧ (p 1 = -(R : ℤ) ∨ p 1 = (R : ℤ)) := by omega
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · refine le_antisymm (intLInfNorm_le_iff.mpr (Fin.forall_fin_two.mpr ⟨by omega, by omega⟩)) ?_
      simpa [show (p 1).natAbs = R by omega] using natAbs_le_intLInfNorm p 1
    · refine le_antisymm (intLInfNorm_le_iff.mpr
        (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp; omega⟩)) ?_
      simpa [show (p 1).natAbs = R by omega] using
        natAbs_le_intLInfNorm (p + intAxisPoint 2 0 1) 1
  · change s(p, p + intAxisPoint 2 1 1) ∈ planarSquareBoundary (boxSquares R) at he
    change v ∈ s(p, p + intAxisPoint 2 1 1) at hv
    rw [mem_planarSquareBoundary_vert_iff, mem_boxSquares_iff, mem_boxSquares_iff,
      Fin.forall_fin_two, Fin.forall_fin_two] at he
    simp only [Pi.sub_apply, intAxisPoint_apply_self,
      intAxisPoint_apply_of_ne 2 1 (by decide : (1 : Fin 2) ≠ 0), sub_zero] at he
    have hp1 : -(R : ℤ) ≤ p 1 ∧ p 1 ≤ (R : ℤ) - 1 := by omega
    have hp0 : 1 ≤ R ∧ (p 0 = -(R : ℤ) ∨ p 0 = (R : ℤ)) := by omega
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · refine le_antisymm (intLInfNorm_le_iff.mpr (Fin.forall_fin_two.mpr ⟨by omega, by omega⟩)) ?_
      simpa [show (p 0).natAbs = R by omega] using natAbs_le_intLInfNorm p 0
    · refine le_antisymm (intLInfNorm_le_iff.mpr
        (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp; omega⟩)) ?_
      simpa [show (p 0).natAbs = R by omega] using
        natAbs_le_intLInfNorm (p + intAxisPoint 2 1 1) 0

end PlanarSquareCoboundary

section PuncturedOuterBoundary

private lemma even_card_planarSquareBoundary_filter {F : Finset (Fin 2 → ℤ)}
    (P : Sym2 (Fin 2 → ℤ) → Prop) [DecidablePred P]
    (hsq : ∀ q ∈ F, Even ((unitSquareEdges q 0 1 (by decide)).filter P).card) :
    Even ((planarSquareBoundary F).filter P).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q F hq ih =>
    rw [planarSquareBoundary_insert_of_notMem hq, even_card_filter_symmDiff]
    exact ⟨fun _ ↦ ih fun r hr ↦ hsq r (Finset.mem_insert_of_mem hr),
      fun _ ↦ hsq q (Finset.mem_insert_self q F)⟩

/-- Any finite nonempty subset $S \subseteq \mathbb{Z}^2$ has at least two distinct outer
nearest-neighbor boundary vertices in $S^c$. -/
private lemma exists_two_mem_outerVertexBoundary_compl {S : Set (Fin 2 → ℤ)}
    (hS : S.Finite) (hSne : S.Nonempty) :
    ∃ p₁ p₂ : Fin 2 → ℤ, p₁ ≠ p₂ ∧
      p₁ ∈ outerVertexBoundary S Sᶜ ∧ p₂ ∈ outerVertexBoundary S Sᶜ := by
  classical
  let T := hS.toFinset
  have hTne : T.Nonempty := hS.toFinset_nonempty.mpr hSne
  obtain ⟨xmin, hxminT, hxmin⟩ := T.exists_min_image (fun x ↦ x 0) hTne
  obtain ⟨xmax, hxmaxT, hxmax⟩ := T.exists_max_image (fun x ↦ x 0) hTne
  let p₁ := xmin - intAxisPoint 2 0 1
  let p₂ := xmax + intAxisPoint 2 0 1
  have hp₁_not : p₁ ∈ Sᶜ := fun hp₁S ↦ by
    have := hxmin p₁ (hS.mem_toFinset.mpr hp₁S); simp [p₁] at this
  have hp₂_not : p₂ ∈ Sᶜ := fun hp₂S ↦ by
    have := hxmax p₂ (hS.mem_toFinset.mpr hp₂S); simp [p₂] at this
  have hmin_le : xmin 0 ≤ xmax 0 := hxmin xmax hxmaxT
  have hne : p₁ ≠ p₂ := fun h ↦ by have := congr_fun h 0; simp [p₁, p₂] at this; omega
  have hadj₁ : (intLatticeGraph 2).Adj xmin p₁ := by
    have := (intLatticeGraph_adj_add_unit p₁ 0).symm
    simpa [p₁] using this
  exact ⟨p₁, p₂, hne,
    mem_outerVertexBoundary_iff.mpr ⟨hp₁_not, xmin, hS.mem_toFinset.mp hxminT, hadj₁⟩,
    mem_outerVertexBoundary_iff.mpr ⟨hp₂_not, xmax, hS.mem_toFinset.mp hxmaxT,
      intLatticeGraph_adj_add_unit xmax 0⟩⟩

/-- **Punctured Outer-Boundary $*$-Connectivity**: let $D \subseteq \mathbb{Z}^2$ be finite and
nearest-neighbor preconnected, set $B := \partial^{\mathrm{out}}_{C_\infty(D)} D$ and
$\overline{D} := D \cup B$, and assume $\partial^{\mathrm{in}}_{C_\infty(\overline{D})}
\overline{D} = B$. Then for every $z \in B$, $B \setminus \{z\}$ induces a preconnected subgraph
of `Combinatorics.Grid.intStarGraph 2`. -/
public theorem isPreconnected_intStarGraph_outerVertexBoundary_sdiff_singleton
    {D : Set (Fin 2 → ℤ)} (hD : D.Finite)
    (hDconn : ((intLatticeGraph 2).induce D).Preconnected)
    (hinner : innerVertexBoundary
      (D ∪ outerVertexBoundary D (infiniteComplComponent D))
      (infiniteComplComponent (D ∪ outerVertexBoundary D (infiniteComplComponent D))) =
        outerVertexBoundary D (infiniteComplComponent D))
    {z : Fin 2 → ℤ} (hz : z ∈ outerVertexBoundary D (infiniteComplComponent D)) :
    ((intStarGraph 2).induce
      (outerVertexBoundary D (infiniteComplComponent D) \ {z})).Preconnected := by
  classical
  let B := outerVertexBoundary D (infiniteComplComponent D)
  let Dbar := D ∪ B
  have hDne : D.Nonempty := by
    obtain ⟨_, u₀, hu₀, _⟩ := mem_outerVertexBoundary_iff.mp hz; exact ⟨u₀, hu₀⟩
  let U : Set (Fin 2 → ℤ) := (infiniteComplComponent D)ᶜ
  have hU_fin : U.Finite := finite_compl_infiniteComplComponent le_rfl hD
  have hU_pre : ((intLatticeGraph 2).induce U).Preconnected :=
    isPreconnected_intLatticeGraph_compl_infiniteComplComponent hDne hDconn
  have hUc_eq : Uᶜ = infiniteComplComponent D := compl_compl _
  have hB_eq : outerVertexBoundary U Uᶜ = B := by
    rw [hUc_eq, outerVertexBoundary_compl_infiniteComplComponent]
  -- Step 1: `Uᶜ \ {z}` is `intLatticeGraph 2`-preconnected.
  have hDbar_fin : Dbar.Finite := hD.union (finite_outerVertexBoundary hD _)
  have hExt_sub : infiniteComplComponent Dbar ⊆ Uᶜ \ {z} := fun w hw ↦
    ⟨hUc_eq.symm ▸ infiniteComplComponent_anti Set.subset_union_left hw, fun hwz ↦
      (infiniteComplComponent_subset_compl Dbar (hwz ▸ hw)) (Or.inr hz)⟩
  have hExt_pre := isPreconnected_intLatticeGraph_infiniteComplComponent le_rfl hDbar_fin
  have hExt_inf := infinite_infiniteComplComponent le_rfl hDbar_fin
  have hUcz_pre : ((intLatticeGraph 2).induce (Uᶜ \ {z})).Preconnected := by
    have hto_Ext : ∀ (w : Fin 2 → ℤ) (hw : w ∈ Uᶜ \ {z}),
        ∃ (e : Fin 2 → ℤ) (he : e ∈ infiniteComplComponent Dbar),
          ((intLatticeGraph 2).induce (Uᶜ \ {z})).Reachable ⟨w, hw⟩ ⟨e, hExt_sub he⟩ := by
      intro w hw
      let H : Set ↥(Uᶜ \ {z}) :=
        {y | ((intLatticeGraph 2).induce (Uᶜ \ {z})).Reachable ⟨w, hw⟩ y}
      let S : Set (Fin 2 → ℤ) := Subtype.val '' H
      by_cases hSinf : S.Infinite
      · have hBbar_fin : (infiniteComplComponent Dbar)ᶜ.Finite :=
          finite_compl_infiniteComplComponent le_rfl hDbar_fin
        have hex : ∃ x ∈ S, x ∉ (infiniteComplComponent Dbar)ᶜ := by
          by_contra! hall; exact hSinf (hBbar_fin.subset hall)
        obtain ⟨x, ⟨y, hyH, rfl⟩, hxnot⟩ := hex
        exact ⟨y.val, Set.notMem_compl_iff.mp hxnot, hyH⟩
      · exfalso
        have hSfin : S.Finite := Set.not_infinite.mp hSinf
        obtain ⟨p₁, p₂, hp12, hp₁B, hp₂B⟩ :=
          exists_two_mem_outerVertexBoundary_compl hSfin ⟨w, ⟨⟨w, hw⟩, Reachable.rfl, rfl⟩⟩
        have hex_p : ∃ p ∈ outerVertexBoundary S Sᶜ, p ≠ z :=
          if hpz : p₁ = z then ⟨p₂, hp₂B, hpz ▸ hp12.symm⟩ else ⟨p₁, hp₁B, hpz⟩
        obtain ⟨p, hpB, hpz⟩ := hex_p
        obtain ⟨hpSc, s, ⟨ys, hysH, rfl⟩, hadj_sp⟩ := mem_outerVertexBoundary_iff.mp hpB
        have hpU : p ∈ U := by
          by_contra hpUc
          have hpUcz : p ∈ Uᶜ \ {z} := ⟨hpUc, hpz⟩
          exact hpSc ⟨⟨p, hpUcz⟩, hysH.trans (Adj.reachable hadj_sp), rfl⟩
        have hsB : ys.val ∈ outerVertexBoundary D (infiniteComplComponent D) := by
          rw [← outerVertexBoundary_compl_infiniteComplComponent, ← hUc_eq]
          exact mem_outerVertexBoundary_iff.mpr
            ⟨ys.property.1, p, by simpa using hpU, hadj_sp.symm⟩
        rw [← hinner, mem_innerVertexBoundary_iff] at hsB
        obtain ⟨_, e, heExt, hadj_es⟩ := hsB
        have heS : infiniteComplComponent Dbar ⊆ S := fun e' he' ↦
          ⟨⟨e', hExt_sub he'⟩, hysH.trans ((Adj.reachable (show ((intLatticeGraph 2).induce
            (Uᶜ \ {z})).Adj ys ⟨e, hExt_sub heExt⟩ from hadj_es.symm)).trans
            ((hExt_pre ⟨e, heExt⟩ ⟨e', he'⟩).map (induceMono hExt_sub))), rfl⟩
        exact hExt_inf (hSfin.subset heS)
    intro x₁ x₂
    obtain ⟨e₁, he₁, hr₁⟩ := hto_Ext x₁.val x₁.property
    obtain ⟨e₂, he₂, hr₂⟩ := hto_Ext x₂.val x₂.property
    exact hr₁.trans (((hExt_pre ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).map (induceMono hExt_sub)).trans hr₂.symm)
  -- Step 2: Parity / square-coboundary contradiction on `B \ {z}` with box-flip at `z`.
  let G_Bz := (intStarGraph 2).induce (B \ {z})
  intro ⟨v₁, hv₁Bz⟩ ⟨v₂, hv₂Bz⟩
  have hv₁B_U : v₁ ∈ outerVertexBoundary U Uᶜ := by rw [hB_eq]; exact hv₁Bz.1
  have hv₂B_U : v₂ ∈ outerVertexBoundary U Uᶜ := by rw [hB_eq]; exact hv₂Bz.1
  obtain ⟨hv₁Uc, u₁, hu₁U, hadj₁⟩ := mem_outerVertexBoundary_iff.mp hv₁B_U
  obtain ⟨hv₂Uc, u₂, hu₂U, hadj₂⟩ := mem_outerVertexBoundary_iff.mp hv₂B_U
  by_contra hnotReach
  let Acut : Set (Sym2 (Fin 2 → ℤ)) :=
    {e | ∃ (u : Fin 2 → ℤ) (hu : u ∈ U) (v : Fin 2 → ℤ) (hv : v ∈ Uᶜ \ {z})
      (h : (intLatticeGraph 2).Adj u v), e = s(u, v) ∧
      G_Bz.Reachable ⟨v₁, hv₁Bz⟩
        ⟨v, ⟨by rw [← hB_eq]; exact mem_outerVertexBoundary_iff.mpr ⟨hv.1, u, hu, h⟩, hv.2⟩⟩}
  obtain ⟨pU⟩ := hU_pre ⟨u₂, hu₂U⟩ ⟨u₁, hu₁U⟩
  obtain ⟨pV⟩ := hUcz_pre ⟨v₁, hv₁Uc, hv₁Bz.2⟩ ⟨v₂, hv₂Uc, hv₂Bz.2⟩
  let wU : (intLatticeGraph 2).Walk u₂ u₁ := pU.map (Embedding.induce U).toHom
  let wV : (intLatticeGraph 2).Walk v₁ v₂ := pV.map (Embedding.induce (Uᶜ \ {z})).toHom
  let w : (intLatticeGraph 2).Walk u₁ u₁ :=
    Walk.cons hadj₁ (wV.append (Walk.cons hadj₂.symm wU))
  have hz_not_supp : z ∉ w.support := by
    have hz_U : z ∈ outerVertexBoundary U Uᶜ := by rw [hB_eq]; exact hz
    have hz_notU : z ∉ U := (mem_outerVertexBoundary_iff.mp hz_U).1
    simp only [w, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
    rintro (hEq | hV | hEq | hU_mem)
    · exact hz_notU (hEq ▸ hu₁U)
    · change z ∈ (Walk.map _ pV).support at hV
      rw [Walk.support_map, List.mem_map] at hV
      obtain ⟨⟨_, _, hne⟩, _, hEq⟩ := hV; exact hne hEq
    · exact hv₂Bz.2 hEq.symm
    · change z ∈ (Walk.map _ pU).support at hU_mem
      rw [Walk.support_map, List.mem_map] at hU_mem
      obtain ⟨⟨_, hxU⟩, _, hEq⟩ := hU_mem; exact hz_notU (hEq ▸ hxU)
  obtain ⟨C, hCw⟩ : ∃ C : Finset (Sym2 (Fin 2 → ℤ)), C = walkEdgeXor w := ⟨walkEdgeXor w, rfl⟩
  have hC_Acut : C.filter (· ∈ Acut) = {s(u₁, v₁)} := by
    have hnot_rest : ∀ e ∈ walkEdgeXor (wV.append (Walk.cons hadj₂.symm wU)), e ∉ Acut := by
      intro e he ⟨u, huU, v, hvUcz, _, hEq, hreach⟩
      have he_mem := walkEdgeXor_subset_edges _ he
      rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he_mem
      rcases he_mem with heV | rfl | heU
      · have hu_s : u ∈ (Walk.map _ pV).support :=
          Walk.fst_mem_support_of_mem_edges wV (hEq ▸ heV)
        rw [Walk.support_map, List.mem_map] at hu_s
        obtain ⟨⟨_, hxUc, _⟩, _, rfl⟩ := hu_s; exact hxUc huU
      · rw [Sym2.eq_swap, Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnotReach hreach
        · exact hvUcz.1 hu₂U
      · have hv_s : v ∈ (Walk.map _ pU).support :=
          Walk.snd_mem_support_of_mem_edges wU (hEq ▸ heU)
        rw [Walk.support_map, List.mem_map] at hv_s
        obtain ⟨⟨_, hxU⟩, _, rfl⟩ := hv_s; exact hvUcz.1 hxU
    have he₁_A : s(u₁, v₁) ∈ Acut :=
      ⟨u₁, hu₁U, v₁, ⟨hv₁Uc, hv₁Bz.2⟩, hadj₁, rfl, Reachable.rfl⟩
    rw [hCw]; ext e; simp only [w, walkEdgeXor_cons, Finset.mem_filter, Finset.mem_symmDiff,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (·.1) (fun h ↦ False.elim (hnot_rest e h.1 h2)),
      fun h ↦ by subst h; exact ⟨Or.inl ⟨rfl, fun hr ↦ hnot_rest _ hr he₁_A⟩, he₁_A⟩⟩
  obtain ⟨F, hCF⟩ := exists_planarSquareBoundary_eq_of_even_edges C
    (fun _ he ↦ w.edges_subset_edgeSet (walkEdgeXor_subset_edges w (hCw ▸ he)))
    (fun v ↦ hCw ▸ (even_card_filter_walkEdgeXor_iff w v).mpr Iff.rfl)
  have hz_disj : ∀ e ∈ planarSquareBoundary F, z ∉ e := by
    rw [← hCF, hCw]; intro e he hze; obtain ⟨a, b⟩ := e
    rw [Sym2.mem_iff] at hze; rcases hze with rfl | rfl
    · exact hz_not_supp (Walk.fst_mem_support_of_mem_edges w (walkEdgeXor_subset_edges w he))
    · exact hz_not_supp (Walk.snd_mem_support_of_mem_edges w (walkEdgeXor_subset_edges w he))
  obtain ⟨R, hR_lt⟩ : ∃ R : ℕ, ∀ x ∈ insert z U, intLInfNorm x < R :=
    ⟨(hU_fin.insert z).toFinset.sup intLInfNorm + 1, fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup ((hU_fin.insert z).mem_toFinset.mpr hx))⟩
  obtain ⟨F', hz_not_inc, hF'_Acut⟩ : ∃ F' : Finset (Fin 2 → ℤ),
      (∀ q ∈ F', ¬ (∀ i : Fin 2, z i - 1 ≤ q i ∧ q i ≤ z i)) ∧
      (planarSquareBoundary F').filter (· ∈ Acut) = C.filter (· ∈ Acut) := by
    refine ⟨if z ∈ F then symmDiff F (boxSquares R) else F, fun q hqF' hinc ↦ ?_, ?_⟩
    · have hq_iff := mem_iff_of_incident_disjoint_planarSquareBoundary hinc hz_disj
      have hq_box := mem_boxSquares_of_intLInfNorm_lt (hR_lt z (Set.mem_insert z U)) hinc
      split_ifs at hqF' with hzF
      · rw [Finset.mem_symmDiff] at hqF'
        exact hqF'.elim (fun h ↦ h.2 hq_box) (fun h ↦ h.2 (hq_iff.mpr hzF))
      · exact hzF (hq_iff.mp hqF')
    · rw [hCF]; split_ifs with hzF
      · rw [planarSquareBoundary_symmDiff]
        ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff]
        refine and_congr_left fun ⟨u, huU, _, _, _, hEq, _⟩ ↦ ?_
        have hnot_box : e ∉ planarSquareBoundary (boxSquares R) := fun hbox ↦ by
          have := intLInfNorm_eq_of_mem_planarSquareBoundary_boxSquares hbox
            (hEq ▸ Sym2.mem_mk_left u _)
          have := hR_lt u (Set.mem_insert_of_mem z huU); omega
        simp [hnot_box]
      · rfl
  have hF'_even : Even ((planarSquareBoundary F').filter (· ∈ Acut)).card := by
    refine even_card_planarSquareBoundary_filter (· ∈ Acut) fun q hqF' ↦ ?_
    obtain ⟨wsq, hwsqEq, _⟩ := unitSquareEdges_eq_walkEdgeXor q 0 1 (by decide)
    have hq_not_z : ∀ ed ∈ unitSquareEdges q 0 1 (by decide), z ∉ ed := fun ed hed hzed ↦
      hz_not_inc q hqF' fun i ↦ by
        rcases coord_of_mem_unitSquareEdges hed hzed i with h1 | h1 <;> omega
    by_cases hhit : ∃ ed ∈ unitSquareEdges q 0 1 (by decide), ed ∈ Acut
    · obtain ⟨ed₀, hed₀, u₀, hu₀U, v₀, hv₀Ucz, hadj₀, rfl, hreach₀⟩ := hhit
      have hfilt_eq : (unitSquareEdges q 0 1 (by decide)).filter (· ∈ Acut) =
          (unitSquareEdges q 0 1 (by decide)).filter (· ∈ edgeCut U Uᶜ) := by
        ext ed; simp only [Finset.mem_filter]
        refine and_congr_right fun hed ↦
          ⟨fun ⟨u, hu, v, hv, h, hEq, _⟩ ↦ mem_edgeCut_iff.mpr ⟨u, hu, v, hv.1, h, hEq⟩,
            fun hcut ↦ ?_⟩
        obtain ⟨u, huU, v, hvUc, hadj, rfl⟩ := mem_edgeCut_iff.mp hcut
        have hvz : v ≠ z := fun hvz ↦ hq_not_z _ hed (hvz ▸ Sym2.mem_mk_right u v)
        refine ⟨u, huU, v, ⟨hvUc, hvz⟩, hadj, rfl, hreach₀.trans ?_⟩
        by_cases hvv : v₀ = v
        · subst hvv; exact Reachable.rfl
        · have hle : intLInfDist v₀ v ≤ 1 := intLInfDist_le_iff.mpr fun t ↦ by
            rcases coord_of_mem_unitSquareEdges hed₀ (Sym2.mem_mk_right _ _) t with h1 | h1 <;>
              rcases coord_of_mem_unitSquareEdges hed (Sym2.mem_mk_right _ _) t with h2 | h2 <;>
                (rw [h1, h2]; omega)
          have hne0 : intLInfDist v₀ v ≠ 0 := fun h ↦ hvv (intLInfDist_eq_zero_iff.mp h)
          exact Adj.reachable (show (intStarGraph 2).Adj v₀ v from
            intStarGraph_adj_iff.mpr (Nat.le_antisymm hle (Nat.pos_of_ne_zero hne0)))
      rw [hfilt_eq, hwsqEq]
      exact (even_card_filter_walkEdgeXor_edgeCut wsq).mpr Iff.rfl
    · push Not at hhit; rw [Finset.filter_eq_empty_iff.mpr hhit]; simp
  rw [hF'_Acut, hC_Acut, Finset.card_singleton] at hF'_even
  exact absurd hF'_even (by decide)

end PuncturedOuterBoundary

end Combinatorics.Grid
