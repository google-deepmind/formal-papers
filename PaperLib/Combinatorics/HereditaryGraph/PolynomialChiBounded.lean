/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded

/-!
# Polynomial $\chi$-Boundedness and the Esperet–Gyárfás–Sumner Conjecture for Forests

This module extends `PaperLib.Combinatorics.HereditaryGraph.ChiBounded` with polynomial
$\chi$-boundedness (`SimpleGraph.IsPolyChiBoundedFor`), the open Polynomial Gyárfás–Sumner /
Esperet Conjecture for forests (`SimpleGraph.EsperetForestConjecture`), and the embedding of every
forest as an induced subgraph of a tree (`SimpleGraph.isIndContained_tree_of_isAcyclic`),
establishing the equivalence between the tree and forest formulations of the Gyárfás–Sumner
Conjecture.

## Main declarations

- `SimpleGraph.IsPolyChiBoundedFor`, `SimpleGraph.isPolyChiBoundedFor_def`,
  `SimpleGraph.IsPolyChiBoundedFor.isChiBoundedFor`,
  `SimpleGraph.IsPolyChiBoundedFor.mono_left`,
  `SimpleGraph.IsPolyChiBoundedFor.congr_left`.
- `SimpleGraph.EsperetForestConjecture`, `SimpleGraph.esperetForestConjecture_def`,
  `SimpleGraph.EsperetForestConjecture.isPolyChiBoundedFor`,
  `SimpleGraph.EsperetForestConjecture.gyarfasSumnerConjecture`.
- `SimpleGraph.isIndContained_tree_of_isAcyclic`,
  `SimpleGraph.gyarfasSumnerConjecture_iff_forest`.
- `SimpleGraph.isPolyChiBoundedFor_top_fin_two`: $K_2$ is polynomially $\chi$-bounded.

## References

* Alex Scott, Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of
  radius two and a complete multipartite graph*, arXiv:2202.05557 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

section PolyChiBounded

variable {W W₁ W₂ : Type*}

/-- A graph `H` defines a **polynomially $\chi$-bounded** hereditary class if there exists a
nonnegative-coefficient integer polynomial `f : Polynomial ℕ` such that every finite
induced-`H`-free graph `G` satisfies $\chi(G) \le f(\omega(G))$. -/
def IsPolyChiBoundedFor (H : SimpleGraph W) : Prop :=
  ∃ f : Polynomial ℕ, H.IsChiBoundedForWith (fun ω ↦ f.eval ω)

/-- Definitional characterization of `SimpleGraph.IsPolyChiBoundedFor`. -/
lemma isPolyChiBoundedFor_def (H : SimpleGraph W) :
    H.IsPolyChiBoundedFor ↔ ∃ f : Polynomial ℕ, H.IsChiBoundedForWith (fun ω ↦ f.eval ω) :=
  Iff.rfl

/-- Every polynomially $\chi$-bounded graph is $\chi$-bounded. -/
theorem IsPolyChiBoundedFor.isChiBoundedFor {H : SimpleGraph W} (hH : H.IsPolyChiBoundedFor) :
    H.IsChiBoundedFor := by
  obtain ⟨f, hf⟩ := hH
  exact ⟨fun ω ↦ f.eval ω, hf⟩

/-- If `H₁` is an induced subgraph of `H₂` and `H₂` is polynomially $\chi$-bounded, then so is
`H₁`. -/
theorem IsPolyChiBoundedFor.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₂ : H₂.IsPolyChiBoundedFor) (h : H₁ ⊴ H₂) : H₁.IsPolyChiBoundedFor := by
  obtain ⟨f, hf⟩ := hH₂
  exact ⟨f, hf.mono_left h⟩

/-- Isomorphic forbidden graphs are polynomially $\chi$-bounded together. -/
theorem IsPolyChiBoundedFor.congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsPolyChiBoundedFor ↔ H₂.IsPolyChiBoundedFor :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

end PolyChiBounded

section EsperetForestConjecture

/-- **Polynomial Gyárfás–Sumner / Esperet Conjecture for forests:** for every finite forest `H`
(`H.IsAcyclic`), there exists a polynomial `f : Polynomial ℕ` such that every finite
induced-`H`-free graph `G` satisfies $\chi(G) \le f(\omega(G))$.

Literature: A. Gyárfás (1973), D. P. Sumner (1981), and L. Esperet (2017, Habilitation thesis,
Université Grenoble Alpes, p. 24). -/
def EsperetForestConjecture : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic → H.IsPolyChiBoundedFor

/-- Definitional characterization of `SimpleGraph.EsperetForestConjecture`. -/
lemma esperetForestConjecture_def :
    EsperetForestConjecture ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic → H.IsPolyChiBoundedFor :=
  Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.EsperetForestConjecture`. -/
theorem EsperetForestConjecture.isPolyChiBoundedFor {W : Type*} [Finite W] {H : SimpleGraph W}
    (hE : EsperetForestConjecture) (hH : H.IsAcyclic) : H.IsPolyChiBoundedFor := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let iso : H.comap e.symm ≃g H := Iso.comap e.symm H
  have hacyc : (H.comap e.symm).IsAcyclic := fun _ c hc ↦
    hH (c.map iso.toHom) (hc.map iso.injective)
  exact (IsPolyChiBoundedFor.congr_left iso).mp (hE (Fin (Nat.card W)) (H.comap e.symm) hacyc)

/-- `SimpleGraph.EsperetForestConjecture` implies `SimpleGraph.GyarfasSumnerConjecture`. -/
theorem EsperetForestConjecture.gyarfasSumnerConjecture (hE : EsperetForestConjecture) :
    GyarfasSumnerConjecture := by
  rw [gyarfasSumnerConjecture_def]
  intro W _ T hT
  exact (hE W T hT.isAcyclic).isChiBoundedFor

end EsperetForestConjecture

section ForestToTree

private def forestApexTree {W : Type*} (H : SimpleGraph W)
    (rep : H.ConnectedComponent → W) : SimpleGraph (Option W) where
  Adj u v :=
    match u, v with
    | none, some w => w = rep (H.connectedComponentMk w)
    | some w, none => w = rep (H.connectedComponentMk w)
    | some w₁, some w₂ => H.Adj w₁ w₂
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some w => exact H.loopless.irrefl w h⟩

private def forestApexHom {W : Type*} (H : SimpleGraph W) (rep : H.ConnectedComponent → W) :
    H →g forestApexTree H rep :=
  ⟨some, fun hadj ↦ hadj⟩

private lemma reachable_of_walk_avoids_none {W : Type*} {H : SimpleGraph W}
    {rep : H.ConnectedComponent → W} {u v : Option W}
    (p : (forestApexTree H rep).Walk u v) (hnone : none ∉ p.support) :
    ∀ {a b : W}, u = some a → v = some b → H.Reachable a b := by
  induction p with
  | nil =>
    intro a b ha hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    exact Reachable.refl a
  | @cons x y z hxy q ih =>
    intro a b hx hz
    subst hx
    cases y with
    | none =>
      exfalso
      exact hnone (by simp [Walk.support_cons])
    | some w =>
      have hnone' : none ∉ q.support := fun h ↦ hnone (by simp [Walk.support_cons, h])
      have hstep : H.Adj a w := hxy
      exact hstep.reachable.trans (ih hnone' rfl hz)

private lemma walk_lift_to_forest_aux {W : Type*} {H : SimpleGraph W}
    {rep : H.ConnectedComponent → W} {u v : Option W}
    (p : (forestApexTree H rep).Walk u v) (hnone : none ∉ p.support) :
    ∀ {a b : W}, u = some a → v = some b →
      ∃ q : H.Walk a b,
        q.support.map some = p.support ∧
        q.edges.map (Sym2.map some) = p.edges ∧
        q.length = p.length := by
  induction p with
  | nil =>
    intro a b ha hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    exact ⟨Walk.nil, by simp [ha.symm], by simp, rfl⟩
  | @cons x y z hxy q ih =>
    intro a b hx hz
    subst hx
    cases y with
    | none =>
      exfalso
      exact hnone (by simp [Walk.support_cons])
    | some w =>
      have hnone' : none ∉ q.support := fun h ↦ hnone (by simp [Walk.support_cons, h])
      obtain ⟨q', hsup, hed, hlen⟩ := ih hnone' rfl hz
      have hstep : H.Adj a w := hxy
      refine ⟨Walk.cons hstep q', ?_, ?_, ?_⟩
      · simp [Walk.support_cons, hsup]
      · simp [Walk.edges_cons, hed]
      · simp [hlen]

/-- Every forest `H` on `W` embeds as an induced subgraph of a tree on `Option W`, obtained by
joining a fresh apex vertex to one chosen representative of each connected component of `H`. -/
theorem isIndContained_tree_of_isAcyclic {W : Type*} {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∃ T : SimpleGraph (Option W), T.IsTree ∧ H ⊴ T := by
  classical
  let rep : H.ConnectedComponent → W := fun c ↦ c.exists_rep.choose
  have hrep : ∀ c : H.ConnectedComponent, H.connectedComponentMk (rep c) = c :=
    fun c ↦ c.exists_rep.choose_spec
  let T : SimpleGraph (Option W) := forestApexTree H rep
  have hreach_some : ∀ {a b : W}, H.Reachable a b → T.Reachable (some a) (some b) := by
    intro a b h
    obtain ⟨p⟩ := h
    exact ⟨p.map (forestApexHom H rep)⟩
  have hconn : T.Connected := by
    have hto_none : ∀ u : Option W, T.Reachable u none := by
      rintro (_ | w)
      · exact Reachable.refl none
      · let r := rep (H.connectedComponentMk w)
        have hwr : H.Reachable w r :=
          ConnectedComponent.exact (hrep (H.connectedComponentMk w)).symm
        have hrn : T.Adj (some r) none := by
          change r = rep (H.connectedComponentMk r)
          rw [hrep]
        exact (hreach_some hwr).trans hrn.reachable
    exact
      { preconnected := fun u v ↦ (hto_none u).trans (hto_none v).symm
        nonempty := ⟨none⟩ }
  have hacyc : T.IsAcyclic := by
    intro u c hc
    by_cases hmem : none ∈ c.support
    · let c' := c.rotate none hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hne_end : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
      have hlen : 3 ≤ c'.length := hc'.three_le_length
      cases hc'eq : c' with
      | nil => simp [hc'eq] at hlen
      | @cons _ x _ hnx q =>
        cases x with
        | none => exact T.loopless.irrefl none hnx
        | some a =>
          cases hqrev : q.reverse with
          | @cons _ y _ hny r_rev =>
            cases y with
            | none => exact T.loopless.irrefl none hny
            | some b =>
              have hq_eq : q = r_rev.reverse.append (Walk.cons hny.symm Walk.nil) := by
                have h1 := congrArg Walk.reverse hqrev
                simp only [Walk.reverse_reverse, Walk.reverse_cons] at h1
                exact h1
              have hsn : c'.snd = some a := by simp [hc'eq]
              have hpen : c'.penultimate = some b := by
                rw [← Walk.snd_reverse, hc'eq, Walk.reverse_cons, hqrev, Walk.cons_append]
                simp
              have hab_ne : a ≠ b := fun heq ↦ hne_end (by rw [hsn, hpen, heq])
              have ha_rep : a = rep (H.connectedComponentMk a) := hnx
              have hb_rep : b = rep (H.connectedComponentMk b) := hny
              have hcomp_ne : H.connectedComponentMk a ≠ H.connectedComponentMk b := by
                intro hcomp
                apply hab_ne
                rw [ha_rep, hb_rep, hcomp]
              have hnone_not_in_r : none ∉ r_rev.reverse.support := by
                intro hmem_r
                have hnodup : c'.support.tail.Nodup := hc'.support_nodup
                have htail : c'.support.tail =
                    r_rev.reverse.support ++ [none] := by
                  rw [hc'eq, Walk.support_cons, List.tail_cons, hq_eq, Walk.support_append]
                  simp
                rw [htail, List.nodup_append] at hnodup
                exact hnodup.2.2 none hmem_r none (by simp) rfl
              have hreach_ab : H.Reachable a b :=
                reachable_of_walk_avoids_none r_rev.reverse hnone_not_in_r rfl rfl
              exact hcomp_ne (ConnectedComponent.sound hreach_ab)
    · cases u with
      | none => exact hmem c.start_mem_support
      | some a =>
        obtain ⟨q, hsup, hed, hlen⟩ := walk_lift_to_forest_aux c hmem rfl rfl
        have hq_sup_nodup : q.support.tail.Nodup := by
          have h1 : (q.support.map some).tail.Nodup := hsup.symm ▸ hc.support_nodup
          rw [← List.map_tail] at h1
          exact h1.of_map some
        have hq_edges_nodup : q.edges.Nodup :=
          (hed.symm ▸ hc.edges_nodup).of_map (Sym2.map some)
        have hq_len : 3 ≤ q.length := by rw [hlen]; exact hc.three_le_length
        have hq_cyc : q.IsCycle :=
          { edges_nodup := hq_edges_nodup
            ne_nil := fun hnil ↦ by
              have h0 : q.length = 0 := by rw [hnil, Walk.length_nil]
              omega
            support_nodup := hq_sup_nodup }
        exact hH q hq_cyc
  refine ⟨T, ⟨hconn, hacyc⟩, ⟨⟨⟨some, Option.some_injective W⟩, fun {u v} ↦ Iff.rfl⟩⟩⟩

/-- The Gyárfás–Sumner Conjecture for finite trees is equivalent to the Gyárfás–Sumner Conjecture
for all finite forests. -/
theorem gyarfasSumnerConjecture_iff_forest :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic → H.IsChiBoundedFor := by
  rw [gyarfasSumnerConjecture_def]
  refine ⟨fun hGS W _ H hH ↦ ?_, fun hF W _ T hT ↦ hF W T hT.isAcyclic⟩
  obtain ⟨T, hT, hHT⟩ := isIndContained_tree_of_isAcyclic hH
  exact (hGS (Option W) T hT).mono_left hHT

end ForestToTree

section Examples

/-- $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is polynomially $\chi$-bounded (by the polynomial $X$). -/
theorem isPolyChiBoundedFor_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsPolyChiBoundedFor :=
  ⟨Polynomial.X, isChiBoundedForWith_top_fin_two.mono_right (fun ω ↦ by simp)⟩

end Examples

end SimpleGraph
