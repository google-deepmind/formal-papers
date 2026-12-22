module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.ModelTheory.Fraisse.NesetrilRodl
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort

/-!
# Clique-Preserving Edge-Ramsey Graphs (Nešetřil–Rödl)

This module formalizes the Nešetřil–Rödl clique-preserving edge-Ramsey theorem for finite simple
graphs purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without
axiomatizing external pillars or introducing auxiliary extension axioms:

1. For every $k \in \mathbb{N}$ and every pair of finite $K_k$-free simple graphs $H_0, H_1$ (and,
   more generally, every finite nonempty family $(H_i)_{i \in \kappa}$ of finite $K_k$-free
   simple graphs), there exists a finite $K_k$-free simple graph $F$ satisfying
   `F.IsEdgeRamsey₂ H₀ H₁` (respectively `F.IsEdgeRamsey H`).
2. As an immediate consequence via disjoint graph sums, for any finite nonempty family of finite
   graphs $(H_i)_{i \in \kappa}$ there exists a finite edge-Ramsey host graph $F$ whose clique
   number equals $\max_{i \in \kappa} \omega(H_i)$
   (`SimpleGraph.exists_cliqueNum_eq_isEdgeRamsey₂` and
   `SimpleGraph.exists_cliqueNum_eq_isEdgeRamsey`).

Rather than calling an external linear extension lemma on the final partite structure, we work in
the relational language with two binary relations (`lt` and `adj`), maintain an explicit
`GoodPartite` invariant (symmetry, irreflexivity, `lt`-orientation of edges, strict order
preservation along the $N$-partite projection $\pi$, and $K_k$-freeness for $k \ge 3$) across the
base structure and every step of `PaperLib.FirstOrder.Language.exists_relational_partite_lemma`,
and obtain the clique-preserving edge-Ramsey host graph directly from the relational partition
arrow.

## Main declarations

- `SimpleGraph.exists_cliqueFree_isEdgeRamsey₂`: two-color clique-preserving edge-Ramsey theorem.
- `SimpleGraph.exists_cliqueFree_isEdgeRamsey`: multicolor clique-preserving edge-Ramsey theorem.
- `SimpleGraph.exists_cliqueNum_eq_isEdgeRamsey₂`: exact clique-number-preserving two-color
  edge-Ramsey theorem.
- `SimpleGraph.exists_cliqueNum_eq_isEdgeRamsey`: exact clique-number-preserving multicolor
  edge-Ramsey theorem.
- `SimpleGraph.exists_nontrivial_cliqueFree_isEdgeRamsey₂_witness`: nontrivial separation and
  sharpness witnesses.

## References

* Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, Jonathan Rollin, *Ramsey Equivalence for
  Asymmetric Pairs of Graphs*, arXiv:2206.03898 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open FirstOrder Language Structure PaperLib.FirstOrder.Language

/-! ### 1. Relational Graph Language, `GoodPartite` Invariant, and Gluing -/

section RelationalSetup

private inductive GraphRel : ℕ → Type
  | lt : GraphRel 2
  | adj : GraphRel 2

private abbrev graphRelLang : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, GraphRel⟩

private lemma graphRelLang_isRelational : graphRelLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private def graphRelMap {P : Type} (instP : graphRelLang.Structure P) {n : ℕ}
    (R : GraphRel n) (x : Fin n → P) : Prop :=
  @FirstOrder.Language.Structure.RelMap graphRelLang P instP n R x

@[instance_reducible]
private def graphFinTwoStructure : graphRelLang.Structure (Fin 2) where
  funMap {_} f := isEmptyElim f
  RelMap {_} R x :=
    match R with
    | .lt => x 0 < x 1
    | .adj => x 0 ≠ x 1

@[instance_reducible]
private def simpleGraphStructure {U : Type} [Fintype U] (B : SimpleGraph U) :
    graphRelLang.Structure U where
  funMap {_} f := isEmptyElim f
  RelMap {_} R x :=
    match R with
    | .lt => Fintype.equivFin U (x 0) < Fintype.equivFin U (x 1)
    | .adj => B.Adj (x 0) (x 1)

private def embComp {L : Language.{0, 0}} {M N P : Type}
    {instM : L.Structure M} {instN : L.Structure N} {instP : L.Structure P}
    (g : @Language.Embedding L N P instN instP)
    (f : @Language.Embedding L M N instM instN) :
    @Language.Embedding L M P instM instP :=
  @Language.Embedding.mk L M P instM instP ⟨g ∘ f, g.injective.comp f.injective⟩
    (fun {n} fn x ↦ by
      change g (f (instM.funMap fn x)) = instP.funMap fn (g ∘ (f ∘ x))
      rw [@Language.Embedding.map_fun L M N instM instN f n fn x,
        @Language.Embedding.map_fun L N P instN instP g n fn (f ∘ x)])
    (fun {n} R x ↦ by
      change instP.RelMap R (g ∘ (f ∘ x)) ↔ instM.RelMap R x
      rw [@Language.Embedding.map_rel L N P instN instP g n R (f ∘ x),
        @Language.Embedding.map_rel L M N instM instN f n R x])

private def embRefl (L : Language.{0, 0}) (M : Type) (instM : L.Structure M) :
    @Language.Embedding L M M instM instM :=
  @Language.Embedding.mk L M M instM instM ⟨id, Function.injective_id⟩
    (fun {_} _ _ ↦ rfl) (fun {_} _ _ ↦ Iff.rfl)

private lemma embExt {L : Language.{0, 0}} {M N : Type}
    {instM : L.Structure M} {instN : L.Structure N}
    {f g : @Language.Embedding L M N instM instN} (h : ∀ x : M, f x = g x) : f = g :=
  @Language.Embedding.ext L M N instM instN f g h

private def toSimpleGraph (P : Type) [instP : graphRelLang.Structure P] : SimpleGraph P where
  Adj u v := u ≠ v ∧ (graphRelMap instP GraphRel.adj ![u, v] ∨
    graphRelMap instP GraphRel.adj ![v, u])
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private structure GoodPartite (P : Type) (instP : graphRelLang.Structure P)
    (N : ℕ) (π : P → Fin N) (k : ℕ) : Prop where
  adj_symm : ∀ u v : P, graphRelMap instP GraphRel.adj ![u, v] →
    graphRelMap instP GraphRel.adj ![v, u]
  adj_irrefl : ∀ u : P, ¬ graphRelMap instP GraphRel.adj ![u, u]
  adj_lt : ∀ u v : P, graphRelMap instP GraphRel.adj ![u, v] →
    graphRelMap instP GraphRel.lt ![u, v] ∨ graphRelMap instP GraphRel.lt ![v, u]
  lt_π : ∀ u v : P, graphRelMap instP GraphRel.lt ![u, v] → π u < π v
  cliqueFree : (@toSimpleGraph P instP).CliqueFree k

private lemma GoodPartite.adj_iff {P : Type} {instP : graphRelLang.Structure P}
    {N : ℕ} {π : P → Fin N} {k : ℕ} (h : GoodPartite P instP N π k) {u v : P} :
    (@toSimpleGraph P instP).Adj u v ↔ graphRelMap instP GraphRel.adj ![u, v] := by
  refine ⟨fun ⟨_, huv⟩ ↦ huv.elim id (h.adj_symm v u), fun huv ↦ ?_⟩
  exact ⟨fun heq ↦ h.adj_irrefl v (heq ▸ huv), Or.inl huv⟩

private lemma fun_fin2_eq {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma emb_map_rel_pair {M N : Type}
    {instM : graphRelLang.Structure M} {instN : graphRelLang.Structure N}
    (f : @Language.Embedding graphRelLang M N instM instN)
    (R : GraphRel 2) (a b : M) :
    graphRelMap instN R ![f a, f b] ↔ graphRelMap instM R ![a, b] := by
  have hcomp : (f : M → N) ∘ ![a, b] = ![f a, f b] := fun_fin2_eq _
  rw [← hcomp]
  exact @Language.Embedding.map_rel graphRelLang M N instM instN f 2 R ![a, b]

private def edgeToFinTwoEmb {U : Type} [Fintype U] (B : SimpleGraph U) {u v : U}
    (huv : B.Adj u v) (hlt : Fintype.equivFin U u < Fintype.equivFin U v) :
    @Language.Embedding graphRelLang (Fin 2) U graphFinTwoStructure (simpleGraphStructure B) :=
  @Language.Embedding.mk graphRelLang (Fin 2) U graphFinTwoStructure (simpleGraphStructure B)
    ⟨fun i ↦ if i = 0 then u else v, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [rfl, (huv.ne hij).elim, (huv.ne hij.symm).elim, rfl]⟩
    (fun {_} fn ↦ isEmptyElim fn)
    (fun {n} R x ↦ by
      have hrel : ∀ (R' : GraphRel n) (y : Fin n → Fin 2),
          @RelMap graphRelLang U (simpleGraphStructure B) n R'
            ((fun i ↦ if i = 0 then u else v) ∘ y) ↔
          @RelMap graphRelLang (Fin 2) graphFinTwoStructure n R' y := by
        intro R' y
        cases R' with
        | lt =>
          change (Fintype.equivFin U (if y 0 = 0 then u else v) <
            Fintype.equivFin U (if y 1 = 0 then u else v)) ↔ y 0 < y 1
          rcases fin2_cases (y 0) with hx0 | hx0 <;> rcases fin2_cases (y 1) with hx1 | hx1
          · simp [hx0, hx1]
          · simpa [hx0, hx1] using hlt
          · simpa [hx0, hx1] using le_of_lt hlt
          · simp [hx0, hx1]
        | adj =>
          change B.Adj (if y 0 = 0 then u else v) (if y 1 = 0 then u else v) ↔ y 0 ≠ y 1
          rcases fin2_cases (y 0) with hx0 | hx0 <;> rcases fin2_cases (y 1) with hx1 | hx1
          · simp [hx0, hx1]
          · simpa [hx0, hx1] using huv
          · simpa [hx0, hx1] using huv.symm
          · simp [hx0, hx1]
      exact hrel R x)

private lemma glue_rel_iff {L : Language.{0, 0}}
    {P D Λ : Type} [instP : L.Structure P] [instD : L.Structure D] {N : ℕ}
    (π : P → Fin N) (S : Finset (Fin N))
    (instBS : L.Structure {x : P // π x ∈ S})
    (hBS : ∀ {n} (R : L.Relations n) (y : Fin n → {x : P // π x ∈ S}),
      instBS.RelMap R y ↔ RelMap R (Subtype.val ∘ y))
    (φ : Λ → @Language.Embedding L {x : P // π x ∈ S} D instBS instD) :
    let P' := D ⊕ (Λ × {x : P // π x ∉ S})
    let γFun (l : Λ) (x : P) : P' :=
      if h : π x ∈ S then Sum.inl (φ l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
    let relP' : ∀ {n : ℕ}, L.Relations n → (Fin n → P') → Prop := fun {_} R u ↦
      (∃ d, RelMap R d ∧ u = Sum.inl ∘ d) ∨ (∃ l y, RelMap R y ∧ u = γFun l ∘ y)
    (∀ l, Function.Injective (γFun l)) ∧
    (∀ {n} (R : L.Relations n) (d : Fin n → D), relP' R (Sum.inl ∘ d) ↔ RelMap R d) ∧
    (∀ (l : Λ) {n} (R : L.Relations n) (y : Fin n → P), relP' R (γFun l ∘ y) ↔ RelMap R y) := by
  intro P' γFun relP'
  have hγ_inj : ∀ l : Λ, Function.Injective (γFun l) := by
    intro l x₁ x₂ h
    by_cases h₁ : π x₁ ∈ S <;> by_cases h₂ : π x₂ ∈ S
    · simp only [γFun, h₁, h₂, dite_true] at h
      exact congrArg Subtype.val ((φ l).injective (Sum.inl.inj h))
    · simp [γFun, h₁, h₂] at h
    · simp [γFun, h₁, h₂] at h
    · simp only [γFun, h₁, h₂, dite_false] at h
      exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨hγ_inj, ?_, ?_⟩
  · intro n R d
    refine ⟨?_, fun hd ↦ Or.inl ⟨d, hd, rfl⟩⟩
    rintro (⟨d', hd', hEq⟩ | ⟨l, y, hy, hEq⟩)
    · have hdEq : d = d' := funext fun i ↦ Sum.inl.inj (congrFun hEq i)
      exact hdEq ▸ hd'
    · have hyS : ∀ i : Fin n, π (y i) ∈ S := fun i ↦ by
        by_contra hnot
        have hi := congrFun hEq i
        simp [γFun, hnot] at hi
      let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hyS i⟩
      have hd_eq : d = φ l ∘ yB := funext fun i ↦ by
        have hi := congrFun hEq i
        simp only [Function.comp_apply, γFun, hyS i, dite_true] at hi
        exact Sum.inl.inj hi
      rw [hd_eq, (φ l).map_rel R yB, hBS]
      exact hy
  · intro l n R y
    refine ⟨?_, fun hy ↦ Or.inr ⟨l, y, hy, rfl⟩⟩
    rintro (⟨d, hd, hEq⟩ | ⟨l', y', hy', hEq⟩)
    · have hyS : ∀ i : Fin n, π (y i) ∈ S := fun i ↦ by
        by_contra hnot
        have hi := congrFun hEq i
        simp [γFun, hnot] at hi
      let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hyS i⟩
      have hd_eq : d = φ l ∘ yB := funext fun i ↦ by
        have hi := congrFun hEq i
        simp only [Function.comp_apply, γFun, hyS i, dite_true] at hi
        exact (Sum.inl.inj hi).symm
      rw [hd_eq, (φ l).map_rel R yB, hBS] at hd
      exact hd
    · by_cases hnot : ∃ i : Fin n, π (y i) ∉ S
      · obtain ⟨i, hi⟩ := hnot
        have hiEq := congrFun hEq i
        simp only [Function.comp_apply, γFun, hi, dite_false] at hiEq
        by_cases hi' : π (y' i) ∈ S
        · simp [hi'] at hiEq
        · simp only [hi', dite_false] at hiEq
          obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj hiEq)).1
          have hyEq : y = y' := funext fun j ↦ hγ_inj l (congrFun hEq j)
          exact hyEq ▸ hy'
      · push Not at hnot
        have hnot' : ∀ i : Fin n, π (y' i) ∈ S := fun i ↦ by
          by_contra hi'
          have hiEq := congrFun hEq i
          simp [γFun, hnot i, hi'] at hiEq
        let yB : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hnot i⟩
        let yB' : Fin n → {x : P // π x ∈ S} := fun i ↦ ⟨y' i, hnot' i⟩
        have hφEq : φ l ∘ yB = φ l' ∘ yB' := funext fun i ↦ by
          have hiEq := congrFun hEq i
          simp only [Function.comp_apply, γFun, hnot i, hnot' i, dite_true] at hiEq
          exact Sum.inl.inj hiEq
        have hrelB : instBS.RelMap R yB ↔ instBS.RelMap R yB' := by
          rw [← (φ l).map_rel R yB, hφEq, (φ l').map_rel R yB']
        exact (hBS R yB).mp (hrelB.mpr ((hBS R yB').mpr hy'))

private lemma finTwo_pi_eq_orderIso {P : Type} {instP : graphRelLang.Structure P}
    {N : ℕ} {π : P → Fin N} {k : ℕ} (hGood : GoodPartite P instP N π k)
    {S : Finset (Fin N)} (hS : S.card = 2)
    (f : @Language.Embedding graphRelLang (Fin 2) P graphFinTwoStructure instP)
    (himg : Finset.univ.image (π ∘ f) = S) :
    ∀ a : Fin 2, π (f a) = (S.orderIsoOfFin hS a).val := by
  let αS : Fin 2 ≃o S := S.orderIsoOfFin hS
  have hf_lt : graphRelMap instP GraphRel.lt ![f 0, f 1] :=
    (emb_map_rel_pair f GraphRel.lt 0 1).mpr Nat.zero_lt_one
  have hpi_lt : (π (f 0)).val < (π (f 1)).val := hGood.lt_π (f 0) (f 1) hf_lt
  have hS_lt : (αS 0).val.val < (αS 1).val.val := αS.strictMono (by decide : (0 : Fin 2) < 1)
  have hmem0 : π (f 0) ∈ S := himg ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hmem1 : π (f 1) ∈ S := himg ▸ Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hS_mem : ∀ s ∈ S, s.val = (αS 0).val.val ∨ s.val = (αS 1).val.val := fun s hs ↦ by
    rcases fin2_cases (αS.symm ⟨s, hs⟩) with h0 | h1
    · left; simpa [h0] using congrArg (fun x : S ↦ x.val.val) (αS.apply_symm_apply ⟨s, hs⟩).symm
    · right; simpa [h1] using congrArg (fun x : S ↦ x.val.val) (αS.apply_symm_apply ⟨s, hs⟩).symm
  have hpi_mem : ∀ s ∈ S, s.val = (π (f 0)).val ∨ s.val = (π (f 1)).val := fun s hs ↦ by
    rw [← himg, Finset.mem_image] at hs
    obtain ⟨a, _, rfl⟩ := hs
    rcases fin2_cases a with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h0 : π (f 0) = (αS 0).val := by
    apply Fin.ext
    rcases hS_mem _ hmem0 with h00 | h01
    · exact h00
    · rcases hpi_mem _ (αS 0).property with k00 | k01
      · exfalso; omega
      · exfalso; omega
  have h1 : π (f 1) = (αS 1).val := by
    apply Fin.ext
    rcases hS_mem _ hmem1 with h10 | h11
    · rcases hpi_mem _ (αS 1).property with k10 | k11
      · exfalso; omega
      · exfalso; omega
    · exact h11
  intro a
  rcases fin2_cases a with rfl | rfl
  · exact h0
  · exact h1

end RelationalSetup

/-! ### 2. Partite Lemma Step Preserving `GoodPartite` -/

section PartiteConstruction

@[instance_reducible]
private def cleanedStructure {D : Type} (instD : graphRelLang.Structure D) :
    graphRelLang.Structure D where
  funMap {_} := isEmptyElim
  RelMap {_} R x :=
    match R with
    | .lt => graphRelMap instD GraphRel.lt x
    | .adj => graphRelMap instD GraphRel.adj x ∧
        graphRelMap instD GraphRel.adj ![x 1, x 0] ∧ x 0 ≠ x 1 ∧
        (graphRelMap instD GraphRel.lt ![x 0, x 1] ∨
          graphRelMap instD GraphRel.lt ![x 1, x 0])

private def liftCleanBS {BS D : Type} (instBS : graphRelLang.Structure BS)
    (instD : graphRelLang.Structure D)
    (hBS_symm : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.adj ![b, a])
    (hBS_irrefl : ∀ a : BS, ¬ graphRelMap instBS GraphRel.adj ![a, a])
    (hBS_adj_lt : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.lt ![a, b] ∨ graphRelMap instBS GraphRel.lt ![b, a])
    (f : @Language.Embedding graphRelLang BS D instBS instD) :
    @Language.Embedding graphRelLang BS D instBS (cleanedStructure instD) :=
  @Language.Embedding.mk graphRelLang BS D instBS (cleanedStructure instD)
    ⟨f, f.inj'⟩
    (fun {_} fn ↦ isEmptyElim fn)
    (fun {n} R y ↦ by
      have hrel : ∀ (R' : GraphRel n) (y' : Fin n → BS),
          graphRelMap (cleanedStructure instD) R' (f ∘ y') ↔ graphRelMap instBS R' y' := by
        intro R' y'
        cases R' with
        | lt =>
          have hy : y' = ![y' 0, y' 1] := fun_fin2_eq y'
          have hfy : (f : BS → D) ∘ ![y' 0, y' 1] = ![f (y' 0), f (y' 1)] := fun_fin2_eq _
          rw [hy, hfy]
          exact emb_map_rel_pair f GraphRel.lt (y' 0) (y' 1)
        | adj =>
          have hy : y' = ![y' 0, y' 1] := fun_fin2_eq y'
          have hfy : (f : BS → D) ∘ ![y' 0, y' 1] = ![f (y' 0), f (y' 1)] := fun_fin2_eq _
          rw [hy, hfy]
          constructor
          · intro h
            exact (emb_map_rel_pair f GraphRel.adj (y' 0) (y' 1)).mp h.1
          · intro h
            have h01 : graphRelMap instD GraphRel.adj ![f (y' 0), f (y' 1)] :=
              (emb_map_rel_pair f GraphRel.adj (y' 0) (y' 1)).mpr h
            have h10 : graphRelMap instD GraphRel.adj ![f (y' 1), f (y' 0)] :=
              (emb_map_rel_pair f GraphRel.adj (y' 1) (y' 0)).mpr (hBS_symm _ _ h)
            have hneB : y' 0 ≠ y' 1 := fun heq ↦ hBS_irrefl (y' 0) (heq ▸ h)
            have hneD : f (y' 0) ≠ f (y' 1) := fun heq ↦ hneB (f.inj' heq)
            have hltD : graphRelMap instD GraphRel.lt ![f (y' 0), f (y' 1)] ∨
                graphRelMap instD GraphRel.lt ![f (y' 1), f (y' 0)] := by
              rcases hBS_adj_lt (y' 0) (y' 1) h with hlt | hlt
              · exact Or.inl ((emb_map_rel_pair f GraphRel.lt (y' 0) (y' 1)).mpr hlt)
              · exact Or.inr ((emb_map_rel_pair f GraphRel.lt (y' 1) (y' 0)).mpr hlt)
            exact ⟨h01, h10, hneD, hltD⟩
      exact hrel R y)

private def liftCleanFinTwo {D : Type} (instD : graphRelLang.Structure D)
    (f : @Language.Embedding graphRelLang (Fin 2) D graphFinTwoStructure instD) :
    @Language.Embedding graphRelLang (Fin 2) D graphFinTwoStructure (cleanedStructure instD) :=
  @Language.Embedding.mk graphRelLang (Fin 2) D graphFinTwoStructure (cleanedStructure instD)
    ⟨f, f.inj'⟩
    (fun {_} fn ↦ isEmptyElim fn)
    (fun {n} R x ↦ by
      have hrel : ∀ (R' : GraphRel n) (x' : Fin n → Fin 2),
          graphRelMap (cleanedStructure instD) R' (f ∘ x') ↔
          graphRelMap graphFinTwoStructure R' x' := by
        intro R' x'
        cases R' with
        | lt =>
          have hx : x' = ![x' 0, x' 1] := fun_fin2_eq x'
          have hfx : (f : Fin 2 → D) ∘ ![x' 0, x' 1] = ![f (x' 0), f (x' 1)] := fun_fin2_eq _
          rw [hx, hfx]
          exact emb_map_rel_pair f GraphRel.lt (x' 0) (x' 1)
        | adj =>
          have hx : x' = ![x' 0, x' 1] := fun_fin2_eq x'
          have hfx : (f : Fin 2 → D) ∘ ![x' 0, x' 1] = ![f (x' 0), f (x' 1)] := fun_fin2_eq _
          rw [hx, hfx]
          constructor
          · intro h
            exact (emb_map_rel_pair f GraphRel.adj (x' 0) (x' 1)).mp h.1
          · intro h
            have h01 : graphRelMap graphFinTwoStructure GraphRel.adj ![x' 0, x' 1] := h
            have hne : x' 0 ≠ x' 1 := h01
            have h10 : graphRelMap graphFinTwoStructure GraphRel.adj ![x' 1, x' 0] := hne.symm
            have hfx01 : graphRelMap instD GraphRel.adj ![f (x' 0), f (x' 1)] :=
              (emb_map_rel_pair f GraphRel.adj (x' 0) (x' 1)).mpr h01
            have hfx10 : graphRelMap instD GraphRel.adj ![f (x' 1), f (x' 0)] :=
              (emb_map_rel_pair f GraphRel.adj (x' 1) (x' 0)).mpr h10
            have hneD : f (x' 0) ≠ f (x' 1) := fun heq ↦ hne (f.inj' heq)
            have hltD : graphRelMap instD GraphRel.lt ![f (x' 0), f (x' 1)] ∨
                graphRelMap instD GraphRel.lt ![f (x' 1), f (x' 0)] := by
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · exact Or.inl ((emb_map_rel_pair f GraphRel.lt (x' 0) (x' 1)).mpr hlt)
              · exact Or.inr ((emb_map_rel_pair f GraphRel.lt (x' 1) (x' 0)).mpr hlt)
            exact ⟨hfx01, hfx10, hneD, hltD⟩
      exact hrel R x)

private lemma exists_cleaned_partite_lemma
    (BS : Type) [Finite BS] (instBS : graphRelLang.Structure BS)
    (πB : BS → Fin 2)
    (hπB : ∀ b₁ b₂ : BS, graphRelMap instBS GraphRel.lt ![b₁, b₂] →
      graphRelMap graphFinTwoStructure GraphRel.lt ![πB b₁, πB b₂])
    (hBS_symm : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.adj ![b, a])
    (hBS_irrefl : ∀ a : BS, ¬ graphRelMap instBS GraphRel.adj ![a, a])
    (hBS_adj_lt : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.lt ![a, b] ∨ graphRelMap instBS GraphRel.lt ![b, a])
    (r : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (instD' : graphRelLang.Structure D) (πD : D → Fin 2)
      (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
      (φ' : Λ → @Language.Embedding graphRelLang BS D instBS instD'),
      (∀ u v : D, graphRelMap instD' GraphRel.adj ![u, v] →
        graphRelMap instD' GraphRel.adj ![v, u]) ∧
      (∀ u : D, ¬ graphRelMap instD' GraphRel.adj ![u, u]) ∧
      (∀ u v : D, graphRelMap instD' GraphRel.adj ![u, v] →
        graphRelMap instD' GraphRel.lt ![u, v] ∨ graphRelMap instD' GraphRel.lt ![v, u]) ∧
      (∀ u v : D, graphRelMap instD' GraphRel.lt ![u, v] → πD u < πD v) ∧
      (∀ l b, πD (φ' l b) = πB b) ∧
      ∀ χ : (@Language.Embedding graphRelLang (Fin 2) D graphFinTwoStructure instD') → Fin r,
        ∃ l : Λ,
          ∀ t₁ t₂ : @Language.Embedding graphRelLang (Fin 2) BS graphFinTwoStructure instBS,
            (∀ a, πB (t₁ a) = a) → (∀ a, πB (t₂ a) = a) →
            χ (embComp (φ' l) t₁) = χ (embComp (φ' l) t₂) := by
  obtain ⟨D, hDfin, instD, πD, Λ, hΛfin, hΛne, φ, hπD, hφπ, hmono⟩ :=
    @exists_relational_partite_lemma graphRelLang graphRelLang_isRelational
      GraphRel.lt (Fin 2) BS inferInstance inferInstance graphFinTwoStructure instBS πB hπB r
  refine ⟨D, hDfin, cleanedStructure instD, πD, Λ, hΛfin, hΛne,
    fun l ↦ liftCleanBS instBS instD hBS_symm hBS_irrefl hBS_adj_lt (φ l), ?_, ?_, ?_, ?_,
    hφπ, ?_⟩
  · intro u v ⟨h1, h2, hne, hlt⟩
    exact ⟨h2, h1, hne.symm, hlt.symm⟩
  · intro u ⟨_, _, hne, _⟩
    exact hne rfl
  · intro _ _ ⟨_, _, _, hlt⟩
    exact hlt
  · intro u v huv
    exact hπD u v huv
  · intro χ
    let _ : graphRelLang.Structure (Fin 2) := graphFinTwoStructure
    let _ : graphRelLang.Structure BS := instBS
    let _ : graphRelLang.Structure D := instD
    obtain ⟨l, hl⟩ := hmono (fun f ↦ χ (liftCleanFinTwo instD f))
    refine ⟨l, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
    have h1 : embComp (liftCleanBS instBS instD hBS_symm hBS_irrefl hBS_adj_lt (φ l)) t₁ =
        liftCleanFinTwo instD ((φ l).comp t₁) := embExt fun _ ↦ rfl
    have h2 : embComp (liftCleanBS instBS instD hBS_symm hBS_irrefl hBS_adj_lt (φ l)) t₂ =
        liftCleanFinTwo instD ((φ l).comp t₂) := embExt fun _ ↦ rfl
    rw [h1, h2]
    exact hl t₁ t₂ ht₁ ht₂

private lemma exists_cliqueFree_partite_step
    {k : ℕ} (hk : 3 ≤ k) (P : Type) [Finite P] (instP : graphRelLang.Structure P)
    {N : ℕ} (π : P → Fin N) (hGood : GoodPartite P instP N π k)
    (S : Finset (Fin N)) (hS : S.card = 2) (r : ℕ) :
    ∃ (P' : Type) (_ : Fintype P') (instP' : graphRelLang.Structure P') (π' : P' → Fin N),
      GoodPartite P' instP' N π' k ∧
      ∀ χ : (@Language.Embedding graphRelLang (Fin 2) P' graphFinTwoStructure instP') → Fin r,
        ∃ γ : @Language.Embedding graphRelLang P P' instP instP',
          (∀ x : P, π' (γ x) = π x) ∧
          ∀ f₁ f₂ : @Language.Embedding graphRelLang (Fin 2) P graphFinTwoStructure instP,
            Finset.univ.image (π ∘ f₁) = S → Finset.univ.image (π ∘ f₂) = S →
            χ (embComp γ f₁) = χ (embComp γ f₂) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let αS : Fin 2 ≃o S := S.orderIsoOfFin hS
  let BS : Type := {x : P // π x ∈ S}
  let instBS : graphRelLang.Structure BS :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {n} R y ↦ @RelMap graphRelLang P instP n R (Subtype.val ∘ y) }
  have hBS_rel : ∀ (R : GraphRel 2) (a b : BS),
      graphRelMap instBS R ![a, b] ↔ graphRelMap instP R ![a.val, b.val] := fun R a b ↦ by
    change @RelMap graphRelLang P instP 2 R (Subtype.val ∘ ![a, b]) ↔ _
    rw [fun_fin2_eq (Subtype.val ∘ ![a, b])]
    rfl
  let πB : BS → Fin 2 := fun x ↦ αS.symm ⟨π x.val, x.property⟩
  have hπB : ∀ b₁ b₂ : BS,
      graphRelMap instBS GraphRel.lt ![b₁, b₂] →
      graphRelMap graphFinTwoStructure GraphRel.lt ![πB b₁, πB b₂] := fun b₁ b₂ hrel ↦
    αS.symm.strictMono (hGood.lt_π b₁.val b₂.val ((hBS_rel GraphRel.lt b₁ b₂).mp hrel))
  have hBS_symm : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.adj ![b, a] := fun a b h ↦
    (hBS_rel GraphRel.adj b a).mpr (hGood.adj_symm a.val b.val ((hBS_rel GraphRel.adj a b).mp h))
  have hBS_irrefl : ∀ a : BS, ¬ graphRelMap instBS GraphRel.adj ![a, a] := fun a h ↦
    hGood.adj_irrefl a.val ((hBS_rel GraphRel.adj a a).mp h)
  have hBS_adj_lt : ∀ a b : BS, graphRelMap instBS GraphRel.adj ![a, b] →
      graphRelMap instBS GraphRel.lt ![a, b] ∨ graphRelMap instBS GraphRel.lt ![b, a] :=
    fun a b h ↦ by
      rcases hGood.adj_lt a.val b.val ((hBS_rel GraphRel.adj a b).mp h) with hlt | hlt
      · exact Or.inl ((hBS_rel GraphRel.lt a b).mpr hlt)
      · exact Or.inr ((hBS_rel GraphRel.lt b a).mpr hlt)
  obtain ⟨D, _, instD', πD, Λ, _, _, φ', hD'_symm, hD'_irrefl, hD'_adj_lt, hπD, hφπ, hmono⟩ :=
    exists_cleaned_partite_lemma BS instBS πB hπB hBS_symm hBS_irrefl hBS_adj_lt r
  let P' : Type := D ⊕ (Λ × {x : P // π x ∉ S})
  let π' : P' → Fin N := Sum.elim (fun d ↦ (αS (πD d)).val) (fun p ↦ π p.2.val)
  let γFun (l : Λ) (x : P) : P' :=
    if h : π x ∈ S then Sum.inl (φ' l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
  have hπ'_γ : ∀ l x, π' (γFun l x) = π x := fun l x ↦ by
    by_cases hx : π x ∈ S
    · simp only [γFun, π', hx, dite_true, Sum.elim_inl]
      change (αS (πD (φ' l ⟨x, hx⟩))).val = π x
      rw [hφπ l ⟨x, hx⟩]
      exact congrArg Subtype.val (αS.apply_symm_apply ⟨π x, hx⟩)
    · simp [γFun, π', hx]
  obtain ⟨hγ_inj, hinl_rel, hγ_rel⟩ := @glue_rel_iff graphRelLang P D Λ instP instD' N π S
    instBS (fun _ _ ↦ Iff.rfl) φ'
  let instP' : graphRelLang.Structure P' :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {n} R u ↦
        (∃ d : Fin n → D, @RelMap graphRelLang D instD' n R d ∧ u = Sum.inl ∘ d) ∨
        (∃ (l : Λ) (y : Fin n → P), @RelMap graphRelLang P instP n R y ∧ u = γFun l ∘ y) }
  let ιD : @Language.Embedding graphRelLang D P' instD' instP' :=
    @Language.Embedding.mk graphRelLang D P' instD' instP' ⟨Sum.inl, Sum.inl_injective⟩
      (fun {_} fn ↦ isEmptyElim fn) (fun {_} R d ↦ hinl_rel R d)
  let γEmb (l : Λ) : @Language.Embedding graphRelLang P P' instP instP' :=
    @Language.Embedding.mk graphRelLang P P' instP instP' ⟨γFun l, hγ_inj l⟩
      (fun {_} fn ↦ isEmptyElim fn) (fun {_} R y ↦ hγ_rel l R y)
  have hGood' : GoodPartite P' instP' N π' k := by
    have hadj_symm' : ∀ u v : P',
        graphRelMap instP' GraphRel.adj ![u, v] → graphRelMap instP' GraphRel.adj ![v, u] := by
      rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
      · have hd' : graphRelMap instD' GraphRel.adj ![d 0, d 1] := fun_fin2_eq d ▸ hd
        have h0 : u = Sum.inl (d 0) := congrFun hEq 0
        have h1 : v = Sum.inl (d 1) := congrFun hEq 1
        refine Or.inl ⟨![d 1, d 0], hD'_symm (d 0) (d 1) hd', ?_⟩
        rw [h0, h1]
        funext i; fin_cases i <;> rfl
      · have hy' : graphRelMap instP GraphRel.adj ![y 0, y 1] := fun_fin2_eq y ▸ hy
        have h0 : u = γFun l (y 0) := congrFun hEq 0
        have h1 : v = γFun l (y 1) := congrFun hEq 1
        refine Or.inr ⟨l, ![y 1, y 0], hGood.adj_symm (y 0) (y 1) hy', ?_⟩
        rw [h0, h1]
        funext i; fin_cases i <;> rfl
    have hadj_irrefl' : ∀ u : P', ¬ graphRelMap instP' GraphRel.adj ![u, u] := by
      rintro u (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
      · have h01 : d 0 = d 1 := Sum.inl.inj ((congrFun hEq 0).symm.trans (congrFun hEq 1))
        have hd' : graphRelMap instD' GraphRel.adj ![d 0, d 1] := fun_fin2_eq d ▸ hd
        exact hD'_irrefl (d 1) (h01 ▸ hd')
      · have h01 : y 0 = y 1 := hγ_inj l ((congrFun hEq 0).symm.trans (congrFun hEq 1))
        have hy' : graphRelMap instP GraphRel.adj ![y 0, y 1] := fun_fin2_eq y ▸ hy
        exact hGood.adj_irrefl (y 1) (h01 ▸ hy')
    have hadj_lt' : ∀ u v : P', graphRelMap instP' GraphRel.adj ![u, v] →
        graphRelMap instP' GraphRel.lt ![u, v] ∨ graphRelMap instP' GraphRel.lt ![v, u] := by
      rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
      · have hd' : graphRelMap instD' GraphRel.adj ![d 0, d 1] := fun_fin2_eq d ▸ hd
        have h0 : u = Sum.inl (d 0) := congrFun hEq 0
        have h1 : v = Sum.inl (d 1) := congrFun hEq 1
        rcases hD'_adj_lt (d 0) (d 1) hd' with hlt | hlt
        · left
          refine Or.inl ⟨![d 0, d 1], hlt, ?_⟩
          rw [h0, h1]; funext i; fin_cases i <;> rfl
        · right
          refine Or.inl ⟨![d 1, d 0], hlt, ?_⟩
          rw [h0, h1]; funext i; fin_cases i <;> rfl
      · have hy' : graphRelMap instP GraphRel.adj ![y 0, y 1] := fun_fin2_eq y ▸ hy
        have h0 : u = γFun l (y 0) := congrFun hEq 0
        have h1 : v = γFun l (y 1) := congrFun hEq 1
        rcases hGood.adj_lt (y 0) (y 1) hy' with hlt | hlt
        · left
          refine Or.inr ⟨l, ![y 0, y 1], hlt, ?_⟩
          rw [h0, h1]; funext i; fin_cases i <;> rfl
        · right
          refine Or.inr ⟨l, ![y 1, y 0], hlt, ?_⟩
          rw [h0, h1]; funext i; fin_cases i <;> rfl
    have hlt_π' : ∀ u v : P', graphRelMap instP' GraphRel.lt ![u, v] → π' u < π' v := by
      rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
      · have hu : π' u = (αS (πD (d 0))).val := by simpa [π'] using congrArg π' (congrFun hEq 0)
        have hv : π' v = (αS (πD (d 1))).val := by simpa [π'] using congrArg π' (congrFun hEq 1)
        rw [hu, hv]
        exact αS.strictMono (hπD (d 0) (d 1) (fun_fin2_eq d ▸ hd))
      · have hu : π' u = π (y 0) := by simpa [hπ'_γ] using congrArg π' (congrFun hEq 0)
        have hv : π' v = π (y 1) := by simpa [hπ'_γ] using congrArg π' (congrFun hEq 1)
        rw [hu, hv]
        exact hGood.lt_π (y 0) (y 1) (fun_fin2_eq y ▸ hy)
    refine ⟨hadj_symm', hadj_irrefl', hadj_lt', hlt_π', ?_⟩
    intro K hK
    by_cases hAllInl : ∀ z ∈ K, ∃ d : D, z = Sum.inl d
    · have hinj_pi : Set.InjOn π' (K : Set P') := by
        intro z₁ hz₁ z₂ hz₂ hpi
        by_contra hne
        have hadjK : (@toSimpleGraph P' instP').Adj z₁ z₂ := hK.isClique hz₁ hz₂ hne
        have hadjRel : graphRelMap instP' GraphRel.adj ![z₁, z₂] :=
          hadjK.2.elim id (hadj_symm' z₂ z₁)
        rcases hadj_lt' z₁ z₂ hadjRel with hlt | hlt
        · exact ne_of_lt (hlt_π' z₁ z₂ hlt) hpi
        · exact ne_of_gt (hlt_π' z₂ z₁ hlt) hpi
      have himg_sub : K.image π' ⊆ S := by
        intro s hs
        obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨d, rfl⟩ := hAllInl z hzK
        exact (αS (πD d)).property
      have hcard_le : K.card ≤ 2 := by
        calc K.card = (K.image π').card := (Finset.card_image_of_injOn hinj_pi).symm
          _ ≤ S.card := Finset.card_le_card himg_sub
          _ = 2 := hS
      have hKcard := hK.card_eq
      omega
    · push Not at hAllInl
      obtain ⟨z₀, hz₀K, hz₀_not⟩ := hAllInl
      rcases hz₀_eq : z₀ with d₀ | ⟨l₀, x₀⟩
      · exact (hz₀_not d₀ hz₀_eq).elim
      · have hK_range : ∀ z ∈ K, ∃ y : P, γFun l₀ y = z := by
          intro z hzK
          by_cases hzz₀ : z = z₀
          · refine ⟨x₀.val, ?_⟩
            subst hzz₀
            simp [γFun, x₀.property, hz₀_eq]
          · have hadjK : (@toSimpleGraph P' instP').Adj z₀ z :=
              hK.isClique hz₀K hzK (Ne.symm hzz₀)
            have hadjRel : graphRelMap instP' GraphRel.adj ![z₀, z] :=
              hadjK.2.elim id (hadj_symm' z z₀)
            rcases hadjRel with ⟨d, _, hEq⟩ | ⟨l, y, _, hEq⟩
            · have hc0 := congrFun hEq 0
              rw [hz₀_eq] at hc0
              simp at hc0
            · have hc0 := congrFun hEq 0
              rw [hz₀_eq] at hc0
              simp only [Function.comp_apply, Matrix.cons_val_zero] at hc0
              by_cases hy0 : π (y 0) ∈ S
              · simp [γFun, hy0] at hc0
              · simp only [γFun, hy0, dite_false] at hc0
                have hl_eq : l₀ = l := (Prod.mk.inj (Sum.inr.inj hc0)).1
                have hc1 := congrFun hEq 1
                simp only [Function.comp_apply, Matrix.cons_val_one] at hc1
                exact ⟨y 1, hl_eq ▸ hc1.symm⟩
        let K_P : Finset P := K.preimage (γFun l₀) (hγ_inj l₀).injOn
        have hKP_map : K_P.image (γFun l₀) = K := by
          ext z
          simp only [Finset.mem_image, Finset.mem_preimage, K_P]
          refine ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ ?_⟩
          obtain ⟨y, hy⟩ := hK_range z hz
          exact ⟨y, hy ▸ hz, hy⟩
        have hKP_card : K_P.card = k := by
          rw [← Finset.card_image_of_injective K_P (hγ_inj l₀), hKP_map, hK.card_eq]
        have hKP_clique : (@toSimpleGraph P instP).IsClique (K_P : Set P) := by
          intro y₁ hy₁ y₂ hy₂ hyne
          have hz₁ : γFun l₀ y₁ ∈ K := Finset.mem_preimage.mp hy₁
          have hz₂ : γFun l₀ y₂ ∈ K := Finset.mem_preimage.mp hy₂
          have hzne : γFun l₀ y₁ ≠ γFun l₀ y₂ := fun heq ↦ hyne (hγ_inj l₀ heq)
          have hadj' : (@toSimpleGraph P' instP').Adj (γFun l₀ y₁) (γFun l₀ y₂) :=
            hK.isClique hz₁ hz₂ hzne
          have hrel' : graphRelMap instP' GraphRel.adj ![γFun l₀ y₁, γFun l₀ y₂] :=
            hadj'.2.elim id (hadj_symm' (γFun l₀ y₂) (γFun l₀ y₁))
          have hcomp : γFun l₀ ∘ ![y₁, y₂] = ![γFun l₀ y₁, γFun l₀ y₂] := fun_fin2_eq _
          have hrel : graphRelMap instP GraphRel.adj ![y₁, y₂] :=
            (hγ_rel l₀ (GraphRel.adj : graphRelLang.Relations 2) ![y₁, y₂]).mp (hcomp ▸ hrel')
          exact hGood.adj_iff.mpr hrel
        exact hGood.cliqueFree K_P ⟨hKP_clique, hKP_card⟩
  refine ⟨P', inferInstance, instP', π', hGood', fun χ ↦ ?_⟩
  obtain ⟨l, hl⟩ := hmono (fun f ↦ χ (embComp ιD f))
  refine ⟨γEmb l, hπ'_γ l, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
  have hf₁_eq := finTwo_pi_eq_orderIso hGood hS f₁ hf₁
  have hf₂_eq := finTwo_pi_eq_orderIso hGood hS f₂ hf₂
  have hf₁_mem : ∀ a : Fin 2, π (f₁ a) ∈ S := fun a ↦ by rw [hf₁_eq a]; exact (αS a).property
  have hf₂_mem : ∀ a : Fin 2, π (f₂ a) ∈ S := fun a ↦ by rw [hf₂_eq a]; exact (αS a).property
  let t₁ : @Language.Embedding graphRelLang (Fin 2) BS graphFinTwoStructure instBS :=
    @Language.Embedding.mk graphRelLang (Fin 2) BS graphFinTwoStructure instBS
      ⟨fun a ↦ ⟨f₁ a, hf₁_mem a⟩, fun _ _ h ↦ f₁.inj' (congrArg Subtype.val h)⟩
      (fun {_} fn ↦ isEmptyElim fn)
      (fun {n} R a ↦ @Language.Embedding.map_rel graphRelLang (Fin 2) P graphFinTwoStructure instP
        f₁ n R a)
  let t₂ : @Language.Embedding graphRelLang (Fin 2) BS graphFinTwoStructure instBS :=
    @Language.Embedding.mk graphRelLang (Fin 2) BS graphFinTwoStructure instBS
      ⟨fun a ↦ ⟨f₂ a, hf₂_mem a⟩, fun _ _ h ↦ f₂.inj' (congrArg Subtype.val h)⟩
      (fun {_} fn ↦ isEmptyElim fn)
      (fun {n} R a ↦ @Language.Embedding.map_rel graphRelLang (Fin 2) P graphFinTwoStructure instP
        f₂ n R a)
  have ht₁ : ∀ a, πB (t₁ a) = a := fun a ↦
    (congrArg αS.symm (Subtype.ext (hf₁_eq a))).trans (αS.symm_apply_apply a)
  have ht₂ : ∀ a, πB (t₂ a) = a := fun a ↦
    (congrArg αS.symm (Subtype.ext (hf₂_eq a))).trans (αS.symm_apply_apply a)
  have hcomp₁ : embComp (γEmb l) f₁ = embComp ιD (embComp (φ' l) t₁) :=
    embExt fun a ↦ by
      change γFun l (f₁ a) = Sum.inl (φ' l ⟨f₁ a, hf₁_mem a⟩)
      simp [γFun, hf₁_mem a]
  have hcomp₂ : embComp (γEmb l) f₂ = embComp ιD (embComp (φ' l) t₂) :=
    embExt fun a ↦ by
      change γFun l (f₂ a) = Sum.inl (φ' l ⟨f₂ a, hf₂_mem a⟩)
      simp [γFun, hf₂_mem a]
  rw [hcomp₁, hcomp₂]
  exact hl t₁ t₂ ht₁ ht₂

private lemma exists_cliqueFree_partite_list
    {k : ℕ} (hk : 3 ≤ k) (P₀ : Type) [Finite P₀] (instP₀ : graphRelLang.Structure P₀)
    {N : ℕ} (π₀ : P₀ → Fin N) (hGood₀ : GoodPartite P₀ instP₀ N π₀ k) (r : ℕ) :
    ∀ sets : List {S : Finset (Fin N) // S.card = 2},
      ∃ (P : Type) (_ : Fintype P) (instP : graphRelLang.Structure P) (π : P → Fin N),
        GoodPartite P instP N π k ∧
        ∀ χ : (@Language.Embedding graphRelLang (Fin 2) P graphFinTwoStructure instP) → Fin r,
          ∃ γ : @Language.Embedding graphRelLang P₀ P instP₀ instP,
            (∀ x : P₀, π (γ x) = π₀ x) ∧
            ∀ S ∈ sets,
              ∀ f₁ f₂ : @Language.Embedding graphRelLang (Fin 2) P₀ graphFinTwoStructure instP₀,
                Finset.univ.image (π₀ ∘ f₁) = S.val → Finset.univ.image (π₀ ∘ f₂) = S.val →
                χ (embComp γ f₁) = χ (embComp γ f₂)
  | [] =>
    ⟨P₀, Fintype.ofFinite P₀, instP₀, π₀, hGood₀,
      fun _ ↦ ⟨embRefl graphRelLang P₀ instP₀, fun _ ↦ rfl, fun _ h ↦ nomatch h⟩⟩
  | S :: rest => by
    obtain ⟨P, _, instP, π, hGood, hrest⟩ :=
      exists_cliqueFree_partite_list hk P₀ instP₀ π₀ hGood₀ r rest
    obtain ⟨P', hP'fin, instP', π', hGood', hstep⟩ :=
      exists_cliqueFree_partite_step hk P instP π hGood S.val S.property r
    refine ⟨P', hP'fin, instP', π', hGood', fun χ ↦ ?_⟩
    obtain ⟨γ₁, hγ₁π, hγ₁mono⟩ := hstep χ
    obtain ⟨γ₀, hγ₀π, hγ₀mono⟩ := hrest (fun g ↦ χ (embComp γ₁ g))
    refine ⟨embComp γ₁ γ₀, fun x ↦ ?_, fun T hT f₁ f₂ hf₁ hf₂ ↦ ?_⟩
    · change π' (γ₁ (γ₀ x)) = π₀ x
      rw [hγ₁π, hγ₀π]
    · have hassoc : ∀ f : @Language.Embedding graphRelLang (Fin 2) P₀ graphFinTwoStructure instP₀,
          embComp (embComp γ₁ γ₀) f = embComp γ₁ (embComp γ₀ f) :=
        fun _ ↦ embExt fun _ ↦ rfl
      rw [hassoc f₁, hassoc f₂]
      rcases List.mem_cons.mp hT with hTS | hTrest
      · subst hTS
        have hπ_f₁ : Finset.univ.image (π ∘ (embComp γ₀ f₁)) = T.val := by
          rw [show π ∘ (embComp γ₀ f₁) = π₀ ∘ f₁ from funext fun a ↦ hγ₀π (f₁ a), hf₁]
        have hπ_f₂ : Finset.univ.image (π ∘ (embComp γ₀ f₂)) = T.val := by
          rw [show π ∘ (embComp γ₀ f₂) = π₀ ∘ f₂ from funext fun a ↦ hγ₀π (f₂ a), hf₂]
        exact hγ₁mono (embComp γ₀ f₁) (embComp γ₀ f₂) hπ_f₁ hπ_f₂
      · exact hγ₀mono T hTrest f₁ f₂ hf₁ hf₂

end PartiteConstruction

/-! ### 3. Single-Graph Clique-Preserving Ramsey Theorem -/

section SingleGraphRamsey

private lemma exists_cliqueFree_single_edgeRamsey
    {U : Type} [Finite U] (B : SimpleGraph U) {k : ℕ} (hk : 3 ≤ k)
    (hB : B.CliqueFree k) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.CliqueFree k ∧ ∀ C : F.EdgeLabeling (Fin r), ∃ c : Fin r, B ⊑ C.labelGraph c := by
  classical
  have : Fintype U := Fintype.ofFinite U
  by_cases hBbot : B = ⊥
  · refine ⟨U, inferInstance, ⊥, cliqueFree_bot (by omega), fun C ↦ ⟨⟨0, hr⟩, ?_⟩⟩
    rw [hBbot]
    exact ⟨Copy.bot (Function.Embedding.refl U)⟩
  have hBne : ∃ u₀ v₀ : U, B.Adj u₀ v₀ := by
    by_contra! hno
    apply hBbot
    ext u v
    simpa [bot_adj] using hno u v
  let m : ℕ := Fintype.card U
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey 2 (fun _ : Fin r ↦ m)
  let eU : U ≃ Fin m := Fintype.equivFin U
  let instB : graphRelLang.Structure U := simpleGraphStructure B
  let P₀ : Type := {M : Finset (Fin N) // M.card = m} × U
  let instP₀ : graphRelLang.Structure P₀ :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {n} R x ↦
        ∃ (M : {M : Finset (Fin N) // M.card = m}) (y : Fin n → U),
          @RelMap graphRelLang U instB n R y ∧ x = fun i ↦ (M, y i) }
  let π₀ : P₀ → Fin N := fun p ↦ (p.1.val.orderIsoOfFin p.1.property (eU p.2)).val
  have hGood₀ : GoodPartite P₀ instP₀ N π₀ k := by
    have hadj_symm₀ : ∀ u v : P₀,
        graphRelMap instP₀ GraphRel.adj ![u, v] → graphRelMap instP₀ GraphRel.adj ![v, u] := by
      rintro u v ⟨M, y, hy, hEq⟩
      have hyB : B.Adj (y 0) (y 1) := hy
      have h0 : u = (M, y 0) := congrFun hEq 0
      have h1 : v = (M, y 1) := congrFun hEq 1
      refine ⟨M, ![y 1, y 0], hyB.symm, ?_⟩
      rw [h0, h1]
      funext i; fin_cases i <;> rfl
    have hadj_irrefl₀ : ∀ u : P₀, ¬ graphRelMap instP₀ GraphRel.adj ![u, u] := by
      rintro u ⟨M, y, hy, hEq⟩
      have hu0 : u = (M, y 0) := congrFun hEq 0
      have hu1 : u = (M, y 1) := congrFun hEq 1
      have hy01 : y 0 = y 1 := (Prod.mk.inj (hu0.symm.trans hu1)).2
      have hyB : B.Adj (y 0) (y 1) := hy
      exact B.loopless.irrefl (y 1) (hy01 ▸ hyB)
    have hadj_lt₀ : ∀ u v : P₀, graphRelMap instP₀ GraphRel.adj ![u, v] →
        graphRelMap instP₀ GraphRel.lt ![u, v] ∨ graphRelMap instP₀ GraphRel.lt ![v, u] := by
      rintro u v ⟨M, y, hy, hEq⟩
      have hadjB : B.Adj (y 0) (y 1) := hy
      have hne_eU : eU (y 0) ≠ eU (y 1) := fun h ↦ hadjB.ne (eU.injective h)
      have h0 : u = (M, y 0) := congrFun hEq 0
      have h1 : v = (M, y 1) := congrFun hEq 1
      rcases lt_or_gt_of_ne hne_eU with hlt | hlt
      · left
        refine ⟨M, ![y 0, y 1], hlt, ?_⟩
        rw [h0, h1]; funext i; fin_cases i <;> rfl
      · right
        refine ⟨M, ![y 1, y 0], hlt, ?_⟩
        rw [h0, h1]; funext i; fin_cases i <;> rfl
    have hlt_π₀ : ∀ u v : P₀, graphRelMap instP₀ GraphRel.lt ![u, v] → π₀ u < π₀ v := by
      rintro u v ⟨M, y, hy, hEq⟩
      have hu : u = (M, y 0) := congrFun hEq 0
      have hv : v = (M, y 1) := congrFun hEq 1
      rw [hu, hv]
      exact (M.val.orderIsoOfFin M.property).strictMono hy
    refine ⟨hadj_symm₀, hadj_irrefl₀, hadj_lt₀, hlt_π₀, ?_⟩
    intro t ht
    have ht_ne : t.Nonempty := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
    obtain ⟨⟨M₀, u₀⟩, hp₀⟩ := ht_ne
    have hM_eq : ∀ p ∈ t, p.1 = M₀ := by
      intro p hp
      by_cases hpp₀ : p = (M₀, u₀)
      · exact congrArg Prod.fst hpp₀
      · have hadj : (@toSimpleGraph P₀ instP₀).Adj (M₀, u₀) p := ht.isClique hp₀ hp (Ne.symm hpp₀)
        have hrel : graphRelMap instP₀ GraphRel.adj ![(M₀, u₀), p] :=
          hadj.2.elim id (hadj_symm₀ p (M₀, u₀))
        obtain ⟨M, y, _, hEq⟩ := hrel
        have h0 : (M₀, u₀) = (M, y 0) := congrFun hEq 0
        have h1 : p = (M, y 1) := congrFun hEq 1
        exact (congrArg Prod.fst h1).trans (congrArg Prod.fst h0).symm
    let s : Finset U := t.image Prod.snd
    have hinj : Set.InjOn Prod.snd (t : Set P₀) := by
      intro p hp q hq hpq
      exact Prod.ext ((hM_eq p hp).trans (hM_eq q hq).symm) hpq
    have hscard : s.card = k := by
      rw [Finset.card_image_of_injOn hinj, ht.card_eq]
    have hsclique : B.IsClique (s : Set U) := by
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hpq : p ≠ q := fun heq ↦ hxy (congrArg Prod.snd heq)
      have hadj : (@toSimpleGraph P₀ instP₀).Adj p q := ht.isClique hp hq hpq
      have hrel : graphRelMap instP₀ GraphRel.adj ![p, q] := hadj.2.elim id (hadj_symm₀ q p)
      obtain ⟨M, z, hz, hEq⟩ := hrel
      have h0 : p = (M, z 0) := congrFun hEq 0
      have h1 : q = (M, z 1) := congrFun hEq 1
      have hp2 : p.2 = z 0 := congrArg Prod.snd h0
      have hq2 : q.2 = z 1 := congrArg Prod.snd h1
      rw [hp2, hq2]
      exact hz
    exact hB s ⟨hsclique, hscard⟩
  let ιM (M : {M : Finset (Fin N) // M.card = m}) :
      @Language.Embedding graphRelLang U P₀ instB instP₀ :=
    @Language.Embedding.mk graphRelLang U P₀ instB instP₀
      ⟨fun b ↦ (M, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      (fun {_} fn ↦ isEmptyElim fn)
      (fun {n} R y ↦
        ⟨fun ⟨_, y', hy', hEq⟩ ↦ (funext fun i ↦ (Prod.mk.inj (congrFun hEq i)).2) ▸ hy',
          fun hy ↦ ⟨M, y, hy, rfl⟩⟩)
  let all2 : List {S : Finset (Fin N) // S.card = 2} :=
    (Finset.univ : Finset {S : Finset (Fin N) // S.card = 2}).toList
  obtain ⟨P, hPfin, instP, π, hGood, hP⟩ :=
    exists_cliqueFree_partite_list hk P₀ instP₀ π₀ hGood₀ r all2
  have hP_arrow : @RelPartitionArrow graphRelLang (Fin 2) U P
      graphFinTwoStructure instB instP r := by
    let _ : graphRelLang.Structure (Fin 2) := graphFinTwoStructure
    let _ : graphRelLang.Structure U := instB
    let _ : graphRelLang.Structure P := instP
    rw [relPartitionArrow_iff]
    intro χ
    obtain ⟨γ, _, hγmono⟩ := hP χ
    let col : {S : Finset (Fin N) // S.card = 2} → Fin r := fun S ↦
      if h : ∃ f : @Language.Embedding graphRelLang (Fin 2) P₀ graphFinTwoStructure instP₀,
          Finset.univ.image (π₀ ∘ f) = S.val then
        χ (embComp γ h.choose)
      else ⟨0, hr⟩
    obtain ⟨c, M, hMcard, hMmono⟩ := Finset.isHypergraphRamsey_iff.mp hN col
    refine ⟨γ.comp (ιM ⟨M, hMcard⟩), fun f₁ f₂ ↦ ?_⟩
    have hval : ∀ f : @Language.Embedding graphRelLang (Fin 2) U graphFinTwoStructure instB,
        χ ((γ.comp (ιM ⟨M, hMcard⟩)).comp f) = c := by
      intro f
      let g : @Language.Embedding graphRelLang (Fin 2) P₀ graphFinTwoStructure instP₀ :=
        embComp (ιM ⟨M, hMcard⟩) f
      let S : Finset (Fin N) := Finset.univ.image (π₀ ∘ g)
      have hlt_g : graphRelMap instP₀ GraphRel.lt ![g 0, g 1] :=
        (emb_map_rel_pair g GraphRel.lt 0 1).mpr Nat.zero_lt_one
      have hpi_lt : π₀ (g 0) < π₀ (g 1) := hGood₀.lt_π (g 0) (g 1) hlt_g
      have hS_pair : S = {π₀ (g 0), π₀ (g 1)} := by
        ext z
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          rcases fin2_cases a with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hScard : S.card = 2 := by
        rw [hS_pair, Finset.card_pair (ne_of_lt hpi_lt)]
      have hSsub : S ⊆ M := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        change π₀ (⟨M, hMcard⟩, f a) ∈ M
        exact ((M.orderIsoOfFin hMcard) (eU (f a))).property
      have hex : ∃ h : @Language.Embedding graphRelLang (Fin 2) P₀ graphFinTwoStructure instP₀,
          Finset.univ.image (π₀ ∘ h) = S := ⟨g, rfl⟩
      have hcol_eq : col ⟨S, hScard⟩ = χ (embComp γ hex.choose) := by simp [col, hex]
      have hmono_eq : χ (embComp γ g) = χ (embComp γ hex.choose) :=
        hγmono ⟨S, hScard⟩ (Finset.mem_toList.mpr (Finset.mem_univ _)) g hex.choose rfl
          hex.choose_spec
      have hMc : col ⟨S, hScard⟩ = c := Finset.isUniformMono_iff.mp hMmono S hScard hSsub
      have hcomp_eq : (γ.comp (ιM ⟨M, hMcard⟩)).comp f = embComp γ g :=
        embExt fun _ ↦ rfl
      rw [hcomp_eq]
      exact hmono_eq.trans (hcol_eq.symm.trans hMc)
    rw [hval f₁, hval f₂]
  let F : SimpleGraph P := @toSimpleGraph P instP
  refine ⟨P, hPfin, F, hGood.cliqueFree, fun C ↦ ?_⟩
  let _ : graphRelLang.Structure (Fin 2) := graphFinTwoStructure
  let _ : graphRelLang.Structure U := instB
  let _ : graphRelLang.Structure P := instP
  let χ : (@Language.Embedding graphRelLang (Fin 2) P graphFinTwoStructure instP) → Fin r :=
    fun f ↦ C.get (f 0) (f 1) (hGood.adj_iff.mpr
      ((emb_map_rel_pair f GraphRel.adj 0 1).mpr Fin.zero_ne_one))
  obtain ⟨g, hg⟩ := relPartitionArrow_iff.mp hP_arrow χ
  obtain ⟨u₀, v₀, hu₀v₀⟩ := hBne
  have hf₀ : ∃ _ : @Language.Embedding graphRelLang (Fin 2) U
      graphFinTwoStructure instB, True := by
    have hne0 : eU u₀ ≠ eU v₀ := fun h ↦ hu₀v₀.ne (eU.injective h)
    rcases lt_or_gt_of_ne hne0 with hlt | hlt
    · exact ⟨edgeToFinTwoEmb B hu₀v₀ hlt, trivial⟩
    · exact ⟨edgeToFinTwoEmb B hu₀v₀.symm hlt, trivial⟩
  obtain ⟨f₀, -⟩ := hf₀
  refine ⟨χ (embComp g f₀), ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, g.injective⟩⟩⟩
  have hgxy : F.Adj (g x) (g y) :=
    hGood.adj_iff.mpr ((emb_map_rel_pair g GraphRel.adj x y).mpr hxy)
  refine (EdgeLabeling.labelGraph_adj (g x) (g y)).mpr ⟨hgxy, ?_⟩
  have hcol_xy : C.get (g x) (g y) hgxy = χ (embComp g f₀) := by
    have hcomp_f₀ : embComp g f₀ = g.comp f₀ := embExt fun _ ↦ rfl
    have hnexy : eU x ≠ eU y := fun h ↦ hxy.ne (eU.injective h)
    rcases lt_or_gt_of_ne hnexy with hlt | hlt
    · let fxy := edgeToFinTwoEmb B hxy hlt
      have hcomp_fxy : embComp g fxy = g.comp fxy := embExt fun _ ↦ rfl
      have h0 : embComp g fxy 0 = g x := by
        change g (if (0 : Fin 2) = 0 then x else y) = g x; simp
      have h1 : embComp g fxy 1 = g y := by
        change g (if (1 : Fin 2) = 0 then x else y) = g y; simp
      have hχ : χ (embComp g fxy) = C.get (g x) (g y) hgxy := by
        simp only [χ, h0, h1]
      rw [hχ.symm, hcomp_fxy, hcomp_f₀]
      exact hg fxy f₀
    · let fyx := edgeToFinTwoEmb B hxy.symm hlt
      have hcomp_fyx : embComp g fyx = g.comp fyx := embExt fun _ ↦ rfl
      have h0 : embComp g fyx 0 = g y := by
        change g (if (0 : Fin 2) = 0 then y else x) = g y; simp
      have h1 : embComp g fyx 1 = g x := by
        change g (if (1 : Fin 2) = 0 then y else x) = g x; simp
      have hχ : χ (embComp g fyx) = C.get (g y) (g x) hgxy.symm := by
        simp only [χ, h0, h1]
      rw [← EdgeLabeling.get_comm (C := C) (g x) (g y) hgxy.symm, hχ.symm, hcomp_fyx, hcomp_f₀]
      exact hg fyx f₀
  exact hcol_xy

end SingleGraphRamsey

/-! ### 4. Public Clique-Free and Clique-Number-Preserving Ramsey Theorems -/

section MainTheorems

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  have : Finite V := Finite.of_injective f f.injective
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hs' : H.IsClique (s.map f.toEmbedding) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact f.map_rel_iff.mpr (hs.isClique hx hy (fun h ↦ hab (congrArg f h)))
  simpa [hs.card_eq] using hs'.card_le_cliqueNum

private lemma iso_cliqueNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_embedding e.toEmbedding)
    (cliqueNum_le_of_embedding e.symm.toEmbedding)

private lemma cliqueFree_succ_of_cliqueNum_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : G.cliqueNum ≤ m) : G.CliqueFree (m + 1) := by
  intro s hs
  have hle : m + 1 ≤ G.cliqueNum := hs.card_eq ▸ hs.isClique.card_le_cliqueNum
  omega

private lemma cliqueNum_le_of_cliqueFree_succ {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hG : G.CliqueFree (m + 1)) : G.cliqueNum ≤ m := by
  by_contra! hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hle : m + 1 ≤ s.card := by rw [hs.card_eq]; exact hlt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hle
  exact hG t ⟨hs.isClique.subset hts, htcard⟩

private lemma sum_cliqueNum_eq {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have : Finite (V ⊕ W) := inferInstance
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (G ⊕g H).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_cases hcard : s.card ≤ 1
    · by_cases hse : s = ∅
      · simp [hse]
      · obtain ⟨z₀, hz₀⟩ := Finset.ne_empty_iff_nonempty.mp hse
        have h1 : s.card = 1 := by
          have : 1 ≤ s.card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
          omega
        rw [h1]
        rcases z₀ with v | w
        · have : Nonempty V := ⟨v⟩
          exact le_trans (Nat.pos_of_ne_zero (cliqueNum_ne_zero_of_finite G)) (le_max_left _ _)
        · have : Nonempty W := ⟨w⟩
          exact le_trans (Nat.pos_of_ne_zero (cliqueNum_ne_zero_of_finite H)) (le_max_right _ _)
    · obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      rcases z₀ with v₀ | w₀
      · have hAll : ∀ z ∈ s, ∃ v : V, z = Sum.inl v := fun z hz ↦ by
          rcases z with v | w
          · exact ⟨v, rfl⟩
          · exact False.elim (not_adj_sum_inl_inr v₀ w (hs.isClique hz₀ hz (by simp)))
        let sV : Finset V := s.preimage Sum.inl Sum.inl_injective.injOn
        have hmap : sV.image Sum.inl = s := by
          ext z; simp only [Finset.mem_image, Finset.mem_preimage, sV]
          refine ⟨fun ⟨v, hv, hvz⟩ ↦ hvz ▸ hv, fun hz ↦ ?_⟩
          obtain ⟨v, rfl⟩ := hAll z hz
          exact ⟨v, hz, rfl⟩
        have hsV : G.IsClique (sV : Set V) := by
          intro v₁ hv₁ v₂ hv₂ hne
          have hadj := hs.isClique (Finset.mem_preimage.mp hv₁) (Finset.mem_preimage.mp hv₂)
            (fun h ↦ hne (Sum.inl.inj h))
          exact sum_adj_inl.mp hadj
        have hcard' : s.card = sV.card := by
          rw [← hmap, Finset.card_image_of_injective sV Sum.inl_injective]
        rw [hcard']
        exact le_trans hsV.card_le_cliqueNum (le_max_left _ _)
      · have hAll : ∀ z ∈ s, ∃ w : W, z = Sum.inr w := fun z hz ↦ by
          rcases z with v | w
          · exact False.elim (not_adj_sum_inl_inr v w₀ ((hs.isClique hz₀ hz (by simp)).symm))
          · exact ⟨w, rfl⟩
        let sW : Finset W := s.preimage Sum.inr Sum.inr_injective.injOn
        have hmap : sW.image Sum.inr = s := by
          ext z; simp only [Finset.mem_image, Finset.mem_preimage, sW]
          refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ?_⟩
          obtain ⟨w, rfl⟩ := hAll z hz
          exact ⟨w, hz, rfl⟩
        have hsW : H.IsClique (sW : Set W) := by
          intro w₁ hw₁ w₂ hw₂ hne
          have hadj := hs.isClique (Finset.mem_preimage.mp hw₁) (Finset.mem_preimage.mp hw₂)
            (fun h ↦ hne (Sum.inr.inj h))
          exact sum_adj_inr.mp hadj
        have hcard' : s.card = sW.card := by
          rw [← hmap, Finset.card_image_of_injective sW Sum.inr_injective]
        rw [hcard']
        exact le_trans hsW.card_le_cliqueNum (le_max_right _ _)
  · exact max_le (cliqueNum_le_of_embedding (Embedding.sumInl (G := G) (H := H)))
      (cliqueNum_le_of_embedding (Embedding.sumInr (G := G) (H := H)))

/-- **Nešetřil–Rödl clique-preserving multicolor edge-Ramsey theorem**: for any finite nonempty
palette `κ` and any family `H` of finite `K_k`-free simple graphs, there exists a finite
`K_k`-free simple graph `F` that is edge-Ramsey for `H`. -/
theorem exists_cliqueFree_isEdgeRamsey
    {κ : Type*} [Finite κ] [Nonempty κ]
    {W : κ → Type*} [∀ i, Finite (W i)]
    {H : ∀ i, SimpleGraph (W i)} {k : ℕ} (hH : ∀ i, (H i).CliqueFree k) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.CliqueFree k ∧ F.IsEdgeRamsey H := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  let i₀ : κ := Classical.arbitrary κ
  rcases Nat.lt_trichotomy k 2 with hk_lt | rfl | hk_ge
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact absurd (hH i₀) not_cliqueFree_zero
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      have hEmpty : IsEmpty (W i₀) := cliqueFree_one.mp (hH i₀)
      refine ⟨Empty, inferInstance, ⊥, cliqueFree_one.mpr inferInstance,
        isEdgeRamsey_iff.mpr fun C ↦ ⟨i₀, ?_⟩⟩
      exact ⟨⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩⟩
  · have hbot : ∀ i, H i = ⊥ := fun i ↦ cliqueFree_two.mp (hH i)
    let N : ℕ := Finset.univ.sup (fun i : κ ↦ Fintype.card (W i))
    refine ⟨Fin N, inferInstance, ⊥, cliqueFree_bot le_rfl,
      isEdgeRamsey_iff.mpr fun C ↦ ⟨i₀, ?_⟩⟩
    have hle : Fintype.card (W i₀) ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      exact Finset.le_sup (f := fun i : κ ↦ Fintype.card (W i)) (Finset.mem_univ i₀)
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    rw [hbot i₀]
    exact ⟨Copy.bot emb⟩
  · by_cases hexBot : ∃ i : κ, H i = ⊥
    · obtain ⟨j, hj⟩ := hexBot
      refine ⟨Fin (Fintype.card (W j)), inferInstance, ⊥, cliqueFree_bot (by omega),
        isEdgeRamsey_iff.mpr fun C ↦ ⟨j, ?_⟩⟩
      rw [hj]
      exact ⟨Copy.bot (Fintype.equivFin (W j)).toEmbedding⟩
    · push Not at hexBot
      let r : ℕ := Fintype.card κ
      have hr : 1 ≤ r := Fintype.card_pos
      let eκ : κ ≃ Fin r := Fintype.equivFin κ
      let eW : ∀ i : κ, W i ≃ Fin (Fintype.card (W i)) := fun i ↦ Fintype.equivFin (W i)
      let H' (j : Fin r) : SimpleGraph (Fin (Fintype.card (W (eκ.symm j)))) :=
        (H (eκ.symm j)).comap (eW (eκ.symm j)).symm
      have hIso : ∀ j : Fin r, H (eκ.symm j) ≃g H' j := fun j ↦
        { toEquiv := eW (eκ.symm j), map_rel_iff' := fun {u v} ↦ by simp [H'] }
      let U : Type := Σ j : Fin r, Fin (Fintype.card (W (eκ.symm j)))
      let B : SimpleGraph U :=
        { Adj := fun x y ↦ ∃ h : x.1 = y.1, (H' x.1).Adj x.2 (h ▸ y.2)
          symm := ⟨fun ⟨ix, ux⟩ ⟨iy, uy⟩ ⟨h, hadj⟩ ↦ by
            dsimp only at h hadj; subst h; exact ⟨rfl, (H' ix).adj_symm hadj⟩⟩
          loopless := ⟨fun x ⟨h, hadj⟩ ↦ (H' x.1).loopless.irrefl x.2 hadj⟩ }
      have hB_free : B.CliqueFree k := by
        intro t ht
        obtain ⟨⟨j, u₀⟩, hj₀⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
        have hfst : ∀ p ∈ t, p.1 = j := fun p hp ↦ by
          by_cases hEq : p = ⟨j, u₀⟩
          · exact congrArg Sigma.fst hEq
          · obtain ⟨h, _⟩ := ht.isClique hj₀ hp (Ne.symm hEq)
            exact h.symm
        let incl : Fin (Fintype.card (W (eκ.symm j))) ↪ U := ⟨fun u ↦ ⟨j, u⟩, fun _ _ h ↦ by
          cases h; rfl⟩
        let t_j : Finset (Fin (Fintype.card (W (eκ.symm j)))) :=
          t.preimage incl incl.injective.injOn
        have hmap : t_j.image incl = t := by
          ext p; simp only [Finset.mem_image, Finset.mem_preimage, t_j]
          refine ⟨fun ⟨u, hu, hup⟩ ↦ hup ▸ hu, fun hp ↦ ?_⟩
          rcases p with ⟨j', u⟩
          obtain rfl : j' = j := hfst ⟨j', u⟩ hp
          exact ⟨u, hp, rfl⟩
        have ht_j_card : t_j.card = k := by
          rw [← ht.card_eq, ← hmap, Finset.card_image_of_injective t_j incl.injective]
        have ht_j_clique : (H' j).IsClique (t_j : Set _) := by
          intro u₁ hu₁ u₂ hu₂ hne
          have hadj := ht.isClique (Finset.mem_preimage.mp hu₁) (Finset.mem_preimage.mp hu₂)
            (fun h ↦ hne (incl.injective h))
          obtain ⟨_, hadj'⟩ := hadj
          exact hadj'
        have hH'free : (H' j).CliqueFree k :=
          (hH (eκ.symm j)).comap (hIso j).isContained'
        exact hH'free t_j ⟨ht_j_clique, ht_j_card⟩
      obtain ⟨V, hVfin, F, hFfree, hFramsey⟩ :=
        exists_cliqueFree_single_edgeRamsey B hk_ge hB_free hr
      refine ⟨V, hVfin, F, hFfree, isEdgeRamsey_iff.mpr fun C ↦ ?_⟩
      obtain ⟨c, hBc⟩ := hFramsey (C.compRight eκ)
      let i : κ := eκ.symm c
      refine ⟨i, ?_⟩
      have hHi_B : H i ⊑ B := by
        have h1 : H i ⊑ H' c := (hIso c).isContained
        have h2 : H' c ⊑ B :=
          ⟨⟨⟨fun u ↦ ⟨c, u⟩, fun {u v} huv ↦ ⟨rfl, huv⟩⟩, fun _ _ h ↦ by cases h; rfl⟩⟩
        exact h1.trans h2
      have hlg : (C.compRight eκ).labelGraph c = C.labelGraph i := by
        simpa [i] using C.labelGraph_compRight_of_injective eκ.injective i
      exact hHi_B.trans (hlg ▸ hBc)

/-- **Nešetřil–Rödl two-color clique-preserving edge-Ramsey theorem**: for any pair of finite
`K_k`-free simple graphs `H₀` and `H₁`, there exists a finite `K_k`-free simple graph `F`
satisfying `F.IsEdgeRamsey₂ H₀ H₁`. -/
theorem exists_cliqueFree_isEdgeRamsey₂
    {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {k : ℕ}
    (h₀ : H₀.CliqueFree k) (h₁ : H₁.CliqueFree k) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.CliqueFree k ∧ F.IsEdgeRamsey₂ H₀ H₁ := by
  classical
  have : Fintype W₀ := Fintype.ofFinite W₀
  have : Fintype W₁ := Fintype.ofFinite W₁
  let e₀ := Fintype.equivFin W₀
  let e₁ := Fintype.equivFin W₁
  let H₀' : SimpleGraph (Fin (Fintype.card W₀)) := H₀.comap e₀.symm
  let H₁' : SimpleGraph (Fin (Fintype.card W₁)) := H₁.comap e₁.symm
  have iso₀ : H₀ ≃g H₀' := { toEquiv := e₀, map_rel_iff' := fun {u v} ↦ by simp [H₀'] }
  have iso₁ : H₁ ≃g H₁' := { toEquiv := e₁, map_rel_iff' := fun {u v} ↦ by simp [H₁'] }
  let W : Fin 2 → Type :=
    Fin.cases (motive := fun _ ↦ Type) (Fin (Fintype.card W₀))
      (fun _ : Fin 1 ↦ Fin (Fintype.card W₁))
  let H : ∀ i : Fin 2, SimpleGraph (W i) := Fin.cases H₀' (fun _ ↦ H₁')
  have hFin : ∀ i : Fin 2, Finite (W i) :=
    Fin.cases (motive := fun i ↦ Finite (W i))
      (inferInstanceAs (Finite (Fin (Fintype.card W₀))))
      (fun _ ↦ inferInstanceAs (Finite (Fin (Fintype.card W₁))))
  have hFree : ∀ i : Fin 2, (H i).CliqueFree k :=
    Fin.cases (h₀.comap iso₀.isContained') (fun _ ↦ h₁.comap iso₁.isContained')
  obtain ⟨V, hVfin, F, hFfree, hFramsey⟩ :=
    @exists_cliqueFree_isEdgeRamsey (Fin 2) inferInstance inferInstance W hFin H k hFree
  refine ⟨V, hVfin, F, hFfree, ?_⟩
  exact (isEdgeRamsey₂_iff_of_target_iso iso₀ iso₁).mpr (isEdgeRamsey_fin_two_iff.mp hFramsey)

/-- **Clique-number-preserving two-color edge-Ramsey theorem**: for any pair of finite simple
graphs `H₀` and `H₁`, there exists a finite simple graph `F` with
`F.cliqueNum = max H₀.cliqueNum H₁.cliqueNum` and `F.IsEdgeRamsey₂ H₀ H₁`. -/
theorem exists_cliqueNum_eq_isEdgeRamsey₂
    {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.cliqueNum = max H₀.cliqueNum H₁.cliqueNum ∧ F.IsEdgeRamsey₂ H₀ H₁ := by
  classical
  let m : ℕ := max H₀.cliqueNum H₁.cliqueNum
  by_cases hm0 : m = 0
  · have hm₀ : H₀.cliqueNum = 0 := by omega
    have hE₀ : IsEmpty W₀ := by
      by_contra hne; rw [not_isEmpty_iff] at hne; exact cliqueNum_ne_zero_of_finite H₀ hm₀
    refine ⟨Empty, inferInstance, ⊥, ?_, isEdgeRamsey₂_iff.mpr fun C ↦ Or.inl ?_⟩
    · rw [cliqueNum_of_isEmpty]; exact hm0.symm
    · exact ⟨⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩⟩
  · have h₀ : H₀.CliqueFree (m + 1) := cliqueFree_succ_of_cliqueNum_le (le_max_left _ _)
    have h₁ : H₁.CliqueFree (m + 1) := cliqueFree_succ_of_cliqueNum_le (le_max_right _ _)
    obtain ⟨V₀, _, F₀, hF₀free, hF₀ramsey⟩ := exists_cliqueFree_isEdgeRamsey₂ h₀ h₁
    have hF₀_le : F₀.cliqueNum ≤ m := cliqueNum_le_of_cliqueFree_succ hF₀free
    by_cases hle : H₀.cliqueNum ≤ H₁.cliqueNum
    · have : Fintype W₁ := Fintype.ofFinite W₁
      let e₁ := Fintype.equivFin W₁
      let H₁' : SimpleGraph (Fin (Fintype.card W₁)) := H₁.comap e₁.symm
      have iso₁ : H₁ ≃g H₁' := { toEquiv := e₁, map_rel_iff' := fun {u v} ↦ by simp [H₁'] }
      have hH₁'_num : H₁'.cliqueNum = m := by
        rw [← iso_cliqueNum_eq iso₁]; exact (max_eq_right hle).symm
      refine ⟨V₀ ⊕ Fin (Fintype.card W₁), inferInstance, F₀ ⊕g H₁', ?_,
        Embedding.sumInl.isContained.isEdgeRamsey₂ hF₀ramsey⟩
      rw [sum_cliqueNum_eq, hH₁'_num]
      exact max_eq_right hF₀_le
    · have : Fintype W₀ := Fintype.ofFinite W₀
      let e₀ := Fintype.equivFin W₀
      let H₀' : SimpleGraph (Fin (Fintype.card W₀)) := H₀.comap e₀.symm
      have iso₀ : H₀ ≃g H₀' := { toEquiv := e₀, map_rel_iff' := fun {u v} ↦ by simp [H₀'] }
      have hH₀'_num : H₀'.cliqueNum = m := by
        rw [← iso_cliqueNum_eq iso₀]; exact (max_eq_left (le_of_not_ge hle)).symm
      refine ⟨V₀ ⊕ Fin (Fintype.card W₀), inferInstance, F₀ ⊕g H₀', ?_,
        Embedding.sumInl.isContained.isEdgeRamsey₂ hF₀ramsey⟩
      rw [sum_cliqueNum_eq, hH₀'_num]
      exact max_eq_right hF₀_le

/-- **Clique-number-preserving multicolor edge-Ramsey theorem**: for any finite nonempty palette
`κ` and any family `H` of finite simple graphs, there exists a finite simple graph `F` with
`F.cliqueNum = Finset.univ.sup (fun i ↦ (H i).cliqueNum)` and `F.IsEdgeRamsey H`. -/
theorem exists_cliqueNum_eq_isEdgeRamsey
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {W : κ → Type*} [∀ i, Finite (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.cliqueNum = Finset.univ.sup (fun i ↦ (H i).cliqueNum) ∧ F.IsEdgeRamsey H := by
  classical
  let m : ℕ := Finset.univ.sup (fun i ↦ (H i).cliqueNum)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset κ) Finset.univ_nonempty
    (fun i ↦ (H i).cliqueNum)
  by_cases hm0 : m = 0
  · have hE₀ : IsEmpty (W i₀) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact cliqueNum_ne_zero_of_finite (H i₀) (hi₀.symm.trans hm0)
    refine ⟨Empty, inferInstance, ⊥, ?_, isEdgeRamsey_iff.mpr fun C ↦ ⟨i₀, ?_⟩⟩
    · rw [cliqueNum_of_isEmpty]; exact hm0.symm
    · exact ⟨⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩⟩
  · have hFree : ∀ i, (H i).CliqueFree (m + 1) := fun i ↦
      cliqueFree_succ_of_cliqueNum_le (Finset.le_sup (f := fun i ↦ (H i).cliqueNum)
        (Finset.mem_univ i))
    obtain ⟨V₀, _, F₀, hF₀free, hF₀ramsey⟩ := exists_cliqueFree_isEdgeRamsey hFree
    have hF₀_le : F₀.cliqueNum ≤ m := cliqueNum_le_of_cliqueFree_succ hF₀free
    have : Fintype (W i₀) := Fintype.ofFinite (W i₀)
    let e₀ := Fintype.equivFin (W i₀)
    let H₀' : SimpleGraph (Fin (Fintype.card (W i₀))) := (H i₀).comap e₀.symm
    have iso₀ : H i₀ ≃g H₀' := { toEquiv := e₀, map_rel_iff' := fun {u v} ↦ by simp [H₀'] }
    have hH₀'_num : H₀'.cliqueNum = m := by rw [← iso_cliqueNum_eq iso₀, ← hi₀]
    refine ⟨V₀ ⊕ Fin (Fintype.card (W i₀)), inferInstance, F₀ ⊕g H₀', ?_,
      Embedding.sumInl.isContained.isEdgeRamsey hF₀ramsey⟩
    rw [sum_cliqueNum_eq, hH₀'_num]
    exact max_eq_right hF₀_le

/-- Concrete `[Nontrivial]` separation and sharpness witnesses for clique-preserving Ramsey
graphs: `(pathGraph 3, pathGraph 3)` admits a finite `K₃`-free (`CliqueFree 3`) edge-Ramsey host
graph `F` on a nontrivial vertex type (`F ≠ ⊥`), whereas for every `m ≥ 2` and `k ≤ m`, any
graph `F` that is two-color edge-Ramsey for `(K_m, K_m)` must contain `K_m` and therefore cannot
be `K_k`-free. -/
theorem exists_nontrivial_cliqueFree_isEdgeRamsey₂_witness :
    (∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      Nontrivial V ∧ F ≠ ⊥ ∧ F.CliqueFree 3 ∧ F.IsEdgeRamsey₂ (pathGraph 3) (pathGraph 3)) ∧
    (∀ {m k : ℕ}, 2 ≤ m → k ≤ m → ∀ {V : Type*} (F : SimpleGraph V),
      F.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin m)) →
        (⊤ : SimpleGraph (Fin m)) ⊑ F ∧ ¬ F.CliqueFree k) := by
  constructor
  · have hP3_free : (pathGraph 3).CliqueFree 3 :=
      (isAcyclic_pathGraph 3).cliqueFree le_rfl
    obtain ⟨V, hVfin, F, hFfree, hFramsey⟩ := exists_cliqueFree_isEdgeRamsey₂ hP3_free hP3_free
    let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 0
    obtain hP3_in | hP3_in := isEdgeRamsey₂_iff.mp hFramsey C
    · have hF_in : pathGraph 3 ⊑ F := hP3_in.mono_right C.labelGraph_le
      obtain ⟨g⟩ := hF_in
      have hnt : Nontrivial V := ⟨⟨g 0, g 1, fun h ↦ absurd (g.injective h) (by decide)⟩⟩
      have hne : F ≠ ⊥ := fun hbot ↦ by
        have hadj := g.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1)
        have hbot_adj : (⊥ : SimpleGraph V).Adj (g 0) (g 1) := hbot ▸ hadj
        exact hbot_adj
      exact ⟨V, hVfin, F, hnt, hne, hFfree, hFramsey⟩
    · have h1 : C.labelGraph 1 = ⊥ := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj]
        simp only [bot_adj, iff_false, not_exists]
        intro _ h
        exact absurd h (by decide)
      rw [h1] at hP3_in
      obtain ⟨g⟩ := hP3_in
      exact absurd (g.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1)) (by simp)
  · intro m k hm hk V F hRamsey
    let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 0
    have h1 : C.labelGraph 1 = ⊥ := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj]
      simp only [bot_adj, iff_false, not_exists]
      intro _ h
      exact absurd h (by decide)
    have hKm_ne_bot : (⊤ : SimpleGraph (Fin m)) ≠ ⊥ := fun hbot ↦ by
      have hadj : (⊤ : SimpleGraph (Fin m)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      have hbot_adj : (⊥ : SimpleGraph (Fin m)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := hbot ▸ hadj
      exact hbot_adj
    have hKm_in : (⊤ : SimpleGraph (Fin m)) ⊑ F := by
      rcases isEdgeRamsey₂_iff.mp hRamsey C with h0 | h1in
      · exact h0.mono_right C.labelGraph_le
      · exact absurd (h1 ▸ h1in) (free_bot hKm_ne_bot)
    exact ⟨hKm_in, fun hfree ↦ hKm_in.not_cliqueFree (hfree.mono hk)⟩

end MainTheorems

end SimpleGraph
