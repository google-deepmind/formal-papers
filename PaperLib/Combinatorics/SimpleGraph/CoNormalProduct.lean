/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Co-Normal (Disjunctive) Graph Product and Powers

This module develops the binary co-normal (disjunctive) product `G.coNormalProd H` and the
`m`-fold co-normal power `G.coNormalPow m` of simple graphs, together with their metric,
independence, fractional coloring, and complex orthogonal rank properties under standard Lean
axioms.

Given simple graphs `G` on `V` and `H` on `W`, two pairs `(u₁, w₁)` and `(u₂, w₂)` are adjacent
in `G.coNormalProd H` if and only if `G.Adj u₁ u₂` or `H.Adj w₁ w₂`. In the `m`-fold co-normal
power `G.coNormalPow m` on `Fin m → V`, two tuples `u, v` are adjacent if and only if
`G.Adj (u k) (v k)` for some coordinate `k : Fin m`.

## Main definitions

* `PaperLib.SimpleGraph.coNormalProd`: binary co-normal (disjunctive) product of simple graphs.
* `PaperLib.SimpleGraph.Iso.coNormalProdComm`, `PaperLib.SimpleGraph.Iso.coNormalProdAssoc`,
  `PaperLib.SimpleGraph.Iso.coNormalProdCongr`: structural graph isomorphisms for `coNormalProd`.
* `PaperLib.SimpleGraph.coNormalPow`: `m`-fold co-normal power on `Fin m → V`.
* `PaperLib.SimpleGraph.coNormalPowZeroIso`, `PaperLib.SimpleGraph.coNormalPowOneIso`,
  `PaperLib.SimpleGraph.coNormalPowSuccIso`, `PaperLib.SimpleGraph.Iso.coNormalPowCongr`:
  canonical graph isomorphisms for co-normal powers.

## Main results

* `PaperLib.SimpleGraph.ediam_coNormalProd_le_two`: preservation of diameter at most `2` under
  binary co-normal product.
* `PaperLib.SimpleGraph.indepNum_coNormalProd`: multiplicativity of the independence number under
  `coNormalProd`.
* `PaperLib.SimpleGraph.not_isIsolated_coNormalPow`,
  `PaperLib.SimpleGraph.ediam_coNormalPow_le_two`, `PaperLib.SimpleGraph.indepNum_coNormalPow`:
  non-isolation, diameter bound, and independence number formula for co-normal powers.
* `PaperLib.SimpleGraph.fractionalChromaticNumber_coNormalProd`,
  `PaperLib.SimpleGraph.fractionalChromaticNumber_coNormalPow`: multiplicativity of the fractional
  chromatic number under binary co-normal products and co-normal powers.
* `PaperLib.SimpleGraph.le_orthogonalRank_of_isNClique`,
  `PaperLib.SimpleGraph.cliqueNum_le_orthogonalRank`: clique-number lower bound on the complex
  orthogonal rank.
* `PaperLib.SimpleGraph.HasOrthogonalRep.coNormalProd`,
  `PaperLib.SimpleGraph.orthogonalRank_coNormalProd_le`,
  `PaperLib.SimpleGraph.HasOrthogonalRep.coNormalPow`,
  `PaperLib.SimpleGraph.orthogonalRank_coNormalPow_le`: submultiplicativity of complex orthogonal
  rank via Kronecker products of representations.

## References

* Gert Sabidussi, *Graph multiplication*, Math. Z. 72 (1959), 446–457,
  `doi:10.1007/bf01162967`.
* László Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979),
  1–7, `doi:10.1109/tit.1979.1055985`.
* Michael Larsen, James Propp, and Daniel Ullman, *The fractional chromatic number of Mycielski's
  graphs*, J. Graph Theory 19 (1995), 411–416, `doi:10.1002/jgt.3190190313`.
* Richard Hammack, Wilfried Imrich, and Sandi Klavžar, *Handbook of Product Graphs*, 2nd ed.,
  CRC Press, Boca Raton, FL, 2011, `doi:10.1201/b10959`.
* Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Universitext, Springer,
  New York, 2011, `doi:10.1007/978-1-4614-1939-6`.
* Anushko Chattopadhyay, Ambuj, Rakesh Das, Smritikana Patra, Chitrak Roychowdhury, et al.,
  *Conclusive Identification Via Noisy Classical Channel: Superactivation and Quantum
  Advantage*, arXiv:2604.00089 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

section CoNormalProd

variable {U V V₁ V₂ W W₁ W₂ : Type*}
variable {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} {I : _root_.SimpleGraph U}

/-- The **co-normal (disjunctive) product** of simple graphs `G` on `V` and `H` on `W`: two pairs
`p, q : V × W` are adjacent iff `G.Adj p.1 q.1` or `H.Adj p.2 q.2`. -/
@[expose]
def coNormalProd (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    _root_.SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ h.imp G.adj_symm H.adj_symm⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) (H.loopless.irrefl _)⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.coNormalProd`. -/
theorem coNormalProd_def (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) (p q : V × W) :
    (coNormalProd G H).Adj p q = (G.Adj p.1 q.1 ∨ H.Adj p.2 q.2) :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.coNormalProd`. -/
@[simp, grind =]
theorem coNormalProd_adj {p q : V × W} :
    (coNormalProd G H).Adj p q ↔ G.Adj p.1 q.1 ∨ H.Adj p.2 q.2 :=
  Iff.rfl

/-- Adjacency in `coNormalProd G H` is decidable whenever factor adjacencies are decidable. -/
instance instDecidableRelCoNormalProdAdj (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (coNormalProd G H).Adj :=
  fun p q ↦ inferInstanceAs <| Decidable (G.Adj p.1 q.1 ∨ H.Adj p.2 q.2)

/-- Subgraph monotonicity of the binary co-normal product. -/
@[gcongr]
theorem coNormalProd_mono {G₁ G₂ : _root_.SimpleGraph V} {H₁ H₂ : _root_.SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : coNormalProd G₁ H₁ ≤ coNormalProd G₂ H₂ :=
  fun _ _ h ↦ h.imp (fun hg ↦ hG hg) (fun hh ↦ hH hh)

/-- Adjacency along a constant second coordinate in `coNormalProd G H` reduces to `G`. -/
theorem coNormalProd_adj_left_iff {u₁ u₂ : V} {w : W} :
    (coNormalProd G H).Adj (u₁, w) (u₂, w) ↔ G.Adj u₁ u₂ := by
  simp

/-- Adjacency along a constant first coordinate in `coNormalProd G H` reduces to `H`. -/
theorem coNormalProd_adj_right_iff {u : V} {w₁ w₂ : W} :
    (coNormalProd G H).Adj (u, w₁) (u, w₂) ↔ H.Adj w₁ w₂ := by
  simp

/-- Commutativity graph isomorphism for the co-normal product. -/
@[expose, simps!, simps toEquiv]
def Iso.coNormalProdComm (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    coNormalProd G H ≃g coNormalProd H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by simp [or_comm]

/-- Associativity graph isomorphism for the co-normal product. -/
@[expose, simps!, simps toEquiv]
def Iso.coNormalProdAssoc (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (I : _root_.SimpleGraph U) :
    coNormalProd (coNormalProd G H) I ≃g coNormalProd G (coNormalProd H I) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' := by simp [or_assoc]

/-- Congruence graph isomorphism for the co-normal product. -/
@[expose, simps!, simps toEquiv]
def Iso.coNormalProdCongr {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂}
    {H₁ : _root_.SimpleGraph W₁} {H₂ : _root_.SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    coNormalProd G₁ H₁ ≃g coNormalProd G₂ H₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by
    simp [e₁.map_rel_iff, e₂.map_rel_iff]

/-- If `p.1` is not isolated in `G`, then `p` is not isolated in `coNormalProd G H`. -/
theorem not_isIsolated_coNormalProd_left {p : V × W} (h : ¬ G.IsIsolated p.1) :
    ¬ (coNormalProd G H).IsIsolated p := by
  intro hiso
  apply h
  intro v hv
  exact hiso (v, p.2) (Or.inl hv)

/-- If `p.2` is not isolated in `H`, then `p` is not isolated in `coNormalProd G H`. -/
theorem not_isIsolated_coNormalProd_right {p : V × W} (h : ¬ H.IsIsolated p.2) :
    ¬ (coNormalProd G H).IsIsolated p := by
  intro hiso
  apply h
  intro w hw
  exact hiso (p.1, w) (Or.inr hw)

private lemma exists_adj_or_two_step_of_edist_le_two {α : Type*} {G : _root_.SimpleGraph α}
    {u v : α} (hdist : G.edist u v ≤ 2) (hne : u ≠ v) :
    G.Adj u v ∨ ∃ w : α, G.Adj u w ∧ G.Adj w v := by
  have hneTop : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hdist
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hneTop
  have hlen : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp ▸ hdist
    exact_mod_cast this
  cases p with
  | nil => exact absurd rfl hne
  | cons h₁ p₁ =>
    cases p₁ with
    | nil => exact Or.inl h₁
    | cons h₂ p₂ =>
      cases p₂ with
      | nil => exact Or.inr ⟨_, h₁, h₂⟩
      | cons _ _ => simp at hlen

private lemma edist_le_two_of_adj {α : Type*} {G : _root_.SimpleGraph α} {u v : α}
    (h : G.Adj u v) : G.edist u v ≤ 2 :=
  (G.edist_le (.cons h .nil)).trans (by norm_num)

private lemma edist_le_two_of_two_step {α : Type*} {G : _root_.SimpleGraph α} {u w v : α}
    (h₁ : G.Adj u w) (h₂ : G.Adj w v) : G.edist u v ≤ 2 :=
  (G.edist_le (.cons h₁ (.cons h₂ .nil))).trans (by norm_num)

/-- If both `G` and `H` have extended diameter at most `2`, then so does `coNormalProd G H`. -/
theorem ediam_coNormalProd_le_two (hG : G.ediam ≤ 2) (hH : H.ediam ≤ 2) :
    (coNormalProd G H).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun p q ↦ ?_
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      subst hpq; simp
    · have hdist : H.edist p.2 q.2 ≤ 2 := H.edist_le_ediam.trans hH
      rcases exists_adj_or_two_step_of_edist_le_two hdist h2 with hadj | ⟨w, hw₁, hw₂⟩
      · exact edist_le_two_of_adj (G := coNormalProd G H) (Or.inr hadj)
      · exact edist_le_two_of_two_step (G := coNormalProd G H) (w := (p.1, w))
          (Or.inr hw₁) (Or.inr hw₂)
  · have hdist : G.edist p.1 q.1 ≤ 2 := G.edist_le_ediam.trans hG
    rcases exists_adj_or_two_step_of_edist_le_two hdist h1 with hadj | ⟨u, hu₁, hu₂⟩
    · exact edist_le_two_of_adj (G := coNormalProd G H) (Or.inl hadj)
    · exact edist_le_two_of_two_step (G := coNormalProd G H) (w := (u, p.2))
        (Or.inl hu₁) (Or.inl hu₂)

/-- The Cartesian product of independent sets in `G` and `H` is independent in
`coNormalProd G H`. -/
theorem IsIndepSet.coNormalProd_prod {s : Set V} {t : Set W}
    (hs : G.IsIndepSet s) (ht : H.IsIndepSet t) :
    (coNormalProd G H).IsIndepSet (s ×ˢ t) := by
  intro p hp q hq _ hadj
  rcases hadj with hG | hH
  · exact hs hp.1 hq.1 (G.ne_of_adj hG) hG
  · exact ht hp.2 hq.2 (H.ne_of_adj hH) hH

/-- The first-coordinate projection of an independent set in `coNormalProd G H` is independent in
`G`. -/
theorem IsIndepSet.image_fst_of_coNormalProd {s : Set (V × W)}
    (hs : (coNormalProd G H).IsIndepSet s) : G.IsIndepSet (Prod.fst '' s) := by
  rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩ huv hG
  have hpq : p ≠ q := fun h ↦ huv (congrArg Prod.fst h)
  exact hs hp hq hpq (Or.inl hG)

/-- The second-coordinate projection of an independent set in `coNormalProd G H` is independent in
`H`. -/
theorem IsIndepSet.image_snd_of_coNormalProd {s : Set (V × W)}
    (hs : (coNormalProd G H).IsIndepSet s) : H.IsIndepSet (Prod.snd '' s) := by
  rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩ huv hH
  have hpq : p ≠ q := fun h ↦ huv (congrArg Prod.snd h)
  exact hs hp hq hpq (Or.inr hH)

/-- Multiplicativity of the independence number under the binary co-normal product:
$\alpha(G * H) = \alpha(G)\,\alpha(H)$. -/
theorem indepNum_coNormalProd [Finite V] [Finite W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (coNormalProd G H).indepNum = G.indepNum * H.indepNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSind, hScard⟩ := (coNormalProd G H).exists_isNIndepSet_indepNum
    have h1 : G.IsIndepSet ((S.image Prod.fst : Finset V) : Set V) := by
      simpa only [Finset.coe_image] using IsIndepSet.image_fst_of_coNormalProd hSind
    have h2 : H.IsIndepSet ((S.image Prod.snd : Finset W) : Set W) := by
      simpa only [Finset.coe_image] using IsIndepSet.image_snd_of_coNormalProd hSind
    have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc (coNormalProd G H).indepNum = S.card := hScard.symm
      _ ≤ (S.image Prod.fst ×ˢ S.image Prod.snd).card := Finset.card_le_card hsub
      _ = (S.image Prod.fst).card * (S.image Prod.snd).card := Finset.card_product _ _
      _ ≤ G.indepNum * H.indepNum :=
        Nat.mul_le_mul h1.card_le_indepNum h2.card_le_indepNum
  · obtain ⟨A, hAind, hAcard⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨B, hBind, hBcard⟩ := H.exists_isNIndepSet_indepNum
    have hAB : (coNormalProd G H).IsIndepSet ((A ×ˢ B : Finset (V × W)) : Set (V × W)) := by
      simpa only [Finset.coe_product] using IsIndepSet.coNormalProd_prod hAind hBind
    calc G.indepNum * H.indepNum = A.card * B.card := by rw [hAcard, hBcard]
      _ = (A ×ˢ B).card := (Finset.card_product A B).symm
      _ ≤ (coNormalProd G H).indepNum := hAB.card_le_indepNum

end CoNormalProd

section CoNormalPow

variable {V W : Type*} {G : _root_.SimpleGraph V}

/-- The `m`-fold **co-normal power** of a simple graph `G` on vertex set `Fin m → V`: two
`m`-tuples `u, v` are adjacent iff `G.Adj (u k) (v k)` for some coordinate `k : Fin m`. -/
@[expose]
def coNormalPow (G : _root_.SimpleGraph V) (m : ℕ) : _root_.SimpleGraph (Fin m → V) where
  Adj u v := ∃ k : Fin m, G.Adj (u k) (v k)
  symm := ⟨fun _ _ ⟨k, hk⟩ ↦ ⟨k, G.adj_symm hk⟩⟩
  loopless := ⟨fun _ ⟨_, hk⟩ ↦ G.loopless.irrefl _ hk⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.coNormalPow`. -/
theorem coNormalPow_def (G : _root_.SimpleGraph V) (m : ℕ) (u v : Fin m → V) :
    (coNormalPow G m).Adj u v = ∃ k : Fin m, G.Adj (u k) (v k) :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.coNormalPow`. -/
@[simp, grind =]
theorem coNormalPow_adj {m : ℕ} {u v : Fin m → V} :
    (coNormalPow G m).Adj u v ↔ ∃ k : Fin m, G.Adj (u k) (v k) :=
  Iff.rfl

/-- Adjacency in `coNormalPow G m` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelCoNormalPowAdj (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (coNormalPow G m).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (∃ k : Fin m, G.Adj (u k) (v k))

/-- Subgraph monotonicity of the `m`-fold co-normal power. -/
@[gcongr]
theorem coNormalPow_mono {G₁ G₂ : _root_.SimpleGraph V} (h : G₁ ≤ G₂) (m : ℕ) :
    coNormalPow G₁ m ≤ coNormalPow G₂ m :=
  fun _ _ ⟨k, hk⟩ ↦ ⟨k, h hk⟩

/-- Canonical graph isomorphism between `coNormalPow G 0` and the single-vertex edgeless graph. -/
@[expose]
def coNormalPowZeroIso (G : _root_.SimpleGraph V) :
    coNormalPow G 0 ≃g (⊥ : _root_.SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv _ := funext fun i ↦ Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' {_ _} := ⟨False.elim, fun ⟨k, _⟩ ↦ k.elim0⟩

/-- Canonical graph isomorphism `coNormalPow G 1 ≃g G` evaluating at `0 : Fin 1`. -/
@[expose, simps!, simps toEquiv]
def coNormalPowOneIso (G : _root_.SimpleGraph V) : coNormalPow G 1 ≃g G where
  toFun u := u 0
  invFun v _ := v
  left_inv u := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, coNormalPow_adj]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨k, hk⟩ ↦ by rwa [Fin.eq_zero k] at hk⟩

/-- Canonical graph isomorphism `coNormalPow G (m + 1) ≃g coNormalProd G (coNormalPow G m)`
splitting off coordinate `0`. -/
@[expose, simps!, simps toEquiv]
def coNormalPowSuccIso (G : _root_.SimpleGraph V) (m : ℕ) :
    coNormalPow G (m + 1) ≃g coNormalProd G (coNormalPow G m) where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  left_inv u := Fin.cons_self_tail u
  right_inv p := by ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, coNormalProd_adj, coNormalPow_adj, Fin.tail]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨0, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨k, hk⟩
      exact Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) k hk

/-- Congruence graph isomorphism for the `m`-fold co-normal power. -/
@[expose, simps!, simps toEquiv]
def Iso.coNormalPowCongr {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) (m : ℕ) :
    coNormalPow G m ≃g coNormalPow H m where
  toEquiv := Equiv.piCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' {u v} := by
    change (coNormalPow H m).Adj (fun k ↦ e (u k)) (fun k ↦ e (v k)) ↔
      (coNormalPow G m).Adj u v
    simp [e.map_rel_iff]

/-- If `m ≥ 1` and `G` has no isolated vertices, then `coNormalPow G m` has no isolated
vertices. -/
theorem not_isIsolated_coNormalPow {m : ℕ} (hm : 1 ≤ m) (hG : ∀ v, ¬ G.IsIsolated v)
    (u : Fin m → V) : ¬ (coNormalPow G m).IsIsolated u := by
  intro hiso
  let k : Fin m := ⟨0, hm⟩
  apply hG (u k)
  intro v hv
  exact hiso (fun _ ↦ v) ⟨k, hv⟩

/-- If `G` has extended diameter at most `2`, then `coNormalPow G m` has extended diameter at
most `2` for every `m : ℕ`. -/
theorem ediam_coNormalPow_le_two (hG : G.ediam ≤ 2) (m : ℕ) :
    (coNormalPow G m).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin m, u k ≠ v k := Function.ne_iff.mp huv
    have hdist : G.edist (u k) (v k) ≤ 2 := G.edist_le_ediam.trans hG
    rcases exists_adj_or_two_step_of_edist_le_two hdist hk with hadj | ⟨w, hw₁, hw₂⟩
    · exact edist_le_two_of_adj (G := coNormalPow G m) ⟨k, hadj⟩
    · exact edist_le_two_of_two_step (G := coNormalPow G m) (w := fun _ ↦ w) ⟨k, hw₁⟩ ⟨k, hw₂⟩

private lemma iso_indepNum_le {V₁ V₂ : Type*} [Finite V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.indepNum ≤ G₂.indepNum := by
  classical
  obtain ⟨S, hSind, hScard⟩ := G₁.exists_isNIndepSet_indepNum
  have hmap : G₂.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) := by
    rintro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact hSind hu hv (fun h ↦ hxy (congrArg e h)) (e.map_rel_iff.mp hadj)
  calc G₁.indepNum = S.card := hScard.symm
    _ = (S.map e.toEquiv.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ G₂.indepNum := hmap.card_le_indepNum

private lemma iso_indepNum_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.indepNum = G₂.indepNum :=
  le_antisymm (iso_indepNum_le e) (iso_indepNum_le e.symm)

/-- Multiplicativity of the independence number under co-normal powers:
$\alpha(G^{*m}) = \alpha(G)^m$. -/
theorem indepNum_coNormalPow [Finite V] (G : _root_.SimpleGraph V) (m : ℕ) :
    (coNormalPow G m).indepNum = G.indepNum ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, iso_indepNum_eq (coNormalPowZeroIso G), ← cliqueNum_compl, compl_bot,
      cliqueNum_top]
    simp
  | succ m ih =>
    rw [pow_succ', iso_indepNum_eq (coNormalPowSuccIso G m), indepNum_coNormalProd, ih]

end CoNormalPow

section FractionalChromaticNumber

variable {V W : Type*}

private lemma vertexWeight_eq_sum_filter [Fintype V] (G : _root_.SimpleGraph V)
    (γ : Finset V → ℝ) (v : V) [DecidablePred (fun S : Finset V ↦ v ∈ S)] :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets.filter (fun S ↦ v ∈ S), γ S := by
  rw [vertexWeight_def]
  congr 1
  ext S
  simp [mem_indepSets_iff]

private lemma fractionalChromaticNumber_coNormalProd_le [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (coNormalProd G H).fractionalChromaticNumber ≤
      G.fractionalChromaticNumber * H.fractionalChromaticNumber := by
  classical
  obtain ⟨γG, hγG, htotG⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨γH, hγH, htotH⟩ := H.exists_isFractionalColoring_eq_fractionalChromaticNumber
  let f : Finset V × Finset W → Finset (V × W) := fun p ↦ p.1 ×ˢ p.2
  let γ : Finset (V × W) → ℝ := fun S ↦
    ∑ p ∈ (G.indepSets ×ˢ H.indepSets).filter (fun p ↦ f p = S), γG p.1 * γH p.2
  have hmaps : ∀ p ∈ G.indepSets ×ˢ H.indepSets, f p ∈ (coNormalProd G H).indepSets := by
    intro p hp
    rw [Finset.mem_product, mem_indepSets_iff, mem_indepSets_iff] at hp
    rw [mem_indepSets_iff]
    simpa only [f, Finset.coe_product] using IsIndepSet.coNormalProd_prod hp.1 hp.2
  have hγ : (coNormalProd G H).IsFractionalColoring γ := by
    rw [isFractionalColoring_def]
    refine ⟨fun S _ ↦ Finset.sum_nonneg fun p hp ↦ ?_, fun x ↦ ?_⟩
    · have hp' := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_product] at hp'
      exact mul_nonneg (hγG.nonneg hp'.1) (hγH.nonneg hp'.2)
    · rcases x with ⟨v, w⟩
      rw [vertexWeight_eq_sum_filter]
      let A := G.indepSets.filter (fun S₁ ↦ v ∈ S₁)
      let B := H.indepSets.filter (fun S₂ ↦ w ∈ S₂)
      have hmaps_vw : ∀ p ∈ A ×ˢ B,
          f p ∈ (coNormalProd G H).indepSets.filter (fun S ↦ (v, w) ∈ S) := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        refine ⟨hmaps p (Finset.mem_product.mpr ⟨hp.1.1, hp.2.1⟩), ?_⟩
        exact Finset.mem_product.mpr ⟨hp.1.2, hp.2.2⟩
      have hfiber : ∀ S ∈ (coNormalProd G H).indepSets.filter (fun S ↦ (v, w) ∈ S),
          γ S = ∑ p ∈ (A ×ˢ B).filter (fun p ↦ f p = S), γG p.1 * γH p.2 := by
        intro S hS
        have hvwS : (v, w) ∈ S := (Finset.mem_filter.mp hS).2
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, A, B]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, rfl⟩
          have hvw' := Finset.mem_product.mp hvwS
          exact ⟨⟨⟨hp1, hvw'.1⟩, ⟨hp2, hvw'.2⟩⟩, rfl⟩
        · rintro ⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, hEq⟩
          exact ⟨⟨hp1, hp2⟩, hEq⟩
      have hsum_vw :
          ∑ S ∈ (coNormalProd G H).indepSets.filter (fun S ↦ (v, w) ∈ S), γ S =
            G.vertexWeight γG v * H.vertexWeight γH w := by
        rw [Finset.sum_congr rfl hfiber,
          Finset.sum_fiberwise_of_maps_to hmaps_vw (fun p ↦ γG p.1 * γH p.2),
          Finset.sum_product, ← Finset.sum_mul_sum,
          ← vertexWeight_eq_sum_filter, ← vertexWeight_eq_sum_filter]
      rw [hsum_vw]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ G.vertexWeight γG v * H.vertexWeight γH w :=
          mul_le_mul (hγG.one_le_vertexWeight v) (hγH.one_le_vertexWeight w)
            zero_le_one (zero_le_one.trans (hγG.one_le_vertexWeight v))
  have htot : (coNormalProd G H).totalWeight γ =
      G.fractionalChromaticNumber * H.fractionalChromaticNumber := by
    rw [totalWeight_def,
      Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ γG p.1 * γH p.2),
      Finset.sum_product, ← Finset.sum_mul_sum, ← totalWeight_def, ← totalWeight_def,
      htotG, htotH]
  exact (fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot

private lemma le_fractionalChromaticNumber_coNormalProd [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    G.fractionalChromaticNumber * H.fractionalChromaticNumber ≤
      (coNormalProd G H).fractionalChromaticNumber := by
  classical
  obtain ⟨μG, hμG, hsumG⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  obtain ⟨μH, hμH, hsumH⟩ := H.exists_isFractionalClique_eq_fractionalChromaticNumber
  let μ : V × W → ℝ := fun p ↦ μG p.1 * μH p.2
  have hμ : (coNormalProd G H).IsFractionalClique μ := by
    rw [isFractionalClique_def]
    refine ⟨fun p ↦ mul_nonneg (hμG.nonneg p.1) (hμH.nonneg p.2), fun S hS ↦ ?_⟩
    have hSind : (coNormalProd G H).IsIndepSet (S : Set (V × W)) := mem_indepSets_iff.mp hS
    have hS₁ : S.image Prod.fst ∈ G.indepSets := by
      rw [mem_indepSets_iff]
      simpa only [Finset.coe_image] using IsIndepSet.image_fst_of_coNormalProd hSind
    have hS₂ : S.image Prod.snd ∈ H.indepSets := by
      rw [mem_indepSets_iff]
      simpa only [Finset.coe_image] using IsIndepSet.image_snd_of_coNormalProd hSind
    have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ S, μ p
        ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, μ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun p _ _ ↦ mul_nonneg (hμG.nonneg p.1) (hμH.nonneg p.2)
      _ = (∑ v ∈ S.image Prod.fst, μG v) * (∑ w ∈ S.image Prod.snd, μH w) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ 1 * 1 := mul_le_mul (hμG.sum_le_one hS₁) (hμH.sum_le_one hS₂)
          (Finset.sum_nonneg fun w _ ↦ hμH.nonneg w) zero_le_one
      _ = 1 := one_mul 1
  have hsum : ∑ p : V × W, μ p =
      G.fractionalChromaticNumber * H.fractionalChromaticNumber := by
    calc ∑ p : V × W, μ p
        = ∑ v : V, ∑ w : W, μG v * μH w := Fintype.sum_prod_type μ
      _ = (∑ v : V, μG v) * (∑ w : W, μH w) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = G.fractionalChromaticNumber * H.fractionalChromaticNumber := by rw [hsumG, hsumH]
  rw [← (coNormalProd G H).fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum]
  exact le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- Multiplicativity of the fractional chromatic number under the binary co-normal product:
$\chi_f(G * H) = \chi_f(G)\,\chi_f(H)$. -/
theorem fractionalChromaticNumber_coNormalProd [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (coNormalProd G H).fractionalChromaticNumber =
      G.fractionalChromaticNumber * H.fractionalChromaticNumber :=
  le_antisymm (fractionalChromaticNumber_coNormalProd_le G H)
    (le_fractionalChromaticNumber_coNormalProd G H)

/-- Multiplicativity of the fractional chromatic number under `m`-fold co-normal powers:
$\chi_f(G^{*m}) = \chi_f(G)^m$. -/
theorem fractionalChromaticNumber_coNormalPow [Fintype V] (G : _root_.SimpleGraph V) (m : ℕ) :
    (coNormalPow G m).fractionalChromaticNumber = G.fractionalChromaticNumber ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, (coNormalPowZeroIso G).fractionalChromaticNumber_eq,
      fractionalChromaticNumber_bot_of_nonempty]
  | succ m ih =>
    rw [pow_succ', (coNormalPowSuccIso G m).fractionalChromaticNumber_eq,
      fractionalChromaticNumber_coNormalProd, ih]

end FractionalChromaticNumber

section OrthogonalRank

variable {V W : Type*}

/-- Every `k`-clique in `G` forces the complex orthogonal rank of `G` to be at least `k`. -/
theorem le_orthogonalRank_of_isNClique [Fintype V] {G : _root_.SimpleGraph V}
    {s : Finset V} {k : ℕ} (hs : G.IsNClique k s) : k ≤ G.orthogonalRank := by
  let d := G.orthogonalRank
  obtain ⟨f, hf0, hforth⟩ := (hasOrthogonalRep_def G d).mp G.hasOrthogonalRep_orthogonalRank
  -- Step 1: Show `(f u)_{u ∈ s}` is linearly independent over `ℂ` by taking inner products.
  have hli : LinearIndependent ℂ (fun u : s ↦ f u.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w
    have hzero : ∑ j : Fin d, star (f w.val j) * (∑ u : s, c u • f u.val) j = 0 := by
      rw [hc]; simp
    have hswap :
        ∑ j : Fin d, star (f w.val j) * (∑ u : s, c u • f u.val) j =
          ∑ u : s, c u * (∑ j : Fin d, star (f w.val j) * f u.val j) := by
      calc ∑ j : Fin d, star (f w.val j) * (∑ u : s, c u • f u.val) j
          = ∑ j : Fin d, ∑ u : s, c u * (star (f w.val j) * f u.val j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
        _ = ∑ u : s, ∑ j : Fin d, c u * (star (f w.val j) * f u.val j) := Finset.sum_comm
        _ = ∑ u : s, c u * (∑ j : Fin d, star (f w.val j) * f u.val j) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.mul_sum]
    have hsingle :
        ∑ u : s, c u * (∑ j : Fin d, star (f w.val j) * f u.val j) =
          c w * (∑ j : Fin d, star (f w.val j) * f w.val j) := by
      refine Finset.sum_eq_single w (fun u _ huw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w) h)
      have hne : w.val ≠ u.val := fun heq ↦ huw (Subtype.ext heq.symm)
      rw [hforth w.val u.val (hs.isClique w.property u.property hne), mul_zero]
    have hprod : c w * (∑ j : Fin d, star (f w.val j) * f w.val j) = 0 := by
      rw [← hsingle, ← hswap, hzero]
    have hnorm_ne : ∑ j : Fin d, star (f w.val j) * f w.val j ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, f w.val j₀ ≠ 0 := Function.ne_iff.mp (hf0 w.val)
      have hpos : 0 < ∑ j : Fin d, Complex.normSq (f w.val j) :=
        lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
          (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (f w.val j)) (Finset.mem_univ j₀))
      have hcast :
          ∑ j : Fin d, star (f w.val j) * f w.val j =
            ((∑ j : Fin d, Complex.normSq (f w.val j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa [mul_comm] using Complex.mul_conj (f w.val j)
      rw [hcast]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    exact (mul_eq_zero.mp hprod).resolve_right hnorm_ne
  -- Step 2: Compare `|s| = k` against `finrank ℂ (Fin d → ℂ) = d`.
  have hcard : Fintype.card s ≤ Module.finrank ℂ (Fin d → ℂ) := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hs.card_eq, Module.finrank_fin_fun] at hcard
  exact hcard

/-- The clique number is a lower bound on the complex orthogonal rank: $\omega(G) \le \xi(G)$. -/
theorem cliqueNum_le_orthogonalRank [Fintype V] (G : _root_.SimpleGraph V) :
    G.cliqueNum ≤ G.orthogonalRank := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact le_orthogonalRank_of_isNClique hs

/-- The Kronecker product of complex orthogonal representations of `G` and `H` is a complex
orthogonal representation of `coNormalProd G H`. -/
theorem HasOrthogonalRep.coNormalProd {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    {d₁ d₂ : ℕ} (hG : G.HasOrthogonalRep d₁) (hH : H.HasOrthogonalRep d₂) :
    (coNormalProd G H).HasOrthogonalRep (d₁ * d₂) := by
  rw [hasOrthogonalRep_def] at hG hH ⊢
  obtain ⟨f, hf0, hforth⟩ := hG
  obtain ⟨g, hg0, hgorth⟩ := hH
  refine ⟨fun p k ↦ f p.1 (finProdFinEquiv.symm k).1 * g p.2 (finProdFinEquiv.symm k).2,
    fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · -- Step 1: Non-vanishing of the Kronecker product vector at `p = (p.1, p.2)`.
    obtain ⟨i, hi⟩ : ∃ i : Fin d₁, f p.1 i ≠ 0 := Function.ne_iff.mp (hf0 p.1)
    obtain ⟨j, hj⟩ : ∃ j : Fin d₂, g p.2 j ≠ 0 := Function.ne_iff.mp (hg0 p.2)
    intro hzero
    have hval := congrFun hzero (finProdFinEquiv (i, j))
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at hval
    exact mul_ne_zero hi hj hval
  · -- Step 2: Factor the Hermitian inner product into the product of factor inner products.
    have hsum :
        ∑ k : Fin (d₁ * d₂),
            star (f p.1 (finProdFinEquiv.symm k).1 * g p.2 (finProdFinEquiv.symm k).2) *
              (f q.1 (finProdFinEquiv.symm k).1 * g q.2 (finProdFinEquiv.symm k).2) =
          (∑ i : Fin d₁, star (f p.1 i) * f q.1 i) *
            (∑ j : Fin d₂, star (g p.2 j) * g q.2 j) := by
      calc ∑ k : Fin (d₁ * d₂),
              star (f p.1 (finProdFinEquiv.symm k).1 * g p.2 (finProdFinEquiv.symm k).2) *
                (f q.1 (finProdFinEquiv.symm k).1 * g q.2 (finProdFinEquiv.symm k).2)
          = ∑ ij : Fin d₁ × Fin d₂,
              star (f p.1 ij.1 * g p.2 ij.2) * (f q.1 ij.1 * g q.2 ij.2) := by
            refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ rfl
        _ = ∑ i : Fin d₁, ∑ j : Fin d₂,
              (star (f p.1 i) * f q.1 i) * (star (g p.2 j) * g q.2 j) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_mul]
            ring
        _ = (∑ i : Fin d₁, star (f p.1 i) * f q.1 i) *
              (∑ j : Fin d₂, star (g p.2 j) * g q.2 j) := (Finset.sum_mul_sum _ _ _ _).symm
    rw [hsum]
    rcases hpq with hGadj | hHadj
    · rw [hforth p.1 q.1 hGadj, zero_mul]
    · rw [hgorth p.2 q.2 hHadj, mul_zero]

/-- Submultiplicativity of complex orthogonal rank under the binary co-normal product:
$\xi(G * H) \le \xi(G)\,\xi(H)$. -/
theorem orthogonalRank_coNormalProd_le [Fintype V] [Fintype W]
    (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (coNormalProd G H).orthogonalRank ≤ G.orthogonalRank * H.orthogonalRank :=
  orthogonalRank_le_of_hasOrthogonalRep
    (HasOrthogonalRep.coNormalProd G.hasOrthogonalRep_orthogonalRank
      H.hasOrthogonalRep_orthogonalRank)

/-- Iterated Kronecker power of a complex orthogonal representation for `coNormalPow G m`. -/
theorem HasOrthogonalRep.coNormalPow {G : _root_.SimpleGraph V} {d : ℕ}
    (hG : G.HasOrthogonalRep d) (m : ℕ) :
    (coNormalPow G m).HasOrthogonalRep (d ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine (HasOrthogonalRep.congr (coNormalPowZeroIso G)).mpr ?_
    rw [hasOrthogonalRep_def]
    refine ⟨fun _ _ ↦ 1, fun _ h ↦ one_ne_zero (congrFun h 0), fun _ _ hadj ↦ hadj.elim⟩
  | succ m ih =>
    rw [pow_succ']
    exact (HasOrthogonalRep.congr (coNormalPowSuccIso G m)).mpr
      (HasOrthogonalRep.coNormalProd hG ih)

/-- Submultiplicativity of complex orthogonal rank under `m`-fold co-normal powers:
$\xi(G^{*m}) \le \xi(G)^m$. -/
theorem orthogonalRank_coNormalPow_le [Fintype V] (G : _root_.SimpleGraph V) (m : ℕ) :
    (coNormalPow G m).orthogonalRank ≤ G.orthogonalRank ^ m :=
  orthogonalRank_le_of_hasOrthogonalRep (HasOrthogonalRep.coNormalPow
    G.hasOrthogonalRep_orthogonalRank m)

end OrthogonalRank

section BenchmarkWitnesses

/-- The $5$-cycle has extended diameter at most $2$. -/
theorem ediam_cycleGraph_five_le_two : (cycleGraph 5).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have hd : ∀ d : Fin 5, v - u = d → (cycleGraph 5).edist u v ≤ 2 := by
    intro d
    fin_cases d <;> intro h
    · have huv : u = v := (sub_eq_zero.mp h).symm
      subst huv; simp
    · exact edist_le_two_of_adj (G := cycleGraph 5) (Or.inr h)
    · have hv : v = u + 2 := eq_add_of_sub_eq' h
      have h1 : (cycleGraph 5).Adj u (u + 1) := Or.inr (by simp)
      have h2 : (cycleGraph 5).Adj (u + 1) v := Or.inr (by subst hv; abel)
      exact edist_le_two_of_two_step (G := cycleGraph 5) h1 h2
    · have hv : v = u + 3 := eq_add_of_sub_eq' h
      have h1 : (cycleGraph 5).Adj u (u - 1) := Or.inl (by simp)
      have h2 : (cycleGraph 5).Adj (u - 1) v := Or.inl (by
        subst hv
        have : (u - 1) - (u + 3) = -(4 : Fin 5) := by abel
        rw [this]; decide)
      exact edist_le_two_of_two_step (G := cycleGraph 5) h1 h2
    · have hv : v = u + 4 := eq_add_of_sub_eq' h
      have hvu : u - v = 1 := by
        subst hv
        have : u - (u + 4) = -(4 : Fin 5) := by abel
        rw [this]; decide
      exact edist_le_two_of_adj (G := cycleGraph 5) (Or.inl hvu)
  exact hd (v - u) rfl

/-- Fractional chromatic number of the second co-normal power of the $5$-cycle:
$\chi_f(C_5^{*2}) = 25 / 4$. -/
theorem fractionalChromaticNumber_cycleGraph_five_coNormalPow_two :
    (coNormalPow (cycleGraph 5) 2).fractionalChromaticNumber = 25 / 4 := by
  rw [fractionalChromaticNumber_coNormalPow, fractionalChromaticNumber_cycleGraph_five]
  norm_num

/-- Diameter witness for the second co-normal power of the $5$-cycle:
$\mathrm{ediam}(C_5^{*2}) \le 2$. -/
theorem ediam_cycleGraph_five_coNormalPow_two :
    (coNormalPow (cycleGraph 5) 2).ediam ≤ 2 :=
  ediam_coNormalPow_le_two ediam_cycleGraph_five_le_two 2

/-- Submultiplicativity witness for the orthogonal rank of $K_2 * K_2$. -/
theorem orthogonalRank_top_fin_two_coNormalProd :
    (coNormalProd (⊤ : _root_.SimpleGraph (Fin 2))
      (⊤ : _root_.SimpleGraph (Fin 2))).orthogonalRank ≤ 4 := by
  calc (coNormalProd (⊤ : _root_.SimpleGraph (Fin 2))
          (⊤ : _root_.SimpleGraph (Fin 2))).orthogonalRank
      ≤ (⊤ : _root_.SimpleGraph (Fin 2)).orthogonalRank *
          (⊤ : _root_.SimpleGraph (Fin 2)).orthogonalRank :=
        orthogonalRank_coNormalProd_le _ _
    _ = 4 := by rw [orthogonalRank_top_fin_two]

/-- Exact evaluation witness $\xi(K_2 * K_2) = 4$. -/
theorem orthogonalRank_top_fin_two_coNormalProd_eq :
    (coNormalProd (⊤ : _root_.SimpleGraph (Fin 2))
      (⊤ : _root_.SimpleGraph (Fin 2))).orthogonalRank = 4 := by
  have htop :
      coNormalProd (⊤ : _root_.SimpleGraph (Fin 2)) (⊤ : _root_.SimpleGraph (Fin 2)) = ⊤ := by
    ext p q
    simp only [coNormalProd_adj, top_adj, ne_eq, Prod.ext_iff]
    tauto
  rw [htop, orthogonalRank_top]
  decide

/-- Non-degeneracy witness for $C_5 * C_5$: both an adjacent pair and a non-adjacent distinct pair
occur in `coNormalProd (cycleGraph 5) (cycleGraph 5)`. -/
theorem cycleGraph_five_coNormalProd_adj_and_not_adj :
    (coNormalProd (cycleGraph 5) (cycleGraph 5)).Adj ((0 : Fin 5), (0 : Fin 5)) (1, 2) ∧
      ¬ (coNormalProd (cycleGraph 5) (cycleGraph 5)).Adj ((0 : Fin 5), (0 : Fin 5)) (2, 2) := by
  simp only [coNormalProd_adj, cycleGraph_adj]
  decide

end BenchmarkWitnesses

end SimpleGraph

end PaperLib
