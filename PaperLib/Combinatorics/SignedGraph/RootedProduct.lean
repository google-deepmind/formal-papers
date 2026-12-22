/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Rooted Products of Simple and Signed Graphs, Godsil–McKay Determinant, and Schwenk's Formula

Heterogeneous and uniform rooted products of unsigned (`SimpleGraph V`) and signed
(`SimpleGraph.SignedGraph V`) simple graphs, connectedness and bipartite-fiber clique
localization, the signed and unsigned Godsil–McKay determinant formula (1978), and Schwenk's
rational and pointwise characteristic polynomial formulas (1974), under standard Lean axioms.

## Main declarations
* `SimpleGraph.rootedProduct`, `SimpleGraph.uniformRootedProduct`,
  `SimpleGraph.uniformRootedProductIso`, `SimpleGraph.Connected.uniformRootedProduct`,
  `SimpleGraph.IsNClique.snd_eq_of_uniformRootedProduct`,
  `SimpleGraph.isNClique_top_uniformRootedProduct_iff`.
* `SimpleGraph.SignedGraph.rootedProduct`, `SimpleGraph.SignedGraph.uniformRootedProduct`,
  `SimpleGraph.SignedGraph.uniformRootedProductSignedIso`,
  `SimpleGraph.SignedGraph.uniformRootedProductRootSignedIso`.
* `SimpleGraph.SignedGraph.godsilMcKayMatrix`, `SimpleGraph.godsilMcKayMatrix`,
  `SimpleGraph.SignedGraph.charpoly_rootedProduct`, `SimpleGraph.charpoly_rootedProduct`,
  `SimpleGraph.SignedGraph.algebraMap_charpoly_uniformRootedProduct`,
  `SimpleGraph.SignedGraph.eval_charpoly_uniformRootedProduct`.

## References

* Farzaneh Ramezani, *Some non-sign-symmetric signed graphs with symmetric spectrum*,
  arXiv:1909.06821 (2019) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix Polynomial
namespace SimpleGraph

/-! ### 1. Unsigned Heterogeneous and Uniform Rooted Products -/
section UnsignedHeterogeneous
variable {V : Type*} {W : V → Type*}
/-- Heterogeneous rooted product of `G` with fiber graphs `H` rooted at `r` on `Σ v : V, W v`. -/
def rootedProduct (G : SimpleGraph V) (H : ∀ v, SimpleGraph (W v)) (r : ∀ v, W v) :
    SimpleGraph (Σ v, W v) where
  Adj p q := (∃ h : p.1 = q.1, (H p.1).Adj p.2 (h ▸ q.2)) ∨
    (G.Adj p.1 q.1 ∧ p.2 = r p.1 ∧ q.2 = r q.1)
  symm := ⟨by
    rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ (⟨heq, hadj⟩ | ⟨hg, hr₁, hr₂⟩)
    · dsimp only at heq hadj ⊢; subst heq; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨hg.symm, hr₂, hr₁⟩⟩
  loopless := ⟨by
    rintro ⟨v, w⟩ (⟨h, hadj⟩ | ⟨hg, _, _⟩); (· cases h; exact (H v).loopless.irrefl w hadj)
    exact G.loopless.irrefl v hg⟩

theorem rootedProduct_def (G : SimpleGraph V) (H : ∀ v, SimpleGraph (W v)) (r : ∀ v, W v) :
    (G.rootedProduct H r).Adj = fun p q ↦ (∃ h : p.1 = q.1, (H p.1).Adj p.2 (h ▸ q.2)) ∨
      (G.Adj p.1 q.1 ∧ p.2 = r p.1 ∧ q.2 = r q.1) := by rfl

@[simp, grind =] theorem rootedProduct_adj {G : SimpleGraph V} {H : ∀ v, SimpleGraph (W v)}
    {r : ∀ v, W v} {p q : Σ v, W v} : (G.rootedProduct H r).Adj p q ↔
      (∃ h : p.1 = q.1, (H p.1).Adj p.2 (h ▸ q.2)) ∨
        (G.Adj p.1 q.1 ∧ p.2 = r p.1 ∧ q.2 = r q.1) := by rfl

@[grind =] theorem rootedProduct_adj_mk_same {G : SimpleGraph V}
    {H : ∀ v, SimpleGraph (W v)} {r : ∀ v, W v} {v : V} {w₁ w₂ : W v} :
    (G.rootedProduct H r).Adj ⟨v, w₁⟩ ⟨v, w₂⟩ ↔ (H v).Adj w₁ w₂ :=
  ⟨fun h ↦ (rootedProduct_adj.mp h).elim (fun ⟨heq, hadj⟩ ↦ by cases heq; exact hadj)
    fun ⟨hg, _, _⟩ ↦ absurd hg (G.loopless.irrefl v),
    fun h ↦ rootedProduct_adj.mpr (Or.inl ⟨rfl, h⟩)⟩

theorem rootedProduct_adj_mk_of_ne {G : SimpleGraph V} {H : ∀ v, SimpleGraph (W v)}
    {r : ∀ v, W v} {v₁ v₂ : V} (hne : v₁ ≠ v₂) {w₁ : W v₁} {w₂ : W v₂} :
    (G.rootedProduct H r).Adj ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ ↔ G.Adj v₁ v₂ ∧ w₁ = r v₁ ∧ w₂ = r v₂ :=
  ⟨fun h ↦ (rootedProduct_adj.mp h).resolve_left fun ⟨heq, _⟩ ↦ hne heq,
    fun h ↦ rootedProduct_adj.mpr (Or.inr h)⟩

@[grind =] theorem rootedProduct_adj_root {G : SimpleGraph V} {H : ∀ v, SimpleGraph (W v)}
    {r : ∀ v, W v} {v₁ v₂ : V} :
    (G.rootedProduct H r).Adj ⟨v₁, r v₁⟩ ⟨v₂, r v₂⟩ ↔ G.Adj v₁ v₂ :=
  ⟨fun h ↦ (rootedProduct_adj.mp h).elim
    (fun ⟨heq, hadj⟩ ↦ by cases heq; exact absurd hadj ((H v₁).loopless.irrefl (r v₁)))
    fun ⟨hg, _, _⟩ ↦ hg, fun h ↦ rootedProduct_adj.mpr (Or.inr ⟨h, rfl, rfl⟩)⟩

/-- Decidability of adjacency in `G.rootedProduct H r`. -/
instance instDecidableRelRootedProductAdj [DecidableEq V] [∀ v, DecidableEq (W v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : ∀ v, SimpleGraph (W v))
    [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) : DecidableRel (G.rootedProduct H r).Adj :=
  fun _ _ ↦ by rw [rootedProduct_adj]; exact instDecidableOr
end UnsignedHeterogeneous

section UnsignedUniform
variable {V W : Type*}
/-- Uniform rooted product of `G : SimpleGraph V` and `H : SimpleGraph W` rooted at `r : W`. -/
def uniformRootedProduct (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = r ∧ q.2 = r)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hv, hh⟩ ↦ Or.inl ⟨hv.symm, hh.symm⟩)
    fun ⟨hg, hr₁, hr₂⟩ ↦ Or.inr ⟨hg.symm, hr₂, hr₁⟩⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, hh⟩ ↦ H.loopless.irrefl p.2 hh)
    fun ⟨hg, _, _⟩ ↦ G.loopless.irrefl p.1 hg⟩

theorem uniformRootedProduct_def (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    (G.uniformRootedProduct H r).Adj = fun p q ↦
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = r ∧ q.2 = r) := by rfl

@[simp, grind =] theorem uniformRootedProduct_adj {G : SimpleGraph V} {H : SimpleGraph W} {r : W}
    {p q : V × W} : (G.uniformRootedProduct H r).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = r ∧ q.2 = r) := by rfl

@[grind =] theorem uniformRootedProduct_adj_same_fst {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} {v : V} {w₁ w₂ : W} :
    (G.uniformRootedProduct H r).Adj (v, w₁) (v, w₂) ↔ H.Adj w₁ w₂ :=
  ⟨fun h ↦ ((uniformRootedProduct_adj.mp h).resolve_right fun ⟨hg, _, _⟩ ↦
    G.loopless.irrefl v hg).2, fun h ↦ uniformRootedProduct_adj.mpr (Or.inl ⟨rfl, h⟩)⟩

@[grind =] theorem uniformRootedProduct_adj_root {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} {v₁ v₂ : V} : (G.uniformRootedProduct H r).Adj (v₁, r) (v₂, r) ↔ G.Adj v₁ v₂ :=
  ⟨fun h ↦ ((uniformRootedProduct_adj.mp h).resolve_left fun ⟨_, hh⟩ ↦
    H.loopless.irrefl r hh).1, fun h ↦ uniformRootedProduct_adj.mpr (Or.inr ⟨h, rfl, rfl⟩)⟩

/-- Decidability of adjacency in `G.uniformRootedProduct H r`. -/
instance instDecidableRelUniformRootedProductAdj [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) :
    DecidableRel (G.uniformRootedProduct H r).Adj :=
  fun _ _ ↦ by rw [uniformRootedProduct_adj]; exact instDecidableOr

/-- Canonical isomorphism from `G.uniformRootedProduct H r` to constant-fiber rooted product. -/
def uniformRootedProductIso (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    G.uniformRootedProduct H r ≃g G.rootedProduct (fun _ ↦ H) (fun _ ↦ r) where
  toEquiv := (Equiv.sigmaEquivProd V W).symm
  map_rel_iff' {p q} := by
    rcases p with ⟨v₁, w₁⟩; rcases q with ⟨v₂, w₂⟩
    simp only [Equiv.sigmaEquivProd_symm_apply, rootedProduct_adj, uniformRootedProduct_adj]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl <;> (rintro ⟨h, hadj⟩; subst h; exact ⟨rfl, hadj⟩)

theorem uniformRootedProductIso_def (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    (G.uniformRootedProductIso H r).toEquiv = (Equiv.sigmaEquivProd V W).symm := by rfl

@[simp, grind =] theorem uniformRootedProductIso_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (p : V × W) : G.uniformRootedProductIso H r p = ⟨p.1, p.2⟩ := by rfl

@[simp, grind =] theorem uniformRootedProductIso_symm_apply (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (p : Σ _ : V, W) :
    (G.uniformRootedProductIso H r).symm p = (p.1, p.2) := by rfl

/-- If `G` and `H` are connected, then `G.uniformRootedProduct H r` is connected. -/
theorem Connected.uniformRootedProduct {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (r : W) : (G.uniformRootedProduct H r).Connected where
  preconnected := fun ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ ↦ by
    let f₁ : H →g G.uniformRootedProduct H r := ⟨(v₁, ·), uniformRootedProduct_adj_same_fst.mpr⟩
    let f₂ : H →g G.uniformRootedProduct H r := ⟨(v₂, ·), uniformRootedProduct_adj_same_fst.mpr⟩
    let g : G →g G.uniformRootedProduct H r := ⟨(·, r), uniformRootedProduct_adj_root.mpr⟩
    exact ((hH.preconnected w₁ r).map f₁).trans
      (((hG.preconnected v₁ v₂).map g).trans ((hH.preconnected r w₂).map f₂))
  nonempty := let ⟨v₀⟩ := hG.nonempty; ⟨(v₀, r)⟩

/-- A non-root vertex `(v, w)` (`w ≠ r`) is adjacent only to fiber-`v` neighbors in `H`. -/
theorem uniformRootedProduct_adj_of_ne_root {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} {v : V} {w : W} (hw : w ≠ r) (q : V × W) :
    (G.uniformRootedProduct H r).Adj (v, w) q ↔ q.1 = v ∧ H.Adj w q.2 :=
  ⟨fun h ↦ (uniformRootedProduct_adj.mp h).elim (fun ⟨hq, hh⟩ ↦ ⟨hq.symm, hh⟩)
    fun ⟨_, hwr, _⟩ ↦ absurd hwr hw,
    fun ⟨hq, hh⟩ ↦ uniformRootedProduct_adj.mpr (Or.inl ⟨hq.symm, hh⟩)⟩

/-- Every `n`-clique (`3 ≤ n`) in `G.uniformRootedProduct H r` with bipartite `H` lies in
`V × {r}`. -/
theorem IsNClique.snd_eq_of_uniformRootedProduct {G : SimpleGraph V} {H : SimpleGraph W} {r : W}
    {n : ℕ} {s : Finset (V × W)} (hs : (G.uniformRootedProduct H r).IsNClique n s) (hn : 3 ≤ n)
    (hH : H.IsBipartite) : ∀ p ∈ s, p.2 = r := by
  classical
  rintro ⟨v₀, w₀⟩ hp₀; by_contra hw₀
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by
    rw [Finset.card_erase_of_mem hp₀, hs.card_eq]; omega : 1 < (s.erase (v₀, w₀)).card)
  have hp₁s := Finset.mem_of_mem_erase hp₁; have hp₂s := Finset.mem_of_mem_erase hp₂
  obtain ⟨hv₁, hh₀₁⟩ := (uniformRootedProduct_adj_of_ne_root hw₀ p₁).mp
    (hs.isClique hp₀ hp₁s (Finset.ne_of_mem_erase hp₁).symm)
  obtain ⟨hv₂, hh₀₂⟩ := (uniformRootedProduct_adj_of_ne_root hw₀ p₂).mp
    (hs.isClique hp₀ hp₂s (Finset.ne_of_mem_erase hp₂).symm)
  have hadj₁₂ := (uniformRootedProduct_adj.mp (hs.isClique hp₁s hp₂s hp₁₂)).resolve_right
    fun ⟨hg, _, _⟩ ↦ G.ne_of_adj hg (hv₁.trans hv₂.symm)
  obtain ⟨c⟩ := hH
  have := Fin.val_ne_of_ne (c.valid hh₀₁); have := Fin.val_ne_of_ne (c.valid hh₀₂)
  have := Fin.val_ne_of_ne (c.valid hadj₁₂.2); omega

/-- On finite `V`, the root copy `{(v, r) | v : V}` is a `|V|`-clique in `⊤ ∘_r H`. -/
theorem isNClique_top_uniformRootedProduct [Fintype V] (H : SimpleGraph W) (r : W) :
    ((⊤ : SimpleGraph V).uniformRootedProduct H r).IsNClique (Fintype.card V)
      (Finset.univ.map ⟨fun v ↦ (v, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
  rw [isNClique_iff]; refine ⟨fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, by simp⟩
  simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hp₁ hp₂
  rcases hp₁ with ⟨v₁, rfl⟩; rcases hp₂ with ⟨v₂, rfl⟩
  exact uniformRootedProduct_adj_root.mpr fun hv ↦ hne (congrArg (·, r) hv)

/-- For `3 ≤ Fintype.card V` and bipartite `H`, `{(v, r) | v : V}` is the unique `|V|`-clique. -/
theorem IsNClique.eq_univ_map_of_top_uniformRootedProduct [Fintype V] {H : SimpleGraph W} {r : W}
    {s : Finset (V × W)}
    (hs : ((⊤ : SimpleGraph V).uniformRootedProduct H r).IsNClique (Fintype.card V) s)
    (hV : 3 ≤ Fintype.card V) (hH : H.IsBipartite) :
    s = Finset.univ.map ⟨fun v ↦ (v, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  classical
  exact Finset.eq_of_subset_of_card_le (fun p hp ↦ Finset.mem_map.mpr
    ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl (hs.snd_eq_of_uniformRootedProduct hV hH p hp).symm⟩)
    (by simp [hs.card_eq])

/-- Characterization of `|V|`-cliques in `⊤ ∘_r H` for `3 ≤ Fintype.card V` and bipartite `H`. -/
theorem isNClique_top_uniformRootedProduct_iff [Fintype V] {H : SimpleGraph W} {r : W}
    (hV : 3 ≤ Fintype.card V) (hH : H.IsBipartite) (s : Finset (V × W)) :
    ((⊤ : SimpleGraph V).uniformRootedProduct H r).IsNClique (Fintype.card V) s ↔
      s = Finset.univ.map ⟨fun v ↦ (v, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
  ⟨fun hs ↦ hs.eq_univ_map_of_top_uniformRootedProduct hV hH,
    fun h ↦ h ▸ isNClique_top_uniformRootedProduct H r⟩
end UnsignedUniform

/-! ### 2. Signed Heterogeneous and Uniform Rooted Products -/
namespace SignedGraph
section SignedHeterogeneous
variable {V : Type*} {W : V → Type*}
private noncomputable def rootedProductAdjSign (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) : (Σ v, W v) → (Σ v, W v) → ℤˣ
  | ⟨v₁, w₁⟩, ⟨v₂, w₂⟩ => by
    classical exact
      if h : (S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ then
        if hpq : v₁ = v₂ then
          (P v₁).edgeSign (u := w₁) (v := hpq ▸ w₂) (by
            subst hpq
            exact (SimpleGraph.rootedProduct_adj_mk_same (H := fun v ↦ (P v).ground)).mp h)
        else S.edgeSign ((SimpleGraph.rootedProduct_adj.mp h).resolve_left fun ⟨e, _⟩ ↦ hpq e).1
      else 1

private theorem rootedProductAdjSign_symm (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) (p q : Σ v, W v) :
    rootedProductAdjSign S P r p q = rootedProductAdjSign S P r q p := by
  classical
  rcases p with ⟨v₁, w₁⟩; rcases q with ⟨v₂, w₂⟩; dsimp only [rootedProductAdjSign]
  by_cases h : (S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
  · simp only [h, h.symm, ↓reduceDIte]
    by_cases hv : v₁ = v₂
    · subst hv; simp only [↓reduceDIte]; exact ((P v₁).edgeSign_symm _).symm
    · simp only [hv, Ne.symm hv, ↓reduceDIte]; exact (S.edgeSign_symm _).symm
  · simp only [h, show ¬(S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj ⟨v₂, w₂⟩ ⟨v₁, w₁⟩
      from fun ha ↦ h ha.symm, ↓reduceDIte]

/-- Heterogeneous signed rooted product `S.rootedProduct P r` on `Σ v : V, W v`. -/
noncomputable def rootedProduct (S : SignedGraph V) (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) :
    SignedGraph (Σ v, W v) where
  ground := S.ground.rootedProduct (fun v ↦ (P v).ground) r
  sign e := Sym2.lift ⟨rootedProductAdjSign S P r, rootedProductAdjSign_symm S P r⟩ e.val

@[simp, grind =] theorem ground_rootedProduct (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) :
    (S.rootedProduct P r).ground = S.ground.rootedProduct (fun v ↦ (P v).ground) r := by rfl

theorem adj_rootedProduct {S : SignedGraph V} {P : ∀ v, SignedGraph (W v)} {r : ∀ v, W v}
    {p q : Σ v, W v} (h : (S.rootedProduct P r).ground.Adj p q) :
    (S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj p q := by
  rwa [ground_rootedProduct] at h

@[simp, grind =] theorem edgeSign_rootedProduct_mk_same (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) {v : V} {w₁ w₂ : W v}
    (h : (S.rootedProduct P r).ground.Adj ⟨v, w₁⟩ ⟨v, w₂⟩) :
    (S.rootedProduct P r).edgeSign h = (P v).edgeSign
      ((SimpleGraph.rootedProduct_adj_mk_same (H := fun v ↦ (P v).ground)).mp
        (adj_rootedProduct h)) := by
  classical
  have h' : (S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj ⟨v, w₁⟩ ⟨v, w₂⟩ := h
  change rootedProductAdjSign S P r ⟨v, w₁⟩ ⟨v, w₂⟩ = _
  dsimp only [rootedProductAdjSign]; simp only [h', ↓reduceDIte]

theorem edgeSign_rootedProduct_of_ne (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) {p q : Σ v, W v} (hne : p.1 ≠ q.1) (h : (S.rootedProduct P r).ground.Adj p q) :
    (S.rootedProduct P r).edgeSign h = S.edgeSign (((SimpleGraph.rootedProduct_adj.mp
      (adj_rootedProduct h)).resolve_left fun ⟨heq, _⟩ ↦ hne heq).1) := by
  classical
  rcases p with ⟨v₁, w₁⟩; rcases q with ⟨v₂, w₂⟩
  have h' : (S.ground.rootedProduct (fun v ↦ (P v).ground) r).Adj ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ := h
  change rootedProductAdjSign S P r ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ = _
  dsimp only [rootedProductAdjSign] at hne ⊢; simp only [h', hne, ↓reduceDIte]

@[simp, grind =] theorem edgeSign_rootedProduct_root (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) {v₁ v₂ : V}
    (h : (S.rootedProduct P r).ground.Adj ⟨v₁, r v₁⟩ ⟨v₂, r v₂⟩) :
    (S.rootedProduct P r).edgeSign h =
      S.edgeSign (SimpleGraph.rootedProduct_adj_root.mp (adj_rootedProduct h)) :=
  edgeSign_rootedProduct_of_ne S P r
    (S.ground.ne_of_adj (SimpleGraph.rootedProduct_adj_root.mp (adj_rootedProduct h))) h

theorem rootedProduct_toAllPos (G : SimpleGraph V) (H : ∀ v, SimpleGraph (W v)) (r : ∀ v, W v) :
    G.toAllPos.rootedProduct (fun v ↦ (H v).toAllPos) r = (G.rootedProduct H r).toAllPos :=
  ext_edgeSign (by rw [ground_rootedProduct, ground_toAllPos]; rfl) fun ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ ↦ by
    by_cases hv : v₁ = v₂
    · subst hv; rw [edgeSign_rootedProduct_mk_same]
      exact (edgeSign_toAllPos (H v₁) _).trans (edgeSign_toAllPos _ h₂).symm
    · rw [edgeSign_rootedProduct_of_ne _ _ _ hv h₁]
      exact (edgeSign_toAllPos G _).trans (edgeSign_toAllPos _ h₂).symm

@[simp, grind =] theorem rootedProduct_neg (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) : -(S.rootedProduct P r) = (-S).rootedProduct (fun v ↦ -P v) r :=
  ext_edgeSign (by rw [ground_neg, ground_rootedProduct, ground_rootedProduct]; rfl)
    fun ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ ↦ by
      rw [edgeSign_neg]; by_cases hv : v₁ = v₂
      · subst hv
        rw [edgeSign_rootedProduct_mk_same, edgeSign_rootedProduct_mk_same, edgeSign_neg]
      · rw [edgeSign_rootedProduct_of_ne _ _ _ hv h₁, edgeSign_rootedProduct_of_ne _ _ _ hv h₂,
          edgeSign_neg]

theorem rootedProduct_toAllNeg (G : SimpleGraph V) (H : ∀ v, SimpleGraph (W v)) (r : ∀ v, W v) :
    G.toAllNeg.rootedProduct (fun v ↦ (H v).toAllNeg) r = (G.rootedProduct H r).toAllNeg := by
  simp only [← neg_toAllPos, ← rootedProduct_neg, rootedProduct_toAllPos]
end SignedHeterogeneous

section SignedUniform
variable {V W : Type*}
/-- Uniform signed rooted product `S.uniformRootedProduct P r` on `V × W`. -/
noncomputable def uniformRootedProduct (S : SignedGraph V) (P : SignedGraph W) (r : W) :
    SignedGraph (V × W) where
  ground := S.ground.uniformRootedProduct P.ground r
  sign e := (S.rootedProduct (fun _ ↦ P) (fun _ ↦ r)).sign
    ((S.ground.uniformRootedProductIso P.ground r).toEmbedding.mapEdgeSet e)

@[simp, grind =] theorem ground_uniformRootedProduct (S : SignedGraph V) (P : SignedGraph W)
    (r : W) : (S.uniformRootedProduct P r).ground = S.ground.uniformRootedProduct P.ground r := by
  rfl

theorem adj_uniformRootedProduct {S : SignedGraph V} {P : SignedGraph W} {r : W} {p q : V × W}
    (h : (S.uniformRootedProduct P r).ground.Adj p q) :
    (S.ground.uniformRootedProduct P.ground r).Adj p q := by
  rwa [ground_uniformRootedProduct] at h

/-- Canonical signed isomorphism from `S.uniformRootedProduct P r` to constant-fiber product. -/
noncomputable def uniformRootedProductSignedIso (S : SignedGraph V) (P : SignedGraph W) (r : W) :
    SignedIso (S.uniformRootedProduct P r) (S.rootedProduct (fun _ ↦ P) (fun _ ↦ r)) where
  toIso := { toEquiv := (S.ground.uniformRootedProductIso P.ground r).toEquiv
             map_rel_iff' := (S.ground.uniformRootedProductIso P.ground r).map_rel_iff }
  map_edgeSign' _ := rfl

@[simp, grind =] theorem uniformRootedProductSignedIso_apply (S : SignedGraph V)
    (P : SignedGraph W) (r : W) (p : V × W) :
    S.uniformRootedProductSignedIso P r p = ⟨p.1, p.2⟩ := by rfl

@[simp, grind =] theorem edgeSign_uniformRootedProduct_same_fst (S : SignedGraph V)
    (P : SignedGraph W) (r : W) {v : V} {w₁ w₂ : W}
    (h : (S.uniformRootedProduct P r).ground.Adj (v, w₁) (v, w₂)) :
    (S.uniformRootedProduct P r).edgeSign h =
      P.edgeSign (uniformRootedProduct_adj_same_fst.mp (adj_uniformRootedProduct h)) := by
  rw [← (S.uniformRootedProductSignedIso P r).map_edgeSign h]
  exact edgeSign_rootedProduct_mk_same S (fun _ ↦ P) (fun _ ↦ r) _

theorem edgeSign_uniformRootedProduct_of_fst_ne (S : SignedGraph V) (P : SignedGraph W) (r : W)
    {p q : V × W} (hne : p.1 ≠ q.1) (h : (S.uniformRootedProduct P r).ground.Adj p q) :
    (S.uniformRootedProduct P r).edgeSign h = S.edgeSign (((uniformRootedProduct_adj.mp
      (adj_uniformRootedProduct h)).resolve_left fun ⟨heq, _⟩ ↦ hne heq).1) := by
  rw [← (S.uniformRootedProductSignedIso P r).map_edgeSign h]
  exact edgeSign_rootedProduct_of_ne S (fun _ ↦ P) (fun _ ↦ r) hne _

@[simp, grind =] theorem edgeSign_uniformRootedProduct_root (S : SignedGraph V)
    (P : SignedGraph W) (r : W) {v₁ v₂ : V}
    (h : (S.uniformRootedProduct P r).ground.Adj (v₁, r) (v₂, r)) :
    (S.uniformRootedProduct P r).edgeSign h =
      S.edgeSign (uniformRootedProduct_adj_root.mp (adj_uniformRootedProduct h)) :=
  edgeSign_uniformRootedProduct_of_fst_ne S P r
    (S.ground.ne_of_adj (uniformRootedProduct_adj_root.mp (adj_uniformRootedProduct h))) h

@[simp, grind =] theorem uniformRootedProduct_toAllPos (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) :
    G.toAllPos.uniformRootedProduct H.toAllPos r = (G.uniformRootedProduct H r).toAllPos :=
  ext_edgeSign (by rw [ground_uniformRootedProduct, ground_toAllPos]; rfl)
    fun ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ ↦ by
      by_cases hv : v₁ = v₂
      · subst hv; rw [edgeSign_uniformRootedProduct_same_fst]
        exact (edgeSign_toAllPos H _).trans (edgeSign_toAllPos _ h₂).symm
      · rw [edgeSign_uniformRootedProduct_of_fst_ne _ _ _ hv h₁]
        exact (edgeSign_toAllPos G _).trans (edgeSign_toAllPos _ h₂).symm

@[simp, grind =] theorem uniformRootedProduct_neg (S : SignedGraph V) (P : SignedGraph W)
    (r : W) : -(S.uniformRootedProduct P r) = (-S).uniformRootedProduct (-P) r :=
  ext_edgeSign (by rw [ground_neg, ground_uniformRootedProduct, ground_uniformRootedProduct]; rfl)
    fun ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ ↦ by
      rw [edgeSign_neg]; by_cases hv : v₁ = v₂
      · subst hv; rw [edgeSign_uniformRootedProduct_same_fst,
          edgeSign_uniformRootedProduct_same_fst, edgeSign_neg]
      · rw [edgeSign_uniformRootedProduct_of_fst_ne _ _ _ hv h₁,
          edgeSign_uniformRootedProduct_of_fst_ne _ _ _ hv h₂, edgeSign_neg]

@[simp, grind =] theorem uniformRootedProduct_toAllNeg (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) :
    G.toAllNeg.uniformRootedProduct H.toAllNeg r = (G.uniformRootedProduct H r).toAllNeg := by
  rw [← neg_toAllPos, ← neg_toAllPos, ← uniformRootedProduct_neg, uniformRootedProduct_toAllPos,
    neg_toAllPos]

/-- Canonical signed isomorphism between `S` and the root-copy induced signed subgraph. -/
noncomputable def uniformRootedProductRootSignedIso (S : SignedGraph V) (P : SignedGraph W)
    (r : W) : SignedIso S ((S.uniformRootedProduct P r).induce {p : V × W | p.2 = r}) where
  toIso := { toFun := fun v ↦ ⟨(v, r), rfl⟩, invFun := fun p ↦ p.val.1, left_inv := fun _ ↦ rfl,
             right_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ by cases hw; rfl,
             map_rel_iff' := fun {u v} ↦ by
               change (S.uniformRootedProduct P r).ground.Adj (u, r) (v, r) ↔ S.ground.Adj u v
               rw [ground_uniformRootedProduct, uniformRootedProduct_adj_root] }
  map_edgeSign' {u v} h := by
    have h' : (S.uniformRootedProduct P r).ground.Adj (u, r) (v, r) := by
      rw [ground_uniformRootedProduct, uniformRootedProduct_adj_root]; exact h
    exact ((S.uniformRootedProduct P r).edgeSign_induce _ h').trans
      (edgeSign_uniformRootedProduct_root S P r h')

@[simp, grind =] theorem uniformRootedProductRootSignedIso_apply (S : SignedGraph V)
    (P : SignedGraph W) (r : W) (v : V) :
    S.uniformRootedProductRootSignedIso P r v = ⟨(v, r), rfl⟩ := by rfl
end SignedUniform
end SignedGraph

/-! ### 3. Godsil–McKay Determinant Theorem and Schwenk's Formula -/
namespace SignedGraph
section GodsilMcKayDefs
variable {V : Type*} {W : V → Type*} [∀ v, Fintype (W v)]
/-- The `V × V` Godsil–McKay polynomial matrix associated to `S.rootedProduct P r`. -/
noncomputable def godsilMcKayMatrix (S : SignedGraph V) (P : ∀ v, SignedGraph (W v))
    (r : ∀ v, W v) : Matrix V V (Polynomial ℝ) :=
  Matrix.of fun u v ↦ by
    classical exact if u = v then (P u).charpoly
      else -Polynomial.C (S.adjMatrix ℝ u v) * ((P u).deleteVertex (r u)).charpoly

theorem godsilMcKayMatrix_def (S : SignedGraph V) (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) :
    S.godsilMcKayMatrix P r = Matrix.of fun u v ↦ by
      classical exact if u = v then (P u).charpoly
        else -Polynomial.C (S.adjMatrix ℝ u v) * ((P u).deleteVertex (r u)).charpoly := by rfl

@[simp, grind =] theorem godsilMcKayMatrix_apply_diag (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) (u : V) :
    S.godsilMcKayMatrix P r u u = (P u).charpoly := by classical simp [godsilMcKayMatrix_def]

@[simp, grind =] theorem godsilMcKayMatrix_apply_of_ne (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) {u v : V} [DecidableEq (W u)] (h : u ≠ v) :
    S.godsilMcKayMatrix P r u v =
      -Polynomial.C (S.adjMatrix ℝ u v) * ((P u).deleteVertex (r u)).charpoly := by
  rw [godsilMcKayMatrix_def, Matrix.of_apply]; classical
  rw [ite_eq_right_iff.mpr fun huv ↦ absurd huv h]; congr 1
  exact congrArg (@SignedGraph.charpoly _ ((P u).deleteVertex (r u))) (Subsingleton.elim _ _)

theorem godsilMcKayMatrix_apply [DecidableEq V] [∀ v, DecidableEq (W v)] (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) (u v : V) :
    S.godsilMcKayMatrix P r u v = if u = v then (P u).charpoly
      else -Polynomial.C (S.adjMatrix ℝ u v) * ((P u).deleteVertex (r u)).charpoly := by
  rcases eq_or_ne u v with rfl | h; (· simp); simp [h]
end GodsilMcKayDefs
end SignedGraph

section UnsignedGodsilMcKayDefs
variable {V : Type*} {W : V → Type*} [DecidableEq V] [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
/-- The `V × V` Godsil–McKay polynomial matrix associated to `G.rootedProduct H r`. -/
noncomputable def godsilMcKayMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) :
    Matrix V V (Polynomial ℝ) :=
  Matrix.of fun u v ↦ if u = v then ((H u).adjMatrix ℝ).charpoly
    else -Polynomial.C (G.adjMatrix ℝ u v) *
      (((H u).induce {w : W u | w ≠ r u}).adjMatrix ℝ).charpoly

theorem godsilMcKayMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) :
    G.godsilMcKayMatrix H r = Matrix.of fun u v ↦ if u = v then ((H u).adjMatrix ℝ).charpoly
      else -Polynomial.C (G.adjMatrix ℝ u v) *
        (((H u).induce {w : W u | w ≠ r u}).adjMatrix ℝ).charpoly := by rfl

@[simp, grind =] theorem godsilMcKayMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) (u v : V) :
    G.godsilMcKayMatrix H r u v = if u = v then ((H u).adjMatrix ℝ).charpoly
      else -Polynomial.C (G.adjMatrix ℝ u v) *
        (((H u).induce {w : W u | w ≠ r u}).adjMatrix ℝ).charpoly := by rfl
end UnsignedGodsilMcKayDefs

namespace SignedGraph
theorem godsilMcKayMatrix_toAllPos {V : Type*} {W : V → Type*} [DecidableEq V]
    [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) :
    G.toAllPos.godsilMcKayMatrix (fun v ↦ (H v).toAllPos) r = G.godsilMcKayMatrix H r :=
  Matrix.ext fun u v ↦ by
    rw [godsilMcKayMatrix_apply, SimpleGraph.godsilMcKayMatrix_apply]; split_ifs with h
    · exact charpoly_toAllPos (H u)
    · rw [adjMatrix_toAllPos, deleteVertex_toAllPos, charpoly_toAllPos]
section GodsilMcKayProof
private abbrev NonRoot {α : Type*} (r₀ : α) : Type _ := {w : α // w ≠ r₀}

private def singleFiberEquiv {α : Type*} [DecidableEq α] (r₀ : α) : Unit ⊕ NonRoot r₀ ≃ α where
  toFun := Sum.elim (fun _ ↦ r₀) Subtype.val
  invFun w := if h : w = r₀ then Sum.inl () else Sum.inr ⟨w, h⟩
  left_inv x := by rcases x with ⟨⟩ | ⟨w, hw⟩; (· simp); simp [hw]
  right_inv w := by by_cases h : w = r₀ <;> simp [h]

private def rootedSplitEquiv {V : Type*} {W : V → Type*} [∀ v, DecidableEq (W v)] (r : ∀ v, W v) :
    (V ⊕ (Σ v, NonRoot (r v))) ≃ (Σ v, W v) where
  toFun := Sum.elim (fun v ↦ ⟨v, r v⟩) fun ⟨v, w⟩ ↦ ⟨v, w.val⟩
  invFun p := if h : p.2 = r p.1 then Sum.inl p.1 else Sum.inr ⟨p.1, ⟨p.2, h⟩⟩
  left_inv x := by rcases x with v | ⟨v, ⟨w, hw⟩⟩; (· simp); simp [hw]
  right_inv := by rintro ⟨v, w⟩; by_cases h : w = r v <;> simp [h]

private noncomputable def fiberRow {α : Type*} (Q : SignedGraph α) (r₀ : α) :
    Matrix Unit (NonRoot r₀) (RatFunc ℝ) :=
  Matrix.of fun _ w ↦ algebraMap (Polynomial ℝ) (RatFunc ℝ) (-Polynomial.C (Q.adjMatrix ℝ r₀ w.val))

private noncomputable def fiberCol {α : Type*} (Q : SignedGraph α) (r₀ : α) :
    Matrix (NonRoot r₀) Unit (RatFunc ℝ) :=
  Matrix.of fun w _ ↦ algebraMap (Polynomial ℝ) (RatFunc ℝ) (-Polynomial.C (Q.adjMatrix ℝ w.val r₀))

private noncomputable def fiberBlock {α : Type*} [Fintype α] [DecidableEq α] (Q : SignedGraph α)
    (r₀ : α) : Matrix (NonRoot r₀) (NonRoot r₀) (RatFunc ℝ) :=
  (algebraMap (Polynomial ℝ) (RatFunc ℝ)).mapMatrix ((Q.deleteVertex r₀).adjMatrix ℝ).charmatrix

private theorem det_fiberBlock {α : Type*} [Fintype α] [DecidableEq α] (Q : SignedGraph α)
    (r₀ : α) : (fiberBlock Q r₀).det =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Q.deleteVertex r₀).charpoly := by
  rw [fiberBlock, ← RingHom.map_det, (Q.deleteVertex r₀).charpoly_eq_charpoly]; rfl

private theorem det_fiberBlock_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (Q : SignedGraph α) (r₀ : α) : (fiberBlock Q r₀).det ≠ 0 :=
  det_fiberBlock Q r₀ ▸ (map_ne_zero_iff _
    (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mpr
      (Q.deleteVertex r₀).monic_charpoly.ne_zero

@[instance_reducible] private noncomputable def invertibleFiberBlock {α : Type*} [Fintype α]
    [DecidableEq α] (Q : SignedGraph α) (r₀ : α) : Invertible (fiberBlock Q r₀) :=
  Matrix.invertibleOfIsUnitDet _ (IsUnit.mk0 _ (det_fiberBlock_ne_zero Q r₀))

private theorem adjMatrix_eq_of_iff {U₁ U₂ : Type*} {S₁ : SignedGraph U₁} {S₂ : SignedGraph U₂}
    {x₁ y₁ : U₁} {x₂ y₂ : U₂} (hadj : S₁.ground.Adj x₁ y₁ ↔ S₂.ground.Adj x₂ y₂)
    (hsign : ∀ h : S₁.ground.Adj x₁ y₁, S₁.edgeSign h = S₂.edgeSign (hadj.mp h)) :
    S₁.adjMatrix ℝ x₁ y₁ = S₂.adjMatrix ℝ x₂ y₂ := by
  by_cases h : S₁.ground.Adj x₁ y₁
  · rw [S₁.adjMatrix_apply_of_adj ℝ h, S₂.adjMatrix_apply_of_adj ℝ (hadj.mp h), hsign h]
  · rw [S₁.adjMatrix_apply_of_not_adj ℝ h, S₂.adjMatrix_apply_of_not_adj ℝ (h ∘ hadj.mpr)]

private theorem adjMatrix_deleteVertex_apply {α : Type*} (Q : SignedGraph α) (r₀ : α)
    (w₁ w₂ : NonRoot r₀) : (Q.deleteVertex r₀).adjMatrix ℝ w₁ w₂ = Q.adjMatrix ℝ w₁.val w₂.val :=
  adjMatrix_eq_of_iff Iff.rfl fun h ↦ Q.edgeSign_deleteVertex r₀ h

private theorem adjMatrix_rootedProduct_same {V : Type*} {W : V → Type*} (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) (v : V) (w₁ w₂ : W v) :
    (S.rootedProduct P r).adjMatrix ℝ ⟨v, w₁⟩ ⟨v, w₂⟩ = (P v).adjMatrix ℝ w₁ w₂ :=
  adjMatrix_eq_of_iff (by rw [ground_rootedProduct, SimpleGraph.rootedProduct_adj_mk_same])
    fun h ↦ edgeSign_rootedProduct_mk_same S P r h

private theorem adjMatrix_rootedProduct_root {V : Type*} {W : V → Type*} (S : SignedGraph V)
    (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) (u₁ u₂ : V) :
    (S.rootedProduct P r).adjMatrix ℝ ⟨u₁, r u₁⟩ ⟨u₂, r u₂⟩ = S.adjMatrix ℝ u₁ u₂ :=
  adjMatrix_eq_of_iff (by rw [ground_rootedProduct, SimpleGraph.rootedProduct_adj_root])
    fun h ↦ edgeSign_rootedProduct_root S P r h

private theorem single_fiber_schur_eq {α : Type*} [Fintype α] [DecidableEq α]
    (Q : SignedGraph α) (r₀ : α) :
    let _ : Invertible (fiberBlock Q r₀) := invertibleFiberBlock Q r₀
    algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X -
        (fiberRow Q r₀ * ⅟(fiberBlock Q r₀) * fiberCol Q r₀) () () =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) Q.charpoly /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (Q.deleteVertex r₀).charpoly := by
  let _ : Invertible (fiberBlock Q r₀) := invertibleFiberBlock Q r₀
  set ι := algebraMap (Polynomial ℝ) (RatFunc ℝ); let d := singleFiberEquiv r₀
  let A₁ : Matrix Unit Unit (RatFunc ℝ) := Matrix.of fun _ _ ↦ ι Polynomial.X
  have hblocks : ι.mapMatrix ((Q.adjMatrix ℝ).charmatrix.submatrix d d) =
      Matrix.fromBlocks A₁ (fiberRow Q r₀) (fiberCol Q r₀) (fiberBlock Q r₀) :=
    Matrix.ext fun i j ↦ by
      rcases i with ⟨⟩ | w₁ <;> rcases j with ⟨⟩ | w₂
      · simp [d, singleFiberEquiv, A₁]
      · simp [d, singleFiberEquiv, fiberRow, Matrix.charmatrix_apply,
          Matrix.diagonal_apply_ne _ w₂.property.symm, ι]
      · simp [d, singleFiberEquiv, fiberCol, Matrix.charmatrix_apply,
          Matrix.diagonal_apply_ne _ w₁.property, ι]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, d,
          singleFiberEquiv, Matrix.fromBlocks_apply₂₂, fiberBlock, Matrix.charmatrix_apply,
          adjMatrix_deleteVertex_apply]
        congr 2; by_cases h : w₁ = w₂; (· subst h; simp)
        simp [h, show w₁.val ≠ w₂.val from fun heq ↦ h (Subtype.ext heq)]
  have hschur := Matrix.det_fromBlocks₂₂ A₁ (fiberRow Q r₀) (fiberCol Q r₀) (fiberBlock Q r₀)
  have hdet : (ι.mapMatrix ((Q.adjMatrix ℝ).charmatrix.submatrix d d)).det = ι Q.charpoly := by
    rw [← RingHom.map_det, Matrix.det_submatrix_equiv_self, Q.charpoly_eq_charpoly]; rfl
  rw [← hblocks, hdet, det_fiberBlock, Matrix.det_unique] at hschur
  exact (eq_div_iff (det_fiberBlock Q r₀ ▸ det_fiberBlock_ne_zero Q r₀)).mpr
    (by simpa [A₁, mul_comm] using hschur.symm)

/-- **Signed Godsil–McKay Determinant Theorem** (with `[DecidableEq V]`). -/
theorem charpoly_rootedProduct_eq_det {V : Type*} {W : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (W v)] (S : SignedGraph V) (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) :
    (S.rootedProduct P r).charpoly = (S.godsilMcKayMatrix P r).det := by
  let _ : ∀ v, DecidableEq (W v) := fun _ ↦ Classical.typeDecidableEq _
  set ι := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  let _ : ∀ v, Invertible (fiberBlock (P v) (r v)) := fun v ↦ invertibleFiberBlock (P v) (r v)
  let F := fun v : V ↦ fiberBlock (P v) (r v)
  let Finv := fun v : V ↦ ⅟(fiberBlock (P v) (r v))
  let B := Matrix.blockDiagonal' F
  let _ : Invertible B :=
    { invOf := Matrix.blockDiagonal' Finv
      invOf_mul_self := by
        rw [← Matrix.blockDiagonal'_mul]; simp only [Finv, F, invOf_mul_self]
        exact Matrix.blockDiagonal'_one
      mul_invOf_self := by
        rw [← Matrix.blockDiagonal'_mul]; simp only [Finv, F, mul_invOf_self]
        exact Matrix.blockDiagonal'_one }
  let M₁₁ : Matrix V V (RatFunc ℝ) := Matrix.of fun u v ↦
    if u = v then ι Polynomial.X else -ι (Polynomial.C (S.adjMatrix ℝ u v))
  let M₁₂ : Matrix V (Σ v, NonRoot (r v)) (RatFunc ℝ) :=
    Matrix.of fun u ⟨v, w⟩ ↦ if h : u = v then fiberRow (P u) (r u) () (h ▸ w) else 0
  let M₂₁ : Matrix (Σ v, NonRoot (r v)) V (RatFunc ℝ) :=
    Matrix.of fun ⟨v, w⟩ u ↦ if h : v = u then fiberCol (P v) (r v) w () else 0
  let e := rootedSplitEquiv r; let SR := S.rootedProduct P r
  have hcz {p q : Σ v, W v} (hne : p ≠ q) (hna : ¬SR.ground.Adj p q) :
      ι ((SR.adjMatrix ℝ).charmatrix p q) = 0 := by
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hne,
      SR.adjMatrix_apply_of_not_adj ℝ hna]; simp
  have hblocks : ι.mapMatrix ((SR.adjMatrix ℝ).charmatrix.submatrix e e) =
      Matrix.fromBlocks M₁₁ M₁₂ M₂₁ B :=
    Matrix.ext fun i j ↦ by
      rcases i with u₁ | ⟨v₁, w₁⟩ <;> rcases j with u₂ | ⟨v₂, w₂⟩
      · change ι ((SR.adjMatrix ℝ).charmatrix ⟨u₁, r u₁⟩ ⟨u₂, r u₂⟩) = _
        rw [Matrix.charmatrix_apply, adjMatrix_rootedProduct_root]
        by_cases hu : u₁ = u₂; (· subst hu; simp [M₁₁])
        rw [Matrix.diagonal_apply_ne _ fun h ↦ hu (Sigma.mk.inj h).1]; simp [M₁₁, hu]
      · change ι ((SR.adjMatrix ℝ).charmatrix ⟨u₁, r u₁⟩ ⟨v₂, w₂.val⟩) = _
        by_cases hu : u₁ = v₂
        · subst hu; simp [SR, M₁₂, fiberRow, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _
            (fun h ↦ w₂.property.symm (eq_of_heq (Sigma.mk.inj h).2) : (⟨u₁, r u₁⟩ : Σ v, W v) ≠ _),
            adjMatrix_rootedProduct_same, ι]
        · rw [hcz (fun h ↦ hu (Sigma.mk.inj h).1) (by
            rw [ground_rootedProduct, SimpleGraph.rootedProduct_adj_mk_of_ne hu]
            exact fun ⟨_, _, hw₂⟩ ↦ w₂.property hw₂)]; simp [M₁₂, hu]
      · change ι ((SR.adjMatrix ℝ).charmatrix ⟨v₁, w₁.val⟩ ⟨u₂, r u₂⟩) = _
        by_cases hv : v₁ = u₂
        · subst hv; simp [SR, M₂₁, fiberCol, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _
            (fun h ↦ w₁.property (eq_of_heq (Sigma.mk.inj h).2) : (⟨v₁, w₁.val⟩ : Σ v, W v) ≠ _),
            adjMatrix_rootedProduct_same, ι]
        · rw [hcz (fun h ↦ hv (Sigma.mk.inj h).1) (by
            rw [ground_rootedProduct, SimpleGraph.rootedProduct_adj_mk_of_ne hv]
            exact fun ⟨_, hw₁, _⟩ ↦ w₁.property hw₁)]; simp [M₂₁, hv]
      · change ι ((SR.adjMatrix ℝ).charmatrix ⟨v₁, w₁.val⟩ ⟨v₂, w₂.val⟩) =
          Matrix.blockDiagonal' F ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
        by_cases hv : v₁ = v₂
        · subst hv; rw [Matrix.blockDiagonal'_apply_eq F v₁ w₁ w₂]
          simp only [SR, F, fiberBlock, RingHom.mapMatrix_apply, Matrix.map_apply,
            Matrix.charmatrix_apply, adjMatrix_rootedProduct_same, adjMatrix_deleteVertex_apply]
          congr 2; by_cases hw : w₁ = w₂; (· subst hw; simp)
          simp [hw, show (⟨v₁, w₁.val⟩ : Σ v, W v) ≠ ⟨v₁, w₂.val⟩ from
            fun h ↦ hw (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))]
        · rw [Matrix.blockDiagonal'_apply_ne F w₁ w₂ hv]
          exact hcz (fun h ↦ hv (Sigma.mk.inj h).1) (by
            rw [ground_rootedProduct, SimpleGraph.rootedProduct_adj_mk_of_ne hv]
            exact fun ⟨_, hw₁, _⟩ ↦ w₁.property hw₁)
  have hstep1 : ∀ (u : V) (p : Σ v', NonRoot (r v')), (M₁₂ * ⅟B) u p =
      if h : u = p.1 then (fiberRow (P u) (r u) * Finv u) () (h ▸ p.2) else 0 := by
    rintro u ⟨v', w'⟩; dsimp only; rw [Matrix.mul_apply, Fintype.sum_sigma]
    by_cases huv' : u = v'
    · subst huv'; simp only [↓reduceDIte]; rw [Finset.sum_eq_single u, Matrix.mul_apply]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [M₁₂, Matrix.of_apply, ↓reduceDIte]
        exact congrArg _ (Matrix.blockDiagonal'_apply_eq Finv u w w')
      · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun w _ ↦ by simp [M₁₂, hv₁.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · simp only [huv', ↓reduceDIte]
      refine Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases huv₁ : u = v₁; (· subst huv₁; change _ * Matrix.blockDiagonal' Finv _ _ = 0
                                 rw [Matrix.blockDiagonal'_apply_ne Finv w w' huv', mul_zero])
      simp [M₁₂, huv₁]
  have hmul : ∀ u v : V, (M₁₂ * ⅟B * M₂₁) u v =
      if u = v then (fiberRow (P u) (r u) * Finv u * fiberCol (P u) (r u)) () () else 0 := by
    intro u v; rw [Matrix.mul_apply, Fintype.sum_sigma]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; rw [Finset.sum_eq_single u, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun w _ ↦ by rw [hstep1 u ⟨u, w⟩]; simp [M₂₁]
      · intro v₁ _ hv₁
        exact Finset.sum_eq_zero fun w _ ↦ by rw [hstep1 u ⟨v₁, w⟩]; simp [hv₁.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases huv₁ : u = v₁; (· subst huv₁; simp [M₂₁, huv]); rw [hstep1 u ⟨v₁, w⟩]; simp [huv₁]
  have hdet_lhs : (ι.mapMatrix ((SR.adjMatrix ℝ).charmatrix.submatrix e e)).det = ι SR.charpoly :=
    by rw [← RingHom.map_det, Matrix.det_submatrix_equiv_self, SR.charpoly_eq_charpoly]; rfl
  have hschur := Matrix.det_fromBlocks₂₂ M₁₁ M₁₂ M₂₁ B
  rw [← hblocks, hdet_lhs] at hschur
  have hgm : ι.mapMatrix (S.godsilMcKayMatrix P r) = Matrix.of fun u v ↦
      ι ((P u).deleteVertex (r u)).charpoly * (M₁₁ - M₁₂ * ⅟B * M₂₁) u v :=
    Matrix.ext fun u v ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, godsilMcKayMatrix_apply, Matrix.of_apply,
        Matrix.sub_apply, hmul u v]
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, M₁₁, Matrix.of_apply, Finv]
        rw [single_fiber_schur_eq (P u) (r u)]
        exact (mul_div_cancel₀ _ (det_fiberBlock (P u) (r u) ▸
          det_fiberBlock_ne_zero (P u) (r u))).symm
      · simp only [huv, ↓reduceIte, M₁₁, Matrix.of_apply, sub_zero, map_mul, map_neg]; ring
  have hdet_gm : ι (S.godsilMcKayMatrix P r).det = B.det * (M₁₁ - M₁₂ * ⅟B * M₂₁).det := by
    rw [RingHom.map_det, hgm, Matrix.det_mul_column, Matrix.det_blockDiagonal']
    exact congrArg (· * _) (Finset.prod_congr rfl fun u _ ↦ (det_fiberBlock (P u) (r u)).symm)
  exact IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ) (hschur.trans hdet_gm.symm)
end GodsilMcKayProof

/-- **Signed Godsil–McKay Determinant Theorem** for finite signed rooted products. -/
theorem charpoly_rootedProduct {V : Type*} {W : V → Type*} [Fintype V] [∀ v, Fintype (W v)]
    (S : SignedGraph V) (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) :
    (S.rootedProduct P r).charpoly = by classical exact (S.godsilMcKayMatrix P r).det := by
  classical exact S.charpoly_rootedProduct_eq_det P r
end SignedGraph

/-- **Unsigned Godsil–McKay Determinant Theorem** for finite rooted products. -/
theorem charpoly_rootedProduct {V : Type*} {W : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) :
    ((G.rootedProduct H r).adjMatrix ℝ).charpoly = (G.godsilMcKayMatrix H r).det := by
  rw [← SignedGraph.charpoly_toAllPos, ← SignedGraph.rootedProduct_toAllPos,
    SignedGraph.charpoly_rootedProduct_eq_det, SignedGraph.godsilMcKayMatrix_toAllPos]

namespace SignedGraph
/-- Characteristic polynomial of `S.uniformRootedProduct P r` as a Godsil–McKay determinant. -/
theorem charpoly_uniformRootedProduct_eq_det {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (S : SignedGraph V) (P : SignedGraph W) (r : W) : (S.uniformRootedProduct P r).charpoly =
      (S.godsilMcKayMatrix (fun _ ↦ P) (fun _ ↦ r)).det := by
  rw [(S.uniformRootedProductSignedIso P r).charpoly_eq, charpoly_rootedProduct_eq_det]

private theorem map_charpoly_uniformRootedProduct {V W K : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] [Field K] [Algebra ℝ K] (φ : Polynomial ℝ →ₐ[ℝ] K) (S : SignedGraph V)
    (P : SignedGraph W) (r : W) (hb : φ (P.deleteVertex r).charpoly ≠ 0) :
    φ (S.uniformRootedProduct P r).charpoly = (φ (P.deleteVertex r).charpoly) ^ Fintype.card V *
      Polynomial.aeval (φ P.charpoly / φ (P.deleteVertex r).charpoly) S.charpoly := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  set ψ : Polynomial ℝ →+* K := φ.toRingHom
  let A' : Matrix V V K := (S.adjMatrix ℝ).map (algebraMap ℝ K)
  have hmat : ψ.mapMatrix (S.godsilMcKayMatrix (fun _ ↦ P) (fun _ ↦ r)) =
      ψ (P.deleteVertex r).charpoly •
        (Matrix.scalar V (ψ P.charpoly / ψ (P.deleteVertex r).charpoly) - A') :=
    Matrix.ext fun u v ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, godsilMcKayMatrix_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      by_cases huv : u = v; (· subst huv; simp [A', ψ, hb, mul_div_cancel₀])
      have hC : ψ (Polynomial.C (S.adjMatrix ℝ u v)) = algebraMap ℝ K (S.adjMatrix ℝ u v) :=
        φ.commutes (S.adjMatrix ℝ u v)
      simp only [huv, ↓reduceIte, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ huv, zero_sub,
        A', Matrix.map_apply, map_mul, map_neg, hC]; ring
  have haeval : Polynomial.aeval (ψ P.charpoly / ψ (P.deleteVertex r).charpoly) S.charpoly =
      (Matrix.scalar V (ψ P.charpoly / ψ (P.deleteVertex r).charpoly) - A').det := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, S.charpoly_eq_charpoly,
      ← Matrix.charpoly_map, Matrix.eval_charpoly]
  change ψ (S.uniformRootedProduct P r).charpoly = _
  rw [S.charpoly_uniformRootedProduct_eq_det P r, RingHom.map_det, hmat, Matrix.det_smul,
    ← haeval]; rfl

/-- **Signed Schwenk Formula** in `RatFunc ℝ` for `S.uniformRootedProduct P r`. -/
theorem algebraMap_charpoly_uniformRootedProduct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (S : SignedGraph V) (P : SignedGraph W) (r : W) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) (S.uniformRootedProduct P r).charpoly =
      (algebraMap (Polynomial ℝ) (RatFunc ℝ) (P.deleteVertex r).charpoly) ^ Fintype.card V *
        Polynomial.aeval
          (algebraMap (Polynomial ℝ) (RatFunc ℝ) P.charpoly /
            algebraMap (Polynomial ℝ) (RatFunc ℝ) (P.deleteVertex r).charpoly) S.charpoly :=
  map_charpoly_uniformRootedProduct (IsScalarTower.toAlgHom ℝ (Polynomial ℝ) (RatFunc ℝ)) S P r
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mpr
      (P.deleteVertex r).monic_charpoly.ne_zero)

/-- **Pointwise Signed Schwenk Formula** when `((P.deleteVertex r).charpoly).eval μ ≠ 0`. -/
theorem eval_charpoly_uniformRootedProduct {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (S : SignedGraph V) (P : SignedGraph W) (r : W) {μ : ℝ}
    (hμ : ((P.deleteVertex r).charpoly).eval μ ≠ 0) :
    ((S.uniformRootedProduct P r).charpoly).eval μ =
      ((P.deleteVertex r).charpoly.eval μ) ^ Fintype.card V *
        S.charpoly.eval (P.charpoly.eval μ / (P.deleteVertex r).charpoly.eval μ) :=
  map_charpoly_uniformRootedProduct (Polynomial.aeval μ) S P r hμ
end SignedGraph

/-- **Unsigned Schwenk Formula** in `RatFunc ℝ` for `G.uniformRootedProduct H r`. -/
theorem algebraMap_charpoly_uniformRootedProduct {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : W) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) ((G.uniformRootedProduct H r).adjMatrix ℝ).charpoly =
      (algebraMap (Polynomial ℝ) (RatFunc ℝ)
          ((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly) ^ Fintype.card V *
        Polynomial.aeval (algebraMap (Polynomial ℝ) (RatFunc ℝ) (H.adjMatrix ℝ).charpoly /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) ((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly)
          (G.adjMatrix ℝ).charpoly := by
  simpa only [SignedGraph.uniformRootedProduct_toAllPos, SignedGraph.charpoly_toAllPos,
    SignedGraph.deleteVertex_toAllPos] using
    SignedGraph.algebraMap_charpoly_uniformRootedProduct G.toAllPos H.toAllPos r

/-- **Pointwise Unsigned Schwenk Formula** for `G.uniformRootedProduct H r`. -/
theorem eval_charpoly_uniformRootedProduct {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : W) {μ : ℝ}
    (hμ : (((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ ≠ 0) :
    (((G.uniformRootedProduct H r).adjMatrix ℝ).charpoly).eval μ =
      ((((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ) ^ Fintype.card V *
        ((G.adjMatrix ℝ).charpoly).eval (((H.adjMatrix ℝ).charpoly).eval μ /
          (((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ) := by
  have hμ' : ((H.toAllPos.deleteVertex r).charpoly).eval μ ≠ 0 := by
    simpa only [SignedGraph.deleteVertex_toAllPos, SignedGraph.charpoly_toAllPos] using hμ
  simpa only [SignedGraph.uniformRootedProduct_toAllPos, SignedGraph.charpoly_toAllPos,
    SignedGraph.deleteVertex_toAllPos] using
    SignedGraph.eval_charpoly_uniformRootedProduct G.toAllPos H.toAllPos r hμ'

/-! ### 4. Concrete Sanity Witnesses -/
namespace SignedGraph
private theorem charpoly_toAllPos_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toAllPos).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [charpoly_toAllPos, Matrix.charpoly, Matrix.det_fin_two]; simp; ring

private theorem charpoly_deleteVertex_zero_toAllPos_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).deleteVertex 0).charpoly = Polynomial.X := by
  let _ : Unique {w : Fin 2 // w ≠ 0} :=
    { default := ⟨1, by decide⟩
      uniq := fun ⟨w, hw⟩ ↦ by fin_cases w <;> first | exact absurd rfl hw | rfl }
  rw [charpoly_eq_charpoly, Matrix.charpoly, Matrix.det_unique]; simp

/-- Sanity witness: `K₂⁺ ∘₀ K₂⁺` (`P₄⁺`) has characteristic polynomial `X ^ 4 - 3 * X ^ 2 + 1`. -/
theorem charpoly_uniformRootedProduct_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct
        ((⊤ : SimpleGraph (Fin 2)).toAllPos) 0).charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  let K₂ : SignedGraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toAllPos
  rw [K₂.charpoly_uniformRootedProduct_eq_det K₂ 0, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hadj' : K₂.ground.Adj 0 1 := hadj
  rw [godsilMcKayMatrix_apply_diag, godsilMcKayMatrix_apply_diag,
    godsilMcKayMatrix_apply_of_ne _ _ _ h01, godsilMcKayMatrix_apply_of_ne _ _ _ h01.symm,
    K₂.adjMatrix_apply_of_adj ℝ hadj', K₂.adjMatrix_apply_of_adj ℝ hadj'.symm,
    edgeSign_toAllPos _ hadj, edgeSign_toAllPos _ hadj.symm,
    charpoly_toAllPos_top_fin_two, charpoly_deleteVertex_zero_toAllPos_top_fin_two]
  simp only [Units.val_one, Int.cast_one, map_one]; ring

/-- Sanity witness: the `4`-vertex rooted product `K₂⁺ ∘₀ K₂⁺` has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_uniformRootedProduct_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct
        ((⊤ : SimpleGraph (Fin 2)).toAllPos) 0).HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_iff_charpoly_comp_neg, charpoly_uniformRootedProduct_top_fin_two,
    Fintype.card_prod, Fintype.card_fin]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp]; ring
end SignedGraph

/-- Sanity witness: in `K₃ ∘₀ K₂`, the unique `3`-clique is `{(0, 0), (1, 0), (2, 0)}`. -/
theorem isNClique_top_fin_three_uniformRootedProduct_fin_two_iff (s : Finset (Fin 3 × Fin 2)) :
    ((⊤ : SimpleGraph (Fin 3)).uniformRootedProduct (⊤ : SimpleGraph (Fin 2)) 0).IsNClique 3 s ↔
      s = Finset.univ.map ⟨fun v ↦ (v, (0 : Fin 2)), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  have hb : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun {_ _} h ↦ h⟩
  simpa using isNClique_top_uniformRootedProduct_iff (V := Fin 3) (by decide) hb s
end SimpleGraph
