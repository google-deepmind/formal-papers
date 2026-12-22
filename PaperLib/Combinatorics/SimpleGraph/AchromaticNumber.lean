module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Complete Vertex Colorings and the Achromatic Number

This module develops complete proper vertex colorings (`SimpleGraph.Coloring.IsComplete`),
complete $k$-colorability (`SimpleGraph.CompleteColorable`), and the achromatic number
`SimpleGraph.achromaticNumber` ($\mathrm{achr}(G) \in \mathbb{N}_\infty$, Harary--Hedetniemi--Prins
1967) on canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

- **Complete vertex colorings**: `SimpleGraph.Coloring.IsComplete`,
  `SimpleGraph.Coloring.isComplete_def`, `SimpleGraph.Coloring.isComplete_iff`,
  `SimpleGraph.Coloring.isComplete_iff_forall_adj_of_nonempty`,
  `SimpleGraph.Coloring.IsComplete.surjective`, `SimpleGraph.Coloring.IsComplete.forall_adj`,
  `SimpleGraph.Coloring.IsComplete.congr`, `SimpleGraph.Coloring.IsComplete.recolorOfEquiv`,
  `SimpleGraph.Coloring.IsComplete.of_le`, `SimpleGraph.Coloring.IsComplete.comp_complete_hom`,
  `SimpleGraph.decidableIsComplete`.
- **Complete $k$-colorability**: `SimpleGraph.CompleteColorable`,
  `SimpleGraph.completeColorable_def`, `SimpleGraph.completeColorable_iff`,
  `SimpleGraph.CompleteColorable.colorable`, `SimpleGraph.CompleteColorable.card_le`,
  `SimpleGraph.Iso.completeColorable_iff`, `SimpleGraph.completeColorable_zero_iff`,
  `SimpleGraph.completeColorable_one_iff`, `SimpleGraph.completeColorable_top_iff`,
  `SimpleGraph.completeColorable_chromaticNumber_toNat`.
- **Achromatic number & bounds**: `SimpleGraph.achromaticNumber`,
  `SimpleGraph.achromaticNumber_def`, `SimpleGraph.achromaticNumber_eq_biSup`,
  `SimpleGraph.CompleteColorable.le_achromaticNumber`, `SimpleGraph.achromaticNumber_le_iff`,
  `SimpleGraph.achromaticNumber_le_card`, `SimpleGraph.achromaticNumber_ne_top`,
  `SimpleGraph.natCast_toNat_achromaticNumber`, `SimpleGraph.achromaticNumber_eq_natCast_sSup`,
  `SimpleGraph.completeColorable_toNat_achromaticNumber`,
  `SimpleGraph.chromaticNumber_le_achromaticNumber`, `SimpleGraph.Iso.achromaticNumber_eq`,
  `SimpleGraph.achromaticNumber_of_isEmpty`, `SimpleGraph.achromaticNumber_eq_zero_iff`,
  `SimpleGraph.achromaticNumber_bot`, `SimpleGraph.achromaticNumber_top`.

## References

* Mirko Horňák, *The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd*,
  arXiv:2009.06955 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Complete Proper Vertex Colorings -/

section IsComplete

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A proper vertex coloring `c : G.Coloring α` is **complete** if `c` is surjective and every
pair of distinct colors `a ≠ b` in `α` is joined by an edge of `G`. -/
def Coloring.IsComplete (c : G.Coloring α) : Prop :=
  Function.Surjective c ∧ ∀ a b : α, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b

/-- Definitional expansion of `SimpleGraph.Coloring.IsComplete`. -/
theorem Coloring.isComplete_def (c : G.Coloring α) :
    c.IsComplete =
      (Function.Surjective c ∧ ∀ a b : α, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b) :=
  rfl

/-- Logical characterization of `SimpleGraph.Coloring.IsComplete`. -/
@[simp, grind =]
theorem Coloring.isComplete_iff (c : G.Coloring α) :
    c.IsComplete ↔
      Function.Surjective c ∧ ∀ a b : α, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b :=
  Iff.rfl

/-- A complete coloring is surjective onto the color type. -/
theorem Coloring.IsComplete.surjective {c : G.Coloring α} (hc : c.IsComplete) :
    Function.Surjective c :=
  hc.1

/-- In a complete coloring, every pair of distinct colors is realized across an edge of `G`. -/
theorem Coloring.IsComplete.forall_adj {c : G.Coloring α} (hc : c.IsComplete) {a b : α}
    (hab : a ≠ b) : ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b :=
  hc.2 a b hab

/-- On a nonempty vertex type, completeness of `c : G.Coloring α` is equivalent to every pair of
distinct colors occurring on adjacent vertices. -/
theorem Coloring.isComplete_iff_forall_adj_of_nonempty [Nonempty V] (c : G.Coloring α) :
    c.IsComplete ↔ ∀ a b : α, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b := by
  refine ⟨fun hc ↦ hc.2, fun h ↦ ⟨fun a ↦ ?_, h⟩⟩
  by_cases hsub : ∃ b : α, b ≠ a
  · obtain ⟨b, hba⟩ := hsub
    obtain ⟨u, _, _, hu, _⟩ := h a b hba.symm
    exact ⟨u, hu⟩
  · push Not at hsub
    obtain ⟨u⟩ := ‹Nonempty V›
    exact ⟨u, hsub (c u)⟩

/-- Completeness transfers along a graph isomorphism `e : G ≃g H` and color equivalence
`g : α ≃ β`. -/
theorem Coloring.IsComplete.congr {c : G.Coloring α} (hc : c.IsComplete) (e : G ≃g H)
    (g : α ≃ β) : (coloringCongr e g c).IsComplete := by
  refine ⟨?_, fun b₁ b₂ hne ↦ ?_⟩
  · intro b
    obtain ⟨v, hv⟩ := hc.1 (g.symm b)
    exact ⟨e v, by simp [coloringCongr, Iso.completeGraph, hv]⟩
  · have hne' : g.symm b₁ ≠ g.symm b₂ := fun h ↦ hne (g.symm.injective h)
    obtain ⟨u, v, hadj, hu, hv⟩ := hc.2 (g.symm b₁) (g.symm b₂) hne'
    exact ⟨e u, e v, e.map_adj_iff.mpr hadj,
      by simp [coloringCongr, Iso.completeGraph, hu],
      by simp [coloringCongr, Iso.completeGraph, hv]⟩

/-- Relabeling colors along an equivalence `g : α ≃ β` preserves completeness. -/
theorem Coloring.IsComplete.recolorOfEquiv {c : G.Coloring α} (hc : c.IsComplete) (g : α ≃ β) :
    (G.recolorOfEquiv g c).IsComplete := by
  have h := hc.congr Iso.refl g
  dsimp [recolorOfEquiv, coloringCongr, Iso.completeGraph] at h ⊢
  exact h

/-- Adding edges on the same vertex type preserves completeness of a coloring that remains
proper on the supergraph. -/
theorem Coloring.IsComplete.of_le {G' : SimpleGraph V} (hle : G ≤ G') {c : G.Coloring α}
    (hc : c.IsComplete) (hvalid : ∀ {u v : V}, G'.Adj u v → c u ≠ c v) :
    (Coloring.mk c hvalid).IsComplete := by
  refine ⟨hc.1, fun a b hab ↦ ?_⟩
  obtain ⟨u, v, hadj, hu, hv⟩ := hc.2 a b hab
  exact ⟨u, v, hle hadj, hu, hv⟩

/-- Composing a vertex-surjective, edge-surjective graph homomorphism `φ : G →g H` with a complete
coloring `c : H.Coloring α` yields a complete coloring of `G`. -/
theorem Coloring.IsComplete.comp_complete_hom (φ : G →g H) (hsurjV : Function.Surjective φ)
    (hsurjE : ∀ ⦃x y : W⦄, H.Adj x y → ∃ u v : V, G.Adj u v ∧ φ u = x ∧ φ v = y)
    {c : H.Coloring α} (hc : c.IsComplete) : Coloring.IsComplete (c.comp φ) := by
  refine ⟨hc.1.comp hsurjV, fun a b hab ↦ ?_⟩
  obtain ⟨x, y, hadjH, hx, hy⟩ := hc.2 a b hab
  obtain ⟨u, v, hadjG, rfl, rfl⟩ := hsurjE hadjH
  exact ⟨u, v, hadjG, hx, hy⟩

/-- Decidability of completeness for finite vertex and decidable color types. -/
instance decidableIsComplete [Fintype V] [Fintype α] [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring α) : Decidable c.IsComplete :=
  decidable_of_iff'
    ((∀ a : α, ∃ v : V, c v = a) ∧
      ∀ a b : α, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b)
    (c.isComplete_iff)

end IsComplete

/-! ### 2. Complete $k$-Colorability -/

section CompleteColorable

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **completely `n`-colorable** (`G.CompleteColorable n`) if it admits a
complete proper vertex coloring using `Fin n`. -/
def CompleteColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin n), c.IsComplete

/-- Definitional expansion of `SimpleGraph.CompleteColorable`. -/
theorem completeColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.CompleteColorable n = (∃ c : G.Coloring (Fin n), c.IsComplete) :=
  rfl

/-- Logical characterization of `SimpleGraph.CompleteColorable`. -/
@[simp, grind =]
theorem completeColorable_iff (G : SimpleGraph V) (n : ℕ) :
    G.CompleteColorable n ↔ ∃ c : G.Coloring (Fin n), c.IsComplete :=
  Iff.rfl

/-- Every completely `n`-colorable graph is properly `n`-colorable. -/
theorem CompleteColorable.colorable {n : ℕ} (h : G.CompleteColorable n) : G.Colorable n :=
  let ⟨c, _⟩ := h
  ⟨c⟩

/-- If `V` is finite and `G` is completely `n`-colorable, then `n ≤ Fintype.card V`. -/
theorem CompleteColorable.card_le [Fintype V] {n : ℕ} (h : G.CompleteColorable n) :
    n ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := h
  simpa using Fintype.card_le_of_surjective c hc.surjective

/-- Graph isomorphisms preserve and reflect complete `n`-colorability. -/
theorem Iso.completeColorable_iff (e : G ≃g H) (n : ℕ) :
    G.CompleteColorable n ↔ H.CompleteColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨coloringCongr e (Equiv.refl (Fin n)) c, hc.congr e (Equiv.refl _)⟩,
    fun ⟨c, hc⟩ ↦ ⟨coloringCongr e.symm (Equiv.refl (Fin n)) c,
      hc.congr e.symm (Equiv.refl _)⟩⟩

/-- A graph is completely `0`-colorable iff its vertex type is empty. -/
theorem completeColorable_zero_iff (G : SimpleGraph V) :
    G.CompleteColorable 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ G.colorable_zero_iff.mp h.colorable, fun _ ↦ ?_⟩
  refine ⟨Coloring.ofIsEmpty, ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩

/-- A graph is completely `1`-colorable iff it is edgeless and has a nonempty vertex type. -/
theorem completeColorable_one_iff (G : SimpleGraph V) :
    G.CompleteColorable 1 ↔ G = ⊥ ∧ Nonempty V := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨G.colorable_one_iff.mp ⟨c⟩, ?_⟩, fun ⟨hbot, hne⟩ ↦ ?_⟩
  · obtain ⟨v, _⟩ := hc.surjective 0
    exact ⟨v⟩
  · subst hbot
    refine ⟨Coloring.mk (fun _ ↦ 0) (by simp), ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩⟩
    · obtain ⟨v⟩ := hne
      exact ⟨v, Subsingleton.elim _ _⟩
    · exact absurd (Subsingleton.elim a b) hab

/-- The complete graph `⊤` on a finite vertex type `V` is completely `n`-colorable iff
`n = Fintype.card V`. -/
theorem completeColorable_top_iff [Fintype V] (n : ℕ) :
    (⊤ : SimpleGraph V).CompleteColorable n ↔ n = Fintype.card V := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hinj : Function.Injective c := Hom.injective_of_top_hom c
    have hbij : Function.Bijective c := ⟨hinj, hc.surjective⟩
    simpa using (Fintype.card_of_bijective hbij).symm
  · rintro rfl
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨Coloring.mk e (fun {_ _} huv ↦ e.injective.ne huv), ⟨e.surjective, fun a b hab ↦ ?_⟩⟩
    exact ⟨e.symm a, e.symm b, e.symm.injective.ne hab, e.apply_symm_apply a, e.apply_symm_apply b⟩

/-- Every finite graph admits a complete proper coloring using `G.chromaticNumber.toNat` colors. -/
theorem completeColorable_chromaticNumber_toNat (G : SimpleGraph V) [Finite V] :
    G.CompleteColorable G.chromaticNumber.toNat := by
  classical
  set k := G.chromaticNumber.toNat
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hk_le : (k : ℕ∞) ≤ G.chromaticNumber := ENat.natCast_toNat_le_self G.chromaticNumber
  have hsurj_all : ∀ c' : G.Coloring (Fin k), Function.Surjective c' :=
    le_chromaticNumber_iff_forall_surjective.mp hk_le
  refine ⟨c, hsurj_all c, fun a b hab ↦ ?_⟩
  by_contra hno
  push Not at hno
  let f : Fin k → Fin k := fun x ↦ if x = b then a else x
  have hvalid : ∀ {u v : V}, G.Adj u v → f (c u) ≠ f (c v) := by
    intro u v hadj
    have hne : c u ≠ c v := c.valid hadj
    dsimp only [f]
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) hne
    · exact fun heq ↦ hno v u hadj.symm heq.symm hu
    · exact fun heq ↦ hno u v hadj heq hv
    · exact hne
  let c' : G.Coloring (Fin k) := Coloring.mk (fun v ↦ f (c v)) hvalid
  obtain ⟨v, hv⟩ := hsurj_all c' b
  change f (c v) = b at hv
  dsimp only [f] at hv
  split_ifs at hv with hcb
  · exact hab hv
  · exact hcb hv

end CompleteColorable

/-! ### 3. The Achromatic Number $\mathrm{achr}(G)$ -/

section AchromaticNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **achromatic number** $\mathrm{achr}(G) \in \mathbb{N}_\infty$ of a simple graph `G` is
the supremum of `n : ℕ` (cast to `ℕ∞`) over all `n` such that `G` admits a complete proper
vertex coloring with `n` colors. -/
noncomputable def achromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨆ n ∈ Set.ofPred G.CompleteColorable, (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.achromaticNumber`. -/
theorem achromaticNumber_def (G : SimpleGraph V) :
    G.achromaticNumber = ⨆ n ∈ Set.ofPred G.CompleteColorable, (n : ℕ∞) :=
  rfl

/-- Bounded-supremum representation of `SimpleGraph.achromaticNumber`. -/
theorem achromaticNumber_eq_biSup (G : SimpleGraph V) :
    G.achromaticNumber = ⨆ n ∈ Set.ofPred G.CompleteColorable, (n : ℕ∞) :=
  rfl

/-- If `G` is completely `n`-colorable, then `(n : ℕ∞) ≤ G.achromaticNumber`. -/
theorem CompleteColorable.le_achromaticNumber {n : ℕ} (h : G.CompleteColorable n) :
    (n : ℕ∞) ≤ G.achromaticNumber :=
  le_iSup₂ (f := fun n (_ : n ∈ Set.ofPred G.CompleteColorable) ↦ (n : ℕ∞)) n h

/-- Upper-bound characterization `G.achromaticNumber ≤ (n : ℕ∞)`. -/
theorem achromaticNumber_le_iff {n : ℕ} :
    G.achromaticNumber ≤ (n : ℕ∞) ↔ ∀ m, G.CompleteColorable m → m ≤ n := by
  rw [achromaticNumber_def, iSup₂_le_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Nat.cast_le

/-- For a finite graph `G`, `G.achromaticNumber ≤ Fintype.card V`. -/
theorem achromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.achromaticNumber ≤ Fintype.card V :=
  achromaticNumber_le_iff.mpr fun _ h ↦ h.card_le

/-- Every graph on a finite vertex type has finite achromatic number. -/
theorem achromaticNumber_ne_top [Finite V] (G : SimpleGraph V) :
    G.achromaticNumber ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.achromaticNumber_le_card

/-- Casting `G.achromaticNumber.toNat` to `ℕ∞` recovers `G.achromaticNumber` for finite `V`. -/
@[simp]
theorem natCast_toNat_achromaticNumber [Finite V] (G : SimpleGraph V) :
    (G.achromaticNumber.toNat : ℕ∞) = G.achromaticNumber :=
  ENat.natCast_toNat G.achromaticNumber_ne_top

private lemma completeColorable_set_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | G.CompleteColorable n} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ h ↦ h.card_le⟩

private lemma completeColorable_set_nonempty [Finite V] (G : SimpleGraph V) :
    {n : ℕ | G.CompleteColorable n}.Nonempty :=
  ⟨G.chromaticNumber.toNat, G.completeColorable_chromaticNumber_toNat⟩

/-- For a finite graph `G`, `G.achromaticNumber` equals `sSup {n : ℕ | G.CompleteColorable n}`
cast to `ℕ∞`. -/
theorem achromaticNumber_eq_natCast_sSup [Finite V] (G : SimpleGraph V) :
    G.achromaticNumber = (sSup {n : ℕ | G.CompleteColorable n} : ℕ) := by
  apply le_antisymm
  · rw [achromaticNumber_le_iff]
    intro m hm
    exact le_csSup G.completeColorable_set_bddAbove hm
  · have hmem : sSup {n : ℕ | G.CompleteColorable n} ∈ {n : ℕ | G.CompleteColorable n} :=
      Nat.sSup_mem G.completeColorable_set_nonempty G.completeColorable_set_bddAbove
    exact hmem.le_achromaticNumber

/-- Every finite graph attains its achromatic number `G.achromaticNumber.toNat`. -/
theorem completeColorable_toNat_achromaticNumber [Finite V] (G : SimpleGraph V) :
    G.CompleteColorable G.achromaticNumber.toNat := by
  have hmem : sSup {n : ℕ | G.CompleteColorable n} ∈ {n : ℕ | G.CompleteColorable n} :=
    Nat.sSup_mem G.completeColorable_set_nonempty G.completeColorable_set_bddAbove
  have heq : G.achromaticNumber.toNat = sSup {n : ℕ | G.CompleteColorable n} := by
    rw [G.achromaticNumber_eq_natCast_sSup, ENat.toNat_natCast]
  rwa [heq]

/-- For every finite graph `G`, `G.chromaticNumber ≤ G.achromaticNumber`. -/
theorem chromaticNumber_le_achromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.achromaticNumber := by
  cases nonempty_fintype V
  have hchi_ne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  calc
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) :=
      (ENat.natCast_toNat hchi_ne).symm
    _ ≤ G.achromaticNumber := G.completeColorable_chromaticNumber_toNat.le_achromaticNumber

/-- Graph isomorphisms preserve `SimpleGraph.achromaticNumber`. -/
theorem Iso.achromaticNumber_eq (e : G ≃g H) :
    G.achromaticNumber = H.achromaticNumber := by
  rw [achromaticNumber_def, achromaticNumber_def]
  congr 1
  ext n
  exact iSup_congr_Prop (e.completeColorable_iff n) fun _ ↦ rfl

/-- A graph on an empty vertex type has achromatic number `0`. -/
theorem achromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.achromaticNumber = 0 := by
  apply le_antisymm _ zero_le
  rw [← Nat.cast_zero, achromaticNumber_le_iff]
  intro m ⟨_, hc⟩
  exact le_of_eq <| Nat.eq_zero_of_not_pos fun hm_pos ↦
    let ⟨v, _⟩ := hc.surjective ⟨0, hm_pos⟩
    IsEmpty.false v

/-- A finite graph has achromatic number `0` iff its vertex type is empty. -/
theorem achromaticNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.achromaticNumber = 0 ↔ IsEmpty V := by
  cases nonempty_fintype V
  refine ⟨fun h0 ↦ ?_, fun _ ↦ G.achromaticNumber_of_isEmpty⟩
  by_contra hne
  rw [not_isEmpty_iff] at hne
  have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
  exact absurd (h0 ▸ G.chromaticNumber_le_achromaticNumber) (not_le.mpr hpos)

/-- The edgeless graph `⊥` on a nonempty vertex type has achromatic number `1`. -/
@[simp]
theorem achromaticNumber_bot [Nonempty V] : (⊥ : SimpleGraph V).achromaticNumber = 1 := by
  apply le_antisymm
  · rw [← Nat.cast_one, achromaticNumber_le_iff]
    intro m ⟨c, hc⟩
    by_contra! hm
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨_, _, hadj, _, _⟩ := hc.forall_adj h01
    exact hadj
  · rw [← Nat.cast_one]
    exact ((completeColorable_one_iff (⊥ : SimpleGraph V)).mpr
      ⟨rfl, inferInstance⟩).le_achromaticNumber

/-- The complete graph `⊤` on a finite vertex type `V` has achromatic number `Fintype.card V`. -/
@[simp]
theorem achromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).achromaticNumber = Fintype.card V := by
  apply le_antisymm (⊤ : SimpleGraph V).achromaticNumber_le_card
  exact ((completeColorable_top_iff (V := V) (Fintype.card V)).mpr rfl).le_achromaticNumber

end AchromaticNumber

end SimpleGraph
