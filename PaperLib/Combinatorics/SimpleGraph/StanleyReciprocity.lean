module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial

/-!
# Compatible Vertex Maps and Stanley's Chromatic Reciprocity

This module develops Stanley's compatible-pair polynomial enumeration for finite simple graphs and
its chromatic reciprocity theorem (Stanley, 1973 / 2006 Theorem 1.2), building on
`PaperLib.Combinatorics.chromaticPolynomial` and `SimpleGraph.acyclicOrientationCount` from
`PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial`:

1. **Disjoint-sum and singleton laws for `PaperLib.Combinatorics.chromaticPolynomial`**:
   Proves `G.chromaticPolynomial = X` on `[Unique V]` and multiplicativity
   `(G.sum H).chromaticPolynomial = G.chromaticPolynomial * H.chromaticPolynomial` under disjoint
   graph sums `G ⊕g H`.
2. **Compatible vertex maps and Stanley's pair count**
   (`SimpleGraph.AcyclicOrientation.IsCompatibleMap`, `SimpleGraph.stanleyCompatCount`):
   A map `σ : V → α` into a preorder `α` is compatible with `ρ : G.AcyclicOrientation` if
   `σ b ≤ σ a` whenever `ρ.toDigraph.Adj a b`. The compatible-pair count `G.stanleyCompatCount x`
   counts pairs `(σ, ρ)` with `σ : V → Fin x` compatible with `ρ`, and satisfies isomorphism
   invariance, closed forms on `⊥` (`x ^ Fintype.card V`) and `[Unique V]` (`x`), canonical
   disjoint-sum decomposition (`SimpleGraph.AcyclicOrientation.graphSumEquiv` and
   `SimpleGraph.stanleyCompatCount_sum`), and the additive deletion–contraction recurrence
   `G.stanleyCompatCount x = (G - e).stanleyCompatCount x + (G / e).stanleyCompatCount x`.
3. **Stanley's reciprocity theorem and evaluations**:
   Strong induction on edge count proves
   `(G.stanleyCompatCount x : ℤ) =`
   `(-1 : ℤ) ^ Fintype.card V * G.chromaticPolynomial.eval (-(x : ℤ))`,
   recovering `G.stanleyCompatCount 1 = G.acyclicOrientationCount` at `x = 1`, rising-factorial
   evaluations on complete graphs `⊤` and disjoint sums `⊥ ⊕g ⊤`, and explicit benchmark checks on
   `Fin 3` and `Fin 2 ⊕ Fin 3`.

## Main declarations

- `SimpleGraph.chromaticPolynomial_of_unique`, `PaperLib.Combinatorics.chromaticPolynomial_sum`
- `SimpleGraph.AcyclicOrientation.IsCompatibleMap`,
  `SimpleGraph.AcyclicOrientation.isCompatibleMap_def`,
  `SimpleGraph.AcyclicOrientation.isCompatibleMap_iff`,
  `SimpleGraph.AcyclicOrientation.IsCompatibleMap.le_of_reflTransGen`
- `SimpleGraph.stanleyCompatCount`, `SimpleGraph.stanleyCompatCount_def`,
  `SimpleGraph.Iso.stanleyCompatCount_eq`, `SimpleGraph.stanleyCompatCount_bot`,
  `SimpleGraph.stanleyCompatCount_of_unique`,
  `SimpleGraph.AcyclicOrientation.graphSumEquiv`, `SimpleGraph.stanleyCompatCount_sum`,
  `SimpleGraph.stanleyCompatCount_eq_deleteEdges_add_contractEdge`
- `SimpleGraph.stanleyCompatCount_eq_neg_one_pow_mul_eval_chromaticPolynomial`,
  `SimpleGraph.stanleyCompatCount_one`, `SimpleGraph.stanleyCompatCount_top`,
  `SimpleGraph.stanleyCompatCount_top_cast`, `SimpleGraph.stanleyCompatCount_bot_sum_top`,
  `SimpleGraph.stanleyCompatCount_top_fin_three_two`,
  `SimpleGraph.stanleyCompatCount_bot_sum_top_two_three_two`

## References

* Mohamed Amine Boutiche, Mohamed Mechacha, Mourad Rahmani, *Recurrences for values of the
  Hurwitz type poly-Bernoulli numbers and polynomials*, arXiv:2310.02762 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Function Polynomial Relation

namespace SimpleGraph

section ChromaticSum

/-- On a `Unique` vertex type, the chromatic polynomial of any simple graph is `Polynomial.X`. -/
theorem chromaticPolynomial_of_unique {V : Type*} [Unique V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = Polynomial.X := by
  have hbot : G = ⊥ := Subsingleton.elim G ⊥
  rw [hbot, PaperLib.Combinatorics.chromaticPolynomial_bot, Fintype.card_unique, pow_one]

/-- Multiplicativity of `PaperLib.Combinatorics.chromaticPolynomial` under disjoint graph sums
`G.sum H`. -/
theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (PaperLib.Combinatorics.chromaticPolynomial
      (G.sum H)) = (PaperLib.Combinatorics.chromaticPolynomial G) *
      (PaperLib.Combinatorics.chromaticPolynomial H) := by
  symm
  refine eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  have heq : (G.sum H).Coloring (Fin k) ≃ G.Coloring (Fin k) × H.Coloring (Fin k) :=
    { toFun := fun C ↦
        (Coloring.mk (fun v ↦ C (.inl v)) (fun h ↦ C.valid (sum_adj_inl.mpr h)),
          Coloring.mk (fun w ↦ C (.inr w)) (fun h ↦ C.valid (sum_adj_inr.mpr h)))
      invFun := fun ⟨C₁, C₂⟩ ↦
        Coloring.mk (Sum.elim C₁ C₂) (by
          rintro (u | u) (v | v) h
          · exact C₁.valid (sum_adj_inl.mp h)
          · exact False.elim (not_adj_sum_inl_inr u v h)
          · exact False.elim (not_adj_sum_inl_inr v u h.symm)
          · exact C₂.valid (sum_adj_inr.mp h))
      left_inv := fun C ↦ by ext (v | w) <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl }
  rw [eval_mul, eval_chromaticPolynomial_natCast_eq_natCard,
    eval_chromaticPolynomial_natCast_eq_natCard, Nat.card_congr heq, Nat.card_prod, Nat.cast_mul]

end ChromaticSum

section CompatibleMapsAndStanleyCount

namespace AcyclicOrientation

/-- A vertex map `σ : V → α` into a preorder `α` is *compatible* with an acyclic orientation `ρ`
of `G` if `σ b ≤ σ a` whenever `(a, b)` is a directed arc of `ρ.toDigraph`. -/
def IsCompatibleMap {V α : Type*} [Preorder α] {G : SimpleGraph V}
    (ρ : G.AcyclicOrientation) (σ : V → α) : Prop :=
  ∀ ⦃a b : V⦄, ρ.toDigraph.Adj a b → σ b ≤ σ a

/-- Definitional expansion of `SimpleGraph.AcyclicOrientation.IsCompatibleMap`. -/
theorem isCompatibleMap_def {V α : Type*} [Preorder α] {G : SimpleGraph V}
    (ρ : G.AcyclicOrientation) (σ : V → α) :
    ρ.IsCompatibleMap σ = ∀ ⦃a b : V⦄, ρ.toDigraph.Adj a b → σ b ≤ σ a := rfl

/-- Logical characterization of `SimpleGraph.AcyclicOrientation.IsCompatibleMap`. -/
@[simp, grind =]
theorem isCompatibleMap_iff {V α : Type*} [Preorder α] {G : SimpleGraph V}
    {ρ : G.AcyclicOrientation} {σ : V → α} :
    ρ.IsCompatibleMap σ ↔ ∀ ⦃a b : V⦄, ρ.toDigraph.Adj a b → σ b ≤ σ a := Iff.rfl

/-- Compatibility propagates along directed walks: if `ρ.IsCompatibleMap σ` and `a` reaches `b`
in zero or more steps in `ρ.toDigraph`, then `σ b ≤ σ a`. -/
theorem IsCompatibleMap.le_of_reflTransGen {V α : Type*} [Preorder α] {G : SimpleGraph V}
    {ρ : G.AcyclicOrientation} {σ : V → α} (hcompat : ρ.IsCompatibleMap σ) {a b : V}
    (h : ReflTransGen ρ.toDigraph.Adj a b) : σ b ≤ σ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact (hcompat hadj).trans ih

end AcyclicOrientation

/-- Stanley's compatible-pair counting function: the number of pairs `(σ, ρ)` with
`σ : V → Fin x` and `ρ : G.AcyclicOrientation` such that `ρ.IsCompatibleMap σ`. -/
noncomputable def stanleyCompatCount {V : Type*} (G : SimpleGraph V) (x : ℕ) : ℕ :=
  Nat.card { p : (V → Fin x) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 }

/-- Definitional expansion of `SimpleGraph.stanleyCompatCount`. -/
theorem stanleyCompatCount_def {V : Type*} (G : SimpleGraph V) (x : ℕ) :
    G.stanleyCompatCount x =
      Nat.card { p : (V → Fin x) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 } := rfl

private lemma isOrientationOf_of_iff {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hanti : ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u)
    (hcov : ∀ u v : V, D.Adj u v ∨ D.Adj v u ↔ G.Adj u v) : D.IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v; exact iff_of_false (fun ⟨h1, h2⟩ ↦ hanti h1 h2) id
  · ext u v; exact hcov u v

/-- Graph isomorphisms preserve `SimpleGraph.stanleyCompatCount`. -/
theorem Iso.stanleyCompatCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x : ℕ) : G.stanleyCompatCount x = H.stanleyCompatCount x := by
  have heq :
      { p : (V → Fin x) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 } ≃
        { q : (W → Fin x) × H.AcyclicOrientation // q.2.IsCompatibleMap q.1 } :=
    { toFun := fun ⟨⟨σ, ρ⟩, h⟩ ↦ ⟨⟨σ ∘ φ.symm, φ.acyclicOrientationEquiv ρ⟩, fun a b hab ↦ by
        rw [Iso.acyclicOrientationEquiv_apply, Iso.mapAcyclicOrientation_adj] at hab
        exact h hab⟩
      invFun := fun ⟨⟨τ, ρ'⟩, h⟩ ↦ ⟨⟨τ ∘ φ, φ.acyclicOrientationEquiv.symm ρ'⟩, fun a b hab ↦ by
        rw [Iso.acyclicOrientationEquiv_symm_apply, Iso.mapAcyclicOrientation_adj] at hab
        simpa using h hab⟩
      left_inv := fun ⟨⟨σ, ρ⟩, _⟩ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ by simp)
        (φ.acyclicOrientationEquiv.symm_apply_apply ρ))
      right_inv := fun ⟨⟨τ, ρ'⟩, _⟩ ↦ Subtype.ext (Prod.ext (funext fun _ ↦ by simp)
        (φ.acyclicOrientationEquiv.apply_symm_apply ρ')) }
  rw [stanleyCompatCount_def, stanleyCompatCount_def, Nat.card_congr heq]

/-- On a finite vertex type, `(⊥ : SimpleGraph V).stanleyCompatCount x = x ^ Fintype.card V`. -/
@[simp]
theorem stanleyCompatCount_bot (V : Type*) [Fintype V] (x : ℕ) :
    (⊥ : SimpleGraph V).stanleyCompatCount x = x ^ Fintype.card V := by
  let ρ₀ : (⊥ : SimpleGraph V).AcyclicOrientation := default
  have heq :
      { p : (V → Fin x) × (⊥ : SimpleGraph V).AcyclicOrientation //
          p.2.IsCompatibleMap p.1 } ≃ (V → Fin x) :=
    { toFun := fun p ↦ p.val.1
      invFun := fun σ ↦ ⟨⟨σ, ρ₀⟩, fun _ _ h ↦ False.elim (ρ₀.adj_of_toDigraph_adj h)⟩
      left_inv := fun ⟨⟨σ, ρ⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim ρ₀ ρ))
      right_inv := fun _ ↦ rfl }
  rw [stanleyCompatCount_def, Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On a `Unique` vertex type, `G.stanleyCompatCount x = x`. -/
theorem stanleyCompatCount_of_unique {V : Type*} [Unique V] (G : SimpleGraph V) (x : ℕ) :
    G.stanleyCompatCount x = x := by
  have hbot : G = ⊥ := Subsingleton.elim G ⊥
  rw [hbot, stanleyCompatCount_bot, Fintype.card_unique, pow_one]

/-- Acyclic orientations of a disjoint graph sum `G.sum H` decompose canonically as pairs of
acyclic orientations of `G` and `H`. -/
def AcyclicOrientation.graphSumEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.sum H).AcyclicOrientation ≃ G.AcyclicOrientation × H.AcyclicOrientation where
  toFun ρ :=
    let D₁ : Digraph V := ⟨fun u v ↦ ρ.toDigraph.Adj (.inl u) (.inl v)⟩
    let D₂ : Digraph W := ⟨fun u v ↦ ρ.toDigraph.Adj (.inr u) (.inr v)⟩
    let h₁ : D₁.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u v; exact iff_of_false (fun ⟨h1, h2⟩ ↦ ρ.not_adj_symm h1 h2) id
      · ext u v
        simpa [D₁, Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, sum_adj_inl] using
          (ρ.adj_iff_or_rev (u := .inl u) (v := .inl v)).symm
    let h₂ : D₂.IsOrientationOf H := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u v; exact iff_of_false (fun ⟨h1, h2⟩ ↦ ρ.not_adj_symm h1 h2) id
      · ext u v
        simpa [D₂, Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, sum_adj_inr] using
          (ρ.adj_iff_or_rev (u := .inr u) (v := .inr v)).symm
    let ι₁ : D₁.Hom ρ.toDigraph := ⟨Sum.inl, fun h ↦ h⟩
    let ι₂ : D₂.Hom ρ.toDigraph := ⟨Sum.inr, fun h ↦ h⟩
    (⟨D₁, h₁, ι₁.isAcyclic_of_codomain ρ.isAcyclic⟩,
      ⟨D₂, h₂, ι₂.isAcyclic_of_codomain ρ.isAcyclic⟩)
  invFun p :=
    { toDigraph :=
        ⟨fun
          | Sum.inl u, Sum.inl v => p.1.toDigraph.Adj u v
          | Sum.inr u, Sum.inr v => p.2.toDigraph.Adj u v
          | _, _ => False⟩
      isOrientationOf := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨?_, ?_⟩
        · ext (u | u) (v | v)
          · exact iff_of_false (fun ⟨h1, h2⟩ ↦ p.1.not_adj_symm h1 h2) id
          · exact iff_of_false (fun ⟨h1, _⟩ ↦ h1) id
          · exact iff_of_false (fun ⟨h1, _⟩ ↦ h1) id
          · exact iff_of_false (fun ⟨h1, h2⟩ ↦ p.2.not_adj_symm h1 h2) id
        · ext (u | u) (v | v)
          · simpa [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, sum_adj_inl] using
              p.1.adj_iff_or_rev.symm
          · simp
          · simp
          · simpa [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, sum_adj_inr] using
              p.2.adj_iff_or_rev.symm
      isAcyclic := by
        let D : Digraph (V ⊕ W) :=
          ⟨fun
            | Sum.inl u, Sum.inl v => p.1.toDigraph.Adj u v
            | Sum.inr u, Sum.inr v => p.2.toDigraph.Adj u v
            | _, _ => False⟩
        have hinl : ∀ {u : V} {z : V ⊕ W}, TransGen D.Adj (.inl u) z →
            ∃ v, z = .inl v ∧ TransGen p.1.toDigraph.Adj u v := by
          intro u z h
          induction h with
          | @single b hadj =>
            rcases b with v | w
            exacts [⟨v, rfl, .single hadj⟩, False.elim hadj]
          | @tail b c _ hadj ih =>
            obtain ⟨v, rfl, htr⟩ := ih
            rcases c with v' | w
            exacts [⟨v', rfl, htr.tail hadj⟩, False.elim hadj]
        have hinr : ∀ {u : W} {z : V ⊕ W}, TransGen D.Adj (.inr u) z →
            ∃ w, z = .inr w ∧ TransGen p.2.toDigraph.Adj u w := by
          intro u z h
          induction h with
          | @single b hadj =>
            rcases b with v | w
            exacts [False.elim hadj, ⟨w, rfl, .single hadj⟩]
          | @tail b c _ hadj ih =>
            obtain ⟨w, rfl, htr⟩ := ih
            rcases c with v | w'
            exacts [False.elim hadj, ⟨w', rfl, htr.tail hadj⟩]
        rintro (u | u) h
        · obtain ⟨v, hv, htr⟩ := hinl h
          exact p.1.isAcyclic u ((Sum.inl.inj hv.symm) ▸ htr)
        · obtain ⟨w, hw, htr⟩ := hinr h
          exact p.2.isAcyclic u ((Sum.inr.inj hw.symm) ▸ htr) }
  left_inv ρ := by
    ext (u | u) (v | v)
    · rfl
    · exact iff_of_false id (fun h ↦ not_adj_sum_inl_inr u v (ρ.adj_of_toDigraph_adj h))
    · exact iff_of_false id (fun h ↦ not_adj_sum_inl_inr v u (ρ.adj_of_toDigraph_adj h).symm)
    · rfl
  right_inv p := by ext u v <;> rfl

@[simp, grind =]
theorem AcyclicOrientation.graphSumEquiv_apply_fst_adj {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (ρ : (G.sum H).AcyclicOrientation) (u v : V) :
    ((AcyclicOrientation.graphSumEquiv G H ρ).1).toDigraph.Adj u v ↔
      ρ.toDigraph.Adj (.inl u) (.inl v) := Iff.rfl

@[simp, grind =]
theorem AcyclicOrientation.graphSumEquiv_apply_snd_adj {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (ρ : (G.sum H).AcyclicOrientation) (u v : W) :
    ((AcyclicOrientation.graphSumEquiv G H ρ).2).toDigraph.Adj u v ↔
      ρ.toDigraph.Adj (.inr u) (.inr v) := Iff.rfl

/-- `SimpleGraph.stanleyCompatCount` is multiplicative under disjoint graph sums `G.sum H`. -/
theorem stanleyCompatCount_sum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x : ℕ) :
    (G.sum H).stanleyCompatCount x = G.stanleyCompatCount x * H.stanleyCompatCount x := by
  have heq :
      { p : ((V ⊕ W → Fin x) × (G.sum H).AcyclicOrientation) // p.2.IsCompatibleMap p.1 } ≃
        { p : (V → Fin x) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 } ×
          { q : (W → Fin x) × H.AcyclicOrientation // q.2.IsCompatibleMap q.1 } :=
    { toFun := fun ⟨⟨σ, ρ⟩, h⟩ ↦
        (⟨⟨σ ∘ Sum.inl, (AcyclicOrientation.graphSumEquiv G H ρ).1⟩, fun a b hab ↦ h hab⟩,
          ⟨⟨σ ∘ Sum.inr, (AcyclicOrientation.graphSumEquiv G H ρ).2⟩, fun a b hab ↦ h hab⟩)
      invFun := fun ⟨⟨⟨σ₁, ρ₁⟩, h₁⟩, ⟨⟨σ₂, ρ₂⟩, h₂⟩⟩ ↦
        ⟨⟨Sum.elim σ₁ σ₂, (AcyclicOrientation.graphSumEquiv G H).symm (ρ₁, ρ₂)⟩, by
          rintro (a | a) (b | b) hab
          · exact h₁ hab
          · exact False.elim hab
          · exact False.elim hab
          · exact h₂ hab⟩
      left_inv := fun ⟨⟨σ, ρ⟩, _⟩ ↦ by
        refine Subtype.ext (Prod.ext (funext fun z ↦ by rcases z with v | w <;> rfl) ?_)
        exact (AcyclicOrientation.graphSumEquiv G H).left_inv ρ
      right_inv := fun ⟨⟨⟨σ₁, ρ₁⟩, _⟩, ⟨⟨σ₂, ρ₂⟩, _⟩⟩ ↦ by
        ext <;> rfl }
  rw [stanleyCompatCount_def, stanleyCompatCount_def, stanleyCompatCount_def,
    Nat.card_congr heq, Nat.card_prod]

section StanleyDeletionContraction

private def restrictDeleteEdge {V : Type*} {G : SimpleGraph V} (e : Sym2 V)
    (ρ : G.AcyclicOrientation) : (G.deleteEdges {e}).AcyclicOrientation where
  toDigraph := ⟨fun a b ↦ ρ.toDigraph.Adj a b ∧ s(a, b) ≠ e⟩
  isOrientationOf := isOrientationOf_of_iff (fun _ _ ⟨hab, _⟩ ⟨hba, _⟩ ↦ ρ.not_adj_symm hab hba)
    fun a b ↦ by
      change (ρ.toDigraph.Adj a b ∧ s(a, b) ≠ e) ∨ (ρ.toDigraph.Adj b a ∧ s(b, a) ≠ e) ↔
        (G.deleteEdges {e}).Adj a b
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap (a := b) (b := a), ρ.adj_iff_or_rev]
      tauto
  isAcyclic := ρ.isAcyclic.anti fun _ _ h ↦ h.1

private lemma restrictDeleteEdge_adj_iff {V : Type*} {G : SimpleGraph V} (e : Sym2 V)
    (ρ : G.AcyclicOrientation) {a b : V} :
    (restrictDeleteEdge e ρ).toDigraph.Adj a b ↔ ρ.toDigraph.Adj a b ∧ s(a, b) ≠ e := Iff.rfl

private def addArc {V : Type*} (D : Digraph V) (a b : V) : Digraph V where
  Adj x y := D.Adj x y ∨ (x = a ∧ y = b)

private lemma transGen_addArc_iff {V : Type*} {D : Digraph V} {a b x y : V} :
    TransGen (addArc D a b).Adj x y ↔
      TransGen D.Adj x y ∨ (ReflTransGen D.Adj x a ∧ ReflTransGen D.Adj b y) := by
  constructor
  · intro h
    induction h with
    | single hadj =>
      rcases hadj with hD | ⟨rfl, rfl⟩
      · exact .inl (.single hD)
      · exact .inr ⟨.refl, .refl⟩
    | tail _ hadj ih =>
      rcases ih with htr | ⟨hxa, hbz⟩
      · rcases hadj with hD | ⟨rfl, rfl⟩
        · exact .inl (htr.tail hD)
        · exact .inr ⟨htr.to_reflTransGen, .refl⟩
      · rcases hadj with hD | ⟨rfl, rfl⟩
        · exact .inr ⟨hxa, hbz.tail hD⟩
        · exact .inr ⟨hxa, .refl⟩
  · rintro (htr | ⟨hxa, hby⟩)
    · exact TransGen.mono (fun _ _ h ↦ Or.inl h) _ _ htr
    · have hmono : ∀ {u v : V}, ReflTransGen D.Adj u v → ReflTransGen (addArc D a b).Adj u v := by
        intro u v h
        induction h with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail (Or.inl hadj)
      exact (TransGen.tail' (hmono hxa) (Or.inr ⟨rfl, rfl⟩)).trans_left (hmono hby)

private lemma isAcyclic_addArc_iff {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) {a b : V} :
    (addArc D a b).IsAcyclic ↔ ¬ ReflTransGen D.Adj b a := by
  refine ⟨fun hacyc hba ↦ ?_, fun hnot w hww ↦ ?_⟩
  · exact hacyc b (transGen_addArc_iff.mpr (.inr ⟨hba, .refl⟩))
  · rcases transGen_addArc_iff.mp hww with hww' | ⟨hwa, hbw⟩
    · exact hD w hww'
    · exact hnot (hbw.trans hwa)

private lemma isOrientationOf_addArc {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    (addArc ρ'.toDigraph a b).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  have heq_pair : s(a, b) = s(u, v) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Sym2.eq_swap]
  have hne : a ≠ b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hadj.ne, hadj.ne.symm]
  have hnot_ab : ¬ ρ'.toDigraph.Adj a b := fun h ↦
    (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj h)).2 (Set.mem_singleton_iff.mpr heq_pair)
  have hnot_ba : ¬ ρ'.toDigraph.Adj b a := fun h ↦
    (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj h)).2
      (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans heq_pair))
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    rintro ⟨h1 | ⟨rfl, rfl⟩, h2 | ⟨h2a, h2b⟩⟩
    · exact ρ'.not_adj_symm h1 h2
    · subst h2a; subst h2b; exact hnot_ba h1
    · exact hnot_ba h2
    · exact hne h2b
  · ext x y
    simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
    change (ρ'.toDigraph.Adj x y ∨ (x = a ∧ y = b)) ∨
      (ρ'.toDigraph.Adj y x ∨ (y = a ∧ x = b)) ↔ G.Adj x y
    have hsup : ρ'.toDigraph.Adj x y ∨ ρ'.toDigraph.Adj y x ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
      rw [← ρ'.adj_iff_or_rev, deleteEdges_adj, Set.mem_singleton_iff]
    have hpair : (x = a ∧ y = b) ∨ (y = a ∧ x = b) ↔ s(x, y) = s(u, v) := by
      rw [← heq_pair, Sym2.eq_iff, and_comm (a := y = a) (b := x = b)]
    constructor
    · rintro ((h | h) | (h | h))
      · exact (hsup.mp (.inl h)).1
      · rcases Sym2.eq_iff.mp (hpair.mp (.inl h)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hadj
        · rw [hx, hy]; exact hadj.symm
      · exact (hsup.mp (.inr h)).1
      · rcases Sym2.eq_iff.mp (hpair.mp (.inr h)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hadj
        · rw [hx, hy]; exact hadj.symm
    · intro hG
      by_cases hp : s(x, y) = s(u, v)
      · rcases hpair.mpr hp with h | h
        exacts [.inl (.inr h), .inr (.inr h)]
      · rcases hsup.mpr ⟨hG, hp⟩ with h | h
        exacts [.inl (.inl h), .inr (.inl h)]

private def extendAddArc {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hno : ¬ ReflTransGen ρ'.toDigraph.Adj b a) :
    G.AcyclicOrientation where
  toDigraph := addArc ρ'.toDigraph a b
  isOrientationOf := isOrientationOf_addArc hadj ρ' hab
  isAcyclic := (isAcyclic_addArc_iff ρ'.isAcyclic).mpr hno

private lemma restrictDeleteEdge_extendAddArc {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hno : ¬ ReflTransGen ρ'.toDigraph.Adj b a) :
    restrictDeleteEdge s(u, v) (extendAddArc hadj ρ' hab hno) = ρ' := by
  ext x y
  rw [restrictDeleteEdge_adj_iff]
  change (ρ'.toDigraph.Adj x y ∨ (x = a ∧ y = b)) ∧ s(x, y) ≠ s(u, v) ↔ ρ'.toDigraph.Adj x y
  refine ⟨?_, fun h ↦ ⟨.inl h, ?_⟩⟩
  · rintro ⟨h | ⟨rfl, rfl⟩, hne⟩
    · exact h
    · exfalso
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne rfl, hne Sym2.eq_swap]
  · exact fun hp ↦ (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj h)).2
      (Set.mem_singleton_iff.mpr hp)

private lemma extendAddArc_restrictDeleteEdge {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (ρ : G.AcyclicOrientation) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hdir : ρ.toDigraph.Adj a b)
    (hno : ¬ ReflTransGen (restrictDeleteEdge s(u, v) ρ).toDigraph.Adj b a) :
    extendAddArc hadj (restrictDeleteEdge s(u, v) ρ) hab hno = ρ := by
  ext x y
  change (ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (x = a ∧ y = b) ↔ ρ.toDigraph.Adj x y
  refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hdir, fun h ↦ ?_⟩
  by_cases hp : s(x, y) = s(u, v)
  · right
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (ρ.not_adj_symm hdir h)
    · exact False.elim (ρ.not_adj_symm hdir h)
    · exact ⟨rfl, rfl⟩
  · exact .inl ⟨h, hp⟩

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b)
    {a b : α} (h : ReflTransGen r a b) : ReflTransGen s a b := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (hrs _ _ hadj)

private lemma not_reflTransGen_of_adj_of_restrict {V : Type*} {G : SimpleGraph V} {u v : V}
    (ρ : G.AcyclicOrientation) {a b : V} (hdir : ρ.toDigraph.Adj a b) :
    ¬ ReflTransGen (restrictDeleteEdge s(u, v) ρ).toDigraph.Adj b a := by
  intro hba
  have hba' : ReflTransGen ρ.toDigraph.Adj b a :=
    reflTransGen_mono (fun _ _ h ↦ h.1) hba
  exact ρ.isAcyclic b (TransGen.tail' hba' hdir)

private def compatFiberDirectedEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (x : ℕ) (σ : V → Fin x) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hle : σ b ≤ σ a) :
    { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ ∧ ρ.toDigraph.Adj a b } ≃
      { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation //
        ρ'.IsCompatibleMap σ ∧ ¬ ReflTransGen ρ'.toDigraph.Adj b a } :=
  { toFun := fun ⟨ρ, hc, hdir⟩ ↦
      ⟨restrictDeleteEdge s(u, v) ρ,
        fun _ _ h ↦ hc h.1, not_reflTransGen_of_adj_of_restrict ρ hdir⟩
    invFun := fun ⟨ρ', hc', hno⟩ ↦
      ⟨extendAddArc hadj ρ' hab hno,
        fun _ _ h ↦ h.elim (fun h1 ↦ hc' h1) fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hle,
        Or.inr ⟨rfl, rfl⟩⟩
    left_inv := fun ⟨ρ, _, hdir⟩ ↦
      Subtype.ext (extendAddArc_restrictDeleteEdge hadj ρ hab hdir
        (not_reflTransGen_of_adj_of_restrict ρ hdir))
    right_inv := fun ⟨ρ', _, hno⟩ ↦
      Subtype.ext (restrictDeleteEdge_extendAddArc hadj ρ' hab hno) }

private lemma contractEdge_isAcyclic_aux {V : Type*} {G : SimpleGraph V} {u v : V}
    (ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation)
    (hno_vu : ¬ ReflTransGen ρ'.toDigraph.Adj v u)
    (hno_uv : ¬ ReflTransGen ρ'.toDigraph.Adj u v) :
    let π := contractProj s(u, v)
    let Dbar : Digraph (Quotient (edgeSetoid s(u, v))) :=
      ⟨fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ a b : V, ρ'.toDigraph.Adj a b ∧ π a = c₁ ∧ π b = c₂⟩
    Dbar.IsAcyclic := by
  intro π Dbar c₀ hc₀
  let cstar : Quotient (edgeSetoid s(u, v)) := π u
  have hcstar_v : π v = cstar := (contractProj_eq_iff.mpr (Or.inr rfl)).symm
  have hmem_uv : ∀ {z : V}, π z = cstar → z = u ∨ z = v := by
    intro z hz
    rcases contractProj_eq_iff.mp hz with rfl | hp
    · exact .inl rfl
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [.inl rfl, .inr rfl]
  have huniq : ∀ {z₁ z₂ : V}, π z₁ = π z₂ → π z₁ ≠ cstar → z₁ = z₂ := by
    intro z₁ z₂ h12 hne
    rcases contractProj_eq_iff.mp h12 with rfl | hp
    · rfl
    · exfalso
      apply hne
      rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [rfl, hcstar_v]
  have hno_pair : ∀ {a b : V}, (a = u ∨ a = v) → (b = u ∨ b = v) →
      ¬ TransGen ρ'.toDigraph.Adj a b := by
    intro a b ha hb htr
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ρ'.isAcyclic _ htr
    · exact hno_uv htr.to_reflTransGen
    · exact hno_vu htr.to_reflTransGen
    · exact ρ'.isAcyclic _ htr
  by_cases hcstar : TransGen Dbar.Adj cstar cstar
  · have hwalk : ∀ {c : Quotient (edgeSetoid s(u, v))}, TransGen Dbar.Adj cstar c →
        (∃ a b : V, (a = u ∨ a = v) ∧ (b = u ∨ b = v) ∧ TransGen ρ'.toDigraph.Adj a b) ∨
          (c ≠ cstar ∧ ∃ a x : V, (a = u ∨ a = v) ∧ π x = c ∧
            TransGen ρ'.toDigraph.Adj a x) := by
      intro c hc
      induction hc with
      | @single c₁ hstep =>
        rcases hstep with ⟨hne, a, x, hadj, ha, rfl⟩
        exact .inr ⟨hne.symm, a, x, hmem_uv ha, rfl, .single hadj⟩
      | @tail c₁ c₂ _ hstep ih =>
        rcases ih with ⟨a, b, ha, hb, htr⟩ | ⟨hc₁ne, a, x₁, ha, hx₁, htr⟩
        · exact .inl ⟨a, b, ha, hb, htr⟩
        · rcases hstep with ⟨_, y₁, y₂, hadj, hy₁, hy₂⟩
          have heq : y₁ = x₁ := huniq (hy₁.trans hx₁.symm) (hy₁.symm ▸ hc₁ne)
          subst heq
          by_cases hc₂ : c₂ = cstar
          · exact .inl ⟨a, y₂, ha, hmem_uv (hy₂.trans hc₂), htr.tail hadj⟩
          · exact .inr ⟨hc₂, a, y₂, ha, hy₂, htr.tail hadj⟩
    rcases hwalk hcstar with ⟨a, b, ha, hb, htr⟩ | ⟨hne, _⟩
    · exact hno_pair ha hb htr
    · exact hne rfl
  · have hc₀ne : c₀ ≠ cstar := fun h ↦ hcstar (h ▸ hc₀)
    have havoid : ∀ {c₁ c₂ : Quotient (edgeSetoid s(u, v))},
        ReflTransGen Dbar.Adj c₀ c₁ → TransGen Dbar.Adj c₁ c₂ →
        ReflTransGen Dbar.Adj c₂ c₀ →
        ∃ x₁ x₂ : V, π x₁ = c₁ ∧ π x₂ = c₂ ∧ TransGen ρ'.toDigraph.Adj x₁ x₂ := by
      intro c₁ c₂ h01 h12 h20
      induction h12 with
      | @single c₃ hstep =>
        rcases hstep with ⟨_, x₁, x₃, hadj, hx₁, hx₃⟩
        exact ⟨x₁, x₃, hx₁, hx₃, .single hadj⟩
      | @tail c₃ c₄ h13 hstep ih =>
        have h30 : ReflTransGen Dbar.Adj c₃ c₀ := ReflTransGen.head hstep h20
        obtain ⟨x₁, x₃, hx₁, hx₃, htr⟩ := ih h30
        have hc₃ : c₃ ≠ cstar := by
          intro heq
          subst heq
          exact hcstar ((TransGen.head' hstep h20).trans_left (h01.trans h13.to_reflTransGen))
        rcases hstep with ⟨_, y₃, y₄, hadj, hy₃, hy₄⟩
        have heq : y₃ = x₃ := huniq (hy₃.trans hx₃.symm) (hy₃.symm ▸ hc₃)
        subst heq
        exact ⟨x₁, y₄, hx₁, hy₄, htr.tail hadj⟩
    obtain ⟨x₁, x₂, hx₁, hx₂, htr⟩ := havoid .refl hc₀ .refl
    have heq : x₁ = x₂ := huniq (hx₁.trans hx₂.symm) (hx₁.symm ▸ hc₀ne)
    exact ρ'.isAcyclic x₁ (heq ▸ htr)

private def contractAcyclicOrientationEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation //
        ¬ ReflTransGen ρ'.toDigraph.Adj v u ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v } ≃
      (G.contractEdge s(u, v)).AcyclicOrientation := by
  let e : Sym2 V := s(u, v)
  let G' := G.deleteEdges {e}
  let Gc := G.contractEdge e
  let π := contractProj e
  have hno_pair : ∀ (ρ' : G'.AcyclicOrientation)
      (hno_vu : ¬ ReflTransGen ρ'.toDigraph.Adj v u)
      (hno_uv : ¬ ReflTransGen ρ'.toDigraph.Adj u v) {a b : V},
      (a = u ∨ a = v) → (b = u ∨ b = v) → ¬ TransGen ρ'.toDigraph.Adj a b := by
    intro ρ' hno_vu hno_uv a b ha hb htr
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ρ'.isAcyclic _ htr
    · exact hno_uv htr.to_reflTransGen
    · exact hno_vu htr.to_reflTransGen
    · exact ρ'.isAcyclic _ htr
  have hmem : ∀ {x y : V}, s(x, y) = e → (x = u ∨ x = v) ∧ (y = u ∨ y = v) := by
    intro x y hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨.inl rfl, .inr rfl⟩, ⟨.inr rfl, .inl rfl⟩]
  let toFun : { ρ' : G'.AcyclicOrientation //
      ¬ ReflTransGen ρ'.toDigraph.Adj v u ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v } →
      Gc.AcyclicOrientation := fun ⟨ρ', hno_vu, hno_uv⟩ ↦
    { toDigraph := ⟨fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ a b : V, ρ'.toDigraph.Adj a b ∧ π a = c₁ ∧ π b = c₂⟩
      isOrientationOf := by
        rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        refine ⟨?_, ?_⟩
        · ext c₁ c₂
          simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
          rintro ⟨⟨hcne, a₁, b₁, h1, rfl, rfl⟩, ⟨_, a₂, b₂, h2, h2a, h2b⟩⟩
          rcases contractProj_eq_iff.mp h2b with rfl | hp1 <;>
            rcases contractProj_eq_iff.mp h2a with rfl | hp2
          · exact ρ'.not_adj_symm h1 h2
          · have huv₁ := hmem hp2
            exact hno_pair ρ' hno_vu hno_uv huv₁.1 huv₁.2 ((TransGen.single h2).tail h1)
          · have huv₁ := hmem hp1
            exact hno_pair ρ' hno_vu hno_uv huv₁.2 huv₁.1 ((TransGen.single h1).tail h2)
          · have hπ1 : π a₁ = π u := by
              rcases Sym2.eq_iff.mp hp1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
              · rfl
            have hπ2 : π b₁ = π u := by
              rcases Sym2.eq_iff.mp hp2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
              · rfl
            exact hcne (hπ1.trans hπ2.symm)
        · ext c₁ c₂
          simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
          rw [contractEdge_adj_iff]
          constructor
          · rintro (⟨hne, a, b, hab, ha, hb⟩ | ⟨hne, a, b, hab, ha, hb⟩)
            · exact ⟨hne, a, b, (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hab)).1, ha, hb⟩
            · exact ⟨hne.symm, b, a, (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hab)).1.symm,
                hb, ha⟩
          · rintro ⟨hne, a, b, hab, ha, hb⟩
            have hp : s(a, b) ≠ e := fun h ↦
              hne (ha.symm.trans ((contractProj_eq_iff.mpr (Or.inr h)).trans hb))
            have hG' : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr hp⟩
            rcases ρ'.adj_iff_or_rev.mp hG' with h | h
            exacts [.inl ⟨hne, a, b, h, ha, hb⟩, .inr ⟨hne.symm, b, a, h, hb, ha⟩]
      isAcyclic := contractEdge_isAcyclic_aux ρ' hno_vu hno_uv }
  let invFun : Gc.AcyclicOrientation → { ρ' : G'.AcyclicOrientation //
      ¬ ReflTransGen ρ'.toDigraph.Adj v u ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v } := fun ρbar ↦ by
    let D' : Digraph V := ⟨fun a b ↦ G'.Adj a b ∧ ρbar.toDigraph.Adj (π a) (π b)⟩
    let h' : D'.IsOrientationOf G' := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext a b
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
        exact fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ ρbar.not_adj_symm h1 h2
      · ext a b
        simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
        change (G'.Adj a b ∧ ρbar.toDigraph.Adj (π a) (π b)) ∨
          (G'.Adj b a ∧ ρbar.toDigraph.Adj (π b) (π a)) ↔ G'.Adj a b
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ h2.1.symm, fun hG' ↦ ?_⟩
        obtain ⟨hG, hne⟩ := deleteEdges_adj.mp hG'
        have hπ : π a ≠ π b := fun h ↦ by
          rcases contractProj_eq_iff.mp h with rfl | hp
          · exact hG.ne rfl
          · exact hne (Set.mem_singleton_iff.mpr hp)
        have hGc : Gc.Adj (π a) (π b) := contractEdge_adj_iff.mpr ⟨hπ, a, b, hG, rfl, rfl⟩
        rcases ρbar.adj_iff_or_rev.mp hGc with h1 | h2
        exacts [.inl ⟨hG', h1⟩, .inr ⟨hG'.symm, h2⟩]
    let ι : D'.Hom ρbar.toDigraph := ⟨π, fun h ↦ h.2⟩
    let ρ' : G'.AcyclicOrientation := ⟨D', h', ι.isAcyclic_of_codomain ρbar.isAcyclic⟩
    have hpush : ∀ {a b : V}, TransGen ρ'.toDigraph.Adj a b →
        TransGen ρbar.toDigraph.Adj (π a) (π b) := by
      intro a b htr
      induction htr with
      | single h => exact .single h.2
      | tail _ h ih => exact ih.tail h.2
    have hπuv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
    refine ⟨ρ', fun hvu ↦ ?_, fun huv ↦ ?_⟩
    · rcases reflTransGen_iff_eq_or_transGen.mp hvu with heq | htr
      · subst heq; exact hadj.ne rfl
      · have hbar := hpush htr
        rw [hπuv] at hbar
        exact ρbar.isAcyclic (π v) hbar
    · rcases reflTransGen_iff_eq_or_transGen.mp huv with heq | htr
      · subst heq; exact hadj.ne rfl
      · have hbar := hpush htr
        rw [hπuv] at hbar
        exact ρbar.isAcyclic (π v) hbar
  refine ⟨toFun, invFun, fun ⟨ρ', hno_vu, hno_uv⟩ ↦ Subtype.ext ?_, fun ρbar ↦ ?_⟩
  · ext a b
    change (G'.Adj a b ∧ (π a ≠ π b ∧
      ∃ x y : V, ρ'.toDigraph.Adj x y ∧ π x = π a ∧ π y = π b)) ↔ ρ'.toDigraph.Adj a b
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hG', hcne, x, y, hxy, hxa, hyb⟩
      by_contra hnot
      have hba : ρ'.toDigraph.Adj b a := (ρ'.adj_iff_or_rev.mp hG').resolve_left hnot
      have h_self : (toFun ⟨ρ', hno_vu, hno_uv⟩).toDigraph.Adj (π a) (π b) ∧
          (toFun ⟨ρ', hno_vu, hno_uv⟩).toDigraph.Adj (π b) (π a) :=
        ⟨⟨hcne, x, y, hxy, hxa, hyb⟩, ⟨hcne.symm, b, a, hba, rfl, rfl⟩⟩
      exact (toFun ⟨ρ', hno_vu, hno_uv⟩).not_adj_symm h_self.1 h_self.2
    · have hG' := ρ'.adj_of_toDigraph_adj h
      obtain ⟨hG, hne⟩ := deleteEdges_adj.mp hG'
      have hcne : π a ≠ π b := fun heq ↦ by
        rcases contractProj_eq_iff.mp heq with rfl | hp
        · exact hG.ne rfl
        · exact hne (Set.mem_singleton_iff.mpr hp)
      exact ⟨hG', hcne, a, b, h, rfl, rfl⟩
  · ext c₁ c₂
    change (c₁ ≠ c₂ ∧ ∃ a b : V,
      (G'.Adj a b ∧ ρbar.toDigraph.Adj (π a) (π b)) ∧ π a = c₁ ∧ π b = c₂) ↔
      ρbar.toDigraph.Adj c₁ c₂
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨_, a, b, ⟨_, hab⟩, rfl, rfl⟩
      exact hab
    · obtain ⟨hne, a, b, hab, rfl, rfl⟩ := contractEdge_adj_iff.mp (ρbar.adj_of_toDigraph_adj h)
      have hp : s(a, b) ≠ e := fun h' ↦ hne (contractProj_eq_iff.mpr (Or.inr h'))
      exact ⟨hne, a, b, ⟨deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr hp⟩, h⟩, rfl, rfl⟩

private lemma contractAcyclicOrientationEquiv_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v)
    (ρ' : { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation //
      ¬ ReflTransGen ρ'.toDigraph.Adj v u ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v })
    (c₁ c₂ : Quotient (edgeSetoid s(u, v))) :
    (contractAcyclicOrientationEquiv hadj ρ').toDigraph.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ a b : V, ρ'.val.toDigraph.Adj a b ∧
        contractProj s(u, v) a = c₁ ∧ contractProj s(u, v) b = c₂ := Iff.rfl

private lemma compat_contractAcyclicOrientationEquiv_iff {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {x : ℕ} (σ : V → Fin x) (hσ : σ u = σ v)
    (ρ' : { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation //
      ¬ ReflTransGen ρ'.toDigraph.Adj v u ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v }) :
    let σbar : Quotient (edgeSetoid s(u, v)) → Fin x := Quotient.lift σ fun a b hab ↦ by
      rcases edgeSetoid_rel_iff.mp hab with rfl | hp
      · rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hσ, hσ.symm]
    (contractAcyclicOrientationEquiv hadj ρ').IsCompatibleMap σbar ↔ ρ'.val.IsCompatibleMap σ := by
  intro σbar
  constructor
  · intro h a b hab
    have hπ : contractProj s(u, v) a ≠ contractProj s(u, v) b := fun heq ↦ by
      have hG' := ρ'.val.adj_of_toDigraph_adj hab
      rcases contractProj_eq_iff.mp heq with rfl | hp
      · exact hG'.ne rfl
      · exact (deleteEdges_adj.mp hG').2 (Set.mem_singleton_iff.mpr hp)
    have hadj_bar : (contractAcyclicOrientationEquiv hadj ρ').toDigraph.Adj
        (contractProj s(u, v) a) (contractProj s(u, v) b) :=
      (contractAcyclicOrientationEquiv_adj_iff hadj ρ' _ _).mpr ⟨hπ, a, b, hab, rfl, rfl⟩
    simpa only [σbar, contractProj_def, Quotient.lift_mk] using h hadj_bar
  · intro h c₁ c₂ hc
    obtain ⟨_, a, b, hab, rfl, rfl⟩ :=
      (contractAcyclicOrientationEquiv_adj_iff hadj ρ' c₁ c₂).mp hc
    simpa only [σbar, contractProj_def, Quotient.lift_mk] using h hab

private lemma natCard_sigma_compat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : ℕ) :
    G.stanleyCompatCount x =
      ∑ σ : V → Fin x, Nat.card { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } := by
  have heq :
      { p : (V → Fin x) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 } ≃
        Σ σ : V → Fin x, { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } :=
    { toFun := fun ⟨⟨σ, ρ⟩, h⟩ ↦ ⟨σ, ⟨ρ, h⟩⟩
      invFun := fun ⟨σ, ⟨ρ, h⟩⟩ ↦ ⟨⟨σ, ρ⟩, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [stanleyCompatCount_def, Nat.card_congr heq, Nat.card_sigma]

private lemma natCard_sum_cover_eq_add_inter {α : Type*} [Finite α] {P Q : α → Prop}
    (hc : ∀ a, P a ∨ Q a) :
    Nat.card { a : α // P a } + Nat.card { a : α // Q a } =
      Nat.card α + Nat.card { a : α // P a ∧ Q a } := by
  classical
  have heq : { a : α // P a } ⊕ { a : α // Q a } ≃ α ⊕ { a : α // P a ∧ Q a } :=
    { toFun := fun x ↦ match x with
        | .inl ⟨a, _⟩ => .inl a
        | .inr ⟨a, hq⟩ => if hp : P a then .inr ⟨a, hp, hq⟩ else .inl a
      invFun := fun y ↦ match y with
        | .inl a => if hp : P a then .inl ⟨a, hp⟩
            else .inr ⟨a, (hc a).resolve_left hp⟩
        | .inr ⟨a, _, hq⟩ => .inr ⟨a, hq⟩
      left_inv := fun x ↦ by
        rcases x with ⟨a, hp⟩ | ⟨a, hq⟩
        · simp [hp]
        · by_cases hp : P a <;> simp [hp]
      right_inv := fun y ↦ by
        rcases y with a | ⟨a, hp, hq⟩
        · by_cases hp : P a <;> simp [hp]
        · simp [hp] }
  rw [← Nat.card_sum, ← Nat.card_sum, Nat.card_congr heq]

private noncomputable def descendEdgeMap {V α : Type*} {u v : V} (σ : V → α) (hσ : σ u = σ v) :
    Quotient (edgeSetoid s(u, v)) → α :=
  Quotient.lift σ fun _ _ hab ↦ by
    rcases edgeSetoid_rel_iff.mp hab with rfl | hp
    · rfl
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hσ, hσ.symm]

private lemma stanleyCompatCount_contractEdge_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (x : ℕ) :
    (G.contractEdge s(u, v)).stanleyCompatCount x =
      ∑ σ : V → Fin x,
        if hσ : σ u = σ v then
          Nat.card { ρbar : (G.contractEdge s(u, v)).AcyclicOrientation //
            ρbar.IsCompatibleMap (descendEdgeMap σ hσ) }
        else 0 := by
  classical
  have := Fintype.ofFinite (Quotient (edgeSetoid s(u, v)))
  let Gc := G.contractEdge s(u, v)
  let f : (V → Fin x) → ℕ := fun σ ↦
    if hσ : σ u = σ v then
      Nat.card { ρbar : Gc.AcyclicOrientation // ρbar.IsCompatibleMap (descendEdgeMap σ hσ) }
    else 0
  rw [natCard_sigma_compat]
  let s : Finset (V → Fin x) := Finset.univ.filter fun σ : V → Fin x ↦ σ u = σ v
  let hmap : s ≃ (Quotient (edgeSetoid s(u, v)) → Fin x) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ descendEdgeMap σ (Finset.mem_filter.mp hσ).2
      invFun := fun σbar ↦
        ⟨fun z ↦ σbar (contractProj s(u, v) z),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg σbar (contractProj_eq_iff.mpr (Or.inr (rfl : s(u, v) = s(u, v))))⟩⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (funext fun z ↦ by
        dsimp only [descendEdgeMap]
        rw [contractProj_def, Quotient.lift_mk])
      right_inv := fun σbar ↦ funext fun q ↦ by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep q
        dsimp only [descendEdgeMap]
        rw [Quotient.lift_mk, ← contractProj_def s(u, v)] }
  rw [← hmap.sum_comp]
  have hcoe :
      ∑ σ : s, Nat.card { ρbar : Gc.AcyclicOrientation // ρbar.IsCompatibleMap (hmap σ) } =
        ∑ σ : s, f σ.val :=
    Finset.sum_congr rfl fun ⟨σ, hσ⟩ _ ↦ by
      dsimp only [f, hmap]
      rw [Equiv.coe_fn_mk]
      split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_filter.mp hσ).2)
  rw [hcoe, Finset.sum_coe_sort s f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only [f]
  split_ifs <;> rfl

private lemma natCard_compat_eq_add_contractEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {x : ℕ} (σ : V → Fin x) (hσ : σ u = σ v) :
    Nat.card { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } =
      Nat.card { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation // ρ'.IsCompatibleMap σ } +
        Nat.card { ρbar : (G.contractEdge s(u, v)).AcyclicOrientation //
          ρbar.IsCompatibleMap (descendEdgeMap σ hσ) } := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  let Gc := G.contractEdge s(u, v)
  have hsplit :
      { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } ≃
        { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ ∧ ρ.toDigraph.Adj u v } ⊕
          { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ ∧ ρ.toDigraph.Adj v u } :=
    { toFun := fun ⟨ρ, hc⟩ ↦
        if hdir : ρ.toDigraph.Adj u v then .inl ⟨ρ, hc, hdir⟩
        else .inr ⟨ρ, hc, (ρ.adj_iff_or_rev.mp hadj).resolve_left hdir⟩
      invFun := fun p ↦ match p with
        | .inl ⟨ρ, hc, _⟩ => ⟨ρ, hc⟩
        | .inr ⟨ρ, hc, _⟩ => ⟨ρ, hc⟩
      left_inv := fun ⟨ρ, _⟩ ↦ by by_cases hdir : ρ.toDigraph.Adj u v <;> simp [hdir]
      right_inv := fun p ↦ by
        rcases p with ⟨ρ, _, hdir⟩ | ⟨ρ, _, hdir⟩
        · simp [hdir]
        · have hn : ¬ ρ.toDigraph.Adj u v := fun h ↦ ρ.not_adj_symm h hdir
          simp [hn] }
  have hfwd := compatFiberDirectedEquiv hadj x σ (Or.inl ⟨rfl, rfl⟩) hσ.symm.le
  have hbwd := compatFiberDirectedEquiv hadj x σ (Or.inr ⟨rfl, rfl⟩) hσ.le
  let Compat' := { ρ' : G'.AcyclicOrientation // ρ'.IsCompatibleMap σ }
  let P_uv : Compat' → Prop := fun ρ' ↦ ¬ ReflTransGen ρ'.val.toDigraph.Adj v u
  let P_vu : Compat' → Prop := fun ρ' ↦ ¬ ReflTransGen ρ'.val.toDigraph.Adj u v
  have hcov : ∀ ρ' : Compat', P_uv ρ' ∨ P_vu ρ' := fun ρ' ↦ by
    by_contra hnot
    dsimp only [P_uv, P_vu] at hnot
    push Not at hnot
    exact hadj.ne (ρ'.val.isAcyclic.eq_of_reflTransGen hnot.2 hnot.1)
  have hP_uv_eq :
      { ρ' : G'.AcyclicOrientation // ρ'.IsCompatibleMap σ ∧ ¬ ReflTransGen ρ'.toDigraph.Adj v u } ≃
        { ρ' : Compat' // P_uv ρ' } :=
    { toFun := fun ⟨ρ', hc, hno⟩ ↦ ⟨⟨ρ', hc⟩, hno⟩
      invFun := fun ⟨⟨ρ', hc⟩, hno⟩ ↦ ⟨ρ', hc, hno⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hP_vu_eq :
      { ρ' : G'.AcyclicOrientation // ρ'.IsCompatibleMap σ ∧ ¬ ReflTransGen ρ'.toDigraph.Adj u v } ≃
        { ρ' : Compat' // P_vu ρ' } :=
    { toFun := fun ⟨ρ', hc, hno⟩ ↦ ⟨⟨ρ', hc⟩, hno⟩
      invFun := fun ⟨⟨ρ', hc⟩, hno⟩ ↦ ⟨ρ', hc, hno⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hboth :
      { ρ' : Compat' // P_uv ρ' ∧ P_vu ρ' } ≃
        { ρbar : Gc.AcyclicOrientation // ρbar.IsCompatibleMap (descendEdgeMap σ hσ) } :=
    { toFun := fun ⟨⟨ρ', hc⟩, h1, h2⟩ ↦
        ⟨contractAcyclicOrientationEquiv hadj ⟨ρ', h1, h2⟩,
          (compat_contractAcyclicOrientationEquiv_iff hadj σ hσ ⟨ρ', h1, h2⟩).mpr hc⟩
      invFun := fun ⟨ρbar, hcbar⟩ ↦
        let q := (contractAcyclicOrientationEquiv hadj).symm ρbar
        have hq : contractAcyclicOrientationEquiv hadj q = ρbar :=
          (contractAcyclicOrientationEquiv hadj).apply_symm_apply ρbar
        have hc' : q.val.IsCompatibleMap σ :=
          (compat_contractAcyclicOrientationEquiv_iff hadj σ hσ q).mp (hq.symm ▸ hcbar)
        ⟨⟨q.val, hc'⟩, q.property.1, q.property.2⟩
      left_inv := fun ⟨⟨ρ', _⟩, h1, h2⟩ ↦ by
        have h := congrArg Subtype.val
          ((contractAcyclicOrientationEquiv hadj).symm_apply_apply ⟨ρ', h1, h2⟩)
        dsimp only [Compat']
        rw [Subtype.ext_iff, Subtype.ext_iff]
        exact h
      right_inv := fun ⟨ρbar, _⟩ ↦
        Subtype.ext ((contractAcyclicOrientationEquiv hadj).apply_symm_apply ρbar) }
  rw [Nat.card_congr hsplit, Nat.card_sum,
    Nat.card_congr (hfwd.trans hP_uv_eq), Nat.card_congr (hbwd.trans hP_vu_eq),
    natCard_sum_cover_eq_add_inter hcov, Nat.card_congr hboth]

private lemma natCard_compat_eq_of_lt {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {x : ℕ} (σ : V → Fin x) {a b : V}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (hG_ab : G.Adj a b) (hlt : σ b < σ a) :
    Nat.card { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } =
      Nat.card { ρ' : (G.deleteEdges {s(u, v)}).AcyclicOrientation // ρ'.IsCompatibleMap σ } := by
  let G' := G.deleteEdges {s(u, v)}
  have hdir : ∀ {ρ : G.AcyclicOrientation}, ρ.IsCompatibleMap σ → ρ.toDigraph.Adj a b := by
    intro ρ hc
    refine (ρ.adj_iff_or_rev.mp hG_ab).resolve_right fun hba ↦ ?_
    exact not_le_of_gt hlt (hc hba)
  have hno : ∀ {ρ' : G'.AcyclicOrientation},
      ρ'.IsCompatibleMap σ → ¬ ReflTransGen ρ'.toDigraph.Adj b a := by
    intro ρ' hc' hba
    exact not_le_of_gt hlt (hc'.le_of_reflTransGen hba)
  let heq_G :
      { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ } ≃
        { ρ : G.AcyclicOrientation // ρ.IsCompatibleMap σ ∧ ρ.toDigraph.Adj a b } :=
    { toFun := fun ⟨ρ, hc⟩ ↦ ⟨ρ, hc, hdir hc⟩
      invFun := fun ⟨ρ, hc, _⟩ ↦ ⟨ρ, hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let heq_G' :
      { ρ' : G'.AcyclicOrientation //
          ρ'.IsCompatibleMap σ ∧ ¬ ReflTransGen ρ'.toDigraph.Adj b a } ≃
        { ρ' : G'.AcyclicOrientation // ρ'.IsCompatibleMap σ } :=
    { toFun := fun ⟨ρ', hc', _⟩ ↦ ⟨ρ', hc'⟩
      invFun := fun ⟨ρ', hc'⟩ ↦ ⟨ρ', hc', hno hc'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr ((heq_G.trans (compatFiberDirectedEquiv hadj x σ hab hlt.le)).trans heq_G')

/-- **Deletion–contraction for Stanley compatible-pair counts**: for any edge `G.Adj u v` on a
finite vertex type and any `x : ℕ`,
`G.stanleyCompatCount x = (G.deleteEdges {s(u, v)}).stanleyCompatCount x +
(G.contractEdge s(u, v)).stanleyCompatCount x`. -/
theorem stanleyCompatCount_eq_deleteEdges_add_contractEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) (x : ℕ) :
    G.stanleyCompatCount x =
      (G.deleteEdges {s(u, v)}).stanleyCompatCount x +
        (G.contractEdge s(u, v)).stanleyCompatCount x := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype (Quotient (edgeSetoid s(u, v)))
  rw [natCard_sigma_compat, natCard_sigma_compat, stanleyCompatCount_contractEdge_eq_sum x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · exact natCard_compat_eq_add_contractEdge hadj σ hσ
  · rw [add_zero]
    rcases ne_iff_lt_or_gt.mp hσ with hlt | hgt
    · exact natCard_compat_eq_of_lt hadj σ (Or.inr ⟨rfl, rfl⟩) hadj.symm hlt
    · exact natCard_compat_eq_of_lt hadj σ (Or.inl ⟨rfl, rfl⟩) hadj hgt

end StanleyDeletionContraction

section ReciprocityAndEvaluations

private lemma stanleyCompatCount_rec_aux (m : ℕ) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℕ),
      G.edgeSet.ncard = m →
      (G.stanleyCompatCount x : ℤ) =
        (-1 : ℤ) ^ Fintype.card V * (PaperLib.Combinatorics.chromaticPolynomial G).eval (-(x : ℤ))
          := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G x hm
    by_cases hbot : G = ⊥
    · subst hbot
      rw [stanleyCompatCount_bot, PaperLib.Combinatorics.chromaticPolynomial_bot, eval_pow, eval_X,
        Nat.cast_pow,
        ← mul_pow]
      simp
    · obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hbot
      classical
      cases nonempty_fintype (Quotient (edgeSetoid s(u, v)))
      let G' := G.deleteEdges {s(u, v)}
      let Gc := G.contractEdge s(u, v)
      have hmem : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
      have hcard_G' : G'.edgeSet.ncard < m := by
        have hsub := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hmem) (Set.toFinite G.edgeSet)
        rw [Set.ncard_singleton, ← edgeSet_deleteEdges] at hsub
        dsimp only [G']
        omega
      have hcard_Gc : Gc.edgeSet.ncard < m := by
        have hle := hadj.ncard_edgeSet_contractEdge_add_one_le
        dsimp only [Gc]
        omega
      have ihG' := ih G'.edgeSet.ncard hcard_G' G' x rfl
      have ihGc := ih Gc.edgeSet.ncard hcard_Gc Gc x rfl
      have hcardV := hadj.card_quotient_edgeSetoid_add_one
      have hsign : (-1 : ℤ) ^ Fintype.card V =
          -((-1 : ℤ) ^ Fintype.card (Quotient (edgeSetoid s(u, v)))) := by
        rw [← hcardV, pow_succ, mul_neg_one]
      have hrec_s := stanleyCompatCount_eq_deleteEdges_add_contractEdge hadj x
      have hrec_p := hadj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge
      rw [hrec_s, Nat.cast_add, ihG', ihGc, hrec_p, eval_sub, mul_sub]
      rw [hsign]
      ring

/-- **Stanley's Chromatic Reciprocity Theorem (Theorem 1.2)**: for any finite simple graph `G` on
`V` and any `x : ℕ`,
`(G.stanleyCompatCount x : ℤ) = (-1 : ℤ) ^ Fintype.card V * G.chromaticPolynomial.eval (-(x : ℤ))`.
-/
theorem stanleyCompatCount_eq_neg_one_pow_mul_eval_chromaticPolynomial {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : ℕ) :
    (G.stanleyCompatCount x : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (PaperLib.Combinatorics.chromaticPolynomial G).eval (-(x : ℤ)) :=
  stanleyCompatCount_rec_aux G.edgeSet.ncard G x rfl

/-- At `x = 1`, `G.stanleyCompatCount 1` equals `G.acyclicOrientationCount`. -/
@[simp, grind =]
theorem stanleyCompatCount_one {V : Type*} (G : SimpleGraph V) :
    G.stanleyCompatCount 1 = G.acyclicOrientationCount := by
  have heq :
      { p : (V → Fin 1) × G.AcyclicOrientation // p.2.IsCompatibleMap p.1 } ≃
        G.AcyclicOrientation :=
    { toFun := fun p ↦ p.val.2
      invFun := fun ρ ↦ ⟨⟨fun _ ↦ 0, ρ⟩, fun _ _ _ ↦ le_rfl⟩
      left_inv := fun ⟨⟨σ, ρ⟩, _⟩ ↦
        Subtype.ext (Prod.ext (funext fun v ↦ Subsingleton.elim (0 : Fin 1) (σ v)) rfl)
      right_inv := fun _ ↦ rfl }
  rw [stanleyCompatCount_def, acyclicOrientationCount_def, Nat.card_congr heq]

/-- On a complete graph `(⊤ : SimpleGraph V)` with `[Fintype V]`,
`(⊤ : SimpleGraph V).stanleyCompatCount x = x.ascFactorial (Fintype.card V)`. -/
@[simp]
theorem stanleyCompatCount_top (V : Type*) [Fintype V] (x : ℕ) :
    (⊤ : SimpleGraph V).stanleyCompatCount x = x.ascFactorial (Fintype.card V) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [stanleyCompatCount_eq_neg_one_pow_mul_eval_chromaticPolynomial,
    PaperLib.Combinatorics.chromaticPolynomial_top]
  have hneg := ascPochhammer_eval_neg_eq_descPochhammer ℤ (-(x : ℤ)) (Fintype.card V)
  rw [neg_neg] at hneg
  have hcast : ((x.ascFactorial (Fintype.card V) : ℕ) : ℤ) =
      (ascPochhammer ℤ (Fintype.card V)).eval (x : ℤ) :=
    (ascPochhammer_nat_eq_natCast_ascFactorial ℤ x (Fintype.card V)).symm
  rw [hcast, hneg]

/-- Cast form of `SimpleGraph.stanleyCompatCount_top` in any semiring `R`:
`((⊤ : SimpleGraph V).stanleyCompatCount x : R) = (ascPochhammer R (Fintype.card V)).eval (x : R)`.
-/
theorem stanleyCompatCount_top_cast (R : Type*) [Semiring R] (V : Type*) [Fintype V] (x : ℕ) :
    ((⊤ : SimpleGraph V).stanleyCompatCount x : R) =
      (ascPochhammer R (Fintype.card V)).eval (x : R) := by
  rw [stanleyCompatCount_top, ascPochhammer_nat_eq_natCast_ascFactorial]

/-- On the disjoint union `(⊥ : SimpleGraph (Fin n)).sum (⊤ : SimpleGraph (Fin m))`,
`stanleyCompatCount x = x ^ n * x.ascFactorial m`. -/
theorem stanleyCompatCount_bot_sum_top (n m x : ℕ) :
    ((⊥ : SimpleGraph (Fin n)).sum (⊤ : SimpleGraph (Fin m))).stanleyCompatCount x =
      x ^ n * x.ascFactorial m := by
  rw [stanleyCompatCount_sum, stanleyCompatCount_bot, stanleyCompatCount_top, Fintype.card_fin,
    Fintype.card_fin]

end ReciprocityAndEvaluations

section Witnesses

/-- Concrete witness on `⊤ : SimpleGraph (Fin 3)` at `x = 2`:
`(⊤ : SimpleGraph (Fin 3)).stanleyCompatCount 2 = 24`. -/
theorem stanleyCompatCount_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).stanleyCompatCount 2 = 24 := by
  rw [stanleyCompatCount_top, Fintype.card_fin]
  decide

/-- Concrete witness on `(⊥ : SimpleGraph (Fin 2)).sum (⊤ : SimpleGraph (Fin 3))` at `x = 2`:
`stanleyCompatCount = 96`. -/
theorem stanleyCompatCount_bot_sum_top_two_three_two :
    ((⊥ : SimpleGraph (Fin 2)).sum (⊤ : SimpleGraph (Fin 3))).stanleyCompatCount 2 = 96 := by
  rw [stanleyCompatCount_bot_sum_top]
  decide

end Witnesses

end CompatibleMapsAndStanleyCount

end SimpleGraph
