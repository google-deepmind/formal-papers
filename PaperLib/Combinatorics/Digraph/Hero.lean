module

public import PaperLib.Combinatorics.Digraph.Dichromatic
public import PaperLib.Combinatorics.Digraph.Semicomplete

/-!
# Induced Subdigraph Freeness, Substitutions, and Heroes in Digraph Classes

This module develops the theory of hereditary digraph classes defined by forbidden induced
subdigraphs, lexicographic digraph substitutions ($D_1 \Rightarrow D_2$ and
$\vec{C}_3(D_0, D_1, D_2)$), and **heroes** / **heroic families** (Berger et al. 2013;
Aboulker–Charbit–Naserasr 2021) on canonical `Digraph V` carriers:

1. **Induced subdigraph containment and freeness (`Digraph.IsIndContained`,
   `Digraph.IsInducedFree`)**:
   preorder laws, induced-subdigraph heredity, isomorphism invariance, and converse duality,
   cleanly separated from non-induced subgraph containment (`Digraph.ContainsCopy` /
   `Digraph.IsFree`).
2. **Standard tournament/path building blocks and substitution operations**:
   `Digraph.transitiveTournament`, `Digraph.directedPathFin`, the complete order sum
   `Digraph.completeOrderSum` ($D_1 \Rightarrow D_2$, preserving looplessness, orientation,
   tournaments, and semicompleteness, with exact dichromatic formula
   `echromaticNumber_completeOrderSum = max`), and the cyclic-triangle substitution
   `Digraph.cyclicTriangleSubst` ($\vec{C}_3(D_0, D_1, D_2)$) with canonical induced component
   embeddings and subadditive dichromatic bound.
3. **Heroes and heroic sets in digraph classes (`Digraph.IsHeroInClassWith`,
   `Digraph.IsHeroInClass`, `Digraph.IsTournamentHero`, `Digraph.IsHeroicPair`)**:
   downward closure of heroes under induced embeddings, unconditional proofs that `TT_2` is a hero
   in all oriented graphs (bound `1`) and the cyclic `3`-tournament `cycTournamentFinThree` is a
   hero in tournaments (bound `1`), and a sharp separation proof that `cycTournamentFinThree` is
   **not** a hero in the class of all finite loopless digraphs (witnessed by bidirected complete
   graphs `(⊤ : SimpleGraph (Fin n)).toDigraph`).

## Main declarations

- `Digraph.IsIndContained`, `Digraph.IsInducedFree`, `Digraph.IsInducedFree.induce`,
  `Digraph.IsInducedFree.mono_left`, `Digraph.Iso.isInducedFree_iff_left`,
  `Digraph.Iso.isInducedFree_iff_right`, `Digraph.isInducedFree_reverse_iff`
- `Digraph.transitiveTournament`, `Digraph.directedPathFin`, `Digraph.completeOrderSum`,
  `Digraph.acyclicColorable_completeOrderSum_iff`, `Digraph.echromaticNumber_completeOrderSum`,
  `Digraph.cyclicTriangleSubst`, `Digraph.acyclicColorable_cyclicTriangleSubst`
- `Digraph.IsHeroInClassWith`, `Digraph.IsHeroInClass`, `Digraph.IsTournamentHero`,
  `Digraph.IsHeroicPair`, `Digraph.IsHeroInClass.of_embedding`
- `Digraph.isHeroInClassWith_isOriented_singleArc`,
  `Digraph.isTournamentHero_cycTournamentFinThree`,
  `Digraph.not_isHeroInClass_isLoopless_cycTournamentFinThree`
-/

@[expose] public section

open Function Relation

namespace Digraph
section InducedFreeness
variable {U V W : Type*}

/-- `H` is contained in `D` as an induced subdigraph if there exists a `Digraph.Embedding H D`. -/
def IsIndContained (H : Digraph W) (D : Digraph V) : Prop :=
  Nonempty (H.Embedding D)

lemma isIndContained_def (H : Digraph W) (D : Digraph V) :
    H.IsIndContained D = Nonempty (H.Embedding D) := rfl

@[simp, grind =]
theorem isIndContained_iff {H : Digraph W} {D : Digraph V} :
    H.IsIndContained D ↔ Nonempty (H.Embedding D) := .rfl

/-- Induced subdigraph containment is reflexive. -/
theorem IsIndContained.refl (D : Digraph V) : D.IsIndContained D :=
  ⟨RelEmbedding.refl D.Adj⟩

/-- Induced subdigraph containment is transitive. -/
theorem IsIndContained.trans {F : Digraph U} {H : Digraph W} {D : Digraph V}
    (hFH : F.IsIndContained H) (hHD : H.IsIndContained D) : F.IsIndContained D :=
  let ⟨e₁⟩ := hFH; let ⟨e₂⟩ := hHD; ⟨e₁.trans e₂⟩

/-- Canonical induced embedding of `D.induce S` into `D`. -/
def induceEmbedding (D : Digraph V) (S : Set V) : (D.induce S).Embedding D :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩, by intro a b; exact induce_adj.symm⟩

@[simp]
theorem induceEmbedding_apply (D : Digraph V) (S : Set V) (x : S) :
    D.induceEmbedding S x = x.val := rfl

/-- A digraph `D` is **induced-`H`-free** (`D ∈ Forb_ind(H)`) if no induced subdigraph of `D` is
isomorphic to `H`, i.e., `H.Embedding D` is empty. -/
def IsInducedFree (D : Digraph V) (H : Digraph W) : Prop :=
  ¬ H.IsIndContained D

lemma isInducedFree_def (D : Digraph V) (H : Digraph W) :
    D.IsInducedFree H = ¬ H.IsIndContained D := rfl

@[simp, grind =]
theorem isInducedFree_iff {D : Digraph V} {H : Digraph W} :
    D.IsInducedFree H ↔ IsEmpty (H.Embedding D) := by
  rw [isInducedFree_def, isIndContained_iff, not_nonempty_iff]

/-- Induced-`H`-freeness is hereditary under taking induced subdigraphs. -/
theorem IsInducedFree.induce {D : Digraph V} {H : Digraph W} (h : D.IsInducedFree H) (S : Set V) :
    (D.induce S).IsInducedFree H :=
  fun ⟨e⟩ ↦ h ⟨e.trans (D.induceEmbedding S)⟩

/-- If `H₁` embeds as an induced subdigraph into `H₂`, every induced-`H₁`-free digraph is also
induced-`H₂`-free. -/
theorem IsInducedFree.mono_left {D : Digraph V} {H₁ : Digraph U} {H₂ : Digraph W}
    (hsub : H₁.IsIndContained H₂) (hfree : D.IsInducedFree H₁) : D.IsInducedFree H₂ :=
  fun hH₂ ↦ hfree (hsub.trans hH₂)

/-- Digraph isomorphisms preserve induced-`H`-freeness in the host digraph. -/
theorem Iso.isInducedFree_iff_left {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    (H : Digraph W) : D₁.IsInducedFree H ↔ D₂.IsInducedFree H :=
  ⟨fun h ⟨e⟩ ↦ h ⟨e.trans φ.symm.toRelEmbedding⟩,
    fun h ⟨e⟩ ↦ h ⟨e.trans φ.toRelEmbedding⟩⟩

/-- Digraph isomorphisms preserve induced-`H`-freeness in the forbidden pattern `H`. -/
theorem Iso.isInducedFree_iff_right (D : Digraph V) {H₁ : Digraph U} {H₂ : Digraph W}
    (φ : H₁.Iso H₂) : D.IsInducedFree H₁ ↔ D.IsInducedFree H₂ :=
  ⟨fun h ⟨e⟩ ↦ h ⟨φ.toRelEmbedding.trans e⟩,
    fun h ⟨e⟩ ↦ h ⟨φ.symm.toRelEmbedding.trans e⟩⟩

/-- Converse duality for induced subdigraph freeness. -/
theorem isInducedFree_reverse_iff {D : Digraph V} {H : Digraph W} :
    D.reverse.IsInducedFree H.reverse ↔ D.IsInducedFree H := by
  simp only [isInducedFree_def, isIndContained_iff, not_iff_not]
  exact ⟨fun ⟨e⟩ ↦ ⟨⟨e.toEmbedding, fun {a b} ↦ e.map_rel_iff (a := b) (b := a)⟩⟩,
    fun ⟨e⟩ ↦ ⟨⟨e.toEmbedding, fun {a b} ↦ e.map_rel_iff (a := b) (b := a)⟩⟩⟩

end InducedFreeness

section BuildingBlocksAndSubstitutions
variable {V₀ V₁ V₂ : Type*}

/-- The canonical **transitive tournament** `TT_n` on `Fin n` with arcs `i → j` iff `i < j`. -/
def transitiveTournament (n : ℕ) : Digraph (Fin n) :=
  ofLinearOrder (inferInstance : LinearOrder (Fin n))

lemma transitiveTournament_def (n : ℕ) :
    transitiveTournament n = ofLinearOrder (inferInstance : LinearOrder (Fin n)) := rfl

@[simp, grind =]
theorem transitiveTournament_adj {n : ℕ} (i j : Fin n) :
    (transitiveTournament n).Adj i j ↔ i < j := .rfl

theorem isTournament_transitiveTournament (n : ℕ) : (transitiveTournament n).IsTournament :=
  isTournament_ofLinearOrder _

theorem isAcyclic_transitiveTournament (n : ℕ) : (transitiveTournament n).IsAcyclic :=
  (isTournament_transitiveTournament n).isTrans_iff_isAcyclic.mp (isTrans_ofLinearOrder _)

/-- The canonical **directed path** `P_n` on `Fin n` with arcs `i → j` iff `i.val + 1 = j.val`. -/
def directedPathFin (n : ℕ) : Digraph (Fin n) where
  Adj i j := i.val + 1 = j.val

lemma directedPathFin_def (n : ℕ) : directedPathFin n = ⟨fun i j ↦ i.val + 1 = j.val⟩ := rfl

@[simp, grind =]
theorem directedPathFin_adj {n : ℕ} (i j : Fin n) :
    (directedPathFin n).Adj i j ↔ i.val + 1 = j.val := .rfl

theorem isOriented_directedPathFin (n : ℕ) : (directedPathFin n).IsOriented := by
  intro i j hij hji
  simp only [directedPathFin_adj] at hij hji
  omega

theorem isAcyclic_directedPathFin (n : ℕ) : (directedPathFin n).IsAcyclic :=
  (isAcyclic_transitiveTournament n).anti fun i j hij ↦
    Fin.lt_def.mpr (by simp only [directedPathFin_adj] at hij; omega)

/-- The **complete order sum** (dominating join) `D₁ ⇒ D₂` on `V₁ ⊕ V₂`, keeping the arcs of `D₁`
on `V₁`, the arcs of `D₂` on `V₂`, and adding every forward arc `.inl u → .inr v` with zero
backward arcs `.inr v → .inl u`. -/
def completeOrderSum (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ ⊕ V₂) where
  Adj x y :=
    match x, y with
    | .inl u, .inl u' => D₁.Adj u u'
    | .inr v, .inr v' => D₂.Adj v v'
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False

lemma completeOrderSum_def (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    D₁.completeOrderSum D₂ =
      ⟨fun x y ↦ match x, y with
        | .inl u, .inl u' => D₁.Adj u u'
        | .inr v, .inr v' => D₂.Adj v v'
        | .inl _, .inr _ => True
        | .inr _, .inl _ => False⟩ := rfl

@[simp]
theorem completeOrderSum_adj_inl_inl (D₁ : Digraph V₁) (D₂ : Digraph V₂) (u u' : V₁) :
    (D₁.completeOrderSum D₂).Adj (.inl u) (.inl u') ↔ D₁.Adj u u' := .rfl

@[simp]
theorem completeOrderSum_adj_inr_inr (D₁ : Digraph V₁) (D₂ : Digraph V₂) (v v' : V₂) :
    (D₁.completeOrderSum D₂).Adj (.inr v) (.inr v') ↔ D₂.Adj v v' := .rfl

@[simp]
theorem completeOrderSum_adj_inl_inr (D₁ : Digraph V₁) (D₂ : Digraph V₂) (u : V₁) (v : V₂) :
    (D₁.completeOrderSum D₂).Adj (.inl u) (.inr v) := trivial

@[simp]
theorem completeOrderSum_adj_inr_inl (D₁ : Digraph V₁) (D₂ : Digraph V₂) (v : V₂) (u : V₁) :
    ¬ (D₁.completeOrderSum D₂).Adj (.inr v) (.inl u) := id

/-- Canonical induced embedding of `D₁` into `D₁.completeOrderSum D₂`. -/
def completeOrderSumEmbeddingLeft (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    D₁.Embedding (D₁.completeOrderSum D₂) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, .rfl⟩

/-- Canonical induced embedding of `D₂` into `D₁.completeOrderSum D₂`. -/
def completeOrderSumEmbeddingRight (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    D₂.Embedding (D₁.completeOrderSum D₂) :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, .rfl⟩

@[simp]
theorem isLoopless_completeOrderSum_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    (D₁.completeOrderSum D₂).IsLoopless ↔ D₁.IsLoopless ∧ D₂.IsLoopless :=
  ⟨fun h ↦ ⟨fun u hu ↦ h (.inl u) hu, fun v hv ↦ h (.inr v) hv⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ match x with | .inl u => h₁ u hx | .inr v => h₂ v hx⟩

@[simp]
theorem isOriented_completeOrderSum_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    (D₁.completeOrderSum D₂).IsOriented ↔ D₁.IsOriented ∧ D₂.IsOriented := by
  refine ⟨fun h ↦ ⟨fun u u' hu hu' ↦ h (u := .inl u) (v := .inl u') hu hu',
      fun v v' hv hv' ↦ h (u := .inr v) (v := .inr v') hv hv'⟩,
    fun ⟨h₁, h₂⟩ x y hxy hyx ↦ ?_⟩
  cases x <;> cases y
  · exact h₁ hxy hyx
  · exact hyx
  · exact hxy
  · exact h₂ hxy hyx

@[simp]
theorem isTournament_completeOrderSum_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    (D₁.completeOrderSum D₂).IsTournament ↔ D₁.IsTournament ∧ D₂.IsTournament := by
  simp only [isTournament_iff_isLoopless_and_forall_ne, isLoopless_completeOrderSum_iff]
  refine ⟨fun ⟨⟨hl₁, hl₂⟩, h⟩ ↦ ⟨⟨hl₁, fun u u' hne ↦ h (Sum.inl_injective.ne hne)⟩,
      ⟨hl₂, fun v v' hne ↦ h (Sum.inr_injective.ne hne)⟩⟩,
    fun ⟨⟨hl₁, h₁⟩, ⟨hl₂, h₂⟩⟩ ↦ ⟨⟨hl₁, hl₂⟩, fun x y hne ↦ ?_⟩⟩
  cases x <;> cases y
  · exact h₁ fun h ↦ hne (congrArg Sum.inl h)
  · simp
  · simp
  · exact h₂ fun h ↦ hne (congrArg Sum.inr h)

/-- Because no arc points from `V₂` back to `V₁`, `D₁.completeOrderSum D₂` is acyclic if and only
if both `D₁` and `D₂` are acyclic. -/
@[simp]
theorem isAcyclic_completeOrderSum_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    (D₁.completeOrderSum D₂).IsAcyclic ↔ D₁.IsAcyclic ∧ D₂.IsAcyclic := by
  refine ⟨fun h ↦
    ⟨Hom.isAcyclic_of_codomain (⟨Sum.inl, fun hadj ↦ hadj⟩ : D₁.Hom (D₁.completeOrderSum D₂)) h,
     Hom.isAcyclic_of_codomain (⟨Sum.inr, fun hadj ↦ hadj⟩ : D₂.Hom (D₁.completeOrderSum D₂)) h⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ ?_⟩
  cases x with
  | inl u =>
    have hstay : ∀ {a b : V₁ ⊕ V₂}, TransGen (D₁.completeOrderSum D₂).Adj a b →
        ∀ u' : V₁, b = .inl u' → ∃ u₀ : V₁, a = .inl u₀ ∧ TransGen D₁.Adj u₀ u' := by
      intro a b ht
      induction ht with
      | @single y hadj =>
        intro u' hy
        subst hy
        cases a with
        | inl u₀ => exact ⟨u₀, rfl, .single hadj⟩
        | inr v₀ => exact False.elim hadj
      | @tail y z _ hyz ih =>
        intro u' hz
        subst hz
        cases y with
        | inl y₀ =>
          obtain ⟨u₀, ha, htr⟩ := ih y₀ rfl
          exact ⟨u₀, ha, .tail htr hyz⟩
        | inr v₀ => exact False.elim hyz
    obtain ⟨u₀, hu₀, htr⟩ := hstay hx u rfl
    cases hu₀
    exact h₁ u htr
  | inr v =>
    have hstay : ∀ {a b : V₁ ⊕ V₂}, TransGen (D₁.completeOrderSum D₂).Adj a b →
        ∀ v₀ : V₂, a = .inr v₀ → ∃ v' : V₂, b = .inr v' ∧ TransGen D₂.Adj v₀ v' := by
      intro a b ht
      induction ht with
      | @single y hadj =>
        intro v₀ ha
        subst ha
        cases y with
        | inl u' => exact False.elim hadj
        | inr v' => exact ⟨v', rfl, .single hadj⟩
      | @tail y z _ hyz ih =>
        intro v₀ ha
        obtain ⟨v₁, hy, htr⟩ := ih v₀ ha
        subst hy
        cases z with
        | inl u' => exact False.elim hyz
        | inr v' => exact ⟨v', rfl, .tail htr hyz⟩
    obtain ⟨v', hv', htr⟩ := hstay hx v rfl
    cases hv'
    exact h₂ v htr

/-- `D₁.completeOrderSum D₂` is `n`-acyclically colorable if and only if both `D₁` and `D₂` are
`n`-acyclically colorable (reusing the exact same `n` colors across `V₁` and `V₂`!). -/
@[simp]
theorem acyclicColorable_completeOrderSum_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} {n : ℕ} :
    (D₁.completeOrderSum D₂).AcyclicColorable n ↔
      D₁.AcyclicColorable n ∧ D₂.AcyclicColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦
    ⟨⟨c ∘ Sum.inl, fun i ↦ by
        let φ : (D₁.induce ((c ∘ Sum.inl) ⁻¹' {i})).Hom
            ((D₁.completeOrderSum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inl x.val, x.property⟩,
            fun {a b} hadj ↦ by simp only [induce_adj] at hadj ⊢; exact hadj⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩,
      ⟨c ∘ Sum.inr, fun i ↦ by
        let φ : (D₂.induce ((c ∘ Sum.inr) ⁻¹' {i})).Hom
            ((D₁.completeOrderSum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inr x.val, x.property⟩,
            fun {a b} hadj ↦ by simp only [induce_adj] at hadj ⊢; exact hadj⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩⟩,
    fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨Sum.elim c₁ c₂, fun i ↦ ?_⟩⟩
  let φ : ((D₁.completeOrderSum D₂).induce (Sum.elim c₁ c₂ ⁻¹' {i})).Hom
      ((D₁.induce (c₁ ⁻¹' {i})).completeOrderSum (D₂.induce (c₂ ⁻¹' {i}))) :=
    ⟨fun x ↦ match x with
      | ⟨.inl u, hu⟩ => .inl ⟨u, hu⟩
      | ⟨.inr v, hv⟩ => .inr ⟨v, hv⟩,
      fun {x y} hadj ↦ by
        rcases x with ⟨u | v, hx⟩ <;> rcases y with ⟨u' | v', hy⟩
        · simp only [induce_adj, completeOrderSum_adj_inl_inl] at hadj ⊢; exact hadj
        · exact trivial
        · exact induce_adj.mp hadj
        · simp only [induce_adj, completeOrderSum_adj_inr_inr] at hadj ⊢; exact hadj⟩
  exact φ.isAcyclic_of_codomain (isAcyclic_completeOrderSum_iff.mpr ⟨hc₁ i, hc₂ i⟩)

/-- Exact dichromatic number of a complete order sum:
`echromaticNumber (D₁ ⇒ D₂) = max D₁.echromaticNumber D₂.echromaticNumber`. -/
@[simp]
theorem echromaticNumber_completeOrderSum (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (D₁.completeOrderSum D₂).echromaticNumber = max D₁.echromaticNumber D₂.echromaticNumber := by
  apply le_antisymm
  · by_cases htop : max D₁.echromaticNumber D₂.echromaticNumber = ⊤
    · exact htop ▸ le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn, echromaticNumber_le_iff_acyclicColorable, acyclicColorable_completeOrderSum_iff]
      have h1 : D₁.echromaticNumber ≤ n := hn ▸ le_max_left _ _
      have h2 : D₂.echromaticNumber ≤ n := hn ▸ le_max_right _ _
      exact ⟨echromaticNumber_le_iff_acyclicColorable.mp h1,
        echromaticNumber_le_iff_acyclicColorable.mp h2⟩
  · refine max_le ?_ ?_ <;>
      refine le_echromaticNumber_iff_acyclicColorable.mpr fun n hn ↦
        echromaticNumber_le_iff_acyclicColorable.mpr ?_
    · exact (acyclicColorable_completeOrderSum_iff.mp hn).1
    · exact (acyclicColorable_completeOrderSum_iff.mp hn).2

/-- The **cyclic-triangle substitution** $\vec{C}_3(D_0, D_1, D_2)$ on `V₀ ⊕ V₁ ⊕ V₂`, placing
`D₀`, `D₁`, `D₂` at the three vertices of the directed `3`-cycle `0 → 1 → 2 → 0` with complete
forward domination `V₀ ⇒ V₁`, `V₁ ⇒ V₂`, and `V₂ ⇒ V₀`. -/
def cyclicTriangleSubst (D₀ : Digraph V₀) (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    Digraph (V₀ ⊕ V₁ ⊕ V₂) where
  Adj x y :=
    match x, y with
    | .inl u, .inl u' => D₀.Adj u u'
    | .inr (.inl v), .inr (.inl v') => D₁.Adj v v'
    | .inr (.inr w), .inr (.inr w') => D₂.Adj w w'
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | _, _ => False

lemma cyclicTriangleSubst_def (D₀ : Digraph V₀) (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    cyclicTriangleSubst D₀ D₁ D₂ =
      ⟨fun x y ↦ match x, y with
        | .inl u, .inl u' => D₀.Adj u u'
        | .inr (.inl v), .inr (.inl v') => D₁.Adj v v'
        | .inr (.inr w), .inr (.inr w') => D₂.Adj w w'
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inl _ => True
        | _, _ => False⟩ := rfl

@[simp]
theorem isOriented_cyclicTriangleSubst_iff {D₀ : Digraph V₀} {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    (cyclicTriangleSubst D₀ D₁ D₂).IsOriented ↔
      D₀.IsOriented ∧ D₁.IsOriented ∧ D₂.IsOriented := by
  refine ⟨fun h ↦
    ⟨fun u u' h1 h2 ↦ h (u := .inl u) (v := .inl u') h1 h2,
     fun v v' h1 h2 ↦ h (u := .inr (.inl v)) (v := .inr (.inl v')) h1 h2,
     fun w w' h1 h2 ↦ h (u := .inr (.inr w)) (v := .inr (.inr w')) h1 h2⟩,
    fun ⟨h₀, h₁, h₂⟩ x y hxy hyx ↦ ?_⟩
  rcases x with u | v | w <;> rcases y with u' | v' | w'
  · exact h₀ hxy hyx
  · exact hyx
  · exact hxy
  · exact hxy
  · exact h₁ hxy hyx
  · exact hyx
  · exact hyx
  · exact hxy
  · exact h₂ hxy hyx

@[simp]
theorem isTournament_cyclicTriangleSubst_iff {D₀ : Digraph V₀} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} :
    (cyclicTriangleSubst D₀ D₁ D₂).IsTournament ↔
      D₀.IsTournament ∧ D₁.IsTournament ∧ D₂.IsTournament := by
  simp only [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun ⟨hl, h⟩ ↦
    ⟨⟨fun u hu ↦ hl (.inl u) hu, fun u u' hne ↦ h (Sum.inl_injective.ne hne)⟩,
     ⟨fun v hv ↦ hl (.inr (.inl v)) hv,
       fun v v' hne ↦ h (Sum.inr_injective.ne (Sum.inl_injective.ne hne))⟩,
     ⟨fun w hw ↦ hl (.inr (.inr w)) hw,
       fun w w' hne ↦ h (Sum.inr_injective.ne (Sum.inr_injective.ne hne))⟩⟩,
    fun ⟨⟨hl₀, h₀⟩, ⟨hl₁, h₁⟩, ⟨hl₂, h₂⟩⟩ ↦ ⟨fun x hx ↦ ?_, fun x y hne ↦ ?_⟩⟩
  · rcases x with u | v | w
    · exact hl₀ u hx
    · exact hl₁ v hx
    · exact hl₂ w hx
  · rcases x with u | v | w <;> rcases y with u' | v' | w'
    · exact h₀ fun h ↦ hne (congrArg Sum.inl h)
    · simp [cyclicTriangleSubst]
    · simp [cyclicTriangleSubst]
    · simp [cyclicTriangleSubst]
    · exact h₁ fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h)
    · simp [cyclicTriangleSubst]
    · simp [cyclicTriangleSubst]
    · simp [cyclicTriangleSubst]
    · exact h₂ fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)

/-- Subadditive dichromatic bound for $\vec{C}_3(D_0, D_1, D_2)$: if `D₀` is `c₀`-colorable and
`D₁`, `D₂` are `c₁₂`-colorable (sharing a common second palette since `V₁ ∪ V₂` induces
`D₁ ⇒ D₂`!), then `cyclicTriangleSubst D₀ D₁ D₂` is `(c₀ + c₁₂)`-acyclically colorable! -/
theorem acyclicColorable_cyclicTriangleSubst {D₀ : Digraph V₀} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {c₀ c₁₂ : ℕ} (h₀ : D₀.AcyclicColorable c₀) (h₁ : D₁.AcyclicColorable c₁₂)
    (h₂ : D₂.AcyclicColorable c₁₂) :
    (cyclicTriangleSubst D₀ D₁ D₂).AcyclicColorable (c₀ + c₁₂) := by
  let A : Set (V₀ ⊕ V₁ ⊕ V₂) := Set.range Sum.inl
  let B : Set (V₀ ⊕ V₁ ⊕ V₂) := Set.range Sum.inr
  have hcov : ∀ x : V₀ ⊕ V₁ ⊕ V₂, x ∈ A ∨ x ∈ B := fun
    | .inl u => .inl ⟨u, rfl⟩
    | .inr y => .inr ⟨y, rfl⟩
  let isoA : D₀.Iso ((cyclicTriangleSubst D₀ D₁ D₂).induce A) :=
    ⟨⟨fun u ↦ ⟨.inl u, u, rfl⟩, fun x ↦ x.property.choose,
      fun u ↦ Sum.inl_injective (Exists.choose_spec (⟨u, rfl⟩ : ∃ u', Sum.inl u' = .inl u)),
      fun x ↦ Subtype.ext x.property.choose_spec⟩,
      fun {u u'} ↦ by simp [induce_adj, cyclicTriangleSubst]⟩
  let isoB : (D₁.completeOrderSum D₂).Iso ((cyclicTriangleSubst D₀ D₁ D₂).induce B) :=
    ⟨⟨fun y ↦ ⟨.inr y, y, rfl⟩, fun x ↦ x.property.choose,
      fun y ↦ Sum.inr_injective (Exists.choose_spec (⟨y, rfl⟩ : ∃ y', Sum.inr y' = .inr y)),
      fun x ↦ Subtype.ext x.property.choose_spec⟩,
      fun {p q} ↦ by cases p <;> cases q <;> simp [induce_adj, cyclicTriangleSubst]⟩
  exact acyclicColorable_of_union hcov (isoA.acyclicColorable_iff.mp h₀)
    (isoB.acyclicColorable_iff.mp (acyclicColorable_completeOrderSum_iff.mpr ⟨h₁, h₂⟩))

end BuildingBlocksAndSubstitutions

section Heroes
variable {U V W : Type*}

/-- A digraph `H` is a **hero with bound `c`** in a finite-digraph class `P` if every finite
digraph `D` in `P` that is induced-`H`-free is `c`-acyclically colorable. -/
def IsHeroInClassWith (P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop) (H : Digraph W) (c : ℕ) :
    Prop :=
  ∀ (X : Type) [Finite X] (D : Digraph X), P D → D.IsInducedFree H → D.AcyclicColorable c

lemma isHeroInClassWith_def (P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop) (H : Digraph W)
    (c : ℕ) :
    IsHeroInClassWith P H c =
      ∀ (X : Type) [Finite X] (D : Digraph X), P D → D.IsInducedFree H → D.AcyclicColorable c :=
  rfl

/-- A digraph `H` is a **hero** in a finite-digraph class `P` if there exists `c : ℕ` such that
`IsHeroInClassWith P H c` holds. -/
def IsHeroInClass (P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop) (H : Digraph W) : Prop :=
  ∃ c : ℕ, IsHeroInClassWith P H c

lemma isHeroInClass_def (P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop) (H : Digraph W) :
    IsHeroInClass P H = ∃ c : ℕ, IsHeroInClassWith P H c := rfl

@[simp, grind =]
theorem isHeroInClass_iff {P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop} {H : Digraph W} :
    IsHeroInClass P H ↔ ∃ c : ℕ, IsHeroInClassWith P H c := .rfl

/-- A digraph `H` is a **tournament hero** (simply called a **hero** in Berger et al. 2013) if the
class of induced-`H`-free finite tournaments has bounded dichromatic number. -/
def IsTournamentHero (H : Digraph W) : Prop :=
  IsHeroInClass (fun _ _ D ↦ D.IsTournament) H

lemma isTournamentHero_def (H : Digraph W) :
    H.IsTournamentHero = IsHeroInClass (fun _ _ D ↦ D.IsTournament) H := rfl

/-- A pair of digraphs `(H₁, H₂)` is **heroic** if finite loopless digraphs excluding both `H₁`
and `H₂` as induced subdigraphs have bounded dichromatic number. -/
def IsHeroicPair {W₁ W₂ : Type*} (H₁ : Digraph W₁) (H₂ : Digraph W₂) : Prop :=
  ∃ c : ℕ, ∀ (X : Type) [Finite X] (D : Digraph X),
    D.IsLoopless → D.IsInducedFree H₁ → D.IsInducedFree H₂ → D.AcyclicColorable c

lemma isHeroicPair_def {W₁ W₂ : Type*} (H₁ : Digraph W₁) (H₂ : Digraph W₂) :
    IsHeroicPair H₁ H₂ =
      ∃ c : ℕ, ∀ (X : Type) [Finite X] (D : Digraph X),
        D.IsLoopless → D.IsInducedFree H₁ → D.IsInducedFree H₂ → D.AcyclicColorable c := rfl

/-- Chromatic-number elimination for `IsHeroInClassWith` on `Type`. -/
theorem IsHeroInClassWith.chromaticNumber_le {P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop}
    {H : Digraph W} {c : ℕ} (hH : IsHeroInClassWith P H c) {X : Type} [Finite X] {D : Digraph X}
    (hD_loop : D.IsLoopless) (hP : P D) (hfree : D.IsInducedFree H) :
    D.chromaticNumber ≤ c :=
  (chromaticNumber_le_iff_acyclicColorable hD_loop).mpr (hH X D hP hfree)

/-- Heroes in any class `P` are closed under taking induced subdigraphs. -/
theorem IsHeroInClass.of_embedding {P : ∀ ⦃X : Type⦄ [Finite X], Digraph X → Prop}
    {H₁ : Digraph U} {H₂ : Digraph W} (e : H₁.Embedding H₂) (hH₂ : IsHeroInClass P H₂) :
    IsHeroInClass P H₁ :=
  let ⟨c, hc⟩ := hH₂
  ⟨c, fun X _ D hP hfree ↦ hc X D hP (hfree.mono_left ⟨e⟩)⟩

/-- Every single-arc digraph `singleArc` (`TT_2`) is a hero with bound `1` in the class of all
oriented digraphs (an oriented digraph excluding an induced arc is edgeless, hence acyclic). -/
theorem isHeroInClassWith_isOriented_singleArc :
    IsHeroInClassWith (fun _ _ D ↦ D.IsOriented) singleArc 1 := by
  intro X _ D hD hfree
  rw [acyclicColorable_one_iff]
  have hbot : D = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
    have hnvu : ¬ D.Adj v u := hD.not_adj_symm huv
    let f : Fin 2 → X := fun i ↦ if i = 0 then u else v
    have hf_inj : Injective f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
    let emb : singleArc.Embedding D :=
      ⟨⟨f, hf_inj⟩, by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [f, singleArc_adj, hD.isLoopless.not_adj_self, huv, hnvu]⟩
    exact hfree ⟨emb⟩
  exact hbot ▸ isAcyclic_bot

/-- The cyclic `3`-tournament `cycTournamentFinThree` is a tournament hero with optimal bound `1`
(every induced-`C_3`-free tournament is transitive, hence `1`-acyclically colorable). -/
theorem isTournamentHero_cycTournamentFinThree : cycTournamentFinThree.IsTournamentHero := by
  refine ⟨1, fun X _ D hT hfree ↦ acyclicColorable_one_iff.mpr ?_⟩
  rw [hT.isAcyclic_iff_not_exists_isCyclicTriangle]
  rintro ⟨C, u, v, w, huv_ne, hvw_ne, huw_ne, -, huv, hvw, hwu⟩
  have hnvu : ¬ D.Adj v u := hT.isOriented.not_adj_symm huv
  have hnwv : ¬ D.Adj w v := hT.isOriented.not_adj_symm hvw
  have hnuw : ¬ D.Adj u w := hT.isOriented.not_adj_symm hwu
  let f : Fin 3 → X := fun
    | 0 => u
    | 1 => v
    | 2 => w
  have hf_inj : Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm huw_ne, Ne.symm hvw_ne, Ne.symm huv_ne]
  let emb : cycTournamentFinThree.Embedding D :=
    ⟨⟨f, hf_inj⟩, by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, cycTournamentFinThree_adj, hT.isLoopless.not_adj_self, huv, hvw, hwu, hnvu, hnwv,
          hnuw]⟩
  exact hfree ⟨emb⟩

/-- **Sharpness witness**: `cycTournamentFinThree` is **not** a hero in the class of all finite
loopless digraphs, because every bidirected complete graph `(⊤ : SimpleGraph (Fin n)).toDigraph` is
loopless, symmetric (hence excludes the asymmetric `cycTournamentFinThree` as an induced
subdigraph), and has dichromatic number `n`. -/
theorem not_isHeroInClass_isLoopless_cycTournamentFinThree :
    ¬ IsHeroInClass (fun _ _ D ↦ D.IsLoopless) cycTournamentFinThree := by
  rintro ⟨c, hc⟩
  let D : Digraph (Fin (c + 1)) := (⊤ : SimpleGraph (Fin (c + 1))).toDigraph
  have hloop : D.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  have hfree : D.IsInducedFree cycTournamentFinThree := by
    rintro ⟨e⟩
    have h01 : cycTournamentFinThree.Adj 0 1 := by simp [cycTournamentFinThree_adj]
    have h10 : ¬ cycTournamentFinThree.Adj 1 0 := by simp [cycTournamentFinThree_adj]
    have hadj01 : D.Adj (e 0) (e 1) := e.map_rel_iff.mpr h01
    have hadj10 : D.Adj (e 1) (e 0) := (SimpleGraph.isSymmetric_toDigraph _) hadj01
    exact h10 (e.map_rel_iff.mp hadj10)
  have hcol : D.AcyclicColorable c := hc (Fin (c + 1)) D hloop hfree
  rw [SimpleGraph.acyclicColorable_toDigraph_iff] at hcol
  have hle := hcol.chromaticNumber_le
  have hchi : (⊤ : SimpleGraph (Fin (c + 1))).chromaticNumber = c + 1 := by simp
  rw [hchi] at hle
  norm_cast at hle
  omega

end Heroes
end Digraph
