module

public import Mathlib.Basic.Rel
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Relational Kripke Semantics, Bounded Morphisms, and Classical Modal Logic

This module develops classical relational Kripke semantics directly on Mathlib's canonical
binary-relation carrier `SetRel` and directed-graph carrier `Digraph` over an arbitrary
propositional-variable type $K$:
- The order isomorphism `Digraph.equivSetRel` between directed graphs (`Digraph`) and homogeneous
  binary relations (`SetRel`), together with successor sets (`SetRel.succ`), disjoint unions of
  accessibility relations (`SetRel.disjUnion`) and atomic valuations (`SetRel.disjUnionVal`), and
  bounded morphisms / $p$-morphisms (`SetRel.IsBoundedMorphism`, `Digraph.IsBoundedMorphism`).
- Syntax and Tarskian satisfaction semantics of classical unimodal propositional logic
  $\mathcal{L}_{\sim,\Box,\Diamond}$ (`ModalFormula`, `ModalFormula.truthSet`,
  `ModalFormula.Satisfies`), modal equivalence (`ModalFormula.ModalEquiv`), bounded-morphism
  invariance, disjoint-union invariance, and bridges to `Digraph`.

## Main declarations

- `Digraph.toSetRel`, `Digraph.ofSetRel`, `Digraph.equivSetRel`: canonical order isomorphism
  between `Digraph W` and `SetRel W W`.
- `SetRel.succ`, `SetRel.disjUnion`, `SetRel.disjUnionVal`, `SetRel.IsBoundedMorphism`,
  `Digraph.IsBoundedMorphism`: successor sets, disjoint unions of frames and valuations, and
  bounded morphisms ($p$-morphisms).
- `ModalFormula`, `ModalFormula.conjList`, `ModalFormula.disjList`, `ModalFormula.modalDepth`,
  `ModalFormula.truthSet`, `ModalFormula.Satisfies`, `Digraph.Satisfies`,
  `ModalFormula.ModalEquiv`: classical modal formulas $\mathcal{L}_{\sim,\Box,\Diamond}$, finite
  list conjunctions and disjunctions, modal depth, truth sets, Tarskian satisfaction, and modal
  equivalence.
- `SetRel.IsBoundedMorphism.satisfies_iff`, `SetRel.IsBoundedMorphism.preimage_truthSet`,
  `Digraph.IsBoundedMorphism.satisfies_iff`, `SetRel.IsBoundedMorphism.modalEquiv`: modal
  satisfaction invariance and modal equivalence along bounded morphisms.

## References

* Blackburn, de Rijke, Venema (2001), Modal Logic (Cambridge University Press) — standard
  reference for Kripke semantics, bounded morphisms (p-morphisms), disjoint unions, and modal
  invariance, currently missing from module docstring and annotations JSONL.
* Chagrov, Zakharyaschev (1997), Modal Logic (Oxford University Press) — classical reference for
  unimodal syntax and relational semantics, currently missing from module docstring and
  annotations JSONL.
* Martha N. Kamkuemah, J. W. Sanders, *NFT formalised*, arXiv:2310.14600 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section DigraphSetRelBridge

/- Explicit universe variable `w` keeps world carriers `W : Type w` universe-polymorphic. -/
universe w

namespace Digraph

/-- Homogeneous binary relation `SetRel W W` of directed edges of a directed graph `G : Digraph W`.
-/
def toSetRel {W : Type w} (G : Digraph W) : SetRel W W := {p : W × W | G.Adj p.1 p.2}

/-- Definitional expansion of `Digraph.toSetRel`. -/
lemma toSetRel_def {W : Type w} (G : Digraph W) : G.toSetRel = {p : W × W | G.Adj p.1 p.2} := rfl

/-- A pair `(w, v)` belongs to `G.toSetRel` if and only if `G.Adj w v`. -/
@[simp, grind =]
theorem mem_toSetRel_iff {W : Type w} {G : Digraph W} {w v : W} :
    (w, v) ∈ G.toSetRel ↔ G.Adj w v := Iff.rfl

/-- Directed graph `Digraph W` induced by a homogeneous binary relation `R : SetRel W W`. -/
def ofSetRel {W : Type w} (R : SetRel W W) : Digraph W where
  Adj w v := (w, v) ∈ R

/-- Definitional expansion of `Digraph.ofSetRel`. -/
lemma ofSetRel_def {W : Type w} (R : SetRel W W) : ofSetRel R = ⟨fun w v ↦ (w, v) ∈ R⟩ := rfl

/-- Two vertices `w` and `v` are adjacent in `Digraph.ofSetRel R` iff `(w, v) ∈ R`. -/
@[simp, grind =]
theorem ofSetRel_adj {W : Type w} (R : SetRel W W) (w v : W) :
    (ofSetRel R).Adj w v ↔ (w, v) ∈ R := Iff.rfl

/-- Recovering a directed graph from `G.toSetRel` via `Digraph.ofSetRel` yields $G$. -/
@[simp, grind =]
theorem ofSetRel_toSetRel {W : Type w} (G : Digraph W) : ofSetRel G.toSetRel = G := rfl

/-- Converting `Digraph.ofSetRel R` to `SetRel W W` via `Digraph.toSetRel` yields $R$. -/
@[simp, grind =]
theorem toSetRel_ofSetRel {W : Type w} (R : SetRel W W) : (ofSetRel R).toSetRel = R := rfl

/-- The edge relation of the empty directed graph `⊥ : Digraph W` is empty. -/
@[simp]
theorem toSetRel_bot (W : Type w) : (⊥ : Digraph W).toSetRel = ∅ := rfl

/-- The edge relation of the complete directed graph `⊤ : Digraph W` is `Set.univ`. -/
@[simp]
theorem toSetRel_top (W : Type w) : (⊤ : Digraph W).toSetRel = Set.univ := rfl

/-- `Digraph.toSetRel` sends binary suprema `⊔` of directed graphs to set unions `∪`. -/
@[simp]
theorem toSetRel_sup {W : Type w} (G₁ G₂ : Digraph W) :
    (G₁ ⊔ G₂).toSetRel = G₁.toSetRel ∪ G₂.toSetRel := rfl

/-- `Digraph.toSetRel` sends binary infima `⊓` of directed graphs to set intersections `∩`. -/
@[simp]
theorem toSetRel_inf {W : Type w} (G₁ G₂ : Digraph W) :
    (G₁ ⊓ G₂).toSetRel = G₁.toSetRel ∩ G₂.toSetRel := rfl

/-- Canonical order isomorphism between directed graphs `Digraph W` and homogeneous binary
relations `SetRel W W` ordered by inclusion. -/
def equivSetRel (W : Type w) : Digraph W ≃o SetRel W W where
  toFun := toSetRel
  invFun := ofSetRel
  left_inv := ofSetRel_toSetRel
  right_inv := toSetRel_ofSetRel
  map_rel_iff' := ⟨fun h w v hadj ↦ @h (w, v) hadj, fun h _ hp ↦ h hp⟩

/-- Forward action of `Digraph.equivSetRel` agrees with `Digraph.toSetRel`. -/
@[simp, grind =]
theorem equivSetRel_apply {W : Type w} (G : Digraph W) : equivSetRel W G = G.toSetRel := rfl

/-- Inverse action of `Digraph.equivSetRel` agrees with `Digraph.ofSetRel`. -/
@[simp, grind =]
theorem equivSetRel_symm_apply {W : Type w} (R : SetRel W W) :
    (equivSetRel W).symm R = ofSetRel R := rfl

end Digraph

end DigraphSetRelBridge

section RelationalKripkeMorphisms

/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂ w₃

namespace SetRel

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- The set of $R$-successors $\{v \in W \mid (w, v) \in R\}$ of a world $w$ under an accessibility
relation `R : SetRel W W`. -/
def succ (R : SetRel W W) (w : W) : Set W := {v : W | (w, v) ∈ R}

/-- Definitional expansion of `SetRel.succ`. -/
lemma succ_def (R : SetRel W W) (w : W) : R.succ w = {v : W | (w, v) ∈ R} := rfl

/-- A world $v$ belongs to `R.succ w` if and only if $(w, v) \in R$. -/
@[simp, grind =]
theorem mem_succ_iff {R : SetRel W W} {w v : W} : v ∈ R.succ w ↔ (w, v) ∈ R := Iff.rfl

/-- Every world has empty successor set under the empty relation `∅ : SetRel W W`. -/
@[simp]
theorem succ_empty (w : W) : (∅ : SetRel W W).succ w = ∅ := rfl

/-- Every world has `Set.univ` as its successor set under the universal relation on `W`. -/
@[simp]
theorem succ_univ (w : W) : succ (.univ : SetRel W W) w = Set.univ := rfl

/-- Successor sets commute with binary unions of accessibility relations. -/
theorem succ_union (R₁ R₂ : SetRel W W) (w : W) :
    (R₁ ∪ R₂).succ w = R₁.succ w ∪ R₂.succ w := rfl

/-- `SetRel.succ` is monotone in the accessibility relation with respect to set inclusion. -/
theorem succ_mono {R₁ R₂ : SetRel W W} (h : R₁ ⊆ R₂) (w : W) : R₁.succ w ⊆ R₂.succ w :=
  fun _ hv ↦ h hv

/-- `R.succ w` coincides with the relational image `R.image {w}` of the singleton `{w}`. -/
theorem succ_eq_image_singleton (R : SetRel W W) (w : W) : R.succ w = R.image {w} := by
  ext v
  simp [SetRel.mem_image]

/-- Disjoint union $R_1 \sqcup R_2$ of two accessibility relations on the sum carrier
$W_1 \oplus W_2$. -/
def disjUnion (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) : SetRel (W₁ ⊕ W₂) (W₁ ⊕ W₂) :=
  {p | match p.1, p.2 with
    | .inl x, .inl y => (x, y) ∈ R₁ | .inr x, .inr y => (x, y) ∈ R₂ | _, _ => False}

/-- Definitional expansion of `SetRel.disjUnion`. -/
lemma disjUnion_def (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) :
    R₁.disjUnion R₂ =
      {p | match p.1, p.2 with
        | .inl x, .inl y => (x, y) ∈ R₁ | .inr x, .inr y => (x, y) ∈ R₂ | _, _ => False} := rfl

/-- Two left-injected worlds are accessible in $R_1 \sqcup R_2$ iff accessible in $R_1$. -/
@[simp, grind =]
theorem inl_inl_mem_disjUnion {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {w v : W₁} :
    (Sum.inl w, Sum.inl v) ∈ R₁.disjUnion R₂ ↔ (w, v) ∈ R₁ := Iff.rfl

/-- Two right-injected worlds are accessible in $R_1 \sqcup R_2$ iff accessible in $R_2$. -/
@[simp, grind =]
theorem inr_inr_mem_disjUnion {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {w v : W₂} :
    (Sum.inr w, Sum.inr v) ∈ R₁.disjUnion R₂ ↔ (w, v) ∈ R₂ := Iff.rfl

/-- No left-injected world accesses a right-injected world in $R_1 \sqcup R_2$. -/
@[simp]
theorem not_inl_inr_mem_disjUnion {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {w : W₁} {v : W₂} :
    (Sum.inl w, Sum.inr v) ∉ R₁.disjUnion R₂ := id

/-- No right-injected world accesses a left-injected world in $R_1 \sqcup R_2$. -/
@[simp]
theorem not_inr_inl_mem_disjUnion {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {w : W₂} {v : W₁} :
    (Sum.inr w, Sum.inl v) ∉ R₁.disjUnion R₂ := id

/-- Successors of $\mathrm{inl}(w)$ in $R_1 \sqcup R_2$ equal `Sum.inl '' R₁.succ w`. -/
@[simp]
theorem disjUnion_succ_inl (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (w : W₁) :
    (R₁.disjUnion R₂).succ (Sum.inl w) = Sum.inl '' R₁.succ w := by ext (v₁ | v₂) <;> simp

/-- Successors of $\mathrm{inr}(w)$ in $R_1 \sqcup R_2$ equal `Sum.inr '' R₂.succ w`. -/
@[simp]
theorem disjUnion_succ_inr (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (w : W₂) :
    (R₁.disjUnion R₂).succ (Sum.inr w) = Sum.inr '' R₂.succ w := by ext (v₁ | v₂) <;> simp

/-- Disjoint union $V_1 \sqcup V_2$ of two $K$-indexed atomic valuations on the sum carrier
$W_1 \oplus W_2$. -/
def disjUnionVal (V₁ : K → Set W₁) (V₂ : K → Set W₂) (k : K) : Set (W₁ ⊕ W₂) :=
  {s | match s with | .inl x => x ∈ V₁ k | .inr y => y ∈ V₂ k}

/-- Definitional expansion of `SetRel.disjUnionVal`. -/
lemma disjUnionVal_def (V₁ : K → Set W₁) (V₂ : K → Set W₂) (k : K) :
    disjUnionVal V₁ V₂ k = {s | match s with | .inl x => x ∈ V₁ k | .inr y => y ∈ V₂ k} := rfl

/-- A left-injected world satisfies atom $k$ in $V_1 \sqcup V_2$ iff it satisfies $k$ in $V_1$. -/
@[simp, grind =]
theorem inl_mem_disjUnionVal {V₁ : K → Set W₁} {V₂ : K → Set W₂} {k : K} {w : W₁} :
    Sum.inl w ∈ disjUnionVal V₁ V₂ k ↔ w ∈ V₁ k := Iff.rfl

/-- A right-injected world satisfies atom $k$ in $V_1 \sqcup V_2$ iff it satisfies $k$ in $V_2$. -/
@[simp, grind =]
theorem inr_mem_disjUnionVal {V₁ : K → Set W₁} {V₂ : K → Set W₂} {k : K} {w : W₂} :
    Sum.inr w ∈ disjUnionVal V₁ V₂ k ↔ w ∈ V₂ k := Iff.rfl

/-- A map $f : W_1 \to W_2$ is a *bounded morphism* ($p$-morphism) from $(W_1, R_1, V_1)$ to
$(W_2, R_2, V_2)$ if it preserves and reflects atomic valuations, preserves accessibility (forth),
and lifts accessibility steps from $f(w)$ in $R_2$ back to $w$ in $R_1$ (back). -/
def IsBoundedMorphism (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (f : W₁ → W₂) : Prop :=
  (∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
    (∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
    (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u)

/-- Definitional expansion of `SetRel.IsBoundedMorphism`. -/
lemma isBoundedMorphism_def (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (f : W₁ → W₂) :
    R₁.IsBoundedMorphism V₁ R₂ V₂ f =
      ((∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
        (∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
        (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u)) :=
  rfl

/-- Unfolding characterization of `SetRel.IsBoundedMorphism`. -/
@[simp, grind =]
theorem isBoundedMorphism_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} :
    R₁.IsBoundedMorphism V₁ R₂ V₂ f ↔
      (∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
        (∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
        (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u) :=
  Iff.rfl

/-- A bounded morphism preserves and reflects atomic valuations at every variable and world. -/
lemma IsBoundedMorphism.val_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (k : K) (w : W₁) :
    w ∈ V₁ k ↔ f w ∈ V₂ k := hf.1 k w

/-- Forth condition for a bounded morphism: accessibility in $R_1$ maps to accessibility in $R_2$.
-/
lemma IsBoundedMorphism.forth {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) {w v : W₁}
    (h : (w, v) ∈ R₁) : (f w, f v) ∈ R₂ := hf.2.1 w v h

/-- Back condition for a bounded morphism: every $R_2$-successor of $f(w)$ lifts to an
$R_1$-successor of $w$. -/
lemma IsBoundedMorphism.back {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) {w : W₁} {u : W₂}
    (h : (f w, u) ∈ R₂) : ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u := hf.2.2 w u h

/-- The identity map on $W$ is a bounded morphism from any $(W, R, V)$ to itself. -/
theorem isBoundedMorphism_id (R : SetRel W W) (V : K → Set W) :
    R.IsBoundedMorphism V R V id :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ h ↦ h, fun _ u h ↦ ⟨u, h, rfl⟩⟩

/-- Bounded morphisms compose: $g \circ f$ is a bounded morphism whenever $f$ and $g$ are. -/
theorem IsBoundedMorphism.comp {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {R₃ : SetRel W₃ W₃} {V₃ : K → Set W₃} {f : W₁ → W₂} {g : W₂ → W₃}
    (hg : R₂.IsBoundedMorphism V₂ R₃ V₃ g) (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) :
    R₁.IsBoundedMorphism V₁ R₃ V₃ (g ∘ f) := by
  refine ⟨fun k w ↦ (hf.val_iff k w).trans (hg.val_iff k (f w)),
    fun w v h ↦ hg.forth (hf.forth h), fun w u h ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hg.back h
  obtain ⟨v, hv, rfl⟩ := hf.back hy
  exact ⟨v, hv, rfl⟩

/-- The left injection $\mathrm{inl} : W_1 \to W_1 \oplus W_2$ is a bounded morphism into
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem isBoundedMorphism_inl (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) :
    R₁.IsBoundedMorphism V₁ (R₁.disjUnion R₂) (disjUnionVal V₁ V₂) Sum.inl := by
  refine ⟨fun _ _ ↦ Iff.rfl, fun _ _ h ↦ h, fun _ u h ↦ ?_⟩
  cases u with | inl v => exact ⟨v, h, rfl⟩ | inr _ => exact False.elim h

/-- The right injection $\mathrm{inr} : W_2 \to W_1 \oplus W_2$ is a bounded morphism into
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem isBoundedMorphism_inr (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) :
    R₂.IsBoundedMorphism V₂ (R₁.disjUnion R₂) (disjUnionVal V₁ V₂) Sum.inr := by
  refine ⟨fun _ _ ↦ Iff.rfl, fun _ _ h ↦ h, fun _ u h ↦ ?_⟩
  cases u with | inl _ => exact False.elim h | inr v => exact ⟨v, h, rfl⟩

/-- Non-vacuity witness: an infinite world carrier $\mathbb{Z}$, a nonempty shift accessibility
relation $R = \{(z, z + 1) \mid z \in \mathbb{Z}\}$, a non-constant even-parity valuation, and a
non-identity translation $f(z) = z + 2$ that is a bounded morphism. -/
theorem exists_nontrivial_isBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (_ : R.Nonempty)
      (f : W → W) (_ : f ≠ id), R.IsBoundedMorphism V R V f := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, R, V, ⟨(0, 1), rfl⟩, (· + 2), ?_, ?_⟩
  · intro h
    have h0 : (0 : ℤ) + 2 = 0 := congr_fun h 0
    omega
  · refine ⟨fun _ z ↦ ?_, fun w v h ↦ ?_, fun w u h ↦ ⟨u - 2, ?_, Int.sub_add_cancel u 2⟩⟩
    · simp only [V, Set.mem_ofPred_eq]
      omega
    · simp only [R, Set.mem_ofPred_eq] at h ⊢
      omega
    · simp only [R, Set.mem_ofPred_eq] at h ⊢
      omega

/-- Non-tautology witness: an infinite world carrier $\mathbb{Z}$, accessibility relations
$R_1, R_2$ with valuations, and a map $f$ that fails to be a bounded morphism. -/
theorem exists_nontrivial_not_isBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (R₁ R₂ : SetRel W W) (V₁ V₂ : ℕ → Set W) (f : W → W),
      ¬ R₁.IsBoundedMorphism V₁ R₂ V₂ f := by
  let R₁ : SetRel ℤ ℤ := ∅
  let R₂ : SetRel ℤ ℤ := {(0, 1)}
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, R₁, R₂, fun _ ↦ ∅, fun _ ↦ ∅, id, fun h ↦ ?_⟩
  obtain ⟨_, hv, -⟩ := h.back (w := 0) (u := 1) (Set.mem_singleton _)
  exact hv

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Bounded morphism ($p$-morphism) between directed graphs (`Digraph`) equipped with atomic
valuations, defined via `Digraph.toSetRel` and `SetRel.IsBoundedMorphism`. -/
def IsBoundedMorphism (G₁ : Digraph W₁) (V₁ : K → Set W₁) (G₂ : Digraph W₂) (V₂ : K → Set W₂)
    (f : W₁ → W₂) : Prop :=
  G₁.toSetRel.IsBoundedMorphism V₁ G₂.toSetRel V₂ f

/-- Definitional expansion of `Digraph.IsBoundedMorphism` in terms of `SetRel.IsBoundedMorphism`.
-/
lemma isBoundedMorphism_def (G₁ : Digraph W₁) (V₁ : K → Set W₁) (G₂ : Digraph W₂)
    (V₂ : K → Set W₂) (f : W₁ → W₂) :
    G₁.IsBoundedMorphism V₁ G₂ V₂ f = G₁.toSetRel.IsBoundedMorphism V₁ G₂.toSetRel V₂ f :=
  rfl

/-- Explicit characterization of `Digraph.IsBoundedMorphism` in terms of `Digraph.Adj`. -/
@[simp, grind =]
theorem isBoundedMorphism_iff {G₁ : Digraph W₁} {V₁ : K → Set W₁} {G₂ : Digraph W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} :
    G₁.IsBoundedMorphism V₁ G₂ V₂ f ↔
      (∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
        (∀ w v : W₁, G₁.Adj w v → G₂.Adj (f w) (f v)) ∧
        (∀ (w : W₁) (u : W₂), G₂.Adj (f w) u → ∃ v : W₁, G₁.Adj w v ∧ f v = u) :=
  Iff.rfl

/-- The identity map on $W$ is a bounded morphism on any directed graph `G : Digraph W`. -/
theorem isBoundedMorphism_id (G : Digraph W) (V : K → Set W) :
    G.IsBoundedMorphism V G V id :=
  SetRel.isBoundedMorphism_id G.toSetRel V

/-- Composition of bounded morphisms between directed graphs (`Digraph`). -/
theorem IsBoundedMorphism.comp {G₁ : Digraph W₁} {V₁ : K → Set W₁} {G₂ : Digraph W₂}
    {V₂ : K → Set W₂} {G₃ : Digraph W₃} {V₃ : K → Set W₃} {f : W₁ → W₂} {g : W₂ → W₃}
    (hg : G₂.IsBoundedMorphism V₂ G₃ V₃ g) (hf : G₁.IsBoundedMorphism V₁ G₂ V₂ f) :
    G₁.IsBoundedMorphism V₁ G₃ V₃ (g ∘ f) :=
  SetRel.IsBoundedMorphism.comp hg hf

/-- Non-vacuity witness for `Digraph.IsBoundedMorphism` on an infinite nontrivial carrier with a
non-identity morphism and nonempty edge relation. -/
theorem exists_nontrivial_isBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (_ : ∃ u v, G.Adj u v)
      (f : W → W) (_ : f ≠ id), G.IsBoundedMorphism V G V f := by
  obtain ⟨W, hnt, R, V, ⟨⟨u, v⟩, huv⟩, f, hne, hf⟩ := SetRel.exists_nontrivial_isBoundedMorphism
  exact ⟨W, hnt, ofSetRel R, V, ⟨u, v, huv⟩, f, hne, hf⟩

/-- Non-tautology witness for `Digraph.IsBoundedMorphism` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (G₁ G₂ : Digraph W) (V₁ V₂ : ℕ → Set W) (f : W → W),
      ¬ G₁.IsBoundedMorphism V₁ G₂ V₂ f := by
  obtain ⟨W, hnt, R₁, R₂, V₁, V₂, f, hnot⟩ := SetRel.exists_nontrivial_not_isBoundedMorphism
  exact ⟨W, hnt, ofSetRel R₁, ofSetRel R₂, V₁, V₂, f, hnot⟩

end Digraph

end RelationalKripkeMorphisms

section ModalSyntaxAndSemantics

/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂ w₃

/-- Formulas of classical unimodal propositional logic $\mathcal{L}_{\sim,\Box,\Diamond}$ over an
index type $K$ of propositional variables. -/
inductive ModalFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$ for $k \in K$. -/
  | var (k : K) : ModalFormula K
  /-- Verum $\top$. -/
  | top : ModalFormula K
  /-- Falsum $\bot$. -/
  | bot : ModalFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ModalFormula K) : ModalFormula K
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : ModalFormula K) : ModalFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : ModalFormula K) : ModalFormula K
  /-- Necessity $\Box \varphi$. -/
  | box (φ : ModalFormula K) : ModalFormula K
  /-- Possibility $\Diamond \varphi$. -/
  | dia (φ : ModalFormula K) : ModalFormula K

namespace ModalFormula

/-- Default modal formula $\top$. -/
instance instInhabited (K : Type u) : Inhabited (ModalFormula K) := ⟨.top⟩

/-- The type of modal formulas over any variable type $K$ is nontrivial ($\top \ne \bot$). -/
instance instNontrivial (K : Type u) : Nontrivial (ModalFormula K) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of modal formulas, defaulting
to $\top$ on `[]`. -/
def conjList : List (ModalFormula K) → ModalFormula K
  | [] => .top
  | φ :: l => .and φ (conjList l)

/-- Definitional expansion of `ModalFormula.conjList`. -/
lemma conjList_def (l : List (ModalFormula K)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty list conjunction `ModalFormula.conjList []` equals $\top$. -/
@[simp, grind =]
theorem conjList_nil : conjList ([] : List (ModalFormula K)) = .top := rfl

/-- Cons clause for `ModalFormula.conjList`. -/
@[simp, grind =]
theorem conjList_cons (φ : ModalFormula K) (l : List (ModalFormula K)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list of modal formulas, defaulting to
$\bot$ on `[]`. -/
def disjList : List (ModalFormula K) → ModalFormula K
  | [] => .bot
  | φ :: l => .or φ (disjList l)

/-- Definitional expansion of `ModalFormula.disjList`. -/
lemma disjList_def (l : List (ModalFormula K)) :
    disjList l = match l with | [] => .bot | φ :: tl => .or φ (disjList tl) := by
  cases l <;> rfl

/-- Empty list disjunction `ModalFormula.disjList []` equals $\bot$. -/
@[simp, grind =]
theorem disjList_nil : disjList ([] : List (ModalFormula K)) = .bot := rfl

/-- Cons clause for `ModalFormula.disjList`. -/
@[simp, grind =]
theorem disjList_cons (φ : ModalFormula K) (l : List (ModalFormula K)) :
    disjList (φ :: l) = .or φ (disjList l) := rfl

/-- Modal operator nesting depth $\mathrm{md}(\varphi) \in \mathbb{N}$ of a modal formula. -/
@[simp, grind =]
def modalDepth : ModalFormula K → ℕ
  | .var _ => 0
  | .top => 0
  | .bot => 0
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .or φ ψ => max φ.modalDepth ψ.modalDepth
  | .neg φ => φ.modalDepth
  | .box φ => φ.modalDepth + 1
  | .dia φ => φ.modalDepth + 1

/-- Structural match expansion of `ModalFormula.modalDepth`. -/
lemma modalDepth_def (φ : ModalFormula K) :
    φ.modalDepth = match φ with
      | .var _ => 0 | .top => 0 | .bot => 0
      | .and ψ χ => max ψ.modalDepth χ.modalDepth
      | .or ψ χ => max ψ.modalDepth χ.modalDepth
      | .neg ψ => ψ.modalDepth
      | .box ψ => ψ.modalDepth + 1
      | .dia ψ => ψ.modalDepth + 1 := by
  cases φ <;> rfl

/-- The truth set $\llbracket \varphi \rrbracket_{R, V} \subseteq W$ of worlds in $W$ satisfying a
modal formula $\varphi$ with respect to accessibility `R : SetRel W W` and atomic valuation
`V : K → Set W`. -/
@[simp, grind =]
def truthSet (R : SetRel W W) (V : K → Set W) : ModalFormula K → Set W
  | .var k => V k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => truthSet R V φ ∩ truthSet R V ψ
  | .or φ ψ => truthSet R V φ ∪ truthSet R V ψ
  | .neg φ => (truthSet R V φ)ᶜ
  | .box φ => {w : W | ∀ v : W, (w, v) ∈ R → v ∈ truthSet R V φ}
  | .dia φ => {w : W | ∃ v : W, (w, v) ∈ R ∧ v ∈ truthSet R V φ}

/-- Structural match expansion of `ModalFormula.truthSet`. -/
lemma truthSet_def (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) :
    φ.truthSet R V = match φ with
      | .var k => V k | .top => Set.univ | .bot => ∅
      | .and ψ χ => ψ.truthSet R V ∩ χ.truthSet R V
      | .or ψ χ => ψ.truthSet R V ∪ χ.truthSet R V
      | .neg ψ => (ψ.truthSet R V)ᶜ
      | .box ψ => {w : W | ∀ v : W, (w, v) ∈ R → v ∈ ψ.truthSet R V}
      | .dia ψ => {w : W | ∃ v : W, (w, v) ∈ R ∧ v ∈ ψ.truthSet R V} := by
  cases φ <;> rfl

/-- The truth set of $\Box \varphi$ equals the relational core `SetRel.core` of the truth set of
$\varphi$ along $R$. -/
theorem truthSet_box_eq_core (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) :
    (ModalFormula.box φ).truthSet R V = R.core (φ.truthSet R V) := rfl

/-- The truth set of $\Diamond \varphi$ equals the relational preimage `SetRel.preimage` of the
truth set of $\varphi$ along $R$. -/
theorem truthSet_dia_eq_preimage (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) :
    (ModalFormula.dia φ).truthSet R V = R.preimage (φ.truthSet R V) := by
  ext w
  simp [SetRel.mem_preimage, and_comm]

/-- Tarskian satisfaction relation $(W, R, V), w \models \varphi$, defined as membership in
`φ.truthSet R V`. -/
def Satisfies (R : SetRel W W) (V : K → Set W) (w : W) (φ : ModalFormula K) : Prop :=
  w ∈ φ.truthSet R V

/-- Definitional expansion of `ModalFormula.Satisfies`. -/
lemma satisfies_def (R : SetRel W W) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    φ.Satisfies R V w = (w ∈ φ.truthSet R V) :=
  rfl

/-- A world $w$ satisfies $\varphi$ under $(R, V)$ iff $w \in \llbracket \varphi \rrbracket_{R,V}$.
-/
lemma satisfies_iff {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.Satisfies R V w ↔ w ∈ φ.truthSet R V := Iff.rfl

/-- Satisfaction clause for propositional variables: $(R, V), w \models p_k \iff w \in V(k)$. -/
@[simp, grind =]
theorem satisfies_var {R : SetRel W W} {V : K → Set W} {w : W} {k : K} :
    (ModalFormula.var k).Satisfies R V w ↔ w ∈ V k := Iff.rfl

/-- Satisfaction clause for $\top$: $(R, V), w \models \top$ always holds. -/
@[simp]
theorem satisfies_top (R : SetRel W W) (V : K → Set W) (w : W) :
    (ModalFormula.top : ModalFormula K).Satisfies R V w := trivial

/-- Satisfaction clause for $\bot$: $(R, V), w \not\models \bot$. -/
@[simp]
theorem satisfies_bot (R : SetRel W W) (V : K → Set W) (w : W) :
    ¬ (ModalFormula.bot : ModalFormula K).Satisfies R V w := id

/-- Satisfaction clause for conjunction:
$(R, V), w \models \varphi \land \psi \iff (R, V), w \models \varphi \land (R, V), w \models \psi$.
-/
@[simp, grind =]
theorem satisfies_and {R : SetRel W W} {V : K → Set W} {w : W} {φ ψ : ModalFormula K} :
    (φ.and ψ).Satisfies R V w ↔ φ.Satisfies R V w ∧ ψ.Satisfies R V w := Iff.rfl

/-- Satisfaction clause for disjunction:
$(R, V), w \models \varphi \lor \psi \iff (R, V), w \models \varphi \lor (R, V), w \models \psi$. -/
@[simp, grind =]
theorem satisfies_or {R : SetRel W W} {V : K → Set W} {w : W} {φ ψ : ModalFormula K} :
    (φ.or ψ).Satisfies R V w ↔ φ.Satisfies R V w ∨ ψ.Satisfies R V w := Iff.rfl

/-- Satisfaction clause for negation:
$(R, V), w \models \neg \varphi \iff (R, V), w \not\models \varphi$. -/
@[simp, grind =]
theorem satisfies_neg {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.neg.Satisfies R V w ↔ ¬ φ.Satisfies R V w := Iff.rfl

/-- Satisfaction clause for necessity: $(R, V), w \models \Box \varphi$ iff every $R$-successor of
$w$ satisfies $\varphi$. -/
@[simp, grind =]
theorem satisfies_box {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.box.Satisfies R V w ↔ ∀ v : W, (w, v) ∈ R → φ.Satisfies R V v := Iff.rfl

/-- Satisfaction clause for possibility: $(R, V), w \models \Diamond \varphi$ iff some
$R$-successor of $w$ satisfies $\varphi$. -/
@[simp, grind =]
theorem satisfies_dia {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.dia.Satisfies R V w ↔ ∃ v : W, (w, v) ∈ R ∧ φ.Satisfies R V v := Iff.rfl

/-- Satisfaction of a finite list conjunction `ModalFormula.conjList`. -/
@[simp, grind =]
theorem satisfies_conjList {R : SetRel W W} {V : K → Set W} {w : W}
    {l : List (ModalFormula K)} :
    (conjList l).Satisfies R V w ↔ ∀ φ ∈ l, φ.Satisfies R V w := by
  induction l with
  | nil => simp
  | cons ψ tl ih => simp [ih]

/-- Satisfaction of a finite list disjunction `ModalFormula.disjList`. -/
@[simp, grind =]
theorem satisfies_disjList {R : SetRel W W} {V : K → Set W} {w : W}
    {l : List (ModalFormula K)} :
    (disjList l).Satisfies R V w ↔ ∃ φ ∈ l, φ.Satisfies R V w := by
  induction l with
  | nil => simp
  | cons ψ tl ih => simp [ih]

/-- Classical duality $\neg \Box \neg \varphi \equiv \Diamond \varphi$ for Kripke satisfaction. -/
theorem satisfies_neg_box_neg {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.neg.box.neg.Satisfies R V w ↔ φ.dia.Satisfies R V w := by
  simp only [satisfies_neg, satisfies_box, satisfies_dia]
  push Not
  rfl

/-- Classical duality $\neg \Diamond \neg \varphi \equiv \Box \varphi$ for Kripke satisfaction. -/
theorem satisfies_neg_dia_neg {R : SetRel W W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.neg.dia.neg.Satisfies R V w ↔ φ.box.Satisfies R V w := by
  simp only [satisfies_neg, satisfies_dia, satisfies_box]
  push Not
  rfl

end ModalFormula

namespace SetRel

variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Every bounded morphism $f : W_1 \to W_2$ preserves and reflects modal satisfaction:
$(R_1, V_1), w \models \varphi \iff (R_2, V_2), f(w) \models \varphi$. -/
theorem IsBoundedMorphism.satisfies_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (w : W₁) (φ : ModalFormula K) :
    φ.Satisfies R₁ V₁ w ↔ φ.Satisfies R₂ V₂ (f w) := by
  induction φ generalizing w with
  | var k => exact hf.val_iff k w
  | top => simp
  | bot => simp
  | and φ ψ ihφ ihψ => simp [ihφ w, ihψ w]
  | or φ ψ ihφ ihψ => simp [ihφ w, ihψ w]
  | neg φ ih => simp [ih w]
  | box φ ih =>
    simp only [ModalFormula.satisfies_box]
    refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ (ih v).mpr (h (f v) (hf.forth hv))⟩
    obtain ⟨v, hv, rfl⟩ := hf.back hu
    exact (ih v).mp (h v hv)
  | dia φ ih =>
    simp only [ModalFormula.satisfies_dia]
    refine ⟨fun ⟨v, hv, hφ⟩ ↦ ⟨f v, hf.forth hv, (ih v).mp hφ⟩, fun ⟨u, hu, hφ⟩ ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hf.back hu
    exact ⟨v, hv, (ih v).mpr hφ⟩

/-- Preimage of any modal truth set along a bounded morphism equals the source truth set. -/
theorem IsBoundedMorphism.preimage_truthSet {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (φ : ModalFormula K) :
    f ⁻¹' φ.truthSet R₂ V₂ = φ.truthSet R₁ V₁ := by
  ext w
  exact (hf.satisfies_iff w φ).symm

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Modal satisfaction $(G, V), w \models \varphi$ on a directed graph `G : Digraph W` equipped
with an atomic valuation `V : K → Set W`. -/
def Satisfies (G : Digraph W) (V : K → Set W) (w : W) (φ : ModalFormula K) : Prop :=
  φ.Satisfies G.toSetRel V w

/-- Definitional expansion of `Digraph.Satisfies` via `Digraph.toSetRel`. -/
lemma satisfies_def (G : Digraph W) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    G.Satisfies V w φ = φ.Satisfies G.toSetRel V w :=
  rfl

/-- Unfolding characterization of `Digraph.Satisfies` via `Digraph.toSetRel`. -/
@[simp, grind =]
theorem satisfies_iff {G : Digraph W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    G.Satisfies V w φ ↔ φ.Satisfies G.toSetRel V w := Iff.rfl

/-- Every bounded morphism between directed graphs (`Digraph.IsBoundedMorphism`) preserves and
reflects modal satisfaction. -/
theorem IsBoundedMorphism.satisfies_iff {G₁ : Digraph W₁} {V₁ : K → Set W₁} {G₂ : Digraph W₂}
    {V₂ : K → Set W₂} {f : W₁ → W₂} (hf : G₁.IsBoundedMorphism V₁ G₂ V₂ f) (w : W₁)
    (φ : ModalFormula K) :
    G₁.Satisfies V₁ w φ ↔ G₂.Satisfies V₂ (f w) φ :=
  SetRel.IsBoundedMorphism.satisfies_iff hf w φ

end Digraph

namespace ModalFormula

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Satisfaction at $\mathrm{inl}(w)$ in $(R_1 \sqcup R_2, V_1 \sqcup V_2)$ coincides with
satisfaction in $(R_1, V_1)$. -/
@[simp, grind =]
theorem satisfies_disjUnion_inl (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w : W₁) (φ : ModalFormula K) :
    φ.Satisfies (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inl w) ↔
      φ.Satisfies R₁ V₁ w :=
  ((SetRel.isBoundedMorphism_inl R₁ V₁ R₂ V₂).satisfies_iff w φ).symm

/-- Satisfaction at $\mathrm{inr}(w)$ in $(R_1 \sqcup R_2, V_1 \sqcup V_2)$ coincides with
satisfaction in $(R_2, V_2)$. -/
@[simp, grind =]
theorem satisfies_disjUnion_inr (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w : W₂) (φ : ModalFormula K) :
    φ.Satisfies (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inr w) ↔
      φ.Satisfies R₂ V₂ w :=
  ((SetRel.isBoundedMorphism_inr R₁ V₁ R₂ V₂).satisfies_iff w φ).symm

/-- Pointed relational Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
*modally equivalent* (`ModalFormula.ModalEquiv`, $(R_1, V_1, w_1) \equiv_{\Diamond}
(R_2, V_2, w_2)$) if they satisfy the same modal formulas over $K$. -/
def ModalEquiv (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w₂ : W₂) : Prop :=
  ∀ φ : ModalFormula K, φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂

/-- Definitional expansion of `ModalFormula.ModalEquiv`. -/
lemma modalEquiv_def (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w₂ : W₂) :
    ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ =
      (∀ φ : ModalFormula K, φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂) :=
  rfl

/-- Unfolding characterization of `ModalFormula.ModalEquiv`. -/
@[simp, grind =]
theorem modalEquiv_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {w₂ : W₂} :
    ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ φ : ModalFormula K, φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂ :=
  Iff.rfl

/-- Reflexivity of `ModalFormula.ModalEquiv`. -/
theorem ModalEquiv.refl (R : SetRel W W) (V : K → Set W) (w : W) : ModalEquiv R V w R V w :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `ModalFormula.ModalEquiv`. -/
theorem ModalEquiv.symm {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {w₂ : W₂} (h : ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) :
    ModalEquiv R₂ V₂ w₂ R₁ V₁ w₁ :=
  fun φ ↦ (h φ).symm

/-- Transitivity of `ModalFormula.ModalEquiv`. -/
theorem ModalEquiv.trans {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {w₂ : W₂} {R₃ : SetRel W₃ W₃} {V₃ : K → Set W₃} {w₃ : W₃}
    (h₁₂ : ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) (h₂₃ : ModalEquiv R₂ V₂ w₂ R₃ V₃ w₃) :
    ModalEquiv R₁ V₁ w₁ R₃ V₃ w₃ :=
  fun φ ↦ (h₁₂ φ).trans (h₂₃ φ)

end ModalFormula

namespace SetRel

/-- Any bounded morphism $f : W_1 \to W_2$ induces modal equivalence between $(R_1, V_1, w)$ and
$(R_2, V_2, f(w))$. -/
theorem IsBoundedMorphism.modalEquiv {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (w : W₁) :
    ModalFormula.ModalEquiv R₁ V₁ w R₂ V₂ (f w) :=
  hf.satisfies_iff w

end SetRel

namespace ModalFormula

variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Every world $w$ of $(R_1, V_1)$ is modally equivalent to $\mathrm{inl}(w)$ in
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem modalEquiv_disjUnion_inl (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w : W₁) :
    ModalEquiv R₁ V₁ w (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inl w) :=
  (SetRel.isBoundedMorphism_inl R₁ V₁ R₂ V₂).modalEquiv w

/-- Every world $w$ of $(R_2, V_2)$ is modally equivalent to $\mathrm{inr}(w)$ in
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem modalEquiv_disjUnion_inr (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w : W₂) :
    ModalEquiv R₂ V₂ w (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inr w) :=
  (SetRel.isBoundedMorphism_inr R₁ V₁ R₂ V₂).modalEquiv w

/-- Non-vacuity witness: an infinite nontrivial world carrier $\mathbb{Z}$, a nonempty accessibility
relation, and distinct modally equivalent worlds $w \ne v$. -/
theorem exists_nontrivial_modalEquiv :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W) (_ : w ≠ v),
      ModalEquiv R V w R V v := by
  obtain ⟨W, hnt, R, V, _, f, hne, hf⟩ := SetRel.exists_nontrivial_isBoundedMorphism
  have hex : ∃ w : W, w ≠ f w := by
    by_contra h
    push Not at h
    exact hne (funext fun w ↦ (h w).symm)
  obtain ⟨w, hw⟩ := hex
  exact ⟨W, hnt, R, V, w, f w, hw, hf.modalEquiv w⟩

/-- Non-tautology witness: an infinite nontrivial world carrier $\mathbb{Z}$ and two worlds that are
not modally equivalent. -/
theorem exists_nontrivial_not_modalEquiv :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W),
      ¬ ModalEquiv R V w R V v := by
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, V, 0, 1, fun h ↦ ?_⟩
  have hsat := (h (.var 0)).mpr (show (0 : ℤ) < 1 by omega)
  simp only [satisfies_var, V, Set.mem_ofPred_eq] at hsat
  omega

end ModalFormula

end ModalSyntaxAndSemantics

