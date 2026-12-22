module

public import PaperLib.Order.Dimension.Basic
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.Sigma

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Fin.VecNotation

/-!
# Connected Posets, Extremal Adjunctions, and Hiraguchi's Lexicographic Sum Formula

This module develops the connectedness, extremal-adjunction, disjoint-sum, and lexicographic-sum
theory of Dushnik–Miller order dimension for partially ordered sets:

1. **Poset connectedness and connected-component decomposition** (`Order.IsConnectedPoset`,
   `Order.isConnectedPoset_iff_reflTransGen`, `Order.isConnectedPoset_iff_not_orderIso_sum`,
   `Order.exists_orderIso_sigma_connected`): equivalence between subset-partition connectedness,
   comparability-walk connectedness, and binary disjoint-sum indecomposability; invariance under
   `OrderIso` and `OrderDual`; connectedness of posets with least or greatest elements; and
   canonical decomposition of every finite nonempty poset into a finite disjoint sum of connected
   components.
2. **Canonical embeddings, order duals, top/bottom adjunction commutativity, and product
   distributivity** (`OrderEmbedding.sigmaMk`, `OrderEmbedding.sigmaLexSection`,
   `OrderIso.sigmaLexOrderDual`, `OrderIso.withBotWithTop`, `OrderIso.sigmaProdDistrib`,
   `OrderIso.sumProdDistrib`, `OrderIso.uniqueSigma`): fiber and section order embeddings into
   disjoint and lexicographic sums, order-duality bridge for `Σₗ` (complementing Mathlib's
   `WithTop.toDualBotEquiv` and `WithBot.toDualTopEquiv`), commutativity
   `WithBot (WithTop P) ≃o WithTop (WithBot P)` of bottom and top adjunctions, distributivity of
   direct products over indexed and binary disjoint sums, and singleton-index disjoint-sum
   contraction.
3. **Hiraguchi's lexicographic sum formula, disjoint sums, and top/bottom invariance**
   (`Order.posetDim_sigmaLex`, `Order.posetDim_sigmaLex_fin`, `Order.posetDim_sumLex`,
   `Order.posetDim_sigma_punit`, `Order.posetDim_sigma_of_two_le`,
   `Order.posetDim_sigma_of_two_le_posetDim`, `Order.posetDim_sum`,
   `Order.posetDim_withTop_of_nontrivial`, `Order.posetDim_withBot_of_nontrivial`): exact dimension
   formulas for indexed lexicographic sums, binary ordinal sums, antichains, indexed and binary
   disjoint sums, and one- or two-sided extremal adjunctions on nontrivial finite posets, together
   with singleton sharpness witnesses (`Order.posetDim_withTop_of_subsingleton`,
   `Order.posetDim_withBot_of_subsingleton`, `Order.posetDim_punit_lt_withTop`,
   `Order.posetDim_punit_lt_withBot`).

## Main declarations

- `Order.IsConnectedPoset`, `Order.isConnectedPoset_iff_reflTransGen`,
  `Order.isConnectedPoset_iff_not_orderIso_sum`, `Order.not_isConnectedPoset_sum`,
  `OrderIso.isConnectedPoset_iff`, `Order.isConnectedPoset_orderDual_iff`: poset connectedness, its
  comparability-walk and disjoint-sum characterizations, and isomorphism/duality invariance.
- `Order.isConnectedPoset_of_subsingleton`, `Order.isConnectedPoset_of_exists_isBot`,
  `Order.isConnectedPoset_of_orderBot`, `Order.isConnectedPoset_of_exists_isTop`,
  `Order.isConnectedPoset_of_orderTop`, `Order.isConnectedPoset_withTop`,
  `Order.isConnectedPoset_withBot`: sufficient conditions for poset connectedness.
- `Order.exists_orderIso_sigma_connected`: finite connected-component decomposition
  $P \simeq_o \Sigma_{i : \mathrm{Fin}\,n} C_i$.
- `OrderEmbedding.sigmaMk`, `OrderEmbedding.sigmaLexSection`, `OrderIso.sigmaLexOrderDual`,
  `OrderIso.uniqueSigma`: structural embeddings and order isomorphisms for disjoint and
  lexicographic dependent sums.
- `OrderIso.withBotWithTop`: commutativity order isomorphism for `WithBot` and `WithTop`.
- `OrderIso.sigmaProdDistrib`, `OrderIso.sumProdDistrib`: distributivity of products over disjoint
  sums.
- `Order.posetDim_sigmaLex`, `Order.posetDim_sigmaLex_fin`, `Order.posetDim_sumLex`,
  `Order.posetDim_sumLex_of_nontrivial`: Hiraguchi's lexicographic sum formula and binary ordinal
  sum formulas.
- `Order.posetDim_sigma_punit`, `Order.posetDim_of_forall_le_imp_eq`,
  `Order.posetDim_sigma_of_two_le`, `Order.posetDim_sigma_of_two_le_posetDim`,
  `Order.exists_posetDim_eq_of_three_le_posetDim_sigma`, `Order.posetDim_sum`: dimension formulas
  for antichains and finite disjoint sums.
- `Order.posetDim_withTop_of_nontrivial`, `Order.posetDim_withBot_of_nontrivial`,
  `Order.posetDim_withBot_withTop_of_nontrivial`, `Order.posetDim_withTop_withBot_of_nontrivial`,
  `Order.posetDim_withTop_of_subsingleton`, `Order.posetDim_withBot_of_subsingleton`,
  `Order.posetDim_punit_lt_withTop`, `Order.posetDim_punit_lt_withBot`: top/bottom invariance on
  nontrivial finite posets and singleton sharpness.

## References

* George M. Bergman, *Further thoughts on dimensions of posets*, arXiv:2607.13385 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

universe u v

/-- The lexicographic order type synonym `Lex α` is finite whenever `α` is finite. -/
instance instFiniteLex {α : Type*} [Finite α] : Finite (Lex α) :=
  Finite.of_equiv α toLex

/-! ### Canonical embeddings, duals, top/bottom commutativity, and product distributivity -/

section StructuralMaps

/-- Fiber inclusion $P_i \hookrightarrow_o \Sigma_j P_j$ into an indexed disjoint sum of relational
types, sending $x \mapsto \langle i, x \rangle$. -/
def _root_.OrderEmbedding.sigmaMk {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)] (i : ι) :
    P i ↪o Σ j, P j where
  toFun x := ⟨i, x⟩
  inj' := sigma_mk_injective
  map_rel_iff' := Sigma.mk_le_mk_iff

/-- Underlying function of `OrderEmbedding.sigmaMk`. -/
lemma _root_.OrderEmbedding.sigmaMk_def {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)] (i : ι) :
    ⇑(OrderEmbedding.sigmaMk (P := P) i) = Sigma.mk i := rfl

@[simp, grind =] lemma _root_.OrderEmbedding.sigmaMk_apply {ι : Type*} {P : ι → Type*}
    [∀ i, LE (P i)] (i : ι) (x : P i) : OrderEmbedding.sigmaMk (P := P) i x = ⟨i, x⟩ := rfl

/-- Given a choice of fiber elements $q : \forall i,\, Q_i$ over a partial order $\iota$ with
preordered fibers, the section $i \mapsto \mathrm{toLex}\,\langle i, q_i \rangle$ is an order
embedding $\iota \hookrightarrow_o \Sigma_{\mathrm{lex}}\, i,\, Q_i$. -/
def _root_.OrderEmbedding.sigmaLexSection {ι : Type*} [PartialOrder ι] {Q : ι → Type*}
    [∀ i, Preorder (Q i)] (q : ∀ i, Q i) : ι ↪o Σₗ i, Q i where
  toFun i := toLex ⟨i, q i⟩
  inj' _ _ h := (Sigma.mk.inj_iff.mp (toLex_inj.mp h)).1
  map_rel_iff' {i j} := by
    rw [Sigma.Lex.le_def]
    by_cases hij : i = j
    · subst hij; exact iff_of_true (Or.inr ⟨rfl, le_rfl⟩) le_rfl
    · exact ⟨fun h ↦ le_of_lt (h.resolve_right fun ⟨heq, _⟩ ↦ hij heq),
        fun h ↦ Or.inl (lt_of_le_of_ne h hij)⟩

/-- Underlying function of `OrderEmbedding.sigmaLexSection`. -/
lemma _root_.OrderEmbedding.sigmaLexSection_def {ι : Type*} [PartialOrder ι] {Q : ι → Type*}
    [∀ i, Preorder (Q i)] (q : ∀ i, Q i) :
    ⇑(OrderEmbedding.sigmaLexSection q) = fun i ↦ toLex ⟨i, q i⟩ := rfl

@[simp, grind =] lemma _root_.OrderEmbedding.sigmaLexSection_apply {ι : Type*} [PartialOrder ι]
    {Q : ι → Type*} [∀ i, Preorder (Q i)] (q : ∀ i, Q i) (i : ι) :
    OrderEmbedding.sigmaLexSection q i = toLex ⟨i, q i⟩ := rfl

/-- Order duality commutes with indexed lexicographic sums:
$(\Sigma_{\mathrm{lex}}\, i,\, Q_i)^{\mathrm{od}} \simeq_o
\Sigma_{\mathrm{lex}}\, i : \iota^{\mathrm{od}},\, (Q_{\mathrm{ofDual}\, i})^{\mathrm{od}}$. -/
def _root_.OrderIso.sigmaLexOrderDual {ι : Type*} (Q : ι → Type*) [LT ι] [∀ i, LE (Q i)] :
    (Σₗ i, Q i)ᵒᵈ ≃o Σₗ i : ιᵒᵈ, (Q (OrderDual.ofDual i))ᵒᵈ where
  toFun p := toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual p)).1,
    OrderDual.toDual (ofLex (OrderDual.ofDual p)).2⟩
  invFun p := OrderDual.toDual (toLex ⟨OrderDual.ofDual (ofLex p).1, OrderDual.ofDual (ofLex p).2⟩)
  left_inv p := by
    obtain ⟨q, rfl⟩ := OrderDual.toDual.surjective p
    induction q using Lex.rec with | h q => obtain ⟨_, _⟩ := q; rfl
  right_inv p := by induction p using Lex.rec with | h p => obtain ⟨_, _⟩ := p; rfl
  map_rel_iff' {p₁ p₂} := by
    obtain ⟨q₁, rfl⟩ := OrderDual.toDual.surjective p₁
    obtain ⟨q₂, rfl⟩ := OrderDual.toDual.surjective p₂
    induction q₁ using Lex.rec with | h q₁ =>
    induction q₂ using Lex.rec with | h q₂ =>
    obtain ⟨i₁, x₁⟩ := q₁; obtain ⟨i₂, x₂⟩ := q₂
    change (toLex (⟨OrderDual.toDual i₁, OrderDual.toDual x₁⟩ :
        Σ i : ιᵒᵈ, (Q (OrderDual.ofDual i))ᵒᵈ)) ≤
      toLex ⟨OrderDual.toDual i₂, OrderDual.toDual x₂⟩ ↔
      (toLex (⟨i₂, x₂⟩ : Σ i, Q i)) ≤ toLex ⟨i₁, x₁⟩
    rw [Sigma.Lex.le_def, Sigma.Lex.le_def]
    by_cases hi : i₁ = i₂
    · subst hi
      refine ⟨?_, ?_⟩ <;> rintro (hlt | ⟨h, hle⟩)
      · exact Or.inl hlt
      · have hrfl : h = rfl := rfl; rw [hrfl] at hle; exact Or.inr ⟨rfl, hle⟩
      · exact Or.inl hlt
      · have hrfl : h = rfl := rfl; rw [hrfl] at hle; exact Or.inr ⟨rfl, hle⟩
    · exact ⟨fun h ↦ Or.inl (h.resolve_right fun ⟨heq, _⟩ ↦ hi (OrderDual.toDual.injective heq)),
        fun h ↦ Or.inl (h.resolve_right fun ⟨heq, _⟩ ↦ hi heq.symm)⟩

/-- Pointwise definitional formula for `OrderIso.sigmaLexOrderDual`. -/
lemma _root_.OrderIso.sigmaLexOrderDual_def {ι : Type*} (Q : ι → Type*) [LT ι] [∀ i, LE (Q i)]
    (p : (Σₗ i, Q i)ᵒᵈ) : OrderIso.sigmaLexOrderDual Q p =
      toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual p)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual p)).2⟩ := rfl

@[simp, grind =] lemma _root_.OrderIso.sigmaLexOrderDual_apply {ι : Type*} (Q : ι → Type*) [LT ι]
    [∀ i, LE (Q i)] (i : ι) (x : Q i) :
    OrderIso.sigmaLexOrderDual Q (OrderDual.toDual (toLex ⟨i, x⟩)) =
      toLex ⟨OrderDual.toDual i, OrderDual.toDual x⟩ := rfl

@[simp, grind =] lemma _root_.OrderIso.sigmaLexOrderDual_symm_apply {ι : Type*} (Q : ι → Type*)
    [LT ι] [∀ i, LE (Q i)] (i : ιᵒᵈ) (x : (Q (OrderDual.ofDual i))ᵒᵈ) :
    (OrderIso.sigmaLexOrderDual Q).symm (toLex ⟨i, x⟩) =
      OrderDual.toDual (toLex ⟨OrderDual.ofDual i, OrderDual.ofDual x⟩) := rfl

/-- Canonical order isomorphism commuting bottom and top adjunctions:
`WithBot (WithTop P) ≃o WithTop (WithBot P)`, mapping `⊥ ↦ ↑⊥`, `↑(↑x) ↦ ↑(↑x)`, and
`↑⊤ ↦ ⊤`. -/
def _root_.OrderIso.withBotWithTop (P : Type*) [LE P] :
    WithBot (WithTop P) ≃o WithTop (WithBot P) where
  toFun := WithBot.recBotCoe (⊥ : WithTop (WithBot P))
    (WithTop.recTopCoe ⊤ fun x : P ↦ ((x : WithBot P) : WithTop (WithBot P)))
  invFun := WithTop.recTopCoe (⊤ : WithBot (WithTop P))
    (WithBot.recBotCoe ⊥ fun x : P ↦ ((x : WithTop P) : WithBot (WithTop P)))
  left_inv := fun | ⊥ => rfl | (⊤ : WithTop P) => rfl | ((_ : P) : WithTop P) => rfl
  right_inv := fun | ⊤ => rfl | (⊥ : WithBot P) => rfl | ((_ : P) : WithBot P) => rfl
  map_rel_iff' {a b} := by
    rcases a with _ | _ | x <;> rcases b with _ | _ | y
    exacts [iff_of_true (WithTop.coe_le_coe.mpr bot_le) bot_le,
      iff_of_true le_top bot_le, iff_of_true (WithTop.coe_le_coe.mpr bot_le) bot_le,
      iff_of_false (WithTop.not_top_le_coe ⊥) (WithBot.not_coe_le_bot ⊤),
      iff_of_true le_top (WithBot.coe_le_coe.mpr le_top),
      iff_of_false (WithTop.not_top_le_coe (y : WithBot P))
        (mt WithBot.coe_le_coe.mp (WithTop.not_top_le_coe y)),
      iff_of_false (mt WithTop.coe_le_coe.mp (WithBot.not_coe_le_bot x))
        (WithBot.not_coe_le_bot (x : WithTop P)),
      iff_of_true le_top (WithBot.coe_le_coe.mpr le_top),
      WithTop.coe_le_coe.trans (WithBot.coe_le_coe.trans
        (WithTop.coe_le_coe.symm.trans WithBot.coe_le_coe.symm))]

/-- Definitional unfolding of the forward map of `OrderIso.withBotWithTop`. -/
lemma _root_.OrderIso.withBotWithTop_def (P : Type*) [LE P] :
    ⇑(OrderIso.withBotWithTop P) = WithBot.recBotCoe (⊥ : WithTop (WithBot P))
      (WithTop.recTopCoe ⊤ fun x : P ↦ ((x : WithBot P) : WithTop (WithBot P))) := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_bot (P : Type*) [LE P] :
    OrderIso.withBotWithTop P ⊥ = ⊥ := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_top (P : Type*) [LE P] :
    OrderIso.withBotWithTop P ⊤ = ⊤ := rfl

/-- Evaluation of `OrderIso.withBotWithTop` at `((⊤ : WithTop P) : WithBot (WithTop P))`. -/
lemma _root_.OrderIso.withBotWithTop_coe_top (P : Type*) [LE P] :
    OrderIso.withBotWithTop P ((⊤ : WithTop P) : WithBot (WithTop P)) = ⊤ := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_coe_coe (P : Type*) [LE P] (x : P) :
    OrderIso.withBotWithTop P ((x : WithTop P) : WithBot (WithTop P)) =
      ((x : WithBot P) : WithTop (WithBot P)) := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_symm_bot (P : Type*) [LE P] :
    (OrderIso.withBotWithTop P).symm ⊥ = ⊥ := rfl

/-- Evaluation of `(OrderIso.withBotWithTop P).symm` at
`((⊥ : WithBot P) : WithTop (WithBot P))`. -/
lemma _root_.OrderIso.withBotWithTop_symm_coe_bot (P : Type*) [LE P] :
    (OrderIso.withBotWithTop P).symm ((⊥ : WithBot P) : WithTop (WithBot P)) = ⊥ := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_symm_top (P : Type*) [LE P] :
    (OrderIso.withBotWithTop P).symm ⊤ = ⊤ := rfl

@[simp, grind =] lemma _root_.OrderIso.withBotWithTop_symm_coe_coe (P : Type*) [LE P] (x : P) :
    (OrderIso.withBotWithTop P).symm ((x : WithBot P) : WithTop (WithBot P)) =
      ((x : WithTop P) : WithBot (WithTop P)) := rfl

/-- Right distributivity of Cartesian products over indexed disjoint sums of relational types:
`(Σ i, P i) × Q ≃o Σ i, P i × Q`. -/
def _root_.OrderIso.sigmaProdDistrib {ι : Type*} (P : ι → Type*) (Q : Type*)
    [∀ i, LE (P i)] [LE Q] : (Σ i, P i) × Q ≃o Σ i, P i × Q where
  toEquiv := Equiv.sigmaProdDistrib P Q
  map_rel_iff' := by
    rintro ⟨⟨i, x₁⟩, y₁⟩ ⟨⟨j, x₂⟩, y₂⟩
    simp only [Equiv.sigmaProdDistrib_apply, Prod.mk_le_mk]
    by_cases hij : i = j
    · subst hij; simp only [Sigma.mk_le_mk_iff, Prod.mk_le_mk]
    · exact iff_of_false (fun h ↦ hij (Sigma.le_def.mp h).1)
        (fun ⟨h, _⟩ ↦ hij (Sigma.le_def.mp h).1)

/-- Underlying equivalence of `OrderIso.sigmaProdDistrib`. -/
lemma _root_.OrderIso.sigmaProdDistrib_toEquiv {ι : Type*} (P : ι → Type*) (Q : Type*)
    [∀ i, LE (P i)] [LE Q] :
    (OrderIso.sigmaProdDistrib P Q).toEquiv = Equiv.sigmaProdDistrib P Q := rfl

@[simp, grind =] lemma _root_.OrderIso.sigmaProdDistrib_apply {ι : Type*} (P : ι → Type*)
    (Q : Type*) [∀ i, LE (P i)] [LE Q] (i : ι) (x : P i) (y : Q) :
    OrderIso.sigmaProdDistrib P Q (⟨i, x⟩, y) = ⟨i, (x, y)⟩ := rfl

@[simp, grind =] lemma _root_.OrderIso.sigmaProdDistrib_symm_apply {ι : Type*} (P : ι → Type*)
    (Q : Type*) [∀ i, LE (P i)] [LE Q] (i : ι) (p : P i × Q) :
    (OrderIso.sigmaProdDistrib P Q).symm ⟨i, p⟩ = (⟨i, p.1⟩, p.2) := rfl

/-- Right distributivity of Cartesian products over binary disjoint sums of relational types:
`(P₀ ⊕ P₁) × Q ≃o (P₀ × Q) ⊕ (P₁ × Q)`. -/
def _root_.OrderIso.sumProdDistrib (P₀ P₁ Q : Type*) [LE P₀] [LE P₁] [LE Q] :
    (P₀ ⊕ P₁) × Q ≃o (P₀ × Q) ⊕ (P₁ × Q) where
  toEquiv := Equiv.sumProdDistrib P₀ P₁ Q
  map_rel_iff' := by rintro ⟨a₁ | b₁, q₁⟩ ⟨a₂ | b₂, q₂⟩ <;> simp [Equiv.sumProdDistrib]

/-- Underlying equivalence of `OrderIso.sumProdDistrib`. -/
lemma _root_.OrderIso.sumProdDistrib_toEquiv (P₀ P₁ Q : Type*) [LE P₀] [LE P₁] [LE Q] :
    (OrderIso.sumProdDistrib P₀ P₁ Q).toEquiv = Equiv.sumProdDistrib P₀ P₁ Q := rfl

@[simp, grind =] lemma _root_.OrderIso.sumProdDistrib_apply_inl (P₀ P₁ Q : Type*)
    [LE P₀] [LE P₁] [LE Q] (x : P₀) (z : Q) :
    OrderIso.sumProdDistrib P₀ P₁ Q (Sum.inl x, z) = Sum.inl (x, z) := rfl

@[simp, grind =] lemma _root_.OrderIso.sumProdDistrib_apply_inr (P₀ P₁ Q : Type*)
    [LE P₀] [LE P₁] [LE Q] (y : P₁) (z : Q) :
    OrderIso.sumProdDistrib P₀ P₁ Q (Sum.inr y, z) = Sum.inr (y, z) := rfl

@[simp, grind =] lemma _root_.OrderIso.sumProdDistrib_symm_apply_inl (P₀ P₁ Q : Type*)
    [LE P₀] [LE P₁] [LE Q] (p : P₀ × Q) :
    (OrderIso.sumProdDistrib P₀ P₁ Q).symm (Sum.inl p) = (Sum.inl p.1, p.2) := rfl

@[simp, grind =] lemma _root_.OrderIso.sumProdDistrib_symm_apply_inr (P₀ P₁ Q : Type*)
    [LE P₀] [LE P₁] [LE Q] (p : P₁ × Q) :
    (OrderIso.sumProdDistrib P₀ P₁ Q).symm (Sum.inr p) = (Sum.inr p.1, p.2) := rfl

/-- Canonical order isomorphism contracting a disjoint sum over a `Unique` index type to its fiber
at `default`: `(Σ i, P i) ≃o P default`. -/
def _root_.OrderIso.uniqueSigma {ι : Type*} (P : ι → Type*) [Unique ι] [∀ i, LE (P i)] :
    (Σ i, P i) ≃o P default where
  toEquiv := Equiv.uniqueSigma P
  map_rel_iff' := by
    let e : (Σ i, P i) ≃ P default := Equiv.uniqueSigma P
    have hsymm : ∀ x : P default, e.symm x = ⟨default, x⟩ := fun _ ↦ rfl
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    obtain rfl : i₁ = default := Unique.eq_default i₁
    obtain rfl : i₂ = default := Unique.eq_default i₂
    change e ⟨default, x₁⟩ ≤ e ⟨default, x₂⟩ ↔ _
    rw [← hsymm x₁, ← hsymm x₂, e.apply_symm_apply, e.apply_symm_apply, hsymm x₁, hsymm x₂,
      Sigma.mk_le_mk_iff]

/-- Underlying equivalence of `OrderIso.uniqueSigma`. -/
lemma _root_.OrderIso.uniqueSigma_toEquiv {ι : Type*} (P : ι → Type*) [Unique ι] [∀ i, LE (P i)] :
    (OrderIso.uniqueSigma P).toEquiv = Equiv.uniqueSigma P := rfl

@[simp, grind =] lemma _root_.OrderIso.uniqueSigma_apply_default {ι : Type*} (P : ι → Type*)
    [Unique ι] [∀ i, LE (P i)] (x : P default) :
    OrderIso.uniqueSigma P ⟨default, x⟩ = x := rfl

@[simp, grind =] lemma _root_.OrderIso.uniqueSigma_symm_apply {ι : Type*} (P : ι → Type*)
    [Unique ι] [∀ i, LE (P i)] (x : P default) :
    (OrderIso.uniqueSigma P).symm x = ⟨default, x⟩ := rfl

end StructuralMaps

/-! ### Poset connectedness and connected-component decomposition -/

section Connectedness

/-- A relational type $(P, \le)$ is *connected* if $P$ cannot be covered by two nonempty subsets
$P_0, P_1 \subseteq P$ such that no element of $P_0$ is comparable with any element of $P_1$. -/
def IsConnectedPoset (P : Type*) [LE P] : Prop :=
  ¬ ∃ P₀ P₁ : Set P, P₀.Nonempty ∧ P₁.Nonempty ∧ P₀ ∪ P₁ = Set.univ ∧
    ∀ x ∈ P₀, ∀ y ∈ P₁, ¬ (x ≤ y ∨ y ≤ x)

/-- Definitional unfolding of `Order.IsConnectedPoset`. -/
lemma isConnectedPoset_def (P : Type*) [LE P] :
    IsConnectedPoset P =
      ¬ ∃ P₀ P₁ : Set P, P₀.Nonempty ∧ P₁.Nonempty ∧ P₀ ∪ P₁ = Set.univ ∧
        ∀ x ∈ P₀, ∀ y ∈ P₁, ¬ (x ≤ y ∨ y ≤ x) := rfl

/-- Subset-partition characterization of `Order.IsConnectedPoset`. -/
@[grind =]
lemma isConnectedPoset_iff {P : Type*} [LE P] :
    IsConnectedPoset P ↔
      ¬ ∃ P₀ P₁ : Set P, P₀.Nonempty ∧ P₁.Nonempty ∧ P₀ ∪ P₁ = Set.univ ∧
        ∀ x ∈ P₀, ∀ y ∈ P₁, ¬ (x ≤ y ∨ y ≤ x) := Iff.rfl

/-- **Comparability-walk characterization of connectedness**: a partial order $P$ is connected if
and only if any two elements $x, y \in P$ are joined by a finite walk in the comparability relation
$(u, v) \mapsto u \le v \lor v \le u$. -/
theorem isConnectedPoset_iff_reflTransGen {P : Type*} [PartialOrder P] :
    IsConnectedPoset P ↔ ∀ x y : P, Relation.ReflTransGen (fun u v ↦ u ≤ v ∨ v ≤ u) x y := by
  rw [isConnectedPoset_iff]
  refine ⟨fun hconn x y ↦ ?_, fun hwalk ⟨P₀, P₁, ⟨x, hx⟩, ⟨y, hy⟩, hcov, hinc⟩ ↦ ?_⟩
  · let P₀ : Set P := {z | Relation.ReflTransGen (fun u v ↦ u ≤ v ∨ v ≤ u) x z}
    by_contra hy
    exact hconn ⟨P₀, P₀ᶜ, ⟨x, .refl⟩, ⟨y, hy⟩, Set.union_compl_self P₀,
      fun u hu v hv huv ↦ hv (Relation.ReflTransGen.tail hu huv)⟩
  · have hmem : ∀ z : P, Relation.ReflTransGen (fun u v ↦ u ≤ v ∨ v ≤ u) x z → z ∈ P₀ := by
      intro z hz
      induction hz with
      | refl => exact hx
      | @tail u v _ huv ih =>
        exact (hcov ▸ Set.mem_univ v).resolve_right fun hv₁ ↦ hinc u ih v hv₁ huv
    exact hinc y (hmem y (hwalk x y)) y hy (Or.inl le_rfl)

/-- A binary disjoint sum $P_0 \oplus P_1$ of nonempty partial orders is never connected. -/
theorem not_isConnectedPoset_sum {P₀ P₁ : Type*} [PartialOrder P₀] [PartialOrder P₁]
    [Nonempty P₀] [Nonempty P₁] : ¬ IsConnectedPoset (P₀ ⊕ P₁) := by
  rw [isConnectedPoset_iff]; push Not
  obtain ⟨a₀⟩ := ‹Nonempty P₀›; obtain ⟨b₀⟩ := ‹Nonempty P₁›
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ⟨Sum.inl a₀, a₀, rfl⟩, ⟨Sum.inr b₀, b₀, rfl⟩, ?_,
    ?_⟩
  · ext z; cases z with
    | inl a => exact iff_of_true (Or.inl ⟨a, rfl⟩) trivial
    | inr b => exact iff_of_true (Or.inr ⟨b, rfl⟩) trivial
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; exact ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩

private lemma isConnectedPoset_of_orderIso {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q)
    (hQ : IsConnectedPoset Q) : IsConnectedPoset P := by
  rw [isConnectedPoset_iff] at hQ ⊢
  rintro ⟨P₀, P₁, h₀, h₁, hcov, hinc⟩
  refine hQ ⟨e '' P₀, e '' P₁, h₀.image e, h₁.image e, ?_, ?_⟩
  · rw [← Set.image_union, hcov, Set.image_univ_of_surjective e.surjective]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (hxy | hyx)
    · exact hinc x hx y hy (Or.inl (e.le_iff_le.mp hxy))
    · exact hinc x hx y hy (Or.inr (e.le_iff_le.mp hyx))

/-- Order-isomorphic partial orders are simultaneously connected or disconnected. -/
theorem _root_.OrderIso.isConnectedPoset_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsConnectedPoset P ↔ IsConnectedPoset Q :=
  ⟨isConnectedPoset_of_orderIso e.symm, isConnectedPoset_of_orderIso e⟩

/-- Poset connectedness is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem isConnectedPoset_orderDual_iff {P : Type*} [PartialOrder P] :
    IsConnectedPoset Pᵒᵈ ↔ IsConnectedPoset P := by
  rw [isConnectedPoset_iff, isConnectedPoset_iff]
  exact ⟨fun h ⟨P₀, P₁, ⟨x, hx⟩, ⟨y, hy⟩, hcov, hinc⟩ ↦
      h ⟨OrderDual.ofDual ⁻¹' P₀, OrderDual.ofDual ⁻¹' P₁, ⟨OrderDual.toDual x, hx⟩,
        ⟨OrderDual.toDual y, hy⟩, by rw [← Set.preimage_union, hcov, Set.preimage_univ],
        fun _ hx' _ hy' hxy ↦ hinc _ hx' _ hy' hxy.symm⟩,
    fun h ⟨P₀, P₁, ⟨x, hx⟩, ⟨y, hy⟩, hcov, hinc⟩ ↦
      h ⟨OrderDual.toDual ⁻¹' P₀, OrderDual.toDual ⁻¹' P₁, ⟨OrderDual.ofDual x, hx⟩,
        ⟨OrderDual.ofDual y, hy⟩, by rw [← Set.preimage_union, hcov, Set.preimage_univ],
        fun _ hx' _ hy' hxy ↦ hinc _ hx' _ hy' hxy.symm⟩⟩

/-- **Disjoint-sum indecomposability characterization of connectedness**: a partial order $P$ is
connected if and only if $P$ is not order-isomorphic to a binary disjoint sum $Q_0 \oplus Q_1$ of
nonempty partial orders. -/
theorem isConnectedPoset_iff_not_orderIso_sum {P : Type u} [PartialOrder P] :
    IsConnectedPoset P ↔
      ¬ ∃ (Q₀ Q₁ : Type u) (_ : PartialOrder Q₀) (_ : PartialOrder Q₁),
        Nonempty Q₀ ∧ Nonempty Q₁ ∧ Nonempty (P ≃o Q₀ ⊕ Q₁) := by
  refine ⟨fun hconn ⟨Q₀, Q₁, hpo₀, hpo₁, hne₀, hne₁, ⟨e⟩⟩ ↦
    @not_isConnectedPoset_sum Q₀ Q₁ hpo₀ hpo₁ hne₀ hne₁ (e.isConnectedPoset_iff.mp hconn),
    fun hnsum ↦ ?_⟩
  by_contra hnot
  rw [isConnectedPoset_iff] at hnot; push Not at hnot
  obtain ⟨P₀, P₁, h₀, h₁, hcov, hinc⟩ := hnot
  classical
  have hmem₁ : ∀ x : P, x ∉ P₀ → x ∈ P₁ := fun x hx₀ ↦ (hcov ▸ Set.mem_univ x).resolve_left hx₀
  have hdisj : ∀ {y : P}, y ∈ P₁ → y ∉ P₀ := fun hy₁ hy₀ ↦ (hinc _ hy₀ _ hy₁).1 le_rfl
  let e : (↥P₀ ⊕ ↥P₁) ≃o P :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ P₀ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hmem₁ x hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · simp only [Sum.elim_inl, hx, ↓reduceDIte]
        · simp only [Sum.elim_inr, hdisj hy, ↓reduceDIte]
      right_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      map_rel_iff' := by
        rintro (⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩) (⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩)
        · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.inl_le_inl_iff, Subtype.mk_le_mk]
        · exact iff_of_false (fun h ↦ (hinc x₁ hx₁ y₂ hy₂).1 h) Sum.not_inl_le_inr
        · exact iff_of_false (fun h ↦ (hinc x₂ hx₂ y₁ hy₁).2 h) Sum.not_inr_le_inl
        · simp only [Equiv.coe_fn_mk, Sum.elim_inr, Sum.inr_le_inr_iff, Subtype.mk_le_mk] }
  exact hnsum ⟨↥P₀, ↥P₁, inferInstance, inferInstance, h₀.to_subtype, h₁.to_subtype, ⟨e.symm⟩⟩

/-- Every subsingleton partial order (empty or singleton) is connected. -/
theorem isConnectedPoset_of_subsingleton (P : Type*) [PartialOrder P] [Subsingleton P] :
    IsConnectedPoset P :=
  isConnectedPoset_iff_reflTransGen.mpr fun x y ↦ Subsingleton.elim x y ▸ .refl

/-- Every partial order admitting a least element (`IsBot`) is connected. -/
theorem isConnectedPoset_of_exists_isBot {P : Type*} [PartialOrder P] (h : ∃ b : P, IsBot b) :
    IsConnectedPoset P :=
  let ⟨_, hb⟩ := h
  isConnectedPoset_iff_reflTransGen.mpr fun x y ↦ .tail (.single (Or.inr (hb x))) (Or.inl (hb y))

/-- Every partial order equipped with `OrderBot` is connected. -/
theorem isConnectedPoset_of_orderBot (P : Type*) [PartialOrder P] [OrderBot P] :
    IsConnectedPoset P := isConnectedPoset_of_exists_isBot ⟨⊥, isBot_bot⟩

/-- Every partial order admitting a greatest element (`IsTop`) is connected. -/
theorem isConnectedPoset_of_exists_isTop {P : Type*} [PartialOrder P] (h : ∃ t : P, IsTop t) :
    IsConnectedPoset P :=
  let ⟨_, ht⟩ := h
  isConnectedPoset_iff_reflTransGen.mpr fun x y ↦ .tail (.single (Or.inl (ht x))) (Or.inr (ht y))

/-- Every partial order equipped with `OrderTop` is connected. -/
theorem isConnectedPoset_of_orderTop (P : Type*) [PartialOrder P] [OrderTop P] :
    IsConnectedPoset P := isConnectedPoset_of_exists_isTop ⟨⊤, isTop_top⟩

/-- Adjoining a top element yields a connected partial order `WithTop P`. -/
theorem isConnectedPoset_withTop (P : Type*) [PartialOrder P] : IsConnectedPoset (WithTop P) :=
  isConnectedPoset_of_orderTop (WithTop P)

/-- Adjoining a bottom element yields a connected partial order `WithBot P`. -/
theorem isConnectedPoset_withBot (P : Type*) [PartialOrder P] : IsConnectedPoset (WithBot P) :=
  isConnectedPoset_of_orderBot (WithBot P)

/-- **Connected-component decomposition**: every finite nonempty partial order $P$ decomposes
order-isomorphically as a finite disjoint sum $\Sigma_{i : \mathrm{Fin}\,n} C_i$ of $n \ge 1$
finite nonempty connected partial orders. -/
theorem exists_orderIso_sigma_connected (P : Type u) [PartialOrder P] [Finite P] [Nonempty P] :
    ∃ (n : ℕ) (_ : NeZero n) (C : Fin n → Type u) (_ : ∀ i, PartialOrder (C i))
      (_ : ∀ i, Finite (C i)) (_ : ∀ i, Nonempty (C i)),
      (∀ i, IsConnectedPoset (C i)) ∧ Nonempty (P ≃o Σ i, C i) := by
  classical
  let s : Setoid P :=
    { r := Relation.ReflTransGen (fun u v : P ↦ u ≤ v ∨ v ≤ u)
      iseqv :=
        { refl := fun _ ↦ .refl
          symm := fun h ↦ by
            induction h with
            | refl => exact .refl
            | tail _ huv ih => exact Relation.ReflTransGen.head huv.symm ih
          trans := fun h₁ h₂ ↦ h₁.trans h₂ } }
  let Q : Type u := Quotient s
  have : Fintype Q := Fintype.ofFinite Q
  have : Nonempty Q := Nonempty.map (Quotient.mk s) ‹_›
  let n : ℕ := Fintype.card Q
  have hn : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let e : Fin n ≃ Q := (Fintype.equivFin Q).symm
  let C : Fin n → Type u := fun i ↦ {x : P // Quotient.mk s x = e i}
  have hne : ∀ i : Fin n, Nonempty (C i) := fun i ↦
    let ⟨x, hx⟩ := Quotient.exists_rep (e i); ⟨⟨x, hx⟩⟩
  let iso : (Σ i, C i) ≃o P :=
    { toFun := fun p ↦ p.2.val
      invFun := fun x ↦ ⟨e.symm (Quotient.mk s x), ⟨x, (e.apply_symm_apply _).symm⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ ↦ by
        have hi : e.symm (Quotient.mk s x) = i := by rw [hx, e.symm_apply_apply]
        cases hi; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩
        refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
        · have hq : Quotient.mk s x = Quotient.mk s y :=
            Quotient.sound (Relation.ReflTransGen.single (Or.inl hxy))
          have hij : i = j := e.injective (hx.symm.trans (hq.trans hy))
          subst hij; exact Sigma.mk_le_mk_iff.mpr hxy
        · rcases Sigma.le_def.mp h with ⟨heq, hle⟩
          dsimp only at heq hle; subst heq; exact hle }
  have hconn : ∀ i : Fin n, IsConnectedPoset (C i) := fun i ↦ by
    refine isConnectedPoset_iff_reflTransGen.mpr fun a b ↦ ?_
    suffices ∀ z : P, s.r a.val z → ∀ hz : Quotient.mk s z = e i,
        Relation.ReflTransGen (fun u v : C i ↦ u ≤ v ∨ v ≤ u) a ⟨z, hz⟩ from
      this b.val (Quotient.exact (a.property.trans b.property.symm)) b.property
    intro z hwalk
    induction hwalk with
    | refl => intro hz; have heq : (⟨a.val, hz⟩ : C i) = a := Subtype.ext rfl; rw [heq]
    | tail hw huv ih => exact fun _ ↦ .tail (ih ((Quotient.sound hw).symm.trans a.property)) huv
  exact ⟨n, hn, C, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hne, hconn, ⟨iso.symm⟩⟩

end Connectedness

/-! ### Hiraguchi's lexicographic sum formula, disjoint sums, and top/bottom invariance -/

section Hiraguchi

/-- **Hiraguchi's lexicographic sum formula**: for a finite nonempty index poset $\iota$ and a
family $(Q_i)_{i \in \iota}$ of finite nonempty posets,
$\dim(\Sigma_{\mathrm{lex}}\, i,\, Q_i) =
\max\bigl(\dim(\iota),\, \sup_{i \in \iota} \dim(Q_i)\bigr)$. -/
theorem posetDim_sigmaLex {ι : Type*} [PartialOrder ι] [Finite ι] [Nonempty ι]
    {Q : ι → Type*} [∀ i, PartialOrder (Q i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] :
    posetDim (Σₗ i, Q i) = max (posetDim ι) (⨆ i, posetDim (Q i)) := by
  set d := max (posetDim ι) (⨆ i, posetDim (Q i))
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have hdim_base : posetDim ι ≤ d := le_max_left _ _
    have hdim_fiber : ∀ i : ι, posetDim (Q i) ≤ d := fun i ↦
      (le_ciSup (f := fun j ↦ posetDim (Q j)) (Set.finite_range _).bddAbove i).trans
        (le_max_right _ _)
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · rw [hd0] at hdim_base hdim_fiber ⊢
      have : Subsingleton ι := posetDim_eq_zero_iff.mp (Nat.le_zero.mp hdim_base)
      have hsubQ : ∀ i, Subsingleton (Q i) := fun i ↦
        posetDim_eq_zero_iff.mp (Nat.le_zero.mp (hdim_fiber i))
      have : Subsingleton (Σₗ i, Q i) := ⟨fun p₁ p₂ ↦ by
        induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
        exact congrArg (fun w : Q i₁ ↦ (toLex (⟨i₁, w⟩ : Σ i, Q i)))
          ((hsubQ i₁).elim x₁ x₂)⟩
      exact Nat.le_zero.mpr (posetDim_of_subsingleton _)
    · obtain ⟨L, hL⟩ := posetDim_le_iff_exists_isRealizer.mp hdim_base
      have hexM : ∀ i : ι, ∃ M : Fin d → Q i → Q i → Prop, IsRealizer M := fun i ↦
        posetDim_le_iff_exists_isRealizer.mp (hdim_fiber i)
      choose M hM using hexM
      let L_lex : Fin d → (Σₗ i, Q i) → (Σₗ i, Q i) → Prop := fun r p₁ p₂ ↦
        (L r (ofLex p₁).1 (ofLex p₂).1 ∧ (ofLex p₁).1 ≠ (ofLex p₂).1) ∨
          ∃ h : (ofLex p₁).1 = (ofLex p₂).1, M (ofLex p₂).1 r (h ▸ (ofLex p₁).2) (ofLex p₂).2
      refine posetDim_le_iff_exists_isRealizer.mpr ⟨L_lex,
        IsRealizer.of_forall_isLinearOrder (fun r ↦ ?_) (fun p₁ p₂ ↦ ?_)⟩
      · refine
          { refl := fun p ↦ Or.inr ⟨rfl, ((hM (ofLex p).1).isLinearOrder r).refl (ofLex p).2⟩
            trans := fun p₁ p₂ p₃ h₁₂ h₂₃ ↦ ?_
            antisymm := fun p₁ p₂ h₁₂ h₂₁ ↦ ?_
            total := fun p₁ p₂ ↦ ?_ }
        · induction p₁ using Lex.rec with | h p₁ =>
          induction p₂ using Lex.rec with | h p₂ =>
          induction p₃ using Lex.rec with | h p₃ =>
          obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂; obtain ⟨i₃, x₃⟩ := p₃
          rcases h₁₂ with ⟨hij, hne_ij⟩ | ⟨heq_ij, hxy⟩ <;>
            rcases h₂₃ with ⟨hjk, hne_jk⟩ | ⟨heq_jk, hyz⟩
          · exact Or.inl ⟨(hL.isLinearOrder r).trans _ _ _ hij hjk, fun hik ↦
              hne_ij ((hL.isLinearOrder r).antisymm _ _ hij (hik ▸ hjk))⟩
          · dsimp only [ofLex_toLex] at hij hne_ij heq_jk ⊢; subst heq_jk
            exact Or.inl ⟨hij, hne_ij⟩
          · dsimp only [ofLex_toLex] at heq_ij hjk hne_jk ⊢; subst heq_ij
            exact Or.inl ⟨hjk, hne_jk⟩
          · dsimp only [ofLex_toLex] at heq_ij hxy heq_jk hyz ⊢
            subst heq_ij; subst heq_jk
            exact Or.inr ⟨rfl, ((hM i₁).isLinearOrder r).trans x₁ x₂ x₃ hxy hyz⟩
        · induction p₁ using Lex.rec with | h p₁ =>
          induction p₂ using Lex.rec with | h p₂ =>
          obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
          rcases h₁₂ with ⟨hij, hne⟩ | ⟨heq, hxy⟩
          · rcases h₂₁ with ⟨hji, _⟩ | ⟨heq, _⟩
            · exact absurd ((hL.isLinearOrder r).antisymm i₁ i₂ hij hji) hne
            · exact absurd heq.symm hne
          · dsimp only [ofLex_toLex] at heq hxy; subst heq
            rcases h₂₁ with ⟨_, hne⟩ | ⟨heq', hyx⟩
            · exact absurd rfl hne
            · dsimp only [ofLex_toLex] at heq' hyx
              exact congrArg (fun w : Q i₁ ↦ (toLex (⟨i₁, w⟩ : Σ i, Q i)))
                (((hM i₁).isLinearOrder r).antisymm x₁ x₂ hxy hyx)
        · induction p₁ using Lex.rec with | h p₁ =>
          induction p₂ using Lex.rec with | h p₂ =>
          obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
          change ((L r i₁ i₂ ∧ i₁ ≠ i₂) ∨ ∃ h : i₁ = i₂, M i₂ r (h ▸ x₁) x₂) ∨
            ((L r i₂ i₁ ∧ i₂ ≠ i₁) ∨ ∃ h : i₂ = i₁, M i₁ r (h ▸ x₂) x₁)
          by_cases hij : i₁ = i₂
          · subst hij
            exact (((hM i₁).isLinearOrder r).total x₁ x₂).imp
              (fun h ↦ Or.inr ⟨rfl, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
          · exact ((hL.isLinearOrder r).total i₁ i₂).imp
              (fun h ↦ Or.inl ⟨h, hij⟩) (fun h ↦ Or.inl ⟨h, Ne.symm hij⟩)
      · induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        rw [Sigma.Lex.le_def]
        refine ⟨fun hle r ↦ ?_, fun hall ↦ ?_⟩
        · rcases hle with hlt | ⟨heq, hxy⟩
          · exact Or.inl ⟨hL.le_of_le r (le_of_lt hlt), hlt.ne⟩
          · exact Or.inr ⟨heq, (hM _).le_of_le r hxy⟩
        · have hi : i₁ ≤ i₂ := hL.le_iff.mpr fun r ↦ by
            rcases hall r with ⟨hij, _⟩ | ⟨heq, _⟩
            · exact hij
            · dsimp only [ofLex_toLex] at heq; exact heq ▸ (hL.isLinearOrder r).refl i₁
          by_cases hij : i₁ = i₂
          · subst hij
            refine Or.inr ⟨rfl, (hM i₁).le_iff.mpr fun r ↦ ?_⟩
            rcases hall r with ⟨_, hne⟩ | ⟨_, hxy⟩
            · exact absurd rfl hne
            · exact hxy
          · exact Or.inl (lt_of_le_of_ne hi hij)
  · exact (OrderEmbedding.sigmaLexSection fun i ↦ Classical.arbitrary (Q i)).posetDim_le
  · exact ciSup_le fun i ↦ (OrderEmbedding.sigmaLexMk i).posetDim_le

/-- **Hiraguchi's lexicographic sum formula over `Fin n`**: for $n \ge 1$ and finite nonempty
posets $Q_0, \dots, Q_{n-1}$,
$\dim(\Sigma_{\mathrm{lex}}\, i : \mathrm{Fin}\,n,\, Q_i) =
\max\bigl(\dim(\mathrm{Fin}\,n),\, \sup_{i < n} \dim(Q_i)\bigr)$. -/
theorem posetDim_sigmaLex_fin {n : ℕ} [NeZero n] {Q : Fin n → Type*}
    [∀ i, PartialOrder (Q i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] :
    posetDim (Σₗ i, Q i) = max (posetDim (Fin n)) (Finset.univ.sup fun i ↦ posetDim (Q i)) := by
  rw [posetDim_sigmaLex]
  congr 1
  exact le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup (f := fun j ↦ posetDim (Q j)) (Finset.mem_univ i))
    (Finset.sup_le fun i _ ↦ le_ciSup (f := fun j ↦ posetDim (Q j)) (Set.finite_range _).bddAbove i)

private def BoolSumFiber (P₀ : Type u) (P₁ : Type v) : Bool → Type (max u v)
  | false => ULift.{v} P₀
  | true => ULift.{u} P₁

private instance instPartialOrderBoolSumFiber {P₀ : Type u} {P₁ : Type v}
    [PartialOrder P₀] [PartialOrder P₁] : ∀ b, PartialOrder (BoolSumFiber P₀ P₁ b)
  | false => inferInstanceAs (PartialOrder (ULift.{v} P₀))
  | true => inferInstanceAs (PartialOrder (ULift.{u} P₁))

private instance instFiniteBoolSumFiber {P₀ : Type u} {P₁ : Type v}
    [Finite P₀] [Finite P₁] : ∀ b, Finite (BoolSumFiber P₀ P₁ b)
  | false => inferInstanceAs (Finite (ULift.{v} P₀))
  | true => inferInstanceAs (Finite (ULift.{u} P₁))

private instance instNonemptyBoolSumFiber {P₀ : Type u} {P₁ : Type v}
    [Nonempty P₀] [Nonempty P₁] : ∀ b, Nonempty (BoolSumFiber P₀ P₁ b)
  | false => inferInstanceAs (Nonempty (ULift.{v} P₀))
  | true => inferInstanceAs (Nonempty (ULift.{u} P₁))

/-- **Order dimension of a binary ordinal sum**: for finite nonempty partial orders $P_0$ and $P_1$,
$\dim(P_0 \oplus_{\mathrm{lex}} P_1) = \max\bigl(1, \max(\dim(P_0), \dim(P_1))\bigr)$. -/
theorem posetDim_sumLex {P₀ : Type u} {P₁ : Type v} [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
    [PartialOrder P₁] [Finite P₁] [Nonempty P₁] :
    posetDim (P₀ ⊕ₗ P₁) = max 1 (max (posetDim P₀) (posetDim P₁)) := by
  let Q := BoolSumFiber P₀ P₁
  let e₀ : Q false ≃o P₀ := ULift.orderIso
  let e₁ : Q true ≃o P₁ := ULift.orderIso
  let e : (Σₗ b : Bool, Q b) ≃o P₀ ⊕ₗ P₁ :=
    (OrderIso.boolSigmaLexSumLex Q).trans (OrderIso.sumLexCongr e₀ e₁)
  rw [← e.posetDim_eq, posetDim_sigmaLex, posetDim_bool]; congr 1
  have hfalse : posetDim (Q false) = posetDim P₀ := e₀.posetDim_eq
  have htrue : posetDim (Q true) = posetDim P₁ := e₁.posetDim_eq
  refine le_antisymm (ciSup_le fun b ↦ ?_) (max_le ?_ ?_)
  · cases b
    · exact hfalse.trans_le (le_max_left _ _)
    · exact htrue.trans_le (le_max_right _ _)
  · exact hfalse.symm.trans_le
      (le_ciSup (f := fun b ↦ posetDim (Q b)) (Set.finite_range _).bddAbove false)
  · exact htrue.symm.trans_le
      (le_ciSup (f := fun b ↦ posetDim (Q b)) (Set.finite_range _).bddAbove true)

/-- When at least one summand of a binary ordinal sum of finite nonempty posets is nontrivial,
$\dim(P_0 \oplus_{\mathrm{lex}} P_1) = \max\bigl(\dim(P_0), \dim(P_1)\bigr)$. -/
theorem posetDim_sumLex_of_nontrivial {P₀ P₁ : Type*} [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
    [PartialOrder P₁] [Finite P₁] [Nonempty P₁] (h : Nontrivial P₀ ∨ Nontrivial P₁) :
    posetDim (P₀ ⊕ₗ P₁) = max (posetDim P₀) (posetDim P₁) := by
  rw [posetDim_sumLex]
  rcases h with h₀ | h₁
  · exact max_eq_right ((Nat.succ_le_of_lt (posetDim_pos_iff.mpr h₀)).trans (le_max_left _ _))
  · exact max_eq_right ((Nat.succ_le_of_lt (posetDim_pos_iff.mpr h₁)).trans (le_max_right _ _))

/-! ### Dimension of antichains and finite disjoint sums -/

private def sigmaEquivSigmaLexUnit {ι : Type*} (P : ι → Type*) [∀ i, LE (P i)] :
    (Σ i, P i) ≃o Σₗ a : (Σ _ : ι, Unit), P a.1 where
  toFun p := toLex ⟨⟨p.1, ()⟩, p.2⟩
  invFun q := ⟨(ofLex q).1.1, (ofLex q).2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv q := by induction q using Lex.rec with | h q => obtain ⟨⟨_, ⟨⟩⟩, _⟩ := q; rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    change (toLex (⟨⟨i, ()⟩, x⟩ : Σ a : (Σ _ : ι, Unit), P a.1)) ≤
      toLex ⟨⟨j, ()⟩, y⟩ ↔ (⟨i, x⟩ : Σ k, P k) ≤ ⟨j, y⟩
    rw [Sigma.Lex.le_def, Sigma.le_def]; dsimp only [ofLex_toLex]
    by_cases hij : i = j
    · subst hij
      refine ⟨fun h ↦ ?_, fun ⟨_, hxy⟩ ↦ Or.inr ⟨rfl, hxy⟩⟩
      rcases h with hlt | ⟨h, hxy⟩
      · exact absurd hlt (lt_irrefl _)
      · have hrfl : h = rfl := rfl; rw [hrfl] at hxy; exact ⟨rfl, hxy⟩
    · refine iff_of_false ?_ (fun ⟨heq, _⟩ ↦ hij heq)
      rintro (hlt | ⟨heq, _⟩)
      · exact hij (Sigma.lt_def.mp hlt).1
      · exact hij (Sigma.mk.inj_iff.mp heq).1

/-- The $n$-element antichain $\Sigma_{i : \mathrm{Fin}\,n} \mathrm{PUnit}$ has order dimension $2$
whenever $n \ge 2$. -/
theorem posetDim_sigma_punit {n : ℕ} (hn : 2 ≤ n) :
    posetDim (Σ _ : Fin n, PUnit) = 2 := by
  refine le_antisymm (posetDim_le_iff_nonempty_orderEmbedding_nat.mpr ⟨?_⟩) ?_
  · refine OrderEmbedding.ofMapLEIff (fun p ↦ ![p.1.val, n - 1 - p.1.val]) fun ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ ↦ ?_
    rw [Pi.le_def, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl : i = j := Fin.ext (by omega); exact le_rfl
    · rcases Sigma.le_def.mp h with ⟨heq, -⟩
      dsimp only at heq; subst heq; exact ⟨le_rfl, le_rfl⟩
  · refine two_le_posetDim_iff.mpr ⟨⟨⟨0, by omega⟩, PUnit.unit⟩, ⟨⟨1, by omega⟩, PUnit.unit⟩,
      fun h ↦ ?_, fun h ↦ ?_⟩
    · have heq : (0 : ℕ) = 1 := congrArg Fin.val (Sigma.le_def.mp h).1; omega
    · have heq : (1 : ℕ) = 0 := congrArg Fin.val (Sigma.le_def.mp h).1; omega

/-- Every finite nontrivial antichain (a finite partial order with $|A| \ge 2$ whose order is
equality) has order dimension $2$. -/
theorem posetDim_of_forall_le_imp_eq {A : Type*} [PartialOrder A] [Finite A] [Nontrivial A]
    (hanti : ∀ x y : A, x ≤ y → x = y) : posetDim A = 2 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let iso : A ≃o Σ _ : Fin (Fintype.card A), Unit :=
    { toFun := fun x ↦ ⟨eA x, ()⟩
      invFun := fun p ↦ eA.symm p.1
      left_inv := eA.symm_apply_apply
      right_inv := fun ⟨i, ⟨⟩⟩ ↦
        congrArg (fun j ↦ (⟨j, ()⟩ : Σ _ : Fin (Fintype.card A), Unit)) (eA.apply_symm_apply i)
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by obtain rfl : x = y := eA.injective (Sigma.le_def.mp h).1; exact le_rfl,
         fun h ↦ by obtain rfl : x = y := hanti x y h; exact le_rfl⟩ }
  exact iso.posetDim_eq.trans (posetDim_sigma_punit Fintype.one_lt_card)

/-- **Order dimension of a finite disjoint sum ($n \ge 2$)**: for $n \ge 2$ and finite nonempty
partial orders $P_0, \dots, P_{n-1}$,
$\dim\bigl(\Sigma_{i : \mathrm{Fin}\,n} P_i\bigr) = \max\bigl(2, \sup_{i < n} \dim(P_i)\bigr)$. -/
theorem posetDim_sigma_of_two_le {n : ℕ} (hn : 2 ≤ n) {P : Fin n → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] :
    posetDim (Σ i, P i) = max 2 (Finset.univ.sup fun i ↦ posetDim (P i)) := by
  have : NeZero n := ⟨by omega⟩
  rw [(sigmaEquivSigmaLexUnit P).posetDim_eq, posetDim_sigmaLex, posetDim_sigma_punit hn]
  congr 1
  exact le_antisymm
    (ciSup_le fun a ↦ Finset.le_sup (f := fun i ↦ posetDim (P i)) (Finset.mem_univ a.1))
    (Finset.sup_le fun i _ ↦
      le_ciSup (f := fun a : (Σ _ : Fin n, Unit) ↦ posetDim (P a.1))
        (Set.finite_range _).bddAbove ⟨i, ()⟩)

/-- **Order dimension of a nonempty finite disjoint sum of dimension $\ge 2$**: for $n \ge 1$ and
finite nonempty partial orders $P_0, \dots, P_{n-1}$ satisfying
$2 \le \dim\bigl(\Sigma_{i : \mathrm{Fin}\,n} P_i\bigr)$,
$\dim\bigl(\Sigma_{i : \mathrm{Fin}\,n} P_i\bigr) = \max\bigl(2, \sup_{i < n} \dim(P_i)\bigr)$. -/
theorem posetDim_sigma_of_two_le_posetDim {n : ℕ} [NeZero n] {P : Fin n → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (hdim : 2 ≤ posetDim (Σ i, P i)) :
    posetDim (Σ i, P i) = max 2 (Finset.univ.sup fun i ↦ posetDim (P i)) := by
  rcases eq_or_lt_of_le (NeZero.one_le : 1 ≤ n) with heq | hlt
  · subst heq
    have hiso : posetDim (Σ i : Fin 1, P i) = posetDim (P 0) :=
      (OrderIso.uniqueSigma P).posetDim_eq
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦ posetDim (P i)) = posetDim (P 0) := by
      have h0 : (default : Fin 1) = 0 := rfl
      rw [Finset.univ_unique, h0, Finset.sup_singleton]
    rw [hiso] at hdim ⊢; rw [hsup]; exact (max_eq_right hdim).symm
  · exact posetDim_sigma_of_two_le hlt

/-- If a finite nonempty disjoint sum $\Sigma_{i : \mathrm{Fin}\,n} P_i$ ($n \ge 1$) of finite
nonempty posets has dimension at least $3$, some summand $P_i$ attains the full dimension
$\dim(P_i) = \dim\bigl(\Sigma_j P_j\bigr)$. -/
theorem exists_posetDim_eq_of_three_le_posetDim_sigma {n : ℕ} [NeZero n] {P : Fin n → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (hdim : 3 ≤ posetDim (Σ i, P i)) :
    ∃ i : Fin n, posetDim (P i) = posetDim (Σ j, P j) := by
  have hformula := posetDim_sigma_of_two_le_posetDim (P := P) (by omega)
  have hsup : (Finset.univ.sup fun i ↦ posetDim (P i)) = posetDim (Σ j, P j) := by omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin n ↦ posetDim (P i))
  exact ⟨i, hi.symm.trans hsup⟩

/-- **Order dimension of a binary disjoint sum**: for finite nonempty partial orders $P_0$ and
$P_1$, $\dim(P_0 \oplus P_1) = \max\bigl(2, \max(\dim(P_0), \dim(P_1))\bigr)$. -/
theorem posetDim_sum (P₀ : Type u) (P₁ : Type v) [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
    [PartialOrder P₁] [Finite P₁] [Nonempty P₁] :
    posetDim (P₀ ⊕ P₁) = max 2 (max (posetDim P₀) (posetDim P₁)) := by
  let Q := BoolSumFiber P₀ P₁
  let eSumBool : (P₀ ⊕ P₁) ≃o Σ b : Bool, Q b :=
    { toFun := Sum.elim (fun x ↦ ⟨false, ULift.up x⟩) (fun y ↦ ⟨true, ULift.up y⟩)
      invFun := fun | ⟨false, x⟩ => Sum.inl x.down | ⟨true, y⟩ => Sum.inr y.down
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨_ | _, ⟨_⟩⟩ <;> rfl
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · dsimp only [Equiv.coe_fn_mk, Sum.elim_inl]
          exact Sigma.mk_le_mk_iff.trans (Sum.inl_le_inl_iff (α := P₀) (β := P₁)).symm
        · exact iff_of_false (fun h ↦ Bool.false_ne_true (Sigma.le_def.mp h).1) Sum.not_inl_le_inr
        · exact iff_of_false (fun h ↦ Bool.false_ne_true (Sigma.le_def.mp h).1.symm)
            Sum.not_inr_le_inl
        · dsimp only [Equiv.coe_fn_mk, Sum.elim_inr]
          exact Sigma.mk_le_mk_iff.trans (Sum.inr_le_inr_iff (α := P₀) (β := P₁)).symm }
  let P : Fin 2 → Type (max u v) := fun i ↦ Q (finTwoEquiv i)
  let eBoolFin : (Σ b : Bool, Q b) ≃o Σ i : Fin 2, P i :=
    OrderIso.sigmaCongr finTwoEquiv.symm fun b ↦
      OrderIso.castFiber Q (finTwoEquiv.apply_symm_apply b).symm
  rw [(eSumBool.trans eBoolFin).posetDim_eq, posetDim_sigma_of_two_le (le_refl 2)]
  congr 1
  let e₀ : P 0 ≃o P₀ := ULift.orderIso
  let e₁ : P 1 ≃o P₁ := ULift.orderIso
  have h0 : posetDim (P 0) = posetDim P₀ := e₀.posetDim_eq
  have h1 : posetDim (P 1) = posetDim P₁ := e₁.posetDim_eq
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le ?_ ?_)
  · by_cases hi : i = 0
    · subst hi; exact h0.trans_le (le_max_left _ _)
    · have hi1 : i = 1 := by omega
      subst hi1; exact h1.trans_le (le_max_right _ _)
  · exact h0.symm.trans_le (Finset.le_sup (f := fun i ↦ posetDim (P i)) (Finset.mem_univ 0))
  · exact h1.symm.trans_le (Finset.le_sup (f := fun i ↦ posetDim (P i)) (Finset.mem_univ 1))

end Hiraguchi

/-! ### Top and bottom invariance and singleton sharpness -/

section ExtremalAdjunctions

/-- **Top-adjunction invariance**: for every finite nontrivial partial order $P$ ($|P| > 1$),
adjoining a new greatest element preserves order dimension: $\dim(P^+) = \dim(P)$. -/
@[simp]
theorem posetDim_withTop_of_nontrivial (P : Type*) [PartialOrder P] [Finite P] [Nontrivial P] :
    posetDim (WithTop P) = posetDim P := by
  rw [(WithTop.orderIsoSumLexPUnit.{_, 0} (α := P)).posetDim_eq, posetDim_sumLex,
    posetDim_of_subsingleton Unit]
  have hpos : 0 < posetDim P := posetDim_pos_iff.mpr ‹_›
  omega

/-- **Bottom-adjunction invariance**: for every finite nontrivial partial order $P$ ($|P| > 1$),
adjoining a new least element preserves order dimension: $\dim(P_+) = \dim(P)$. -/
@[simp]
theorem posetDim_withBot_of_nontrivial (P : Type*) [PartialOrder P] [Finite P] [Nontrivial P] :
    posetDim (WithBot P) = posetDim P := by
  rw [(WithBot.orderIsoPUnitSumLex.{_, 0} (α := P)).posetDim_eq, posetDim_sumLex,
    posetDim_of_subsingleton Unit]
  have hpos : 0 < posetDim P := posetDim_pos_iff.mpr ‹_›
  omega

/-- **Two-sided adjunction invariance (`WithBot (WithTop P)`)**: for every finite nontrivial
partial order $P$, adjoining a new top and a new bottom element preserves order dimension:
$\dim\bigl((P^+)_+\bigr) = \dim(P)$. -/
theorem posetDim_withBot_withTop_of_nontrivial (P : Type*) [PartialOrder P] [Finite P]
    [Nontrivial P] : posetDim (WithBot (WithTop P)) = posetDim P := by simp

/-- **Two-sided adjunction invariance (`WithTop (WithBot P)`)**: for every finite nontrivial
partial order $P$, adjoining a new bottom and a new top element preserves order dimension:
$\dim\bigl((P_+)^+\bigr) = \dim(P)$. -/
theorem posetDim_withTop_withBot_of_nontrivial (P : Type*) [PartialOrder P] [Finite P]
    [Nontrivial P] : posetDim (WithTop (WithBot P)) = posetDim P := by simp

/-- **Singleton sharpness for `WithTop`**: for any nonempty subsingleton partial order $P$
($|P| = 1$), $\dim(\mathrm{WithTop}\, P) = 1$. -/
theorem posetDim_withTop_of_subsingleton (P : Type*) [PartialOrder P] [Nonempty P]
    [Subsingleton P] : posetDim (WithTop P) = 1 := by
  rw [(WithTop.orderIsoSumLexPUnit.{_, 0} (α := P)).posetDim_eq, posetDim_sumLex,
    posetDim_of_subsingleton P, posetDim_of_subsingleton Unit]
  rfl

/-- **Singleton sharpness for `WithBot`**: for any nonempty subsingleton partial order $P$
($|P| = 1$), $\dim(\mathrm{WithBot}\, P) = 1$. -/
theorem posetDim_withBot_of_subsingleton (P : Type*) [PartialOrder P] [Nonempty P]
    [Subsingleton P] : posetDim (WithBot P) = 1 := by
  rw [(WithBot.orderIsoPUnitSumLex.{_, 0} (α := P)).posetDim_eq, posetDim_sumLex,
    posetDim_of_subsingleton P, posetDim_of_subsingleton Unit]
  rfl

/-- Strict jump witness showing that `[Nontrivial P]` in `posetDim_withTop_of_nontrivial` is sharp:
$\dim(\mathrm{PUnit}) = 0 < 1 = \dim(\mathrm{WithTop}\,\mathrm{PUnit})$. -/
theorem posetDim_punit_lt_withTop : posetDim PUnit.{u + 1} < posetDim (WithTop PUnit.{u + 1}) := by
  rw [posetDim_of_subsingleton PUnit.{u + 1}, posetDim_withTop_of_subsingleton PUnit.{u + 1}]
  exact Nat.zero_lt_one

/-- Strict jump witness showing that `[Nontrivial P]` in `posetDim_withBot_of_nontrivial` is sharp:
$\dim(\mathrm{PUnit}) = 0 < 1 = \dim(\mathrm{WithBot}\,\mathrm{PUnit})$. -/
theorem posetDim_punit_lt_withBot : posetDim PUnit.{u + 1} < posetDim (WithBot PUnit.{u + 1}) := by
  rw [posetDim_of_subsingleton PUnit.{u + 1}, posetDim_withBot_of_subsingleton PUnit.{u + 1}]
  exact Nat.zero_lt_one

end ExtremalAdjunctions

end Order
