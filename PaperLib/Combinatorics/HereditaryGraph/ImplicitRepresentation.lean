module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic

/-!
# Implicit Representations, Universal Chain Graphs, and Small Graph Classes

Foundations for implicit graph representations, locally bounded covering criteria for implicit
representations, the universal chain graph $Z_n$, two-sided factorial speed, and small graph
classes under standard Lean axioms.

## Main declarations

- **Graph-complement classes & implicit representations**:
  `SimpleGraph.GraphClass.graphCompl`, `SimpleGraph.IsGraphClass.graphCompl`,
  `SimpleGraph.IsHereditaryGraphClass.graphCompl`, `SimpleGraph.AdmitsImplicitRepresentation`,
  `SimpleGraph.admitsImplicitRepresentation_iff_exists_injective_irrefl`,
  `SimpleGraph.admitsImplicitRepresentation_iff_exists_finite_type_code`,
  `SimpleGraph.admitsImplicitRepresentation_of_finite_type_code`,
  `SimpleGraph.AdmitsImplicitRepresentation.hasAtMostFactorialSpeed`,
  `SimpleGraph.AdmitsImplicitRepresentation.mono`,
  `SimpleGraph.AdmitsImplicitRepresentation.union`,
  `SimpleGraph.AdmitsImplicitRepresentation.graphCompl`,
  `SimpleGraph.admitsImplicitRepresentation_graphCompl_iff`,
  `SimpleGraph.admitsImplicitRepresentation_cliqueOrIndepClass`,
  `SimpleGraph.not_admitsImplicitRepresentation_univ`.
- **Locally bounded covering & connected-component criteria**:
  `SimpleGraph.admitsImplicitRepresentation_of_locallyBoundedCovering`,
  `SimpleGraph.admitsImplicitRepresentation_of_partition_covering`,
  `SimpleGraph.admitsImplicitRepresentation_of_connectedComponents`,
  `SimpleGraph.IsHereditaryGraphClass.admitsImplicitRepresentation_iff_connected`.
- **Universal chain graph $Z_n$ & chain-graph implicit representation**:
  `SimpleGraph.universalChainGraph`, `SimpleGraph.universalChainGraphSwapIso`,
  `SimpleGraph.isChainGraph_universalChainGraph`,
  `SimpleGraph.IsChainGraph.nonempty_embedding_universalChainGraph`,
  `SimpleGraph.admitsImplicitRepresentation_chainGraphClass`.
- **Two-sided factorial speed & small graph classes**:
  `SimpleGraph.HasAtLeastFactorialSpeed`, `SimpleGraph.IsFactorialGraphClass`,
  `SimpleGraph.hasAtLeastFactorialSpeed_chainGraphClass`,
  `SimpleGraph.isFactorialGraphClass_chainGraphClass`,
  `SimpleGraph.not_hasAtLeastFactorialSpeed_cliqueOrIndepClass`,
  `SimpleGraph.IsSmallGraphClass`, `SimpleGraph.IsSmallGraphClass.hasAtMostFactorialSpeed`,
  `SimpleGraph.isSmallGraphClass_cliqueOrIndepClass`, `SimpleGraph.not_isSmallGraphClass_univ`,
  `SimpleGraph.HypercubeSubgraphSmallConjecture`,
  `SimpleGraph.isHereditaryGraphClass_hypercubeSubgraphClass`,
  `SimpleGraph.HypercubeSubgraphSmallConjecture.hasAtMostFactorialSpeed`.

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Implicit Representations of Graph Classes -/

section ImplicitRepresentation

namespace GraphClass

/-- The graph-complement class $\{G \mid \mathcal{X}(\overline{G})\}$ of graphs whose edge
complement belongs to `X`. -/
def graphCompl (X : GraphClass) : GraphClass := fun ⦃_⦄ G ↦ X Gᶜ

lemma graphCompl_def (X : GraphClass) : X.graphCompl = fun ⦃_⦄ G ↦ X Gᶜ := by funext _ _; rfl

@[simp, grind =] lemma graphCompl_apply (X : GraphClass) {V : Type} (G : SimpleGraph V) :
    X.graphCompl G ↔ X Gᶜ := by rfl

@[simp] lemma graphCompl_graphCompl (X : GraphClass) : X.graphCompl.graphCompl = X := by
  funext V G; simp [graphCompl_def]

end GraphClass

/-- If `X` is isomorphism-closed, then so is its graph-complement class `X.graphCompl`. -/
theorem IsGraphClass.graphCompl {X : GraphClass} (hX : IsGraphClass X) :
    IsGraphClass X.graphCompl := by
  rw [isGraphClass_def] at hX ⊢
  intro V W G H e hG
  refine hX ⟨e.toEquiv, fun {a b} ↦ ?_⟩ hG
  simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right' (not_congr e.map_rel_iff)

/-- If `X` is a hereditary graph class, then so is its graph-complement class `X.graphCompl`. -/
theorem IsHereditaryGraphClass.graphCompl {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    IsHereditaryGraphClass X.graphCompl := by
  rw [isHereditaryGraphClass_def]
  refine ⟨hX.isGraphClass.graphCompl, fun V G s hG ↦ ?_⟩
  rw [GraphClass.graphCompl_apply] at hG ⊢
  have heq : (G.induce s)ᶜ = Gᶜ.induce s := by ext ⟨u, _⟩ ⟨v, _⟩; simp [compl_adj]
  exact heq ▸ hX.induce Gᶜ s hG

/-- A graph class `X` **admits an implicit representation** if there exists a constant $C \in
\mathbb{N}$ such that for every $n \ge 1$, there exist a label length $b \le C (\lfloor \log_2 n
\rfloor + 1)$ and a Boolean decoder `dec` assigning $b$-bit vertex labels to every graph in `X`
on `Fin n` that determine adjacency between distinct vertices. -/
def AdmitsImplicitRepresentation (X : GraphClass) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ (b : ℕ) (dec : (Fin b → Bool) → (Fin b → Bool) → Bool),
      b ≤ C * (Nat.log 2 n + 1) ∧
      ∀ G : SimpleGraph (Fin n), X G →
        ∃ lab : Fin n → (Fin b → Bool),
          ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ dec (lab u) (lab v) = true)

lemma admitsImplicitRepresentation_def (X : GraphClass) :
    AdmitsImplicitRepresentation X =
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∃ (b : ℕ) (dec : (Fin b → Bool) → (Fin b → Bool) → Bool),
          b ≤ C * (Nat.log 2 n + 1) ∧
          ∀ G : SimpleGraph (Fin n), X G →
            ∃ lab : Fin n → (Fin b → Bool),
              ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ dec (lab u) (lab v) = true) :=
  propext Iff.rfl

@[simp, grind =] theorem admitsImplicitRepresentation_iff (X : GraphClass) :
    AdmitsImplicitRepresentation X ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∃ (b : ℕ) (dec : (Fin b → Bool) → (Fin b → Bool) → Bool),
          b ≤ C * (Nat.log 2 n + 1) ∧
          ∀ G : SimpleGraph (Fin n), X G →
            ∃ lab : Fin n → (Fin b → Bool),
              ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ dec (lab u) (lab v) = true) := by rfl

private lemma injective_binaryId (n : ℕ) :
    Function.Injective (fun (u : Fin n) (i : Fin (Nat.log 2 n + 1)) ↦ u.val.testBit i.val) := by
  intro u v huv; refine Fin.ext (Nat.eq_of_testBit_eq fun j ↦ ?_)
  by_cases hj : j < Nat.log 2 n + 1
  · exact congrFun huv ⟨j, hj⟩
  · have hlt := (Nat.lt_pow_succ_log_self (by decide) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : Nat.log 2 n + 1 ≤ j))
    rw [Nat.testBit_lt_two_pow (u.isLt.trans hlt), Nat.testBit_lt_two_pow (v.isLt.trans hlt)]

private lemma two_pow_log_succ_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
  rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- Implicit representations are equivalent to representations with an irreflexive decoder and
injective vertex labelings that recover `G.Adj u v` for all pairs `(u, v)`, including `u = v`. -/
theorem admitsImplicitRepresentation_iff_exists_injective_irrefl (X : GraphClass) :
    AdmitsImplicitRepresentation X ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∃ (b : ℕ) (dec : (Fin b → Bool) → (Fin b → Bool) → Bool),
          b ≤ C * (Nat.log 2 n + 1) ∧
          (∀ code : Fin b → Bool, dec code code = false) ∧
          ∀ G : SimpleGraph (Fin n), X G →
            ∃ lab : Fin n → (Fin b → Bool),
              Function.Injective lab ∧
              ∀ u v : Fin n, G.Adj u v ↔ dec (lab u) (lab v) = true := by
  rw [admitsImplicitRepresentation_def]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C + 1, fun n hn ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun n hn ↦ ?_⟩⟩
  · obtain ⟨b, dec, hb, hG⟩ := hC n hn
    let k := Nat.log 2 n + 1
    let idPart : (Fin (k + b) → Bool) → (Fin k → Bool) := fun c i ↦ c (Fin.castAdd b i)
    let payPart : (Fin (k + b) → Bool) → (Fin b → Bool) := fun c j ↦ c (Fin.natAdd k j)
    let dec' : (Fin (k + b) → Bool) → (Fin (k + b) → Bool) → Bool :=
      fun c₁ c₂ ↦ (!decide (idPart c₁ = idPart c₂)) && dec (payPart c₁) (payPart c₂)
    refine ⟨k + b, dec', by dsimp [k]; linarith, fun code ↦ by simp [dec'], fun G hXG ↦ ?_⟩
    obtain ⟨lab, hlab⟩ := hG G hXG
    let idEnc : Fin n → (Fin k → Bool) := fun u i ↦ u.val.testBit i.val
    let lab' : Fin n → (Fin (k + b) → Bool) := fun u ↦ Fin.append (idEnc u) (lab u)
    have hid : ∀ u, idPart (lab' u) = idEnc u := fun u ↦ by ext i; simp [idPart, lab']
    have hpay : ∀ u, payPart (lab' u) = lab u := fun u ↦ by ext j; simp [payPart, lab']
    refine ⟨lab', fun u v huv ↦ injective_binaryId n ?_, fun u v ↦ ?_⟩
    · change idEnc u = idEnc v; rw [← hid u, ← hid v, huv]
    · by_cases huv : u = v
      · subst huv; simp [dec']
      · have hne_id : idPart (lab' u) ≠ idPart (lab' v) := by
          rw [hid, hid]; exact fun h ↦ huv (injective_binaryId n h)
        simp only [dec', hne_id, decide_false, Bool.not_false, Bool.true_and, hpay]
        exact hlab u v huv
  · obtain ⟨b, dec, hb, _, hG⟩ := hC n hn
    exact ⟨b, dec, hb, fun G hXG ↦ let ⟨lab, _, hlab⟩ := hG G hXG; ⟨lab, fun u v _ ↦ hlab u v⟩⟩

/-- **Finite-alphabet coding criterion for implicit representations.** If vertex labels live in
arbitrary finite code types of cardinality at most $(2n)^C$ with a relational decoder recovering
off-diagonal adjacency, then `X` admits an implicit representation. -/
theorem admitsImplicitRepresentation_of_finite_type_code.{u} {X : GraphClass} (C : ℕ)
    (hcode : ∀ n : ℕ, 1 ≤ n →
      ∃ (α : Type u) (_ : Finite α) (dec : α → α → Prop),
        Nat.card α ≤ (2 * n) ^ C ∧
        ∀ G : SimpleGraph (Fin n), X G →
          ∃ lab : Fin n → α, ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ dec (lab u) (lab v))) :
    AdmitsImplicitRepresentation X := by
  rw [admitsImplicitRepresentation_def]
  refine ⟨2 * C, fun n hn ↦ ?_⟩; classical
  obtain ⟨α, _, dec, hcard, hG⟩ := hcode n hn
  let _ : Fintype α := Fintype.ofFinite α
  let k := Nat.log 2 n + 1; let b := 2 * C * k
  have h2n : 2 * n ≤ 2 ^ (2 * k) := by
    have hlt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) n
    exact (Nat.mul_le_mul_left 2 hlt.le).trans <|
      (Nat.pow_succ' (m := 2) (n := k)).symm.trans_le
        (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  have hcard_le : Fintype.card α ≤ Fintype.card (Fin b → Bool) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact hcard.trans ((Nat.pow_le_pow_left h2n C).trans_eq
      (by rw [← Nat.pow_mul]; dsimp [b]; ring_nf))
  let emb : α ↪ (Fin b → Bool) :=
    (Fintype.equivFin α).toEmbedding.trans ((Fin.castLEOrderEmb hcard_le).toEmbedding.trans
      (Fintype.equivFin (Fin b → Bool)).symm.toEmbedding)
  let dec' : (Fin b → Bool) → (Fin b → Bool) → Bool :=
    fun x y ↦ decide (∃ a₁ a₂ : α, emb a₁ = x ∧ emb a₂ = y ∧ dec a₁ a₂)
  refine ⟨b, dec', le_rfl, fun G hXG ↦ ?_⟩
  obtain ⟨lab, hlab⟩ := hG G hXG
  refine ⟨fun u ↦ emb (lab u), fun u v huv ↦ ?_⟩
  rw [hlab u v huv]; simp only [dec', decide_eq_true_eq, emb.injective.eq_iff]
  exact ⟨fun h ↦ ⟨lab u, lab v, rfl, rfl, h⟩, fun ⟨_, _, rfl, rfl, h⟩ ↦ h⟩

/-- **Equivalence with polynomial-size finite-type codes.** A graph class `X` admits an implicit
representation if and only if there exists $C \ge 1$ such that for each $n \ge 1$, graphs in `X`
on `Fin n` admit vertex codes in a finite type of cardinality at most $(2n)^C$ with a uniform
relational decoder. -/
theorem admitsImplicitRepresentation_iff_exists_finite_type_code.{u} (X : GraphClass) :
    AdmitsImplicitRepresentation X ↔
      ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ (α : Type u) (_ : Finite α) (dec : α → α → Prop),
          Nat.card α ≤ (2 * n) ^ C ∧
          ∀ G : SimpleGraph (Fin n), X G →
            ∃ lab : Fin n → α, ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ dec (lab u) (lab v)) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨C, _, hcode⟩ ↦ admitsImplicitRepresentation_of_finite_type_code C hcode⟩
  rw [admitsImplicitRepresentation_def] at h
  obtain ⟨C₀, hC₀⟩ := h; let C := max C₀ 1
  refine ⟨C, le_max_right C₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨b, dec, hb, hG⟩ := hC₀ n hn
  refine ⟨ULift.{u} (Fin b → Bool), inferInstance, fun x y ↦ dec x.down y.down = true, ?_,
    fun G hXG ↦ ?_⟩
  · rw [Nat.card_ulift, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
    have hb' : b ≤ C * (Nat.log 2 n + 1) := hb.trans (Nat.mul_le_mul_right _ (le_max_left C₀ 1))
    calc 2 ^ b ≤ 2 ^ (C * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by decide) hb'
      _ = (2 ^ (Nat.log 2 n + 1)) ^ C := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (2 * n) ^ C := Nat.pow_le_pow_left (two_pow_log_succ_le_two_mul hn) C
  · obtain ⟨lab, hlab⟩ := hG G hXG; exact ⟨fun u ↦ ULift.up (lab u), hlab⟩

/-- Every graph class admitting an implicit representation has at most factorial speed. -/
theorem AdmitsImplicitRepresentation.hasAtMostFactorialSpeed {X : GraphClass}
    (h : AdmitsImplicitRepresentation X) : HasAtMostFactorialSpeed X := by
  obtain ⟨C, _, hcode⟩ := (admitsImplicitRepresentation_iff_exists_finite_type_code.{0} X).mp h
  refine hasAtMostFactorialSpeed_of_injective_encoding 2 C fun n hn ↦ ?_
  obtain ⟨α, _, dec, hcard, hG⟩ := hcode n hn
  let enc : labeledGraphsInClass X n → (Fin n → α) := fun G ↦ Classical.choose (hG G.val G.property)
  have henc : Function.Injective enc := fun G₁ G₂ heq ↦ Subtype.ext <| by
    ext u v; by_cases huv : u = v
    · subst huv; simp
    · rw [Classical.choose_spec (hG G₁.val G₁.property) u v huv,
        Classical.choose_spec (hG G₂.val G₂.property) u v huv]
      change dec (enc G₁ u) (enc G₁ v) ↔ dec (enc G₂ u) (enc G₂ v); rw [heq]
  have hcard_fun : Nat.card (Fin n → α) ≤ (2 * n) ^ (C * n) := by
    rw [Nat.card_fun, Nat.card_fin]
    exact (Nat.pow_le_pow_left hcard n).trans_eq (Nat.pow_mul (2 * n) C n).symm
  exact ⟨Fin n → α, inferInstance, enc, henc, hcard_fun⟩

/-- Implicit representability is downward closed under inclusion of graph classes. -/
theorem AdmitsImplicitRepresentation.mono {X Y : GraphClass}
    (hY : AdmitsImplicitRepresentation Y) (hXY : X.Subset Y) :
    AdmitsImplicitRepresentation X := by
  rw [admitsImplicitRepresentation_def] at hY ⊢
  obtain ⟨C, hC⟩ := hY
  exact ⟨C, fun n hn ↦ let ⟨b, dec, hb, hG⟩ := hC n hn
    ⟨b, dec, hb, fun G hXG ↦ hG G (hXY G hXG)⟩⟩

/-- The union of two graph classes admitting implicit representations admits an implicit
representation. -/
theorem AdmitsImplicitRepresentation.union {X Y : GraphClass}
    (hX : AdmitsImplicitRepresentation X) (hY : AdmitsImplicitRepresentation Y) :
    AdmitsImplicitRepresentation (X.union Y) := by
  obtain ⟨C₁, _, hcode₁⟩ := (admitsImplicitRepresentation_iff_exists_finite_type_code.{0} X).mp hX
  obtain ⟨C₂, _, hcode₂⟩ := (admitsImplicitRepresentation_iff_exists_finite_type_code.{0} Y).mp hY
  let C := max C₁ C₂
  refine admitsImplicitRepresentation_of_finite_type_code (C + 1) fun n hn ↦ ?_
  obtain ⟨α₁, _, dec₁, hcard₁, hG₁⟩ := hcode₁ n hn
  obtain ⟨α₂, _, dec₂, hcard₂, hG₂⟩ := hcode₂ n hn
  let decSum : α₁ ⊕ α₂ → α₁ ⊕ α₂ → Prop
    | .inl a, .inl b => dec₁ a b | .inr a, .inr b => dec₂ a b | _, _ => False
  have hcard_sum : Nat.card (α₁ ⊕ α₂) ≤ (2 * n) ^ (C + 1) := by
    rw [Nat.card_sum]
    have h1 := hcard₁.trans (Nat.pow_le_pow_right (by omega) (le_max_left C₁ C₂))
    have h2 := hcard₂.trans (Nat.pow_le_pow_right (by omega) (le_max_right C₁ C₂))
    calc Nat.card α₁ + Nat.card α₂ ≤ (2 * n) ^ C + (2 * n) ^ C := Nat.add_le_add h1 h2
      _ = (2 * n) ^ C * 2 := by ring
      _ ≤ (2 * n) ^ C * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * n) ^ (C + 1) := (Nat.pow_succ (2 * n) C).symm
  refine ⟨α₁ ⊕ α₂, inferInstance, decSum, hcard_sum, fun G hG ↦ ?_⟩
  rcases hG with hGX | hGY
  · obtain ⟨lab, hlab⟩ := hG₁ G hGX; exact ⟨fun u ↦ .inl (lab u), hlab⟩
  · obtain ⟨lab, hlab⟩ := hG₂ G hGY; exact ⟨fun u ↦ .inr (lab u), hlab⟩

/-- If `X` admits an implicit representation, then so does its graph-complement class
`X.graphCompl`. -/
theorem AdmitsImplicitRepresentation.graphCompl {X : GraphClass}
    (hX : AdmitsImplicitRepresentation X) : AdmitsImplicitRepresentation X.graphCompl := by
  rw [admitsImplicitRepresentation_def] at hX ⊢
  obtain ⟨C, hC⟩ := hX; refine ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨b, dec, hb, hG⟩ := hC n hn
  refine ⟨b, fun x y ↦ !dec x y, hb, fun G hXG ↦ ?_⟩
  obtain ⟨lab, hlab⟩ := hG Gᶜ hXG; refine ⟨lab, fun u v huv ↦ ?_⟩
  have hc := hlab u v huv; rw [compl_adj, and_iff_right huv] at hc
  rw [Bool.not_eq_true', ← Bool.not_eq_true, ← hc, Classical.not_not]

/-- A graph class admits an implicit representation if and only if its graph-complement class
does. -/
theorem admitsImplicitRepresentation_graphCompl_iff (X : GraphClass) :
    AdmitsImplicitRepresentation X.graphCompl ↔ AdmitsImplicitRepresentation X :=
  ⟨fun h ↦ GraphClass.graphCompl_graphCompl X ▸ h.graphCompl,
    AdmitsImplicitRepresentation.graphCompl⟩

/-- The class of cliques and independent sets admits an implicit representation with $1$-bit
labels. -/
theorem admitsImplicitRepresentation_cliqueOrIndepClass :
    AdmitsImplicitRepresentation GraphClass.cliqueOrIndepClass := by
  rw [admitsImplicitRepresentation_def]
  refine ⟨1, fun n _ ↦ ⟨1, fun x y ↦ x 0 && y 0, by omega, fun G hG ↦ ?_⟩⟩
  rcases hG with rfl | rfl
  · exact ⟨fun _ _ ↦ true, fun u v huv ↦ by simp [huv]⟩
  · exact ⟨fun _ _ ↦ false, fun u v _ ↦ by simp⟩

/-- The class of all simple graphs does not admit an implicit representation. -/
theorem not_admitsImplicitRepresentation_univ :
    ¬ AdmitsImplicitRepresentation (fun ⦃_⦄ _ ↦ True) :=
  fun h ↦ not_hasAtMostFactorialSpeed_univ h.hasAtMostFactorialSpeed

end ImplicitRepresentation

/-! ### 2. Locally Bounded Coverings and Connected Components -/

section LocallyBoundedCovering

private lemma activePieces_card_le {n c : ℕ} {ι : Type} (V_i : ι → Set (Fin n))
    [Fintype {i : ι // (V_i i).Nonempty}] (hvb : IsVertexBoundedFamily V_i c) (v : Fin n)
    [DecidablePred fun i : {i : ι // (V_i i).Nonempty} ↦ v ∈ V_i i.val] :
    (Finset.univ.filter (fun i : {i : ι // (V_i i).Nonempty} ↦ v ∈ V_i i.val)).card ≤ c := by
  classical
  let S := Finset.univ.filter (fun i : {i : ι // (V_i i).Nonempty} ↦ v ∈ V_i i.val)
  have hsub : (S.image Subtype.val : Set ι) ⊆ {i : ι | v ∈ V_i i} := fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_image_of_injective S Subtype.val_injective).symm.trans_le <|
    (Set.ncard_coe_finset _).symm.trans_le ((Set.ncard_le_ncard hsub (hvb v).1).trans (hvb v).2)

private lemma card_nonempty_pieces_le {n c : ℕ} {ι : Type} [Finite ι]
    (V_i : ι → Set (Fin n)) (hvb : IsVertexBoundedFamily V_i c) :
    let _ : Fintype {i : ι // (V_i i).Nonempty} := Fintype.ofFinite _
    Fintype.card {i : ι // (V_i i).Nonempty} ≤ c * n := by
  classical
  let ι' := {i : ι // (V_i i).Nonempty}; let _ : Fintype ι' := Fintype.ofFinite ι'
  have h1 : Fintype.card ι' ≤
      ∑ i : ι', (Finset.univ.filter (fun v : Fin n ↦ v ∈ V_i i.val)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i _ ↦ let ⟨v, hv⟩ := i.property
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hcomm : ∑ i : ι', (Finset.univ.filter (fun v : Fin n ↦ v ∈ V_i i.val)).card =
      ∑ v : Fin n, (Finset.univ.filter (fun i : ι' ↦ v ∈ V_i i.val)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  exact (h1.trans_eq hcomm).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ c) fun v _ ↦ activePieces_card_le V_i hvb v).trans_eq
      (by simp [Nat.mul_comm])

private lemma natCard_coverImplicitCode_le {c C_Y n : ℕ} (hn : 1 ≤ n)
    (β : {m : ℕ // 1 ≤ m} → Type) [∀ m, Finite (β m)]
    (hβ : ∀ m : {m : ℕ // 1 ≤ m}, Nat.card (β m) ≤ (2 * m.val) ^ C_Y) :
    Nat.card (Fin c →
        Option (Fin (c * n) × Σ m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, β ⟨m.val, m.property.1⟩)) ≤
      (2 * n) ^ ((c + C_Y + 3) * c) := by
  classical
  let SizeRange := {m : ℕ // 1 ≤ m ∧ m ≤ n}
  let Entry := Option (Fin (c * n) × Σ m : SizeRange, β ⟨m.val, m.property.1⟩)
  have hSizeFin : Finite SizeRange :=
    Finite.of_injective (fun m : SizeRange ↦ (⟨m.val - 1, by omega⟩ : Fin n))
      fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have h2n : 2 ≤ 2 * n := by omega
  have hcard_size : Nat.card SizeRange ≤ n := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective
      (fun m : SizeRange ↦ (⟨m.val - 1, by omega⟩ : Fin n))
      (fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hcard_sigma : Nat.card (Σ m : SizeRange, β ⟨m.val, m.property.1⟩) ≤ n * (2 * n) ^ C_Y := by
    let _ : Fintype SizeRange := Fintype.ofFinite SizeRange
    let _ : ∀ m : SizeRange, Fintype (β ⟨m.val, m.property.1⟩) := fun _ ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc ∑ m : SizeRange, Fintype.card (β ⟨m.val, m.property.1⟩)
        ≤ ∑ _m : SizeRange, (2 * n) ^ C_Y := Finset.sum_le_sum fun m _ ↦ by
          rw [← Nat.card_eq_fintype_card]
          exact (hβ ⟨m.val, m.property.1⟩).trans (Nat.pow_le_pow_left
              (Nat.mul_le_mul_left 2 m.property.2) C_Y)
      _ = Fintype.card SizeRange * (2 * n) ^ C_Y := by simp
      _ ≤ n * (2 * n) ^ C_Y :=
          Nat.mul_le_mul_right _ (Nat.card_eq_fintype_card.symm.trans_le hcard_size)
  have hcard_entry : Nat.card Entry ≤ (2 * n) ^ (c + C_Y + 3) := by
    let _ : Fintype (Σ m : SizeRange, β ⟨m.val, m.property.1⟩) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    have hc_le : c ≤ (2 * n) ^ c := (Nat.lt_pow_self (by omega : 1 < 2 * n)).le
    have hn_le : n ≤ 2 * n := by omega
    have hprod : c * n * (n * (2 * n) ^ C_Y) ≤ (2 * n) ^ (c + C_Y + 2) := by
      calc c * n * (n * (2 * n) ^ C_Y) = c * n * n * (2 * n) ^ C_Y := by ring
        _ ≤ (2 * n) ^ c * (2 * n) * (2 * n) * (2 * n) ^ C_Y :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hc_le hn_le) hn_le)
        _ = (2 * n) ^ (c + C_Y + 2) := by
            rw [← Nat.pow_succ, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have h1 : 1 ≤ (2 * n) ^ (c + C_Y + 2) := Nat.one_le_pow _ _ (by omega)
    calc c * n * Nat.card (Σ m : SizeRange, β ⟨m.val, m.property.1⟩) + 1
        ≤ c * n * (n * (2 * n) ^ C_Y) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard_sigma) 1
      _ ≤ (2 * n) ^ (c + C_Y + 2) + (2 * n) ^ (c + C_Y + 2) := Nat.add_le_add hprod h1
      _ = (2 * n) ^ (c + C_Y + 2) * 2 := by ring
      _ ≤ (2 * n) ^ (c + C_Y + 2) * (2 * n) := Nat.mul_le_mul_left _ h2n
      _ = (2 * n) ^ (c + C_Y + 3) := (Nat.pow_succ (2 * n) _).symm
  rw [Nat.card_fun, Nat.card_fin]
  exact (Nat.pow_le_pow_left hcard_entry c).trans_eq (Nat.pow_mul (2 * n) _ c).symm

/-- **Atminas–Collins–Lozin–Zamaraev locally bounded covering theorem for implicit
representations.** Let `X` and `Y` be graph classes such that `Y` is isomorphism-closed and
admits an implicit representation. If there exists $c \in \mathbb{N}$ such that every graph `G`
on `Fin n` ($n \ge 1$) in `X` admits a locally `c`-bounded covering by finitely many graphs from
`Y`, then `X` admits an implicit representation. -/
theorem admitsImplicitRepresentation_of_locallyBoundedCovering {X Y : GraphClass}
    (hY : IsGraphClass Y) (hY_imp : AdmitsImplicitRepresentation Y) (c : ℕ)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), X G →
      ∃ (ι : Type) (_ : Finite ι) (V_i : ι → Set (Fin n)) (H_i : ∀ i, SimpleGraph (V_i i)),
        IsLocallyBoundedCovering G V_i H_i c ∧ ∀ i, Y (H_i i)) :
    AdmitsImplicitRepresentation X := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [admitsImplicitRepresentation_def]
    refine ⟨0, fun n hn ↦ ⟨0, fun _ _ ↦ false, Nat.zero_le _, fun G hXG ↦ False.elim ?_⟩⟩
    obtain ⟨ι, _, V_i, H_i, hloc, _⟩ := hcov n hn G hXG
    obtain ⟨i, hi⟩ := hloc.1.exists_mem (⟨0, hn⟩ : Fin n)
    have hpos := (Set.ncard_pos (hloc.2 ⟨0, hn⟩).1).mpr ⟨i, hi⟩
    exact absurd (hloc.2 ⟨0, hn⟩).2 (by omega)
  · classical
    obtain ⟨C_Y, _, hcodeY⟩ :=
      (admitsImplicitRepresentation_iff_exists_finite_type_code.{0} Y).mp hY_imp
    let PosNat := {m : ℕ // 1 ≤ m}
    let β : PosNat → Type := fun m ↦ Classical.choose (hcodeY m.val m.property)
    have hβ_fin : ∀ m : PosNat, Finite (β m) :=
      fun m ↦ Classical.choose (Classical.choose_spec (hcodeY m.val m.property))
    let decY : ∀ m : PosNat, β m → β m → Prop :=
      fun m ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec
          (hcodeY m.val m.property)))
    have hβ_spec : ∀ m : PosNat,
        Nat.card (β m) ≤ (2 * m.val) ^ C_Y ∧
        ∀ K : SimpleGraph (Fin m.val), Y K →
          ∃ lab : Fin m.val → β m, ∀ x y : Fin m.val, x ≠ y →
            (K.Adj x y ↔ decY m (lab x) (lab y)) :=
      fun m ↦ Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hcodeY m.val m.property)))
    refine admitsImplicitRepresentation_of_finite_type_code ((c + C_Y + 3) * c) fun n hn ↦ ?_
    let SizeRange := {m : ℕ // 1 ≤ m ∧ m ≤ n}
    let Entry := Option (Fin (c * n) × Σ m : SizeRange, β ⟨m.val, m.property.1⟩)
    let Code := Fin c → Entry
    have hSizeFin : Finite SizeRange :=
      Finite.of_injective (fun m : SizeRange ↦ (⟨m.val - 1, by omega⟩ : Fin n))
        fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    let decCode : Code → Code → Prop := fun x y ↦
      ∃ (s₁ s₂ : Fin c) (k : Fin (c * n)) (m : SizeRange) (b₁ b₂ : β ⟨m.val, m.property.1⟩),
        x s₁ = some (k, ⟨m, b₁⟩) ∧ y s₂ = some (k, ⟨m, b₂⟩) ∧ decY ⟨m.val, m.property.1⟩ b₁ b₂
    refine ⟨Code, inferInstance, decCode,
      natCard_coverImplicitCode_le hn β (fun m ↦ (hβ_spec m).1), fun G hXG ↦ ?_⟩
    obtain ⟨ι, _, V_i, H_i, hloc, hY_mem⟩ := hcov n hn G hXG
    let ι' := {i : ι // (V_i i).Nonempty}; let _ : Fintype ι' := Fintype.ofFinite ι'
    have hι'_card : Fintype.card ι' ≤ c * n := card_nonempty_pieces_le V_i hloc.2
    let pieceId : ι' ↪ Fin (c * n) :=
      (Fintype.equivFin ι').toEmbedding.trans (Fin.castLEOrderEmb hι'_card).toEmbedding
    have hm_bounds : ∀ i : ι', 1 ≤ (V_i i.val).ncard ∧ (V_i i.val).ncard ≤ n := fun i ↦
      ⟨(Set.ncard_pos (Set.toFinite _)).mpr i.property,
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
          (by rw [Set.ncard_univ, Nat.card_fin])⟩
    let eSet : ∀ i : ι', V_i i.val ≃ Fin (V_i i.val).ncard := fun i ↦
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    let K_of : ∀ i : ι', SimpleGraph (Fin (V_i i.val).ncard) :=
      fun i ↦ (H_i i.val).comap (eSet i).symm
    have hK_Y : ∀ i : ι', Y (K_of i) :=
      fun i ↦ hY.of_iso (Iso.comap (eSet i).symm (H_i i.val)).symm (hY_mem i.val)
    let lab_of : ∀ i : ι', Fin (V_i i.val).ncard → β ⟨(V_i i.val).ncard, (hm_bounds i).1⟩ :=
      fun i ↦ Classical.choose ((hβ_spec ⟨(V_i i.val).ncard, (hm_bounds i).1⟩).2 (K_of i) (hK_Y i))
    have hlab_of : ∀ (i : ι') (x y : Fin (V_i i.val).ncard), x ≠ y →
        ((K_of i).Adj x y ↔
          decY ⟨(V_i i.val).ncard, (hm_bounds i).1⟩ (lab_of i x) (lab_of i y)) :=
      fun i ↦ Classical.choose_spec
        ((hβ_spec ⟨(V_i i.val).ncard, (hm_bounds i).1⟩).2 (K_of i) (hK_Y i))
    let activeOf : Fin n → Finset ι' := fun v ↦ Finset.univ.filter (fun i : ι' ↦ v ∈ V_i i.val)
    have hactive_le : ∀ v : Fin n, (activeOf v).card ≤ c :=
      fun v ↦ activePieces_card_le V_i hloc.2 v
    let mkEntry : ∀ (i : ι') {v : Fin n}, v ∈ V_i i.val → Entry := fun i {v} hv ↦
      some (pieceId i, ⟨⟨(V_i i.val).ncard, hm_bounds i⟩, lab_of i (eSet i ⟨v, hv⟩)⟩)
    have mkEntry_eq : ∀ {i₁ i₂ : ι'} (hi : i₁ = i₂) {v : Fin n}
        (hv₁ : v ∈ V_i i₁.val) (hv₂ : v ∈ V_i i₂.val), mkEntry i₁ hv₁ = mkEntry i₂ hv₂ := by
      rintro i₁ _ rfl _ _ _; rfl
    let lab : Fin n → Code := fun v s ↦
      if hs : s.val < (activeOf v).card then
        let iSub := (activeOf v).equivFin.symm ⟨s.val, hs⟩
        mkEntry iSub.val (Finset.mem_filter.mp iSub.property).2
      else none
    refine ⟨lab, fun u v huv ↦ ?_⟩; rw [hloc.1.adj_iff]; constructor
    · rintro ⟨i₀, hu, hv, hadj⟩; let i : ι' := ⟨i₀, ⟨u, hu⟩⟩
      have hui : i ∈ activeOf u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩
      have hvi : i ∈ activeOf v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩
      let su := (activeOf u).equivFin ⟨i, hui⟩; let sv := (activeOf v).equivFin ⟨i, hvi⟩
      let s₁ : Fin c := ⟨su.val, lt_of_lt_of_le su.isLt (hactive_le u)⟩
      let s₂ : Fin c := ⟨sv.val, lt_of_lt_of_le sv.isLt (hactive_le v)⟩
      have hne_xy : eSet i ⟨u, hu⟩ ≠ eSet i ⟨v, hv⟩ :=
        fun h ↦ huv (congrArg Subtype.val ((eSet i).injective h))
      have hKadj : (K_of i).Adj (eSet i ⟨u, hu⟩) (eSet i ⟨v, hv⟩) := by simpa [K_of] using hadj
      refine ⟨s₁, s₂, pieceId i, ⟨(V_i i.val).ncard, hm_bounds i⟩,
        lab_of i (eSet i ⟨u, hu⟩), lab_of i (eSet i ⟨v, hv⟩), ?_, ?_,
        (hlab_of i _ _ hne_xy).mp hKadj⟩
      · have hsymm : ((activeOf u).equivFin.symm su).val = i :=
          congrArg Subtype.val ((activeOf u).equivFin.symm_apply_apply ⟨i, hui⟩)
        dsimp only [lab, s₁]; rw [dite_eq_left_of_eq_true (eq_true su.isLt)]
        exact mkEntry_eq (by simpa [Fin.eta] using hsymm) _ hu
      · have hsymm : ((activeOf v).equivFin.symm sv).val = i :=
          congrArg Subtype.val ((activeOf v).equivFin.symm_apply_apply ⟨i, hvi⟩)
        dsimp only [lab, s₂]; rw [dite_eq_left_of_eq_true (eq_true sv.isLt)]
        exact mkEntry_eq (by simpa [Fin.eta] using hsymm) _ hv
    · rintro ⟨s₁, s₂, k, m, b₁, b₂, hx, hy, hdec⟩
      dsimp only [lab] at hx hy; split_ifs at hx with hs₁; split_ifs at hy with hs₂
      let iu := (activeOf u).equivFin.symm ⟨s₁.val, hs₁⟩
      let iv := (activeOf v).equivFin.symm ⟨s₂.val, hs₂⟩
      obtain ⟨hk₁, hsig₁⟩ := Prod.mk.inj (Option.some.inj hx)
      obtain ⟨hk₂, _⟩ := Prod.mk.inj (Option.some.inj hy)
      have hi_eq : iu.val = iv.val := pieceId.injective (hk₁.trans hk₂.symm)
      have hu : u ∈ V_i iu.val.val := (Finset.mem_filter.mp iu.property).2
      have hv : v ∈ V_i iu.val.val := hi_eq.symm ▸ (Finset.mem_filter.mp iv.property).2
      have hy' : mkEntry iu.val hv = some (k, ⟨m, b₂⟩) :=
        (mkEntry_eq hi_eq hv (Finset.mem_filter.mp iv.property).2).trans hy
      obtain ⟨_, hsig₂⟩ := Prod.mk.inj (Option.some.inj hy')
      have hdec' : decY ⟨(V_i iu.val.val).ncard, (hm_bounds iu.val).1⟩
          (lab_of iu.val (eSet iu.val ⟨u, hu⟩)) (lab_of iu.val (eSet iu.val ⟨v, hv⟩)) := by
        rcases hsig₁; rcases hsig₂; exact hdec
      have hne_xy : eSet iu.val ⟨u, hu⟩ ≠ eSet iu.val ⟨v, hv⟩ :=
        fun h ↦ huv (congrArg Subtype.val ((eSet iu.val).injective h))
      exact ⟨iu.val.val, hu, hv, by simpa [K_of] using (hlab_of iu.val _ _ hne_xy).mpr hdec'⟩

/-- **Partition covering criterion for implicit representations.** If `Y₁` and `Y₂` are
isomorphism-closed graph classes admitting implicit representations and every graph `G` on `Fin n`
($n \ge 1$) in `X` admits a `T`-part vertex partition `P` whose diagonal parts `G.induce (P i)`
lie in `Y₁` and whose cross-part bipartite graphs `G.inducedBipartite (P i) (P j)` (`i < j`) lie
in `Y₂`, then `X` admits an implicit representation. -/
theorem admitsImplicitRepresentation_of_partition_covering {X Y₁ Y₂ : GraphClass}
    (hY₁ : IsGraphClass Y₁) (hY₂ : IsGraphClass Y₂)
    (hY₁_imp : AdmitsImplicitRepresentation Y₁) (hY₂_imp : AdmitsImplicitRepresentation Y₂)
    (T : ℕ)
    (hpart : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), X G →
      ∃ P : Fin T → Set (Fin n),
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i : Fin T, Y₁ (G.induce (P i))) ∧
          (∀ i j : Fin T, i < j → Y₂ (G.inducedBipartite (P i) (P j)))) :
    AdmitsImplicitRepresentation X := by
  refine admitsImplicitRepresentation_of_locallyBoundedCovering
    (hY₁.union hY₂) (hY₁_imp.union hY₂_imp) T fun n hn G hG ↦ ?_
  obtain ⟨P, hdisj, hcov, hdiag, hcross⟩ := hpart n hn G hG
  refine ⟨PartitionCoverIdx T, inferInstance, partitionCoverSets P, partitionCoverGraphs G P,
    isLocallyBoundedCovering_partitionCovering G P hdisj hcov, fun idx ↦ ?_⟩
  rcases idx with i | ⟨⟨i, j⟩, hij⟩; exacts [Or.inl (hdiag i), Or.inr (hcross i j hij)]

private lemma iso_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := e.toEquiv.nonempty_congr.mp hG.nonempty
  refine ⟨fun x y ↦ ?_⟩; obtain ⟨w⟩ := hG (e.symm x) (e.symm y)
  exact ⟨(w.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

private lemma connected_induce_connectedComponent_supp {V : Type*} {G : SimpleGraph V}
    (K : G.ConnectedComponent) : (G.induce K.supp).Connected := by
  have : Nonempty K.supp := K.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨w⟩ := ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff K u).mp hu).trans
    ((ConnectedComponent.mem_supp_iff K v).mp hv).symm)
  refine ⟨w.induce K.supp fun x hx ↦ (ConnectedComponent.mem_supp_iff K x).mpr ?_⟩
  exact (ConnectedComponent.sound
    (w.reachable_of_mem_support w.start_mem_support hx)).symm.trans
      ((ConnectedComponent.mem_supp_iff K u).mp hu)

/-- **Connected-component reduction for implicit representations.** A hereditary graph class `X`
admits an implicit representation whenever its subclass of connected graphs admits an implicit
representation. -/
theorem admitsImplicitRepresentation_of_connectedComponents {X : GraphClass}
    (hX : IsHereditaryGraphClass X)
    (hconn : AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ X G ∧ G.Connected)) :
    AdmitsImplicitRepresentation X := by
  have hY : IsGraphClass (fun ⦃_⦄ G ↦ X G ∧ G.Connected) :=
    fun _ _ _ _ e h ↦ ⟨hX.isGraphClass e h.1, iso_connected e h.2⟩
  refine admitsImplicitRepresentation_of_locallyBoundedCovering hY hconn 1 fun n _ G hG ↦ ?_
  have hfin : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.mk_surjective
  refine ⟨G.ConnectedComponent, hfin, fun K ↦ K.supp, fun K ↦ G.induce K.supp, ?_,
    fun K ↦ ⟨hX.induce G K.supp hG, connected_induce_connectedComponent_supp K⟩⟩
  refine ⟨⟨?_, fun u v ↦ ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, ConnectedComponent.mem_supp_iff, exists_eq', Set.mem_univ]
  · refine ⟨fun huv ↦ ⟨G.connectedComponentMk u, ?_, ?_, huv⟩, fun ⟨_, _, _, hadj⟩ ↦ hadj⟩
    · simp [ConnectedComponent.mem_supp_iff]
    · rw [ConnectedComponent.mem_supp_iff]; exact (ConnectedComponent.sound huv.reachable).symm
  · rw [isVertexBoundedFamily_iff_of_finite]; intro v
    have heq : {K : G.ConnectedComponent | v ∈ K.supp} = {G.connectedComponentMk v} := by
      ext K; simp [ConnectedComponent.mem_supp_iff, eq_comm]
    rw [heq, Set.ncard_singleton]

/-- A hereditary graph class admits an implicit representation if and only if its subclass of
connected graphs admits an implicit representation. -/
theorem IsHereditaryGraphClass.admitsImplicitRepresentation_iff_connected {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    AdmitsImplicitRepresentation X ↔
      AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ X G ∧ G.Connected) :=
  ⟨fun h ↦ h.mono fun _ _ hG ↦ hG.1, admitsImplicitRepresentation_of_connectedComponents hX⟩

end LocallyBoundedCovering

/-! ### 3. Universal Chain Graph $Z_n$ and Chain-Graph Implicit Representation -/

section UniversalChainGraph

/-- The **universal chain graph** $Z_n$ on vertex set `Fin n ⊕ Fin n`, where `Sum.inl i` and
`Sum.inr j` are adjacent if and only if `i ≤ j`, with no edges inside either part. -/
def universalChainGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | .inl i, .inr j => i ≤ j | .inr j, .inl i => i ≤ j | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Full adjacency characterization for `universalChainGraph n`. -/
theorem universalChainGraph_adj_iff {n : ℕ} (x y : Fin n ⊕ Fin n) :
    (universalChainGraph n).Adj x y ↔
      (∃ i j : Fin n, x = .inl i ∧ y = .inr j ∧ i ≤ j) ∨
      (∃ i j : Fin n, x = .inr j ∧ y = .inl i ∧ i ≤ j) := by
  cases x <;> cases y <;> simp [universalChainGraph]

@[simp, grind =] theorem universalChainGraph_adj_inl_inr {n : ℕ} (i j : Fin n) :
    (universalChainGraph n).Adj (.inl i) (.inr j) ↔ i ≤ j := by simp [universalChainGraph]

@[simp, grind =] theorem universalChainGraph_adj_inr_inl {n : ℕ} (j i : Fin n) :
    (universalChainGraph n).Adj (.inr j) (.inl i) ↔ i ≤ j := by simp [universalChainGraph]

@[simp] theorem not_universalChainGraph_adj_inl_inl {n : ℕ} (i₁ i₂ : Fin n) :
    ¬ (universalChainGraph n).Adj (.inl i₁) (.inl i₂) := by simp [universalChainGraph]

@[simp] theorem not_universalChainGraph_adj_inr_inr {n : ℕ} (j₁ j₂ : Fin n) :
    ¬ (universalChainGraph n).Adj (.inr j₁) (.inr j₂) := by simp [universalChainGraph]

/-- Adjacency in `universalChainGraph n` is decidable. -/
instance instDecidableRelUniversalChainGraphAdj (n : ℕ) :
    DecidableRel (universalChainGraph n).Adj
  | .inl i, .inr j => decidable_of_iff (i ≤ j) (universalChainGraph_adj_inl_inr i j).symm
  | .inr j, .inl i => decidable_of_iff (i ≤ j) (universalChainGraph_adj_inr_inl j i).symm
  | .inl i₁, .inl i₂ => isFalse (not_universalChainGraph_adj_inl_inl i₁ i₂)
  | .inr j₁, .inr j₂ => isFalse (not_universalChainGraph_adj_inr_inr j₁ j₂)

/-- The involutive color-reversing automorphism of `universalChainGraph n` sending `Sum.inl i` to
`Sum.inr i.rev` and `Sum.inr j` to `Sum.inl j.rev`. -/
def universalChainGraphSwapIso (n : ℕ) : universalChainGraph n ≃g universalChainGraph n where
  toFun | .inl i => .inr i.rev | .inr j => .inl j.rev
  invFun | .inl i => .inr i.rev | .inr j => .inl j.rev
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp [Fin.rev_le_rev]

@[simp, grind =] theorem universalChainGraphSwapIso_apply_inl (n : ℕ) (i : Fin n) :
    universalChainGraphSwapIso n (.inl i) = .inr i.rev := by simp [universalChainGraphSwapIso]

@[simp, grind =] theorem universalChainGraphSwapIso_apply_inr (n : ℕ) (j : Fin n) :
    universalChainGraphSwapIso n (.inr j) = .inl j.rev := by simp [universalChainGraphSwapIso]

@[simp] theorem universalChainGraphSwapIso_symm (n : ℕ) :
    (universalChainGraphSwapIso n).symm = universalChainGraphSwapIso n := by
  ext x; cases x <;> simp [universalChainGraphSwapIso]

/-- For every $n \in \mathbb{N}$, the universal chain graph `universalChainGraph n` is a chain
graph. -/
theorem isChainGraph_universalChainGraph (n : ℕ) : (universalChainGraph n).IsChainGraph := by
  rw [isChainGraph_iff_exists_isNestedBipartition]
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, isNestedBipartition_of_left ⟨?_, ?_⟩ ?_ ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; cases hj
  · intro x y hxy; cases x <;> cases y
    · exact absurd hxy (not_universalChainGraph_adj_inl_inl _ _)
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact absurd hxy (not_universalChainGraph_adj_inr_inr _ _)
  · ext x; cases x <;> simp
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    rcases le_total i₁ i₂ with h12 | h21
    · refine Or.inr fun z hz ↦ ?_; cases z with
      | inl k => exact absurd hz (not_universalChainGraph_adj_inl_inl i₂ k)
      | inr j => exact h12.trans hz
    · refine Or.inl fun z hz ↦ ?_; cases z with
      | inl k => exact absurd hz (not_universalChainGraph_adj_inl_inl i₁ k)
      | inr j => exact h21.trans hz

private lemma exists_fin_equiv_monotone_key {α : Type*} [Fintype α] (key : α → ℕ) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ x y : α, key x < key y → e x < e y := by
  let e₀ : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let φ : α → ℕ ×ₗ Fin (Fintype.card α) := fun x ↦ toLex (key x, e₀ x)
  have hφ_inj : Function.Injective φ := fun x y h ↦
    e₀.injective (Prod.mk.inj (ofLex.injective h)).2
  let lin : LinearOrder α := LinearOrder.lift' φ hφ_inj
  let iso : @OrderIso α (Fin (Fintype.card α)) lin.toLE _ :=
    (@Fintype.orderIsoFinOfCardEq α lin ‹Fintype α› (Fintype.card α) rfl).symm
  exact ⟨iso.toEquiv, fun x y hlt ↦ iso.lt_iff_lt.mpr (Prod.Lex.lt_iff.mpr (Or.inl hlt))⟩

private lemma exists_fin_equiv_antitone_key {α : Type*} [Fintype α] (B : ℕ) (key : α → ℕ)
    (hB : ∀ x : α, key x ≤ B) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ r₁ r₂ : Fin (Fintype.card α), r₁ ≤ r₂ →
      key (e r₂) ≤ key (e r₁) := by
  obtain ⟨e, he⟩ := exists_fin_equiv_monotone_key (fun x : α ↦ B - key x)
  refine ⟨e.symm, fun r₁ r₂ hr ↦ ?_⟩; by_contra hnot; push Not at hnot
  have h1 := hB (e.symm r₁); have h2 := hB (e.symm r₂)
  have hlt := he (e.symm r₂) (e.symm r₁) (by omega)
  simp only [Equiv.apply_symm_apply] at hlt; exact not_lt_of_ge hr hlt

/-- **Universal chain-graph embedding theorem.** Every finite chain graph on at most $n$ vertices
embeds as an induced subgraph into `universalChainGraph n`. -/
theorem IsChainGraph.nonempty_embedding_universalChainGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChainGraph) {n : ℕ} (hn : Nat.card V ≤ n) :
    Nonempty (G ↪g universalChainGraph n) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨U, W, hnest⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hG
  rw [isNestedBipartition_iff] at hnest; rcases hnest with ⟨hbip, huniv, hU_comp, _⟩
  let p := Fintype.card U
  obtain ⟨eU, heU⟩ := exists_fin_equiv_antitone_key (Fintype.card V)
    (fun u : U ↦ (G.neighborSet u.val).ncard)
    (fun u ↦ (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))
  have hU_chain : ∀ {r₁ r₂ : Fin p}, r₁ ≤ r₂ →
      G.neighborSet (eU r₂).val ⊆ G.neighborSet (eU r₁).val := fun hr ↦ by
    rcases hU_comp (eU _).property (eU _).property with h12 | h21
    · exact (Set.eq_of_subset_of_ncard_le h12 (heU _ _ hr) (Set.toFinite _)).symm.subset
    · exact h21
  let S_of : W → Finset (Fin p) :=
    fun w ↦ Finset.univ.filter (fun r : Fin p ↦ G.Adj (eU r).val w.val)
  have hS_down : ∀ (w : W) {r₁ r₂ : Fin p}, r₁ ≤ r₂ → r₂ ∈ S_of w → r₁ ∈ S_of w := by
    intro w r₁ r₂ hr hr₂
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂ ⊢
    exact hU_chain hr hr₂
  have hadj_iff_lt : ∀ (r : Fin p) (w : W), G.Adj (eU r).val w.val ↔ r.val < (S_of w).card := by
    intro r w; constructor
    · intro hadj
      have hsub : Finset.Iic r ⊆ S_of w := fun x hx ↦
        hS_down w (Finset.mem_Iic.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩)
      have hle := Fin.card_Iic r ▸ Finset.card_le_card hsub; omega
    · intro hlt; by_contra hnot
      have hsub : S_of w ⊆ Finset.Iio r := fun x hx ↦ Finset.mem_Iio.mpr <| by
        by_contra hge; exact hnot (Finset.mem_filter.mp (hS_down w (not_lt.mp hge) hx)).2
      have hle := Fin.card_Iio r ▸ Finset.card_le_card hsub; omega
  let key : Fin p ⊕ W → ℕ | .inl r => 2 * r.val + 1 | .inr w => 2 * (S_of w).card
  obtain ⟨ePos, hePos⟩ := exists_fin_equiv_monotone_key key
  let eVW : V ≃ U ⊕ W :=
    { toFun := fun v ↦ if hv : v ∈ U then .inl ⟨v, hv⟩ else .inr ⟨v,
        (huniv.symm ▸ Set.mem_univ v : v ∈ U ∪ W).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ U <;> simp [hv]
      right_inv := fun x ↦ by
        rcases x with ⟨u, hu⟩ | ⟨w, hw⟩; exacts [by simp [hu],
          by simp [Set.disjoint_right.mp hbip.disjoint hw]] }
  have hm_le : Fintype.card (Fin p ⊕ W) ≤ n := by
    have hm_eq : Fintype.card (Fin p ⊕ W) = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eVW, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_fin]
    exact hm_eq.trans_le hn
  let castPos : Fin p ⊕ W → Fin n := fun x ↦ Fin.castLE hm_le (ePos x)
  have hcast_inj : Function.Injective castPos := (Fin.castLE_injective hm_le).comp ePos.injective
  let fSum : Fin p ⊕ W → Fin n ⊕ Fin n
    | .inl r => .inl (castPos (.inl r)) | .inr w => .inr (castPos (.inr w))
  have hfSum_inj : Function.Injective fSum := by
    rintro (r₁ | w₁) (r₂ | w₂) h
    · exact congrArg Sum.inl (Sum.inl_injective (hcast_inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr_injective (hcast_inj (Sum.inr.inj h)))
  let toSum : V ≃ Fin p ⊕ W := eVW.trans (Equiv.sumCongr eU.symm (Equiv.refl W))
  have hpos_iff : ∀ (r : Fin p) (w : W),
      castPos (.inl r) ≤ castPos (.inr w) ↔ G.Adj (eU r).val w.val := by
    intro r w; rw [hadj_iff_lt]; change ePos (.inl r) ≤ ePos (.inr w) ↔ r.val < (S_of w).card
    refine ⟨fun hle ↦ ?_, fun hlt ↦ (hePos (.inl r) (.inr w) (by dsimp [key]; omega)).le⟩
    by_contra hge; exact not_lt_of_ge hle (hePos (.inr w) (.inl r) (by dsimp [key]; omega))
  have hval_toSum : ∀ v : V,
      (match toSum v with | .inl r => (eU r).val | .inr w => w.val) = v := fun v ↦ by
    dsimp [toSum, eVW]; split_ifs with hv <;> simp
  refine ⟨⟨⟨fSum ∘ toSum, hfSum_inj.comp toSum.injective⟩, fun {x y} ↦ ?_⟩⟩
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  conv_rhs => rw [← hval_toSum x, ← hval_toSum y]
  rcases toSum x with rx | wx <;> rcases toSum y with ry | wy
  · simp only [fSum, not_universalChainGraph_adj_inl_inl, false_iff]
    exact fun hadj ↦ (hbip.mem_of_adj hadj).elim
        (fun ⟨_, h2⟩ ↦ Set.disjoint_left.mp hbip.disjoint (eU ry).property h2)
      (fun ⟨h1, _⟩ ↦ Set.disjoint_left.mp hbip.disjoint (eU rx).property h1)
  · simp only [fSum, universalChainGraph_adj_inl_inr]; exact hpos_iff rx wy
  · simp only [fSum, universalChainGraph_adj_inr_inl]; rw [hpos_iff ry wx, adj_comm]
  · simp only [fSum, not_universalChainGraph_adj_inr_inr, false_iff]
    exact fun hadj ↦ (hbip.mem_of_adj hadj).elim
        (fun ⟨h1, _⟩ ↦ Set.disjoint_right.mp hbip.disjoint wx.property h1)
      (fun ⟨_, h2⟩ ↦ Set.disjoint_right.mp hbip.disjoint wy.property h2)

/-- The hereditary class of chain graphs admits an implicit representation. -/
theorem admitsImplicitRepresentation_chainGraphClass :
    AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.IsChainGraph) := by
  refine admitsImplicitRepresentation_of_finite_type_code 1 fun n _ ↦ ?_
  refine ⟨Fin n ⊕ Fin n, inferInstance, (universalChainGraph n).Adj, ?_, fun G hG ↦ ?_⟩
  · rw [Nat.card_sum, Nat.card_fin, Nat.pow_one]; omega
  · obtain ⟨f⟩ := hG.nonempty_embedding_universalChainGraph (by simp : Nat.card (Fin n) ≤ n)
    exact ⟨f, fun u v _ ↦ f.map_rel_iff.symm⟩

end UniversalChainGraph

/-! ### 4. Two-Sided Factorial Speed and Small Graph Classes -/

section FactorialAndSmall

/-- A graph class `X` has **at least factorial speed** ($\log |\mathcal{X}_n| = \Omega(n \log n)$)
if there exist $c > 0$ and $N_0 \in \mathbb{N}$ such that
$c \, n \log n \le \log |\mathcal{X}_n|$ for all $n \ge N_0$. -/
def HasAtLeastFactorialSpeed (X : GraphClass) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    c * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (classSpeed X n : ℝ)

lemma hasAtLeastFactorialSpeed_def (X : GraphClass) :
    HasAtLeastFactorialSpeed X =
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (classSpeed X n : ℝ) :=
  propext Iff.rfl

@[simp, grind =] theorem hasAtLeastFactorialSpeed_iff (X : GraphClass) :
    HasAtLeastFactorialSpeed X ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (classSpeed X n : ℝ) := by rfl

/-- At-least-factorial speed is upward closed under inclusion of graph classes. -/
theorem HasAtLeastFactorialSpeed.mono {X Y : GraphClass}
    (hX : HasAtLeastFactorialSpeed X) (hXY : X.Subset Y) :
    HasAtLeastFactorialSpeed Y := by
  rw [hasAtLeastFactorialSpeed_def] at hX ⊢
  obtain ⟨c, hc, N₀, hN₀⟩ := hX; refine ⟨c, hc, max N₀ 2, fun n hn ↦ ?_⟩
  have hnN : N₀ ≤ n := (le_max_left N₀ 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  have hlow := hN₀ n hnN
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hpos_lhs : 0 < c * (n : ℝ) * Real.log (n : ℝ) := by positivity
  have hspeed_pos : 0 < classSpeed X n := by
    by_contra h0; have hzero : classSpeed X n = 0 := by omega
    rw [hzero, Nat.cast_zero, Real.log_zero] at hlow; linarith
  exact hlow.trans (Real.log_le_log (by positivity) (by exact_mod_cast classSpeed_mono hXY n))

/-- A graph class `X` is a **factorial graph class** ($\log |\mathcal{X}_n| = \Theta(n \log n)$)
if it has both at most factorial speed and at least factorial speed. -/
def IsFactorialGraphClass (X : GraphClass) : Prop :=
  HasAtMostFactorialSpeed X ∧ HasAtLeastFactorialSpeed X

lemma isFactorialGraphClass_def (X : GraphClass) :
    IsFactorialGraphClass X = (HasAtMostFactorialSpeed X ∧ HasAtLeastFactorialSpeed X) :=
  propext Iff.rfl

@[simp, grind =] theorem isFactorialGraphClass_iff (X : GraphClass) :
    IsFactorialGraphClass X ↔ HasAtMostFactorialSpeed X ∧ HasAtLeastFactorialSpeed X := by rfl

private lemma pow_mul_factorial_le_add_factorial (a : ℕ) :
    ∀ b : ℕ, a ^ b * a.factorial ≤ (a + b).factorial
  | 0 => by simp
  | b + 1 => by
    calc a ^ (b + 1) * a.factorial = a * (a ^ b * a.factorial) := by rw [Nat.pow_succ']; ring
      _ ≤ a * (a + b).factorial := Nat.mul_le_mul_left a (pow_mul_factorial_le_add_factorial a b)
      _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul_right _ (by omega)
      _ = (a + (b + 1)).factorial := by rw [← Nat.add_assoc, ← Nat.factorial_succ]

private lemma half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m.factorial := by
  let k := m / 2
  exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans <|
    (pow_mul_factorial_le_add_factorial k k).trans (Nat.factorial_le (by dsimp [k]; omega))

private def permChainVertMap (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (v : Fin n) :
    (Fin (n / 2) ⊕ Fin (n / 2)) ⊕ Fin n :=
  if h₁ : v.val < n / 2 then .inl (.inl ⟨v.val, h₁⟩)
  else if h₂ : v.val < 2 * (n / 2) then .inl (.inr (σ ⟨v.val - n / 2, by omega⟩))
  else .inr v

private def permChainVertEmb (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) :
    Fin n ↪ (Fin (n / 2) ⊕ Fin (n / 2)) ⊕ Fin n where
  toFun := permChainVertMap n σ
  inj' u v huv := by
    by_cases hu₁ : u.val < n / 2 <;> by_cases hv₁ : v.val < n / 2
    · simp only [permChainVertMap, hu₁, hv₁, ↓reduceDIte] at huv
      have hval := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj huv))
      exact Fin.ext hval
    · simp only [permChainVertMap, hu₁, hv₁, ↓reduceDIte] at huv
      by_cases hv₂ : v.val < 2 * (n / 2) <;> simp only [hv₂, ↓reduceDIte] at huv <;> nomatch huv
    · simp only [permChainVertMap, hu₁, hv₁, ↓reduceDIte] at huv
      by_cases hu₂ : u.val < 2 * (n / 2) <;> simp only [hu₂, ↓reduceDIte] at huv <;> nomatch huv
    · by_cases hu₂ : u.val < 2 * (n / 2) <;> by_cases hv₂ : v.val < 2 * (n / 2)
      · simp only [permChainVertMap, hu₁, hv₁, hu₂, hv₂, ↓reduceDIte] at huv
        have hval := congrArg Fin.val (σ.injective (Sum.inr.inj (Sum.inl.inj huv)))
        dsimp at hval; exact Fin.ext (by omega)
      · simp only [permChainVertMap, hu₁, hv₁, hu₂, hv₂, ↓reduceDIte] at huv; nomatch huv
      · simp only [permChainVertMap, hu₁, hv₁, hu₂, hv₂, ↓reduceDIte] at huv; nomatch huv
      · simp only [permChainVertMap, hu₁, hv₁, hu₂, hv₂, ↓reduceDIte] at huv
        exact Sum.inr.inj huv

private lemma factorial_half_le_classSpeed_chainGraph (n : ℕ) :
    (n / 2).factorial ≤ classSpeed (fun ⦃_⦄ G ↦ G.IsChainGraph) n := by
  let m := n / 2
  let H : SimpleGraph ((Fin m ⊕ Fin m) ⊕ Fin n) :=
    universalChainGraph m ⊕g (⊥ : SimpleGraph (Fin n))
  have hH : H.IsChainGraph :=
    (isChainGraph_sum_bot_iff (Fin n)).mpr (isChainGraph_universalChainGraph m)
  let mkGraph : Equiv.Perm (Fin m) → labeledGraphsInClass (fun ⦃_⦄ G ↦ G.IsChainGraph) n :=
    fun σ ↦ ⟨H.comap (permChainVertEmb n σ), hH.of_embedding ⟨permChainVertEmb n σ, Iff.rfl⟩⟩
  have hmk_inj : Function.Injective mkGraph := by
    intro σ₁ σ₂ heq
    have hG : H.comap (permChainVertEmb n σ₁) = H.comap (permChainVertEmb n σ₂) :=
      congrArg Subtype.val heq
    ext j
    have hadj_iff : ∀ (σ : Equiv.Perm (Fin m)) (i : Fin m),
        (H.comap (permChainVertEmb n σ)).Adj ⟨i.val, by dsimp [m] at i; omega⟩
          ⟨m + j.val, by dsimp [m] at j ⊢; omega⟩ ↔ i ≤ σ j := by
      intro σ i
      have hi : i.val < n / 2 := i.isLt
      have hj₁ : ¬ (m + j.val < n / 2) := by dsimp [m]; omega
      have hj₂ : m + j.val < 2 * (n / 2) := by dsimp [m] at j ⊢; omega
      have hsub : (⟨m + j.val - n / 2, by omega⟩ : Fin (n / 2)) = j := by ext; dsimp [m]; omega
      change H.Adj (permChainVertMap n σ ⟨i.val, _⟩) (permChainVertMap n σ ⟨m + j.val, _⟩) ↔ i ≤ σ j
      simp only [permChainVertMap, hi, hj₁, hj₂, ↓reduceDIte, H, sum_adj,
        universalChainGraph_adj_inl_inr, hsub, Fin.eta]
    have hle_iff : ∀ i : Fin m, i ≤ σ₁ j ↔ i ≤ σ₂ j := fun i ↦ by
      rw [← hadj_iff σ₁ i, ← hadj_iff σ₂ i, hG]
    exact congrArg Fin.val
      (le_antisymm ((hle_iff (σ₁ j)).mp le_rfl) ((hle_iff (σ₂ j)).mpr le_rfl))
  have hcard : Nat.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have : Finite (labeledGraphsInClass (fun ⦃_⦄ G ↦ G.IsChainGraph) n) :=
    (finite_labeledGraphsInClass _ n).to_subtype
  rw [classSpeed_eq_natCard, ← hcard]
  exact Nat.card_le_card_of_injective mkGraph hmk_inj

/-- The class of chain graphs has at least factorial speed. -/
theorem hasAtLeastFactorialSpeed_chainGraphClass :
    HasAtLeastFactorialSpeed (fun ⦃_⦄ G ↦ G.IsChainGraph) := by
  rw [hasAtLeastFactorialSpeed_def]
  refine ⟨1 / 16, by norm_num, 36, fun n hn ↦ ?_⟩
  let m := n / 2; let k := m / 2
  have hk_ge : 9 ≤ k := by dsimp [k, m]; omega
  have hn_le_8k : n ≤ 8 * k := by dsimp [k, m]; omega
  have hn_le_sq : n ≤ k ^ 2 := by
    have hrem : n < 4 * (k + 1) := by dsimp [k, m]; omega
    nlinarith
  have hk_pow_le : k ^ k ≤ classSpeed (fun ⦃_⦄ G ↦ G.IsChainGraph) n :=
    (half_pow_half_le_factorial m).trans (factorial_half_le_classSpeed_chainGraph n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (show (n : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) by exact_mod_cast hn_le_sq)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_two] at h
  have hk_real : (n : ℝ) / 8 ≤ (k : ℝ) := by
    have : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hn_le_8k
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 : (1 / 16 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    calc (1 / 16 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
        = ((n : ℝ) / 8) * ((1 / 2) * Real.log (n : ℝ)) := by ring
      _ ≤ (k : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul hk_real (by linarith) (by positivity) (by positivity)
  have h2 : (k : ℝ) * Real.log (k : ℝ) ≤
      Real.log (classSpeed (fun ⦃_⦄ G ↦ G.IsChainGraph) n : ℝ) := by
    have hk_pow_pos : (0 : ℝ) < ((k ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < k)
    have h := Real.log_le_log hk_pow_pos
      (show ((k ^ k : ℕ) : ℝ) ≤ (classSpeed (fun ⦃_⦄ G ↦ G.IsChainGraph) n : ℝ) by
        exact_mod_cast hk_pow_le)
    rwa [Nat.cast_pow, Real.log_pow] at h
  exact h1.trans h2

/-- The class of chain graphs is a factorial graph class. -/
theorem isFactorialGraphClass_chainGraphClass :
    IsFactorialGraphClass (fun ⦃_⦄ G ↦ G.IsChainGraph) :=
  ⟨admitsImplicitRepresentation_chainGraphClass.hasAtMostFactorialSpeed,
    hasAtLeastFactorialSpeed_chainGraphClass⟩

/-- The class of cliques and independent sets has bounded speed and therefore does not have at
least factorial speed. -/
theorem not_hasAtLeastFactorialSpeed_cliqueOrIndepClass :
    ¬ HasAtLeastFactorialSpeed GraphClass.cliqueOrIndepClass := by
  rw [hasAtLeastFactorialSpeed_def]; rintro ⟨c, hc, N₀, hN₀⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max (N₀ : ℝ) 2) (1 / c + 1))
  have hmN : N₀ ≤ m := by
    exact_mod_cast ((le_max_left (N₀ : ℝ) 2).trans (le_max_left _ _)).trans hm
  have hm2 : 2 ≤ m := by
    exact_mod_cast ((le_max_right (N₀ : ℝ) 2).trans (le_max_left _ _)).trans hm
  have hcm : 1 < c * (m : ℝ) := by
    have h1 : 1 / c + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm
    have hlt : 1 / c < (m : ℝ) := by linarith
    exact mul_comm (m : ℝ) c ▸ (div_lt_iff₀ hc).mp hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlow := hN₀ m hmN
  have hup : Real.log (classSpeed GraphClass.cliqueOrIndepClass m : ℝ) ≤ Real.log 2 := by
    rcases Nat.eq_zero_or_pos (classSpeed GraphClass.cliqueOrIndepClass m) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlog2.le
    · exact Real.log_le_log (by positivity)
        (by exact_mod_cast classSpeed_cliqueOrIndepClass_le_two m)
  have hgt : Real.log 2 < c * (m : ℝ) * Real.log (m : ℝ) := by
    calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ < c * (m : ℝ) * Real.log 2 := mul_lt_mul_of_pos_right hcm hlog2
      _ ≤ c * (m : ℝ) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_left hlogm (by positivity)
  linarith

/-- A graph class `X` is **small** if there exists a constant $c \ge 1$ such that
$|\mathcal{X}_n| \le c^n \, n!$ for all $n \in \mathbb{N}$. -/
def IsSmallGraphClass (X : GraphClass) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, classSpeed X n ≤ c ^ n * n.factorial

lemma isSmallGraphClass_def (X : GraphClass) :
    IsSmallGraphClass X = ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, classSpeed X n ≤ c ^ n * n.factorial :=
  propext Iff.rfl

@[simp, grind =] theorem isSmallGraphClass_iff (X : GraphClass) :
    IsSmallGraphClass X ↔ ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, classSpeed X n ≤ c ^ n * n.factorial := by rfl

/-- Smallness of graph classes is downward closed under inclusion. -/
theorem IsSmallGraphClass.mono {X Y : GraphClass} (hY : IsSmallGraphClass Y) (hXY : X.Subset Y) :
    IsSmallGraphClass X := by
  rw [isSmallGraphClass_def] at hY ⊢
  obtain ⟨c, hc, h⟩ := hY; exact ⟨c, hc, fun n ↦ (classSpeed_mono hXY n).trans (h n)⟩

private lemma classSpeed_zero_le_one (X : GraphClass) : classSpeed X 0 ≤ 1 := by
  have : Subsingleton (SimpleGraph (Fin 0)) := ⟨fun G H ↦ by ext u; exact u.elim0⟩
  exact (classSpeed_le_of_injective (fun _ : labeledGraphsInClass X 0 ↦ ())
    fun _ _ _ ↦ Subtype.ext (Subsingleton.elim _ _)).trans_eq Nat.card_unique

/-- The union of two small graph classes is a small graph class. -/
theorem IsSmallGraphClass.union {X Y : GraphClass} (hX : IsSmallGraphClass X)
    (hY : IsSmallGraphClass Y) : IsSmallGraphClass (X.union Y) := by
  rw [isSmallGraphClass_def] at hX hY ⊢
  obtain ⟨c₁, hc₁, h₁⟩ := hX; obtain ⟨c₂, _, h₂⟩ := hY; let c := max c₁ c₂
  refine ⟨2 * c, by dsimp [c]; omega, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using classSpeed_zero_le_one (X.union Y)
  · have hm₁ : c₁ ^ n ≤ c ^ n := Nat.pow_le_pow_left (le_max_left c₁ c₂) n
    have hm₂ : c₂ ^ n ≤ c ^ n := Nat.pow_le_pow_left (le_max_right c₁ c₂) n
    calc classSpeed (X.union Y) n
        ≤ classSpeed X n + classSpeed Y n := classSpeed_union_le X Y n
      _ ≤ c ^ n * n.factorial + c ^ n * n.factorial :=
          Nat.add_le_add ((h₁ n).trans (Nat.mul_le_mul_right _ hm₁))
            ((h₂ n).trans (Nat.mul_le_mul_right _ hm₂))
      _ = 2 * c ^ n * n.factorial := by ring
      _ ≤ 2 ^ n * c ^ n * n.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            ((Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) hn)))
      _ = (2 * c) ^ n * n.factorial := by rw [Nat.mul_pow]

/-- Every small graph class has at most factorial speed. -/
theorem IsSmallGraphClass.hasAtMostFactorialSpeed {X : GraphClass} (h : IsSmallGraphClass X) :
    HasAtMostFactorialSpeed X := by
  rw [isSmallGraphClass_def] at h; obtain ⟨c, hc, hbound⟩ := h
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]; refine ⟨c, hc, fun n hn ↦ ?_⟩
  calc classSpeed X n ≤ c ^ n * n.factorial := hbound n
    _ ≤ c ^ n * n ^ n := Nat.mul_le_mul_left _ (Nat.factorial_le_pow n)
    _ = (c * n) ^ n := (Nat.mul_pow c n n).symm
    _ ≤ (c * n) ^ (c * n) :=
        Nat.pow_le_pow_right (Nat.mul_pos hc hn) (Nat.le_mul_of_pos_left n hc)

/-- The class of cliques and independent sets is a small graph class. -/
theorem isSmallGraphClass_cliqueOrIndepClass :
    IsSmallGraphClass GraphClass.cliqueOrIndepClass := by
  rw [isSmallGraphClass_def]; refine ⟨2, by decide, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using classSpeed_zero_le_one GraphClass.cliqueOrIndepClass
  · calc classSpeed GraphClass.cliqueOrIndepClass n ≤ 2 := classSpeed_cliqueOrIndepClass_le_two n
      _ ≤ 2 ^ n := (Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) hn)
      _ ≤ 2 ^ n * n.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos n)

/-- The class of all simple graphs is not a small graph class. -/
theorem not_isSmallGraphClass_univ : ¬ IsSmallGraphClass (fun ⦃_⦄ _ ↦ True) :=
  fun h ↦ not_hasAtMostFactorialSpeed_univ h.hasAtMostFactorialSpeed

/-- **Hypercube induced-subgraph smallness conjecture.** The hereditary class $\mathcal{Q}$ of
graphs that embed as induced subgraphs into finite hypercube graphs `hypercubeGraph m` is a small
graph class ($|\mathcal{Q}_n| \le c^n \, n!$ for some constant $c \ge 1$). Compare Bonnet,
Geniet, Kim, Thomassé, and Watrigant, *Twin-width II: small classes*, Combinatorial Theory 2(2)
(2022), Paper No. 10. -/
def HypercubeSubgraphSmallConjecture : Prop :=
  IsSmallGraphClass (fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m))

lemma hypercubeSubgraphSmallConjecture_def :
    HypercubeSubgraphSmallConjecture =
      IsSmallGraphClass (fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m)) :=
  propext Iff.rfl

@[simp, grind =] theorem hypercubeSubgraphSmallConjecture_iff :
    HypercubeSubgraphSmallConjecture ↔
      IsSmallGraphClass (fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m)) := by rfl

/-- The class of induced subgraphs of finite hypercubes is a hereditary graph class. -/
theorem isHereditaryGraphClass_hypercubeSubgraphClass :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m)) :=
  ⟨fun _ _ _ _ e ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨e.symm.toEmbedding.trans f⟩⟩,
    fun _ _ s ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨(Embedding.induce s).trans f⟩⟩⟩

/-- Conditional consequence: under `HypercubeSubgraphSmallConjecture`, the class of induced
subgraphs of finite hypercubes has at most factorial speed. -/
theorem HypercubeSubgraphSmallConjecture.hasAtMostFactorialSpeed
    (h : HypercubeSubgraphSmallConjecture) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m)) :=
  IsSmallGraphClass.hasAtMostFactorialSpeed h

end FactorialAndSmall

end SimpleGraph
