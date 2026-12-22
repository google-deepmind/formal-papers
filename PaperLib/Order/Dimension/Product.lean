module

public import PaperLib.Order.Dimension.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Direct Products, Kirby Baker's Theorem, Standard Examples, and Absorbency

This module develops the theory of Dushnik–Miller order dimension on finite direct products,
standard examples, and chain-product absorbency:

1. **General product bounds, Kirby Baker's theorem, and Boolean hypercubes**
   (`Order.posetDim_left_le_prod`, `Order.posetDim_right_le_prod`, `Order.max_posetDim_le_prod`,
   `Order.posetDim_prod_le`, `Order.posetDim_pi_le`, `Order.posetDim_prod_of_exists_isBot_isTop`,
   `Order.posetDim_prod_of_boundedOrder`, `Order.posetDim_pi_fin_two`, `Order.posetDim_pi_bool`):
   coordinate-slice lower bounds, tuple-concatenation subadditivity, Kirby Baker's exact additivity
   $\dim(P \times Q) = \dim(P) + \dim(Q)$ for finite posets with least and greatest elements via the
   Kelly–Trotter realizer partition, and $\dim(\mathbf{2}^n) = n$.
2. **Standard examples $S_n$ and two-chain absorption** (`Order.StandardExample`,
   `OrderIso.standardExampleTwo`, `Order.posetDim_standardExample`,
   `Order.posetDim_chain_prod_chain_prod_standardExample`,
   `Order.posetDim_fin_two_prod_fin_two_prod_standardExample_two`):
   the crown-like height-$2$ poset $S_n$ of cardinality $2n$, exact dimension $\dim(S_n) = n$ for
   $n \ge 2$ (with $\dim(S_0) = 0$ and $\dim(S_1) = 2$), two-chain absorption
   $\dim((T_0 \times T_1) \times S_n) = n$ for $n \ge 3$ and finite nonempty chains $T_0, T_1$,
   and sharpness at $n = 2$ via $S_2 \simeq_o \mathbf{2} \oplus \mathbf{2}$ and
   $\dim((\mathbf{2} \times \mathbf{2}) \times S_2) = 3$.
3. **Absorbency of finite nonempty posets** (`Order.AbsorbsChainArity`, `Order.posetAbsorbency`,
   `Order.absorbsChainArity_iff_univ`, `Order.le_posetAbsorbency_iff`,
   `Order.posetAbsorbency_le_posetDim`, `Order.posetAbsorbency_eq_zero_of_boundedOrder`,
   `Order.two_le_posetAbsorbency_standardExample`, `Order.posetAbsorbency_standardExample_two`):
   universe-invariant absorbed chain arities $\mathcal{A}(P)$, downward closure and upper bound
   $\mathrm{abs}(P) \le \dim(P)$, vanishing absorbency on bounded posets, $\mathrm{abs}(S_n) \ge 2$
   for $n \ge 3$, and $\mathrm{abs}(S_2) = 1$.

## Main declarations

- `Order.posetDim_left_le_prod`, `Order.posetDim_right_le_prod`, `Order.max_posetDim_le_prod`,
  `Order.posetDim_prod_comm`, `Order.posetDim_prod_assoc`, `Order.posetDim_prod_le`,
  `Order.posetDim_pi_le`, `Order.posetDim_prod_of_subsingleton_left`,
  `Order.posetDim_prod_of_subsingleton_right`: general product dimension bounds and symmetries.
- `Order.posetDim_prod_of_exists_isBot_isTop`, `Order.posetDim_prod_of_boundedOrder`,
  `Order.posetDim_pi_of_boundedOrder`, `Order.posetDim_pi_fin_two`, `Order.posetDim_pi_bool`,
  `Order.posetDim_fin_two_prod_fin_two`: Kirby Baker's theorem and Boolean hypercube dimensions.
- `Order.StandardExample`, `Order.StandardExample.atom`, `Order.StandardExample.coatom`,
  `OrderIso.standardExampleTwo`, `Order.posetDim_standardExample_zero`,
  `Order.posetDim_standardExample_one`, `Order.posetDim_standardExample`,
  `Order.posetDim_chain_prod_chain_prod_standardExample`,
  `Order.posetDim_fin_two_prod_fin_two_prod_standardExample`,
  `Order.posetDim_chain_prod_standardExample_two`,
  `Order.posetDim_fin_two_prod_fin_two_prod_standardExample_two`: standard examples $S_n$, their
  dimension, two-chain absorption for $n \ge 3$, and sharpness at $n = 2$.
- `Order.AbsorbsChainArity`, `Order.absorbsChainArity_iff_univ`, `Order.absorbsChainArity_zero`,
  `Order.AbsorbsChainArity.antitone`, `Order.AbsorbsChainArity.le_posetDim`,
  `Order.exists_isGreatest_absorbsChainArity`, `Order.posetAbsorbency`,
  `Order.isGreatest_posetAbsorbency`, `Order.posetAbsorbency_eq_sSup`,
  `Order.absorbsChainArity_posetAbsorbency`, `Order.le_posetAbsorbency_iff`,
  `Order.posetAbsorbency_le_posetDim`, `OrderIso.posetAbsorbency_eq`,
  `Order.posetAbsorbency_orderDual`, `Order.posetAbsorbency_eq_zero_of_exists_isBot_isTop`,
  `Order.posetAbsorbency_eq_zero_of_boundedOrder`,
  `Order.two_le_posetAbsorbency_standardExample`, `Order.posetAbsorbency_standardExample_two`:
  chain-product absorbency and its behavior on bounded posets and standard examples.

## References

* George M. Bergman, *Further thoughts on dimensions of posets*, arXiv:2607.13385 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

universe u v

/-! ### General product bounds, Kirby Baker's theorem, and Boolean hypercubes -/

section ProductBounds

private def prodLeftOrderEmbedding {P Q : Type*} [PartialOrder P] [Preorder Q] (q₀ : Q) :
    P ↪o P × Q :=
  OrderEmbedding.ofMapLEIff (fun p ↦ (p, q₀)) fun _ _ ↦ Prod.mk_le_mk.trans (and_iff_left le_rfl)

private def prodRightOrderEmbedding {P Q : Type*} [Preorder P] [PartialOrder Q] (p₀ : P) :
    Q ↪o P × Q :=
  OrderEmbedding.ofMapLEIff (fun q ↦ (p₀, q)) fun _ _ ↦ Prod.mk_le_mk.trans (and_iff_right le_rfl)

private def prodCongrOrderIso {A B C D : Type*} [Preorder A] [Preorder B]
    [Preorder C] [Preorder D] (e₁ : A ≃o B) (e₂ : C ≃o D) : A × C ≃o B × D where
  toFun ac := (e₁ ac.1, e₂ ac.2)
  invFun bd := (e₁.symm bd.1, e₂.symm bd.2)
  left_inv ac := Prod.ext (e₁.symm_apply_apply ac.1) (e₂.symm_apply_apply ac.2)
  right_inv bd := Prod.ext (e₁.apply_symm_apply bd.1) (e₂.apply_symm_apply bd.2)
  map_rel_iff' := Prod.mk_le_mk.trans (and_congr e₁.le_iff_le e₂.le_iff_le)

/-- Slicing along an element of a nonempty finite partial order $Q$ embeds $P \hookrightarrow_o
P \times Q$, yielding $\dim(P) \le \dim(P \times Q)$. -/
theorem posetDim_left_le_prod (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] : posetDim P ≤ posetDim (P × Q) :=
  let ⟨q₀⟩ := ‹Nonempty Q›; (prodLeftOrderEmbedding q₀).posetDim_le

/-- Slicing along an element of a nonempty finite partial order $P$ embeds $Q \hookrightarrow_o
P \times Q$, yielding $\dim(Q) \le \dim(P \times Q)$. -/
theorem posetDim_right_le_prod (P Q : Type*) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] : posetDim Q ≤ posetDim (P × Q) :=
  let ⟨p₀⟩ := ‹Nonempty P›; (prodRightOrderEmbedding p₀).posetDim_le

/-- Lower bound for direct products of finite nonempty partial orders:
$\max(\dim(P), \dim(Q)) \le \dim(P \times Q)$. -/
theorem max_posetDim_le_prod (P Q : Type*) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    max (posetDim P) (posetDim Q) ≤ posetDim (P × Q) :=
  max_le (posetDim_left_le_prod P Q) (posetDim_right_le_prod P Q)

/-- Symmetry of finite poset dimension under swapping direct-product factors:
$\dim(P \times Q) = \dim(Q \times P)$. -/
theorem posetDim_prod_comm (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] :
    posetDim (P × Q) = posetDim (Q × P) :=
  (OrderIso.prodComm : P × Q ≃o Q × P).posetDim_eq

/-- Associativity of finite poset dimension on direct products:
$\dim((P \times Q) \times R) = \dim(P \times (Q \times R))$. -/
theorem posetDim_prod_assoc (P Q R : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] [PartialOrder R] [Finite R] :
    posetDim ((P × Q) × R) = posetDim (P × Q × R) :=
  (OrderIso.prodAssoc P Q R).posetDim_eq

/-- Subadditivity of finite poset dimension under direct products:
$\dim(P \times Q) \le \dim(P) + \dim(Q)$. -/
theorem posetDim_prod_le (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] :
    posetDim (P × Q) ≤ posetDim P + posetDim Q := by
  obtain ⟨f⟩ := posetDim_le_iff_nonempty_orderEmbedding_nat.mp (le_refl (posetDim P))
  obtain ⟨g⟩ := posetDim_le_iff_nonempty_orderEmbedding_nat.mp (le_refl (posetDim Q))
  refine posetDim_le_iff_nonempty_orderEmbedding_nat.mpr ⟨OrderEmbedding.ofMapLEIff
    (fun pq : P × Q ↦ Fin.addCases (f pq.1) (g pq.2)) fun a b ↦ ?_⟩
  refine ⟨fun h ↦ ⟨f.le_iff_le.mp fun i ↦ ?_, g.le_iff_le.mp fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  · simpa only [Fin.addCases_left] using h (Fin.castAdd (posetDim Q) i)
  · simpa only [Fin.addCases_right] using h (Fin.natAdd (posetDim P) j)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa only [Fin.addCases_left] using f.monotone h₁ i
    · simpa only [Fin.addCases_right] using g.monotone h₂ j

/-- Multiplying on the left by a nonempty subsingleton partial order preserves finite poset
dimension: $\dim(P \times Q) = \dim(Q)$. -/
theorem posetDim_prod_of_subsingleton_left (P Q : Type*) [PartialOrder P] [Nonempty P]
    [Subsingleton P] [PartialOrder Q] [Finite Q] :
    posetDim (P × Q) = posetDim Q :=
  le_antisymm
    ((posetDim_prod_le P Q).trans (by simp [posetDim_of_subsingleton P]))
    (posetDim_right_le_prod P Q)

/-- Multiplying on the right by a nonempty subsingleton partial order preserves finite poset
dimension: $\dim(P \times Q) = \dim(P)$. -/
theorem posetDim_prod_of_subsingleton_right (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Nonempty Q] [Subsingleton Q] :
    posetDim (P × Q) = posetDim P :=
  (posetDim_prod_comm P Q).trans (posetDim_prod_of_subsingleton_left Q P)

private def piOrderIsoCongrLeft {α β : Type*} (P : β → Type*) [∀ b, Preorder (P b)]
    (e : α ≃ β) : (∀ b, P b) ≃o (∀ a, P (e a)) :=
  { Equiv.piCongrLeft' P e.symm with
    map_rel_iff' := ⟨fun h b ↦ by
      have hb := h (e.symm b)
      dsimp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm] at hb
      exact e.apply_symm_apply b ▸ hb,
      fun h a ↦ h (e a)⟩ }

private lemma posetDim_pi_fin_le :
    ∀ (n : ℕ) (P : Fin n → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)],
      posetDim (∀ i, P i) ≤ ∑ i, posetDim (P i)
  | 0, P, _, _ => by simp [posetDim_of_subsingleton (∀ i : Fin 0, P i)]
  | n + 1, P, _, _ => by
    rw [(Fin.consOrderIso P).symm.posetDim_eq, Fin.sum_univ_succ]
    exact (posetDim_prod_le (P 0) (∀ i : Fin n, P i.succ)).trans
      (Nat.add_le_add_left (posetDim_pi_fin_le n (fun i ↦ P i.succ)) _)

/-- Subadditivity of finite poset dimension over finite indexed products:
$\dim\bigl(\prod_{i} P_i\bigr) \le \sum_{i} \dim(P_i)$. -/
theorem posetDim_pi_le {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] :
    posetDim (∀ i, P i) ≤ ∑ i, posetDim (P i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [(piOrderIsoCongrLeft P e).posetDim_eq, ← e.sum_comp (fun i ↦ posetDim (P i))]
  exact posetDim_pi_fin_le (Fintype.card ι) (fun k ↦ P (e k))

/-- Kelly–Trotter half-bound for Kirby Baker's theorem: in any `Fin d`-indexed realizer $L$ of
$P \times Q$, the coordinates $r$ in which $(1_P, 0_Q) \not\le_{L_r} (0_P, 1_Q)$ restrict along
$x \mapsto (x, 0_Q)$ to a realizer of $P$. -/
private lemma posetDim_le_card_filter_not_realizer {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] {d : ℕ} {L : Fin d → P × Q → P × Q → Prop} (hL : IsRealizer L)
    {bP tP : P} (hbP : IsBot bP) (htP : IsTop tP)
    {bQ tQ : Q} (hbQ : IsBot bQ) [DecidablePred fun r ↦ L r (tP, bQ) (bP, tQ)] :
    posetDim P ≤ (Finset.univ.filter fun r ↦ ¬ L r (tP, bQ) (bP, tQ)).card := by
  let S : Finset (Fin d) := Finset.univ.filter fun r ↦ ¬ L r (tP, bQ) (bP, tQ)
  have hcomap : IsRealizer (fun r : Fin d ↦ fun x y : P ↦ L r (x, bQ) (y, bQ)) :=
    hL.comap (prodLeftOrderEmbedding bQ)
  let M : S → P → P → Prop := fun r x y ↦ L r.val (x, bQ) (y, bQ)
  have hM : IsRealizer M := by
    refine IsRealizer.of_forall_isLinearOrder (fun r ↦ hcomap.isLinearOrder r.val) fun x y ↦ ?_
    refine ⟨fun hxy r ↦ hcomap.le_of_le r.val hxy, fun hall ↦ ?_⟩
    by_contra hxy
    have hnot : ¬ ((x, bQ) : P × Q) ≤ (y, tQ) := fun h ↦ hxy h.1
    obtain ⟨r, -, hr_not⟩ := hL.exists_swap_of_not_le hnot
    have hrS : r ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hrA ↦ hr_not ?_⟩
      have h1 : L r (x, bQ) (tP, bQ) := hL.le_of_le r ⟨htP x, le_rfl⟩
      have h2 : L r (bP, tQ) (y, tQ) := hL.le_of_le r ⟨hbP y, le_rfl⟩
      exact (hL.isLinearOrder r).trans _ _ _ ((hL.isLinearOrder r).trans _ _ _ h1 hrA) h2
    have hxy_r : L r (x, bQ) (y, bQ) := hall ⟨r, hrS⟩
    have hy_bt : L r (y, bQ) (y, tQ) := hL.le_of_le r ⟨le_rfl, hbQ tQ⟩
    exact hr_not ((hL.isLinearOrder r).trans _ _ _ hxy_r hy_bt)
  exact posetDim_le_iff_exists_isRealizer.mpr ⟨M ∘ S.equivFin.symm, hM.comp_equiv S.equivFin.symm⟩

/-- **Kirby Baker's theorem** (unbundled `IsBot` / `IsTop` form): if $P$ and $Q$ are finite
partial orders each possessing both a least element and a greatest element, then
$\dim(P \times Q) = \dim(P) + \dim(Q)$. -/
theorem posetDim_prod_of_exists_isBot_isTop {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (hbP : ∃ b : P, IsBot b) (htP : ∃ t : P, IsTop t)
    (hbQ : ∃ b : Q, IsBot b) (htQ : ∃ t : Q, IsTop t) :
    posetDim (P × Q) = posetDim P + posetDim Q := by
  classical
  refine le_antisymm (posetDim_prod_le P Q) ?_
  obtain ⟨bP, hbP⟩ := hbP; obtain ⟨tP, htP⟩ := htP
  obtain ⟨bQ, hbQ⟩ := hbQ; obtain ⟨tQ, htQ⟩ := htQ
  obtain ⟨L, hL⟩ := exists_isRealizer_posetDim (P × Q)
  have hP := posetDim_le_card_filter_not_realizer hL hbP htP hbQ (tQ := tQ)
  have hL_swap : IsRealizer (fun r (qp₁ qp₂ : Q × P) ↦ L r qp₁.swap qp₂.swap) :=
    hL.comap OrderIso.prodComm.toOrderEmbedding
  have hQ : posetDim Q ≤ (Finset.univ.filter fun r ↦ ¬ L r (bP, tQ) (tP, bQ)).card :=
    posetDim_le_card_filter_not_realizer hL_swap hbQ htQ hbP (tQ := tP)
  have hsub : (Finset.univ.filter fun r ↦ ¬ L r (bP, tQ) (tP, bQ)) ⊆
      Finset.univ.filter fun r ↦ L r (tP, bQ) (bP, tQ) := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      ((hL.isLinearOrder r).total (tP, bQ) (bP, tQ)).resolve_right (Finset.mem_filter.mp hr).2⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (posetDim (P × Q))))) (fun r ↦ L r (tP, bQ) (bP, tQ))
  have hQ' := hQ.trans (Finset.card_le_card hsub)
  have hsum : posetDim P + posetDim Q ≤
      (Finset.univ.filter fun r ↦ L r (tP, bQ) (bP, tQ)).card +
        (Finset.univ.filter fun r ↦ ¬ L r (tP, bQ) (bP, tQ)).card := by omega
  simpa only [hcard, Finset.card_univ, Fintype.card_fin] using hsum

/-- **Kirby Baker's theorem** (`BoundedOrder` form): for any finite bounded partial orders $P$ and
$Q$, $\dim(P \times Q) = \dim(P) + \dim(Q)$. -/
theorem posetDim_prod_of_boundedOrder (P Q : Type*) [PartialOrder P] [Finite P]
    [BoundedOrder P] [PartialOrder Q] [Finite Q] [BoundedOrder Q] :
    posetDim (P × Q) = posetDim P + posetDim Q :=
  posetDim_prod_of_exists_isBot_isTop ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩ ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩

private lemma posetDim_pi_fin_of_boundedOrder :
    ∀ (n : ℕ) (P : Fin n → Type*) [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)]
      [∀ i, BoundedOrder (P i)],
      posetDim (∀ i, P i) = ∑ i, posetDim (P i)
  | 0, P, _, _, _ => by simp [posetDim_of_subsingleton (∀ i : Fin 0, P i)]
  | n + 1, P, _, _, _ => by
    rw [(Fin.consOrderIso P).symm.posetDim_eq, posetDim_prod_of_boundedOrder, Fin.sum_univ_succ,
      posetDim_pi_fin_of_boundedOrder n (fun i ↦ P i.succ)]

/-- Iterated Kirby Baker additivity over finite indexed products of finite bounded partial orders:
$\dim\bigl(\prod_{i} P_i\bigr) = \sum_{i} \dim(P_i)$. -/
theorem posetDim_pi_of_boundedOrder {ι : Type*} [Fintype ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, BoundedOrder (P i)] :
    posetDim (∀ i, P i) = ∑ i, posetDim (P i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [(piOrderIsoCongrLeft P e).posetDim_eq, ← e.sum_comp (fun i ↦ posetDim (P i))]
  exact posetDim_pi_fin_of_boundedOrder (Fintype.card ι) (fun k ↦ P (e k))

/-- The $n$-dimensional Boolean hypercube `Fin n → Fin 2` has order dimension $n$. -/
@[simp] theorem posetDim_pi_fin_two (n : ℕ) : posetDim (Fin n → Fin 2) = n := by
  rw [posetDim_pi_of_boundedOrder]; simp [posetDim_fin_two]

/-- The $n$-dimensional Boolean hypercube `Fin n → Bool` has order dimension $n$. -/
@[simp] theorem posetDim_pi_bool (n : ℕ) : posetDim (Fin n → Bool) = n := by
  rw [posetDim_pi_of_boundedOrder]; simp [posetDim_bool]

/-- The $4$-element Boolean square `Fin 2 × Fin 2` has order dimension $2$. -/
@[simp] theorem posetDim_fin_two_prod_fin_two : posetDim (Fin 2 × Fin 2) = 2 := by
  rw [posetDim_prod_of_boundedOrder, posetDim_fin_two]

end ProductBounds

/-! ### Standard examples $S_n$, two-chain absorption, and sharpness at $n = 2$ -/

/-- For $n \in \mathbb{N}$, the *standard example* $S_n$ is the finite partial order of cardinality
$2n$ with $n$ lower elements $a_i$ (`upper = false`) and $n$ upper elements $b_i$ (`upper = true`)
indexed by $i \in \mathrm{Fin}\,n$, ordered by reflexivity and $a_i < b_j \iff i \neq j$. -/
@[ext]
structure StandardExample (n : ℕ) where
  /-- Layer indicator: `false` for minimal elements $a_i$ and `true` for maximal elements $b_i$. -/
  upper : Bool
  /-- Coordinate index $i \in \{0, \dots, n - 1\}$. -/
  idx : Fin n
  deriving DecidableEq

namespace StandardExample

/-- The $i$-th lower element $a_i = (\mathrm{false}, i)$ of `Order.StandardExample n`. -/
def atom {n : ℕ} (i : Fin n) : StandardExample n := ⟨false, i⟩

/-- The $i$-th upper element $b_i = (\mathrm{true}, i)$ of `Order.StandardExample n`. -/
def coatom {n : ℕ} (i : Fin n) : StandardExample n := ⟨true, i⟩

@[simp, grind =] lemma upper_atom {n : ℕ} (i : Fin n) : (atom i).upper = false := rfl

@[simp, grind =] lemma idx_atom {n : ℕ} (i : Fin n) : (atom i).idx = i := rfl

@[simp, grind =] lemma upper_coatom {n : ℕ} (i : Fin n) : (coatom i).upper = true := rfl

@[simp, grind =] lemma idx_coatom {n : ℕ} (i : Fin n) : (coatom i).idx = i := rfl

@[simp] lemma atom_inj {n : ℕ} {i j : Fin n} : atom i = atom j ↔ i = j :=
  ⟨fun h ↦ congrArg idx h, congrArg atom⟩

@[simp] lemma coatom_inj {n : ℕ} {i j : Fin n} : coatom i = coatom j ↔ i = j :=
  ⟨fun h ↦ congrArg idx h, congrArg coatom⟩

@[simp] lemma atom_ne_coatom {n : ℕ} (i j : Fin n) : atom i ≠ coatom j :=
  fun h ↦ Bool.false_ne_true (congrArg upper h)

@[simp] lemma coatom_ne_atom {n : ℕ} (i j : Fin n) : coatom i ≠ atom j :=
  (atom_ne_coatom j i).symm

/-- Every element of `Order.StandardExample n` is either `atom i` or `coatom i`. -/
theorem eq_atom_or_coatom {n : ℕ} (x : StandardExample n) :
    (∃ i, x = atom i) ∨ (∃ i, x = coatom i) := by
  rcases x with ⟨false | true, i⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Canonical equivalence between `Order.StandardExample n` and `Bool × Fin n`. -/
def equivBoolProdFin (n : ℕ) : StandardExample n ≃ Bool × Fin n where
  toFun x := (x.upper, x.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivBoolProdFin_apply {n : ℕ} (x : StandardExample n) :
    equivBoolProdFin n x = (x.upper, x.idx) := rfl

@[simp] lemma equivBoolProdFin_symm_apply {n : ℕ} (p : Bool × Fin n) :
    (equivBoolProdFin n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite enumeration of `Order.StandardExample n` transported from `Bool × Fin n`. -/
instance instFintype (n : ℕ) : Fintype (StandardExample n) :=
  Fintype.ofEquiv (Bool × Fin n) (equivBoolProdFin n).symm

/-- The cardinality of `Order.StandardExample n` as a `Fintype` is $2n$. -/
@[simp] theorem card (n : ℕ) : Fintype.card (StandardExample n) = 2 * n := by
  simp [Fintype.ofEquiv_card (equivBoolProdFin n).symm]

/-- The `Nat.card` of `Order.StandardExample n` is $2n$. -/
theorem natCard (n : ℕ) : Nat.card (StandardExample n) = 2 * n := by
  rw [Nat.card_eq_fintype_card, card]

/-- `Order.StandardExample 0` has no elements. -/
instance instIsEmptyZero : IsEmpty (StandardExample 0) := ⟨fun x ↦ x.idx.elim0⟩

/-- Canonical default element `atom 0` in `Order.StandardExample (n + 1)`. -/
instance instInhabitedSucc (n : ℕ) : Inhabited (StandardExample (n + 1)) := ⟨atom 0⟩

/-- `Order.StandardExample n` is nonempty whenever $n \neq 0$. -/
instance instNonempty (n : ℕ) [NeZero n] : Nonempty (StandardExample n) :=
  ⟨atom ⟨0, NeZero.pos n⟩⟩

/-- `Order.StandardExample n` has at least two distinct elements whenever $n \neq 0$. -/
instance instNontrivial (n : ℕ) [NeZero n] : Nontrivial (StandardExample n) :=
  ⟨⟨atom ⟨0, NeZero.pos n⟩, coatom ⟨0, NeZero.pos n⟩, atom_ne_coatom _ _⟩⟩

/-- Crown partial order on `Order.StandardExample n`, where $a_i < b_j$ iff $i \neq j$. -/
instance instPartialOrder (n : ℕ) : PartialOrder (StandardExample n) where
  le x y := x = y ∨ (x.upper = false ∧ y.upper = true ∧ x.idx ≠ y.idx)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy, hne⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _, _⟩
      · exact Or.inr ⟨hx, hy, hne⟩
      · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx, hy, _⟩; · rfl
    rcases hyx with rfl | ⟨hy', _, _⟩; · rfl
    exact (Bool.false_ne_true (hy'.symm.trans hy)).elim

/-- Decidable relation instance for $\le$ on `Order.StandardExample n`. -/
instance instDecidableLE (n : ℕ) : DecidableRel ((· ≤ ·) : StandardExample n → _ → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ (x.upper = false ∧ y.upper = true ∧ x.idx ≠ y.idx)))

/-- Decidable relation instance for $<$ on `Order.StandardExample n`. -/
instance instDecidableLT (n : ℕ) : DecidableRel ((· < ·) : StandardExample n → _ → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Definitional characterization of $\le$ in `Order.StandardExample n`. -/
lemma le_def {n : ℕ} {x y : StandardExample n} :
    x ≤ y ↔ x = y ∨ (x.upper = false ∧ y.upper = true ∧ x.idx ≠ y.idx) := Iff.rfl

/-- Characterization of strict inequality $<$ in `Order.StandardExample n`: $x < y$ holds if and
only if $x = a_i$ and $y = b_j$ with $i \neq j$. -/
lemma lt_iff {n : ℕ} {x y : StandardExample n} :
    x < y ↔ x.upper = false ∧ y.upper = true ∧ x.idx ≠ y.idx := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  refine ⟨fun ⟨hxy, hyx⟩ ↦ hxy.resolve_left fun heq ↦ hyx (Or.inl heq.symm),
    fun ⟨hx, hy, hne⟩ ↦ ⟨Or.inr ⟨hx, hy, hne⟩, ?_⟩⟩
  rintro (rfl | ⟨hy', _, _⟩)
  · exact Bool.false_ne_true (hx.symm.trans hy)
  · exact Bool.false_ne_true (hy'.symm.trans hy)

@[simp, grind =] theorem atom_le_atom_iff {n : ℕ} {i j : Fin n} : atom i ≤ atom j ↔ i = j := by
  simp [le_def]

@[simp, grind =] theorem coatom_le_coatom_iff {n : ℕ} {i j : Fin n} :
    coatom i ≤ coatom j ↔ i = j := by simp [le_def]

@[simp, grind =] theorem atom_le_coatom_iff {n : ℕ} {i j : Fin n} : atom i ≤ coatom j ↔ i ≠ j := by
  simp [le_def, atom_ne_coatom]

@[simp] theorem not_coatom_le_atom {n : ℕ} (i j : Fin n) : ¬ coatom i ≤ atom j := by
  simp [le_def, coatom_ne_atom]

@[simp] theorem not_atom_lt_atom {n : ℕ} (i j : Fin n) : ¬ atom i < atom j := by simp [lt_iff]

@[simp] theorem not_coatom_lt_coatom {n : ℕ} (i j : Fin n) : ¬ coatom i < coatom j := by
  simp [lt_iff]

@[simp, grind =] theorem atom_lt_coatom_iff {n : ℕ} {i j : Fin n} : atom i < coatom j ↔ i ≠ j := by
  simp [lt_iff]

@[simp] theorem not_coatom_lt_atom {n : ℕ} (i j : Fin n) : ¬ coatom i < atom j := by simp [lt_iff]

/-- Self-duality of `Order.StandardExample n` exchanging `atom i` and `coatom i`. -/
def dualOrderIso (n : ℕ) : (StandardExample n)ᵒᵈ ≃o StandardExample n where
  toFun x := ⟨!(OrderDual.ofDual x).upper, (OrderDual.ofDual x).idx⟩
  invFun x := OrderDual.toDual ⟨!x.upper, x.idx⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_rel_iff' := by
    intro x y
    change (⟨!(OrderDual.ofDual x).upper, (OrderDual.ofDual x).idx⟩ : StandardExample n) ≤
        ⟨!(OrderDual.ofDual y).upper, (OrderDual.ofDual y).idx⟩ ↔
      OrderDual.ofDual y ≤ OrderDual.ofDual x
    rcases eq_atom_or_coatom (OrderDual.ofDual x) with ⟨i, hx⟩ | ⟨i, hx⟩ <;>
      rcases eq_atom_or_coatom (OrderDual.ofDual y) with ⟨j, hy⟩ | ⟨j, hy⟩ <;>
      rw [hx, hy]
    · exact coatom_le_coatom_iff.trans (eq_comm.trans atom_le_atom_iff.symm)
    · exact iff_of_false (not_coatom_le_atom i j) (not_coatom_le_atom j i)
    · exact atom_le_coatom_iff.trans (ne_comm.trans atom_le_coatom_iff.symm)
    · exact atom_le_atom_iff.trans (eq_comm.trans coatom_le_coatom_iff.symm)

/-- Definitional unfolding of the forward map of `Order.StandardExample.dualOrderIso`. -/
lemma dualOrderIso_def (n : ℕ) :
    ⇑(dualOrderIso n) = fun x ↦ ⟨!(OrderDual.ofDual x).upper, (OrderDual.ofDual x).idx⟩ := rfl

@[simp, grind =] lemma dualOrderIso_toDual_atom {n : ℕ} (i : Fin n) :
    dualOrderIso n (OrderDual.toDual (atom i)) = coatom i := rfl

@[simp, grind =] lemma dualOrderIso_toDual_coatom {n : ℕ} (i : Fin n) :
    dualOrderIso n (OrderDual.toDual (coatom i)) = atom i := rfl

@[simp, grind =] lemma dualOrderIso_symm_atom {n : ℕ} (i : Fin n) :
    (dualOrderIso n).symm (atom i) = OrderDual.toDual (coatom i) := rfl

@[simp, grind =] lemma dualOrderIso_symm_coatom {n : ℕ} (i : Fin n) :
    (dualOrderIso n).symm (coatom i) = OrderDual.toDual (atom i) := rfl

end StandardExample

/-- Order isomorphism `StandardExample 2 ≃o Fin 2 ⊕ Fin 2` decomposing $S_2$ into the two disjoint
$2$-element chains $a_0 < b_1$ (`Sum.inl`) and $a_1 < b_0$ (`Sum.inr`). -/
def _root_.OrderIso.standardExampleTwo : StandardExample 2 ≃o Fin 2 ⊕ Fin 2 where
  toFun x :=
    if x.upper then
      if x.idx = 1 then Sum.inl 1 else Sum.inr 1
    else
      if x.idx = 0 then Sum.inl 0 else Sum.inr 0
  invFun s :=
    match s with
    | Sum.inl b => if b = 0 then StandardExample.atom 0 else StandardExample.coatom 1
    | Sum.inr b => if b = 0 then StandardExample.atom 1 else StandardExample.coatom 0
  left_inv x := by
    rcases x with ⟨false | true, i⟩ <;> fin_cases i <;> rfl
  right_inv s := by
    rcases s with b | b <;> fin_cases b <;> rfl
  map_rel_iff' := by
    intro x y
    change (if x.upper then if x.idx = 1 then (Sum.inl 1 : Fin 2 ⊕ Fin 2) else Sum.inr 1
        else if x.idx = 0 then Sum.inl 0 else Sum.inr 0) ≤
      (if y.upper then if y.idx = 1 then Sum.inl 1 else Sum.inr 1
        else if y.idx = 0 then Sum.inl 0 else Sum.inr 0) ↔ x ≤ y
    rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      fin_cases i <;> fin_cases j <;> simp

@[simp] lemma _root_.OrderIso.standardExampleTwo_atom_zero :
    OrderIso.standardExampleTwo (StandardExample.atom 0) = Sum.inl 0 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_coatom_one :
    OrderIso.standardExampleTwo (StandardExample.coatom 1) = Sum.inl 1 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_atom_one :
    OrderIso.standardExampleTwo (StandardExample.atom 1) = Sum.inr 0 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_coatom_zero :
    OrderIso.standardExampleTwo (StandardExample.coatom 0) = Sum.inr 1 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_symm_inl_zero :
    OrderIso.standardExampleTwo.symm (Sum.inl 0) = StandardExample.atom 0 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_symm_inl_one :
    OrderIso.standardExampleTwo.symm (Sum.inl 1) = StandardExample.coatom 1 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_symm_inr_zero :
    OrderIso.standardExampleTwo.symm (Sum.inr 0) = StandardExample.atom 1 := rfl

@[simp] lemma _root_.OrderIso.standardExampleTwo_symm_inr_one :
    OrderIso.standardExampleTwo.symm (Sum.inr 1) = StandardExample.coatom 0 := rfl

section StandardExampleDim

/-- The empty standard example $S_0$ has order dimension $0$. -/
@[simp] theorem posetDim_standardExample_zero : posetDim (StandardExample 0) = 0 :=
  posetDim_of_subsingleton (StandardExample 0)

/-- The $2$-element antichain $S_1 = \{a_0, b_0\}$ has order dimension $2$. -/
@[simp] theorem posetDim_standardExample_one : posetDim (StandardExample 1) = 2 :=
  le_antisymm
    ((posetDim_le_natCard (StandardExample 1)).trans (by simp))
    (two_le_posetDim_iff.mpr ⟨StandardExample.atom 0, StandardExample.coatom 0, by simp, by simp⟩)

private lemma exists_fin_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ k : Fin n, i ≠ k := by
  by_cases h0 : i ≠ ⟨0, by omega⟩
  · exact ⟨⟨0, by omega⟩, h0⟩
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp only [ne_eq, Fin.ext_iff] at h0 ⊢
    omega

/-- **Dimension of the standard examples**: for every $n \ge 2$, $\dim(S_n) = n$. -/
theorem posetDim_standardExample {n : ℕ} (hn : 2 ≤ n) : posetDim (StandardExample n) = n := by
  refine le_antisymm ?_ ?_
  · let φ : StandardExample n → Fin n → ℕ := fun x k ↦
      if x.upper then (if x.idx = k then 0 else 2) else (if x.idx = k then 1 else 0)
    refine posetDim_le_iff_nonempty_orderEmbedding_nat.mpr
      ⟨OrderEmbedding.ofMapLEIff φ fun x y ↦ ?_⟩
    rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [StandardExample.atom_le_atom_iff]
      refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ le_rfl⟩
      have hi := h i; have hji : j ≠ i := Ne.symm hij
      simp only [φ, StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
        ↓reduceIte, hji] at hi; omega
    · simp only [StandardExample.atom_le_coatom_iff]
      refine ⟨fun h hij ↦ ?_, fun hij k ↦ ?_⟩
      · subst hij; have hi := h i
        simp only [φ, StandardExample.upper_atom, StandardExample.idx_atom,
          StandardExample.upper_coatom, StandardExample.idx_coatom, Bool.false_eq_true,
          ↓reduceIte] at hi; omega
      · by_cases hik : i = k
        · subst hik; simp [φ, hij.symm]
        · by_cases hjk : j = k <;> simp [φ, hik, hjk]
    · simp only [StandardExample.not_coatom_le_atom, iff_false]; intro h
      by_cases hij : i = j
      · subst hij; obtain ⟨k, hik⟩ := exists_fin_ne_of_two_le hn i; have hk := h k
        simp only [φ, StandardExample.upper_coatom, StandardExample.idx_coatom,
          StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
          ↓reduceIte, hik] at hk; omega
      · have hj := h j
        simp only [φ, StandardExample.upper_coatom, StandardExample.idx_coatom,
          StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
          ↓reduceIte, hij] at hj; omega
    · simp only [StandardExample.coatom_le_coatom_iff]
      refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ le_rfl⟩
      have hj := h j
      simp only [φ, StandardExample.upper_coatom, StandardExample.idx_coatom, ↓reduceIte,
        hij] at hj; omega
  · obtain ⟨L, hL⟩ := exists_isRealizer_posetDim (StandardExample n)
    have hex : ∀ i : Fin n, ∃ r : Fin (posetDim (StandardExample n)),
        L r (StandardExample.coatom i) (StandardExample.atom i) ∧
          ¬ L r (StandardExample.atom i) (StandardExample.coatom i) :=
      fun i ↦ hL.exists_swap_of_not_le (by simp)
    choose f hf using hex
    have hinj : Function.Injective f := fun i j hij_eq ↦ by_contra fun hij ↦
      (hf i).2 ((hL.isLinearOrder (f i)).trans _ _ _
        ((hL.isLinearOrder (f i)).trans _ _ _
          (hL.le_of_le (f i) (StandardExample.atom_le_coatom_iff.mpr hij))
          (hij_eq ▸ (hf j).1))
        (hL.le_of_le (f i) (StandardExample.atom_le_coatom_iff.mpr (Ne.symm hij))))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private lemma exists_fin_ne_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_⟩
      simp only [ne_eq, Fin.ext_iff] at h0 h1 ⊢
      omega

/-- **Two-chain absorption of $S_n$ for $n \ge 3$**: for any finite nonempty linear orders $T_0$ and
$T_1$ and every $n \ge 3$, $\dim((T_0 \times T_1) \times S_n) = n$. -/
theorem posetDim_chain_prod_chain_prod_standardExample {T₀ T₁ : Type*}
    [LinearOrder T₀] [Finite T₀] [Nonempty T₀]
    [LinearOrder T₁] [Finite T₁] [Nonempty T₁] {n : ℕ} (hn : 3 ≤ n) :
    posetDim ((T₀ × T₁) × StandardExample n) = n := by
  refine le_antisymm ?_ ?_
  · let ψ : (T₀ × T₁) × StandardExample n → Fin n → T₀ ⊕ₗ T₁ := fun p k ↦
      if p.2.upper then
        if p.2.idx = k then toLex (Sum.inl p.1.1) else toLex (Sum.inr p.1.2)
      else
        if p.2.idx = k then toLex (Sum.inr p.1.2) else toLex (Sum.inl p.1.1)
    refine posetDim_le_iff.mpr ⟨fun _ ↦ T₀ ⊕ₗ T₁, fun _ ↦ inferInstance,
      ⟨OrderEmbedding.ofMapLEIff ψ fun p q ↦ ?_⟩⟩
    rcases p with ⟨⟨u, v⟩, x⟩; rcases q with ⟨⟨u', v'⟩, y⟩
    rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨fun h ↦ ?_, fun ⟨⟨hu, hv⟩, hxy⟩ k ↦ ?_⟩
      · have hij : i = j := by_contra fun hij ↦ by
          have hi := h i; have hji : j ≠ i := Ne.symm hij
          simp only [ψ, StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
            ↓reduceIte, hji] at hi
          exact Sum.Lex.not_inr_le_inl hi
        subst hij
        have hv : v ≤ v' := by
          simpa only [ψ, StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
            ↓reduceIte, Sum.Lex.inr_le_inr_iff] using h i
        obtain ⟨k, hki, -⟩ := exists_fin_ne_ne_of_three_le hn i i
        have hu : u ≤ u' := by
          simpa only [ψ, StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true,
            ↓reduceIte, hki.symm, Sum.Lex.inl_le_inl_iff] using h k
        exact ⟨⟨hu, hv⟩, le_rfl⟩
      · rcases StandardExample.atom_le_atom_iff.mp hxy with rfl
        by_cases hik : i = k <;> simp [ψ, hik, hu, hv]
    · refine ⟨fun h ↦ ?_, fun ⟨⟨hu, hv⟩, hxy⟩ k ↦ ?_⟩
      · have hij : i ≠ j := fun hij ↦ by
          subst hij; have hi := h i
          simp only [ψ, StandardExample.upper_atom, StandardExample.idx_atom,
            StandardExample.upper_coatom, StandardExample.idx_coatom, Bool.false_eq_true,
            ↓reduceIte] at hi
          exact Sum.Lex.not_inr_le_inl hi
        have hv : v ≤ v' := by
          simpa only [ψ, StandardExample.upper_atom, StandardExample.idx_atom,
            StandardExample.upper_coatom, StandardExample.idx_coatom, Bool.false_eq_true,
            ↓reduceIte, hij.symm, Sum.Lex.inr_le_inr_iff] using h i
        have hu : u ≤ u' := by
          simpa only [ψ, StandardExample.upper_atom, StandardExample.idx_atom,
            StandardExample.upper_coatom, StandardExample.idx_coatom, Bool.false_eq_true,
            ↓reduceIte, hij, Sum.Lex.inl_le_inl_iff] using h j
        exact ⟨⟨hu, hv⟩, StandardExample.atom_le_coatom_iff.mpr hij⟩
      · have hij : i ≠ j := StandardExample.atom_le_coatom_iff.mp hxy
        by_cases hik : i = k
        · subst hik; simp [ψ, hij.symm, hv]
        · by_cases hjk : j = k
          · subst hjk; simp [ψ, hik, hu]
          · simp [ψ, hik, hjk]
    · simp only [Prod.mk_le_mk, StandardExample.not_coatom_le_atom, and_false, iff_false]; intro h
      obtain ⟨k, hki, hkj⟩ := exists_fin_ne_ne_of_three_le hn i j; have hk := h k
      simp only [ψ, StandardExample.upper_coatom, StandardExample.idx_coatom,
        StandardExample.upper_atom, StandardExample.idx_atom, Bool.false_eq_true, ↓reduceIte,
        hki.symm, hkj.symm] at hk
      exact Sum.Lex.not_inr_le_inl hk
    · refine ⟨fun h ↦ ?_, fun ⟨⟨hu, hv⟩, hxy⟩ k ↦ ?_⟩
      · have hij : i = j := by_contra fun hij ↦ by
          have hj := h j
          simp only [ψ, StandardExample.upper_coatom, StandardExample.idx_coatom, ↓reduceIte,
            hij] at hj
          exact Sum.Lex.not_inr_le_inl hj
        subst hij
        have hu : u ≤ u' := by
          simpa only [ψ, StandardExample.upper_coatom, StandardExample.idx_coatom, ↓reduceIte,
            Sum.Lex.inl_le_inl_iff] using h i
        obtain ⟨k, hki, -⟩ := exists_fin_ne_ne_of_three_le hn i i
        have hv : v ≤ v' := by
          simpa only [ψ, StandardExample.upper_coatom, StandardExample.idx_coatom, ↓reduceIte,
            hki.symm, Sum.Lex.inr_le_inr_iff] using h k
        exact ⟨⟨hu, hv⟩, le_rfl⟩
      · rcases StandardExample.coatom_le_coatom_iff.mp hxy with rfl
        by_cases hik : i = k <;> simp [ψ, hik, hu, hv]
  · exact (posetDim_standardExample (by omega : 2 ≤ n)).symm.trans_le
      (posetDim_right_le_prod (T₀ × T₁) (StandardExample n))

/-- Multiplying $S_n$ ($n \ge 3$) by the $4$-element Boolean square `Fin 2 × Fin 2` leaves its order
dimension unchanged at $n$, witnessing an additive product-dimension defect of $2$. -/
theorem posetDim_fin_two_prod_fin_two_prod_standardExample {n : ℕ} (hn : 3 ≤ n) :
    posetDim ((Fin 2 × Fin 2) × StandardExample n) = n :=
  posetDim_chain_prod_chain_prod_standardExample hn

/-- Single-chain absorption for $S_2$: for every finite nonempty linear order $T$,
$\dim(T \times S_2) = 2$. -/
theorem posetDim_chain_prod_standardExample_two {T : Type*} [LinearOrder T] [Finite T]
    [Nonempty T] :
    posetDim (T × StandardExample 2) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [(prodCongrOrderIso (OrderIso.refl T) OrderIso.standardExampleTwo).posetDim_eq]
    let step : T → Fin 2 → T ⊕ₗ T := fun t b ↦
      if b = 0 then toLex (Sum.inl t) else toLex (Sum.inr t)
    have hstep : ∀ (t t' : T) (b b' : Fin 2),
        (t ≤ t' ∧ step t b ≤ step t' b') ↔ t ≤ t' ∧ b ≤ b' := fun t t' b b' ↦ by
      fin_cases b <;> fin_cases b' <;> simp [step]
    let f : T × (Fin 2 ⊕ Fin 2) → Fin 2 → (T ⊕ₗ T) ⊕ₗ (T ⊕ₗ T)
      | (t, Sum.inl b), r =>
        if r = 0 then toLex (Sum.inl (toLex (Sum.inl t))) else toLex (Sum.inr (step t b))
      | (t, Sum.inr b), r =>
        if r = 0 then toLex (Sum.inr (toLex (Sum.inl t))) else toLex (Sum.inl (step t b))
    refine posetDim_le_iff.mpr ⟨fun _ ↦ (T ⊕ₗ T) ⊕ₗ (T ⊕ₗ T), fun _ ↦ inferInstance,
      ⟨OrderEmbedding.ofMapLEIff f fun p q ↦ ?_⟩⟩
    rw [Pi.le_def, Fin.forall_fin_two]
    rcases p with ⟨t, b | b⟩ <;> rcases q with ⟨t', b' | b'⟩
    · simpa [f] using hstep t t' b b'
    · simp [f]
    · simp [f]
    · simpa [f] using hstep t t' b b'
  · exact (posetDim_standardExample (n := 2) le_rfl).symm.trans_le
      (posetDim_right_le_prod T (StandardExample 2))

/-- Sharpness at $n = 2$: unlike $S_n$ for $n \ge 3$, multiplying $S_2$ by `Fin 2 × Fin 2` increases
dimension from $2$ to $3$: $\dim((\mathbf{2} \times \mathbf{2}) \times S_2) = 3$. -/
theorem posetDim_fin_two_prod_fin_two_prod_standardExample_two :
    posetDim ((Fin 2 × Fin 2) × StandardExample 2) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [posetDim_prod_assoc]
    exact (posetDim_prod_le (Fin 2) (Fin 2 × StandardExample 2)).trans
      (by rw [posetDim_fin_two, posetDim_chain_prod_standardExample_two])
  · let g : (Fin 3 → Fin 2) ↪o (Fin 2 × Fin 2) × StandardExample 2 :=
      OrderEmbedding.ofMapLEIff
        (fun c ↦ ((c 0, c 1),
          if c 2 = 0 then StandardExample.atom 0 else StandardExample.coatom 1))
        fun c₁ c₂ ↦ by
          rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
          change ((c₁ 0 ≤ c₂ 0 ∧ c₁ 1 ≤ c₂ 1) ∧
              (if c₁ 2 = 0 then StandardExample.atom 0 else StandardExample.coatom 1) ≤
                (if c₂ 2 = 0 then StandardExample.atom 0 else StandardExample.coatom 1)) ↔
            c₁ 0 ≤ c₂ 0 ∧ c₁ 1 ≤ c₂ 1 ∧ c₁ 2 ≤ c₂ 2
          generalize c₁ 2 = x₁, c₂ 2 = x₂
          fin_cases x₁ <;> fin_cases x₂ <;> simp
    simpa only [posetDim_pi_fin_two] using g.posetDim_le

end StandardExampleDim

/-! ### Chain-product absorbency -/

section Absorbency

/-- For a finite partial order $P$ and $k \in \mathbb{N}$, `AbsorbsChainArity P k` states that
multiplying $P$ by any $k$-tuple of finite nonempty canonical chains
$\prod_{i < k} \mathrm{Fin}(m_i)$ ($m_i \ge 1$) leaves $\dim(P)$ unchanged. -/
def AbsorbsChainArity (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) : Prop :=
  ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) →
    posetDim (P × ∀ i, Fin (m i)) = posetDim P

/-- Definitional unfolding of `Order.AbsorbsChainArity`. -/
lemma absorbsChainArity_def (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :
    AbsorbsChainArity P k =
      ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) →
        posetDim (P × ∀ i, Fin (m i)) = posetDim P :=
  rfl

/-- Characterization of `Order.AbsorbsChainArity` on canonical finite chains `Fin (m i)`. -/
@[simp, grind =] lemma absorbsChainArity_iff {P : Type*} [PartialOrder P] [Finite P] {k : ℕ} :
    AbsorbsChainArity P k ↔
      ∀ (m : Fin k → ℕ), (∀ i, 1 ≤ m i) → posetDim (P × ∀ i, Fin (m i)) = posetDim P := Iff.rfl

/-- Universe-polymorphic characterization of `Order.AbsorbsChainArity`: $P$ absorbs $k$ canonical
chains `Fin (m i)` if and only if $\dim(P \times \prod_{i < k} T_i) = \dim(P)$ for every $k$-tuple
of finite nonempty linear orders $T_i$ in `Type u`. -/
theorem absorbsChainArity_iff_univ {P : Type*} [PartialOrder P] [Finite P] {k : ℕ} :
    AbsorbsChainArity P k ↔
      ∀ (T : Fin k → Type u) [∀ i, LinearOrder (T i)] [∀ i, Finite (T i)]
        [∀ i, Nonempty (T i)], posetDim (P × ∀ i, T i) = posetDim P := by
  refine ⟨fun hk T _ _ _ ↦ ?_, fun hT m hm ↦ ?_⟩
  · classical
    have hfin : ∀ i, Fintype (T i) := fun i ↦ Fintype.ofFinite (T i)
    let iso : ∀ i, T i ≃o Fin (Fintype.card (T i)) :=
      fun i ↦ (Fintype.orderIsoFinOfCardEq (T i) rfl).symm
    let e : (P × ∀ i, T i) ≃o (P × ∀ i, Fin (Fintype.card (T i))) :=
      { toFun := fun pf ↦ (pf.1, fun i ↦ iso i (pf.2 i))
        invFun := fun pg ↦ (pg.1, fun i ↦ (iso i).symm (pg.2 i))
        left_inv := fun pf ↦ Prod.ext rfl (funext fun i ↦ (iso i).symm_apply_apply (pf.2 i))
        right_inv := fun pg ↦ Prod.ext rfl (funext fun i ↦ (iso i).apply_symm_apply (pg.2 i))
        map_rel_iff' := fun {a b} ↦ and_congr_right' (forall_congr' fun i ↦ (iso i).le_iff_le) }
    exact e.posetDim_eq.trans (hk (fun i ↦ Fintype.card (T i)) fun _ ↦ Fintype.card_pos)
  · let T : Fin k → Type u := fun i ↦ ULift.{u} (Fin (m i))
    have hne : ∀ i, Nonempty (T i) := fun i ↦ ⟨ULift.up ⟨0, hm i⟩⟩
    let e : (P × ∀ i, Fin (m i)) ≃o (P × ∀ i, T i) :=
      { toFun := fun pf ↦ (pf.1, fun i ↦ ULift.up (pf.2 i))
        invFun := fun pg ↦ (pg.1, fun i ↦ (pg.2 i).down)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact e.posetDim_eq.trans (hT T)

/-- Every finite partial order $P$ absorbs $0$ chains: $0 \in \mathcal{A}(P)$. -/
theorem absorbsChainArity_zero (P : Type*) [PartialOrder P] [Finite P] : AbsorbsChainArity P 0 :=
  fun m _ ↦ posetDim_prod_of_subsingleton_right P (∀ i : Fin 0, Fin (m i))

/-- Downward closure of absorbed chain arities: if $k_1 \le k_2$ and $P$ absorbs $k_2$ chains, then
$P$ absorbs $k_1$ chains. -/
theorem AbsorbsChainArity.antitone {P : Type*} [PartialOrder P] [Finite P]
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hk₂ : AbsorbsChainArity P k₂) : AbsorbsChainArity P k₁ := by
  intro m hm
  let m' : Fin k₂ → ℕ := fun j ↦ if hj : (j : ℕ) < k₁ then m ⟨j, hj⟩ else 1
  have hm' : ∀ j, 1 ≤ m' j := fun j ↦ by
    dsimp only [m']; split_ifs with hj; · exact hm ⟨j, hj⟩
    exact le_rfl
  let pad : (∀ i : Fin k₁, Fin (m i)) → (∀ j : Fin k₂, Fin (m' j)) := fun f j ↦
    if hj : (j : ℕ) < k₁ then
      ⟨(f ⟨j, hj⟩).val, by simpa only [m', hj, ↓reduceDIte] using (f ⟨j, hj⟩).isLt⟩
    else ⟨0, by simp [m', hj]⟩
  let unpad : (∀ j : Fin k₂, Fin (m' j)) → (∀ i : Fin k₁, Fin (m i)) := fun g i ↦
    ⟨(g ⟨i.val, lt_of_lt_of_le i.isLt h⟩).val, by
      simpa only [m', i.isLt, ↓reduceDIte] using (g ⟨i.val, lt_of_lt_of_le i.isLt h⟩).isLt⟩
  let eqv : (P × ∀ i : Fin k₁, Fin (m i)) ≃ (P × ∀ j : Fin k₂, Fin (m' j)) :=
    { toFun := fun pf ↦ (pf.1, pad pf.2), invFun := fun pg ↦ (pg.1, unpad pg.2)
      left_inv := fun pf ↦ Prod.ext rfl (funext fun i ↦ Fin.ext (by simp [pad, unpad, i.isLt]))
      right_inv := fun pg ↦ Prod.ext rfl (funext fun j ↦ Fin.ext (by
        by_cases hj : (j : ℕ) < k₁
        · simp [pad, unpad, hj]
        · have hj' : (pg.2 j).val < 1 := by simpa only [m', hj, ↓reduceDIte] using (pg.2 j).isLt
          simp only [pad, hj, ↓reduceDIte]; omega)) }
  let e : (P × ∀ i : Fin k₁, Fin (m i)) ≃o (P × ∀ j : Fin k₂, Fin (m' j)) :=
    eqv.toOrderIso
      (fun a b hab ↦ ⟨hab.1, fun j ↦ by
        by_cases hj : (j : ℕ) < k₁
        · simpa only [eqv, Equiv.coe_fn_mk, pad, hj, ↓reduceDIte, Fin.le_def] using hab.2 ⟨j, hj⟩
        · simp [eqv, pad, hj]⟩)
      (fun a b hab ↦ ⟨hab.1, fun i ↦ by
        simpa only [eqv, Equiv.coe_fn_symm_mk, unpad, Fin.le_def] using
          hab.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩⟩)
  exact e.posetDim_eq.trans (hk₂ m' hm')

/-- Upper bound on absorbed chain arities: if a finite nonempty partial order $P$ absorbs $k$
chains, then $k \le \dim(P)$. -/
theorem AbsorbsChainArity.le_posetDim {P : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    {k : ℕ} (hk : AbsorbsChainArity P k) : k ≤ posetDim P :=
  (posetDim_pi_fin_two k).symm.trans_le
    ((posetDim_right_le_prod P (Fin k → Fin 2)).trans_eq (hk (fun _ ↦ 2) fun _ ↦ by omega))

/-- For every finite nonempty partial order $P$, the set of absorbed chain arities
`{k : ℕ | AbsorbsChainArity P k}` admits a greatest element. -/
theorem exists_isGreatest_absorbsChainArity (P : Type*) [PartialOrder P] [Finite P]
    [Nonempty P] : ∃ k : ℕ, IsGreatest {m : ℕ | AbsorbsChainArity P m} k := by
  have hne : {m : ℕ | AbsorbsChainArity P m}.Nonempty := ⟨0, absorbsChainArity_zero P⟩
  have hbdd : BddAbove {m : ℕ | AbsorbsChainArity P m} := ⟨posetDim P, fun _ hk ↦ hk.le_posetDim⟩
  exact ⟨sSup {m : ℕ | AbsorbsChainArity P m}, Nat.sSup_mem hne hbdd, fun _ hm ↦ le_csSup hbdd hm⟩

/-- The *absorbency* $\mathrm{abs}(P) \in \mathbb{N}$ of a finite nonempty partial order $P$
(Bergman), defined as the greatest $k \in \mathbb{N}$ for which $P$ absorbs every $k$-tuple of
finite nonempty chains. -/
noncomputable def posetAbsorbency (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] : ℕ :=
  (exists_isGreatest_absorbsChainArity P).choose

/-- Definitional unfolding of `Order.posetAbsorbency`. -/
lemma posetAbsorbency_def (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    posetAbsorbency P = (exists_isGreatest_absorbsChainArity P).choose := rfl

/-- `Order.posetAbsorbency P` is the greatest element of `{k : ℕ | AbsorbsChainArity P k}`. -/
theorem isGreatest_posetAbsorbency (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    IsGreatest {k : ℕ | AbsorbsChainArity P k} (posetAbsorbency P) :=
  (exists_isGreatest_absorbsChainArity P).choose_spec

/-- Supremum characterization of `Order.posetAbsorbency`: $\mathrm{abs}(P) =
\sup \{k \in \mathbb{N} \mid k \in \mathcal{A}(P)\}$. -/
theorem posetAbsorbency_eq_sSup (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    posetAbsorbency P = sSup {k : ℕ | AbsorbsChainArity P k} :=
  (isGreatest_posetAbsorbency P).csSup_eq.symm

/-- Every finite nonempty partial order $P$ absorbs `posetAbsorbency P` chains. -/
theorem absorbsChainArity_posetAbsorbency (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    AbsorbsChainArity P (posetAbsorbency P) := (isGreatest_posetAbsorbency P).1

/-- Threshold characterization of `Order.posetAbsorbency`: $k \le \mathrm{abs}(P)$ if and only if
$P$ absorbs $k$ finite nonempty chains. -/
@[simp, grind =]
theorem le_posetAbsorbency_iff {P : Type*} [PartialOrder P] [Finite P] [Nonempty P] {k : ℕ} :
    k ≤ posetAbsorbency P ↔ AbsorbsChainArity P k :=
  ⟨fun hle ↦ (absorbsChainArity_posetAbsorbency P).antitone hle,
    fun hk ↦ (isGreatest_posetAbsorbency P).2 hk⟩

/-- The absorbency of any finite nonempty partial order $P$ is at most $\dim(P)$. -/
theorem posetAbsorbency_le_posetDim (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    posetAbsorbency P ≤ posetDim P := (absorbsChainArity_posetAbsorbency P).le_posetDim

/-- Order-isomorphic finite partial orders absorb the same chain arities. -/
theorem _root_.OrderIso.absorbsChainArity_iff {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (e : P ≃o Q) {k : ℕ} :
    AbsorbsChainArity P k ↔ AbsorbsChainArity Q k := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [(prodCongrOrderIso e.symm (OrderIso.refl _)).posetDim_eq, h m hm, e.posetDim_eq]
  · rw [(prodCongrOrderIso e (OrderIso.refl _)).posetDim_eq, h m hm, ← e.posetDim_eq]

/-- Order-isomorphic finite nonempty partial orders have equal absorbency. -/
theorem _root_.OrderIso.posetAbsorbency_eq {P Q : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] (e : P ≃o Q) :
    posetAbsorbency P = posetAbsorbency Q :=
  le_antisymm
    (le_posetAbsorbency_iff.mpr (e.absorbsChainArity_iff.mp (absorbsChainArity_posetAbsorbency P)))
    (le_posetAbsorbency_iff.mpr
      (e.absorbsChainArity_iff.mpr (absorbsChainArity_posetAbsorbency Q)))

/-- Absorbed chain arity is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
theorem absorbsChainArity_orderDual_iff {P : Type v} [PartialOrder P] [Finite P] {k : ℕ} :
    AbsorbsChainArity Pᵒᵈ k ↔ AbsorbsChainArity P k := by
  have haux : ∀ {Q : Type v} [PartialOrder Q] [Finite Q],
      AbsorbsChainArity Q k → AbsorbsChainArity Qᵒᵈ k := fun {Q} _ _ hQ m hm ↦ by
    let e : (Qᵒᵈ × ∀ i, Fin (m i)) ≃o (Q × ∀ i, Fin (m i))ᵒᵈ :=
      { toFun := fun qf ↦ OrderDual.toDual (OrderDual.ofDual qf.1, fun i ↦ (qf.2 i).rev)
        invFun := fun p ↦
          (OrderDual.toDual (OrderDual.ofDual p).1, fun i ↦ ((OrderDual.ofDual p).2 i).rev)
        left_inv := fun qf ↦ Prod.ext (OrderDual.toDual_ofDual qf.1)
          (funext fun i ↦ by simp [Fin.rev_rev])
        right_inv := fun p ↦ by
          change OrderDual.toDual
              ((OrderDual.ofDual p).1, fun i ↦ ((OrderDual.ofDual p).2 i).rev.rev) = p
          simp [Fin.rev_rev]
        map_rel_iff' := fun {a b} ↦ by
          change (OrderDual.ofDual b.1 ≤ OrderDual.ofDual a.1 ∧
              ∀ i, (b.2 i).rev ≤ (a.2 i).rev) ↔ a ≤ b
          simp only [Fin.rev_le_rev]; rfl }
    rw [e.posetDim_eq, posetDim_orderDual, hQ m hm, posetDim_orderDual]
  exact ⟨fun h ↦ ((OrderIso.dualDual P).symm.absorbsChainArity_iff).mp (haux h), haux⟩

/-- Absorbency is invariant under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp] theorem posetAbsorbency_orderDual (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    posetAbsorbency Pᵒᵈ = posetAbsorbency P :=
  le_antisymm
    (le_posetAbsorbency_iff.mpr
      (absorbsChainArity_orderDual_iff.mp (absorbsChainArity_posetAbsorbency Pᵒᵈ)))
    (le_posetAbsorbency_iff.mpr
      (absorbsChainArity_orderDual_iff.mpr (absorbsChainArity_posetAbsorbency P)))

/-- Every finite partial order possessing both a least element and a greatest element has
absorbency $0$. -/
theorem posetAbsorbency_eq_zero_of_exists_isBot_isTop {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] (hb : ∃ b : P, IsBot b) (ht : ∃ t : P, IsTop t) :
    posetAbsorbency P = 0 := by
  by_contra hne
  have h1 : AbsorbsChainArity P 1 := le_posetAbsorbency_iff.mp (Nat.one_le_iff_ne_zero.mpr hne)
  have heq : posetDim (P × Fin 2) = posetDim P :=
    (prodCongrOrderIso (OrderIso.refl P)
      (OrderIso.funUnique (Fin 1) (Fin 2))).symm.posetDim_eq.trans
      (h1 (fun _ ↦ 2) fun _ ↦ by omega)
  have hprod : posetDim (P × Fin 2) = posetDim P + 1 := by
    rw [posetDim_prod_of_exists_isBot_isTop hb ht ⟨0, isBot_bot⟩ ⟨1, isTop_top⟩, posetDim_fin_two]
  omega

/-- Every finite bounded partial order has absorbency $0$. -/
theorem posetAbsorbency_eq_zero_of_boundedOrder (P : Type*) [PartialOrder P] [Finite P]
    [BoundedOrder P] : posetAbsorbency P = 0 :=
  posetAbsorbency_eq_zero_of_exists_isBot_isTop ⟨⊥, isBot_bot⟩ ⟨⊤, isTop_top⟩

/-- For every $n \ge 3$, the standard example $S_n$ has absorbency at least $2$. -/
theorem two_le_posetAbsorbency_standardExample {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    2 ≤ posetAbsorbency (StandardExample n) := by
  refine le_posetAbsorbency_iff.mpr fun m hm ↦ ?_
  have h0 : NeZero (m 0) := ⟨by have := hm 0; omega⟩
  have h1 : NeZero (m 1) := ⟨by have := hm 1; omega⟩
  let e := (prodCongrOrderIso (OrderIso.refl (StandardExample n))
    (OrderIso.piFinTwoIso fun i ↦ Fin (m i))).trans OrderIso.prodComm
  rw [e.posetDim_eq, posetDim_chain_prod_chain_prod_standardExample hn,
    posetDim_standardExample (by omega)]

/-- The standard example $S_2 \simeq_o \mathbf{2} \oplus \mathbf{2}$ has absorbency exactly $1$. -/
theorem posetAbsorbency_standardExample_two :
    posetAbsorbency (StandardExample 2) = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra hnot
    have h2 : AbsorbsChainArity (StandardExample 2) 2 := le_posetAbsorbency_iff.mp (by omega)
    have hdim := h2 (fun _ ↦ 2) (fun _ ↦ by omega)
    let e := (prodCongrOrderIso (OrderIso.refl (StandardExample 2))
      (OrderIso.piFinTwoIso fun _ ↦ Fin 2)).trans OrderIso.prodComm
    rw [e.posetDim_eq, posetDim_fin_two_prod_fin_two_prod_standardExample_two,
      posetDim_standardExample (le_refl 2)] at hdim
    omega
  · refine le_posetAbsorbency_iff.mpr (absorbsChainArity_iff_univ.{0}.mpr fun T _ _ _ ↦ ?_)
    have hsub := posetDim_prod_of_subsingleton_right (T 0 × StandardExample 2)
      (∀ i : Fin 0, T i.succ)
    let e := ((prodCongrOrderIso (OrderIso.refl (StandardExample 2))
      (Fin.consOrderIso T).symm).trans OrderIso.prodComm).trans
      ((OrderIso.prodAssoc (T 0) (∀ i : Fin 0, T i.succ) (StandardExample 2)).trans
        ((prodCongrOrderIso (OrderIso.refl (T 0)) OrderIso.prodComm).trans
          (OrderIso.prodAssoc (T 0) (StandardExample 2) (∀ i : Fin 0, T i.succ)).symm))
    rw [e.posetDim_eq, hsub, posetDim_chain_prod_standardExample_two,
      posetDim_standardExample (le_refl 2)]

end Absorbency

end Order
