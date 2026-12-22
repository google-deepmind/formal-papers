module

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Edge-Completion Enumeration for Labeled Trees

This module develops exact edge-completion formulas for labeled trees on a finite vertex type `V`
of cardinality `n = Nat.card V`, building on Moon's multinomial degree-sequence formula and
Cayley's `n ^ (n - 2)` theorem in `PaperLib.Combinatorics.LabeledTree.Cayley`:

1. **Permutation conjugation invariance**: pulling back along vertex bijections preserves treehood
   (`SimpleGraph.isTree_comap_equiv_iff`), and `Equiv.Perm V` acts transitively on injective
   `Fin m → V` tuples, proving that single-edge, two-adjacent-edge, and two-disjoint-edge
   tree-completion counts depend only on `Nat.card V`.
2. **Single-edge completion**: for distinct `i ≠ j : V`,
   `Nat.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j}` equals
   `2 * (Nat.card V) ^ (Nat.card V - 2)` (`SimpleGraph.mul_natCard_isTree_adj`), giving `1` when
   `Nat.card V = 2` (`SimpleGraph.natCard_isTree_adj_of_card_eq_two`) and `2 * n ^ (n - 3)` when
   `3 ≤ n` (`SimpleGraph.natCard_isTree_adj`).
3. **Multinomial degree moments and two-adjacent-edge completion**: polynomial differentiation of
   `(X + C (n - 1)) ^ m` in `ℕ[X]` yields the falling-factorial moment identity
   `SimpleGraph.sum_multinomial_mul_descFactorial`, the quadratic tree-degree sum
   `SimpleGraph.sum_isTree_ncard_neighborSet_mul_pred`, and for pairwise distinct `i, j, k : V`
   the count `3 * n ^ (n - 4)` when `4 ≤ n` (`SimpleGraph.natCard_isTree_adj_adj_share`) and
   `1` when `n = 3` (`SimpleGraph.natCard_isTree_adj_adj_share_of_card_eq_three`).
4. **Two-disjoint-edge completion**: double counting ordered pairs of distinct edges in trees on
   `V` gives `4 * n ^ (n - 4)` for pairwise distinct `i, j, k, l : V`
   (`SimpleGraph.natCard_isTree_adj_adj_disjoint`).
5. **`Set.ncard` forms and concrete witnesses**: `Set.ncard` versions of all completion formulas
   and concrete evaluations and sharpness witnesses on `Fin 2`, `Fin 3`, `Fin 4`, and `Fin 5`.

## Main declarations

- `SimpleGraph.isTree_comap_equiv_iff`, `SimpleGraph.natCard_isTree_adj_eq`,
  `SimpleGraph.natCard_isTree_adj_adj_share_eq`, `SimpleGraph.natCard_isTree_adj_adj_disjoint_eq`
- `SimpleGraph.mul_natCard_isTree_adj`, `SimpleGraph.natCard_isTree_adj_of_card_eq_two`,
  `SimpleGraph.natCard_isTree_adj`, `SimpleGraph.mul_ncard_setOf_isTree_adj`,
  `SimpleGraph.ncard_setOf_isTree_adj_of_card_eq_two`, `SimpleGraph.ncard_setOf_isTree_adj`
- `SimpleGraph.sum_multinomial_mul_descFactorial`,
  `SimpleGraph.sum_isTree_ncard_neighborSet_mul_pred`,
  `SimpleGraph.natCard_isTree_adj_adj_share_of_card_eq_three`,
  `SimpleGraph.natCard_isTree_adj_adj_share`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_share_of_card_eq_three`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_share`
- `SimpleGraph.natCard_isTree_adj_adj_disjoint`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_disjoint`
- `SimpleGraph.ncard_setOf_isTree_adj_fin_two`,
  `SimpleGraph.ncard_setOf_isTree_adj_fin_three`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_share_fin_three`,
  `SimpleGraph.ncard_setOf_isTree_adj_fin_four`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_share_fin_four`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_disjoint_fin_four`,
  `SimpleGraph.ncard_setOf_isTree_adj_fin_five`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_share_fin_five`,
  `SimpleGraph.ncard_setOf_isTree_adj_adj_disjoint_fin_five`,
  `SimpleGraph.exists_isTree_adj_adj_disjoint_fin_four`

## References

* John Byrne, Dheer Noal Desai, Michael Tait, *A general theorem in spectral extremal graph
  theory*, arXiv:2401.07266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Permutation Conjugation Invariance -/

section PermInvariance

/-- Pulling a graph back along a vertex bijection `e : V ≃ W` preserves treehood. -/
@[simp, grind =]
theorem isTree_comap_equiv_iff {V W : Type*} {T : SimpleGraph W} (e : V ≃ W) :
    (T.comap e).IsTree ↔ T.IsTree :=
  (Iso.comap e T).isTree_iff

private lemma exists_perm_map_fin {V : Type*} :
    ∀ {m : ℕ} (f g : Fin m → V), Function.Injective f → Function.Injective g →
      ∃ σ : Equiv.Perm V, ∀ i : Fin m, σ (f i) = g i
  | 0, _, _, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | m + 1, f, g, hf, hg => by
    classical
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_map_fin (f ∘ Fin.castSucc) (g ∘ Fin.castSucc)
      (hf.comp (Fin.castSucc_injective _)) (hg.comp (Fin.castSucc_injective _))
    let x := σ₀ (f (Fin.last m))
    let y := g (Fin.last m)
    refine ⟨σ₀.trans (Equiv.swap x y), Fin.lastCases ?_ fun k ↦ ?_⟩
    · simp [x, y]
    · have hk : σ₀ (f k.castSucc) = g k.castSucc := hσ₀ k
      have hne1 : g k.castSucc ≠ x := by
        dsimp only [x]
        rw [← hk]
        exact σ₀.injective.ne (hf.ne (Fin.castSucc_lt_last k).ne)
      have hne2 : g k.castSucc ≠ y := hg.ne (Fin.castSucc_lt_last k).ne
      rw [Equiv.trans_apply, hk, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma natCard_isTree_pred_congr {V : Type*} {P Q : SimpleGraph V → Prop}
    (σ : Equiv.Perm V) (hPQ : ∀ T : SimpleGraph V, T.IsTree → (P T ↔ Q (T.comap σ.symm))) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ P T} =
      Nat.card {T : SimpleGraph V // T.IsTree ∧ Q T} :=
  Nat.card_congr
    { toFun := fun ⟨T, hT, hPT⟩ ↦ ⟨T.comap σ.symm,
        (isTree_comap_equiv_iff σ.symm).mpr hT, (hPQ T hT).mp hPT⟩
      invFun := fun ⟨T', hT', hQT'⟩ ↦ ⟨T'.comap σ,
        (isTree_comap_equiv_iff σ).mpr hT', by
          refine (hPQ (T'.comap σ) ((isTree_comap_equiv_iff σ).mpr hT')).mpr ?_
          simpa [comap_comap, Equiv.self_comp_symm] using hQT'⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp [comap_comap])
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp [comap_comap]) }

/-- The number of labeled trees on `V` containing edge `{i, j}` (`i ≠ j`) is independent of the
choice of distinct vertices `i, j : V`. -/
theorem natCard_isTree_adj_eq {V : Type*} {i j i' j' : V} (hij : i ≠ j) (hij' : i' ≠ j') :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} =
      Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i' j'} := by
  classical
  let f : Fin 2 → V := ![i, j]
  let g : Fin 2 → V := ![i', j']
  obtain ⟨σ, hσ⟩ := exists_perm_map_fin f g
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g])
  have h0 : σ i = i' := hσ 0
  have h1 : σ j = j' := hσ 1
  refine natCard_isTree_pred_congr σ fun T _ ↦ ?_
  rw [comap_adj, ← h0, ← h1, σ.symm_apply_apply, σ.symm_apply_apply]

/-- The number of labeled trees on `V` containing two adjacent edges `{i, j}` and `{i, k}` is
independent of the choice of pairwise distinct vertices `i, j, k : V`. -/
theorem natCard_isTree_adj_adj_share_eq {V : Type*} {i j k i' j' k' : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k') :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} =
      Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i' j' ∧ T.Adj i' k'} := by
  classical
  let f : Fin 3 → V := ![i, j, k]
  let g : Fin 3 → V := ![i', j', k']
  obtain ⟨σ, hσ⟩ := exists_perm_map_fin f g
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g, Ne.symm])
  have h0 : σ i = i' := hσ 0
  have h1 : σ j = j' := hσ 1
  have h2 : σ k = k' := hσ 2
  refine natCard_isTree_pred_congr σ fun T _ ↦ ?_
  rw [comap_adj, comap_adj, ← h0, ← h1, ← h2,
    σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply]

/-- The number of labeled trees on `V` containing two disjoint edges `{i, j}` and `{k, l}` is
independent of the choice of pairwise distinct vertices `i, j, k, l : V`. -/
theorem natCard_isTree_adj_adj_disjoint_eq {V : Type*} {i j k l i' j' k' l' : V}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hil' : i' ≠ l')
    (hjk' : j' ≠ k') (hjl' : j' ≠ l') (hkl' : k' ≠ l') :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} =
      Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i' j' ∧ T.Adj k' l'} := by
  classical
  let f : Fin 4 → V := ![i, j, k, l]
  let g : Fin 4 → V := ![i', j', k', l']
  obtain ⟨σ, hσ⟩ := exists_perm_map_fin f g
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g, Ne.symm])
  have h0 : σ i = i' := hσ 0
  have h1 : σ j = j' := hσ 1
  have h2 : σ k = k' := hσ 2
  have h3 : σ l = l' := hσ 3
  refine natCard_isTree_pred_congr σ fun T _ ↦ ?_
  rw [comap_adj, comap_adj, ← h0, ← h1, ← h2, ← h3,
    σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply]

end PermInvariance

/-! ### 2. Single-Edge Completion -/

section SingleEdge

/-- On a finite vertex type `V` with distinct vertices `i ≠ j`,
`Nat.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j}` equals
`2 * (Nat.card V) ^ (Nat.card V - 2)`. -/
theorem mul_natCard_isTree_adj {V : Type*} [Finite V] {i j : V} (hij : i ≠ j) :
    Nat.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} =
      2 * (Nat.card V) ^ (Nat.card V - 2) := by
  let _ := Fintype.ofFinite V
  classical
  have _ : Nonempty V := ⟨i⟩
  have _ : Nontrivial V := ⟨⟨i, j, hij⟩⟩
  have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card (α := V)]
  let E := (⊤ : SimpleGraph V).edgeFinset
  let Pairs := {p : {T : SimpleGraph V // T.IsTree} × E // p.2.val ∈ p.1.val.edgeSet}
  have hleft : Nat.card Pairs =
      (Fintype.card V) ^ (Fintype.card V - 2) * (Fintype.card V - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.1)), Nat.card_sigma]
    have hfib : ∀ T : {T : SimpleGraph V // T.IsTree},
        Nat.card {p : Pairs // p.val.1 = T} = Fintype.card V - 1 := by
      intro T
      let eT : {p : Pairs // p.val.1 = T} ≃ T.val.edgeFinset :=
        { toFun := fun ⟨⟨⟨T', e'⟩, he'⟩, hEq⟩ ↦
            ⟨e'.val, mem_edgeFinset.mpr (by dsimp only at hEq; subst hEq; exact he')⟩
          invFun := fun e ↦ ⟨⟨⟨T, ⟨e.val, mem_edgeFinset.mpr (edgeSet_mono le_top
            (mem_edgeFinset.mp e.property))⟩⟩, mem_edgeFinset.mp e.property⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hedge := T.property.card_edgeFinset
      omega
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_isTree, Nat.card_eq_fintype_card]
  have hright : Nat.card Pairs =
      (Fintype.card V).choose 2 * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.2)), Nat.card_sigma]
    have hfib : ∀ e : E,
        Nat.card {p : Pairs // p.val.2 = e} =
          Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} := by
      intro e
      rcases e with ⟨e1, he1⟩
      have he_top : e1 ∈ (⊤ : SimpleGraph V).edgeSet := mem_edgeFinset.mp he1
      obtain ⟨⟨a, b⟩, hab_eq⟩ := Quot.exists_rep e1
      change s(a, b) = e1 at hab_eq
      have hab_ne : a ≠ b := by rw [← hab_eq, mem_edgeSet, top_adj] at he_top; exact he_top
      let eP : {p : Pairs // p.val.2 = ⟨e1, he1⟩} ≃
          {T : SimpleGraph V // T.IsTree ∧ T.Adj a b} :=
        { toFun := fun ⟨⟨⟨T', e'⟩, he'⟩, hEq⟩ ↦ ⟨T'.val, T'.property, by
            dsimp only at hEq
            have he_val : e'.val = s(a, b) := (congrArg Subtype.val hEq).trans hab_eq.symm
            rw [he_val, mem_edgeSet] at he'
            exact he'⟩
          invFun := fun T ↦
            have heT : e1 ∈ T.val.edgeSet := by simpa [← hab_eq] using T.property.2
            ⟨⟨⟨⟨T.val, T.property.1⟩, ⟨e1, he1⟩⟩, heT⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eP, natCard_isTree_adj_eq hab_ne hij]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      card_edgeFinset_top_eq_card_choose_two]
  have hmul : (Fintype.card V).choose 2 * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} =
      (Fintype.card V) ^ (Fintype.card V - 2) * (Fintype.card V - 1) := hright.symm.trans hleft
  have h2choose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card V) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdf
    linarith
  have hscaled : (Fintype.card V - 1) *
      (Fintype.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j}) =
      (Fintype.card V - 1) * (2 * (Fintype.card V) ^ (Fintype.card V - 2)) := by
    calc
      (Fintype.card V - 1) *
          (Fintype.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j})
        = (Fintype.card V * (Fintype.card V - 1)) *
            Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} := by ring
      _ = (2 * (Fintype.card V).choose 2) *
            Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} := by rw [h2choose]
      _ = 2 * ((Fintype.card V).choose 2 *
            Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j}) := by ring
      _ = 2 * ((Fintype.card V) ^ (Fintype.card V - 2) * (Fintype.card V - 1)) := by rw [hmul]
      _ = (Fintype.card V - 1) * (2 * (Fintype.card V) ^ (Fintype.card V - 2)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 1) hscaled

/-- On a `2`-element vertex type `V` with `i ≠ j`, there is a unique labeled tree containing
`{i, j}`. -/
theorem natCard_isTree_adj_of_card_eq_two {V : Type*} [Finite V] (hV : Nat.card V = 2)
    {i j : V} (hij : i ≠ j) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} = 1 := by
  have hmul := mul_natCard_isTree_adj hij
  rw [hV] at hmul
  omega

/-- **Single-edge completion formula (`Nat.card` form).** On a finite vertex type `V` with
`3 ≤ Nat.card V` and distinct vertices `i ≠ j`, the number of labeled trees on `V` containing edge
`{i, j}` equals `2 * (Nat.card V) ^ (Nat.card V - 3)`. -/
theorem natCard_isTree_adj {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V)
    {i j : V} (hij : i ≠ j) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} =
      2 * (Nat.card V) ^ (Nat.card V - 3) := by
  have hmul := mul_natCard_isTree_adj hij
  have hexp : Nat.card V - 2 = (Nat.card V - 3) + 1 := by omega
  rw [hexp, pow_succ'] at hmul
  have hmul' : Nat.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j} =
      Nat.card V * (2 * (Nat.card V) ^ (Nat.card V - 3)) := by
    calc
      Nat.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j}
        = 2 * (Nat.card V * (Nat.card V) ^ (Nat.card V - 3)) := hmul
      _ = Nat.card V * (2 * (Nat.card V) ^ (Nat.card V - 3)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card V) hmul'

/-- **Single-edge completion product identity (`Set.ncard` form).** -/
theorem mul_ncard_setOf_isTree_adj {V : Type*} [Finite V] {i j : V} (hij : i ≠ j) :
    Nat.card V * {T : SimpleGraph V | T.IsTree ∧ T.Adj i j}.ncard =
      2 * (Nat.card V) ^ (Nat.card V - 2) := by
  rw [← Nat.card_coe_set_eq]
  exact mul_natCard_isTree_adj hij

/-- On a `2`-element vertex type `V` with `i ≠ j`,
`{T : SimpleGraph V | T.IsTree ∧ T.Adj i j}.ncard = 1`. -/
theorem ncard_setOf_isTree_adj_of_card_eq_two {V : Type*} [Finite V] (hV : Nat.card V = 2)
    {i j : V} (hij : i ≠ j) :
    {T : SimpleGraph V | T.IsTree ∧ T.Adj i j}.ncard = 1 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_adj_of_card_eq_two hV hij

/-- **Single-edge completion formula (`Set.ncard` form).** -/
theorem ncard_setOf_isTree_adj {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V)
    {i j : V} (hij : i ≠ j) :
    {T : SimpleGraph V | T.IsTree ∧ T.Adj i j}.ncard =
      2 * (Nat.card V) ^ (Nat.card V - 3) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_adj hV hij

end SingleEdge

/-! ### 3. Multinomial Degree Moments and Two-Adjacent-Edge Completion -/

section TwoAdjacentEdges

private lemma iterate_derivative_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial ℕ) (k : ℕ) :
    Polynomial.derivative^[k] (∑ f ∈ s, F f) = ∑ f ∈ s, Polynomial.derivative^[k] (F f) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    simp_rw [Function.iterate_succ_apply']

/-- **Multinomial falling-factorial moment identity.** For any finite vertex type `V` with a
distinguished vertex `i : V` and `m, k : ℕ`,
`∑ f ∈ Finset.piAntidiag Finset.univ m, Nat.multinomial Finset.univ f * (f i).descFactorial k`
equals `m.descFactorial k * (Fintype.card V) ^ (m - k)`. -/
theorem sum_multinomial_mul_descFactorial {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (m k : ℕ) :
    ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) m,
        Nat.multinomial Finset.univ f * (f i).descFactorial k =
      m.descFactorial k * (Fintype.card V) ^ (m - k) := by
  have hcast : ∀ n : ℕ, Polynomial.C n = ((n : ℕ) : Polynomial ℕ) := fun n ↦ by simp
  let g : V → Polynomial ℕ := fun v ↦ if v = i then Polynomial.X else 1
  have hsum_g : ∑ v : V, g v = Polynomial.X + Polynomial.C (Fintype.card V - 1) := by
    have hsplit : g i + ∑ v ∈ Finset.univ.erase i, g v = ∑ v : V, g v :=
      Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
    have herase : ∑ v ∈ Finset.univ.erase i, g v = Polynomial.C (Fintype.card V - 1) := by
      have hcongr : ∑ v ∈ Finset.univ.erase i, g v =
          ∑ _v ∈ Finset.univ.erase i, (1 : Polynomial ℕ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [g, (Finset.mem_erase.mp hv).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, mul_one, hcast]
    rw [← hsplit, herase]
    simp [g]
  have hprod_g : ∀ f : V → ℕ, (∏ v : V, g v ^ f v) = Polynomial.X ^ f i := fun f ↦ by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro v _ hvi; simp [g, hvi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hpoly : (Polynomial.X + Polynomial.C (Fintype.card V - 1)) ^ m =
      ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) m,
        Polynomial.C (Nat.multinomial Finset.univ f) * Polynomial.X ^ f i := by
    rw [← hsum_g, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hprod_g f, hcast]
  have hderiv_lhs :
      Polynomial.derivative^[k] ((Polynomial.X + Polynomial.C (Fintype.card V - 1)) ^ m) =
        m.descFactorial k • (Polynomial.X + Polynomial.C (Fintype.card V - 1)) ^ (m - k) :=
    Polynomial.iterate_derivative_X_add_pow m k (Fintype.card V - 1)
  have hderiv_rhs : Polynomial.derivative^[k]
      (∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) m,
        Polynomial.C (Nat.multinomial Finset.univ f) * Polynomial.X ^ f i) =
      ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) m,
        Polynomial.C (Nat.multinomial Finset.univ f) *
          (Polynomial.C ((f i).descFactorial k) * Polynomial.X ^ (f i - k)) := by
    rw [iterate_derivative_finset_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hcast, Polynomial.iterate_derivative_natCast_mul,
      Polynomial.iterate_derivative_X_pow_eq_C_mul, ← hcast]
    simp only [Nat.cast_id]
  have heval := congrArg (Polynomial.eval 1) (hderiv_lhs.symm.trans (by rw [hpoly, hderiv_rhs]))
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have h1c : 1 + (Fintype.card V - 1) = Fintype.card V := by omega
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, h1c,
    Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at heval
  exact heval.symm

/-- For every finite vertex type `V` with `2 ≤ Fintype.card V` and every `i : V`, the sum of
`(T.neighborSet i).ncard * ((T.neighborSet i).ncard - 1)` over all trees `T` on `V` equals
`(n - 2) * (n - 3) * n ^ (n - 4) + 2 * (n - 2) * n ^ (n - 3)` where `n = Fintype.card V`. -/
theorem sum_isTree_ncard_neighborSet_mul_pred {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (i : V) :
    ∑ᶠ T : {T : SimpleGraph V // T.IsTree},
        (T.val.neighborSet i).ncard * ((T.val.neighborSet i).ncard - 1) =
      (Fintype.card V - 2) * (Fintype.card V - 3) * (Fintype.card V) ^ (Fintype.card V - 4) +
        2 * (Fintype.card V - 2) * (Fintype.card V) ^ (Fintype.card V - 3) := by
  classical
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let _ : Fintype {T : SimpleGraph V // T.IsTree} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let Anti := ↥(Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2))
  let degMap : {T : SimpleGraph V // T.IsTree} → Anti :=
    fun ⟨T, hT⟩ ↦ ⟨fun v ↦ (T.neighborSet v).ncard - 1,
      Finset.mem_piAntidiag.mpr ⟨hT.sum_ncard_neighborSet_sub_one,
        fun v _ ↦ Finset.mem_univ v⟩⟩
  have hfib : ∀ f : Anti,
      {T : {T : SimpleGraph V // T.IsTree} // degMap T = f} ≃
        {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f.val v + 1} := fun f ↦
    { toFun := fun ⟨⟨T, hT⟩, hmap⟩ ↦ ⟨T, hT, fun v ↦ by
        have hv : (T.neighborSet v).ncard - 1 = f.val v := congrFun (congrArg Subtype.val hmap) v
        have hpos_v := hT.pos_ncard_neighborSet v
        omega⟩
      invFun := fun ⟨T, hT, hf⟩ ↦ ⟨⟨T, hT⟩, Subtype.ext <| funext fun v ↦ by
        dsimp only [degMap]; rw [hf v]; rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum_split :
      ∑ T : {T : SimpleGraph V // T.IsTree},
          (T.val.neighborSet i).ncard * ((T.val.neighborSet i).ncard - 1) =
        ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2),
          Nat.multinomial Finset.univ f * ((f i + 1) * f i) := by
    rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv degMap)
      (fun p ↦ (p.2.val.val.neighborSet i).ncard * ((p.2.val.val.neighborSet i).ncard - 1))
      (fun T ↦ (T.val.neighborSet i).ncard * ((T.val.neighborSet i).ncard - 1)) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    have hterm : ∀ f : Anti,
        ∑ p : {T : {T : SimpleGraph V // T.IsTree} // degMap T = f},
            (p.val.val.neighborSet i).ncard * ((p.val.val.neighborSet i).ncard - 1) =
          Nat.multinomial Finset.univ f.val * ((f.val i + 1) * f.val i) := by
      intro f
      have hcongr : ∀ p : {T : {T : SimpleGraph V // T.IsTree} // degMap T = f},
          (p.val.val.neighborSet i).ncard * ((p.val.val.neighborSet i).ncard - 1) =
            (f.val i + 1) * f.val i := by
        intro p
        have hi : (p.val.val.neighborSet i).ncard - 1 = f.val i :=
            congrFun (congrArg Subtype.val p.property) i
        have hpos_i := p.val.property.pos_ncard_neighborSet i
        rw [show (p.val.val.neighborSet i).ncard = f.val i + 1 by omega, Nat.add_sub_cancel]
      simp_rw [hcongr]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_congr (hfib f), natCard_isTree_ncard_neighborSet_eq_succ hV f.val,
        ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_piAntidiag.mp f.property).1).elim)]
    simp_rw [hterm]
    exact Finset.sum_coe_sort
      (Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2))
      (fun f ↦ Nat.multinomial Finset.univ f * ((f i + 1) * f i))
  rw [hsum_split]
  have hid : ∀ a : ℕ, (a + 1) * a = a.descFactorial 2 + 2 * a.descFactorial 1 := by
    intro a
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    cases a with
    | zero => simp
    | succ b => simp only [Nat.add_one_sub_one]; ring
  simp_rw [hid, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ 2, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_multinomial_mul_descFactorial i (Fintype.card V - 2) 2,
    sum_multinomial_mul_descFactorial i (Fintype.card V - 2) 1,
    Nat.descFactorial_succ, Nat.descFactorial_one]
  simp only [Nat.sub_sub, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl]
  ring

private lemma mul_natCard_isTree_adj_adj_share {V : Type*} [Finite V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Nat.card V - 1) * (Nat.card V - 2) *
        Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} =
      (Nat.card V - 2) * (Nat.card V - 3) * (Nat.card V) ^ (Nat.card V - 4) +
        2 * (Nat.card V - 2) * (Nat.card V) ^ (Nat.card V - 3) := by
  let _ := Fintype.ofFinite V
  classical
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let _ : Fintype {T : SimpleGraph V // T.IsTree} := Fintype.ofFinite _
  have h3 : 3 ≤ Fintype.card V := by
    have hsub : ({i, j, k} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcard3 : ({i, j, k} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    omega
  rw [Nat.card_eq_fintype_card (α := V)]
  let Pairs := {p : {T : SimpleGraph V // T.IsTree} × (Finset.univ.erase i).offDiag //
    p.1.val.Adj i p.2.val.1 ∧ p.1.val.Adj i p.2.val.2}
  have hleft : Nat.card Pairs =
      ∑ T : {T : SimpleGraph V // T.IsTree},
        (T.val.neighborSet i).ncard * ((T.val.neighborSet i).ncard - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.1)), Nat.card_sigma]
    have hfib : ∀ T : {T : SimpleGraph V // T.IsTree},
        Nat.card {p : Pairs // p.val.1 = T} =
          (T.val.neighborSet i).ncard * ((T.val.neighborSet i).ncard - 1) := by
      intro T
      let eT : {p : Pairs // p.val.1 = T} ≃ (T.val.neighborFinset i).offDiag :=
        { toFun := fun ⟨⟨⟨T', q'⟩, hq'⟩, hEq⟩ ↦ ⟨q'.val, Finset.mem_offDiag.mpr ⟨
            (mem_neighborFinset T.val i _).mpr (by dsimp only at hEq; subst hEq; exact hq'.1),
            (mem_neighborFinset T.val i _).mpr (by dsimp only at hEq; subst hEq; exact hq'.2),
            (Finset.mem_offDiag.mp q'.property).2.2⟩⟩
          invFun := fun q ↦
            have hq := Finset.mem_offDiag.mp q.property
            have hq1 : T.val.Adj i q.val.1 := (mem_neighborFinset T.val i _).mp hq.1
            have hq2 : T.val.Adj i q.val.2 := (mem_neighborFinset T.val i _).mp hq.2.1
            ⟨⟨⟨T, ⟨q.val, Finset.mem_offDiag.mpr
              ⟨Finset.mem_erase.mpr ⟨hq1.ne', Finset.mem_univ _⟩,
               Finset.mem_erase.mpr ⟨hq2.ne', Finset.mem_univ _⟩, hq.2.2⟩⟩⟩,
              ⟨hq1, hq2⟩⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.offDiag_card, card_neighborFinset_eq_degree, ← ncard_neighborSet, Nat.mul_sub_one]
    simp_rw [hfib]
  have hright : Nat.card Pairs =
      (Fintype.card V - 1) * (Fintype.card V - 2) *
        Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.2)), Nat.card_sigma]
    have hfib : ∀ q : (Finset.univ.erase i).offDiag,
        Nat.card {p : Pairs // p.val.2 = q} =
          Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} := by
      intro q
      have hq := Finset.mem_offDiag.mp q.property
      have hji : i ≠ q.val.1 := (Finset.mem_erase.mp hq.1).1.symm
      have hki : i ≠ q.val.2 := (Finset.mem_erase.mp hq.2.1).1.symm
      let eQ : {p : Pairs // p.val.2 = q} ≃
          {T : SimpleGraph V // T.IsTree ∧ T.Adj i q.val.1 ∧ T.Adj i q.val.2} :=
        { toFun := fun ⟨⟨⟨T', q'⟩, hq'⟩, hEq⟩ ↦ ⟨T'.val, T'.property,
            by dsimp only at hEq; subst hEq; exact hq'.1,
            by dsimp only at hEq; subst hEq; exact hq'.2⟩
          invFun := fun T ↦ ⟨⟨⟨⟨T.val, T.property.1⟩, q⟩, ⟨T.property.2.1, T.property.2.2⟩⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eQ, natCard_isTree_adj_adj_share_eq hji hki hq.2.2 hij hik hjk]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      ← Nat.mul_sub_one, Nat.sub_sub]
  rw [← hright, hleft, ← finsum_eq_sum_of_fintype, sum_isTree_ncard_neighborSet_mul_pred (by omega)]

/-- On a `3`-element vertex type `V` with pairwise distinct `i, j, k : V`, there is a unique
labeled tree containing `{i, j}` and `{i, k}`. -/
theorem natCard_isTree_adj_adj_share_of_card_eq_three {V : Type*} [Finite V]
    (hV : Nat.card V = 3) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} = 1 := by
  have hmul := mul_natCard_isTree_adj_adj_share hij hik hjk
  rw [hV] at hmul
  omega

/-- **Two-adjacent-edge completion formula (`Nat.card` form).** On a finite vertex type `V` with
`4 ≤ Nat.card V` and pairwise distinct vertices `i, j, k : V`, the number of labeled trees on `V`
containing both `{i, j}` and `{i, k}` equals `3 * (Nat.card V) ^ (Nat.card V - 4)`. -/
theorem natCard_isTree_adj_adj_share {V : Type*} [Finite V] (hV : 4 ≤ Nat.card V)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj i k} =
      3 * (Nat.card V) ^ (Nat.card V - 4) := by
  have hmul := mul_natCard_isTree_adj_adj_share hij hik hjk
  have hexp : Nat.card V - 3 = (Nat.card V - 4) + 1 := by omega
  conv_rhs at hmul => rhs; rw [hexp, pow_succ']
  have hfac : (Nat.card V - 2) * (Nat.card V - 3) * (Nat.card V) ^ (Nat.card V - 4) +
      2 * (Nat.card V - 2) * (Nat.card V * (Nat.card V) ^ (Nat.card V - 4)) =
      (Nat.card V - 1) * (Nat.card V - 2) * (3 * (Nat.card V) ^ (Nat.card V - 4)) := by
    zify [show 4 ≤ Nat.card V from hV, show 3 ≤ Nat.card V by omega,
      show 2 ≤ Nat.card V by omega, show 1 ≤ Nat.card V by omega]
    ring
  rw [hfac] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul

/-- On a `3`-element vertex type `V` with pairwise distinct `i, j, k : V`,
`{T : SimpleGraph V | T.IsTree ∧ T.Adj i j ∧ T.Adj i k}.ncard = 1`. -/
theorem ncard_setOf_isTree_adj_adj_share_of_card_eq_three {V : Type*} [Finite V]
    (hV : Nat.card V = 3) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {T : SimpleGraph V | T.IsTree ∧ T.Adj i j ∧ T.Adj i k}.ncard = 1 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_adj_adj_share_of_card_eq_three hV hij hik hjk

/-- **Two-adjacent-edge completion formula (`Set.ncard` form).** -/
theorem ncard_setOf_isTree_adj_adj_share {V : Type*} [Finite V] (hV : 4 ≤ Nat.card V)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {T : SimpleGraph V | T.IsTree ∧ T.Adj i j ∧ T.Adj i k}.ncard =
      3 * (Nat.card V) ^ (Nat.card V - 4) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_adj_adj_share hV hij hik hjk

end TwoAdjacentEdges

/-! ### 4. Two-Disjoint-Edge Completion -/

section TwoDisjointEdges

private lemma exists_share_vertex_of_not_disjoint {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂)
    (hnd : ¬ Disjoint e₁.toFinset e₂.toFinset) :
    ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e₁ = s(u, v) ∧ e₂ = s(u, w) := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
  rw [Sym2.mem_toFinset, Sym2.mem_iff] at hu1 hu2
  rw [Sym2.mk_isDiag_iff] at h₁ h₂
  rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
  · exact ⟨u, b, d, h₁, h₂, fun hbd ↦ hne (by rw [hbd]), rfl, rfl⟩
  · exact ⟨u, b, c, h₁, Ne.symm h₂, fun hbc ↦ hne (by rw [hbc, Sym2.eq_swap]), rfl, Sym2.eq_swap⟩
  · exact ⟨u, a, d, Ne.symm h₁, h₂, fun had ↦ hne (by rw [had, Sym2.eq_swap]), Sym2.eq_swap, rfl⟩
  · exact ⟨u, a, c, Ne.symm h₁, Ne.symm h₂, fun hac ↦ hne (by rw [hac]),
      Sym2.eq_swap, Sym2.eq_swap⟩

private lemma exists_disjoint_endpoints {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag)
    (hdisj : Disjoint e₁.toFinset e₂.toFinset) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      e₁ = s(a, b) ∧ e₂ = s(c, d) := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.mk_isDiag_iff] at h₁ h₂
  have hnot : ∀ x ∈ s(a, b), x ∉ s(c, d) := fun x hx1 hx2 ↦
    Finset.disjoint_left.mp hdisj (Sym2.mem_toFinset.mpr hx1) (Sym2.mem_toFinset.mpr hx2)
  have hac : a ≠ c := fun h ↦ hnot a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)
  have had : a ≠ d := fun h ↦ hnot a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_right c d)
  have hbc : b ≠ c := fun h ↦ hnot b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_left c d)
  have hbd : b ≠ d := fun h ↦ hnot b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_right c d)
  exact ⟨a, b, c, d, h₁, hac, had, hbc, hbd, h₂, rfl, rfl⟩

private lemma card_share_edgePairs {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card {q : (⊤ : SimpleGraph V).edgeFinset.offDiag //
      ¬ Disjoint q.val.1.toFinset q.val.2.toFinset} =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let Triples := Σ u : V, (Finset.univ.erase u).offDiag
  have htri : Fintype.card Triples =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
    rw [Fintype.card_sigma]
    have hsub : ∀ u : V, Fintype.card (Finset.univ.erase u).offDiag =
        (Fintype.card V - 1) * (Fintype.card V - 2) := fun u ↦ by
      rw [Fintype.card_coe, Finset.offDiag_card,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        ← Nat.mul_sub_one, Nat.sub_sub]
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
  rw [← htri]
  let toShare : Triples → {q : E.offDiag // ¬ Disjoint q.val.1.toFinset q.val.2.toFinset} := fun t ↦
    let u := t.1; let v := t.2.val.1; let w := t.2.val.2
    have ht := Finset.mem_offDiag.mp t.2.property
    have huv : u ≠ v := (Finset.mem_erase.mp ht.1).1.symm
    have huw : u ≠ w := (Finset.mem_erase.mp ht.2.1).1.symm
    have he1 : s(u, v) ∈ E := mem_edgeFinset.mpr (by rw [mem_edgeSet, top_adj]; exact huv)
    have he2 : s(u, w) ∈ E := mem_edgeFinset.mpr (by rw [mem_edgeSet, top_adj]; exact huw)
    have hne : s(u, v) ≠ s(u, w) := fun hs ↦ by
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hvw'⟩ | ⟨h1, _⟩ <;> [exact ht.2.2 hvw'; exact huw h1]
    have hnd : ¬ Disjoint s(u, v).toFinset s(u, w).toFinset :=
      Finset.not_disjoint_iff.mpr ⟨u, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v),
        Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u w)⟩
    ⟨⟨(s(u, v), s(u, w)), Finset.mem_offDiag.mpr ⟨he1, he2, hne⟩⟩, hnd⟩
  have hbij : Function.Bijective toShare := by
    constructor
    · rintro ⟨u, ⟨⟨v, w⟩, ht⟩⟩ ⟨u', ⟨⟨v', w'⟩, ht'⟩⟩ hEq
      have ht'_m := Finset.mem_offDiag.mp ht'
      have huv' : u' ≠ v' := (Finset.mem_erase.mp ht'_m.1).1.symm
      have huw' : u' ≠ w' := (Finset.mem_erase.mp ht'_m.2.1).1.symm
      have hvw' : v' ≠ w' := ht'_m.2.2
      have hs1 : s(u, v) = s(u', v') := congrArg (fun x ↦ x.val.val.1) hEq
      have hs2 : s(u, w) = s(u', w') := congrArg (fun x ↦ x.val.val.2) hEq
      rw [Sym2.eq_iff] at hs1 hs2
      rcases hs1 with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> rcases hs2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · subst h4; rfl
      · exact (huw' h3).elim
      · exact (huv' (h3.symm.trans h1)).elim
      · exact (hvw' (h1.symm.trans h3)).elim
    · rintro ⟨⟨⟨e1, e2⟩, hmem⟩, hnd⟩
      have hm := Finset.mem_offDiag.mp hmem
      obtain ⟨u, v, w, huv, huw, hvw, he1, he2⟩ := exists_share_vertex_of_not_disjoint
        (not_isDiag_of_mem_edgeFinset hm.1) (not_isDiag_of_mem_edgeFinset hm.2.1) hm.2.2 hnd
      refine ⟨⟨u, ⟨(v, w), Finset.mem_offDiag.mpr
        ⟨Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩,
         Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩, hvw⟩⟩⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Prod.ext he1.symm he2.symm))
  exact (Fintype.card_congr (Equiv.ofBijective toShare hbij)).symm

private lemma card_disj_edgePairs_mul_four {V : Type*} [Fintype V] [DecidableEq V] :
    4 * Fintype.card {q : (⊤ : SimpleGraph V).edgeFinset.offDiag //
      Disjoint q.val.1.toFinset q.val.2.toFinset} =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let SDisj := {q : E.offDiag // Disjoint q.val.1.toFinset q.val.2.toFinset}
  let proj : (Fin 4 ↪ V) → SDisj := fun f ↦
    have he1 : s(f 0, f 1) ∈ E := mem_edgeFinset.mpr (by
      rw [mem_edgeSet, top_adj]; exact f.injective.ne (by decide))
    have he2 : s(f 2, f 3) ∈ E := mem_edgeFinset.mpr (by
      rw [mem_edgeSet, top_adj]; exact f.injective.ne (by decide))
    have hdisj : Disjoint s(f 0, f 1).toFinset s(f 2, f 3).toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact (f.injective.ne (by decide : (0 : Fin 4) ≠ 2)) h
      · exact (f.injective.ne (by decide : (0 : Fin 4) ≠ 3)) h
      · exact (f.injective.ne (by decide : (1 : Fin 4) ≠ 2)) h
      · exact (f.injective.ne (by decide : (1 : Fin 4) ≠ 3)) h
    have hne : s(f 0, f 1) ≠ s(f 2, f 3) := fun hs ↦ by
      have hmem := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left (f 0) (f 1))
      exact Finset.disjoint_left.mp hdisj hmem (hs ▸ hmem)
    ⟨⟨(s(f 0, f 1), s(f 2, f 3)), Finset.mem_offDiag.mpr ⟨he1, he2, hne⟩⟩, hdisj⟩
  have hfib_card : ∀ q : SDisj, Fintype.card {f : Fin 4 ↪ V // proj f = q} = 4 := by
    intro q
    have hq := Finset.mem_offDiag.mp q.val.property
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he1, he2⟩ := exists_disjoint_endpoints
      (not_isDiag_of_mem_edgeFinset hq.1) (not_isDiag_of_mem_edgeFinset hq.2.1) q.property
    have hbool : Fintype.card (Bool × Bool) = 4 := by decide
    conv_rhs => rw [← hbool]
    let toFib : Bool × Bool → {f : Fin 4 ↪ V // proj f = q} := fun ⟨b1, b2⟩ ↦
      let fn : Fin 4 → V :=
        ![if b1 then b else a, if b1 then a else b, if b2 then d else c, if b2 then c else d]
      have hinj : Function.Injective fn := fun x y hxy ↦ by
        dsimp only [fn] at hxy
        cases b1 <;> cases b2 <;> fin_cases x <;> fin_cases y <;> simp_all
      ⟨⟨fn, hinj⟩, by
        apply Subtype.ext; apply Subtype.ext
        cases b1 <;> cases b2 <;> ext <;> simp [proj, fn, he1, he2, Sym2.eq_swap]⟩
    have hbij : Function.Bijective toFib := by
      constructor
      · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hEq
        have hfun : ∀ m : Fin 4, (toFib (x1, x2)).val m = (toFib (y1, y2)).val m :=
          fun m ↦ congrArg (fun z : {f : Fin 4 ↪ V // proj f = q} ↦ z.val m) hEq
        have h0 := hfun 0
        have h2' := hfun 2
        dsimp only [toFib, Function.Embedding.coeFn_mk] at h0 h2'
        cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;>
          first | rfl | exact absurd h0 hab | exact absurd h0.symm hab |
            exact absurd h2' hcd | exact absurd h2'.symm hcd
      · rintro ⟨f, hf⟩
        have hs1 : s(f 0, f 1) = s(a, b) := by
          have := congrArg (fun x : SDisj ↦ x.val.val.1) hf; simpa [proj, he1] using this
        have hs2 : s(f 2, f 3) = s(c, d) := by
          have := congrArg (fun x : SDisj ↦ x.val.val.2) hf; simpa [proj, he2] using this
        rw [Sym2.eq_iff] at hs1 hs2
        rcases hs1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hs2 with ⟨h2', h3⟩ | ⟨h2', h3⟩
        · exact ⟨(false, false), Subtype.ext (Function.Embedding.ext fun m ↦ by
            fin_cases m <;> simp [toFib, h0, h1, h2', h3])⟩
        · exact ⟨(false, true), Subtype.ext (Function.Embedding.ext fun m ↦ by
            fin_cases m <;> simp [toFib, h0, h1, h2', h3])⟩
        · exact ⟨(true, false), Subtype.ext (Function.Embedding.ext fun m ↦ by
            fin_cases m <;> simp [toFib, h0, h1, h2', h3])⟩
        · exact ⟨(true, true), Subtype.ext (Function.Embedding.ext fun m ↦ by
            fin_cases m <;> simp [toFib, h0, h1, h2', h3])⟩
    exact (Fintype.card_congr (Equiv.ofBijective toFib hbij)).symm
  have htot := Fintype.card_congr (Equiv.sigmaFiberEquiv proj)
  rw [Fintype.card_sigma] at htot
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 4] at htot
  rw [htot, Fintype.card_embedding_eq, Fintype.card_fin]
  simp [Nat.descFactorial_succ]
  ring

/-- **Two-disjoint-edge completion formula (`Nat.card` form).** On a finite vertex type `V` with
pairwise distinct vertices `i, j, k, l : V`, the number of labeled trees on `V` containing both
`{i, j}` and `{k, l}` equals `4 * (Nat.card V) ^ (Nat.card V - 4)`. -/
theorem natCard_isTree_adj_adj_disjoint {V : Type*} [Finite V] {i j k l : V}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} =
      4 * (Nat.card V) ^ (Nat.card V - 4) := by
  let _ := Fintype.ofFinite V
  classical
  have _ : Nonempty V := ⟨i⟩
  have hV4 : 4 ≤ Fintype.card V := by
    have hsub : ({i, j, k, l} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcard4 : ({i, j, k, l} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hkl]
      · simp [hjk, hjl]
      · simp [hij, hik, hil]
    omega
  rw [Nat.card_eq_fintype_card (α := V)]
  let E := (⊤ : SimpleGraph V).edgeFinset
  let Pairs := {p : {T : SimpleGraph V // T.IsTree} × E.offDiag //
    p.2.val.1 ∈ p.1.val.edgeSet ∧ p.2.val.2 ∈ p.1.val.edgeSet}
  have hleft : Nat.card Pairs =
      (Fintype.card V) ^ (Fintype.card V - 2) *
        ((Fintype.card V - 1) * (Fintype.card V - 2)) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.1)), Nat.card_sigma]
    have hfib : ∀ T : {T : SimpleGraph V // T.IsTree},
        Nat.card {p : Pairs // p.val.1 = T} = (Fintype.card V - 1) * (Fintype.card V - 2) := by
      intro T
      let eT : {p : Pairs // p.val.1 = T} ≃ (T.val.edgeFinset).offDiag :=
        { toFun := fun ⟨⟨⟨T', q'⟩, hq'⟩, hEq⟩ ↦ ⟨q'.val, Finset.mem_offDiag.mpr ⟨
            mem_edgeFinset.mpr (by dsimp only at hEq; subst hEq; exact hq'.1),
            mem_edgeFinset.mpr (by dsimp only at hEq; subst hEq; exact hq'.2),
            (Finset.mem_offDiag.mp q'.property).2.2⟩⟩
          invFun := fun q ↦
            have hq := Finset.mem_offDiag.mp q.property
            have hq1 : q.val.1 ∈ E :=
              mem_edgeFinset.mpr (edgeSet_mono le_top (mem_edgeFinset.mp hq.1))
            have hq2 : q.val.2 ∈ E :=
              mem_edgeFinset.mpr (edgeSet_mono le_top (mem_edgeFinset.mp hq.2.1))
            ⟨⟨⟨T, ⟨q.val, Finset.mem_offDiag.mpr ⟨hq1, hq2, hq.2.2⟩⟩⟩,
              ⟨mem_edgeFinset.mp hq.1, mem_edgeFinset.mp hq.2.1⟩⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card]
      have hedge := T.property.card_edgeFinset
      have hcardE : T.val.edgeFinset.card = Fintype.card V - 1 := by omega
      rw [hcardE, ← Nat.mul_sub_one, Nat.sub_sub]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_isTree, Nat.card_eq_fintype_card]
  let SShare := {q : E.offDiag // ¬ Disjoint q.val.1.toFinset q.val.2.toFinset}
  let SDisj := {q : E.offDiag // Disjoint q.val.1.toFinset q.val.2.toFinset}
  have hsum_pairs : Nat.card Pairs =
      (∑ _q : SShare, 3 * (Fintype.card V) ^ (Fintype.card V - 4)) +
        (∑ _q : SDisj, Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l}) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Pairs ↦ p.val.2)), Nat.card_sigma]
    have hfib_edge : ∀ (q : E.offDiag) {a b c d : V}
        (he1 : q.val.1 = s(a, b)) (he2 : q.val.2 = s(c, d)),
        {p : Pairs // p.val.2 = q} ≃
          {T : SimpleGraph V // T.IsTree ∧ T.Adj a b ∧ T.Adj c d} := fun q {_ _ _ _} he1 he2 ↦
      { toFun := fun ⟨⟨⟨T', q'⟩, hq'⟩, hEq⟩ ↦ ⟨T'.val, T'.property,
          by dsimp only at hEq; subst hEq; rw [he1, mem_edgeSet] at hq'; exact hq'.1,
          by dsimp only at hEq; subst hEq; rw [he2, mem_edgeSet] at hq'; exact hq'.2⟩
        invFun := fun T ↦ ⟨⟨⟨⟨T.val, T.property.1⟩, q⟩,
          ⟨by rw [he1, mem_edgeSet]; exact T.property.2.1,
           by rw [he2, mem_edgeSet]; exact T.property.2.2⟩⟩, rfl⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hEq⟩ ↦ by dsimp only at hEq; subst hEq; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hfib_share : ∀ q : E.offDiag, ¬ Disjoint q.val.1.toFinset q.val.2.toFinset →
        Nat.card {p : Pairs // p.val.2 = q} = 3 * (Fintype.card V) ^ (Fintype.card V - 4) := by
      intro q hnd
      have hq := Finset.mem_offDiag.mp q.property
      obtain ⟨u, v, w, huv, huw, hvw, he1, he2⟩ := exists_share_vertex_of_not_disjoint
        (not_isDiag_of_mem_edgeFinset hq.1) (not_isDiag_of_mem_edgeFinset hq.2.1) hq.2.2 hnd
      rw [Nat.card_congr (hfib_edge q he1 he2),
        natCard_isTree_adj_adj_share (by rw [Nat.card_eq_fintype_card]; exact hV4) huv huw hvw,
        Nat.card_eq_fintype_card]
    have hfib_disj : ∀ q : E.offDiag, Disjoint q.val.1.toFinset q.val.2.toFinset →
        Nat.card {p : Pairs // p.val.2 = q} =
          Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} := by
      intro q hdisj
      have hq := Finset.mem_offDiag.mp q.property
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he1, he2⟩ := exists_disjoint_endpoints
        (not_isDiag_of_mem_edgeFinset hq.1) (not_isDiag_of_mem_edgeFinset hq.2.1) hdisj
      rw [Nat.card_congr (hfib_edge q he1 he2),
        natCard_isTree_adj_adj_disjoint_eq hab hac had hbc hbd hcd hij hik hil hjk hjl hkl]
    have hsplit_eq : (∑ q : E.offDiag, Nat.card {p : Pairs // p.val.2 = q}) =
        (∑ q : SShare, Nat.card {p : Pairs // p.val.2 = q.val}) +
          (∑ q : SDisj, Nat.card {p : Pairs // p.val.2 = q.val}) := by
      rw [add_comm, ← Fintype.sum_subtype_add_sum_subtype
        (fun q : E.offDiag ↦ Disjoint q.val.1.toFinset q.val.2.toFinset)]
    rw [hsplit_eq]
    congr 1
    · exact Finset.sum_congr rfl fun q _ ↦ hfib_share q.val q.property
    · exact Finset.sum_congr rfl fun q _ ↦ hfib_disj q.val q.property
  rw [hleft, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_share_edgePairs,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_pairs
  have hscaled := congrArg (4 * ·) hsum_pairs
  have hsub : 4 * (Fintype.card V) ^ (Fintype.card V - 2) *
        ((Fintype.card V - 1) * (Fintype.card V - 2)) =
      4 * (Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) *
        (3 * (Fintype.card V) ^ (Fintype.card V - 4))) +
        Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) *
          Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} := by
    calc
      4 * (Fintype.card V) ^ (Fintype.card V - 2) * ((Fintype.card V - 1) * (Fintype.card V - 2))
        = 4 * ((Fintype.card V) ^ (Fintype.card V - 2) *
            ((Fintype.card V - 1) * (Fintype.card V - 2))) := by ring
      _ = 4 * (Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) *
            (3 * (Fintype.card V) ^ (Fintype.card V - 4)) +
            Fintype.card SDisj *
              Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l}) := hscaled
      _ = 4 * (Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) *
            (3 * (Fintype.card V) ^ (Fintype.card V - 4))) +
            (4 * Fintype.card SDisj) *
              Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} := by ring
      _ = _ := by rw [card_disj_edgePairs_mul_four]
  have hexp : Fintype.card V - 2 = (Fintype.card V - 4) + 2 := by omega
  conv_lhs at hsub => rw [hexp, pow_add]
  have hcancel :
      (Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3)) *
        Nat.card {T : SimpleGraph V // T.IsTree ∧ T.Adj i j ∧ T.Adj k l} =
      (Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3)) *
        (4 * (Fintype.card V) ^ (Fintype.card V - 4)) := by
    zify [show 4 ≤ Fintype.card V from hV4, show 3 ≤ Fintype.card V by omega,
      show 2 ≤ Fintype.card V by omega, show 1 ≤ Fintype.card V by omega] at hsub ⊢
    linarith
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    hcancel

/-- **Two-disjoint-edge completion formula (`Set.ncard` form).** -/
theorem ncard_setOf_isTree_adj_adj_disjoint {V : Type*} [Finite V] {i j k l : V}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    {T : SimpleGraph V | T.IsTree ∧ T.Adj i j ∧ T.Adj k l}.ncard =
      4 * (Nat.card V) ^ (Nat.card V - 4) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_adj_adj_disjoint hij hik hil hjk hjl hkl

end TwoDisjointEdges

/-! ### 5. Concrete Witnesses and Sharpness Evaluations -/

section Witnesses

/-- On `Fin 2`, there is a unique labeled tree containing `{0, 1}` (showing `3 ≤ Nat.card V` is
sharp in `natCard_isTree_adj`, since `2 * 2 ^ (2 - 3) = 2 ≠ 1`). -/
theorem ncard_setOf_isTree_adj_fin_two :
    {T : SimpleGraph (Fin 2) | T.IsTree ∧ T.Adj 0 1}.ncard = 1 := by
  rw [ncard_setOf_isTree_adj_of_card_eq_two (Nat.card_fin 2) (by decide)]

/-- On `Fin 3`, there are `2 * 3 ^ 0 = 2` labeled trees containing `{0, 1}`. -/
theorem ncard_setOf_isTree_adj_fin_three :
    {T : SimpleGraph (Fin 3) | T.IsTree ∧ T.Adj 0 1}.ncard = 2 := by
  rw [ncard_setOf_isTree_adj (by simp) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 3`, there is a unique labeled tree containing `{0, 1}` and `{0, 2}` (showing
`4 ≤ Nat.card V` is sharp in `natCard_isTree_adj_adj_share`, since `3 * 3 ^ (3 - 4) = 3 ≠ 1`). -/
theorem ncard_setOf_isTree_adj_adj_share_fin_three :
    {T : SimpleGraph (Fin 3) | T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 0 2}.ncard = 1 := by
  rw [ncard_setOf_isTree_adj_adj_share_of_card_eq_three (Nat.card_fin 3)
    (by decide) (by decide) (by decide)]

/-- On `Fin 4`, there are `2 * 4 ^ 1 = 8` labeled trees containing `{0, 1}`. -/
theorem ncard_setOf_isTree_adj_fin_four :
    {T : SimpleGraph (Fin 4) | T.IsTree ∧ T.Adj 0 1}.ncard = 8 := by
  rw [ncard_setOf_isTree_adj (by simp) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 4`, there are `3 * 4 ^ 0 = 3` labeled trees containing `{0, 1}` and `{0, 2}`. -/
theorem ncard_setOf_isTree_adj_adj_share_fin_four :
    {T : SimpleGraph (Fin 4) | T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 0 2}.ncard = 3 := by
  rw [ncard_setOf_isTree_adj_adj_share (by simp) (by decide) (by decide) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 4`, there are `4 * 4 ^ 0 = 4` labeled trees containing the disjoint edges `{0, 1}` and
`{2, 3}`. -/
theorem ncard_setOf_isTree_adj_adj_disjoint_fin_four :
    {T : SimpleGraph (Fin 4) | T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 2 3}.ncard = 4 := by
  rw [ncard_setOf_isTree_adj_adj_disjoint (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 5`, there are `2 * 5 ^ 2 = 50` labeled trees containing `{0, 1}`. -/
theorem ncard_setOf_isTree_adj_fin_five :
    {T : SimpleGraph (Fin 5) | T.IsTree ∧ T.Adj 0 1}.ncard = 50 := by
  rw [ncard_setOf_isTree_adj (by simp) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 5`, there are `3 * 5 ^ 1 = 15` labeled trees containing `{0, 1}` and `{0, 2}`. -/
theorem ncard_setOf_isTree_adj_adj_share_fin_five :
    {T : SimpleGraph (Fin 5) | T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 0 2}.ncard = 15 := by
  rw [ncard_setOf_isTree_adj_adj_share (by simp) (by decide) (by decide) (by decide), Nat.card_fin]
  norm_num

/-- On `Fin 5`, there are `4 * 5 ^ 1 = 20` labeled trees containing the disjoint edges `{0, 1}` and
`{2, 3}`. -/
theorem ncard_setOf_isTree_adj_adj_disjoint_fin_five :
    {T : SimpleGraph (Fin 5) | T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 2 3}.ncard = 20 := by
  rw [ncard_setOf_isTree_adj_adj_disjoint (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), Nat.card_fin]
  norm_num

/-- Concrete non-vacuity witness on `Fin 4`: `pathGraph 4` is a tree containing both `{0, 1}` and
`{2, 3}`. -/
theorem exists_isTree_adj_adj_disjoint_fin_four :
    ∃ T : SimpleGraph (Fin 4), T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 2 3 :=
  ⟨pathGraph 4, isTree_pathGraph_add_one 3, by decide, by decide⟩

end Witnesses

end SimpleGraph
