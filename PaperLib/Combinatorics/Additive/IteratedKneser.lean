/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.Kneser

/-!
# Iterated Kneser Addition and Multiplication Theorem

This module extends Kneser's binary addition and multiplication theorem from
`PaperLib.Combinatorics.Additive.Kneser` to arbitrary nonempty finite lists of nonempty finite
subsets of a commutative group, under standard Lean axioms.

For a nonempty list `L = [A₁, ..., Aᵣ]` of nonempty finite subsets of a commutative group `G` with
stabilizer `H := L.prod.mulStabilizer` (additively `H := L.sum.addStabilizer`), iterated Kneser's
theorem states that
`∑_{A ∈ L} #(A * H) ≤ #L.prod + (L.length - 1) * #H`,
equivalently `(∑_{A ∈ L} #(A * H)) - (L.length - 1) * #H ≤ #L.prod`.

## Main results

- `Finset.card_list_mul_stabilizer_sum_le`, `Finset.card_list_add_stabilizer_sum_le`:
  subtraction-free iterated `r`-fold Kneser theorem for nonempty lists of nonempty finsets.
- `Finset.kneser_list_mul`, `Finset.kneser_list_add`:
  standard iterated `r`-fold Kneser theorem for nonempty lists of nonempty finsets.

## References

- M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Mathematische Zeitschrift
  **58** (1953), 459--484, doi:10.1007/bf01174162.
- M. Kneser, *Summenmengen in lokalkompakten abelschen Gruppen*, Mathematische Zeitschrift
  **66** (1956), 88--110, doi:10.1007/bf01186598.
- J. H. B. Kemperman, *On small sumsets in an abelian group*, Acta Mathematica **103** (1960),
  63--88, doi:10.1007/bf02546525.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press (2006), Ch. 5, doi:10.1017/cbo9780511755149.
- D. J. Grynkiewicz, *Structural Additive Theory*, Developments in Mathematics 30, Springer
  (2013), doi:10.1007/978-3-319-00416-7.
* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  arXiv:2502.13409 (2025) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, Kneser theorem, sumsets, stabilizer
-/

public section

open scoped Pointwise

namespace Finset

section IteratedKneser

variable {G : Type*} [CommGroup G] [DecidableEq G]

@[to_additive]
private lemma list_prod_nonempty_aux {L : List (Finset G)} (hL : ∀ A ∈ L, A.Nonempty) :
    L.prod.Nonempty := by
  induction L with
  | nil => exact Finset.one_nonempty
  | cons A L' ih =>
    rw [List.prod_cons]
    exact (hL A List.mem_cons_self).mul (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

@[to_additive]
private lemma mulStabilizer_eq_of_mul_eq {S K : Finset G} (hS : S.Nonempty)
    (hSK : S * K = S) (hsub : S.mulStabilizer ⊆ K) :
    S.mulStabilizer = K := by
  apply Finset.Subset.antisymm hsub
  intro k hk
  rw [Finset.mem_mulStabilizer_iff hS]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_smul_finset])
  obtain ⟨s, hs, rfl⟩ := Finset.mem_smul_finset.mp hx
  rw [smul_eq_mul, mul_comm]
  exact hSK ▸ Finset.mul_mem_mul hs hk

@[to_additive]
private lemma card_list_mul_stabilizer_sum_le_aux :
    ∀ {n : ℕ} {L : List (Finset G)}, L.length = n → L ≠ [] → (∀ A ∈ L, A.Nonempty) →
      (L.map fun A ↦ #(A * L.prod.mulStabilizer)).sum ≤
        #L.prod + (L.length - 1) * #L.prod.mulStabilizer
  | 0, L, hlen, hne, _ => absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | 1, [A], _, _, hL => by
    have hA : A.Nonempty := hL A List.mem_cons_self
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.length_singleton, Nat.sub_self, zero_mul,
      Finset.mul_mulStabilizer_eq_self hA, le_rfl]
  | n + 2, A :: B :: L'', hlen, _, hL => by
    have hA : A.Nonempty := hL A List.mem_cons_self
    have hB : B.Nonempty := hL B (List.mem_cons_of_mem A List.mem_cons_self)
    have hL'' : ∀ C ∈ L'', C.Nonempty :=
      fun C hC ↦ hL C (List.mem_cons_of_mem A (List.mem_cons_of_mem B hC))
    -- Step 1: Track the stabilizer `K` of `P = A * Q` on the tail `Q * K`.
    set Q : Finset G := (B :: L'').prod
    have hQ : Q.Nonempty := list_prod_nonempty_aux fun C hC ↦ hL C (List.mem_cons_of_mem A hC)
    set P : Finset G := (A :: B :: L'').prod
    have hP_eq : P = A * Q := List.prod_cons
    have hP : P.Nonempty := hP_eq ▸ hA.mul hQ
    set K : Finset G := P.mulStabilizer
    have hK_ne : K.Nonempty := Finset.mulStabilizer_nonempty hP
    have hKK : K * K = K := Finset.mulStabilizer_mul_self hP
    have hPK : P * K = P := Finset.mul_mulStabilizer_eq_self hP
    have hQK_ne : (Q * K).Nonempty := hQ.mul hK_ne
    have hAQK : A * (Q * K) = P := by rw [← mul_assoc, hP_eq.symm, hPK]
    have hQK_stab : (Q * K).mulStabilizer = K := by
      refine mulStabilizer_eq_of_mul_eq hQK_ne (by rw [mul_assoc, hKK]) ?_
      have hsub := Finset.mulStabilizer_subset_mulStabilizer_mul_left hA hQK_ne
      rwa [hAQK] at hsub
    -- Step 2: Apply the induction hypothesis to `(B * K) :: L''`.
    set L₁ : List (Finset G) := (B * K) :: L''
    have hL₁_prod : L₁.prod = Q * K := by
      simp only [L₁, Q, List.prod_cons]
      ac_rfl
    have hL₁_ne : ∀ C ∈ L₁, C.Nonempty := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hB.mul hK_ne
      · exact hL'' C hC'
    have ih := card_list_mul_stabilizer_sum_le_aux (n := n + 1)
      (by simp only [List.length_cons] at hlen ⊢; omega) (List.cons_ne_nil _ _) hL₁_ne
    rw [hL₁_prod, hQK_stab] at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih
    rw [mul_assoc, hKK] at ih
    -- Step 3: Apply binary Kneser to `(A, Q * K)` and combine bounds.
    have hkneser := Finset.card_mul_stabilizer_add_le hA hQK_ne
    rw [hAQK] at hkneser
    have hQKK : (Q * K) * K = Q * K := by rw [mul_assoc, hKK]
    rw [hQKK] at hkneser
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change #(A * K) + (#(B * K) + (L''.map fun C ↦ #(C * K)).sum) ≤
      #P + (L''.length + 1) * #K
    calc #(A * K) + (#(B * K) + (L''.map fun C ↦ #(C * K)).sum)
        ≤ #(A * K) + (#(Q * K) + L''.length * #K) := Nat.add_le_add_left ih _
      _ = (#(A * K) + #(Q * K)) + L''.length * #K := by omega
      _ ≤ (#P + #K) + L''.length * #K := Nat.add_le_add_right hkneser _
      _ = #P + (L''.length + 1) * #K := by rw [add_one_mul]; omega

/-- Iterated Kneser's multiplication theorem (subtraction-free form): for a nonempty list `L` of
nonempty finite subsets of a commutative group `G` with stabilizer `H := L.prod.mulStabilizer`,
`∑_{A ∈ L} #(A * H) ≤ #L.prod + (L.length - 1) * #H`. -/
@[to_additive
/-- Iterated Kneser's addition theorem (subtraction-free form): for a nonempty list `L` of nonempty
finite subsets of an additive commutative group `G` with stabilizer `H := L.sum.addStabilizer`,
`∑_{A ∈ L} #(A + H) ≤ #L.sum + (L.length - 1) * #H`. -/]
theorem card_list_mul_stabilizer_sum_le {L : List (Finset G)} (hL : L ≠ [])
    (hne : ∀ A ∈ L, A.Nonempty) :
    (L.map fun A ↦ #(A * L.prod.mulStabilizer)).sum ≤
      #L.prod + (L.length - 1) * #L.prod.mulStabilizer :=
  card_list_mul_stabilizer_sum_le_aux rfl hL hne

/-- Iterated Kneser's multiplication theorem: for a nonempty list `L` of nonempty finite subsets of
a commutative group `G` with stabilizer `H := L.prod.mulStabilizer`,
`(∑_{A ∈ L} #(A * H)) - (L.length - 1) * #H ≤ #L.prod`.
Because every `A ∈ L` is nonempty, `#H ≤ #(A * H)`, so the natural-number subtraction is exact
(non-clamping). -/
@[to_additive
/-- Iterated Kneser's addition theorem: for a nonempty list `L` of nonempty finite subsets of an
additive commutative group `G` with stabilizer `H := L.sum.addStabilizer`,
`(∑_{A ∈ L} #(A + H)) - (L.length - 1) * #H ≤ #L.sum`.
Because every `A ∈ L` is nonempty, `#H ≤ #(A + H)`, so the natural-number subtraction is exact
(non-clamping). -/]
theorem kneser_list_mul {L : List (Finset G)} (hL : L ≠ []) (hne : ∀ A ∈ L, A.Nonempty) :
    (L.map fun A ↦ #(A * L.prod.mulStabilizer)).sum - (L.length - 1) * #L.prod.mulStabilizer ≤
      #L.prod :=
  Nat.sub_le_of_le_add (card_list_mul_stabilizer_sum_le hL hne)

end IteratedKneser

end Finset

end

/-! ### Non-vacuity and sharpness witness -/

/- Three-fold non-vacuity and sharpness witness for iterated Kneser's addition theorem in
`ZMod 6`: for `L = [{0, 1, 3, 4}, {0, 3}, {0, 3}]`, the sumset `L.sum = {0, 1, 3, 4}` has
nontrivial stabilizer `H = {0, 3}` of cardinality `2`, violates the trivial-stabilizer bound
`#L.sum + 2 < (L.map Finset.card).sum`, and attains exact equality
`(L.map fun A ↦ #(A + H)).sum - (L.length - 1) * #H = #L.sum`. -/
open scoped Finset Pointwise in
example :
    ∃ L : List (Finset (ZMod 6)),
      L.length = 3 ∧
      (∀ A ∈ L, A.Nonempty) ∧
      #L.sum.addStabilizer = 2 ∧
      #L.sum + (L.length - 1) < (L.map Finset.card).sum ∧
      (L.map fun A ↦ #(A + L.sum.addStabilizer)).sum - (L.length - 1) * #L.sum.addStabilizer =
        #L.sum := by
  refine ⟨[{0, 1, 3, 4}, {0, 3}, {0, 3}], ?_⟩
  decide
