module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.ElementOrderSum.AbelianPrimary
import PaperLib.GroupTheory.ElementOrderSum.Relative
import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import Mathlib.Tactic.Positivity

/-!
# Average Element Order of a Finite Monoid or Group

Foundational theory of the average element order
$o(M) = \frac{\psi(M)}{|M|} = \frac{1}{|M|} \sum_{x \in M} \mathrm{ord}(x) \in \mathbb{Q}$ of a
finite monoid $M$ (equal to $0$ when $M$ is infinite), coprime direct-product multiplicativity,
explicit evaluation on elementary abelian $p$-groups $C_p^k$, the normal-quotient monotonicity
inequality $o(G / N) \le o(G)$, and subgroup monotonicity $o(H) \le o(G)$ for finite abelian
groups via Hall--Macdonald subgroup--quotient duality, together with the $S_3$ sharpness witness.

## Main declarations

* `Monoid.averageOrder`, `Monoid.averageOrder_def`, `Monoid.averageOrder_of_infinite`,
  `Monoid.averageOrder_eq_sum`, `Monoid.averageOrder_congr`, `Monoid.averageOrder_pos`,
  `Monoid.one_le_averageOrder`, `Monoid.one_lt_averageOrder`, `Monoid.averageOrder_bot`:
  core definition, basic API, isomorphism invariance, and positivity bounds.
* `Monoid.averageOrder_prod_of_coprime`, `Monoid.averageOrder_pi_of_pairwise_coprime`,
  `Monoid.averageOrder_pi_zmod_prime`: coprime direct-product multiplicativity and elementary
  abelian $p$-group evaluation.
* `Subgroup.averageOrder_quotient_le`, `CommGroup.averageOrder_subgroup_le`,
  `Group.averageOrder_subgroup_le_of_comm`: quotient monotonicity $o(G / N) \le o(G)$ for normal
  subgroups of finite groups and subgroup monotonicity $o(H) \le o(G)$ for finite abelian groups.
* `Monoid.averageOrder_multiplicative_zmod_two`, `Monoid.averageOrder_kleinFour`,
  `Equiv.Perm.averageOrder_perm_fin_three`,
  `Equiv.Perm.exists_subgroup_averageOrder_gt_of_perm_fin_three`: concrete evaluations and
  non-abelian sharpness witness ($o(S_3) = 13 / 6 < 7 / 3 = o(A_3)$).

## References

* Mihai-Silviu Lazorec, *Some density results involving the average order of a finite group*,
  arXiv:2303.04886 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Core Definitions and Basic API -/

section CoreDefinitions

/-- The average element order $o(M) = \psi(M) / |M| \in \mathbb{Q}$ of a finite monoid $M$,
equal to $0$ when $M$ is infinite. -/
noncomputable def Monoid.averageOrder (M : Type*) [Monoid M] : ℚ :=
  (Monoid.elementOrderSum M : ℚ) / (Nat.card M : ℚ)

/-- Definitional formula for `Monoid.averageOrder`. -/
theorem Monoid.averageOrder_def (M : Type*) [Monoid M] :
    Monoid.averageOrder M = (Monoid.elementOrderSum M : ℚ) / (Nat.card M : ℚ) := by rfl

/-- On any infinite monoid $M$, `Monoid.averageOrder M = 0`. -/
@[simp, grind =]
theorem Monoid.averageOrder_of_infinite (M : Type*) [Monoid M] [Infinite M] :
    Monoid.averageOrder M = 0 := by
  simp [Monoid.averageOrder_def]

/-- For a `Fintype` monoid $M$,
`Monoid.averageOrder M = (∑ x : M, (orderOf x : ℚ)) / (Fintype.card M : ℚ)`. -/
theorem Monoid.averageOrder_eq_sum (M : Type*) [Monoid M] [Fintype M] :
    Monoid.averageOrder M = (∑ x : M, (orderOf x : ℚ)) / (Fintype.card M : ℚ) := by
  rw [Monoid.averageOrder_def, Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card,
    Nat.cast_sum]

/-- Isomorphic monoids have equal average element orders. -/
theorem Monoid.averageOrder_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.averageOrder M = Monoid.averageOrder N := by
  rw [Monoid.averageOrder_def, Monoid.averageOrder_def, Monoid.elementOrderSum_congr e,
    Nat.card_congr e.toEquiv]

/-- Every finite monoid (since it is inhabited by `1`) has positive average element order. -/
theorem Monoid.averageOrder_pos (M : Type*) [Monoid M] [Finite M] :
    0 < Monoid.averageOrder M := by
  rw [Monoid.averageOrder_def]
  exact div_pos (Nat.cast_pos.mpr (Monoid.elementOrderSum_pos M)) (Nat.cast_pos.mpr Nat.card_pos)

/-- Every finite left-cancellative monoid $M$ satisfies $1 \le o(M)$. -/
theorem Monoid.one_le_averageOrder (M : Type*) [LeftCancelMonoid M] [Finite M] :
    1 ≤ Monoid.averageOrder M := by
  rw [Monoid.averageOrder_def,
    one_le_div (Nat.cast_pos.mpr (Nat.card_pos (α := M)))]
  exact Nat.cast_le.mpr (Monoid.card_le_elementOrderSum M)

/-- Every nontrivial finite left-cancellative monoid $M$ satisfies $1 < o(M)$. -/
theorem Monoid.one_lt_averageOrder (M : Type*) [LeftCancelMonoid M] [Finite M] [Nontrivial M] :
    1 < Monoid.averageOrder M := by
  rw [Monoid.averageOrder_def,
    one_lt_div (Nat.cast_pos.mpr (Nat.card_pos (α := M)))]
  exact Nat.cast_lt.mpr (Monoid.card_lt_elementOrderSum M)

/-- The trivial subgroup has average element order equal to $1$. -/
@[simp, grind =]
theorem Monoid.averageOrder_bot (G : Type*) [Group G] :
    Monoid.averageOrder (⊥ : Subgroup G) = 1 := by
  rw [Monoid.averageOrder_def, Monoid.elementOrderSum_bot, Subgroup.card_bot]
  norm_num

end CoreDefinitions

/-! ### Coprime Multiplicativity and Elementary Abelian Evaluation -/

section Multiplicativity

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$, $o(G \times H) = o(G) \cdot o(H)$. -/
theorem Monoid.averageOrder_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    Monoid.averageOrder (G × H) = Monoid.averageOrder G * Monoid.averageOrder H := by
  simp only [Monoid.averageOrder_def, Monoid.elementOrderSum_prod_of_coprime hcop, Nat.card_prod]
  push_cast
  ring

/-- Indexed coprime direct-product multiplicativity:
$o\bigl(\prod_i G_i\bigr) = \prod_i o(G_i)$ for finite groups of pairwise coprime orders. -/
theorem Monoid.averageOrder_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    Monoid.averageOrder (∀ i, G i) = ∏ i, Monoid.averageOrder (G i) := by
  simp only [Monoid.averageOrder_def, Monoid.elementOrderSum_pi_of_pairwise_coprime hcop,
    Nat.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

/-- Exact average element order for an elementary abelian $p$-group $C_p^k$ ($p$ prime):
$o(C_p^k) = (p^{k + 1} - p + 1) / p^k$. -/
theorem Monoid.averageOrder_pi_zmod_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Monoid.averageOrder (Fin k → Multiplicative (ZMod p)) =
      ((p : ℚ) ^ (k + 1) - (p : ℚ) + 1) / (p : ℚ) ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Fin k → Multiplicative (ZMod p)) = p ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card p,
      Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsum1 : Monoid.elementOrderSum (Fin 0 → Multiplicative (ZMod p)) = 1 := by
      rw [Monoid.elementOrderSum_eq_sum,
        Fintype.sum_eq_single (1 : Fin 0 → Multiplicative (ZMod p))
          (fun x hx ↦ (hx (Subsingleton.elim x 1)).elim), orderOf_one]
    rw [Monoid.averageOrder_def, hsum1, hcard]
    norm_num
  · have hp_le : p ≤ p ^ (k + 1) := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [Monoid.averageOrder_def, Monoid.elementOrderSum_pi_zmod_prime hp hk, hcard]
    rw [Nat.cast_add, Nat.cast_sub hp_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]

end Multiplicativity

/-! ### Quotient and Subgroup Monotonicity -/

section QuotientAndSubgroup

/-- For any finite group $G$ and normal subgroup $N \unlhd G$, $o(G / N) \le o(G)$. -/
theorem Subgroup.averageOrder_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Monoid.averageOrder (G ⧸ N) ≤ Monoid.averageOrder G := by
  have hrel_le : N.relElementOrderSum ≤ Monoid.elementOrderSum G := by
    let _ := Fintype.ofFinite G
    rw [Subgroup.relElementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    exact Finset.sum_le_sum fun x _ ↦ N.relOrder_le_orderOf_of_finite x
  rw [N.relElementOrderSum_eq_card_mul_quotient] at hrel_le
  have hcard_eq : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
    rw [← Subgroup.index_eq_card, N.card_mul_index]
  have hN_pos : (0 : ℚ) < (Nat.card N : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hQ_pos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Monoid.averageOrder_def, Monoid.averageOrder_def]
  rw [div_le_div_iff₀ hQ_pos hG_pos, ← hcard_eq, Nat.cast_mul]
  have hcast : ((Nat.card N : ℚ) * (Monoid.elementOrderSum (G ⧸ N) : ℚ)) ≤
      (Monoid.elementOrderSum G : ℚ) := by
    exact_mod_cast hrel_le
  nlinarith

/-- For any finite abelian group $G$ and subgroup $H \le G$, $o(H) \le o(G)$. -/
theorem CommGroup.averageOrder_subgroup_le {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) :
    Monoid.averageOrder H ≤ Monoid.averageOrder G := by
  obtain ⟨K, _, ⟨e⟩⟩ :=
    CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv H
  rw [← Monoid.averageOrder_congr e]
  exact K.averageOrder_quotient_le

/-- Commutative-hypothesis version of `CommGroup.averageOrder_subgroup_le` for `Group G`. -/
theorem Group.averageOrder_subgroup_le_of_comm {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x) (H : Subgroup G) :
    Monoid.averageOrder H ≤ Monoid.averageOrder G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact CommGroup.averageOrder_subgroup_le H

end QuotientAndSubgroup

/-! ### Concrete Witnesses and Non-Abelian Sharpness -/

section ConcreteWitnesses

/-- Concrete evaluation $o(C_2) = 3 / 2$. -/
theorem Monoid.averageOrder_multiplicative_zmod_two :
    Monoid.averageOrder (Multiplicative (ZMod 2)) = 3 / 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 2]
  rw [Monoid.averageOrder_def, ← Nat.cyclicElementOrderSum_def 2,
    Nat.cyclicElementOrderSum_two, hcard]
  norm_num

/-- Concrete evaluation $o(C_2 \times C_2) = 7 / 4$. -/
theorem Monoid.averageOrder_kleinFour :
    Monoid.averageOrder (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 / 4 := by
  have heq :
      Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 := by
    have hnorm := Group.normalizedElementOrderSum_kleinFour
    have hcard :
        Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    have h4 : Nat.cyclicElementOrderSum 4 = 11 := by
      simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
    rw [Group.normalizedElementOrderSum_def, hcard, h4] at hnorm
    have hQ :
        (Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : ℚ) =
          7 := by
      linarith
    exact_mod_cast hQ
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [Monoid.averageOrder_def, heq, hcard]
  norm_num

/-- Concrete evaluation on $S_3$: $o(S_3) = 13 / 6$. -/
theorem Equiv.Perm.averageOrder_perm_fin_three :
    Monoid.averageOrder (Equiv.Perm (Fin 3)) = 13 / 6 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Monoid.averageOrder_def, Group.elementOrderSum_perm_fin_three, hcard]
  norm_num

/-- Sharpness witness for `CommGroup.averageOrder_subgroup_le`: in the non-abelian group
$S_3$, the alternating subgroup $A_3$ has strictly larger average order
($7 / 3 > 13 / 6 = o(S_3)$). -/
theorem Equiv.Perm.exists_subgroup_averageOrder_gt_of_perm_fin_three :
    ∃ H : Subgroup (Equiv.Perm (Fin 3)),
      Monoid.averageOrder (Equiv.Perm (Fin 3)) < Monoid.averageOrder H := by
  refine ⟨alternatingGroup (Fin 3), ?_⟩
  have hcard_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hcyc : IsCyclic (alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (p := 3) hcard_A3
  have hsum_A3 : Monoid.elementOrderSum (alternatingGroup (Fin 3)) = 7 := by
    rw [IsCyclic.elementOrderSum_eq, hcard_A3, Nat.cyclicElementOrderSum_three]
  have havg_A3 : Monoid.averageOrder (alternatingGroup (Fin 3)) = 7 / 3 := by
    rw [Monoid.averageOrder_def, hsum_A3, hcard_A3]
    norm_num
  rw [Equiv.Perm.averageOrder_perm_fin_three, havg_A3]
  norm_num

end ConcreteWitnesses
