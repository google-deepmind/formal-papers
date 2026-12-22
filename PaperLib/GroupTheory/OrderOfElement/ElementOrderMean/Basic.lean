module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Positivity

/-!
# Element-Order Means: Core Theory, Monotonicity, and Benchmark Evaluations

Foundational theory of the product of element orders $\rho(M) = \prod_{x \in M} \mathrm{ord}(x)$
of a finite monoid $M$, the arithmetic mean ratio $\psi''(G) = \psi(G) / |G|^2 \in \mathbb{Q}$, and
the geometric mean ratio $l(G) = \rho(G)^{1 / |G|} / |G| \in \mathbb{R}$ of a finite group $G$,
proved unconditionally under standard Lean axioms in
`namespace PaperLib.GroupTheory.OrderOfElement`.

## Main definitions

* `PaperLib.GroupTheory.OrderOfElement.elementOrderProd`: the element-order product
  $\rho(M) = \prod_{x \in M} \mathrm{ord}(x)$ on finite monoids ($0$ on infinite monoids).
* `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio`: the arithmetic mean ratio
  $\psi''(G) = \psi(G) / |G|^2 \in \mathbb{Q}$ of a group $G$.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio`: the geometric mean ratio
  $l(G) = \rho(G)^{1 / |G|} / |G| \in \mathbb{R}$ of a group $G$.

## Main results

* Core `_def`/`_eq_prod`/`_eq_div`/`_of_infinite`/`_congr`/`_pos` APIs for `elementOrderProd`,
  `elementOrderSumRatio`, `elementOrderProdRatio`, and `elementOrderProd_bot`.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_le_elementOrderSumRatio`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_lt_one`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_lt_one`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_le_one`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_le_one`: AM-GM comparison
  $l(G) \le \psi''(G)$ and strict upper bounds below $1$ on nontrivial finite groups.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_prod_of_coprime`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_prod_of_coprime`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_prod_of_coprime`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_eq_mul_of_normal_isComplement`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_eq_mul_of_normal_isComplement`:
  coprime direct-product and normal complement multiplicativity.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_lt_quotient`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_lt_quotient`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_lt_subgroup_of_isCyclic`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_lt_subgroup_of_isCyclic`: strict
  quotient monotonicity and strict proper-subgroup monotonicity for finite cyclic groups.
* `exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt`,
  `exists_index_zpowers_lt_inv_of_elementOrderProdRatio_gt`,
  `exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv`,
  `exists_normal_isCyclic_sylow_of_elementOrderProdRatio_gt_inv`: averaging principle and
  cyclic normal Sylow criterion above $p^{-1}$.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_zmod_pow`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_zmod_pow`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_zmod_pow`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_dihedralGroup`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_quaternionGroup`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_dihedral`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_dihedral`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_dihedral`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_zmod_pow_bounds`,
  `PaperLib.GroupTheory.OrderOfElement.inv_lt_elementOrderProdRatio_dihedral`,
  `PaperLib.GroupTheory.OrderOfElement.inv_lt_elementOrderSumRatio_dihedral`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderSumRatio_of_card_prime_pow`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_of_card_prime_pow`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_prime_pow_bounds`: prime-power cyclic
  and dihedral $D_{2 p}$ closed forms and bounds.
* Exact evaluations of `elementOrderProd`, `elementOrderSumRatio`, and `elementOrderProdRatio`
  on $C_2 \times C_2$, $Q_8$, $S_3$, $A_4$, $A_5$, $S_4$, $S_5$, and
  `elementOrderProdRatio_perm_fin_three_prod_zmod_three_eq_dihedral_nine`
  ($l(S_3 \times C_3) = l(D_{18})$).

## References

* E. Di Domenico, C. Monetta, and M. Noce, *Upper bounds for the product of element orders of
  finite groups*, J. Algebraic Combin. **57** (2023), no. 4, 1033–1043,
  doi:10.1007/s10801-023-01222-w.
* V. Grazian, C. Monetta, and M. Noce, *On the structure of finite groups determined by the
  arithmetic and geometric means of element orders*, Comm. Algebra **52** (2024), no. 7,
  2715–2723, doi:10.1080/00927872.2024.2305283.
* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  Israel J. Math. **238** (2020), no. 2, 629–637, doi:10.1007/s11856-020-2033-9.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society (2008), doi:10.1090/gsm/092, ISBN 978-0-8218-4344-4.
* D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing (2007; orig. 1968),
  ISBN 978-0-8218-4342-0.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Core Definitions and APIs -/

section CoreDefinitions

/-- The product of element orders $\rho(M) = \prod_{x \in M} \mathrm{ord}(x)$ of a finite monoid
$M$, equal to $0$ on all infinite monoids. -/
noncomputable def elementOrderProd (M : Type*) [Monoid M] : ℕ :=
  @dite ℕ (Finite M) (Classical.propDecidable (Finite M))
    (fun _ ↦ let _ := Fintype.ofFinite M; ∏ x : M, orderOf x) (fun _ ↦ 0)

/-- Definitional formula for `elementOrderProd`. -/
theorem elementOrderProd_def (M : Type*) [Monoid M] :
    elementOrderProd M =
      @dite ℕ (Finite M) (Classical.propDecidable (Finite M))
        (fun _ ↦ let _ := Fintype.ofFinite M; ∏ x : M, orderOf x) (fun _ ↦ 0) := by rfl

/-- For a `Fintype` monoid $M$, `elementOrderProd M = ∏ x : M, orderOf x`. -/
theorem elementOrderProd_eq_prod (M : Type*) [Monoid M] [Fintype M] :
    elementOrderProd M = ∏ x : M, orderOf x := by
  rw [elementOrderProd_def]; split_ifs with h; · convert rfl
  · exact (h inferInstance).elim

/-- On any infinite monoid $M$, `elementOrderProd M = 0`. -/
@[simp, grind =]
theorem elementOrderProd_of_infinite (M : Type*) [Monoid M] [Infinite M] :
    elementOrderProd M = 0 := by
  rw [elementOrderProd_def]; split_ifs with h; · exact (not_finite M).elim
  · rfl

/-- Isomorphic monoids have equal element-order products. -/
theorem elementOrderProd_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    elementOrderProd M = elementOrderProd N := by
  by_cases hM : Finite M
  · have : Finite N := Finite.of_equiv M e.toEquiv
    let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite N
    rw [elementOrderProd_eq_prod, elementOrderProd_eq_prod]
    exact Fintype.prod_equiv e.toEquiv _ _ fun x ↦ (e.orderOf_eq x).symm
  · have : Infinite M := not_finite_iff_infinite.mp hM
    have : Infinite N := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Every finite left-cancellative monoid has positive element-order product. -/
theorem elementOrderProd_pos (M : Type*) [LeftCancelMonoid M] [Finite M] :
    0 < elementOrderProd M := by
  let _ := Fintype.ofFinite M; rw [elementOrderProd_eq_prod]
  exact Finset.prod_pos fun x _ ↦ orderOf_pos x

/-- The trivial subgroup has element-order product equal to $1$. -/
@[simp, grind =]
theorem elementOrderProd_bot (G : Type*) [Group G] :
    elementOrderProd (⊥ : Subgroup G) = 1 := by
  rw [elementOrderProd_eq_prod, Finset.univ_unique, Finset.prod_singleton,
    Subsingleton.elim (default : (⊥ : Subgroup G)) 1, orderOf_one]

/-- The arithmetic element-order mean ratio $\psi''(G) = \psi(G) / |G|^2 \in \mathbb{Q}$ of a
group $G$, equal to $0$ on all infinite groups. -/
noncomputable def elementOrderSumRatio (G : Type*) [Group G] : ℚ :=
  (Monoid.elementOrderSum G : ℚ) / (Nat.card G : ℚ) ^ 2

/-- Definitional formula for `elementOrderSumRatio`. -/
theorem elementOrderSumRatio_def (G : Type*) [Group G] :
    elementOrderSumRatio G = (Monoid.elementOrderSum G : ℚ) / (Nat.card G : ℚ) ^ 2 := by
  rfl

/-- For a `Fintype` group $G$,
`elementOrderSumRatio G = (∑ x : G, (orderOf x : ℚ)) / (Fintype.card G : ℚ) ^ 2`. -/
theorem elementOrderSumRatio_eq_div (G : Type*) [Group G] [Fintype G] :
    elementOrderSumRatio G =
      (∑ x : G, (orderOf x : ℚ)) / (Fintype.card G : ℚ) ^ 2 := by
  rw [elementOrderSumRatio_def, Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card,
    Nat.cast_sum]

/-- On any infinite group $G$, `elementOrderSumRatio G = 0`. -/
@[simp, grind =]
theorem elementOrderSumRatio_of_infinite (G : Type*) [Group G] [Infinite G] :
    elementOrderSumRatio G = 0 := by simp [elementOrderSumRatio_def]

/-- Isomorphic groups have equal arithmetic element-order mean ratios. -/
theorem elementOrderSumRatio_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    elementOrderSumRatio G = elementOrderSumRatio H := by
  rw [elementOrderSumRatio_def, elementOrderSumRatio_def,
    Monoid.elementOrderSum_congr e, Nat.card_congr e.toEquiv]

/-- Every finite group has positive arithmetic element-order mean ratio. -/
theorem elementOrderSumRatio_pos (G : Type*) [Group G] [Finite G] :
    0 < elementOrderSumRatio G :=
  div_pos (Nat.cast_pos.mpr (Monoid.elementOrderSum_pos G))
    (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2)

/-- The geometric element-order mean ratio $l(G) = \rho(G)^{1 / |G|} / |G| \in \mathbb{R}$ of a
group $G$, equal to $0$ on all infinite groups. -/
noncomputable def elementOrderProdRatio (G : Type*) [Group G] : ℝ :=
  (elementOrderProd G : ℝ) ^ ((Nat.card G : ℝ)⁻¹) / (Nat.card G : ℝ)

/-- Definitional formula for `elementOrderProdRatio`. -/
theorem elementOrderProdRatio_def (G : Type*) [Group G] :
    elementOrderProdRatio G =
      (elementOrderProd G : ℝ) ^ ((Nat.card G : ℝ)⁻¹) / (Nat.card G : ℝ) := by rfl

/-- For a `Fintype` group $G$, $\rho(G)^{1 / |G|} / |G|$ computes `elementOrderProdRatio G`
using `Fintype.card G`. -/
theorem elementOrderProdRatio_eq_div (G : Type*) [Group G] [Fintype G] :
    elementOrderProdRatio G =
      (elementOrderProd G : ℝ) ^ (1 / (Fintype.card G : ℝ)) / (Fintype.card G : ℝ) := by
  rw [elementOrderProdRatio_def, Nat.card_eq_fintype_card, one_div]

/-- On any infinite group $G$, `elementOrderProdRatio G = 0`. -/
@[simp, grind =]
theorem elementOrderProdRatio_of_infinite (G : Type*) [Group G] [Infinite G] :
    elementOrderProdRatio G = 0 := by simp [elementOrderProdRatio_def]

/-- Isomorphic groups have equal geometric element-order mean ratios. -/
theorem elementOrderProdRatio_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    elementOrderProdRatio G = elementOrderProdRatio H := by
  rw [elementOrderProdRatio_def, elementOrderProdRatio_def,
    elementOrderProd_congr e, Nat.card_congr e.toEquiv]

/-- Every finite group has positive geometric element-order mean ratio. -/
theorem elementOrderProdRatio_pos (G : Type*) [Group G] [Finite G] :
    0 < elementOrderProdRatio G :=
  div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (elementOrderProd_pos G)) _)
    (Nat.cast_pos.mpr Nat.card_pos)

end CoreDefinitions

/-! ### Basic Inequalities -/

section BasicInequalities

/-- AM-GM comparison between geometric and arithmetic element-order means:
$l(G) \le \psi''(G)$ for every group $G$ (finite or infinite). -/
theorem elementOrderProdRatio_le_elementOrderSumRatio (G : Type*) [Group G] :
    elementOrderProdRatio G ≤ (elementOrderSumRatio G : ℝ) := by
  by_cases hfin : Finite G
  · let _ := Fintype.ofFinite G
    have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_w : ∑ _x : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset G)
      (fun _ ↦ (Fintype.card G : ℝ)⁻¹) (fun x ↦ (orderOf x : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hsum_w (fun x _ ↦ Nat.cast_nonneg _)
    rw [show ∏ x : G, (orderOf x : ℝ) ^ (Fintype.card G : ℝ)⁻¹ =
        (elementOrderProd G : ℝ) ^ (Fintype.card G : ℝ)⁻¹ by
      rw [elementOrderProd_eq_prod, Nat.cast_prod,
        Real.finsetProd_rpow _ _ (fun x _ ↦ Nat.cast_nonneg _)],
      show ∑ x : G, (Fintype.card G : ℝ)⁻¹ * (orderOf x : ℝ) =
        (Monoid.elementOrderSum G : ℝ) / (Fintype.card G : ℝ) by
      rw [← Finset.mul_sum, Monoid.elementOrderSum_eq_sum, Nat.cast_sum, inv_mul_eq_div]] at hamgm
    rw [elementOrderProdRatio_def, elementOrderSumRatio_def, Nat.card_eq_fintype_card]
    push_cast
    exact (div_le_div_of_nonneg_right hamgm hn_pos.le).trans_eq (by rw [div_div, sq])
  · have : Infinite G := not_finite_iff_infinite.mp hfin; simp

/-- For every nontrivial finite group $G$, $\psi''(G) < 1$. -/
theorem elementOrderSumRatio_lt_one (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    elementOrderSumRatio G < 1 := by
  let _ := Fintype.ofFinite G
  have hlt : Monoid.elementOrderSum G < (Nat.card G) ^ 2 := by
    rw [Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card, sq]
    calc ∑ x : G, orderOf x
        < ∑ _x : G, Fintype.card G :=
          Finset.sum_lt_sum (fun x _ ↦ Nat.le_of_dvd Fintype.card_pos (orderOf_dvd_card (x := x)))
            ⟨1, Finset.mem_univ 1, by rw [orderOf_one]; exact Fintype.one_lt_card⟩
      _ = Fintype.card G * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [elementOrderSumRatio_def, div_lt_one (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2)]
  exact_mod_cast hlt

/-- For every nontrivial finite group $G$, $l(G) < 1$. -/
theorem elementOrderProdRatio_lt_one (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    elementOrderProdRatio G < 1 :=
  lt_of_le_of_lt (elementOrderProdRatio_le_elementOrderSumRatio G)
    (by exact_mod_cast elementOrderSumRatio_lt_one G)

/-- For every group $G$ (finite or infinite), $\psi''(G) \le 1$. -/
theorem elementOrderSumRatio_le_one (G : Type*) [Group G] :
    elementOrderSumRatio G ≤ 1 := by
  by_cases hfin : Finite G
  · rcases subsingleton_or_nontrivial G with hsub | hnt
    · let _ : Unique G := ⟨⟨1⟩, fun a ↦ Subsingleton.elim a 1⟩
      let _ := Fintype.ofFinite G
      have hsum : Monoid.elementOrderSum G = 1 := by
        rw [Monoid.elementOrderSum_eq_sum, Finset.univ_unique, Finset.sum_singleton,
          Subsingleton.elim (default : G) 1, orderOf_one]
      rw [elementOrderSumRatio_def, hsum, Nat.card_unique]; norm_num
    · exact (elementOrderSumRatio_lt_one G).le
  · have : Infinite G := not_finite_iff_infinite.mp hfin; simp

/-- For every group $G$ (finite or infinite), $l(G) \le 1$. -/
theorem elementOrderProdRatio_le_one (G : Type*) [Group G] :
    elementOrderProdRatio G ≤ 1 :=
  (elementOrderProdRatio_le_elementOrderSumRatio G).trans
    (by exact_mod_cast elementOrderSumRatio_le_one G)

end BasicInequalities

/-! ### Coprime Direct-Product Multiplicativity -/

section CoprimeMultiplicativity

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$,
$\rho(G \times H) = \rho(G)^{|H|} \cdot \rho(H)^{|G|}$. -/
theorem elementOrderProd_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    elementOrderProd (G × H) =
      elementOrderProd G ^ Nat.card H * elementOrderProd H ^ Nat.card G := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  rw [elementOrderProd_eq_prod, elementOrderProd_eq_prod,
    elementOrderProd_eq_prod, Fintype.prod_prod_type,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hord : ∀ (g : G) (h : H), orderOf (g, h) = orderOf g * orderOf h := fun g h ↦ by
    rw [Prod.orderOf_mk, ((hcop.coprime_dvd_left (orderOf_dvd_natCard g)).coprime_dvd_right
      (orderOf_dvd_natCard h)).lcm_eq_mul]
  simp_rw [hord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$,
$\psi''(G \times H) = \psi''(G) \cdot \psi''(H)$. -/
theorem elementOrderSumRatio_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    elementOrderSumRatio (G × H) =
      elementOrderSumRatio G * elementOrderSumRatio H := by
  simp only [elementOrderSumRatio_def, Monoid.elementOrderSum_prod_of_coprime hcop,
    Nat.card_prod]; push_cast; ring

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$,
$l(G \times H) = l(G) \cdot l(H)$. -/
theorem elementOrderProdRatio_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    elementOrderProdRatio (G × H) =
      elementOrderProdRatio G * elementOrderProdRatio H := by
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hH_pos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hρG : (0 : ℝ) ≤ elementOrderProd G := Nat.cast_nonneg _
  have hρH : (0 : ℝ) ≤ elementOrderProd H := Nat.cast_nonneg _
  rw [elementOrderProdRatio_def, elementOrderProdRatio_def,
    elementOrderProdRatio_def, elementOrderProd_prod_of_coprime hcop, Nat.card_prod]
  push_cast
  rw [Real.mul_rpow (pow_nonneg hρG _) (pow_nonneg hρH _),
    ← Real.rpow_natCast (elementOrderProd G : ℝ),
    ← Real.rpow_natCast (elementOrderProd H : ℝ),
    ← Real.rpow_mul hρG, ← Real.rpow_mul hρH,
    show (Nat.card H : ℝ) * ((Nat.card G : ℝ) * (Nat.card H : ℝ))⁻¹ = (Nat.card G : ℝ)⁻¹ by
      field_simp,
    show (Nat.card G : ℝ) * ((Nat.card G : ℝ) * (Nat.card H : ℝ))⁻¹ = (Nat.card H : ℝ)⁻¹ by
      field_simp]
  ring

/-- Internal coprime direct-product multiplicativity for $\psi''$ along normal complements. -/
theorem elementOrderSumRatio_eq_mul_of_normal_isComplement {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    elementOrderSumRatio G =
      elementOrderSumRatio A * elementOrderSumRatio B := by
  rw [← elementOrderSumRatio_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    elementOrderSumRatio_prod_of_coprime hcop]

/-- Internal coprime direct-product multiplicativity for $l$ along normal complements. -/
theorem elementOrderProdRatio_eq_mul_of_normal_isComplement {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    elementOrderProdRatio G =
      elementOrderProdRatio A * elementOrderProdRatio B := by
  rw [← elementOrderProdRatio_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    elementOrderProdRatio_prod_of_coprime hcop]

end CoprimeMultiplicativity

/-! ### Quotient Monotonicity and Cyclic Subgroup Monotonicity -/

section QuotientAndSubgroupMonotonicity

private lemma orderOf_le_card_mul_orderOf_quotient {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (x : G) :
    orderOf x ≤ Nat.card N * orderOf (QuotientGroup.mk' N x) := by
  have hmem : x ^ orderOf (QuotientGroup.mk' N x) ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (x ^ orderOf (QuotientGroup.mk' N x)) = 1
    rw [map_pow, pow_orderOf_eq_one]
  have hpow : x ^ (Nat.card N * orderOf (QuotientGroup.mk' N x)) = 1 := by
    rw [mul_comm, pow_mul]
    have hval := congrArg Subtype.val
      (pow_card_eq_one' : (⟨x ^ orderOf (QuotientGroup.mk' N x), hmem⟩ : N) ^ Nat.card N = 1)
    rwa [Subgroup.coe_pow, Subgroup.coe_one] at hval
  exact Nat.le_of_dvd (mul_pos Nat.card_pos (orderOf_pos _)) (orderOf_dvd_of_pow_eq_one hpow)

private lemma card_fiber_quotientMk' {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [DecidableEq (G ⧸ N)] (q : G ⧸ N) :
    (Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q)).card = Nat.card N := by
  classical
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  let _ := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨g⁻¹ * x, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h)) fun a _ ↦ ?_
  · have hq : QuotientGroup.mk' N x = QuotientGroup.mk' N g := (Finset.mem_filter.mp hx).2
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (g⁻¹ * x) = 1
    rw [map_mul, map_inv, hq, inv_mul_cancel]
  · refine ⟨g * (a : G), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by group)⟩
    have ha1 : QuotientGroup.mk' N (a : G) = 1 := (QuotientGroup.eq_one_iff (a : G)).mpr a.property
    rw [map_mul, ha1, mul_one]

/-- Strict quotient monotonicity for $\psi''$: for every finite group $G$ and nontrivial normal
subgroup $N \unlhd G$ ($N \ne \bot$), $\psi''(G) < \psi''(G / N)$. -/
theorem elementOrderSumRatio_lt_quotient {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hne_bot : N ≠ ⊥) :
    elementOrderSumRatio G < elementOrderSumRatio (G ⧸ N) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (G ⧸ N)
  have hN_gt1 : 1 < Nat.card N := by
    by_contra hle
    exact hne_bot ((Subgroup.eq_bot_iff_card N).mpr (le_antisymm (not_lt.mp hle) Nat.card_pos))
  have h1_lt : orderOf (1 : G) < Nat.card N * orderOf (QuotientGroup.mk' N (1 : G)) := by
    simpa [orderOf_one] using hN_gt1
  have hsum_lt : Monoid.elementOrderSum G <
      (Nat.card N) ^ 2 * Monoid.elementOrderSum (G ⧸ N) := by
    rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    calc ∑ x : G, orderOf x
        < ∑ x : G, Nat.card N * orderOf (QuotientGroup.mk' N x) :=
          Finset.sum_lt_sum (fun x _ ↦ orderOf_le_card_mul_orderOf_quotient x)
            ⟨1, Finset.mem_univ 1, h1_lt⟩
      _ = ∑ q : G ⧸ N, ∑ x ∈ Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q),
            Nat.card N * orderOf (QuotientGroup.mk' N x) :=
          (Finset.sum_fiberwise_of_maps_to (g := QuotientGroup.mk' N)
            (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ q : G ⧸ N, Nat.card N * (Nat.card N * orderOf q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, card_fiber_quotientMk' N q, smul_eq_mul]
      _ = (Nat.card N) ^ 2 * ∑ q : G ⧸ N, orderOf q := by
          simp_rw [← mul_assoc, ← sq]; rw [Finset.mul_sum]
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hN_pos : (0 : ℚ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  have hQ_pos : (0 : ℚ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  rw [elementOrderSumRatio_def, elementOrderSumRatio_def, hcard]; push_cast
  rw [mul_pow, div_lt_div_iff₀ (mul_pos (pow_pos hN_pos 2) (pow_pos hQ_pos 2)) (pow_pos hQ_pos 2)]
  have hsumQ : (Monoid.elementOrderSum G : ℚ) <
      (Nat.card N : ℚ) ^ 2 * (Monoid.elementOrderSum (G ⧸ N) : ℚ) := by exact_mod_cast hsum_lt
  nlinarith [pow_pos hQ_pos 2]

/-- Strict quotient monotonicity for $l$: for every finite group $G$ and nontrivial normal
subgroup $N \unlhd G$ ($N \ne \bot$), $l(G) < l(G / N)$. -/
theorem elementOrderProdRatio_lt_quotient {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hne_bot : N ≠ ⊥) :
    elementOrderProdRatio G < elementOrderProdRatio (G ⧸ N) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (G ⧸ N)
  have hN_gt1 : 1 < Nat.card N := by
    by_contra hle
    exact hne_bot ((Subgroup.eq_bot_iff_card N).mpr (le_antisymm (not_lt.mp hle) Nat.card_pos))
  have h1_lt : orderOf (1 : G) < Nat.card N * orderOf (QuotientGroup.mk' N (1 : G)) := by
    simpa [orderOf_one] using hN_gt1
  have hprod_lt : elementOrderProd G <
      (Nat.card N) ^ Nat.card G * (elementOrderProd (G ⧸ N)) ^ Nat.card N := by
    rw [elementOrderProd_eq_prod, elementOrderProd_eq_prod]
    have hlt_univ : ∏ x : G, orderOf x <
        ∏ x : G, (Nat.card N * orderOf (QuotientGroup.mk' N x)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun x : G ↦ orderOf x) (Finset.mem_univ (1 : G)),
        ← Finset.mul_prod_erase Finset.univ
          (fun x : G ↦ Nat.card N * orderOf (QuotientGroup.mk' N x)) (Finset.mem_univ (1 : G))]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right h1_lt (Finset.prod_pos fun x _ ↦ orderOf_pos x))
        (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun x _ ↦
          orderOf_le_card_mul_orderOf_quotient x))
    calc ∏ x : G, orderOf x
        < ∏ x : G, (Nat.card N * orderOf (QuotientGroup.mk' N x)) := hlt_univ
      _ = (Nat.card N) ^ Nat.card G * ∏ x : G, orderOf (QuotientGroup.mk' N x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card]
      _ = (Nat.card N) ^ Nat.card G *
            ∏ q : G ⧸ N, ∏ x ∈ Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q),
              orderOf (QuotientGroup.mk' N x) := by
          congr 1
          exact (Finset.prod_fiberwise_of_maps_to (g := QuotientGroup.mk' N)
            (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = (Nat.card N) ^ Nat.card G * (∏ q : G ⧸ N, orderOf q) ^ Nat.card N := by
          congr 1
          rw [Finset.prod_congr rfl fun q _ ↦ by
            rw [Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
              Finset.prod_const, card_fiber_quotientMk' N q], Finset.prod_pow]
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hN_pos : (0 : ℝ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  have hQ_pos : (0 : ℝ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Nat.card_pos
  have hρQ_nonneg : (0 : ℝ) ≤ elementOrderProd (G ⧸ N) := Nat.cast_nonneg _
  have hltR : (elementOrderProd G : ℝ) <
      (Nat.card N : ℝ) ^ Nat.card G * (elementOrderProd (G ⧸ N) : ℝ) ^ Nat.card N := by
    exact_mod_cast hprod_lt
  have hrpow : (elementOrderProd G : ℝ) ^ (Nat.card G : ℝ)⁻¹ <
      (Nat.card N : ℝ) * (elementOrderProd (G ⧸ N) : ℝ) ^ (Nat.card (G ⧸ N) : ℝ)⁻¹ := by
    refine (Real.rpow_lt_rpow (Nat.cast_nonneg _) hltR (inv_pos.mpr hG_pos)).trans_eq ?_
    rw [Real.mul_rpow (pow_nonneg hN_pos.le _) (pow_nonneg hρQ_nonneg _),
      ← Real.rpow_natCast (Nat.card N : ℝ), ← Real.rpow_natCast (elementOrderProd _ : ℝ),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hρQ_nonneg,
      mul_inv_cancel₀ hG_pos.ne', Real.rpow_one,
      show (Nat.card N : ℝ) * (Nat.card G : ℝ)⁻¹ = (Nat.card (G ⧸ N) : ℝ)⁻¹ by
        rw [hcard]; push_cast; field_simp]
  rw [elementOrderProdRatio_def, elementOrderProdRatio_def]
  exact (div_lt_div_of_pos_right hrpow hG_pos).trans_eq (by rw [hcard]; push_cast; field_simp)

private lemma exists_normal_quotient_mulEquiv_subgroup_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {K : Subgroup G} (hK : K < ⊤) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nonempty (G ⧸ N ≃* K) := by
  let _ : CommGroup G := ‹IsCyclic G›.commGroup
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic G›
  set d := Nat.card K
  have hd_dvd : d ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  have hd_lt : d < Nat.card G := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hd_dvd) fun heq ↦
    hK.ne (Subgroup.eq_top_of_card_eq K heq)
  let N : Subgroup G := Subgroup.zpowers (g ^ d)
  have hN_card : Nat.card N = Nat.card G / d := by
    rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right hd_dvd]
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ by
    have h1 : Nat.card N = 1 := by rw [hbot]; simp
    have h2 : 1 < Nat.card G / d := by
      have hmul := Nat.div_mul_cancel hd_dvd; nlinarith [Nat.card_pos (α := K)]
    omega
  have hQ_card : Nat.card (G ⧸ N) = d := by
    have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
      rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
    rw [hN_card] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos hd_lt.le Nat.card_pos)
      (hmul.trans (Nat.div_mul_cancel hd_dvd).symm)
  have hQ_cyc : IsCyclic (G ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  let e1 : Multiplicative (ZMod d) ≃* G ⧸ N := hQ_card ▸ zmodCyclicMulEquiv hQ_cyc
  exact ⟨N, inferInstance, hN_ne_bot, ⟨e1.symm.trans (zmodCyclicMulEquiv inferInstance)⟩⟩

/-- Proper cyclic subgroup monotonicity for $\psi''$: for every finite cyclic group $G$ and proper
subgroup $K < \top$, $\psi''(G) < \psi''(K)$. -/
theorem elementOrderSumRatio_lt_subgroup_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {K : Subgroup G} (hK : K < ⊤) :
    elementOrderSumRatio G < elementOrderSumRatio K := by
  by_cases hK_bot : K = ⊥
  · obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (hK_bot ▸ hK)
    have hnt : Nontrivial G := ⟨⟨x, 1, fun h ↦ hx (h ▸ Subgroup.one_mem _)⟩⟩
    have hK1 : elementOrderSumRatio K = 1 := by
      subst hK_bot
      have hcard : Nat.card (⊥ : Subgroup G) = 1 := by simp
      rw [elementOrderSumRatio_def, Monoid.elementOrderSum_bot, hcard]; norm_num
    rw [hK1]
    exact elementOrderSumRatio_lt_one G
  · obtain ⟨N, hN_norm, hN_bot, ⟨e⟩⟩ :=
      exists_normal_quotient_mulEquiv_subgroup_of_isCyclic hK
    rw [← elementOrderSumRatio_congr e]
    exact elementOrderSumRatio_lt_quotient hN_bot

/-- Proper cyclic subgroup monotonicity for $l$: for every finite cyclic group $G$ and proper
subgroup $K < \top$, $l(G) < l(K)$. -/
theorem elementOrderProdRatio_lt_subgroup_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {K : Subgroup G} (hK : K < ⊤) :
    elementOrderProdRatio G < elementOrderProdRatio K := by
  by_cases hK_bot : K = ⊥
  · obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (hK_bot ▸ hK)
    have hnt : Nontrivial G := ⟨⟨x, 1, fun h ↦ hx (h ▸ Subgroup.one_mem _)⟩⟩
    have hK1 : elementOrderProdRatio K = 1 := by
      subst hK_bot
      have hcard : Nat.card (⊥ : Subgroup G) = 1 := by simp
      rw [elementOrderProdRatio_def, elementOrderProd_bot, hcard]; norm_num
    rw [hK1]
    exact elementOrderProdRatio_lt_one G
  · obtain ⟨N, hN_norm, hN_bot, ⟨e⟩⟩ :=
      exists_normal_quotient_mulEquiv_subgroup_of_isCyclic hK
    rw [← elementOrderProdRatio_congr e]
    exact elementOrderProdRatio_lt_quotient hN_bot

end QuotientAndSubgroupMonotonicity

/-! ### Averaging Principle and Cyclic Normal Sylow Criterion -/

section AveragingAndSylow

/-- Averaging principle for $\psi''$: if $0 < \alpha < \psi''(G)$ for a finite group $G$, then
some $x \in G$ satisfies $[G : \langle x \rangle] < \alpha^{-1}$. -/
theorem exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt {G : Type*} [Group G]
    [Finite G] {α : ℝ} (hα : 0 < α) (h : α < (elementOrderSumRatio G : ℝ)) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℝ) < α⁻¹ := by
  by_contra hall; push Not at hall
  let _ := Fintype.ofFinite G
  have hord_le : ∀ x : G, (orderOf x : ℝ) ≤ α * (Nat.card G : ℝ) := fun x ↦ by
    have hlag : (orderOf x : ℝ) * ((Subgroup.zpowers x).index : ℝ) = (Nat.card G : ℝ) := by
      have hnat : orderOf x * (Subgroup.zpowers x).index = Nat.card G := by
        rw [← Nat.card_zpowers x]; exact (Subgroup.zpowers x).card_mul_index
      exact_mod_cast hnat
    have hmul : (orderOf x : ℝ) * α⁻¹ ≤ (Nat.card G : ℝ) := by
      rw [← hlag]; exact mul_le_mul_of_nonneg_left (hall x) (Nat.cast_nonneg _)
    calc (orderOf x : ℝ) = (orderOf x : ℝ) * α⁻¹ * α := by field_simp
      _ ≤ (Nat.card G : ℝ) * α := mul_le_mul_of_nonneg_right hmul hα.le
      _ = α * (Nat.card G : ℝ) := mul_comm _ _
  have hsum_le : (Monoid.elementOrderSum G : ℝ) ≤ α * (Nat.card G : ℝ) ^ 2 := by
    rw [Monoid.elementOrderSum_eq_sum, Nat.cast_sum]
    calc ∑ x : G, (orderOf x : ℝ)
        ≤ ∑ _x : G, α * (Nat.card G : ℝ) := Finset.sum_le_sum fun x _ ↦ hord_le x
      _ = α * (Nat.card G : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]; ring
  have hle : (elementOrderSumRatio G : ℝ) ≤ α := by
    rw [elementOrderSumRatio_def]; push_cast
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2)).mpr hsum_le
  linarith

/-- Averaging principle for $l$: if $0 < \alpha < l(G)$ for a finite group $G$, then some
$x \in G$ satisfies $[G : \langle x \rangle] < \alpha^{-1}$. -/
theorem exists_index_zpowers_lt_inv_of_elementOrderProdRatio_gt {G : Type*} [Group G]
    [Finite G] {α : ℝ} (hα : 0 < α) (h : α < elementOrderProdRatio G) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℝ) < α⁻¹ :=
  exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt hα
    (lt_of_lt_of_le h (elementOrderProdRatio_le_elementOrderSumRatio G))

/-- Cyclic normal Sylow criterion for $\psi''$: if $p$ is prime and $p^{-1} < \psi''(G)$ for a
finite group $G$, then $G$ has a cyclic normal Sylow $p$-subgroup. -/
theorem exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (h : (p : ℝ)⁻¹ < (elementOrderSumRatio G : ℝ)) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt
    (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)) h
  rw [inv_inv] at hx
  obtain ⟨P, -, hP_cyc, hP_norm⟩ :=
    Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt (p := p) (Nat.cast_lt.mp hx)
  exact ⟨P, hP_norm, hP_cyc⟩

/-- Cyclic normal Sylow criterion for $l$: if $p$ is prime and $p^{-1} < l(G)$ for a finite group
$G$, then $G$ has a cyclic normal Sylow $p$-subgroup. -/
theorem exists_normal_isCyclic_sylow_of_elementOrderProdRatio_gt_inv {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (h : (p : ℝ)⁻¹ < elementOrderProdRatio G) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ IsCyclic P :=
  exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv hp
    (lt_of_lt_of_le h (elementOrderProdRatio_le_elementOrderSumRatio G))

end AveragingAndSylow

/-! ### Prime-Power Cyclic and Dihedral Formulas -/

section PrimePowerAndDihedral

private lemma nat_geom_sum_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * ∑ i ∈ Finset.range n, p ^ i = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.one_le_pow k p (by omega); have h2 := Nat.one_le_pow (k + 1) p (by omega)
    zify [hp, h1, h2]; ring

private lemma nat_geom_sum_le_mul_pow {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range n, p ^ i ≤ n * p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp (Nat.le_succ k)
    calc (∑ i ∈ Finset.range k, p ^ i) + p ^ k
        ≤ k * p ^ k + p ^ k := Nat.add_le_add_right ih _
      _ ≤ k * p ^ (k + 1) + p ^ (k + 1) := Nat.add_le_add (Nat.mul_le_mul_left k hpow) hpow
      _ = (k + 1) * p ^ (k + 1) := by ring

private lemma sum_mul_totient_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k * (p ^ k).totient =
      n * p ^ n - (p ^ n - 1) / (p - 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [← nat_geom_sum_mul_sub_one hp1 n, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]
  induction n with
  | zero => simp
  | succ k ih =>
    have htot : (p ^ (k + 1)).totient = p ^ k * (p - 1) := by
      simpa using Nat.totient_prime_pow hp (Nat.succ_pos k)
    rw [Finset.sum_range_succ, ih, htot, Finset.sum_range_succ]
    have hle1 : ∑ i ∈ Finset.range k, p ^ i ≤ k * p ^ k := nat_geom_sum_le_mul_pow hp1 k
    have hle2 : (∑ i ∈ Finset.range k, p ^ i) + p ^ k ≤ (k + 1) * p ^ (k + 1) := by
      simpa [Finset.sum_range_succ] using nat_geom_sum_le_mul_pow hp1 (k + 1)
    zify [hp1, hle1, hle2]; rw [pow_succ']; ring

/-- Arithmetic mean ratio of a cyclic prime-power group:
$\psi''(C_{p^n}) = (p^{2 n + 1} + 1) / (p^{2 n + 1} + p^{2 n})$. -/
theorem elementOrderSumRatio_zmod_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    elementOrderSumRatio (Multiplicative (ZMod (p ^ n))) =
      ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) ^ (2 * n + 1) + (p : ℚ) ^ (2 * n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [elementOrderSumRatio_def, ← Nat.cyclicElementOrderSum_def,
    hp.cast_cyclicElementOrderSum_pow n, hcard]
  push_cast; rw [div_div]; congr 1; rw [← pow_mul, mul_comm n 2, pow_add, pow_one]; ring

/-- Element-order product of a cyclic prime-power group:
$\rho(C_{p^n}) = p^{n p^n - (p^n - 1) / (p - 1)}$. -/
theorem elementOrderProd_zmod_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    elementOrderProd (Multiplicative (ZMod (p ^ n))) =
      p ^ (n * p ^ n - (p ^ n - 1) / (p - 1)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [elementOrderProd_eq_prod,
    ← Finset.prod_fiberwise_of_maps_to (g := fun x : Multiplicative (ZMod (p ^ n)) ↦ orderOf x)
      (t := (p ^ n).divisors) fun x _ ↦
        Nat.mem_divisors.mpr ⟨by have h := orderOf_dvd_card (x := x); rwa [hcard] at h,
          (pow_pos hp.pos n).ne'⟩]
  have hfib : ∀ d ∈ (p ^ n).divisors,
      ∏ x ∈ Finset.univ.filter (fun x : Multiplicative (ZMod (p ^ n)) ↦ orderOf x = d),
        orderOf x = d ^ d.totient := fun d hd ↦ by
    have hd_dvd : d ∣ Fintype.card (Multiplicative (ZMod (p ^ n))) :=
      hcard.symm ▸ Nat.dvd_of_mem_divisors hd
    rw [Finset.prod_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2, Finset.prod_const,
      IsCyclic.card_orderOf_eq_totient hd_dvd]
  rw [Finset.prod_congr rfl hfib, Nat.divisors_prime_pow hp, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.prod_congr rfl (fun k _ ↦ (pow_mul p k (p ^ k).totient).symm),
    Finset.prod_pow_eq_pow_sum, sum_mul_totient_prime_pow hp n]

/-- Geometric mean ratio of a cyclic prime-power group:
$l(C_{p^n}) = p^{-(p^n - 1) / (p^n (p - 1))}$. -/
theorem elementOrderProdRatio_zmod_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) =
      (p : ℝ) ^ (-(((p ^ n - 1 : ℕ) : ℝ) / ((p : ℝ) ^ n * ((p : ℝ) - 1)))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hdvd : (p - 1) ∣ (p ^ n - 1) :=
    ⟨∑ i ∈ Finset.range n, p ^ i, (nat_geom_sum_mul_sub_one hp.one_le n).symm⟩
  have hle : (p ^ n - 1) / (p - 1) ≤ n * p ^ n := by
    rw [← nat_geom_sum_mul_sub_one hp.one_le n,
      Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]
    exact nat_geom_sum_le_mul_pow hp.one_le n
  have hdiv_cast : (((p ^ n - 1) / (p - 1) : ℕ) : ℝ) = ((p ^ n - 1 : ℕ) : ℝ) / ((p : ℝ) - 1) := by
    rw [Nat.cast_div hdvd (by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'),
      Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [elementOrderProdRatio_def, elementOrderProd_zmod_pow hp n, hcard,
    Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le,
    show (p : ℝ) ^ (((n * p ^ n - (p ^ n - 1) / (p - 1) : ℕ) : ℝ) * ((p : ℝ) ^ n)⁻¹) /
        (p : ℝ) ^ n =
      (p : ℝ) ^ (((n * p ^ n - (p ^ n - 1) / (p - 1) : ℕ) : ℝ) * ((p : ℝ) ^ n)⁻¹ - (n : ℝ)) by
      rw [Real.rpow_sub hp_pos, Real.rpow_natCast]]
  congr 1; rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, hdiv_cast]; field_simp; ring

/-- Exact element-order product for every dihedral group $D_m$ ($m \in \mathbb{N}$):
$\rho(D_m) = 2^m \cdot \rho(C_m)$ (including $m = 0$, where both sides vanish). -/
theorem elementOrderProd_dihedralGroup (m : ℕ) :
    elementOrderProd (DihedralGroup m) =
      2 ^ m * elementOrderProd (Multiplicative (ZMod m)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    let e : DihedralGroup m ≃ Multiplicative (ZMod m) ⊕ ZMod m :=
      { toFun | .r i => .inl (Multiplicative.ofAdd i) | .sr i => .inr i
        invFun | .inl x => .r (Multiplicative.toAdd x) | .inr i => .sr i
        left_inv := by rintro (i | i) <;> rfl
        right_inv := by rintro (x | i) <;> rfl }
    let rHom : Multiplicative (ZMod m) →* DihedralGroup m :=
      ⟨⟨fun x ↦ DihedralGroup.r (Multiplicative.toAdd x), rfl⟩,
        fun _ _ ↦ by simp [DihedralGroup.r_mul_r]⟩
    have hrInj : Function.Injective rHom := fun _ _ h ↦
      Multiplicative.toAdd.injective (DihedralGroup.r.inj h)
    rw [elementOrderProd_eq_prod,
      Fintype.prod_equiv e _ (fun z ↦ orderOf (e.symm z)) (fun g ↦ by rw [e.symm_apply_apply]),
      Fintype.prod_sum_type, elementOrderProd_eq_prod, mul_comm]
    congr 1
    · simp [e, DihedralGroup.orderOf_sr]
    · exact Finset.prod_congr rfl fun x _ ↦ orderOf_injective rHom hrInj x

/-- Exact element-order product for every generalized quaternion group $Q_m$ ($m \in \mathbb{N}$):
$\rho(Q_m) = 4^{2 m} \cdot \rho(C_{2 m})$ (including $m = 0$, where both sides vanish). -/
theorem elementOrderProd_quaternionGroup (m : ℕ) :
    elementOrderProd (QuaternionGroup m) =
      4 ^ (2 * m) * elementOrderProd (Multiplicative (ZMod (2 * m))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : Infinite (QuaternionGroup 0) := Infinite.of_injective
      (fun z : ZMod 0 ↦ QuaternionGroup.a (n := 0) z) (fun _ _ h ↦ QuaternionGroup.a.inj h)
    simp
  · have : NeZero m := ⟨hm⟩
    let e : QuaternionGroup m ≃ Multiplicative (ZMod (2 * m)) ⊕ ZMod (2 * m) :=
      { toFun | .a i => .inl (Multiplicative.ofAdd i) | .xa i => .inr i
        invFun | .inl x => .a (Multiplicative.toAdd x) | .inr i => .xa i
        left_inv := by rintro (i | i) <;> rfl
        right_inv := by rintro (x | i) <;> rfl }
    let aHom : Multiplicative (ZMod (2 * m)) →* QuaternionGroup m :=
      ⟨⟨fun x ↦ QuaternionGroup.a (Multiplicative.toAdd x), rfl⟩,
        fun _ _ ↦ by simp [QuaternionGroup.a_mul_a]⟩
    have haInj : Function.Injective aHom := fun _ _ h ↦
      Multiplicative.toAdd.injective (QuaternionGroup.a.inj h)
    rw [elementOrderProd_eq_prod,
      Fintype.prod_equiv e _ (fun z ↦ orderOf (e.symm z)) (fun g ↦ by rw [e.symm_apply_apply]),
      Fintype.prod_sum_type, elementOrderProd_eq_prod, mul_comm]
    congr 1
    · simp only [e, Equiv.coe_fn_symm_mk, QuaternionGroup.orderOf_xa, Finset.prod_const,
        Finset.card_univ, ZMod.card]
    · exact Finset.prod_congr rfl fun x _ ↦ orderOf_injective aHom haInj x

/-- Arithmetic mean ratio of $D_{2 p}$ for prime $p$:
$\psi''(D_{2 p}) = (p^2 + p + 1) / (4 p^2)$. -/
theorem elementOrderSumRatio_dihedral {p : ℕ} (hp : p.Prime) :
    elementOrderSumRatio (DihedralGroup p) =
      ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcyc : (Nat.cyclicElementOrderSum p : ℚ) = (p : ℚ) ^ 2 - (p : ℚ) + 1 := by
    have h1 := hp.cast_cyclicElementOrderSum_pow 1
    rw [pow_one] at h1
    rw [h1, div_eq_iff (by positivity : ((p : ℚ) + 1) ≠ 0)]; ring
  rw [elementOrderSumRatio_def, DihedralGroup.elementOrderSum p, DihedralGroup.nat_card]
  push_cast; rw [hcyc]; ring

/-- Element-order product of $D_{2 p}$ for prime $p$: $\rho(D_{2 p}) = 2^p p^{p - 1}$. -/
theorem elementOrderProd_dihedral {p : ℕ} (hp : p.Prime) :
    elementOrderProd (DihedralGroup p) = 2 ^ p * p ^ (p - 1) := by
  have hcyc : elementOrderProd (Multiplicative (ZMod p)) = p ^ (p - 1) := by
    have h1 := elementOrderProd_zmod_pow hp 1
    rw [pow_one] at h1
    simpa [Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)] using h1
  rw [elementOrderProd_dihedralGroup p, hcyc]

/-- Geometric mean ratio of $D_{2 p}$ for prime $p$:
$l(D_{2 p}) = 2^{-1 / 2} p^{-(p + 1) / (2 p)}$. -/
theorem elementOrderProdRatio_dihedral {p : ℕ} (hp : p.Prime) :
    elementOrderProdRatio (DihedralGroup p) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [elementOrderProdRatio_def, elementOrderProd_dihedral hp, DihedralGroup.nat_card]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (p : ℝ),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_mul hp_pos.le,
    mul_div_mul_comm]
  have h2 : (2 : ℝ) ^ ((p : ℝ) * (2 * (p : ℝ))⁻¹) / 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (2 : ℝ) ^ ((p : ℝ) * (2 * (p : ℝ))⁻¹) / 2 =
        (2 : ℝ) ^ ((p : ℝ) * (2 * (p : ℝ))⁻¹ - 1) by
      rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2), Real.rpow_one]]
    congr 1; field_simp; ring
  have hp_term : (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) * (2 * (p : ℝ))⁻¹) / (p : ℝ) =
      (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) := by
    rw [show (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) * (2 * (p : ℝ))⁻¹) / (p : ℝ) =
        (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) * (2 * (p : ℝ))⁻¹ - 1) by
      rw [Real.rpow_sub hp_pos, Real.rpow_one], Nat.cast_sub hp.one_le, Nat.cast_one]
    congr 1; field_simp; ring
  rw [h2, hp_term]

/-- Sharp bounds on $l(C_{p^n})$ for prime $p$ and $n \ge 1$, together with the separation of
$l(D_{2 p})$ and $l(C_{p^n})$ around $p^{-(p + 1) / (2 p)}$ for odd primes $p > 2$. -/
theorem elementOrderProdRatio_zmod_pow_bounds {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) <
        elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) ∧
      elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) ≤
        (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) ∧
    (2 < p →
      (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) <
        elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) ∧
      elementOrderProdRatio (DihedralGroup p) <
        (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ))))) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hpn_sub : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow n p hp.pos), Nat.cast_pow, Nat.cast_one]
  have hlo : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) <
      elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) := by
    rw [elementOrderProdRatio_zmod_pow hp n]
    refine Real.rpow_lt_rpow_of_exponent_lt hp_gt1 ?_
    rw [hpn_sub, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (mul_pos hpn_pos hp1_pos) hp1_pos]
    nlinarith
  have hhi : elementOrderProdRatio (Multiplicative (ZMod (p ^ n))) ≤
      (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
    rw [elementOrderProdRatio_zmod_pow hp n]
    refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
    rw [hpn_sub, neg_div, neg_le_neg_iff, div_le_div_iff₀ hp_pos (mul_pos hpn_pos hp1_pos)]
    have hple : (p : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow (by omega) p
    nlinarith
  refine ⟨⟨hlo, hhi⟩, fun hp2 ↦ ⟨?_, ?_⟩⟩
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    refine (Real.rpow_lt_rpow_of_exponent_lt hp_gt1 ?_).trans hlo
    rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ hp1_pos (by positivity)]; nlinarith
  · rw [elementOrderProdRatio_dihedral hp]
    have h2lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
    have hpos : 0 < (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) := Real.rpow_pos_of_pos hp_pos _
    nlinarith

/-- For every odd prime $p \ge 3$, $p^{-1} < l(D_{2 p})$. -/
theorem inv_lt_elementOrderProdRatio_dihedral {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℝ)⁻¹ < elementOrderProdRatio (DihedralGroup p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2lt : 2 ^ p < p ^ (p - 1) := by
    rcases eq_or_lt_of_le hp3 with rfl | hp4
    · norm_num
    · calc 2 ^ p = 4 * 2 ^ (p - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, show 2 + (p - 2) = p by omega]
        _ ≤ p * 2 ^ (p - 2) := Nat.mul_le_mul_right _ (by omega)
        _ < p * p ^ (p - 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) hp.pos
        _ = p ^ (p - 1) := by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have h2p_lt : (2 : ℝ) ^ (2 * p) < (elementOrderProd (DihedralGroup p) : ℝ) := by
    rw [elementOrderProd_dihedral hp]
    have hnat : 2 ^ (2 * p) < 2 ^ p * p ^ (p - 1) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_left h2lt (pow_pos two_pos p)
    exact_mod_cast hnat
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hroot : (2 : ℝ) <
      (elementOrderProd (DihedralGroup p) : ℝ) ^ ((2 * (p : ℝ))⁻¹) := by
    refine Eq.trans_lt ?_ (Real.rpow_lt_rpow (by positivity) h2p_lt (inv_pos.mpr h2p_pos))
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    push_cast; rw [mul_inv_cancel₀ h2p_pos.ne', Real.rpow_one]
  rw [elementOrderProdRatio_def, DihedralGroup.nat_card]; push_cast
  calc (p : ℝ)⁻¹ = (2 : ℝ) / (2 * (p : ℝ)) := by field_simp
    _ < (elementOrderProd (DihedralGroup p) : ℝ) ^ ((2 * (p : ℝ))⁻¹) / (2 * (p : ℝ)) :=
        div_lt_div_of_pos_right hroot h2p_pos

/-- For every odd prime $p \ge 3$, $p^{-1} < \psi''(D_{2 p})$. -/
theorem inv_lt_elementOrderSumRatio_dihedral {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℚ)⁻¹ < elementOrderSumRatio (DihedralGroup p) := by
  rw [elementOrderSumRatio_dihedral hp, ← one_div,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by positivity)]
  have hp3Q : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  nlinarith

/-- Arithmetic mean ratio of any finite cyclic $p$-group $P$ of order $p^n$:
$\psi''(P) = (p^{2 n + 1} + 1) / (p^{2 n + 1} + p^{2 n})$. -/
theorem elementOrderSumRatio_of_card_prime_pow {P : Type*} [Group P]
    [IsCyclic P] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card P = p ^ n) :
    elementOrderSumRatio P =
      ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) ^ (2 * n + 1) + (p : ℚ) ^ (2 * n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let e : Multiplicative (ZMod (p ^ n)) ≃* P := hcard ▸ zmodCyclicMulEquiv ‹IsCyclic P›
  rw [← elementOrderSumRatio_congr e]
  exact elementOrderSumRatio_zmod_pow hp n

/-- Geometric mean ratio of any finite cyclic $p$-group $P$ of order $p^n$:
$l(P) = p^{-(p^n - 1) / (p^n (p - 1))}$. -/
theorem elementOrderProdRatio_of_card_prime_pow {P : Type*} [Group P]
    [IsCyclic P] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card P = p ^ n) :
    elementOrderProdRatio P =
      (p : ℝ) ^ (-(((p ^ n - 1 : ℕ) : ℝ) / ((p : ℝ) ^ n * ((p : ℝ) - 1)))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let e : Multiplicative (ZMod (p ^ n)) ≃* P := hcard ▸ zmodCyclicMulEquiv ‹IsCyclic P›
  rw [← elementOrderProdRatio_congr e]
  exact elementOrderProdRatio_zmod_pow hp n

/-- Sharp bounds on $l(P)$ for any nontrivial finite cyclic $p$-group $P$ of order $p^n$
($n \ge 1$), together with the separation of $l(D_{2 p})$ and $l(P)$ around $p^{-(p + 1) / (2 p)}$
for odd primes $p > 2$. -/
theorem elementOrderProdRatio_prime_pow_bounds {P : Type*} [Group P]
    [IsCyclic P] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card P = p ^ n) (hn : 1 ≤ n) :
    ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) < elementOrderProdRatio P ∧
      elementOrderProdRatio P ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) ∧
    (2 < p →
      (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) < elementOrderProdRatio P ∧
      elementOrderProdRatio (DihedralGroup p) <
        (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ))))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let e : Multiplicative (ZMod (p ^ n)) ≃* P := hcard ▸ zmodCyclicMulEquiv ‹IsCyclic P›
  simpa only [← elementOrderProdRatio_congr e] using
    elementOrderProdRatio_zmod_pow_bounds hp hn

end PrimePowerAndDihedral

/-! ### Small Benchmark Groups and $l(S_3 \times C_3) = l(D_{18})$ -/

section BenchmarkGroups

private lemma multiset_mem_of_sum_le_five {m : Multiset ℕ} (hsum : m.sum ≤ 5)
    (hge : ∀ a ∈ m, 2 ≤ a) :
    m = 0 ∨ m = {2} ∨ m = {3} ∨ m = {4} ∨ m = {5} ∨ m = {2, 2} ∨ m = {2, 3} := by
  induction m using Quotient.inductionOn with
  | h l =>
    match l with
    | [] => exact Or.inl rfl
    | [a] =>
      have ha2 : 2 ≤ a := hge a (by simp); have ha5 : a ≤ 5 := by simpa using hsum
      rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl <;> simp
    | [a, b] =>
      have ha2 : 2 ≤ a := hge a (by simp); have hb2 : 2 ≤ b := hge b (by simp)
      have hab : a + b ≤ 5 := by simpa using hsum
      rcases (by omega : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Multiset.pair_comm 3 2))))))
    | a :: b :: c :: t =>
      have ha2 : 2 ≤ a := hge a (by simp); have hb2 : 2 ≤ b := hge b (by simp)
      have hc2 : 2 ≤ c := hge c (by simp)
      have h1 : a + (b + (c + t.sum)) ≤ 5 := by simpa using hsum
      omega

private lemma perm_fin_three_cycleType_mem (σ : Equiv.Perm (Fin 3)) :
    σ.cycleType ∈ ({0, {2}, {3}} : Finset (Multiset ℕ)) := by
  have hsum : σ.cycleType.sum ≤ 3 := by simpa using σ.sum_cycleType_le
  rcases multiset_mem_of_sum_le_five (hsum.trans (by decide))
    (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
    rw [h] at hsum ⊢ <;> first | (simp; done) | norm_num at hsum

private lemma perm_fin_four_cycleType_mem (σ : Equiv.Perm (Fin 4)) :
    σ.cycleType ∈ ({0, {2}, {2, 2}, {3}, {4}} : Finset (Multiset ℕ)) := by
  have hsum : σ.cycleType.sum ≤ 4 := by simpa using σ.sum_cycleType_le
  rcases multiset_mem_of_sum_le_five (hsum.trans (by decide))
    (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
    rw [h] at hsum ⊢ <;> first | (simp; done) | norm_num at hsum

private lemma perm_fin_five_cycleType_mem (σ : Equiv.Perm (Fin 5)) :
    σ.cycleType ∈ ({0, {2}, {2, 2}, {3}, {2, 3}, {4}, {5}} : Finset (Multiset ℕ)) := by
  have hsum : σ.cycleType.sum ≤ 5 := by simpa using σ.sum_cycleType_le
  rcases multiset_mem_of_sum_le_five hsum
    (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
    rw [h] <;> simp

private lemma elementOrderSum_perm_eq_sum_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Multiset ℕ)) (hmem : ∀ σ : Equiv.Perm α, σ.cycleType ∈ S) :
    Monoid.elementOrderSum (Equiv.Perm α) =
      ∑ m ∈ S, (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card * m.lcm := by
  classical
  rw [Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S) fun σ _ ↦ hmem σ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun σ hσ ↦ by
    rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.sum_const, smul_eq_mul]

private lemma elementOrderProd_perm_eq_prod_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Multiset ℕ)) (hmem : ∀ σ : Equiv.Perm α, σ.cycleType ∈ S) :
    elementOrderProd (Equiv.Perm α) =
      ∏ m ∈ S, m.lcm ^ (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card := by
  classical
  rw [elementOrderProd_eq_prod,
    ← Finset.prod_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S) fun σ _ ↦ hmem σ]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_congr rfl fun σ hσ ↦ by
    rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.prod_const]

private lemma elementOrderProd_alternatingGroup_eq_prod_cycleType {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset (Multiset ℕ))
    (hmem : ∀ σ : Equiv.Perm α, σ ∈ alternatingGroup α → σ.cycleType ∈ S)
    (heven : ∀ m ∈ S, Even (m.sum + m.card)) :
    elementOrderProd (alternatingGroup α) =
      ∏ m ∈ S, m.lcm ^ (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card := by
  classical
  rw [elementOrderProd_eq_prod]
  have hsub : ∏ g : alternatingGroup α, orderOf g =
      ∏ σ ∈ Finset.univ.filter (· ∈ alternatingGroup α), orderOf σ := by
    calc ∏ g : alternatingGroup α, orderOf g
        = ∏ g : alternatingGroup α, orderOf (g : Equiv.Perm α) :=
          Finset.prod_congr rfl fun g _ ↦ (Subgroup.orderOf_coe g).symm
      _ = ∏ σ ∈ Finset.univ.filter (· ∈ alternatingGroup α), orderOf σ :=
          (Finset.prod_subtype (Finset.univ.filter (· ∈ alternatingGroup α))
            (p := (· ∈ alternatingGroup α)) (fun _ ↦ by simp) (fun σ ↦ orderOf σ)).symm
  rw [hsub, ← Finset.prod_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S)
    fun σ hσ ↦ hmem σ (Finset.mem_filter.mp hσ).2]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hfilt : (Finset.univ.filter (· ∈ alternatingGroup α)).filter (fun σ ↦ σ.cycleType = m) =
      Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hct; rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hct]
    exact (heven m hm).neg_one_pow
  rw [hfilt, Finset.prod_congr rfl fun σ hσ ↦ by
    rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.prod_const]

private lemma prod_ratio_two_three {G : Type*} [Group G] {a b e2 e3 n : ℕ}
    (hcard : Nat.card G = n) (hprod : elementOrderProd G = 2 ^ a * 3 ^ b)
    (hn : (n : ℝ) = (2 : ℝ) ^ (e2 : ℝ) * (3 : ℝ) ^ (e3 : ℝ)) :
    elementOrderProdRatio G =
      (2 : ℝ) ^ ((a : ℝ) / (n : ℝ) - (e2 : ℝ)) *
        (3 : ℝ) ^ ((b : ℝ) / (n : ℝ) - (e3 : ℝ)) := by
  rw [elementOrderProdRatio_def, hprod, hcard]; push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (3 : ℝ),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
    hn, mul_div_mul_comm, ← Real.rpow_sub (by positivity : (0 : ℝ) < 2),
    ← Real.rpow_sub (by positivity : (0 : ℝ) < 3), div_eq_mul_inv, div_eq_mul_inv]

private lemma prod_ratio_two_three_five {G : Type*} [Group G] {a b c e2 e3 e5 n : ℕ}
    (hcard : Nat.card G = n) (hprod : elementOrderProd G = 2 ^ a * 3 ^ b * 5 ^ c)
    (hn : (n : ℝ) = (2 : ℝ) ^ (e2 : ℝ) * (3 : ℝ) ^ (e3 : ℝ) * (5 : ℝ) ^ (e5 : ℝ)) :
    elementOrderProdRatio G =
      (2 : ℝ) ^ ((a : ℝ) / (n : ℝ) - (e2 : ℝ)) *
        (3 : ℝ) ^ ((b : ℝ) / (n : ℝ) - (e3 : ℝ)) *
        (5 : ℝ) ^ ((c : ℝ) / (n : ℝ) - (e5 : ℝ)) := by
  rw [elementOrderProdRatio_def, hprod, hcard]; push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_natCast (5 : ℝ),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 5), hn, mul_div_mul_comm, mul_div_mul_comm,
    ← Real.rpow_sub (by positivity : (0 : ℝ) < 2), ← Real.rpow_sub (by positivity : (0 : ℝ) < 3),
    ← Real.rpow_sub (by positivity : (0 : ℝ) < 5), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]

private lemma cycle_pow_term {α : Type*} [Fintype α] [DecidableEq α]
    (m : Multiset ℕ) (k d : ℕ) (hd : m.lcm = d)
    (hk : (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card = k) :
    m.lcm ^ (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card = d ^ k := by
  rw [hd, hk]

private lemma nat_card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma nat_card_alt_fin {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact element-order product of $C_2 \times C_2$: $\rho(C_2 \times C_2) = 8$. -/
theorem elementOrderProd_zmod_two_prod :
    elementOrderProd (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 8 := by
  rw [elementOrderProd_eq_prod]
  have hord : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      orderOf x = if x = 1 then 1 else 2 := fun x ↦ by
    split_ifs with hx
    · rw [hx, orderOf_one]
    · refine orderOf_eq_prime ?_ hx
      rcases x with ⟨a, b⟩; rw [sq]; ext
      · simp only [Prod.fst_mul, Prod.fst_one, toAdd_mul, toAdd_one]; fin_cases a <;> decide
      · simp only [Prod.snd_mul, Prod.snd_one, toAdd_mul, toAdd_one]; fin_cases b <;> decide
  simp_rw [hord]; decide

/-- Arithmetic mean ratio of $C_2 \times C_2$: $\psi''(C_2 \times C_2) = 7 / 16$. -/
theorem elementOrderSumRatio_zmod_two_prod :
    elementOrderSumRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 / 16 := by
  have h4 : Nat.cyclicElementOrderSum 4 = 11 := by
    simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hnorm := Group.normalizedElementOrderSum_kleinFour
  rw [Group.normalizedElementOrderSum_def, hcard, h4] at hnorm
  rw [elementOrderSumRatio_def, hcard]; linarith

/-- Geometric mean ratio of $C_2 \times C_2$: $l(C_2 \times C_2) = 2^{-5 / 4}$. -/
theorem elementOrderProdRatio_zmod_two_prod :
    elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) =
      (2 : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [elementOrderProdRatio_def, elementOrderProd_zmod_two_prod, hcard]; push_cast
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
  congr 1; norm_num

/-- Exact element-order product of $Q_8$: $\rho(Q_8) = 2^{13}$. -/
theorem elementOrderProd_quaternionGroup_two :
    elementOrderProd (QuaternionGroup 2) = 2 ^ 13 := by
  have h4 : elementOrderProd (Multiplicative (ZMod 4)) = 2 ^ 5 := by
    simpa using elementOrderProd_zmod_pow Nat.prime_two 2
  rw [elementOrderProd_quaternionGroup 2, show 2 * 2 = 4 from rfl, h4]; norm_num

/-- Arithmetic mean ratio of $Q_8$: $\psi''(Q_8) = 27 / 64$. -/
theorem elementOrderSumRatio_quaternionGroup_two :
    elementOrderSumRatio (QuaternionGroup 2) = 27 / 64 := by
  rw [elementOrderSumRatio_def, Group.elementOrderSum_quaternionGroup_two,
    Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num

/-- Geometric mean ratio of $Q_8$: $l(Q_8) = 2^{-11 / 8}$. -/
theorem elementOrderProdRatio_quaternionGroup_two :
    elementOrderProdRatio (QuaternionGroup 2) = (2 : ℝ) ^ (-(11 / 8 : ℝ)) := by
  rw [elementOrderProdRatio_def, elementOrderProd_quaternionGroup_two,
    Nat.card_eq_fintype_card, QuaternionGroup.card, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
    show ((4 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
  congr 1; norm_num

/-- Exact element-order product of $S_3$: $\rho(S_3) = 72$. -/
theorem elementOrderProd_perm_fin_three :
    elementOrderProd (Equiv.Perm (Fin 3)) = 72 := by
  rw [elementOrderProd_perm_eq_prod_cycleType {0, {2}, {3}} perm_fin_three_cycleType_mem]
  simp only [Equiv.Perm.card_of_cycleType]; decide

/-- Arithmetic mean ratio of $S_3$: $\psi''(S_3) = 13 / 36$. -/
theorem elementOrderSumRatio_perm_fin_three :
    elementOrderSumRatio (Equiv.Perm (Fin 3)) = 13 / 36 := by
  rw [elementOrderSumRatio_def, Group.elementOrderSum_perm_fin_three, nat_card_perm_fin 3]
  norm_num

/-- Geometric mean ratio of $S_3$: $l(S_3) = 2^{-1 / 2} \cdot 3^{-2 / 3}$. -/
theorem elementOrderProdRatio_perm_fin_three :
    elementOrderProdRatio (Equiv.Perm (Fin 3)) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hprod : elementOrderProd (Equiv.Perm (Fin 3)) = 2 ^ 3 * 3 ^ 2 :=
    elementOrderProd_perm_fin_three
  rw [prod_ratio_two_three (nat_card_perm_fin 3) hprod (e2 := 1) (e3 := 1)
    (by norm_num [Nat.factorial])]
  congr 1 <;> congr 1 <;> norm_num [Nat.factorial]

/-- Exact element-order product of $A_4$: $\rho(A_4) = 2^3 \cdot 3^8$. -/
theorem elementOrderProd_alternatingGroup_fin_four :
    elementOrderProd (alternatingGroup (Fin 4)) = 2 ^ 3 * 3 ^ 8 := by
  let S : Finset (Multiset ℕ) := {0, {2, 2}, {3}}
  have hmem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ alternatingGroup (Fin 4) → σ.cycleType ∈ S :=
    fun σ hσ ↦ by
      have hsign : (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) = 1 := by
        rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp hσ]
      have hct := perm_fin_four_cycleType_mem σ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hct
      rcases hct with h | h | h | h | h <;> rw [h] at hsign ⊢ <;>
        first | (simp [S]; done) | exact absurd hsign (by decide)
  have heven : ∀ m ∈ S, Even (m.sum + m.card) := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  rw [elementOrderProd_alternatingGroup_eq_prod_cycleType S hmem heven]
  simp only [S, Equiv.Perm.card_of_cycleType]; decide

/-- Arithmetic mean ratio of $A_4$: $\psi''(A_4) = 31 / 144$. -/
theorem elementOrderSumRatio_alternatingGroup_fin_four :
    elementOrderSumRatio (alternatingGroup (Fin 4)) = 31 / 144 := by
  rw [elementOrderSumRatio_def, Group.elementOrderSum_alternatingGroup_fin_four,
    nat_card_alt_fin (by decide)]; norm_num [Nat.factorial]

/-- Geometric mean ratio of $A_4$: $l(A_4) = 2^{-7 / 4} \cdot 3^{-1 / 3}$. -/
theorem elementOrderProdRatio_alternatingGroup_fin_four :
    elementOrderProdRatio (alternatingGroup (Fin 4)) =
      (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rw [prod_ratio_two_three (nat_card_alt_fin (by decide))
    elementOrderProd_alternatingGroup_fin_four (e2 := 2) (e3 := 1)
    (by norm_num [Nat.factorial])]
  congr 1 <;> congr 1 <;> norm_num [Nat.factorial]

/-- Exact element-order product of $A_5$: $\rho(A_5) = 2^{15} \cdot 3^{20} \cdot 5^{24}$. -/
theorem elementOrderProd_alternatingGroup_fin_five :
    elementOrderProd (alternatingGroup (Fin 5)) = 2 ^ 15 * 3 ^ 20 * 5 ^ 24 := by
  let S : Finset (Multiset ℕ) := {0, {2, 2}, {3}, {5}}
  have hmem : ∀ σ : Equiv.Perm (Fin 5), σ ∈ alternatingGroup (Fin 5) → σ.cycleType ∈ S :=
    fun σ hσ ↦ by
      have hsign : (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) = 1 := by
        rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp hσ]
      have hct := perm_fin_five_cycleType_mem σ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hct
      rcases hct with h | h | h | h | h | h | h <;> rw [h] at hsign ⊢ <;>
        first | (simp [S]; done) | exact absurd hsign (by decide)
  have heven : ∀ m ∈ S, Even (m.sum + m.card) := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  rw [elementOrderProd_alternatingGroup_eq_prod_cycleType S hmem heven]
  change ∏ m ∈ ({0, {2, 2}, {3}, {5}} : Finset (Multiset ℕ)), _ = _
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    cycle_pow_term 0 1 1 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2, 2} 15 2 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {3} 20 3 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {5} 24 5 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide)]
  ring

/-- Arithmetic mean ratio of $A_5$: $\psi''(A_5) = 211 / 3600$. -/
theorem elementOrderSumRatio_alternatingGroup_fin_five :
    elementOrderSumRatio (alternatingGroup (Fin 5)) = 211 / 3600 := by
  rw [elementOrderSumRatio_def, Group.elementOrderSum_alternatingGroup_fin_five,
    nat_card_alt_fin (by decide)]; norm_num [Nat.factorial]

/-- Geometric mean ratio of $A_5$: $l(A_5) = 2^{-7 / 4} \cdot 3^{-2 / 3} \cdot 5^{-3 / 5}$. -/
theorem elementOrderProdRatio_alternatingGroup_fin_five :
    elementOrderProdRatio (alternatingGroup (Fin 5)) =
      (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(3 / 5 : ℝ)) := by
  rw [prod_ratio_two_three_five (nat_card_alt_fin (by decide))
    elementOrderProd_alternatingGroup_fin_five (e2 := 2) (e3 := 1) (e5 := 1)
    (by norm_num [Nat.factorial])]
  congr 1; · congr 1 <;> congr 1 <;> norm_num [Nat.factorial]
  · congr 1; norm_num [Nat.factorial]

/-- Exact element-order sum of $S_4$: $\psi(S_4) = 67$. -/
theorem elementOrderSum_perm_fin_four :
    Monoid.elementOrderSum (Equiv.Perm (Fin 4)) = 67 := by
  rw [elementOrderSum_perm_eq_sum_cycleType _ perm_fin_four_cycleType_mem]
  simp only [Equiv.Perm.card_of_cycleType]; decide

/-- Exact element-order product of $S_4$: $\rho(S_4) = 2^{21} \cdot 3^8$. -/
theorem elementOrderProd_perm_fin_four :
    elementOrderProd (Equiv.Perm (Fin 4)) = 2 ^ 21 * 3 ^ 8 := by
  rw [elementOrderProd_perm_eq_prod_cycleType _ perm_fin_four_cycleType_mem,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    cycle_pow_term 0 1 1 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2} 6 2 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2, 2} 3 2 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {3} 8 3 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {4} 6 (2 ^ 2) (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide)]
  ring

/-- Arithmetic mean ratio of $S_4$: $\psi''(S_4) = 67 / 576$. -/
theorem elementOrderSumRatio_perm_fin_four :
    elementOrderSumRatio (Equiv.Perm (Fin 4)) = 67 / 576 := by
  rw [elementOrderSumRatio_def, elementOrderSum_perm_fin_four, nat_card_perm_fin 4]
  norm_num [Nat.factorial]

/-- Geometric mean ratio of $S_4$: $l(S_4) = 2^{-17 / 8} \cdot 3^{-2 / 3}$. -/
theorem elementOrderProdRatio_perm_fin_four :
    elementOrderProdRatio (Equiv.Perm (Fin 4)) =
      (2 : ℝ) ^ (-(17 / 8 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  rw [prod_ratio_two_three (nat_card_perm_fin 4) elementOrderProd_perm_fin_four
    (e2 := 3) (e3 := 1) (by norm_num [Nat.factorial])]
  congr 1 <;> congr 1 <;> norm_num [Nat.factorial]

/-- Exact element-order sum of $S_5$: $\psi(S_5) = 471$. -/
theorem elementOrderSum_perm_fin_five :
    Monoid.elementOrderSum (Equiv.Perm (Fin 5)) = 471 := by
  rw [elementOrderSum_perm_eq_sum_cycleType _ perm_fin_five_cycleType_mem]
  simp only [Equiv.Perm.card_of_cycleType]; decide

/-- Exact element-order product of $S_5$: $\rho(S_5) = 2^{105} \cdot 3^{40} \cdot 5^{24}$. -/
theorem elementOrderProd_perm_fin_five :
    elementOrderProd (Equiv.Perm (Fin 5)) = 2 ^ 105 * 3 ^ 40 * 5 ^ 24 := by
  rw [elementOrderProd_perm_eq_prod_cycleType _ perm_fin_five_cycleType_mem,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    cycle_pow_term 0 1 1 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2} 10 2 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2, 2} 15 2 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {3} 20 3 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {2, 3} 20 (2 * 3) (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {4} 30 (2 ^ 2) (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide),
    cycle_pow_term {5} 24 5 (by decide) (by rw [Equiv.Perm.card_of_cycleType]; decide)]
  ring

/-- Arithmetic mean ratio of $S_5$: $\psi''(S_5) = 157 / 4800$. -/
theorem elementOrderSumRatio_perm_fin_five :
    elementOrderSumRatio (Equiv.Perm (Fin 5)) = 157 / 4800 := by
  rw [elementOrderSumRatio_def, elementOrderSum_perm_fin_five, nat_card_perm_fin 5]
  norm_num [Nat.factorial]

/-- Geometric mean ratio of $S_5$: $l(S_5) = 2^{-17 / 8} \cdot 3^{-2 / 3} \cdot 5^{-4 / 5}$. -/
theorem elementOrderProdRatio_perm_fin_five :
    elementOrderProdRatio (Equiv.Perm (Fin 5)) =
      (2 : ℝ) ^ (-(17 / 8 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(4 / 5 : ℝ)) := by
  rw [prod_ratio_two_three_five (nat_card_perm_fin 5) elementOrderProd_perm_fin_five
    (e2 := 3) (e3 := 1) (e5 := 1) (by norm_num [Nat.factorial])]
  congr 1; · congr 1 <;> congr 1 <;> norm_num [Nat.factorial]
  · congr 1; norm_num [Nat.factorial]

/-- Non-isomorphic order-$18$ coincidence: $l(S_3 \times C_3) = l(D_{18})$. -/
theorem elementOrderProdRatio_perm_fin_three_prod_zmod_three_eq_dihedral_nine :
    elementOrderProdRatio (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) =
      elementOrderProdRatio (DihedralGroup 9) := by
  have hcard_lhs : Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) = 18 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_multiplicative, ZMod.card]; decide
  have hcard_rhs : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card
  have hprod_rhs : elementOrderProd (DihedralGroup 9) = 2 ^ 9 * 3 ^ 14 := by
    have h9 : elementOrderProd (Multiplicative (ZMod 9)) = 3 ^ 14 := by
      simpa using elementOrderProd_zmod_pow Nat.prime_three 2
    rw [elementOrderProd_dihedralGroup 9, h9]
  have hprod_lhs : elementOrderProd (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) =
      2 ^ 9 * 3 ^ 14 := by
    rw [elementOrderProd_eq_prod, Fintype.prod_prod_type]
    have hord_zmod3 : ∀ y : Multiplicative (ZMod 3),
        orderOf y = if y = 1 then 1 else 3 := fun y ↦ by
      split_ifs with hy
      · rw [hy, orderOf_one]
      · refine orderOf_eq_prime ?_ hy
        rw [← ofAdd_toAdd y, ← ofAdd_nsmul]
        have h3 : (3 : ℕ) • Multiplicative.toAdd y = 0 := by fin_cases y <;> decide
        rw [h3, ofAdd_zero]
    have hinner : ∀ σ : Equiv.Perm (Fin 3),
        ∏ y : Multiplicative (ZMod 3), orderOf (σ, y) =
          orderOf σ * (Nat.lcm (orderOf σ) 3) ^ 2 := fun σ ↦ by
      have huniv : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
          {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide
      rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      simp only [Prod.orderOf_mk, hord_zmod3, ↓reduceIte,
        show Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 by decide,
        show Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 by decide, Nat.lcm_one_right, sq]
    simp_rw [hinner]
    let S : Finset (Multiset ℕ) := {0, {2}, {3}}
    rw [← Finset.prod_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S)
      fun σ _ ↦ perm_fin_three_cycleType_mem σ]
    have hfib : ∀ m ∈ S,
        ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m),
          (orderOf σ * (Nat.lcm (orderOf σ) 3) ^ 2) =
          (m.lcm * (Nat.lcm m.lcm 3) ^ 2) ^
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m)).card :=
      fun m _ ↦ by
        rw [Finset.prod_congr rfl fun σ hσ ↦ by
          rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.prod_const]
    rw [Finset.prod_congr rfl hfib]
    simp only [S, Equiv.Perm.card_of_cycleType]; decide
  rw [elementOrderProdRatio_def, elementOrderProdRatio_def,
    hprod_lhs, hprod_rhs, hcard_lhs, hcard_rhs]

end BenchmarkGroups

end PaperLib.GroupTheory.OrderOfElement

end
