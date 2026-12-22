module

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SmallOrderBounds
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.SemisimpleSocle
import PaperLib.Meta.Megatheorem
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Small-Index Cyclic Subgroups of Simple Groups and Solvability Above $A_5$

CFSG characterization of finite nonabelian simple groups admitting a cyclic subgroup of index at
most $18$ (forcing $T \simeq^* A_5$ and $|T| = 60$), together with the resulting solvability
criteria for finite groups satisfying $\psi''(A_5) < \psi''(G)$ or $l(A_5) < l(G)$, in
`namespace PaperLib.GroupTheory.OrderOfElement`.

## Main results

* `isNonabelianSimple_nonempty_mulEquiv_alternatingGroup_fin_five_of_isCyclic_index_le`,
  `PaperLib.GroupTheory.OrderOfElement.isNonabelianSimple_natCard_eq_sixty_of_isCyclic_index_le`:
  CFSG classification of finite nonabelian simple groups with a cyclic subgroup of index at
  most $18$.
* `isSolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_five`,
  `isSolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_five`: CFSG solvability criteria
  for $\psi''(A_5) < \psi''(G)$ and $l(A_5) < l(G)$ (in
  `PaperLib.GroupTheory.OrderOfElement`).

## References

* D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs **40.1**, American Mathematical Society (1994),
  doi:10.1090/surv/040.1, ISBN 978-0-8218-0960-0.
* D. Gorenstein, *Finite Simple Groups: An Introduction to Their Classification*, Plenum Press,
  New York (1982), doi:10.1007/978-1-4684-8497-7, ISBN 978-1-4684-8499-1.
* J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press (1985), ISBN 0-19-853199-0.
* P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press (1990),
  doi:10.1017/cbo9780511629235, ISBN 978-0-521-35949-8.
* M. Baniasad Azad and B. Khosravi, *A criterion for solvability of a finite group by the sum of
  element orders*, J. Algebra **516** (2018), 115–124, doi:10.1016/j.jalgebra.2018.09.009.
* M. Herzog, P. Longobardi, and M. Maj, *Two new criteria for solvability of finite groups*,
  J. Algebra **511** (2018), 215–226, doi:10.1016/j.jalgebra.2018.06.015.
* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  Israel J. Math. **238** (2020), no. 2, 629–637, doi:10.1007/s11856-020-2033-9.
* V. Grazian, C. Monetta, and M. Noce, *On the structure of finite groups determined by the
  arithmetic and geometric means of element orders*, Comm. Algebra **52** (2024), no. 7,
  2715–2723, doi:10.1080/00927872.2024.2305283.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Nonabelian Simple Groups with a Cyclic Subgroup of Index $\le 18$ -/

section SimpleCyclicIndexBound

private lemma card_le_of_isCyclic_index_le {G : Type*} [Group G] [Finite G] {M : ℕ}
    (hord : ∀ g : G, orderOf g ≤ M) {C : Subgroup G} [IsCyclic C] (hidx : C.index ≤ 18) :
    Nat.card G ≤ 18 * M := by
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic C›
  have hC : Nat.card C ≤ M := by
    rw [← hc, ← Subgroup.orderOf_coe]
    exact hord c
  calc Nat.card G = Nat.card C * C.index := (Subgroup.card_mul_index C).symm
    _ ≤ M * 18 := Nat.mul_le_mul hC hidx
    _ = 18 * M := mul_comm M 18

private lemma psl_two_order_le_of_mulEquiv {T : Type*} [Group T]
    {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.A 1 q).Valid)
    (e : T ≃* TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A 1 q, hv⟩)
    (g : T) : orderOf g ≤ q.card + 1 := by
  let d := TauCeti.TypeALieIndex.ofA 1 q hv
  have hr : d.val.rank + 1 = 2 := by
    simp [d, TauCeti.ValidLieTypeIndex.rank, TauCeti.ValidLieTypeIndex.dynkinType]
  have hchar : d.val.characteristic = q.p := by
    simp [d, TauCeti.ValidLieTypeIndex.characteristic]
  have hexp : d.val.fieldExponent = q.exponent := by
    simp [d, TauCeti.ValidLieTypeIndex.fieldExponent]
  let pslEquiv :
      Matrix.ProjectiveSpecialLinearGroup (Fin (d.val.rank + 1))
          (GaloisField d.val.characteristic d.val.fieldExponent) ≃*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2)
          (GaloisField d.val.characteristic d.val.fieldExponent) := by rw [hr]
  let ePSL :=
    (e.trans (TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 1 q hv).symm).trans
      pslEquiv
  let _ := Fintype.ofFinite (GaloisField d.val.characteristic d.val.fieldExponent)
  have hexp_pos : d.val.fieldExponent ≠ 0 := by
    rw [hexp]; exact q.exponent_pos.ne'
  have hcard : Fintype.card (GaloisField d.val.characteristic d.val.fieldExponent) = q.card := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hexp_pos, hchar, hexp,
      ← TauCeti.PrimePower.card_def]
  rw [← ePSL.orderOf_eq g]
  simpa only [hcard] using pslTwo_orderOf_le_card_add_one (ePSL g)

private lemma mul_prod_Icc_ge_two {f : ℕ → ℕ} {a b : ℕ} (hab : a + 1 ≤ b)
    (hf : ∀ i ∈ Finset.Icc a b, 1 ≤ f i) : f a * f (a + 1) ≤ ∏ i ∈ Finset.Icc a b, f i := by
  have hsub : ({a, a + 1} : Finset ℕ) ⊆ Finset.Icc a b := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hp := Finset.prod_le_prod_of_subset_of_one_le hsub fun i hi _ ↦ hf i hi
  rwa [Finset.prod_pair (by omega)] at hp

private lemma lieType_gt_3780 (d : TauCeti.ValidLieTypeIndex)
    (hne : ∀ q, d.val ≠ TauCeti.LieTypeIndex.A 1 q) : 3780 < d.expectedOrder := by
  suffices h : 3780 * d.centerOrder < d.chevalleyOrder by
    exact Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm, d.centerOrder_mul_expectedOrder])
  obtain ⟨d, hvalid⟩ := d
  have hrange := ((TauCeti.LieTypeIndex.valid_iff d).mp hvalid).1
  have hnodup := ((TauCeti.LieTypeIndex.valid_iff d).mp hvalid).2
  rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hrange
  rw [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff] at hnodup
  change 3780 * d.centerOrder < d.chevalleyOrder
  cases d with
  | A r q =>
    have hq := q.isPrimePow_card.two_le
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | rfl | hr4
    · exact (hne q rfl).elim
    · have hq3 : 3 ≤ q.card := by
        by_contra hlt
        exact hnodup (Or.inr (Or.inl ⟨rfl, by omega⟩))
      simp only [TauCeti.LieTypeIndex.centerOrder_A, TauCeti.LieTypeIndex.chevalleyOrder_A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
      rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide)]
      rcases eq_or_lt_of_le hq3 with h3 | h4
      · rw [← h3]; decide
      · have hgcd : Nat.gcd 3 (q.card - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
        have hq4 : 4 ≤ q.card := h4
        have hp3 : 64 ≤ q.card ^ 3 := by
          calc 64 = 4 ^ 3 := by decide
            _ ≤ q.card ^ 3 := Nat.pow_le_pow_left hq4 3
        have hp2 : 15 ≤ q.card ^ 2 - 1 := by
          have := Nat.pow_le_pow_left hq4 2
          omega
        have hp3' : 63 ≤ q.card ^ 3 - 1 := by omega
        calc 3780 * Nat.gcd 3 (q.card - 1)
            ≤ 3780 * 3 := Nat.mul_le_mul_left _ hgcd
          _ < 64 * (15 * 63) := by decide
          _ ≤ q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) :=
              Nat.mul_le_mul hp3 (Nat.mul_le_mul hp2 hp3')
    · have hq3 : 3 ≤ q.card := by
        by_contra hlt
        exact hnodup (Or.inr (Or.inr ⟨rfl, by omega⟩))
      simp only [TauCeti.LieTypeIndex.centerOrder_A, TauCeti.LieTypeIndex.chevalleyOrder_A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
      have hgcd : Nat.gcd 4 (q.card - 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
      have hprod : (q.card ^ 2 - 1) * (q.card ^ 3 - 1) ≤
          ∏ i ∈ Finset.Icc 2 4, (q.card ^ i - 1) :=
        mul_prod_Icc_ge_two (f := fun i ↦ q.card ^ i - 1) (a := 2) (b := 4)
          (by decide) fun i hi ↦ by
            have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
            have := Nat.le_self_pow (by omega : i ≠ 0) q.card
            omega
      have hp6 : 729 ≤ q.card ^ 6 := by
        calc 729 = 3 ^ 6 := by decide
          _ ≤ q.card ^ 6 := Nat.pow_le_pow_left hq3 6
      have hp2 : 8 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq3 2; omega
      have hp3 : 26 ≤ q.card ^ 3 - 1 := by have := Nat.pow_le_pow_left hq3 3; omega
      calc 3780 * Nat.gcd 4 (q.card - 1)
          ≤ 3780 * 4 := Nat.mul_le_mul_left _ hgcd
        _ < 729 * (8 * 26) := by decide
        _ ≤ q.card ^ 6 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) :=
            Nat.mul_le_mul hp6 (Nat.mul_le_mul hp2 hp3)
        _ ≤ q.card ^ 6 * ∏ i ∈ Finset.Icc 2 4, (q.card ^ i - 1) :=
            Nat.mul_le_mul_left _ hprod
    · simp only [TauCeti.LieTypeIndex.centerOrder_A, TauCeti.LieTypeIndex.chevalleyOrder_A]
      have hgcd : Nat.gcd (r + 1) (q.card - 1) ≤ q.card - 1 := Nat.gcd_le_right _ (by omega)
      have hexp : 10 ≤ r * (r + 1) / 2 := show 20 / 2 ≤ r * (r + 1) / 2 from
        Nat.div_le_div_right (Nat.mul_le_mul hr4 (Nat.succ_le_succ hr4))
      have hpow : 1024 ≤ q.card ^ (r * (r + 1) / 2) :=
        le_trans (Nat.pow_le_pow_left hq 10) (Nat.pow_le_pow_right (by omega) hexp)
      have hprod : (q.card ^ 2 - 1) * (q.card ^ 3 - 1) ≤
          ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1) :=
        mul_prod_Icc_ge_two (f := fun i ↦ q.card ^ i - 1) (a := 2) (b := r + 1)
          (by omega) fun i hi ↦ by
            have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
            have := Nat.le_self_pow (by omega : i ≠ 0) q.card
            omega
      have h2 : 3 * (q.card - 1) ≤ q.card ^ 2 - 1 := by
        have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
          simpa using Nat.sq_sub_sq q.card 1
        rw [hsq]
        exact Nat.mul_le_mul_right _ (by omega)
      have h3 : 7 ≤ q.card ^ 3 - 1 := by have := Nat.pow_le_pow_left hq 3; omega
      calc 3780 * Nat.gcd (r + 1) (q.card - 1)
          ≤ 3780 * (q.card - 1) := Nat.mul_le_mul_left _ hgcd
        _ < 1024 * (3 * (q.card - 1) * 7) := by omega
        _ ≤ q.card ^ (r * (r + 1) / 2) * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) :=
            Nat.mul_le_mul hpow (Nat.mul_le_mul h2 h3)
        _ ≤ q.card ^ (r * (r + 1) / 2) * ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1) :=
            Nat.mul_le_mul_left _ hprod
  | twistedA r q =>
    have hq := q.isPrimePow_card.two_le
    rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
    · have hq3 : 3 ≤ q.card := hrange.2 rfl
      simp only [TauCeti.LieTypeIndex.centerOrder_twistedA,
        TauCeti.LieTypeIndex.chevalleyOrder_twistedA, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
      rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide)]
      simp only [show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
      rcases eq_or_lt_of_le hq3 with h3 | h4
      · rw [← h3]; decide
      · have hgcd : Nat.gcd 3 (q.card + 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
        have hq4 : 4 ≤ q.card := h4
        have hp3 : 64 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq4 3
        have hp2 : 15 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq4 2; omega
        have hp3' : 65 ≤ q.card ^ 3 + 1 := by omega
        calc 3780 * Nat.gcd 3 (q.card + 1)
            ≤ 3780 * 3 := Nat.mul_le_mul_left _ hgcd
          _ < 64 * (15 * 65) := by decide
          _ ≤ q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) :=
              Nat.mul_le_mul hp3 (Nat.mul_le_mul hp2 hp3')
    · simp only [TauCeti.LieTypeIndex.centerOrder_twistedA,
        TauCeti.LieTypeIndex.chevalleyOrder_twistedA, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
      rcases (by omega : q.card = 2 ∨ 3 ≤ q.card) with h2 | hq3
      · rw [h2, show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_singleton]
        decide
      · have hgcd : Nat.gcd 4 (q.card + 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
        have hprod : (q.card ^ 2 - 1) * (q.card ^ 3 + 1) ≤
            ∏ i ∈ Finset.Icc 2 4, (if Even i then q.card ^ i - 1 else q.card ^ i + 1) := by
          have h := mul_prod_Icc_ge_two
            (f := fun i ↦ if Even i then q.card ^ i - 1 else q.card ^ i + 1) (a := 2) (b := 4)
            (by decide) fun i hi ↦ by
              by_cases he : Even i
              · simp only [he, ↓reduceIte]
                have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
                have := Nat.le_self_pow (by omega : i ≠ 0) q.card
                omega
              · simp only [he, ↓reduceIte]; omega
          simpa [show Even 2 by decide, show ¬ Even 3 by decide] using h
        have hp6 : 729 ≤ q.card ^ 6 :=
          le_trans (by decide : 729 ≤ 3 ^ 6) (Nat.pow_le_pow_left hq3 6)
        have hp2 : 8 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq3 2; omega
        have hp3 : 28 ≤ q.card ^ 3 + 1 := by have := Nat.pow_le_pow_left hq3 3; omega
        calc 3780 * Nat.gcd 4 (q.card + 1)
            ≤ 3780 * 4 := Nat.mul_le_mul_left _ hgcd
          _ < 729 * (8 * 28) := by decide
          _ ≤ q.card ^ 6 * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) :=
              Nat.mul_le_mul hp6 (Nat.mul_le_mul hp2 hp3)
          _ ≤ q.card ^ 6 *
                ∏ i ∈ Finset.Icc 2 4, (if Even i then q.card ^ i - 1 else q.card ^ i + 1) :=
              Nat.mul_le_mul_left _ hprod
    · simp only [TauCeti.LieTypeIndex.centerOrder_twistedA,
        TauCeti.LieTypeIndex.chevalleyOrder_twistedA]
      have hgcd : Nat.gcd (r + 1) (q.card + 1) ≤ q.card + 1 := Nat.gcd_le_right _ (by omega)
      have hexp : 10 ≤ r * (r + 1) / 2 := show 20 / 2 ≤ r * (r + 1) / 2 from
        Nat.div_le_div_right (Nat.mul_le_mul hr4 (Nat.succ_le_succ hr4))
      have hpow : 1024 ≤ q.card ^ (r * (r + 1) / 2) :=
        le_trans (Nat.pow_le_pow_left hq 10) (Nat.pow_le_pow_right (by omega) hexp)
      have hprod : (q.card ^ 2 - 1) * (q.card ^ 3 + 1) ≤
          ∏ i ∈ Finset.Icc 2 (r + 1), (if Even i then q.card ^ i - 1 else q.card ^ i + 1) := by
        have h := mul_prod_Icc_ge_two
          (f := fun i ↦ if Even i then q.card ^ i - 1 else q.card ^ i + 1) (a := 2) (b := r + 1)
          (by omega) fun i hi ↦ by
            by_cases he : Even i
            · simp only [he, ↓reduceIte]
              have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
              have := Nat.le_self_pow (by omega : i ≠ 0) q.card
              omega
            · simp only [he, ↓reduceIte]; omega
        simpa [show Even 2 by decide, show ¬ Even 3 by decide] using h
      have h2 : q.card + 1 ≤ q.card ^ 2 - 1 := by
        have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
          simpa using Nat.sq_sub_sq q.card 1
        rw [hsq]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have h3 : 9 ≤ q.card ^ 3 + 1 := by have := Nat.pow_le_pow_left hq 3; omega
      calc 3780 * Nat.gcd (r + 1) (q.card + 1)
          ≤ 3780 * (q.card + 1) := Nat.mul_le_mul_left _ hgcd
        _ < 1024 * ((q.card + 1) * 9) := by omega
        _ ≤ q.card ^ (r * (r + 1) / 2) * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) :=
            Nat.mul_le_mul hpow (Nat.mul_le_mul h2 h3)
        _ ≤ q.card ^ (r * (r + 1) / 2) *
              ∏ i ∈ Finset.Icc 2 (r + 1), (if Even i then q.card ^ i - 1 else q.card ^ i + 1) :=
            Nat.mul_le_mul_left _ hprod
  | B r q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_B, TauCeti.LieTypeIndex.chevalleyOrder_B]
    have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
    have hprod : (q.card ^ 2 - 1) * (q.card ^ 4 - 1) ≤
        ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) := by
      have h := mul_prod_Icc_ge_two (f := fun i ↦ q.card ^ (2 * i) - 1) (a := 1) (b := r)
        hrange.1 fun i hi ↦ by
          have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
          have := Nat.le_self_pow (by omega : 2 * i ≠ 0) q.card
          omega
      simpa using h
    rcases eq_or_lt_of_le hrange.1 with rfl | hr3
    · have hq4 : 4 ≤ q.card := by
        by_contra hlt
        rcases (by omega : q.card = 2 ∨ q.card = 3) with h2 | h3
        · exact hrange.2 ⟨rfl, h2⟩
        · exact hnodup ⟨rfl, h3⟩
      have hp4 : 256 ≤ q.card ^ (2 ^ 2) := Nat.pow_le_pow_left hq4 4
      have h1 : 15 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq4 2; omega
      have h2 : 255 ≤ q.card ^ 4 - 1 := by have := Nat.pow_le_pow_left hq4 4; omega
      calc 3780 * Nat.gcd 2 (q.card - 1)
          ≤ 3780 * 2 := Nat.mul_le_mul_left _ hgcd
        _ < 256 * (15 * 255) := by decide
        _ ≤ q.card ^ (2 ^ 2) * ((q.card ^ 2 - 1) * (q.card ^ 4 - 1)) :=
            Nat.mul_le_mul hp4 (Nat.mul_le_mul h1 h2)
        _ ≤ q.card ^ (2 ^ 2) * ∏ i ∈ Finset.Icc 1 2, (q.card ^ (2 * i) - 1) :=
            Nat.mul_le_mul_left _ hprod
    · have hexp : 9 ≤ r ^ 2 := Nat.pow_le_pow_left hr3 2
      have hp : 512 ≤ q.card ^ (r ^ 2) :=
        le_trans (Nat.pow_le_pow_left hq 9) (Nat.pow_le_pow_right (by omega) hexp)
      have h1 : 3 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
      have h2 : 15 ≤ q.card ^ 4 - 1 := by have := Nat.pow_le_pow_left hq 4; omega
      calc 3780 * Nat.gcd 2 (q.card - 1)
          ≤ 3780 * 2 := Nat.mul_le_mul_left _ hgcd
        _ < 512 * (3 * 15) := by decide
        _ ≤ q.card ^ (r ^ 2) * ((q.card ^ 2 - 1) * (q.card ^ 4 - 1)) :=
            Nat.mul_le_mul hp (Nat.mul_le_mul h1 h2)
        _ ≤ q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) :=
            Nat.mul_le_mul_left _ hprod
  | C r q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_C, TauCeti.LieTypeIndex.chevalleyOrder_C]
    have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
    have hprod : (q.card ^ 2 - 1) * (q.card ^ 4 - 1) ≤
        ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) := by
      have h := mul_prod_Icc_ge_two (f := fun i ↦ q.card ^ (2 * i) - 1) (a := 1) (b := r)
        (by omega) fun i hi ↦ by
          have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
          have := Nat.le_self_pow (by omega : 2 * i ≠ 0) q.card
          omega
      simpa using h
    have hexp : 9 ≤ r ^ 2 := Nat.pow_le_pow_left hrange.1 2
    have hp : 512 ≤ q.card ^ (r ^ 2) :=
      le_trans (Nat.pow_le_pow_left hq 9) (Nat.pow_le_pow_right (by omega) hexp)
    have h1 : 3 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h2 : 15 ≤ q.card ^ 4 - 1 := by have := Nat.pow_le_pow_left hq 4; omega
    calc 3780 * Nat.gcd 2 (q.card - 1)
        ≤ 3780 * 2 := Nat.mul_le_mul_left _ hgcd
      _ < 512 * (3 * 15) := by decide
      _ ≤ q.card ^ (r ^ 2) * ((q.card ^ 2 - 1) * (q.card ^ 4 - 1)) :=
          Nat.mul_le_mul hp (Nat.mul_le_mul h1 h2)
      _ ≤ q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) :=
          Nat.mul_le_mul_left _ hprod
  | D r q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_D, TauCeti.LieTypeIndex.chevalleyOrder_D]
    have hgcd : Nat.gcd 4 (q.card ^ r - 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
    have hexp : 12 ≤ r * (r - 1) := Nat.mul_le_mul hrange (Nat.sub_le_sub_right hrange 1)
    have hp : 4096 ≤ q.card ^ (r * (r - 1)) :=
      le_trans (Nat.pow_le_pow_left hq 12) (Nat.pow_le_pow_right (by omega) hexp)
    have hr_pow : 15 ≤ q.card ^ r - 1 := by
      have := le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) hrange)
      omega
    have hprod : 1 ≤ ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
      Finset.one_le_prod fun i hi ↦ by
        have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
        have := Nat.le_self_pow (by omega : 2 * i ≠ 0) q.card
        omega
    calc 3780 * Nat.gcd 4 (q.card ^ r - 1)
        ≤ 3780 * 4 := Nat.mul_le_mul_left _ hgcd
      _ < 4096 * 15 * 1 := by decide
      _ ≤ q.card ^ (r * (r - 1)) * (q.card ^ r - 1) *
            ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp hr_pow) hprod
  | twistedD r q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_twistedD,
      TauCeti.LieTypeIndex.chevalleyOrder_twistedD]
    have hgcd : Nat.gcd 4 (q.card ^ r + 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
    have hexp : 12 ≤ r * (r - 1) := Nat.mul_le_mul hrange (Nat.sub_le_sub_right hrange 1)
    have hp : 4096 ≤ q.card ^ (r * (r - 1)) :=
      le_trans (Nat.pow_le_pow_left hq 12) (Nat.pow_le_pow_right (by omega) hexp)
    have hr_pow : 17 ≤ q.card ^ r + 1 := by
      have := le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) hrange)
      omega
    have hprod : 1 ≤ ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
      Finset.one_le_prod fun i hi ↦ by
        have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
        have := Nat.le_self_pow (by omega : 2 * i ≠ 0) q.card
        omega
    calc 3780 * Nat.gcd 4 (q.card ^ r + 1)
        ≤ 3780 * 4 := Nat.mul_le_mul_left _ hgcd
      _ < 4096 * 17 * 1 := by decide
      _ ≤ q.card ^ (r * (r - 1)) * (q.card ^ r + 1) *
            ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp hr_pow) hprod
  | E6 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_E6, TauCeti.LieTypeIndex.chevalleyOrder_E6]
    have hgcd : Nat.gcd 3 (q.card - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
    have hp : 2 ^ 36 ≤ q.card ^ 36 := Nat.pow_le_pow_left hq 36
    have h2 : 1 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h5 : 1 ≤ q.card ^ 5 - 1 := by have := Nat.pow_le_pow_left hq 5; omega
    have h6 : 1 ≤ q.card ^ 6 - 1 := by have := Nat.pow_le_pow_left hq 6; omega
    have h8 : 1 ≤ q.card ^ 8 - 1 := by have := Nat.pow_le_pow_left hq 8; omega
    have h9 : 1 ≤ q.card ^ 9 - 1 := by have := Nat.pow_le_pow_left hq 9; omega
    have h12 : 1 ≤ q.card ^ 12 - 1 := by have := Nat.pow_le_pow_left hq 12; omega
    have hprod : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
        (q.card ^ 8 - 1) * (q.card ^ 9 - 1) * (q.card ^ 12 - 1) := by
      repeat first | apply Nat.mul_pos | omega
    calc 3780 * Nat.gcd 3 (q.card - 1)
        ≤ 3780 * 3 := Nat.mul_le_mul_left _ hgcd
      _ < 2 ^ 36 * 1 := by decide
      _ ≤ q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 - 1) * (q.card ^ 9 - 1) * (q.card ^ 12 - 1)) :=
          Nat.mul_le_mul hp hprod
  | twistedE6 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_twistedE6,
      TauCeti.LieTypeIndex.chevalleyOrder_twistedE6]
    have hgcd : Nat.gcd 3 (q.card + 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
    have hp : 2 ^ 36 ≤ q.card ^ 36 := Nat.pow_le_pow_left hq 36
    have h2 : 1 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h5 : 1 ≤ q.card ^ 5 + 1 := by omega
    have h6 : 1 ≤ q.card ^ 6 - 1 := by have := Nat.pow_le_pow_left hq 6; omega
    have h8 : 1 ≤ q.card ^ 8 - 1 := by have := Nat.pow_le_pow_left hq 8; omega
    have h9 : 1 ≤ q.card ^ 9 + 1 := by omega
    have h12 : 1 ≤ q.card ^ 12 - 1 := by have := Nat.pow_le_pow_left hq 12; omega
    have hprod : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
        (q.card ^ 8 - 1) * (q.card ^ 9 + 1) * (q.card ^ 12 - 1) := by
      repeat first | apply Nat.mul_pos | omega
    calc 3780 * Nat.gcd 3 (q.card + 1)
        ≤ 3780 * 3 := Nat.mul_le_mul_left _ hgcd
      _ < 2 ^ 36 * 1 := by decide
      _ ≤ q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 - 1) * (q.card ^ 9 + 1) * (q.card ^ 12 - 1)) :=
          Nat.mul_le_mul hp hprod
  | E7 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_E7, TauCeti.LieTypeIndex.chevalleyOrder_E7]
    have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
    have hp : 2 ^ 63 ≤ q.card ^ 63 := Nat.pow_le_pow_left hq 63
    have h2 : 1 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h6 : 1 ≤ q.card ^ 6 - 1 := by have := Nat.pow_le_pow_left hq 6; omega
    have h8 : 1 ≤ q.card ^ 8 - 1 := by have := Nat.pow_le_pow_left hq 8; omega
    have h10 : 1 ≤ q.card ^ 10 - 1 := by have := Nat.pow_le_pow_left hq 10; omega
    have h12 : 1 ≤ q.card ^ 12 - 1 := by have := Nat.pow_le_pow_left hq 12; omega
    have h14 : 1 ≤ q.card ^ 14 - 1 := by have := Nat.pow_le_pow_left hq 14; omega
    have h18 : 1 ≤ q.card ^ 18 - 1 := by have := Nat.pow_le_pow_left hq 18; omega
    have hprod : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1) := by
      repeat first | apply Nat.mul_pos | omega
    calc 3780 * Nat.gcd 2 (q.card - 1)
        ≤ 3780 * 2 := Nat.mul_le_mul_left _ hgcd
      _ < 2 ^ 63 * 1 := by decide
      _ ≤ q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
            (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1)) :=
          Nat.mul_le_mul hp hprod
  | E8 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_E8, TauCeti.LieTypeIndex.chevalleyOrder_E8]
    have hp : 2 ^ 120 ≤ q.card ^ 120 := Nat.pow_le_pow_left hq 120
    have h2 : 1 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h8 : 1 ≤ q.card ^ 8 - 1 := by have := Nat.pow_le_pow_left hq 8; omega
    have h12 : 1 ≤ q.card ^ 12 - 1 := by have := Nat.pow_le_pow_left hq 12; omega
    have h14 : 1 ≤ q.card ^ 14 - 1 := by have := Nat.pow_le_pow_left hq 14; omega
    have h18 : 1 ≤ q.card ^ 18 - 1 := by have := Nat.pow_le_pow_left hq 18; omega
    have h20 : 1 ≤ q.card ^ 20 - 1 := by have := Nat.pow_le_pow_left hq 20; omega
    have h24 : 1 ≤ q.card ^ 24 - 1 := by have := Nat.pow_le_pow_left hq 24; omega
    have h30 : 1 ≤ q.card ^ 30 - 1 := by have := Nat.pow_le_pow_left hq 30; omega
    have hprod : 1 ≤ (q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
        (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) *
        (q.card ^ 30 - 1) := by
      repeat first | apply Nat.mul_pos | omega
    calc 3780 * 1
        < 2 ^ 120 * 1 := by decide
      _ ≤ q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
            (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) *
            (q.card ^ 30 - 1)) :=
          Nat.mul_le_mul hp hprod
  | F4 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_F4, TauCeti.LieTypeIndex.chevalleyOrder_F4]
    have hp : 2 ^ 24 ≤ q.card ^ 24 := Nat.pow_le_pow_left hq 24
    have h2 : 1 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h6 : 1 ≤ q.card ^ 6 - 1 := by have := Nat.pow_le_pow_left hq 6; omega
    have h8 : 1 ≤ q.card ^ 8 - 1 := by have := Nat.pow_le_pow_left hq 8; omega
    have h12 : 1 ≤ q.card ^ 12 - 1 := by have := Nat.pow_le_pow_left hq 12; omega
    calc 3780 * 1
        < 2 ^ 24 * 1 * 1 * 1 * 1 := by decide
      _ ≤ q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
            (q.card ^ 12 - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h2) h6) h8) h12
  | G2 q =>
    simp only [TauCeti.LieTypeIndex.centerOrder_G2, TauCeti.LieTypeIndex.chevalleyOrder_G2]
    have hp : 729 ≤ q.card ^ 6 := Nat.pow_le_pow_left hrange 6
    have h2 : 8 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hrange 2; omega
    have h6 : 728 ≤ q.card ^ 6 - 1 := by omega
    calc 3780 * 1
        < 729 * 8 * 728 := by decide
      _ ≤ q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp h2) h6
  | trialityD4 q =>
    have hq := q.isPrimePow_card.two_le
    simp only [TauCeti.LieTypeIndex.centerOrder_trialityD4,
      TauCeti.LieTypeIndex.chevalleyOrder_trialityD4]
    have hp : 4096 ≤ q.card ^ 12 := Nat.pow_le_pow_left hq 12
    have h2 : 3 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h6 : 63 ≤ q.card ^ 6 - 1 := by have := Nat.pow_le_pow_left hq 6; omega
    have h84 : 1 ≤ q.card ^ 8 + q.card ^ 4 + 1 := by omega
    calc 3780 * 1
        < 4096 * 3 * 63 * 1 := by decide
      _ ≤ q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 + q.card ^ 4 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h2) h6) h84
  | suzuki m =>
    simp only [TauCeti.LieTypeIndex.centerOrder_suzuki, TauCeti.LieTypeIndex.chevalleyOrder_suzuki]
    have hq : 8 ≤ 2 ^ (2 * m + 1) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have hsq : 64 ≤ (2 ^ (2 * m + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
    have h1 : 65 ≤ (2 ^ (2 * m + 1)) ^ 2 + 1 := by omega
    have h2 : 7 ≤ 2 ^ (2 * m + 1) - 1 := by omega
    calc 3780 * 1
        < 64 * 65 * 7 := by decide
      _ ≤ (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hsq h1) h2
  | reeG2 m =>
    simp only [TauCeti.LieTypeIndex.centerOrder_reeG2, TauCeti.LieTypeIndex.chevalleyOrder_reeG2]
    have hq : 27 ≤ 3 ^ (2 * m + 1) :=
      le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have hcu : 19683 ≤ (3 ^ (2 * m + 1)) ^ 3 := Nat.pow_le_pow_left hq 3
    have h1 : 1 ≤ (3 ^ (2 * m + 1)) ^ 3 + 1 := by omega
    have h2 : 1 ≤ 3 ^ (2 * m + 1) - 1 := by omega
    calc 3780 * 1
        < 19683 * 1 * 1 := by decide
      _ ≤ (3 ^ (2 * m + 1)) ^ 3 * ((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hcu h1) h2
  | reeF4 m =>
    simp only [TauCeti.LieTypeIndex.centerOrder_reeF4, TauCeti.LieTypeIndex.chevalleyOrder_reeF4]
    have hq : 8 ≤ 2 ^ (2 * m + 1) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h12 : 8 ^ 12 ≤ (2 ^ (2 * m + 1)) ^ 12 := Nat.pow_le_pow_left hq 12
    have h4 : 1 ≤ (2 ^ (2 * m + 1)) ^ 4 - 1 := by
      have := Nat.pow_le_pow_left hq 4; omega
    have h6 : 1 ≤ (2 ^ (2 * m + 1)) ^ 6 + 1 := by omega
    have h3 : 1 ≤ (2 ^ (2 * m + 1)) ^ 3 + 1 := by omega
    have h1 : 1 ≤ 2 ^ (2 * m + 1) - 1 := by omega
    calc 3780 * 1
        < 8 ^ 12 * 1 * 1 * 1 * 1 := by decide
      _ ≤ (2 ^ (2 * m + 1)) ^ 12 * ((2 ^ (2 * m + 1)) ^ 6 + 1) * ((2 ^ (2 * m + 1)) ^ 4 - 1) *
            ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h12 h6) h4) h3) h1
  | tits =>
    simp only [TauCeti.LieTypeIndex.centerOrder_tits, TauCeti.LieTypeIndex.chevalleyOrder_tits]
    decide

/-- **CFSG classification of cyclic-index simple groups**: every finite nonabelian simple group
admitting a cyclic subgroup of index at most $18$ is isomorphic to $A_5$. -/
@[megatheorem_corollary]
theorem isNonabelianSimple_nonempty_mulEquiv_alternatingGroup_fin_five_of_isCyclic_index_le
    {T : Type*} [Group T] [Finite T] [hT : Group.IsNonabelianSimple T]
    {C : Subgroup T} [IsCyclic C] (hidx : C.index ≤ 18) :
    Nonempty (T ≃* alternatingGroup (Fin 5)) := by
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    let eTop : C ≃* T := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have hcycT : IsCyclic T := isCyclic_of_surjective eTop.toMonoidHom eTop.surjective
    exact hT.not_isMulCommutative IsCyclic.isMulCommutative
  have hcore_ne_top : C.normalCore ≠ ⊤ := fun htop ↦
    hC_ne_top (top_le_iff.mp (htop ▸ C.normalCore_le))
  have hcore_bot : C.normalCore = ⊥ :=
    (inferInstance : C.normalCore.Normal).eq_bot_or_eq_top.resolve_right hcore_ne_top
  have hinj : Function.Injective (MulAction.toPermHom T (T ⧸ C)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore_bot]
  have : Finite (T ⧸ C) := Quotient.finite _
  let _ := Fintype.ofFinite (T ⧸ C)
  have hq_card : Fintype.card (T ⧸ C) ≤ 18 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hidx
  have hord : ∀ g : T, orderOf g ≤ 210 := fun g ↦ by
    rw [← orderOf_injective (MulAction.toPermHom T (T ⧸ C)) hinj g]
    exact perm_orderOf_le_of_card_le_eighteen hq_card _
  have hT_le : Nat.card T ≤ 3780 := card_le_of_isCyclic_index_le hord hidx
  obtain ⟨i, hi, ⟨e⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple T
  have hT_eq : Nat.card T = i.expectedOrder := by
    rw [Nat.card_congr e.toEquiv, i.natCard_group_eq_expectedOrder]
  cases i with
  | cyclic p hp => exact (hi trivial).elim
  | sporadic s =>
    have h7920 := s.seven_thousand_nine_hundred_twenty_le_expectedOrder
    simp only [TauCeti.CFSGIndex.expectedOrder_sporadic] at hT_eq
    omega
  | alternating n hn =>
    simp only [TauCeti.CFSGIndex.expectedOrder_alternating] at hT_eq
    have hn_le : n ≤ 7 := by
      by_contra hgt
      have h8 : 8 ≤ n := by omega
      have hfac := Nat.factorial_le h8
      rw [show Nat.factorial 8 = 40320 by decide] at hfac
      omega
    interval_cases n
    · exact ⟨e⟩
    · have hord6 : ∀ g : T, orderOf g ≤ 6 := fun g ↦ by
        rw [← orderOf_injective e.toMonoidHom e.injective g, ← Subgroup.orderOf_coe]
        exact perm_orderOf_fin_six_le _
      have h108 : Nat.card T ≤ 108 := card_le_of_isCyclic_index_le hord6 hidx
      rw [show Nat.factorial 6 = 720 by decide] at hT_eq
      omega
    · have hord7 : ∀ g : T, orderOf g ≤ 12 := fun g ↦ by
        rw [← orderOf_injective e.toMonoidHom e.injective g, ← Subgroup.orderOf_coe]
        exact perm_orderOf_fin_seven_le _
      have h216 : Nat.card T ≤ 216 := card_le_of_isCyclic_index_le hord7 hidx
      rw [show Nat.factorial 7 = 5040 by decide] at hT_eq
      omega
  | lie d =>
    simp only [TauCeti.CFSGIndex.expectedOrder_lie] at hT_eq
    by_cases hA1 : ∃ q, d.val = TauCeti.LieTypeIndex.A 1 q
    · obtain ⟨q, hq_eq⟩ := hA1
      obtain ⟨d_raw, hv⟩ := d
      simp only at hq_eq
      subst hq_eq
      have hord_q : ∀ g : T, orderOf g ≤ q.card + 1 := psl_two_order_le_of_mulEquiv hv e
      have hT_ub : Nat.card T ≤ 18 * (q.card + 1) := card_le_of_isCyclic_index_le hord_q hidx
      have hrange := ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
      have hnodup := ((TauCeti.LieTypeIndex.valid_iff _).mp hv).2
      rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hrange
      rw [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff] at hnodup
      have h4 : 4 ≤ q.card := hrange.2 rfl
      have h6 : q.card ≠ 6 := fun h6 ↦ by
        have hpp := q.isPrimePow_card
        rw [h6] at hpp
        exact absurd hpp (by decide)
      have h7 : 7 ≤ q.card := by
        by_contra hlt
        rcases (by omega : q.card = 4 ∨ q.card = 5 ∨ q.card = 6) with h | h | h
        · exact hnodup (Or.inl ⟨rfl, Or.inl h⟩)
        · exact hnodup (Or.inl ⟨rfl, Or.inr (Or.inl h)⟩)
        · exact h6 h
      have hmul := TauCeti.ValidLieTypeIndex.centerOrder_mul_expectedOrder
        ⟨TauCeti.LieTypeIndex.A 1 q, hv⟩
      rw [← hT_eq] at hmul
      simp only [TauCeti.ValidLieTypeIndex.centerOrder_mk,
        TauCeti.ValidLieTypeIndex.chevalleyOrder_mk,
        TauCeti.LieTypeIndex.centerOrder_A, TauCeti.LieTypeIndex.chevalleyOrder_A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, pow_one,
        show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton] at hmul
      have hgcd : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
        simpa using Nat.sq_sub_sq q.card 1
      have hbound : q.card * ((q.card + 1) * (q.card - 1)) ≤ 2 * (18 * (q.card + 1)) := by
        calc q.card * ((q.card + 1) * (q.card - 1))
            = q.card * (q.card ^ 2 - 1) := by rw [hsq]
          _ = Nat.gcd 2 (q.card - 1) * Nat.card T := hmul.symm
          _ ≤ 2 * (18 * (q.card + 1)) := Nat.mul_le_mul hgcd hT_ub
      have hle36 : q.card * (q.card - 1) ≤ 36 := by nlinarith
      have h42 : 7 * 6 ≤ q.card * (q.card - 1) := Nat.mul_le_mul h7 (by omega)
      omega
    · have hgt : 3780 < d.expectedOrder := lieType_gt_3780 d (fun q hq ↦ hA1 ⟨q, hq⟩)
      omega

/-- Every finite nonabelian simple group admitting a cyclic subgroup of index at most $18$ has
order $60$. -/
@[megatheorem_corollary]
theorem isNonabelianSimple_natCard_eq_sixty_of_isCyclic_index_le
    {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    {C : Subgroup T} [IsCyclic C] (hidx : C.index ≤ 18) : Nat.card T = 60 := by
  obtain ⟨e⟩ :=
    isNonabelianSimple_nonempty_mulEquiv_alternatingGroup_fin_five_of_isCyclic_index_le hidx
  have : Nontrivial (Fin 5) := Fin.nontrivial_iff_two_le.mpr (by decide)
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  decide

end SimpleCyclicIndexBound

/-! ### Solvability Criteria Above $A_5$ -/

section SolvabilityAboveA5

private lemma index_subgroupOf_le {G : Type*} [Group G] [Finite G] (C K : Subgroup G) :
    (C.subgroupOf K).index ≤ C.index := by
  change C.relIndex K ≤ C.index
  rw [← Subgroup.relIndex_top_right (H := C)]
  exact Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite)

private def subgroupOfEquivInterSubgroup {G : Type*} [Group G] (C K : Subgroup G) :
    C.subgroupOf K ≃* K.subgroupOf C where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma instIsCyclic_subgroupOf {G : Type*} [Group G] (C K : Subgroup G) [IsCyclic C] :
    IsCyclic (C.subgroupOf K) :=
  isCyclic_of_surjective (subgroupOfEquivInterSubgroup C K).symm.toMonoidHom
    (subgroupOfEquivInterSubgroup C K).symm.surjective

private lemma cycleType_lcm_mem_fin_five {s : Multiset ℕ} (hge : ∀ c ∈ s, 2 ≤ c)
    (hsum : s.sum ≤ 5) (hsign : (-1 : ℤˣ) ^ (s.sum + s.card) = 1) :
    s.lcm = 1 ∨ s.lcm = 2 ∨ s.lcm = 3 ∨ s.lcm = 5 := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl Multiset.lcm_zero
  | @cons c₁ t _ =>
    have hc₁ : 2 ≤ c₁ := hge c₁ (Multiset.mem_cons_self c₁ t)
    induction t using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.card_cons,
        Multiset.card_zero, zero_add] at hsum hsign
      rw [Multiset.lcm_cons, Multiset.lcm_zero]
      interval_cases c₁
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact absurd hsign (by decide)
      · exact Or.inr (Or.inr (Or.inr (by decide)))
    | @cons c₂ u _ =>
      have hc₂ : 2 ≤ c₂ := hge c₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self c₂ u))
      induction u using Multiset.induction_on with
      | empty =>
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.card_cons,
          Multiset.card_zero] at hsum hsign
        have hc₁_le : c₁ ≤ 3 := by omega
        have hc₂_le : c₂ ≤ 3 := by omega
        have h22 : c₁ = 2 ∧ c₂ = 2 := by
          interval_cases c₁ <;> interval_cases c₂ <;> first | exact ⟨rfl, rfl⟩ | omega |
            exact absurd hsign (by decide)
        rw [h22.1, h22.2, Multiset.lcm_cons, Multiset.lcm_cons, Multiset.lcm_zero]
        exact Or.inr (Or.inl (by decide))
      | @cons c₃ v _ =>
        have hc₃ : 2 ≤ c₃ := hge c₃
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self c₃ v)))
        simp only [Multiset.sum_cons] at hsum
        omega

private lemma orderOf_alternatingGroup_fin_five_mem (a : alternatingGroup (Fin 5)) :
    orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 5 := by
  have hord : orderOf a = (a : Equiv.Perm (Fin 5)).cycleType.lcm := by
    rw [← Subgroup.orderOf_coe, Equiv.Perm.lcm_cycleType]
  rw [hord]
  refine cycleType_lcm_mem_fin_five (fun c hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc) ?_ ?_
  · simpa using (a : Equiv.Perm (Fin 5)).sum_cycleType_le
  · rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp a.property]

private lemma orderOf_prod_alt5_le_fifteen (x y : alternatingGroup (Fin 5)) :
    orderOf (x, y) ≤ 15 := by
  rw [Prod.orderOf_mk]
  rcases orderOf_alternatingGroup_fin_five_mem x with hx | hx | hx | hx <;>
    rcases orderOf_alternatingGroup_fin_five_mem y with hy | hy | hy | hy <;>
    rw [hx, hy] <;> decide

private lemma normal_centralizer_of_normal {G : Type*} [Group G] (N : Subgroup G)
    [hN : N.Normal] : (Subgroup.centralizer (N : Set G)).Normal := by
  refine ⟨fun h hh g ↦ Subgroup.mem_centralizer_iff.mpr fun n hn ↦ ?_⟩
  have hconj : g⁻¹ * n * g ∈ N := by simpa [mul_assoc] using hN.conj_mem' n hn g
  have hc := Subgroup.mem_centralizer_iff.mp hh (g⁻¹ * n * g) hconj
  calc n * (g * h * g⁻¹) = g * (g⁻¹ * n * g * h) * g⁻¹ := by group
    _ = g * (h * (g⁻¹ * n * g)) * g⁻¹ := by rw [hc]
    _ = g * h * g⁻¹ * n := by group

private noncomputable def normalPairMulEquivSup {G : Type*} [Group G] (M N : Subgroup G)
    [hM : M.Normal] [hN : N.Normal] (hdisj : M ⊓ N = ⊥) :
    M × N ≃* ↥(M ⊔ N) := by
  have hcomm : ∀ (m : M) (n : N), (m : G) * (n : G) = (n : G) * (m : G) := fun m n ↦ by
    have hm_conj : (n : G) * (m : G)⁻¹ * (n : G)⁻¹ ∈ M :=
      by simpa [mul_assoc] using hM.conj_mem (m : G)⁻¹ (M.inv_mem m.property) (n : G)
    have hn_conj : (m : G) * (n : G) * (m : G)⁻¹ ∈ N := hN.conj_mem (n : G) n.property (m : G)
    have hmemM : (m : G) * (n : G) * (m : G)⁻¹ * (n : G)⁻¹ ∈ M := by
      simpa [mul_assoc] using M.mul_mem m.property hm_conj
    have hmemN : (m : G) * (n : G) * (m : G)⁻¹ * (n : G)⁻¹ ∈ N :=
      N.mul_mem hn_conj (N.inv_mem n.property)
    have hbot : (m : G) * (n : G) * (m : G)⁻¹ * (n : G)⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hdisj ▸ ⟨hmemM, hmemN⟩)
    calc (m : G) * (n : G)
        = (m : G) * (n : G) * (m : G)⁻¹ * (n : G)⁻¹ * ((n : G) * (m : G)) := by group
      _ = 1 * ((n : G) * (m : G)) := by rw [hbot]
      _ = (n : G) * (m : G) := one_mul _
  let φ : M × N →* ↥(M ⊔ N) :=
    { toFun := fun p ↦ ⟨(p.1 : G) * p.2, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.property)
        (Subgroup.mem_sup_right p.2.property)⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by
        ext
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc (p.1 : G) * q.1 * (p.2 * q.2)
            = (p.1 : G) * ((q.1 : G) * p.2) * q.2 := by group
          _ = (p.1 : G) * ((p.2 : G) * q.1) * q.2 := by rw [← hcomm q.1 p.2]
          _ = (p.1 : G) * p.2 * (q.1 * q.2) := by group }
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval : (m₁ : G) * n₁ = (m₂ : G) * n₂ := congrArg Subtype.val heq
      have hcross : (m₂ : G)⁻¹ * m₁ = n₂ * (n₁ : G)⁻¹ := by
        calc (m₂ : G)⁻¹ * m₁ = (m₂ : G)⁻¹ * ((m₁ : G) * n₁) * (n₁ : G)⁻¹ := by group
          _ = (m₂ : G)⁻¹ * ((m₂ : G) * n₂) * (n₁ : G)⁻¹ := by rw [hval]
          _ = n₂ * (n₁ : G)⁻¹ := by group
      have hmemM : (m₂ : G)⁻¹ * m₁ ∈ M := M.mul_mem (M.inv_mem m₂.property) m₁.property
      have hmemN : (m₂ : G)⁻¹ * m₁ ∈ N := hcross ▸ N.mul_mem n₂.property (N.inv_mem n₁.property)
      have hbot : (m₂ : G)⁻¹ * m₁ = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hmemM, hmemN⟩)
      have hm : m₁ = m₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
      have hn_eq : (n₂ : G) * (n₁ : G)⁻¹ = 1 := hcross ▸ hbot
      have hn : n₁ = n₂ := Subtype.ext (eq_of_mul_inv_eq_one hn_eq).symm
      exact Prod.ext hm hn
    · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext hyz⟩
  exact MulEquiv.ofBijective φ hbij

private def mulAutCongr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext a; simp
  right_inv ψ := by ext b; simp
  map_mul' φ₁ φ₂ := by ext b; simp

@[megatheorem_corollary]
private theorem exists_mulEquiv_alt5_or_sym5_of_minimal_nonsolvable
    {G : Type*} [Group G] [Finite G]
    (hnsolv : ¬ Group.IsSolvable G)
    (hquot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsSolvable (G ⧸ N))
    {C : Subgroup G} [IsCyclic C] (hidx : C.index ≤ 18) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨ Nonempty (G ≃* Equiv.Perm (Fin 5)) := by
  have hntG : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hnsolv (Group.isSolvable_of_comm fun _ _ ↦ Subsingleton.elim _ _)
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x))
  obtain ⟨N, hN_min, -⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot htop_ne
  have hN_norm : N.Normal := hN_min.normal
  have hN_nsolv : ¬ Group.IsSolvable N := fun hsolN ↦ by
    have hsolQ : Group.IsSolvable (G ⧸ N) := hquot N hN_min.ne_bot
    exact hnsolv (Group.isSolvable_of_subgroup_quotient N)
  have hN_char : Group.IsCharacteristicallySimple N := hN_min.isCharacteristicallySimple
  have hsol_N : Subgroup.solvableRadical N = ⊥ :=
    (hN_char.eq_bot_or_eq_top_of_characteristic (Subgroup.solvableRadical N)
      inferInstance).resolve_right fun htop ↦
      hN_nsolv (Subgroup.solvableRadical_eq_top_iff.mp htop)
  have hntN : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_min.ne_bot
  have htopN_ne : (⊤ : Subgroup N) ≠ ⊥ := fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (1 : N)
    exact hx (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x))
  obtain ⟨T, hT_min, -⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot htopN_ne
  let C_N : Subgroup N := C.subgroupOf N
  have hC_N_cyc : IsCyclic C_N := instIsCyclic_subgroupOf C N
  have hC_N_idx : C_N.index ≤ 18 := le_trans (index_subgroupOf_le C N) hidx
  have hmin_alt5 : ∀ M : Subgroup N, PaperLib.Subgroup.IsMinimalNormal M →
      Nonempty (M ≃* alternatingGroup (Fin 5)) := fun M hM ↦ by
    have hM_simp : IsSimpleGroup M :=
      @Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal N _ hN_char M hM
    have hM_nsolv : ¬ Group.IsSolvable M :=
      PaperLib.Subgroup.IsMinimalNormal.not_isSolvable_of_solvableRadical_eq_bot hsol_N hM
    have hM_nab : Group.IsNonabelianSimple M :=
      ⟨fun hc ↦ hM_nsolv (Group.isSolvable_of_comm hc.is_comm.comm)⟩
    let C_M : Subgroup M := C_N.subgroupOf M
    have hC_M_cyc : IsCyclic C_M := instIsCyclic_subgroupOf C_N M
    have hC_M_idx : C_M.index ≤ 18 := le_trans (index_subgroupOf_le C_N M) hC_N_idx
    exact @isNonabelianSimple_nonempty_mulEquiv_alternatingGroup_fin_five_of_isCyclic_index_le
      M _ _ hM_nab C_M hC_M_cyc hC_M_idx
  have hT_uniq :
      ∀ T' : Subgroup N, PaperLib.Subgroup.IsMinimalNormal T' → T' = T := fun T' hT' ↦ by
    by_contra hne
    obtain ⟨eT⟩ := hmin_alt5 T hT_min
    obtain ⟨eT'⟩ := hmin_alt5 T' hT'
    have hT_norm : T.Normal := hT_min.normal
    have hT'_norm : T'.Normal := hT'.normal
    have hdisj : T ⊓ T' = ⊥ := hT_min.inf_eq_bot_of_ne hT' (Ne.symm hne)
    let eSup : T × T' ≃* ↥(T ⊔ T') := normalPairMulEquivSup T T' hdisj
    have hN_alt : Nontrivial (Fin 5) := Fin.nontrivial_iff_two_le.mpr (by decide)
    have hcardT : Nat.card T = 60 := by
      rw [Nat.card_congr eT.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    have hcardT' : Nat.card T' = 60 := by
      rw [Nat.card_congr eT'.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    have hcardSup : Nat.card ↥(T ⊔ T') = 3600 := by
      rw [← Nat.card_congr eSup.toEquiv, Nat.card_prod, hcardT, hcardT']
    let C_S : Subgroup ↥(T ⊔ T') := C_N.subgroupOf (T ⊔ T')
    have hC_S_cyc : IsCyclic C_S := instIsCyclic_subgroupOf C_N (T ⊔ T')
    have hC_S_idx : C_S.index ≤ 18 := le_trans (index_subgroupOf_le C_N (T ⊔ T')) hC_N_idx
    have hordSup : ∀ g : ↥(T ⊔ T'), orderOf g ≤ 15 := fun g ↦ by
      let eProd : ↥(T ⊔ T') ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5) :=
        eSup.symm.trans (MulEquiv.prodCongr eT eT')
      rw [← orderOf_injective eProd.toMonoidHom eProd.injective g]
      exact orderOf_prod_alt5_le_fifteen _ _
    have hle270 : Nat.card ↥(T ⊔ T') ≤ 18 * 15 :=
      card_le_of_isCyclic_index_le hordSup hC_S_idx
    omega
  have hsoc_eq : Subgroup.socle N = T :=
    le_antisymm
      (Subgroup.socle_le_iff.mpr fun T' hT' ↦
        (hT_uniq T' ⟨hT'.normal, hT'.ne_bot, fun _ hnorm hle ↦ hT'.eq_bot_or_eq hnorm hle⟩).le)
      (Subgroup.le_socle_of_isMinimalNormal hT_min)
  have hT_char : T.Characteristic := hsoc_eq ▸ Subgroup.characteristic_socle
  have hT_top : T = ⊤ :=
    (hN_char.eq_bot_or_eq_top_of_characteristic T hT_char).resolve_left hT_min.ne_bot
  obtain ⟨eT⟩ := hmin_alt5 T hT_min
  have eN : N ≃* alternatingGroup (Fin 5) :=
    (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hT_top.symm)).trans eT
  have hN_nab : Group.IsNonabelianSimple N :=
    Group.IsNonabelianSimple.of_mulEquiv eN.symm
  have hN_alt : Nontrivial (Fin 5) := Fin.nontrivial_iff_two_le.mpr (by decide)
  have hcardN : Nat.card N = 60 := by
    rw [Nat.card_congr eN.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  let K : Subgroup G := Subgroup.centralizer (N : Set G)
  have hK_norm : K.Normal := normal_centralizer_of_normal N
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    have hsolQ : Group.IsSolvable (G ⧸ K) := hquot K hK_ne
    have hinf_bot : N ⊓ K = ⊥ := by
      have hinf_norm : (N ⊓ K).Normal := Subgroup.normal_inf_normal N K
      rcases hN_min.eq_bot_or_eq_self hinf_norm inf_le_left with hbot | hself
      · exact hbot
      · have hNK : N ≤ K := hself ▸ inf_le_right
        have hcommN : IsMulCommutative N := ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          apply Subtype.ext
          exact Subgroup.mem_centralizer_iff.mp (hNK hb) a ha⟩⟩
        exact (hN_nsolv (Group.isSolvable_of_comm hcommN.is_comm.comm)).elim
    let f : N →* G ⧸ K := (QuotientGroup.mk' K).comp N.subtype
    have hf_inj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
      exact Subtype.ext (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨x.property, hx⟩))
    exact hN_nsolv (Group.isSolvable_of_isSolvable_injective hf_inj)
  have hN_as : N.IsAlmostSimpleSocle :=
    Subgroup.isAlmostSimpleSocle_iff.mpr ⟨hN_norm, hN_nab, hK_bot⟩
  have hdvd_60 : 60 ∣ Nat.card G := hcardN ▸ hN_as.natCard_dvd
  have hcard_autN : Nat.card (MulAut N) = 120 := by
    rw [Nat.card_congr (mulAutCongr eN).toEquiv]
    exact natCard_mulAut_alternatingGroup_fin_five
  have hdvd_120 : Nat.card G ∣ 120 := hcard_autN ▸ hN_as.natCard_dvd_natCard_mulAut
  obtain ⟨k, hk⟩ := hdvd_60
  have hk_dvd : k ∣ 2 := by
    rw [hk] at hdvd_120
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 60)).mp hdvd_120
  have hk12 : k = 1 ∨ k = 2 := by
    have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk_dvd
    have hk_pos : 0 < k := by
      by_contra h0
      have : Nat.card G = 0 := by omega
      exact Nat.card_pos.ne' this
    omega
  rcases hk12 with rfl | rfl
  · have hN_idx1 : N.index = 1 := by
      have hlag := Subgroup.card_mul_index N
      rw [hcardN, hk] at hlag
      omega
    have hN_top : N = ⊤ := Subgroup.index_eq_one.mp hN_idx1
    exact Or.inl ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hN_top.symm)).trans eN⟩
  · let ψ : G →* Equiv.Perm (Fin 5) :=
      ((mulAutAlternatingGroupFinFiveMulEquiv.symm).toMonoidHom.comp
        (mulAutCongr eN).toMonoidHom).comp hN_as.conjHom
    have hψ_inj : Function.Injective ψ :=
      mulAutAlternatingGroupFinFiveMulEquiv.symm.injective.comp
        ((mulAutCongr eN).injective.comp hN_as.conjHom_injective)
    have hcard_S5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    let _ := Fintype.ofFinite G
    have hbij : Function.Bijective ψ := by
      refine (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk, hcard_S5]
    exact Or.inr ⟨MulEquiv.ofBijective ψ hbij⟩

private lemma one_div_nineteen_lt_elementOrderSumRatio_alt5 :
    (1 / 19 : ℝ) < (elementOrderSumRatio (alternatingGroup (Fin 5)) : ℝ) := by
  rw [elementOrderSumRatio_alternatingGroup_fin_five]
  norm_num

private lemma elementOrderSumRatio_perm5_lt_alt5 :
    elementOrderSumRatio (Equiv.Perm (Fin 5)) <
      elementOrderSumRatio (alternatingGroup (Fin 5)) := by
  rw [elementOrderSumRatio_perm_fin_five, elementOrderSumRatio_alternatingGroup_fin_five]
  norm_num

private lemma one_div_nineteen_lt_elementOrderProdRatio_alt5 :
    (1 / 19 : ℝ) < elementOrderProdRatio (alternatingGroup (Fin 5)) := by
  rw [elementOrderProdRatio_alternatingGroup_fin_five]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  let x : ℝ := (2 : ℝ) ^ (7 / 4 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) * (5 : ℝ) ^ (3 / 5 : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_pow : x ^ 60 = (2 : ℝ) ^ 105 * (3 : ℝ) ^ 40 * (5 : ℝ) ^ 36 := by
    simp only [x, mul_pow]
    have hp2 : ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ (60 : ℕ) = (2 : ℝ) ^ 105 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2]
      norm_num
    have hp3 : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (60 : ℕ) = (3 : ℝ) ^ 40 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
      norm_num
    have hp5 : ((5 : ℝ) ^ (3 / 5 : ℝ)) ^ (60 : ℕ) = (5 : ℝ) ^ 36 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h5]
      norm_num
    rw [hp2, hp3, hp5]
  have hx60_lt : x ^ 60 < (19 : ℝ) ^ 60 := by
    rw [hx_pow]
    norm_num
  have hx_lt : x < 19 :=
    (pow_lt_pow_iff_left₀ hx_pos.le (by norm_num) (by decide : 60 ≠ 0)).mp hx60_lt
  have hinv_eq :
      (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(3 / 5 : ℝ)) = x⁻¹ := by
    simp only [x, Real.rpow_neg h2, Real.rpow_neg h3, Real.rpow_neg h5, mul_inv]
  rw [one_div, hinv_eq]
  exact (inv_lt_inv₀ (by norm_num) hx_pos).mpr hx_lt

private lemma elementOrderProdRatio_perm5_lt_alt5 :
    elementOrderProdRatio (Equiv.Perm (Fin 5)) <
      elementOrderProdRatio (alternatingGroup (Fin 5)) := by
  rw [elementOrderProdRatio_perm_fin_five, elementOrderProdRatio_alternatingGroup_fin_five]
  have h2 : (2 : ℝ) ^ (-(17 / 8 : ℝ)) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h5 : (5 : ℝ) ^ (-(4 / 5 : ℝ)) < (5 : ℝ) ^ (-(3 / 5 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (-(4 / 5 : ℝ)) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) := by positivity
  calc (2 : ℝ) ^ (-(17 / 8 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(4 / 5 : ℝ))
      < (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(4 / 5 : ℝ)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2 h3_pos) h5_pos
    _ < (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(3 / 5 : ℝ)) :=
        mul_lt_mul_of_pos_left h5 (mul_pos h2_pos h3_pos)

section UniverseSolvability

universe u

/-- **CFSG solvability criterion above $A_5$ for $\psi''$**: every finite group $G$ satisfying
$\psi''(A_5) < \psi''(G)$ is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_five
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (alternatingGroup (Fin 5)) < elementOrderSumRatio G) :
    Group.IsSolvable G := by
  suffices hstrong : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H],
      Nat.card H = n →
      elementOrderSumRatio (alternatingGroup (Fin 5)) < elementOrderSumRatio H →
      Group.IsSolvable H from
    hstrong (Nat.card G) rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH
    by_contra hnsolv
    have hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → Group.IsSolvable (H ⧸ N) := by
      intro N _ hN_ne
      have hN_gt1 : 1 < Nat.card N := by
        by_contra hle
        exact hN_ne ((Subgroup.eq_bot_iff_card N).mpr (le_antisymm (not_lt.mp hle) Nat.card_pos))
      have hcard_mul : Nat.card N * Nat.card (H ⧸ N) = Nat.card H := by
        rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hQ_lt : Nat.card (H ⧸ N) < n := by
        have hQ_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      exact ih (Nat.card (H ⧸ N)) hQ_lt rfl
        (lt_trans hH (elementOrderSumRatio_lt_quotient hN_ne))
    have hgt19 : (1 / 19 : ℝ) < (elementOrderSumRatio H : ℝ) :=
      lt_trans one_div_nineteen_lt_elementOrderSumRatio_alt5 (by exact_mod_cast hH)
    obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt
      (by norm_num : (0 : ℝ) < 1 / 19) hgt19
    have hx_lt : (Subgroup.zpowers x).index < 19 := by
      have hxR : ((Subgroup.zpowers x).index : ℝ) < (19 : ℝ) := by
        simpa using hx
      exact_mod_cast hxR
    have hidx : (Subgroup.zpowers x).index ≤ 18 := Nat.lt_succ_iff.mp hx_lt
    rcases exists_mulEquiv_alt5_or_sym5_of_minimal_nonsolvable hnsolv hquot hidx with h | h
    · obtain ⟨e⟩ := h
      rw [elementOrderSumRatio_congr e] at hH
      exact (lt_irrefl _ hH).elim
    · obtain ⟨e⟩ := h
      rw [elementOrderSumRatio_congr e] at hH
      exact (lt_asymm hH elementOrderSumRatio_perm5_lt_alt5).elim

/-- **CFSG solvability criterion above $A_5$ for $l$**: every finite group $G$ satisfying
$l(A_5) < l(G)$ is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_five
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 5)) < elementOrderProdRatio G) :
    Group.IsSolvable G := by
  suffices hstrong : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H],
      Nat.card H = n →
      elementOrderProdRatio (alternatingGroup (Fin 5)) < elementOrderProdRatio H →
      Group.IsSolvable H from
    hstrong (Nat.card G) rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH
    by_contra hnsolv
    have hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → Group.IsSolvable (H ⧸ N) := by
      intro N _ hN_ne
      have hN_gt1 : 1 < Nat.card N := by
        by_contra hle
        exact hN_ne ((Subgroup.eq_bot_iff_card N).mpr (le_antisymm (not_lt.mp hle) Nat.card_pos))
      have hcard_mul : Nat.card N * Nat.card (H ⧸ N) = Nat.card H := by
        rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hQ_lt : Nat.card (H ⧸ N) < n := by
        have hQ_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      exact ih (Nat.card (H ⧸ N)) hQ_lt rfl
        (lt_trans hH (elementOrderProdRatio_lt_quotient hN_ne))
    have hgt19 : (1 / 19 : ℝ) < elementOrderProdRatio H :=
      lt_trans one_div_nineteen_lt_elementOrderProdRatio_alt5 hH
    obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderProdRatio_gt
      (by norm_num : (0 : ℝ) < 1 / 19) hgt19
    have hx_lt : (Subgroup.zpowers x).index < 19 := by
      have hxR : ((Subgroup.zpowers x).index : ℝ) < (19 : ℝ) := by
        simpa using hx
      exact_mod_cast hxR
    have hidx : (Subgroup.zpowers x).index ≤ 18 := Nat.lt_succ_iff.mp hx_lt
    rcases exists_mulEquiv_alt5_or_sym5_of_minimal_nonsolvable hnsolv hquot hidx with h | h
    · obtain ⟨e⟩ := h
      rw [elementOrderProdRatio_congr e] at hH
      exact (lt_irrefl _ hH).elim
    · obtain ⟨e⟩ := h
      rw [elementOrderProdRatio_congr e] at hH
      exact (lt_asymm hH elementOrderProdRatio_perm5_lt_alt5).elim

end UniverseSolvability

end SolvabilityAboveA5

end PaperLib.GroupTheory.OrderOfElement
