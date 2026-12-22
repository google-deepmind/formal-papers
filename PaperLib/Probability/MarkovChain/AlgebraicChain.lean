module

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.MarkovProcess.Lumpability
public import Mathlib.Algebra.MvPolynomial.Funext

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Algebraic Markov Chains, Tree Weights, Lumpability, and Polynomial Stationary Vectors

This module develops commutative-semiring Markov chain tree theory, algebraic strong lumpability,
and polynomial stationary vectors for parametric finite-state Markov chains under standard Lean
axioms:

1. **Commutative-semiring tree weights and Markov Chain Tree Theorem** (`Matrix.ringTreeWeightSum`,
   `Matrix.isStationaryMeasure_ringTreeWeightSum`, `RingHom.map_ringTreeWeightSum`): extending
   rooted in-arborescence weights (`Matrix.IsInArborescence`, `Matrix.ringArborescenceWeight`) to
   arbitrary commutative semirings via the Anantharam--Tsoucas functional-graph bijection,
   functorial under semiring homomorphisms and homogeneous of degree $|S| - 1$.
2. **Algebraic strong lumpability over semirings** (`ProbabilityTheory.IsRingStronglyLumpable`,
   `ProbabilityTheory.ringLumpedMatrix`, `ProbabilityTheory.ringLumpedDist`,
   `ProbabilityTheory.isRingStronglyLumpable_iff_exists_intertwine`,
   `ProbabilityTheory.isStationaryMeasure_ringLumpedDist`): generalizing Kemeny--Snell strong
   lumpability, deterministic kernel intertwining (`ProbabilityTheory.detKernel`), and pushforward
   stationarity to arbitrary additive monoids and semirings.
3. **Proportionality and primitive polynomial stationary vectors**
   (`Matrix.IsIrreducible.stationary_cross_mul_eq`, `MvPolynomial.stationary_cross_mul_eq_of_box`,
   `MvPolynomial.IsPrimitiveStationaryPoly`, `MvPolynomial.exists_isPrimitiveStationaryPoly`,
   `MvPolynomial.eq_of_isPrimitiveStationaryPoly`): cross-proportionality of stationary vectors for
   irreducible chains without probability normalization, identity-theorem propagation across open
   parameter boxes in $\mathbb{R}^m$, and existence and uniqueness of the primitive ($\gcd = 1$)
   integer-polynomial stationary vector.

## Main declarations

* `Matrix.ringArborescenceWeight`, `Matrix.ringTreeWeightSum`,
  `Matrix.ringTreeWeightSum_eq_treeWeightSum`, `RingHom.map_ringTreeWeightSum`,
  `Matrix.ringTreeWeightSum_smul`, `Matrix.isStationaryMeasure_ringTreeWeightSum`,
  `RingHom.map_isStationaryMeasure`.
* `ProbabilityTheory.IsRingStronglyLumpable`, `ProbabilityTheory.isRingStronglyLumpable_real_iff`,
  `ProbabilityTheory.ringLumpedMatrix`, `ProbabilityTheory.ringLumpedMatrix_apply_eq`,
  `ProbabilityTheory.mul_detKernel_eq_detKernel_mul_ringLumpedMatrix`,
  `ProbabilityTheory.ringLumpedMatrix_eq_of_intertwine`,
  `ProbabilityTheory.isRingStronglyLumpable_iff_exists_intertwine`,
  `ProbabilityTheory.ringLumpedDist`, `ProbabilityTheory.ringLumpedDist_eq_vecMul_detKernel`,
  `ProbabilityTheory.isStationaryMeasure_ringLumpedDist`,
  `ProbabilityTheory.isStationaryMeasure_ringLumpedDist_of_isRingStronglyLumpable`.
* `Matrix.IsIrreducible.stationary_cross_mul_eq`,
  `Matrix.IsIrreducible.exists_smul_eq_of_isStationaryMeasure`.
* `MvPolynomial.stationary_cross_mul_eq_of_box`, `MvPolynomial.IsPrimitiveStationaryPoly`,
  `MvPolynomial.exists_isPrimitiveStationaryPoly`, `MvPolynomial.eq_of_isPrimitiveStationaryPoly`.
* Concrete examples on `Fin 2` and `Fin 3`:
  `Matrix.isStationaryMeasure_ringTreeWeightSum_fin_two`,
  `Matrix.exists_not_isStationaryMeasure_ringTreeWeightSum_fin_two`,
  `ProbabilityTheory.exists_not_isRingStronglyLumpable_fin_two`,
  `ProbabilityTheory.exists_isRingStronglyLumpable_fin_three`,
  `Matrix.exists_not_stationary_cross_mul_eq_fin_two`,
  `MvPolynomial.isPrimitiveStationaryPoly_fin_two_witness`.

## References

* Yuhan Jiang, *The doubly asymmetric simple exclusion process, the colored Boolean process, and
  the restricted random growth model*, arXiv:2312.09427 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Commutative-semiring tree weights and Markov Chain Tree Theorem -/

namespace Matrix

section RingTreeWeights

variable {S R : Type*}

/-- Transition weight of a map $f : S \to S$ rooted at $r \in S$ over a commutative semiring $R$:
product of $P(x, f(x))$ over all non-root states $x \ne r$. -/
def ringArborescenceWeight [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (r : S) (f : S → S) : R :=
  ∏ x ∈ univ.erase r, P x (f x)

lemma ringArborescenceWeight_def [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (r : S) (f : S → S) :
    ringArborescenceWeight P r f = ∏ x ∈ univ.erase r, P x (f x) := rfl

/-- Over $\mathbb{R}$, `Matrix.ringArborescenceWeight` agrees with `Matrix.arborescenceWeight`. -/
lemma ringArborescenceWeight_eq_arborescenceWeight [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (r : S) (f : S → S) :
    ringArborescenceWeight P r f = arborescenceWeight P r f := by
  rw [ringArborescenceWeight_def, arborescenceWeight_def]

/-- Entrywise nonnegative transition weights yield nonnegative arborescence weights. -/
lemma ringArborescenceWeight_nonneg [Fintype S] [DecidableEq S] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {P : Matrix S S R} (hP : ∀ i j, 0 ≤ P i j)
    (r : S) (f : S → S) :
    0 ≤ ringArborescenceWeight P r f :=
  prod_nonneg fun x _ ↦ hP x (f x)

/-- Scaling $P$ by $c \in R$ scales every arborescence weight by $c^{|S| - 1}$. -/
lemma ringArborescenceWeight_smul [Fintype S] [DecidableEq S] [CommSemiring R]
    (c : R) (P : Matrix S S R) (r : S) (f : S → S) :
    ringArborescenceWeight (c • P) r f = c ^ (Fintype.card S - 1) * ringArborescenceWeight P r f :=
  by
  simp only [ringArborescenceWeight_def, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib,
    prod_const, card_erase_of_mem (mem_univ r), card_univ]

/-- Total weight $\tau_P(r) \in R$ of all rooted in-arborescences at $r \in S$ over a commutative
semiring $R$. -/
noncomputable def ringTreeWeightSum [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (r : S) : R := by
  classical
  exact ∑ f : {f : S → S // IsInArborescence r f}, ringArborescenceWeight P r f.val

lemma ringTreeWeightSum_def [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (r : S) :
    ringTreeWeightSum P r =
      let _ := Classical.decPred (IsInArborescence r)
      ∑ f : {f : S → S // IsInArborescence r f}, ringArborescenceWeight P r f.val := by
  classical
  unfold ringTreeWeightSum
  congr 1

/-- Over $\mathbb{R}$, `Matrix.ringTreeWeightSum` agrees with `Matrix.treeWeightSum`. -/
theorem ringTreeWeightSum_eq_treeWeightSum [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    ringTreeWeightSum P = treeWeightSum P := by
  ext r
  classical
  rw [ringTreeWeightSum_def, treeWeightSum_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact ringArborescenceWeight_eq_arborescenceWeight P r f.val

/-- Entrywise nonnegativity of $P$ implies nonnegativity of `Matrix.ringTreeWeightSum P`. -/
lemma ringTreeWeightSum_nonneg [Fintype S] [DecidableEq S] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {P : Matrix S S R} (hP : ∀ i j, 0 ≤ P i j) (r : S) :
    0 ≤ ringTreeWeightSum P r := by
  classical
  rw [ringTreeWeightSum_def]
  exact sum_nonneg fun f _ ↦ ringArborescenceWeight_nonneg hP r f.val

/-- Scalar homogeneity of degree $|S| - 1$ for `Matrix.ringTreeWeightSum`:
$\tau_{c P}(r) = c^{|S| - 1} \tau_P(r)$. -/
theorem ringTreeWeightSum_smul [Fintype S] [DecidableEq S] [CommSemiring R]
    (c : R) (P : Matrix S S R) (r : S) :
    ringTreeWeightSum (c • P) r = c ^ (Fintype.card S - 1) * ringTreeWeightSum P r := by
  classical
  rw [ringTreeWeightSum_def, ringTreeWeightSum_def, mul_sum]
  exact sum_congr rfl fun f _ ↦ ringArborescenceWeight_smul c P r f.val

end RingTreeWeights

end Matrix

namespace RingHom

/-- Ring homomorphisms commute with `Matrix.ringArborescenceWeight`. -/
lemma map_ringArborescenceWeight {S R R' : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] [CommSemiring R'] (φ : R →+* R') (P : Matrix S S R) (r : S)
    (f : S → S) :
    φ (Matrix.ringArborescenceWeight P r f) = Matrix.ringArborescenceWeight (P.map φ) r f := by
  simp only [Matrix.ringArborescenceWeight_def, map_prod, Matrix.map_apply]

/-- Functoriality of tree weight sums under semiring homomorphisms:
$\varphi(\tau_P(r)) = \tau_{\varphi(P)}(r)$. -/
theorem map_ringTreeWeightSum {S R R' : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] [CommSemiring R'] (φ : R →+* R') (P : Matrix S S R) (r : S) :
    φ (Matrix.ringTreeWeightSum P r) = Matrix.ringTreeWeightSum (P.map φ) r := by
  classical
  rw [Matrix.ringTreeWeightSum_def, Matrix.ringTreeWeightSum_def, map_sum]
  exact Finset.sum_congr rfl fun f _ ↦ φ.map_ringArborescenceWeight P r f.val

/-- Ring homomorphisms preserve stationary measures of matrices. -/
theorem map_isStationaryMeasure {S R R' : Type*} [Fintype S] [Semiring R] [Semiring R']
    (φ : R →+* R') {P : Matrix S S R} {π : S → R} (hπ : IsStationaryMeasure P π) :
    IsStationaryMeasure (P.map φ) (φ ∘ π) := by
  rw [isStationaryMeasure_iff] at hπ ⊢
  ext j
  rw [← RingHom.map_vecMul φ P π j, hπ]
  rfl

end RingHom

namespace Matrix

/-! #### Algebraic Anantharam--Tsoucas bijection over commutative semirings -/

section RingMarkovChainTree

variable {S : Type*}

private def RingIsCycleAt (j : S) (g : S → S) : Prop :=
  g j ≠ j ∧ (∃ m : ℕ, 1 ≤ m ∧ g^[m] j = j) ∧ (∀ x : S, ∃ k : ℕ, g^[k] x = j)

private lemma ring_iterate_update_eq_of_not_hit [DecidableEq S] {f : S → S} {a b : S} {x : S}
    {k : ℕ} (h : ∀ t < k, f^[t] x ≠ a) :
    (Function.update f a b)^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (Function.update f a b)^[k] x = f^[k] x := ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk]
    exact Function.update_of_ne (h k (Nat.lt_succ_self k)) b f

private lemma ring_exists_min_hit {f : S → S} {r x : S} (hx : ∃ k : ℕ, f^[k] x = r) :
    ∃ k : ℕ, f^[k] x = r ∧ ∀ t < k, f^[t] x ≠ r := by
  classical
  exact ⟨Nat.find hx, Nat.find_spec hx, fun t ht ↦ Nat.find_min hx ht⟩

private lemma ringIsCycleAt_update_left [DecidableEq S] {j i : S} (hij : i ≠ j) {f : S → S}
    (hf : IsInArborescence i f) :
    RingIsCycleAt j (Function.update f i j) := by
  have hgj_ne : Function.update f i j j ≠ j := by
    rw [Function.update_of_ne hij.symm]
    exact hf.ne_self_of_ne hij.symm
  obtain ⟨k, hfk, hkmin⟩ := ring_exists_min_hit (hf.2 j)
  have hgk : (Function.update f i j)^[k] j = i := by
    rw [ring_iterate_update_eq_of_not_hit hkmin, hfk]
  have hgret : (Function.update f i j)^[k + 1] j = j := by
    rw [Function.iterate_succ_apply', hgk, Function.update_self]
  refine ⟨hgj_ne, ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hgret⟩, fun x ↦ ?_⟩
  obtain ⟨n, hfn, hnmin⟩ := ring_exists_min_hit (hf.2 x)
  have hgn : (Function.update f i j)^[n] x = i := by
    rw [ring_iterate_update_eq_of_not_hit hnmin, hfn]
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hgn, Function.update_self]⟩

private lemma ringIsCycleAt_update_right [DecidableEq S] {j k : S} (hkj : k ≠ j) {h : S → S}
    (hh : IsInArborescence j h) :
    RingIsCycleAt j (Function.update h j k) := by
  have hgj : Function.update h j k j = k := Function.update_self j k h
  obtain ⟨n, hhn, hnmin⟩ := ring_exists_min_hit (hh.2 k)
  have hgn : (Function.update h j k)^[n] k = j := by
    rw [ring_iterate_update_eq_of_not_hit hnmin, hhn]
  have hgret : (Function.update h j k)^[n + 1] j = j := by
    rw [Function.iterate_succ_apply, hgj, hgn]
  refine ⟨hgj.symm ▸ hkj, ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hgret⟩, fun x ↦ ?_⟩
  obtain ⟨t, hht, htmin⟩ := ring_exists_min_hit (hh.2 x)
  exact ⟨t, by rw [ring_iterate_update_eq_of_not_hit htmin, hht]⟩

private lemma isInArborescence_update_self_of_ringIsCycleAt [DecidableEq S] {j : S} {g : S → S}
    (hg : RingIsCycleAt j g) :
    IsInArborescence j (Function.update g j j) := by
  refine ⟨Function.update_self j j g, fun x ↦ ?_⟩
  obtain ⟨k, hgk, hkmin⟩ := ring_exists_min_hit (hg.2.2 x)
  exact ⟨k, by rw [ring_iterate_update_eq_of_not_hit hkmin, hgk]⟩

private noncomputable def ringCyclePred {j : S} {g : S → S} (hg : RingIsCycleAt j g) : S :=
  g^[@Nat.find _ (Classical.decPred _) hg.2.1 - 1] j

private lemma ringCyclePred_spec [DecidableEq S] {j : S} {g : S → S} (hg : RingIsCycleAt j g) :
    ringCyclePred hg ≠ j ∧ g (ringCyclePred hg) = j ∧
      IsInArborescence (ringCyclePred hg)
        (Function.update g (ringCyclePred hg) (ringCyclePred hg)) := by
  set m := @Nat.find _ (Classical.decPred _) hg.2.1
  have hm : 1 ≤ m ∧ g^[m] j = j := @Nat.find_spec _ (Classical.decPred _) hg.2.1
  have hmmin : ∀ t, 1 ≤ t → t < m → g^[t] j ≠ j :=
    fun t ht1 htm hgj ↦ @Nat.find_min _ (Classical.decPred _) hg.2.1 t htm ⟨ht1, hgj⟩
  have hm2 : 2 ≤ m := by
    by_contra hm'; have hm1 : m = 1 := by omega
    rw [hm1, Function.iterate_one] at hm; exact hg.1 hm.2
  have hdef : ringCyclePred hg = g^[m - 1] j := rfl
  have hij : ringCyclePred hg ≠ j := hdef ▸ hmmin (m - 1) (by omega) (by omega)
  have hgi : g (ringCyclePred hg) = j := by
    rw [hdef]; simpa [← Function.iterate_succ_apply', show (m - 1) + 1 = m by omega] using hm.2
  have hreach : ∀ x : S, ∃ k : ℕ, g^[k] x = ringCyclePred hg := fun x ↦
    let ⟨k, hgk⟩ := hg.2.2 x
    ⟨k + (m - 1), by rw [add_comm, Function.iterate_add_apply, hgk, hdef]⟩
  refine ⟨hij, hgi, Function.update_self _ _ g, fun x ↦ ?_⟩
  obtain ⟨k, hgk, hkmin⟩ := ring_exists_min_hit (hreach x)
  exact ⟨k, by rw [ring_iterate_update_eq_of_not_hit hkmin, hgk]⟩

private lemma ringCyclePred_eq_of_reach {j : S} {g : S → S} (hg : RingIsCycleAt j g) {a : S}
    (hga : g a = j) (hreach : ∃ k : ℕ, g^[k] j = a) :
    ringCyclePred hg = a := by
  set m := @Nat.find _ (Classical.decPred _) hg.2.1
  have hm : 1 ≤ m ∧ g^[m] j = j := @Nat.find_spec _ (Classical.decPred _) hg.2.1
  have hmmin : ∀ t, 1 ≤ t → t < m → g^[t] j ≠ j :=
    fun t ht1 htm hgj ↦ @Nat.find_min _ (Classical.decPred _) hg.2.1 t htm ⟨ht1, hgj⟩
  obtain ⟨k, hgk, hkmin⟩ := ring_exists_min_hit hreach
  have hkm : k < m := by
    by_contra hkge; push Not at hkge
    exact hkmin (k - m) (by omega)
      (by rw [← hm.2, ← Function.iterate_add_apply, Nat.sub_add_cancel hkge, hgk])
  have hmk : m ≤ k + 1 := by
    by_contra hlt; push Not at hlt
    exact hmmin (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hlt
      (by rw [Function.iterate_succ_apply', hgk, hga])
  change g^[m - 1] j = a
  rw [show m - 1 = k by omega, hgk]

private noncomputable def ringCycleWeightSum {R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] (P : Matrix S S R) (j : S) : R := by
  classical
  exact ∑ g : {g : S → S // RingIsCycleAt j g}, (∏ x : S, P x (g.val x))

private lemma prod_update_eq_ringArborescenceWeight_mul {R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] (P : Matrix S S R) (a b : S) (f : S → S) :
    (∏ x : S, P x (Function.update f a b x)) = ringArborescenceWeight P a f * P a b := by
  rw [ringArborescenceWeight_def,
    ← mul_prod_erase univ (fun x ↦ P x ((Function.update f a b) x)) (mem_univ a),
    Function.update_self, mul_comm]
  exact congrArg (· * P a b) (prod_congr rfl fun x hx ↦
    by rw [Function.update_of_ne (ne_of_mem_erase hx)])

private lemma sum_ringCycle_eq_left {R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (j : S) :
    ringCycleWeightSum P j = ∑ i ∈ univ.erase j, ringTreeWeightSum P i * P i j := by
  classical
  unfold ringCycleWeightSum
  let L := Σ i : {i : S // i ≠ j}, {f : S → S // IsInArborescence i.val f}
  let C := {g : S → S // RingIsCycleAt j g}
  let e : L ≃ C :=
    { toFun := fun ⟨⟨i, hij⟩, ⟨f, hf⟩⟩ ↦ ⟨Function.update f i j, ringIsCycleAt_update_left hij hf⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨ringCyclePred hg, (ringCyclePred_spec hg).1⟩,
          ⟨Function.update g (ringCyclePred hg) (ringCyclePred hg),
            (ringCyclePred_spec hg).2.2⟩⟩
      left_inv := by
        rintro ⟨⟨i, hij⟩, ⟨f, hf⟩⟩
        have hg := ringIsCycleAt_update_left hij hf
        obtain ⟨k, hfk, hkmin⟩ := ring_exists_min_hit (hf.2 j)
        have hpred : ringCyclePred hg = i := ringCyclePred_eq_of_reach hg
          (Function.update_self i j f) ⟨k, by rw [ring_iterate_update_eq_of_not_hit hkmin, hfk]⟩
        have hf_eq : Function.update (Function.update f i j) (ringCyclePred hg)
            (ringCyclePred hg) = f := by
          ext x; rw [hpred, Function.update_idem]
          by_cases hxi : x = i
          · subst hxi; rw [Function.update_self, hf.1]
          · rw [Function.update_of_ne hxi]
        dsimp only
        refine Sigma.ext (Subtype.ext hpred) ?_
        have hsub : ∀ {a b : S} (hab : a = b) {u v : S → S} (huv : u = v)
            (hu : IsInArborescence a u) (hv : IsInArborescence b v),
            HEq (⟨u, hu⟩ : {f : S → S // IsInArborescence a f})
              (⟨v, hv⟩ : {f : S → S // IsInArborescence b f}) := by
          rintro a _ rfl u _ rfl hu hv; rfl
        exact hsub hpred hf_eq _ _
      right_inv := by
        rintro ⟨g, hg⟩; ext x; dsimp only; rw [Function.update_idem]
        by_cases hxi : x = ringCyclePred hg
        · subst hxi; rw [Function.update_self, (ringCyclePred_spec hg).2.1]
        · rw [Function.update_of_ne hxi] }
  have hsum : ∑ g : C, (∏ x : S, P x (g.val x)) = ∑ p : L, (∏ x : S, P x ((e p).val x)) :=
    (Fintype.sum_equiv e (fun p : L ↦ ∏ x : S, P x ((e p).val x))
      (fun g : C ↦ ∏ x : S, P x (g.val x)) (fun _ ↦ rfl)).symm
  have hinner (i : {i : S // i ≠ j}) :
      ∑ f : {f : S → S // IsInArborescence i.val f}, (∏ x : S, P x ((e ⟨i, f⟩).val x)) =
        ringTreeWeightSum P i.val * P i.val j := by
    rw [ringTreeWeightSum_def, sum_mul]
    exact sum_congr rfl fun ⟨f, _⟩ _ ↦
      prod_update_eq_ringArborescenceWeight_mul P i.val j f
  refine Eq.trans (by convert rfl) (hsum.trans ?_)
  rw [Fintype.sum_sigma, sum_congr rfl fun i _ ↦ hinner i]
  exact (Finset.sum_subtype (univ.erase j) (fun x ↦ by simp [mem_erase])
    (fun i ↦ ringTreeWeightSum P i * P i j)).symm

private lemma sum_ringCycle_eq_right {R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (P : Matrix S S R) (j : S) :
    ringCycleWeightSum P j = ∑ k ∈ univ.erase j, ringTreeWeightSum P j * P j k := by
  classical
  unfold ringCycleWeightSum
  let R' := {k : S // k ≠ j} × {h : S → S // IsInArborescence j h}
  let C := {g : S → S // RingIsCycleAt j g}
  let e : R' ≃ C :=
    { toFun := fun ⟨⟨k, hkj⟩, ⟨h, hh⟩⟩ ↦ ⟨Function.update h j k, ringIsCycleAt_update_right hkj hh⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨g j, hg.1⟩, ⟨Function.update g j j, isInArborescence_update_self_of_ringIsCycleAt hg⟩⟩
      left_inv := by
        rintro ⟨⟨k, hkj⟩, ⟨h, hh⟩⟩
        refine Prod.ext (Subtype.ext (Function.update_self j k h)) (Subtype.ext ?_)
        ext x; dsimp only; rw [Function.update_idem]
        by_cases hxj : x = j
        · subst hxj; rw [Function.update_self, hh.1]
        · rw [Function.update_of_ne hxj]
      right_inv := by
        rintro ⟨g, hg⟩; ext x; dsimp only; rw [Function.update_idem]
        by_cases hxj : x = j
        · subst hxj; rw [Function.update_self]
        · rw [Function.update_of_ne hxj] }
  have hsum : ∑ g : C, (∏ x : S, P x (g.val x)) = ∑ p : R', (∏ x : S, P x ((e p).val x)) :=
    (Fintype.sum_equiv e (fun p : R' ↦ ∏ x : S, P x ((e p).val x))
      (fun g : C ↦ ∏ x : S, P x (g.val x)) (fun _ ↦ rfl)).symm
  have hinner (k : {k : S // k ≠ j}) :
      ∑ h : {h : S → S // IsInArborescence j h}, (∏ x : S, P x ((e (k, h)).val x)) =
        ringTreeWeightSum P j * P j k.val := by
    rw [ringTreeWeightSum_def, sum_mul]
    exact sum_congr rfl fun ⟨h, _⟩ _ ↦
      prod_update_eq_ringArborescenceWeight_mul P j k.val h
  refine Eq.trans (by convert rfl) (hsum.trans ?_)
  rw [Fintype.sum_prod_type, sum_congr rfl fun k _ ↦ hinner k]
  exact (Finset.sum_subtype (univ.erase j) (fun x ↦ by simp [mem_erase])
    (fun k ↦ ringTreeWeightSum P j * P j k)).symm

/-- **Algebraic Markov Chain Tree Theorem**: for any matrix $P \in R^{S \times S}$ over a
commutative semiring $R$ whose rows each sum to $1$, the rooted in-arborescence weight sum
`Matrix.ringTreeWeightSum P` is a stationary measure for $P$. -/
theorem isStationaryMeasure_ringTreeWeightSum {R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {P : Matrix S S R} (hrow : ∀ i, ∑ j, P i j = 1) :
    IsStationaryMeasure P (ringTreeWeightSum P) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct]
  have hbal : ∑ i ∈ univ.erase j, ringTreeWeightSum P i * P i j =
      ∑ k ∈ univ.erase j, ringTreeWeightSum P j * P j k :=
    (sum_ringCycle_eq_left P j).symm.trans (sum_ringCycle_eq_right P j)
  have h1 : ringTreeWeightSum P j * P j j + ∑ i ∈ univ.erase j, ringTreeWeightSum P i * P i j =
      ∑ i : S, ringTreeWeightSum P i * P i j :=
    add_sum_erase univ (fun i ↦ ringTreeWeightSum P i * P i j) (mem_univ j)
  have h2 : ringTreeWeightSum P j * P j j + ∑ k ∈ univ.erase j, ringTreeWeightSum P j * P j k =
      ∑ k : S, ringTreeWeightSum P j * P j k :=
    add_sum_erase univ (fun k ↦ ringTreeWeightSum P j * P j k) (mem_univ j)
  calc ∑ i : S, ringTreeWeightSum P i * P i j
      = ringTreeWeightSum P j * P j j + ∑ i ∈ univ.erase j, ringTreeWeightSum P i * P i j :=
        h1.symm
    _ = ringTreeWeightSum P j * P j j + ∑ k ∈ univ.erase j, ringTreeWeightSum P j * P j k := by
        rw [hbal]
    _ = ∑ k : S, ringTreeWeightSum P j * P j k := h2
    _ = ringTreeWeightSum P j * ∑ k : S, P j k := (mul_sum ..).symm
    _ = ringTreeWeightSum P j := by rw [hrow j, mul_one]

end RingMarkovChainTree

end Matrix

/-! ### 2. Algebraic strong lumpability over commutative monoids and semirings -/

namespace ProbabilityTheory

section AlgebraicLumpability

variable {S SHat R : Type*}

/-- Strong lumpability of a matrix $M \in R^{S \times S}$ over an additive commutative monoid $R$
with respect to $\varphi : S \to \widehat{S}$: states in the same fiber of $\varphi$ have equal
summed transition weights into every fiber of $\varphi$. -/
def IsRingStronglyLumpable [Fintype S] [DecidableEq SHat] [AddCommMonoid R]
    (M : Matrix S S R) (φ : S → SHat) : Prop :=
  ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
    ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₁ t =
      ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₂ t

lemma isRingStronglyLumpable_def [Fintype S] [DecidableEq SHat] [AddCommMonoid R]
    (M : Matrix S S R) (φ : S → SHat) :
    IsRingStronglyLumpable M φ =
      ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
        ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₁ t =
          ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₂ t := rfl

lemma isRingStronglyLumpable_iff [Fintype S] [DecidableEq SHat] [AddCommMonoid R]
    (M : Matrix S S R) (φ : S → SHat) :
    IsRingStronglyLumpable M φ ↔
      ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
        ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₁ t =
          ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s₂ t := Iff.rfl

/-- Over $\mathbb{R}$, `ProbabilityTheory.IsRingStronglyLumpable` coincides with
`ProbabilityTheory.IsStronglyLumpable`. -/
theorem isRingStronglyLumpable_real_iff [Fintype S] [DecidableEq SHat]
    (M : Matrix S S ℝ) (φ : S → SHat) :
    IsRingStronglyLumpable M φ ↔ IsStronglyLumpable M φ := by
  rw [isRingStronglyLumpable_iff, isStronglyLumpable_iff]

section RingLumpedDefs

variable [Fintype S] [DecidableEq SHat]

/-- The zero matrix is strongly lumpable over any additive commutative monoid. -/
lemma isRingStronglyLumpable_zero [AddCommMonoid R] (φ : S → SHat) :
    IsRingStronglyLumpable (0 : Matrix S S R) φ :=
  fun _ _ _ _ ↦ by simp

/-- The identity matrix is strongly lumpable over any semiring. -/
lemma isRingStronglyLumpable_one [DecidableEq S] [Semiring R] (φ : S → SHat) :
    IsRingStronglyLumpable (1 : Matrix S S R) φ := by
  intro s₁ s₂ hφ y
  have hrow (s : S) : ∑ t ∈ univ.filter (fun t ↦ φ t = y), (1 : Matrix S S R) s t =
      if φ s = y then 1 else 0 := by
    rw [sum_filter,
      sum_eq_single s (fun t _ hts ↦ by simp [Matrix.one_apply_ne hts.symm]) (by simp)]
    simp
  rw [hrow s₁, hrow s₂, hφ]

/-- Additivity of `ProbabilityTheory.IsRingStronglyLumpable`. -/
lemma IsRingStronglyLumpable.add [AddCommMonoid R] {M₁ M₂ : Matrix S S R} {φ : S → SHat}
    (h₁ : IsRingStronglyLumpable M₁ φ) (h₂ : IsRingStronglyLumpable M₂ φ) :
    IsRingStronglyLumpable (M₁ + M₂) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.add_apply, sum_add_distrib, h₁ s₁ s₂ hφ y, h₂ s₁ s₂ hφ y]

/-- Negation preserves `ProbabilityTheory.IsRingStronglyLumpable`. -/
lemma IsRingStronglyLumpable.neg [AddCommGroup R] {M : Matrix S S R} {φ : S → SHat}
    (hM : IsRingStronglyLumpable M φ) : IsRingStronglyLumpable (-M) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.neg_apply, sum_neg_distrib, hM s₁ s₂ hφ y]

/-- Subtraction preserves `ProbabilityTheory.IsRingStronglyLumpable`. -/
lemma IsRingStronglyLumpable.sub [AddCommGroup R] {M₁ M₂ : Matrix S S R} {φ : S → SHat}
    (h₁ : IsRingStronglyLumpable M₁ φ) (h₂ : IsRingStronglyLumpable M₂ φ) :
    IsRingStronglyLumpable (M₁ - M₂) φ := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Scalar multiples preserve `ProbabilityTheory.IsRingStronglyLumpable`. -/
lemma IsRingStronglyLumpable.smul [Semiring R] {M : Matrix S S R} {φ : S → SHat}
    (hM : IsRingStronglyLumpable M φ) (c : R) : IsRingStronglyLumpable (c • M) φ :=
  fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hM s₁ s₂ hφ y]

/-- Additive monoid homomorphisms preserve `ProbabilityTheory.IsRingStronglyLumpable`. -/
lemma IsRingStronglyLumpable.map [AddCommMonoid R] {R' : Type*} [AddCommMonoid R']
    (f : R →+ R') {M : Matrix S S R} {φ : S → SHat} (hM : IsRingStronglyLumpable M φ) :
    IsRingStronglyLumpable (M.map f) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.map_apply, ← map_sum, hM s₁ s₂ hφ y]

/-- Quotient (lumped) matrix on $\widehat{S}$ induced by $M \in R^{S \times S}$ and a surjection
$\varphi : S \to \widehat{S}$. Under `ProbabilityTheory.IsRingStronglyLumpable M φ`, it is
independent of fiber representatives (`ProbabilityTheory.ringLumpedMatrix_apply_eq`). -/
noncomputable def ringLumpedMatrix [AddCommMonoid R] (M : Matrix S S R) (φ : S → SHat)
    (hφ : Function.Surjective φ) : Matrix SHat SHat R :=
  fun x y ↦ ∑ t ∈ univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t

lemma ringLumpedMatrix_def [AddCommMonoid R] (M : Matrix S S R) (φ : S → SHat)
    (hφ : Function.Surjective φ) :
    ringLumpedMatrix M φ hφ =
      fun x y ↦ ∑ t ∈ univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t := rfl

lemma ringLumpedMatrix_apply [AddCommMonoid R] (M : Matrix S S R) (φ : S → SHat)
    (hφ : Function.Surjective φ) (x y : SHat) :
    ringLumpedMatrix M φ hφ x y =
      ∑ t ∈ univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t := rfl

/-- Representative independence of `ProbabilityTheory.ringLumpedMatrix` under
`ProbabilityTheory.IsRingStronglyLumpable`. -/
theorem ringLumpedMatrix_apply_eq [AddCommMonoid R] {M : Matrix S S R} {φ : S → SHat}
    (hL : IsRingStronglyLumpable M φ) (hφ : Function.Surjective φ) {s : S} {x : SHat}
    (hs : φ s = x) (y : SHat) :
    ringLumpedMatrix M φ hφ x y = ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s t :=
  hL (hφ.hasRightInverse.choose x) s ((hφ.hasRightInverse.choose_spec x).trans hs.symm) y

/-- Over $\mathbb{R}$, `ProbabilityTheory.ringLumpedMatrix` coincides with
`ProbabilityTheory.lumpedMatrix`. -/
lemma ringLumpedMatrix_real_eq_lumpedMatrix (M : Matrix S S ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) :
    ringLumpedMatrix M φ hφ = lumpedMatrix M φ hφ := by
  ext x y; rw [ringLumpedMatrix_apply, lumpedMatrix_apply]

/-- Additive monoid homomorphisms commute with `ProbabilityTheory.ringLumpedMatrix`. -/
lemma ringLumpedMatrix_map [AddCommMonoid R] {R' : Type*} [AddCommMonoid R'] (f : R →+ R')
    (M : Matrix S S R) (φ : S → SHat) (hφ : Function.Surjective φ) :
    ringLumpedMatrix (M.map f) φ hφ = (ringLumpedMatrix M φ hφ).map f := by
  ext x y; simp only [ringLumpedMatrix_apply, Matrix.map_apply, map_sum]

/-- Pushforward (lumped) vector $\widehat{\pi}(y) = \sum_{s : \varphi(s) = y} \pi(s)$ over an
additive commutative monoid $R$. -/
def ringLumpedDist [AddCommMonoid R] (π : S → R) (φ : S → SHat) (y : SHat) : R :=
  ∑ s ∈ univ.filter (fun s ↦ φ s = y), π s

lemma ringLumpedDist_def [AddCommMonoid R] (π : S → R) (φ : S → SHat) :
    ringLumpedDist π φ = fun y ↦ ∑ s ∈ univ.filter (fun s ↦ φ s = y), π s := rfl

@[simp, grind =]
lemma ringLumpedDist_apply [AddCommMonoid R] (π : S → R) (φ : S → SHat) (y : SHat) :
    ringLumpedDist π φ y = ∑ s ∈ univ.filter (fun s ↦ φ s = y), π s := rfl

/-- Over $\mathbb{R}$, `ProbabilityTheory.ringLumpedDist` coincides with
`ProbabilityTheory.lumpedDist`. -/
lemma ringLumpedDist_real_eq_lumpedDist (π : S → ℝ) (φ : S → SHat) :
    ringLumpedDist π φ = lumpedDist π φ := by
  ext y; rw [ringLumpedDist_apply, lumpedDist_apply]

/-- Matrix-vector form of the algebraic pushforward:
`ringLumpedDist π φ = π ᵥ* detKernel (R := R) φ`. -/
theorem ringLumpedDist_eq_vecMul_detKernel [Semiring R] (π : S → R) (φ : S → SHat) :
    ringLumpedDist π φ = π ᵥ* detKernel (R := R) φ := by
  ext y
  rw [ringLumpedDist_apply, Matrix.vecMul, dotProduct, sum_filter]
  exact sum_congr rfl fun s _ ↦ by rw [detKernel_apply]; split_ifs <;> simp

/-- Product of two strongly lumpable matrices over a semiring is strongly lumpable. -/
theorem IsRingStronglyLumpable.mul [Semiring R] {M₁ M₂ : Matrix S S R} {φ : S → SHat}
    (h₁ : IsRingStronglyLumpable M₁ φ) (h₂ : IsRingStronglyLumpable M₂ φ) :
    IsRingStronglyLumpable (M₁ * M₂) φ := by
  intro s₁ s₂ hφ y
  have hsum (s : S) : ∑ t ∈ univ.filter (fun t ↦ φ t = y), (M₁ * M₂) s t =
      ∑ z ∈ univ.image φ, ∑ u ∈ univ.filter (fun u ↦ φ u = z),
        M₁ s u * ∑ t ∈ univ.filter (fun t ↦ φ t = y), M₂ u t := by
    simp_rw [Matrix.mul_apply, mul_sum]; rw [sum_comm]
    rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ.image φ)
      (fun u _ ↦ mem_image_of_mem φ (mem_univ u))]
  rw [hsum s₁, hsum s₂]
  refine sum_congr rfl fun z hz ↦ ?_
  obtain ⟨u₀, -, hu₀⟩ := mem_image.mp hz
  have hconst (s : S) : ∑ u ∈ univ.filter (fun u ↦ φ u = z),
      M₁ s u * ∑ t ∈ univ.filter (fun t ↦ φ t = y), M₂ u t =
      (∑ u ∈ univ.filter (fun u ↦ φ u = z), M₁ s u) *
        ∑ t ∈ univ.filter (fun t ↦ φ t = y), M₂ u₀ t := by
    rw [sum_mul]
    exact sum_congr rfl fun u hu ↦ by
      rw [h₂ u u₀ ((mem_filter.mp hu).2.trans hu₀.symm) y]
  rw [hconst s₁, hconst s₂, h₁ s₁ s₂ hφ z]

/-- Natural-number powers preserve algebraic strong lumpability over a semiring. -/
theorem IsRingStronglyLumpable.pow [DecidableEq S] [Semiring R] {M : Matrix S S R}
    {φ : S → SHat} (hL : IsRingStronglyLumpable M φ) (n : ℕ) :
    IsRingStronglyLumpable (M ^ n) φ := by
  induction n with
  | zero => rw [pow_zero]; exact isRingStronglyLumpable_one φ
  | succ n ih => rw [pow_succ]; exact ih.mul hL

end RingLumpedDefs

section RingIntertwining

private lemma ring_mul_detKernel_apply [Fintype S] [DecidableEq SHat] [Semiring R]
    (M : Matrix S S R) (φ : S → SHat) (s : S) (y : SHat) :
    (M * detKernel (R := R) φ) s y = ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s t := by
  rw [Matrix.mul_apply, sum_filter]
  exact sum_congr rfl fun t _ ↦ by rw [detKernel_apply]; split_ifs <;> simp

private lemma ring_detKernel_mul_apply [Fintype SHat] [DecidableEq SHat] [Semiring R]
    (φ : S → SHat) (MHat : Matrix SHat SHat R) (s : S) (y : SHat) :
    (detKernel (R := R) φ * MHat) s y = MHat (φ s) y := by
  rw [Matrix.mul_apply,
    sum_eq_single (φ s) (fun z _ hzs ↦ by simp [detKernel_apply, hzs.symm]) (by simp)]
  simp [detKernel_apply]

variable [Fintype S] [Fintype SHat] [DecidableEq SHat]

/-- **Algebraic Kemeny--Snell intertwining identity**:
$M \Phi_\varphi = \Phi_\varphi \widehat{M}$ over any semiring $R$. -/
theorem mul_detKernel_eq_detKernel_mul_ringLumpedMatrix [Semiring R] {M : Matrix S S R}
    {φ : S → SHat} (hL : IsRingStronglyLumpable M φ) (hφ : Function.Surjective φ) :
    M * detKernel (R := R) φ = detKernel (R := R) φ * ringLumpedMatrix M φ hφ := by
  ext s y
  rw [ring_mul_detKernel_apply, ring_detKernel_mul_apply, ringLumpedMatrix_apply_eq hL hφ rfl y]

/-- Uniqueness of the intertwined quotient matrix over any semiring $R$ when $\varphi$ is
surjective. -/
theorem ringLumpedMatrix_eq_of_intertwine [Semiring R] {M : Matrix S S R}
    {MHat : Matrix SHat SHat R} {φ : S → SHat} (hφ : Function.Surjective φ)
    (hI : M * detKernel (R := R) φ = detKernel (R := R) φ * MHat) :
    ringLumpedMatrix M φ hφ = MHat := by
  ext x y
  set s := hφ.hasRightInverse.choose x
  have h := congrFun (congrFun hI s) y
  rw [ring_mul_detKernel_apply, ring_detKernel_mul_apply, hφ.hasRightInverse.choose_spec x] at h
  exact h

/-- **Intertwining characterization of algebraic strong lumpability** over any semiring $R$:
$M$ is strongly lumpable for $\varphi$ iff $\exists \widehat{M},\ M \Phi_\varphi = \Phi_\varphi
\widehat{M}$. -/
theorem isRingStronglyLumpable_iff_exists_intertwine [Semiring R] (M : Matrix S S R)
    (φ : S → SHat) :
    IsRingStronglyLumpable M φ ↔
      ∃ MHat : Matrix SHat SHat R, M * detKernel (R := R) φ = detKernel (R := R) φ * MHat := by
  classical
  refine ⟨fun hL ↦ ?_, fun ⟨MHat, hI⟩ s₁ s₂ hφ y ↦ ?_⟩
  · let MHat : Matrix SHat SHat R := fun x y ↦ if hx : ∃ s, φ s = x then
      ∑ t ∈ univ.filter (fun t ↦ φ t = y), M hx.choose t else 0
    refine ⟨MHat, Matrix.ext fun s y ↦ ?_⟩
    rw [ring_mul_detKernel_apply, ring_detKernel_mul_apply]
    have hx : ∃ u, φ u = φ s := ⟨s, rfl⟩
    change ∑ t ∈ univ.filter (fun t ↦ φ t = y), M s t =
      if hx : ∃ u, φ u = φ s then
        ∑ t ∈ univ.filter (fun t ↦ φ t = y), M hx.choose t else 0
    rw [dite_eq_left hx]
    exact hL s hx.choose hx.choose_spec.symm y
  · have h₁ := congrFun (congrFun hI s₁) y
    have h₂ := congrFun (congrFun hI s₂) y
    rw [ring_mul_detKernel_apply, ring_detKernel_mul_apply] at h₁ h₂
    rw [h₁, h₂, hφ]

/-- Lumping preserves row-stochasticity over any ordered semiring. -/
theorem isStochasticMatrix_ringLumpedMatrix [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {P : Matrix S S R} (hP : IsStochasticMatrix P) (φ : S → SHat) (hφ : Function.Surjective φ) :
    IsStochasticMatrix (ringLumpedMatrix P φ hφ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ sum_nonneg fun t _ ↦ hP.nonneg _ t, fun x ↦ ?_⟩
  simp only [ringLumpedMatrix_apply]
  rw [sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ) (fun _ _ ↦ mem_univ _)]
  exact hP.row_sum _

/-- Total mass is preserved under `ProbabilityTheory.ringLumpedDist`. -/
lemma sum_ringLumpedDist [AddCommMonoid R] (π : S → R) (φ : S → SHat) :
    ∑ y : SHat, ringLumpedDist π φ y = ∑ s : S, π s := by
  simp only [ringLumpedDist_apply]
  rw [sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ) (fun _ _ ↦ mem_univ _)]

/-- Pushforward action intertwining over any semiring $R$:
`ringLumpedDist π φ ᵥ* ringLumpedMatrix M φ hφ = ringLumpedDist (π ᵥ* M) φ`. -/
theorem vecMul_ringLumpedMatrix [Semiring R] {M : Matrix S S R} {φ : S → SHat}
    (hL : IsRingStronglyLumpable M φ) (hφ : Function.Surjective φ) (π : S → R) :
    ringLumpedDist π φ ᵥ* ringLumpedMatrix M φ hφ = ringLumpedDist (π ᵥ* M) φ := by
  rw [ringLumpedDist_eq_vecMul_detKernel, ringLumpedDist_eq_vecMul_detKernel,
    Matrix.vecMul_vecMul, ← mul_detKernel_eq_detKernel_mul_ringLumpedMatrix hL hφ,
    ← Matrix.vecMul_vecMul]

/-- Pushforward of a stationary measure under any kernel intertwining identity
$M \Phi_\varphi = \Phi_\varphi \widehat{M}$ over a semiring $R$. -/
theorem isStationaryMeasure_ringLumpedDist [Semiring R] {M : Matrix S S R}
    {MHat : Matrix SHat SHat R} {φ : S → SHat}
    (hI : M * detKernel (R := R) φ = detKernel (R := R) φ * MHat)
    {π : S → R} (hπ : IsStationaryMeasure M π) :
    IsStationaryMeasure MHat (ringLumpedDist π φ) := by
  rw [isStationaryMeasure_iff] at hπ ⊢
  rw [ringLumpedDist_eq_vecMul_detKernel, Matrix.vecMul_vecMul, ← hI,
    ← Matrix.vecMul_vecMul, hπ]

/-- Pushforward of a stationary measure under `ProbabilityTheory.IsRingStronglyLumpable` and
surjective $\varphi$ is stationary for `ProbabilityTheory.ringLumpedMatrix`. -/
theorem isStationaryMeasure_ringLumpedDist_of_isRingStronglyLumpable [Semiring R]
    {M : Matrix S S R} {φ : S → SHat} (hL : IsRingStronglyLumpable M φ)
    (hφ : Function.Surjective φ) {π : S → R} (hπ : IsStationaryMeasure M π) :
    IsStationaryMeasure (ringLumpedMatrix M φ hφ) (ringLumpedDist π φ) :=
  isStationaryMeasure_ringLumpedDist (mul_detKernel_eq_detKernel_mul_ringLumpedMatrix hL hφ) hπ

end RingIntertwining

end AlgebraicLumpability

end ProbabilityTheory

/-! ### 3. Irreducible cross-proportionality and primitive polynomial stationary vectors -/

namespace Matrix

section IrreducibleProportionality

variable {S : Type*} [Fintype S]

/-- Every two stationary vectors $\pi_1, \pi_2 : S \to \mathbb{R}$ (without nonnegativity or
probability normalization) of an irreducible row-stochastic real matrix are cross-proportional:
$\pi_1(x)\,\pi_2(y) = \pi_2(x)\,\pi_1(y)$ for all $x, y \in S$. -/
theorem IsIrreducible.stationary_cross_mul_eq {P : Matrix S S ℝ} {π₁ π₂ : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (h₁ : IsStationaryMeasure P π₁) (h₂ : IsStationaryMeasure P π₂) :
    ∀ x y : S, π₁ x * π₂ y = π₂ x * π₁ y := by
  cases isEmpty_or_nonempty S with
  | inl hempty => exact fun x ↦ isEmptyElim x
  | inr hne =>
    obtain ⟨r, -, u, hu, huP⟩ := hIrr.transpose.exists_mulVec_eq_smul
    have h1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
      ext x; simp [mulVec, dotProduct, hP.row_sum x]
    have hpair := dotProduct_mulVec u P (fun _ : S ↦ (1 : ℝ))
    rw [← mulVec_transpose, huP, h1, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hpair
    have hu1 : 0 < u ⬝ᵥ (fun _ : S ↦ (1 : ℝ)) :=
      Finset.sum_pos (fun x _ ↦ by simpa using hu x) Finset.univ_nonempty
    have hr : r = 1 := mul_right_cancel₀ hu1.ne' hpair.symm
    rw [hr] at huP
    have hm₁ : Pᵀ *ᵥ π₁ = (1 : ℝ) • π₁ := by
      rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₁).mp h₁
    have hm₂ : Pᵀ *ᵥ π₂ = (1 : ℝ) • π₂ := by
      rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₂).mp h₂
    obtain ⟨c₁, rfl⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hu huP hm₁
    obtain ⟨c₂, rfl⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hu huP hm₂
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- If $\pi_1 \ge 0$ is a nonzero stationary vector of an irreducible real matrix $P$, then
$\pi_1 > 0$ everywhere and every stationary vector $\pi_2$ is a scalar multiple $\pi_2 = c \cdot
\pi_1$. -/
theorem IsIrreducible.exists_smul_eq_of_isStationaryMeasure {P : Matrix S S ℝ} {π₁ π₂ : S → ℝ}
    (hIrr : P.IsIrreducible) (h₁ : IsStationaryMeasure P π₁) (hnn₁ : 0 ≤ π₁) (hne₁ : π₁ ≠ 0)
    (h₂ : IsStationaryMeasure P π₂) :
    (∀ x, 0 < π₁ x) ∧ ∃ c : ℝ, π₂ = c • π₁ := by
  have hm₁ : Pᵀ *ᵥ π₁ = (1 : ℝ) • π₁ := by
    rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₁).mp h₁
  have hm₂ : Pᵀ *ᵥ π₂ = (1 : ℝ) • π₂ := by
    rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₂).mp h₂
  have hpos₁ : ∀ x, 0 < π₁ x := hIrr.transpose.pos_of_mulVec_eq_smul hnn₁ hne₁ hm₁
  exact ⟨hpos₁, hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hpos₁ hm₁ hm₂⟩

end IrreducibleProportionality

end Matrix

namespace MvPolynomial

section PolynomialStationary

variable {S : Type*} [Fintype S] {m : ℕ}

private lemma eq_of_eval_box {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    {p q : MvPolynomial (Fin m) ℚ}
    (h : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      MvPolynomial.aeval x p = MvPolynomial.aeval x q) :
    p = q := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (FaithfulSMul.algebraMap_injective ℚ ℝ)
  refine MvPolynomial.funext_set (fun i ↦ Set.Ioo (a i) (b i))
    (fun i ↦ Set.Ioo_infinite (hab i)) fun x hx ↦ ?_
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def,
    ← MvPolynomial.aeval_def]
  exact h x fun i ↦ Set.mem_Ioo.mp (hx i (Set.mem_univ i))

/-- **Multivariate-polynomial cross-proportionality on open boxes**: if a rational-polynomial
matrix $P \in \mathbb{Q}[X_1, \dots, X_m]^{S \times S}$ evaluates to an irreducible row-stochastic
real matrix on every point of a nonempty open box $\prod_i (a_i, b_i) \subseteq \mathbb{R}^m$,
then any two polynomial stationary vectors $\pi_1, \pi_2 : S \to \mathbb{Q}[X_1, \dots, X_m]$
satisfy $\pi_1(s_1)\,\pi_2(s_2) = \pi_2(s_1)\,\pi_1(s_2)$ identically as polynomials. -/
theorem stationary_cross_mul_eq_of_box {P : Matrix S S (MvPolynomial (Fin m) ℚ)}
    {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    (hst : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      IsStochasticMatrix (P.map (MvPolynomial.aeval x)))
    (hIrr : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      (P.map (MvPolynomial.aeval x)).IsIrreducible)
    {π₁ π₂ : S → MvPolynomial (Fin m) ℚ}
    (h₁ : IsStationaryMeasure P π₁) (h₂ : IsStationaryMeasure P π₂) :
    ∀ s₁ s₂ : S, π₁ s₁ * π₂ s₂ = π₂ s₁ * π₁ s₂ := by
  intro s₁ s₂
  refine eq_of_eval_box hab fun x hx ↦ ?_
  let φ : MvPolynomial (Fin m) ℚ →+* ℝ := (MvPolynomial.aeval x).toRingHom
  have hφ₁ : IsStationaryMeasure (P.map φ) (φ ∘ π₁) := φ.map_isStationaryMeasure h₁
  have hφ₂ : IsStationaryMeasure (P.map φ) (φ ∘ π₂) := φ.map_isStationaryMeasure h₂
  have hcross := (hIrr x hx).stationary_cross_mul_eq (hst x hx) hφ₁ hφ₂ s₁ s₂
  simpa only [map_mul, φ, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] using hcross

/-- An integer-polynomial vector $\pi : S \to \mathbb{Z}[X_1, \dots, X_m]$ is a *primitive
stationary polynomial vector* for $P$ normalized to be positive at $x_0 \in \mathbb{R}^m$ if:
1. its image in $\mathbb{Q}[X_1, \dots, X_m]$ is stationary for $P$,
2. $\pi$ is primitive ($\gcd_{s \in S} \pi(s) = 1$, i.e., every common divisor in
   $\mathbb{Z}[X_1, \dots, X_m]$ is a unit), and
3. every component evaluates strictly positively at $x_0$. -/
def IsPrimitiveStationaryPoly (P : Matrix S S (MvPolynomial (Fin m) ℚ))
    (x₀ : Fin m → ℝ) (π : S → MvPolynomial (Fin m) ℤ) : Prop :=
  IsStationaryMeasure P (fun s ↦ (π s).map (algebraMap ℤ ℚ)) ∧
    (∀ d : MvPolynomial (Fin m) ℤ, (∀ s, d ∣ π s) → IsUnit d) ∧
    ∀ s, 0 < MvPolynomial.eval x₀ ((π s).map (algebraMap ℤ ℝ))

lemma isPrimitiveStationaryPoly_def (P : Matrix S S (MvPolynomial (Fin m) ℚ))
    (x₀ : Fin m → ℝ) (π : S → MvPolynomial (Fin m) ℤ) :
    IsPrimitiveStationaryPoly P x₀ π =
      (IsStationaryMeasure P (fun s ↦ (π s).map (algebraMap ℤ ℚ)) ∧
        (∀ d : MvPolynomial (Fin m) ℤ, (∀ s, d ∣ π s) → IsUnit d) ∧
        ∀ s, 0 < MvPolynomial.eval x₀ ((π s).map (algebraMap ℤ ℝ))) := rfl

lemma isPrimitiveStationaryPoly_iff (P : Matrix S S (MvPolynomial (Fin m) ℚ))
    (x₀ : Fin m → ℝ) (π : S → MvPolynomial (Fin m) ℤ) :
    IsPrimitiveStationaryPoly P x₀ π ↔
      IsStationaryMeasure P (fun s ↦ (π s).map (algebraMap ℤ ℚ)) ∧
        (∀ d : MvPolynomial (Fin m) ℤ, (∀ s, d ∣ π s) → IsUnit d) ∧
        ∀ s, 0 < MvPolynomial.eval x₀ ((π s).map (algebraMap ℤ ℝ)) := Iff.rfl

private lemma algebraMap_int_rat_real :
    (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
  RingHom.ext_int _ _

private lemma eval_map_int_real (x : Fin m → ℝ) (p : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.eval x (p.map (algebraMap ℤ ℝ)) =
      MvPolynomial.aeval x (p.map (algebraMap ℤ ℚ)) := by
  rw [← algebraMap_int_rat_real, ← MvPolynomial.map_map, MvPolynomial.eval_map,
    ← MvPolynomial.aeval_def]

omit [Fintype S] in
private lemma clear_denominators_mvPoly [Finite S] (τ : S → MvPolynomial (Fin m) ℚ) :
    ∃ (D : ℕ) (τInt : S → MvPolynomial (Fin m) ℤ), 0 < D ∧
      ∀ s : S, (τInt s).map (algebraMap ℤ ℚ) = MvPolynomial.C (D : ℚ) * τ s := by
  classical
  let _ := Fintype.ofFinite S
  let D : ℕ := ∏ s : S, ∏ e ∈ (τ s).support, ((τ s).coeff e).den
  have hDpos : 0 < D := prod_pos fun s _ ↦ prod_pos fun e _ ↦ ((τ s).coeff e).pos
  have hdvd (s : S) {e : Fin m →₀ ℕ} (he : e ∈ (τ s).support) :
      ((τ s).coeff e).den ∣ D :=
    dvd_trans (dvd_prod_of_mem (fun x ↦ ((τ s).coeff x).den) he)
      (dvd_prod_of_mem (fun u ↦ ∏ x ∈ (τ u).support, ((τ u).coeff x).den) (mem_univ s))
  let τInt : S → MvPolynomial (Fin m) ℤ := fun s ↦
    ∑ e ∈ (τ s).support,
      MvPolynomial.monomial e (((τ s).coeff e).num * ((D / ((τ s).coeff e).den : ℕ) : ℤ))
  refine ⟨D, τInt, hDpos, fun s ↦ ?_⟩
  rw [MvPolynomial.as_sum (τ s), MvPolynomial.C_mul', Finset.smul_sum]
  simp only [τInt, map_sum, MvPolynomial.map_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
    eq_intCast, Int.cast_mul, Int.cast_natCast]
  refine sum_congr rfl fun e he ↦ congrArg (MvPolynomial.monomial e) ?_
  have hden_ne : (((τ s).coeff e).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((τ s).coeff e).pos.ne'
  have hdiv : ((D / ((τ s).coeff e).den : ℕ) : ℚ) =
      (D : ℚ) / (((τ s).coeff e).den : ℚ) := by
    rw [Nat.cast_div (hdvd s he) hden_ne]
  rw [hdiv]
  calc (((τ s).coeff e).num : ℚ) * ((D : ℚ) / (((τ s).coeff e).den : ℚ))
      = (D : ℚ) * ((((τ s).coeff e).num : ℚ) / (((τ s).coeff e).den : ℚ)) := by ring
    _ = (D : ℚ) * (τ s).coeff e := by rw [Rat.num_div_den]

/-- **Existence of the primitive integer-polynomial stationary vector**: if $P$ is a rational
multivariate-polynomial matrix on a nonempty finite state space $S$ whose evaluations are
stochastic and irreducible throughout an open box around $x_0 \in \mathbb{R}^m$, then there exists
a primitive integer-polynomial stationary vector $\pi : S \to \mathbb{Z}[X_1, \dots, X_m]$
strictly positive at $x_0$. -/
theorem exists_isPrimitiveStationaryPoly [Nonempty S]
    {P : Matrix S S (MvPolynomial (Fin m) ℚ)} {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    (hst : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      IsStochasticMatrix (P.map (MvPolynomial.aeval x)))
    (hIrr : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      (P.map (MvPolynomial.aeval x)).IsIrreducible)
    {x₀ : Fin m → ℝ} (hx₀ : ∀ i, a i < x₀ i ∧ x₀ i < b i) :
    ∃ π : S → MvPolynomial (Fin m) ℤ, IsPrimitiveStationaryPoly P x₀ π := by
  classical
  have hrow : ∀ i : S, ∑ j : S, P i j = 1 := fun i ↦ eq_of_eval_box hab fun x hx ↦ by
    simpa only [map_sum, map_one, Matrix.map_apply] using (hst x hx).row_sum i
  let τ : S → MvPolynomial (Fin m) ℚ := Matrix.ringTreeWeightSum P
  have hτstat : IsStationaryMeasure P τ := Matrix.isStationaryMeasure_ringTreeWeightSum hrow
  have hτpos : ∀ s : S, 0 < MvPolynomial.aeval x₀ (τ s) := fun s ↦ by
    have hmap := (MvPolynomial.aeval x₀).toRingHom.map_ringTreeWeightSum P s
    change MvPolynomial.aeval x₀ (τ s) =
      Matrix.ringTreeWeightSum (P.map (MvPolynomial.aeval x₀)) s at hmap
    rw [hmap, Matrix.ringTreeWeightSum_eq_treeWeightSum]
    exact Matrix.treeWeightSum_pos_of_isIrreducible (hIrr x₀ hx₀) s
  obtain ⟨D, τInt, hDpos, hτInt⟩ := clear_denominators_mvPoly τ
  have hDreal : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hτInt_stat : IsStationaryMeasure P (fun s ↦ (τInt s).map (algebraMap ℤ ℚ)) := by
    have heq : (fun s ↦ (τInt s).map (algebraMap ℤ ℚ)) = (D : ℚ) • τ := by
      funext s; rw [hτInt s, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
    rw [isStationaryMeasure_iff, heq, Matrix.smul_vecMul, (isStationaryMeasure_iff P τ).mp hτstat]
  have hτInt_pos : ∀ s : S, 0 < MvPolynomial.eval x₀ ((τInt s).map (algebraMap ℤ ℝ)) := fun s ↦ by
    rw [eval_map_int_real, hτInt s, map_mul, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    exact mul_pos hDreal (hτpos s)
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin m) ℤ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin m) ℤ) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨π₀, hfac, hgcd⟩ := Finset.extract_gcd τInt Finset.univ_nonempty
  set g : MvPolynomial (Fin m) ℤ := Finset.univ.gcd τInt
  have hprim₀ : ∀ d : MvPolynomial (Fin m) ℤ, (∀ s, d ∣ π₀ s) → IsUnit d := fun d hd ↦
    isUnit_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun s _ ↦ hd s)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  set gR : ℝ := MvPolynomial.eval x₀ (g.map (algebraMap ℤ ℝ))
  have hgR_prod : ∀ s : S, MvPolynomial.eval x₀ ((τInt s).map (algebraMap ℤ ℝ)) =
      gR * MvPolynomial.eval x₀ ((π₀ s).map (algebraMap ℤ ℝ)) := fun s ↦ by
    have hs := congrArg (fun p : MvPolynomial (Fin m) ℤ ↦
      MvPolynomial.eval x₀ (p.map (algebraMap ℤ ℝ))) (hfac s (mem_univ s))
    simpa only [map_mul] using hs
  have hgR_ne : gR ≠ 0 := by
    intro hg0
    have h0 := hgR_prod s₀
    rw [hg0, zero_mul] at h0
    exact (hτInt_pos s₀).ne' h0
  have hgQ_ne : g.map (algebraMap ℤ ℚ) ≠ 0 := by
    intro hgQ0
    have h0 : gR = 0 := by
      have hev := eval_map_int_real x₀ g
      rw [hgQ0, map_zero] at hev
      exact hev
    exact hgR_ne h0
  have hπ₀_stat : IsStationaryMeasure P (fun s ↦ (π₀ s).map (algebraMap ℤ ℚ)) := by
    rw [isStationaryMeasure_iff] at hτInt_stat ⊢
    funext j
    have hj := congrFun hτInt_stat j
    simp only [Matrix.vecMul, dotProduct] at hj ⊢
    have hfacQ (s : S) : (τInt s).map (algebraMap ℤ ℚ) = g.map (algebraMap ℤ ℚ) *
        (π₀ s).map (algebraMap ℤ ℚ) := by
      rw [← map_mul, hfac s (mem_univ s)]
    simp_rw [hfacQ, mul_assoc, ← mul_sum] at hj
    exact mul_left_cancel₀ hgQ_ne hj
  rcases lt_or_gt_of_ne hgR_ne with hgR_neg | hgR_pos
  · refine ⟨fun s ↦ -π₀ s, ?_, ?_, ?_⟩
    · rw [isStationaryMeasure_iff]
      funext j
      have hj := congrFun ((isStationaryMeasure_iff P _).mp hπ₀_stat) j
      simp only [Matrix.vecMul, dotProduct, map_neg, neg_mul, sum_neg_distrib] at hj ⊢
      exact congrArg Neg.neg hj
    · intro d hd
      exact hprim₀ d fun s ↦ dvd_neg.mp (hd s)
    · intro s
      have hpos := hτInt_pos s
      rw [hgR_prod s] at hpos
      have hneg_prod : 0 < (-gR) * (-MvPolynomial.eval x₀ ((π₀ s).map (algebraMap ℤ ℝ))) := by
        linarith
      simpa only [map_neg] using pos_of_mul_pos_right hneg_prod (neg_nonneg.mpr hgR_neg.le)
  · refine ⟨π₀, hπ₀_stat, hprim₀, fun s ↦ ?_⟩
    have hpos := hτInt_pos s
    rw [hgR_prod s] at hpos
    exact pos_of_mul_pos_right hpos hgR_pos.le

/-- **Uniqueness of the primitive integer-polynomial stationary vector**: any two primitive
integer-polynomial stationary vectors for $P$ positive at $x_0$ are identically equal in
$\mathbb{Z}[X_1, \dots, X_m]^S$. -/
theorem eq_of_isPrimitiveStationaryPoly {P : Matrix S S (MvPolynomial (Fin m) ℚ)}
    {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    (hst : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      IsStochasticMatrix (P.map (MvPolynomial.aeval x)))
    (hIrr : ∀ x : Fin m → ℝ, (∀ i, a i < x i ∧ x i < b i) →
      (P.map (MvPolynomial.aeval x)).IsIrreducible)
    {x₀ : Fin m → ℝ} {π₁ π₂ : S → MvPolynomial (Fin m) ℤ}
    (h₁ : IsPrimitiveStationaryPoly P x₀ π₁) (h₂ : IsPrimitiveStationaryPoly P x₀ π₂) :
    π₁ = π₂ := by
  classical
  have hneS : Nonempty S := by
    by_contra hE
    have h0 : IsUnit (0 : MvPolynomial (Fin m) ℤ) :=
      h₁.2.1 0 fun s ↦ (not_nonempty_iff.mp hE).elim s
    exact not_isUnit_zero h0
  obtain ⟨s₀⟩ := hneS
  have hcrossQ := stationary_cross_mul_eq_of_box hab hst hIrr h₁.1 h₂.1
  have hcrossZ : ∀ s₁ s₂ : S, π₁ s₁ * π₂ s₂ = π₂ s₁ * π₁ s₂ := fun s₁ s₂ ↦ by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    simpa only [map_mul] using hcrossQ s₁ s₂
  have hπ₁_ne : π₁ s₀ ≠ 0 := fun h0 ↦ by
    have hp := h₁.2.2 s₀
    rw [h0, map_zero, map_zero] at hp
    exact lt_irrefl 0 hp
  let _ : GCDMonoid (MvPolynomial (Fin m) ℤ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin m) ℤ)
  obtain ⟨u₁, u₂, hu₁_eq, hu₂_eq, hgcd_unit⟩ := _root_.extract_gcd (π₁ s₀) (π₂ s₀)
  set g := GCDMonoid.gcd (π₁ s₀) (π₂ s₀)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    rw [hg0, zero_mul] at hu₁_eq
    exact hπ₁_ne hu₁_eq
  have hrel : IsRelPrime u₁ u₂ := gcd_isUnit_iff_isRelPrime.mp hgcd_unit
  have hrel_eq : ∀ s : S, π₁ s * u₂ = π₂ s * u₁ := fun s ↦ by
    apply mul_left_cancel₀ hg_ne
    have hcs := hcrossZ s s₀
    rw [hu₁_eq, hu₂_eq] at hcs
    linear_combination hcs
  have hu₁_unit : IsUnit u₁ := by
    refine h₁.2.1 u₁ fun s ↦ ?_
    exact hrel.dvd_of_dvd_mul_right ⟨π₂ s, by rw [hrel_eq s, mul_comm]⟩
  have hu₂_unit : IsUnit u₂ := by
    refine h₂.2.1 u₂ fun s ↦ ?_
    exact hrel.symm.dvd_of_dvd_mul_right ⟨π₁ s, by rw [← hrel_eq s, mul_comm]⟩
  let w : (MvPolynomial (Fin m) ℤ)ˣ := hu₂_unit.unit * hu₁_unit.unit⁻¹
  have hw_eq : ∀ s : S, (w : MvPolynomial (Fin m) ℤ) * π₁ s = π₂ s := fun s ↦ by
    have hmul : (u₁ : MvPolynomial (Fin m) ℤ) * π₂ s = (u₂ : MvPolynomial (Fin m) ℤ) * π₁ s := by
      rw [mul_comm, ← hrel_eq s, mul_comm]
    calc (w : MvPolynomial (Fin m) ℤ) * π₁ s
        = (hu₁_unit.unit⁻¹ : _) * ((u₂ : MvPolynomial (Fin m) ℤ) * π₁ s) := by
          simp only [w, Units.val_mul, hu₂_unit.unit_spec]; ring
      _ = (hu₁_unit.unit⁻¹ : _) * ((hu₁_unit.unit : _) * π₂ s) := by
          rw [← hmul, hu₁_unit.unit_spec]
      _ = π₂ s := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  obtain ⟨c, hcu, hwc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp w.isUnit
  rcases Int.isUnit_iff.mp hcu with rfl | rfl
  · funext s
    have hs := hw_eq s
    rw [hwc, map_one, one_mul] at hs
    exact hs
  · exfalso
    have hs₀ := congrArg (fun p : MvPolynomial (Fin m) ℤ ↦
      MvPolynomial.eval x₀ (p.map (algebraMap ℤ ℝ))) (hw_eq s₀)
    rw [hwc, map_neg, map_one, neg_one_mul, map_neg, map_neg] at hs₀
    have hp₁ := h₁.2.2 s₀
    have hp₂ := h₂.2.2 s₀
    linarith

end PolynomialStationary

end MvPolynomial

/-! ### 4. Concrete positive and negative examples on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive witness for `Matrix.isStationaryMeasure_ringTreeWeightSum` over any commutative
semiring $R$ on `Fin 2`: a matrix with row sums $1$ admits `Matrix.ringTreeWeightSum` as a
stationary measure. -/
lemma Matrix.isStationaryMeasure_ringTreeWeightSum_fin_two {R : Type*} [CommSemiring R] (a b : R)
    (ha : a + b = 1) (c d : R) (hc : c + d = 1) :
    let P : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
    IsStationaryMeasure P (Matrix.ringTreeWeightSum P) := by
  intro P
  refine Matrix.isStationaryMeasure_ringTreeWeightSum fun i ↦ ?_
  fin_cases i
  · simpa [P, Fin.sum_univ_two] using ha
  · simpa [P, Fin.sum_univ_two] using hc

/-- Negative witness: without the unit-row-sum assumption, `Matrix.ringTreeWeightSum` need not be
stationary for $P$ on `Fin 2`. -/
lemma Matrix.exists_not_isStationaryMeasure_ringTreeWeightSum_fin_two :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsStationaryMeasure P (Matrix.ringTreeWeightSum P) := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else 1
  refine ⟨P, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  have hτ (r : Fin 2) : Matrix.ringTreeWeightSum P r = 1 := by
    classical
    rw [Matrix.ringTreeWeightSum_def]
    let f₀ : {f : Fin 2 → Fin 2 // Matrix.IsInArborescence r f} :=
      ⟨fun _ ↦ r, rfl, fun _ ↦ ⟨1, rfl⟩⟩
    have huniq : ∀ f : {f : Fin 2 → Fin 2 // Matrix.IsInArborescence r f}, f = f₀ := by
      rintro ⟨f, hf1, hf2⟩
      apply Subtype.ext
      funext x
      by_cases hxr : x = r
      · subst hxr; exact hf1
      · by_contra hfx_ne
        have hfx : f x = x := by
          have hx2 := x.isLt
          have hr2 := r.isLt
          have hfx2 := (f x).isLt
          have hne1 : x.val ≠ r.val := fun e ↦ hxr (Fin.ext e)
          have hne2 : (f x).val ≠ r.val := fun e ↦ hfx_ne (Fin.ext e)
          exact Fin.ext (by omega)
        exact (hf2 x).elim fun k hk ↦ by
          have : f^[k] x = x := Nat.rec rfl (fun _ ih ↦ by simp [Function.iterate_succ_apply',
            ih, hfx]) k
          exact hxr (this.symm.trans hk)
    rw [Fintype.sum_eq_single f₀ (fun f hne ↦ absurd (huniq f) hne)]
    have h1 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h2 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    fin_cases r <;> simp [Matrix.ringArborescenceWeight_def, P, f₀, h1, h2]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hτ 0, hτ 1, P] at h0
  norm_num at h0

/-- Negative witness for `ProbabilityTheory.IsRingStronglyLumpable` over any nontrivial additive
commutative monoid $R$: unequal row sums prevent strong lumpability onto `Unit`. -/
lemma ProbabilityTheory.exists_not_isRingStronglyLumpable_fin_two {R : Type*}
    [AddCommMonoid R] [Nontrivial R] :
    ∃ (M : Matrix (Fin 2) (Fin 2) R) (φ : Fin 2 → Unit), ¬ IsRingStronglyLumpable M φ := by
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R
  refine ⟨Matrix.of fun i j ↦ if j = 0 then (if i = 0 then r₁ else r₂) else 0, fun _ ↦ (),
    fun hL ↦ ?_⟩
  have h := hL 0 1 rfl ()
  simp only [Finset.filter_true, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte] at h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, add_zero] at h
  exact hr h

/-- Positive witness for `ProbabilityTheory.IsRingStronglyLumpable` over any semiring $R$:
a $3 \times 3$ matrix strongly lumpable onto `Fin 2` with distinct rows inside $\{0, 1\}$. -/
lemma ProbabilityTheory.exists_isRingStronglyLumpable_fin_three {R : Type*}
    [Semiring R] [Nontrivial R] :
    ∃ (M : Matrix (Fin 3) (Fin 3) R) (φ : Fin 3 → Fin 2) (hφ : Function.Surjective φ),
      IsRingStronglyLumpable M φ ∧ M 0 ≠ M 1 ∧ ProbabilityTheory.ringLumpedMatrix M φ hφ ≠ 0 := by
  let φ : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  have hφ : Function.Surjective φ := fun y ↦ by
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  let M : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else (if j = 2 then 1 else 0)
  have hL : IsRingStronglyLumpable M φ := by
    intro s₁ s₂ hs y
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases y <;> simp_all [φ, M]
  refine ⟨M, φ, hφ, hL, fun hrow ↦ ?_, fun hzero ↦ ?_⟩
  · have h0 := congrFun hrow 0
    simp [M] at h0
  · have h00 := congrFun (congrFun hzero 0) 0
    rw [ProbabilityTheory.ringLumpedMatrix_apply_eq hL hφ (s := (0 : Fin 3)) (by decide)] at h00
    simp [φ, M] at h00

/-- Negative witness: without irreducibility, two stationary vectors of a row-stochastic matrix
on `Fin 2` need not be cross-proportional. -/
lemma Matrix.exists_not_stationary_cross_mul_eq_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (π₁ π₂ : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ IsStationaryMeasure P π₁ ∧ IsStationaryMeasure P π₂ ∧
      π₁ 0 * π₂ 1 ≠ π₂ 0 * π₁ 1 := by
  refine ⟨1, ![1, 0], ![0, 1], isStochasticMatrix_one, ?_, ?_, by norm_num⟩ <;>
    simp [isStationaryMeasure_iff]

/-- Positive and negative witnesses on `Fin 2` for `MvPolynomial.IsPrimitiveStationaryPoly`: the
two-state parametric chain with off-diagonal transitions $X_0, X_1$ admits $(X_1, X_0)$ as its
unique primitive integer-polynomial stationary vector on $(0, 1)^2$, whereas $(2 X_1, 2 X_0)$ fails
primitivity and $(-X_1, -X_0)$ fails positivity at $(1/2, 1/2)$. -/
lemma MvPolynomial.isPrimitiveStationaryPoly_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 - MvPolynomial.X 0 else MvPolynomial.X 0)
        else (if j = 0 then MvPolynomial.X 1 else 1 - MvPolynomial.X 1)
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let π : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i ↦
      if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0
    MvPolynomial.IsPrimitiveStationaryPoly P x₀ π ∧
      ¬ MvPolynomial.IsPrimitiveStationaryPoly P x₀ (fun i ↦ 2 * π i) ∧
      ¬ MvPolynomial.IsPrimitiveStationaryPoly P x₀ (fun i ↦ -π i) := by
  intro P x₀ π
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hstat : IsStationaryMeasure P (fun s ↦ (π s).map (algebraMap ℤ ℚ)) := by
    rw [isStationaryMeasure_iff]
    funext j
    fin_cases j
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta, P, π,
        Matrix.of_apply, ↓reduceIte, h10, MvPolynomial.map_X]
      ring
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.mk_one, P, π,
        Matrix.of_apply, h10, ↓reduceIte, MvPolynomial.map_X]
      ring
  have hprim : ∀ d : MvPolynomial (Fin 2) ℤ, (∀ s, d ∣ π s) → IsUnit d := by
    intro d hd
    have h0 : d ∣ MvPolynomial.X 1 := by simpa [π] using hd 0
    have h1 : d ∣ MvPolynomial.X 0 := by simpa [π] using hd 1
    obtain ⟨a, ha⟩ := h1
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hd0 : d ≠ 0 := fun h ↦ hX0 (by simp [h] at ha)
    have ha0 : a ≠ 0 := fun h ↦ hX0 (by simp [h] at ha)
    have hdeg : d.totalDegree + a.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hd0 ha0, ← ha, MvPolynomial.totalDegree_X]
    have hcases : d.totalDegree = 0 ∨ a.totalDegree = 0 := by omega
    rcases hcases with hd_deg | ha_deg
    · have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd_deg
      rw [hc] at ha ⊢
      have hev := congrArg (MvPolynomial.eval ![1, 0]) ha
      simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C] at hev
      exact (isUnit_iff_exists_inv.mpr ⟨_, hev.symm⟩).map MvPolynomial.C
    · have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_deg
      rw [hc] at ha
      have hev := congrArg (MvPolynomial.eval ![1, 0]) ha
      simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C] at hev
      have hcu : IsUnit (a.coeff 0) := isUnit_iff_exists_inv.mpr ⟨_, mul_comm _ (a.coeff 0) ▸
        hev.symm⟩
      have hX0dvd : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∣ d := by
        obtain ⟨u, hu⟩ := hcu.exists_left_inv
        refine ⟨MvPolynomial.C u, ?_⟩
        calc d = d * (MvPolynomial.C (a.coeff 0) * MvPolynomial.C u) := by
              rw [← map_mul, mul_comm (a.coeff 0) u, hu, map_one, mul_one]
          _ = MvPolynomial.X 0 * MvPolynomial.C u := by rw [← mul_assoc, ← ha]
      obtain ⟨b, hb⟩ := hX0dvd.trans h0
      have hev2 := congrArg (MvPolynomial.eval ![2, 1]) hb
      simp only [MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul] at hev2
      omega
  refine ⟨⟨hstat, hprim, fun s ↦ ?_⟩, fun h2 ↦ ?_, fun hneg ↦ ?_⟩
  · fin_cases s <;> simp [π, x₀]
  · have h2u : IsUnit (2 : MvPolynomial (Fin 2) ℤ) :=
      h2.2.1 2 fun s ↦ ⟨π s, rfl⟩
    obtain ⟨c, hcu, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h2u
    have hcoeff : (2 : ℤ) = c := by
      have hconst := congrArg (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 2)) hc
      rwa [map_ofNat, MvPolynomial.constantCoeff_C] at hconst
    rcases Int.isUnit_iff.mp (hcoeff ▸ hcu) with h | h <;> omega
  · have hval : MvPolynomial.eval x₀ ((-π 0).map (algebraMap ℤ ℝ)) = -(1 / 2 : ℝ) := by
      have h0 : (-π 0).map (algebraMap ℤ ℝ) = -MvPolynomial.X 1 := by
        rw [show π 0 = MvPolynomial.X 1 from rfl, map_neg, MvPolynomial.map_X]
      rw [h0, map_neg, MvPolynomial.eval_X]
    have hpos := hneg.2.2 0
    linarith

end Witnesses
