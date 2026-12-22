/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Derivation.FormalAdjoint
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Coefficientwise Derivations and Dressing Operators on Pseudo-Differential Algebras

This module extends commuting `ℚ`-derivations `δ : Derivation ℚ A A` coefficientwise to
`D.PseudoDiffOperator` as `TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator`,
establishes compatibility with `posPart`, `negPart`, and `formalAdjoint`, and constructs the formal
Neumann inverse `dressingInv S` of any dressing operator `S` with `posPart S = 1`, proved under
standard Lean axioms.

## Main definitions

* `Derivation.PseudoDiffOperator.mapDerivation`: Coefficientwise extension of a derivation `δ`
  commuting with `D` to `TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator`.
* `Derivation.PseudoDiffOperator.dressingInv`: Formal Neumann series inverse
  `∑_{n=0}^∞ (-negPart S)^n`.

## Main results

* `Derivation.PseudoDiffOperator.mapDerivation_mul`: Leibniz rule for `mapDerivation`.
* `Derivation.PseudoDiffOperator.mapDerivation_posPart`,
  `Derivation.PseudoDiffOperator.mapDerivation_negPart`,
  `Derivation.PseudoDiffOperator.mapDerivation_formalAdjoint`: Compatibility with projections and
  formal adjoint.
* `Derivation.PseudoDiffOperator.coeff_dressingInv_eq`: Truncated Neumann series coefficient
  formula for `dressingInv`.
* `Derivation.PseudoDiffOperator.mul_dressingInv`,
  `Derivation.PseudoDiffOperator.dressingInv_mul`: Two-sided inverse laws when `posPart S = 1`.

## References

* L. A. Dickey, *Soliton Equations and Hamiltonian Systems*, Advanced Series in Mathematical
  Physics, World Scientific, 2003, doi:10.1142/5108.
* M. Sato and Y. Sato, *Soliton Equations as Dynamical Systems on Infinite Dimensional Grassmann
  Manifold*, Nonlinear Partial Differential Equations in Applied Science, 1983,
  doi:10.1016/s0304-0208(08)72096-6.
* Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng, *Additional symmetries of constrained CKP and
  BKP hierarchies*, arXiv:1007.2701 (2010) (source licensed under CC BY 3.0).
-/

public section

universe u

namespace Derivation.PseudoDiffOperator

section CoefficientwiseDerivation

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

private theorem comm_iterDeriv {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (j : ℕ) (a : A) :
    δ (iterDeriv D j a) = iterDeriv D j (δ a) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterDeriv_succ, hcomm, ih, iterDeriv_succ]

private def mapDerivationFun (δ : Derivation ℚ A A) (P : D.PseudoDiffOperator) :
    D.PseudoDiffOperator where
  coeff i := δ (P.coeff i)
  bddAbove := by
    obtain ⟨N, hN⟩ := P.bddAbove
    exact ⟨N, fun i hi ↦ by rw [hN i hi, map_zero]⟩

/-- Coefficientwise extension of a `ℚ`-derivation `δ : A → A` commuting with `D` to a
`ℚ`-bimodule derivation of `D.PseudoDiffOperator`. -/
def mapDerivation {δ : Derivation ℚ A A} (hcomm : ∀ a : A, δ (D a) = D (δ a)) :
    TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator where
  toFun := mapDerivationFun δ
  map_add' P Q := by
    ext (i : ℤ)
    change δ (P.coeff i + Q.coeff i) = δ (P.coeff i) + δ (Q.coeff i)
    exact map_add δ _ _
  map_smul' q P := by
    ext (i : ℤ)
    change δ (q • P.coeff i) = q • δ (P.coeff i)
    exact map_smul δ _ _
  map_one_eq_zero' := by
    ext (i : ℤ)
    change δ ((1 : D.PseudoDiffOperator).coeff i) = 0
    simp only [coeff_one]
    split_ifs
    · exact Derivation.map_one_eq_zero δ
    · exact map_zero δ
  leibniz' P Q := by
    ext (k : ℤ)
    obtain ⟨NP, hP⟩ := P.bddAbove
    obtain ⟨NQ, hQ⟩ := Q.bddAbove
    have hδP : ∀ i, NP < i → (mapDerivationFun δ P).coeff i = 0 := fun i hi ↦ by
      change δ (P.coeff i) = 0; rw [hP i hi, map_zero]
    have hδQ : ∀ l, NQ < l → (mapDerivationFun δ Q).coeff l = 0 := fun l hl ↦ by
      change δ (Q.coeff l) = 0; rw [hQ l hl, map_zero]
    change δ ((P * Q).coeff k) =
      (P * mapDerivationFun δ Q).coeff k + (mapDerivationFun δ P * Q).coeff k
    rw [coeff_mul_eq hP hδQ, coeff_mul_eq hδP hQ, coeff_mul_eq hP hQ,
      map_sum, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change δ (genBinom i j • (P.coeff i * iterDeriv D j (Q.coeff (k + j - i)))) =
      genBinom i j • (P.coeff i * iterDeriv D j (δ (Q.coeff (k + j - i)))) +
        genBinom i j • (δ (P.coeff i) * iterDeriv D j (Q.coeff (k + j - i)))
    rw [map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, comm_iterDeriv hcomm, smul_add,
      mul_comm (iterDeriv D j (Q.coeff (k + j - i)))]

/-- Coefficient of `mapDerivation hcomm P` at degree `i`. -/
@[simp]
theorem coeff_mapDerivation {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (P : D.PseudoDiffOperator) (i : ℤ) :
    (mapDerivation hcomm P).coeff i = δ (P.coeff i) := by
  rfl

/-- Product Leibniz rule for `mapDerivation`. -/
theorem mapDerivation_mul {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (P Q : D.PseudoDiffOperator) :
    mapDerivation hcomm (P * Q) = mapDerivation hcomm P * Q + P * mapDerivation hcomm Q := by
  rw [(mapDerivation hcomm).leibniz P Q, add_comm]
  rfl

/-- Action of `mapDerivation` on multiplication operators `ofCoeff D a`. -/
@[simp]
theorem mapDerivation_ofCoeff {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (a : A) :
    mapDerivation hcomm (ofCoeff D a) = ofCoeff D (δ a) := by
  ext (i : ℤ)
  simp only [coeff_mapDerivation, coeff_ofCoeff]
  split_ifs
  · rfl
  · exact map_zero δ

/-- `mapDerivation` annihilates the differential generator `del D`. -/
@[simp]
theorem mapDerivation_del {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) :
    mapDerivation hcomm (del D) = 0 := by
  ext (i : ℤ)
  simp only [coeff_mapDerivation, coeff_del, coeff_zero]
  split_ifs
  · exact Derivation.map_one_eq_zero δ
  · exact map_zero δ

/-- `mapDerivation` annihilates the formal integral generator `delInv D`. -/
@[simp]
theorem mapDerivation_delInv {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) :
    mapDerivation hcomm (delInv D) = 0 := by
  ext (i : ℤ)
  simp only [coeff_mapDerivation, coeff_delInv, coeff_zero]
  split_ifs
  · exact Derivation.map_one_eq_zero δ
  · exact map_zero δ

/-- `mapDerivation` commutes with the non-negative order projection `posPart`. -/
theorem mapDerivation_posPart {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (P : D.PseudoDiffOperator) :
    mapDerivation hcomm (posPart P) = posPart (mapDerivation hcomm P) := by
  ext (i : ℤ)
  simp only [coeff_mapDerivation, coeff_posPart]
  split_ifs
  · rfl
  · exact map_zero δ

/-- `mapDerivation` commutes with the negative order projection `negPart`. -/
theorem mapDerivation_negPart {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (P : D.PseudoDiffOperator) :
    mapDerivation hcomm (negPart P) = negPart (mapDerivation hcomm P) := by
  ext (i : ℤ)
  simp only [coeff_mapDerivation, coeff_negPart]
  split_ifs
  · rfl
  · exact map_zero δ

/-- `mapDerivation` commutes with the formal adjoint `formalAdjoint`. -/
theorem mapDerivation_formalAdjoint {δ : Derivation ℚ A A}
    (hcomm : ∀ a : A, δ (D a) = D (δ a)) (P : D.PseudoDiffOperator) :
    mapDerivation hcomm (formalAdjoint P) = formalAdjoint (mapDerivation hcomm P) := by
  ext (k : ℤ)
  obtain ⟨N, hN⟩ := P.bddAbove
  have hδP : ∀ i, N < i → (mapDerivation hcomm P).coeff i = 0 := fun i hi ↦ by
    rw [coeff_mapDerivation, hN i hi, map_zero]
  rw [coeff_mapDerivation, coeff_formalAdjoint_eq hN, coeff_formalAdjoint_eq hδP, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, comm_iterDeriv hcomm, coeff_mapDerivation]

end CoefficientwiseDerivation

section DressingInverse

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

private theorem coeff_eq_zero_of_posPart_eq_zero {N : D.PseudoDiffOperator}
    (hN : posPart N = 0) {i : ℤ} (hi : 0 ≤ i) : N.coeff i = 0 := by
  have hpos : (posPart N).coeff i = 0 := by rw [hN, coeff_zero]
  rwa [coeff_posPart, ite_eq_left_iff.mpr (fun hc ↦ absurd hi hc)] at hpos

private theorem coeff_pow_eq_zero_of_posPart_eq_zero {N : D.PseudoDiffOperator}
    (hN : posPart N = 0) (n : ℕ) {k : ℤ} (hk : -(n : ℤ) < k) :
    (N ^ n).coeff k = 0 := by
  have hN_bound : ∀ i : ℤ, -1 < i → N.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_posPart_eq_zero hN (by omega)
  induction n generalizing k with
  | zero =>
    rw [pow_zero, coeff_one, ite_eq_right_iff]
    intro h0
    omega
  | succ n ih =>
    rw [pow_succ]
    refine coeff_mul_eq_zero_of_gt (N₁ := -(n : ℤ)) (N₂ := -1) ?_ hN_bound ?_
    · intro i hi
      exact ih hi
    · omega

private theorem coeff_dressingInv_aux_eq_zero_of_pos (S : D.PseudoDiffOperator)
    {k : ℤ} (hk : 0 < k) :
    (∑ n ∈ Finset.range ((-k).toNat + 1), ((-negPart S) ^ n).coeff k) = 0 := by
  have h0 : (-k).toNat = 0 := by omega
  rw [h0, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, coeff_one,
    ite_eq_right_iff]
  intro hk0
  omega

/-- Formal Neumann inverse `∑_{n=0}^∞ (-negPart S)^n` of a dressing operator `S = 1 + S_-`. -/
noncomputable def dressingInv (S : D.PseudoDiffOperator) : D.PseudoDiffOperator where
  coeff k := ∑ n ∈ Finset.range ((-k).toNat + 1), ((-negPart S) ^ n).coeff k
  bddAbove := ⟨0, fun _ hk ↦ coeff_dressingInv_aux_eq_zero_of_pos S hk⟩

/-- Coefficient formula for `dressingInv S` truncated at any `M ≥ (-k).toNat`. -/
theorem coeff_dressingInv_eq (S : D.PseudoDiffOperator) (k : ℤ) {M : ℕ}
    (hM : (-k).toNat ≤ M) :
    (dressingInv S).coeff k =
      ∑ n ∈ Finset.range (M + 1), ((-negPart S) ^ n).coeff k := by
  change ∑ n ∈ Finset.range ((-k).toNat + 1), ((-negPart S) ^ n).coeff k = _
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
  intro n _ hnot
  rw [Finset.mem_range, not_lt] at hnot
  refine coeff_pow_eq_zero_of_posPart_eq_zero ?_ n ?_
  · rw [posPart_neg, posPart_negPart, neg_zero]
  · omega

private theorem coeff_dressingInv_eq_zero_of_pos (S : D.PseudoDiffOperator)
    {l : ℤ} (hl : 0 < l) : (dressingInv S).coeff l = 0 :=
  coeff_dressingInv_aux_eq_zero_of_pos S hl

private theorem coeff_one_add_mul_dressingInv (S : D.PseudoDiffOperator) (k : ℤ) :
    ((1 + negPart S) * dressingInv S).coeff k = (1 : D.PseudoDiffOperator).coeff k := by
  let N := -negPart S
  let M := (-k).toNat
  have h1N : 1 + negPart S = 1 - N := by simp [N, sub_eq_add_neg]
  have hN_pos : posPart N = 0 := by simp [N, posPart_neg, posPart_negPart]
  have hSinv_bdd : ∀ l : ℤ, 0 < l → (dressingInv S).coeff l = 0 := fun _ hl ↦
    coeff_dressingInv_eq_zero_of_pos S hl
  have hN_bdd : ∀ i : ℤ, 0 < i → N.coeff i = 0 := fun _ hi ↦
    coeff_eq_zero_of_posPart_eq_zero hN_pos (by omega)
  rw [h1N, sub_mul, one_mul, coeff_sub, coeff_dressingInv_eq S k le_rfl]
  have hmul_coeff : (N * dressingInv S).coeff k =
      ∑ n ∈ Finset.range (M + 1), (N ^ (n + 1)).coeff k := by
    rw [coeff_mul_eq (N₁ := 0) (N₂ := 0) hN_bdd hSinv_bdd]
    have hswap : (∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - 0) 0,
          genBinom i j • (N.coeff i * iterDeriv D j ((dressingInv S).coeff (k + j - i)))) =
        ∑ n ∈ Finset.range (M + 1),
          ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
            ∑ i ∈ Finset.Icc (k - 0) 0,
              genBinom i j • (N.coeff i * iterDeriv D j ((N ^ n).coeff (k + j - i))) := by
      calc
        (∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
          ∑ i ∈ Finset.Icc (k - 0) 0,
            genBinom i j • (N.coeff i * iterDeriv D j ((dressingInv S).coeff (k + j - i))))
          = ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
              ∑ i ∈ Finset.Icc (k - 0) 0,
                ∑ n ∈ Finset.range (M + 1),
                  genBinom i j • (N.coeff i * iterDeriv D j ((N ^ n).coeff (k + j - i))) := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Icc] at hi
            have hle : (-(k + (j : ℤ) - i)).toNat ≤ M := by omega
            rw [coeff_dressingInv_eq S (k + (j : ℤ) - i) hle, iterDeriv_map_sum, Finset.mul_sum,
              Finset.smul_sum]
        _ = ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
              ∑ n ∈ Finset.range (M + 1),
                ∑ i ∈ Finset.Icc (k - 0) 0,
                  genBinom i j • (N.coeff i * iterDeriv D j ((N ^ n).coeff (k + j - i))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ n ∈ Finset.range (M + 1),
              ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
                ∑ i ∈ Finset.Icc (k - 0) 0,
                  genBinom i j • (N.coeff i * iterDeriv D j ((N ^ n).coeff (k + j - i))) :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hNn_bdd : ∀ l : ℤ, 0 < l → (N ^ n).coeff l = 0 := fun l hl ↦
      coeff_pow_eq_zero_of_posPart_eq_zero hN_pos n (by omega)
    rw [pow_succ', coeff_mul_eq (N₁ := 0) (N₂ := 0) hN_bdd hNn_bdd]
  rw [hmul_coeff, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
  have hlast : (N ^ (M + 1)).coeff k = 0 :=
    coeff_pow_eq_zero_of_posPart_eq_zero hN_pos (M + 1) (by push_cast; omega)
  rw [hlast]
  abel

private theorem coeff_dressingInv_mul_one_add (S : D.PseudoDiffOperator) (k : ℤ) :
    (dressingInv S * (1 + negPart S)).coeff k = (1 : D.PseudoDiffOperator).coeff k := by
  let N := -negPart S
  let M := (-k).toNat
  have h1N : 1 + negPart S = 1 - N := by simp [N, sub_eq_add_neg]
  have hN_pos : posPart N = 0 := by simp [N, posPart_neg, posPart_negPart]
  have hSinv_bdd : ∀ l : ℤ, 0 < l → (dressingInv S).coeff l = 0 := fun _ hl ↦
    coeff_dressingInv_eq_zero_of_pos S hl
  have hN_bdd : ∀ i : ℤ, 0 < i → N.coeff i = 0 := fun _ hi ↦
    coeff_eq_zero_of_posPart_eq_zero hN_pos (by omega)
  rw [h1N, mul_sub, mul_one, coeff_sub, coeff_dressingInv_eq S k le_rfl]
  have hmul_coeff : (dressingInv S * N).coeff k =
      ∑ n ∈ Finset.range (M + 1), (N ^ (n + 1)).coeff k := by
    rw [coeff_mul_eq (N₁ := 0) (N₂ := 0) hSinv_bdd hN_bdd]
    have hswap : (∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
        ∑ i ∈ Finset.Icc (k - 0) 0,
          genBinom i j • ((dressingInv S).coeff i * iterDeriv D j (N.coeff (k + j - i)))) =
        ∑ n ∈ Finset.range (M + 1),
          ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
            ∑ i ∈ Finset.Icc (k - 0) 0,
              genBinom i j • ((N ^ n).coeff i * iterDeriv D j (N.coeff (k + j - i))) := by
      calc
        (∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
          ∑ i ∈ Finset.Icc (k - 0) 0,
            genBinom i j • ((dressingInv S).coeff i * iterDeriv D j (N.coeff (k + j - i))))
          = ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
              ∑ i ∈ Finset.Icc (k - 0) 0,
                ∑ n ∈ Finset.range (M + 1),
                  genBinom i j • ((N ^ n).coeff i * iterDeriv D j (N.coeff (k + j - i))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            have hle : (-i).toNat ≤ M := by omega
            rw [coeff_dressingInv_eq S i hle, Finset.sum_mul, Finset.smul_sum]
        _ = ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
              ∑ n ∈ Finset.range (M + 1),
                ∑ i ∈ Finset.Icc (k - 0) 0,
                  genBinom i j • ((N ^ n).coeff i * iterDeriv D j (N.coeff (k + j - i))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ n ∈ Finset.range (M + 1),
              ∑ j ∈ Finset.range (0 + 0 - k + 1).toNat,
                ∑ i ∈ Finset.Icc (k - 0) 0,
                  genBinom i j • ((N ^ n).coeff i * iterDeriv D j (N.coeff (k + j - i))) :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hNn_bdd : ∀ l : ℤ, 0 < l → (N ^ n).coeff l = 0 := fun l hl ↦
      coeff_pow_eq_zero_of_posPart_eq_zero hN_pos n (by omega)
    rw [pow_succ, coeff_mul_eq (N₁ := 0) (N₂ := 0) hNn_bdd hN_bdd]
  rw [hmul_coeff, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
  have hlast : (N ^ (M + 1)).coeff k = 0 :=
    coeff_pow_eq_zero_of_posPart_eq_zero hN_pos (M + 1) (by push_cast; omega)
  rw [hlast]
  abel

/-- Right inverse property `S * S⁻¹ = 1` for any dressing operator `S` with `posPart S = 1`. -/
theorem mul_dressingInv {S : D.PseudoDiffOperator} (hS : posPart S = 1) :
    S * dressingInv S = 1 := by
  have hdecomp : S = 1 + negPart S := by simpa [hS] using (posPart_add_negPart S).symm
  ext k
  calc
    (S * dressingInv S).coeff k = ((1 + negPart S) * dressingInv S).coeff k :=
      congrArg (fun X ↦ (X * dressingInv S).coeff k) hdecomp
    _ = (1 : D.PseudoDiffOperator).coeff k := coeff_one_add_mul_dressingInv S k

/-- Left inverse property `S⁻¹ * S = 1` for any dressing operator `S` with `posPart S = 1`. -/
theorem dressingInv_mul {S : D.PseudoDiffOperator} (hS : posPart S = 1) :
    dressingInv S * S = 1 := by
  have hdecomp : S = 1 + negPart S := by simpa [hS] using (posPart_add_negPart S).symm
  ext k
  calc
    (dressingInv S * S).coeff k = (dressingInv S * (1 + negPart S)).coeff k :=
      congrArg (fun X ↦ (dressingInv S * X).coeff k) hdecomp
    _ = (1 : D.PseudoDiffOperator).coeff k := coeff_dressingInv_mul_one_add S k

end DressingInverse

end Derivation.PseudoDiffOperator
