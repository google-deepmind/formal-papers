module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Noncommutative Gaussian $q$-Binomial Calculus and Skew Bialgebra Pairings

This module bridges Gaussian $q$-binomials (`qBinom`) with `QAnalogue.qFactorial` and develops the
noncommutative $q$-binomial expansion over arbitrary algebras, tensor-product coalgebra
equivalences, automatic antipode preservation for bialgebra equivalences, skew (Drinfeld) bialgebra
pairings, the triple Drinfeld contraction and double commutation operators with their morphism
equivariance, and linear independence of families paired orthogonally with right-regular diagonal
entries.

## Main declarations

- `qBinom_eq_qAnalogueQBinom`, `qBinom_one_right_eq_qInt`, `commute_qFactorial`,
  `QAnalogue.qFactorial`, `QAnalogue.qFactorial_zero`, `QAnalogue.qFactorial_one_right`,
  `QAnalogue.qFactorial_one_left`, `QAnalogue.map_qFactorial`,
  `QAnalogue.qFactorial_succ_eq_qBinom_mul`, `QAnalogue.qFactorial_eq_prod_Icc_qBinom`,
  `qBinom_mul_qFactorial_mul_qFactorial`, `Nat.qFactorial_pos`: bridges between `qBinom` and
  `QAnalogue`, noncommutative semiring $q$-factorial recurrence and factorial product identity, and
  positivity on $\mathbb{N}$.
- `y_mul_pow_of_qCommute`, `pow_mul_pow_of_qCommute`, `add_pow_of_qCommute`: $q$-commutation power
  identities and the noncommutative Gaussian $q$-binomial theorem over any $k$-algebra.
- `Coalgebra.TensorProduct.congr`, `BialgEquiv.map_antipode`, `Coalgebra.comulOp`,
  `Coalgebra.comulTwo`, `CoalgHom.map_comulTwo`: tensor-product coalgebra equivalences, antipode
  intertwining for bialgebra equivalences, opposite comultiplication, and second iterated
  coproducts.
- `Bialgebra.tensorPairing`, `Bialgebra.IsSkewPairing`, `Bialgebra.isSkewPairing_iff`,
  `Bialgebra.IsSkewPairing.pair_pow_left_of_isGroupLikeElem`,
  `Bialgebra.IsSkewPairing.pair_pow_right_of_isGroupLikeElem`,
  `Bialgebra.IsSkewPairing.pairUnits`, `Bialgebra.IsSkewPairing.comp_bialgHom`,
  `Bialgebra.isSkewPairing_comp_iff`: skew (Drinfeld) bialgebra pairings, group-like power and unit
  pairings, and pullback invariance along bialgebra morphisms and equivalences.
- `Bialgebra.tripleDrinfeldMap`, `Bialgebra.drinfeldCommTerm`,
  `Bialgebra.map_drinfeldCommTerm_of_pair_eq`, `Bialgebra.map_drinfeldCommTerm_of_bialgHom`:
  triple Drinfeld contraction, Drinfeld double commutation term, and coalgebra/Hopf equivariance.
- `Bialgebra.linearIndependent_left_of_pair_eq_zero`,
  `Bialgebra.linearIndependent_right_of_pair_eq_zero`: linear independence from pairwise orthogonal
  pairings with right-regular diagonal values.

## References

* Tudor Pădurariu, *K-theoretic Hall algebras of quivers with potential as Hopf algebras*,
  arXiv:2106.05169 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

section QFactorial

variable {R : Type*} [Semiring R]

/-- Over any semiring $R$, `qBinom` coincides with `QAnalogue.qBinom`. -/
@[simp, grind =]
theorem qBinom_eq_qAnalogueQBinom (q : R) (n k : ℕ) : qBinom q n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [qBinom_zero_right, QAnalogue.qBinom_zero_right]
    | succ k => rw [qBinom_zero_left_succ, QAnalogue.qBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => rw [qBinom_zero_right, QAnalogue.qBinom_zero_right]
    | succ k => rw [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, ih (k + 1), ih k]

/-- Over any semiring $R$, $\binom{n}{1}_q$ equals the $n$-th Gaussian $q$-integer $[n]_q$. -/
theorem qBinom_one_right_eq_qInt (q : R) (n : ℕ) : qBinom q n 1 = QAnalogue.qInt q n := by
  rw [qBinom_eq_qAnalogueQBinom, QAnalogue.qBinom_one_right]

/-- Over any semiring $R$, $q$ commutes multiplicatively with $[n]_q!$. -/
theorem commute_qFactorial (q : R) (n : ℕ) : Commute q (QAnalogue.qFactorial q n) := by
  induction n with
  | zero => rw [QAnalogue.qFactorial_zero]; exact Commute.one_right q
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ, ← qBinom_one_right_eq_qInt]
    exact ih.mul_right (commute_qBinom q (n + 1) 1)

/-- Left-multiplied step recurrence $[n + 1]_q! = \binom{n + 1}{1}_q [n]_q!$ over a semiring $R$. -/
theorem QAnalogue.qFactorial_succ_eq_qBinom_mul (q : R) (n : ℕ) :
    QAnalogue.qFactorial q (n + 1) = _root_.qBinom q (n + 1) 1 * QAnalogue.qFactorial q n := by
  have hcomm : Commute (QAnalogue.qFactorial q n) (_root_.qBinom q (n + 1) 1) := by
    rw [_root_.qBinom_one_right]
    exact Commute.sum_right _ _ _ fun i _ ↦ (commute_qFactorial q n).symm.pow_right i
  rw [QAnalogue.qFactorial_succ, ← qBinom_one_right_eq_qInt, hcomm.eq]

private lemma commute_qBinom_one_right (q : R) (m n k : ℕ) :
    Commute (qBinom q m 1) (qBinom q n k) := by
  rw [qBinom_one_right]
  exact Commute.sum_left _ _ _ fun i _ ↦ commute_pow_qBinom q i n k

private lemma commute_qFactorial_qBinom (q : R) (m n k : ℕ) :
    Commute (QAnalogue.qFactorial q m) (qBinom q n k) := by
  induction m with
  | zero => rw [QAnalogue.qFactorial_zero]; exact Commute.one_left _
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ_eq_qBinom_mul]
    exact (commute_qBinom_one_right q (m + 1) n k).mul_left ih

/-- Over any semiring $R$, $\binom{n}{k}_q \bigl([k]_q! [n - k]_q!\bigr) = [n]_q!$ whenever
$k \le n$. -/
theorem qBinom_mul_qFactorial_mul_qFactorial (q : R) {n k : ℕ} (h : k ≤ n) :
    qBinom q n k * (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) =
      QAnalogue.qFactorial q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hkn
      · simp
      · have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
        have hsub' : n - k = n - (k + 1) + 1 := by omega
        have ih1 := ih (Nat.succ_le_of_lt hkn)
        have ih2 := ih (Nat.le_of_lt hkn)
        rw [hsub, qBinom_succ_succ, add_mul]
        have hc1 : QAnalogue.qFactorial q (k + 1) * qBinom q (n - (k + 1) + 1) 1 =
            qBinom q (n - (k + 1) + 1) 1 * QAnalogue.qFactorial q (k + 1) :=
          commute_qFactorial_qBinom q (k + 1) (n - (k + 1) + 1) 1
        have hc2 : qBinom q n (k + 1) * qBinom q (n - (k + 1) + 1) 1 =
            qBinom q (n - (k + 1) + 1) 1 * qBinom q n (k + 1) :=
          (commute_qBinom_one_right q (n - (k + 1) + 1) n (k + 1)).symm
        have ht1 :
            q ^ (k + 1) * qBinom q n (k + 1) *
                (QAnalogue.qFactorial q (k + 1) * QAnalogue.qFactorial q (n - k)) =
              q ^ (k + 1) * qBinom q (n - k) 1 * QAnalogue.qFactorial q n := by
          rw [hsub', QAnalogue.qFactorial_succ_eq_qBinom_mul q (n - (k + 1)),
            ← mul_assoc (QAnalogue.qFactorial q (k + 1)), hc1,
            mul_assoc (qBinom q (n - (k + 1) + 1) 1),
            mul_assoc (q ^ (k + 1)) (qBinom q n (k + 1)),
            ← mul_assoc (qBinom q n (k + 1)) (qBinom q (n - (k + 1) + 1) 1), hc2,
            mul_assoc (qBinom q (n - (k + 1) + 1) 1), ih1, ← mul_assoc]
        have hc3 : qBinom q n k * qBinom q (k + 1) 1 = qBinom q (k + 1) 1 * qBinom q n k :=
          (commute_qBinom_one_right q (k + 1) n k).symm
        have ht2 :
            qBinom q n k * (QAnalogue.qFactorial q (k + 1) * QAnalogue.qFactorial q (n - k)) =
              qBinom q (k + 1) 1 * QAnalogue.qFactorial q n := by
          rw [QAnalogue.qFactorial_succ_eq_qBinom_mul q k, mul_assoc (qBinom q (k + 1) 1),
            ← mul_assoc (qBinom q n k), hc3, mul_assoc, ih2]
        have hsum : q ^ (k + 1) * qBinom q (n - k) 1 + qBinom q (k + 1) 1 =
            qBinom q (n + 1) 1 := by
          rw [qBinom_one_right, qBinom_one_right, Finset.mul_sum]
          have hsplit : n + 1 = (k + 1) + (n - k) := by omega
          conv_rhs => rw [qBinom_one_right, hsplit, Finset.sum_range_add]
          have hcong : ∑ x ∈ Finset.range (n - k), q ^ (k + 1) * q ^ x =
              ∑ x ∈ Finset.range (n - k), q ^ (k + 1 + x) :=
            Finset.sum_congr rfl fun x _ ↦ (pow_add q (k + 1) x).symm
          rw [hcong, add_comm]
        rw [ht1, ht2, ← add_mul, hsum, ← QAnalogue.qFactorial_succ_eq_qBinom_mul]

end QFactorial

/-- Product representation $[n]_q! = \prod_{j \in [1, n]} \binom{j}{1}_q$ over a commutative
semiring $R$. -/
theorem QAnalogue.qFactorial_eq_prod_Icc_qBinom {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    QAnalogue.qFactorial q n = ∏ j ∈ Finset.Icc 1 n, _root_.qBinom q j 1 := by
  rw [QAnalogue.qFactorial_eq_prod_Icc]
  exact Finset.prod_congr rfl fun j _ ↦ (qBinom_one_right_eq_qInt q j).symm

/-- For any natural numbers $q, n \in \mathbb{N}$ (and in particular whenever $0 < q$), the
Gaussian $q$-factorial $[n]_q!$ is strictly positive. -/
theorem Nat.qFactorial_pos (q n : ℕ) : 0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ_eq_qBinom_mul]
    exact Nat.mul_pos (Nat.qBinom_pos q (Nat.succ_pos n)) ih

section NoncommQBinomial

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- If $y x = q \cdot (x y)$ in a $k$-algebra $A$, then $y x^n = q^n \cdot (x^n y)$ for every
$n \in \mathbb{N}$. -/
theorem y_mul_pow_of_qCommute {q : k} {x y : A} (h : y * x = q • (x * y)) (n : ℕ) :
    y * x ^ n = (q ^ n) • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc y * x ^ (n + 1)
        = (y * x ^ n) * x := by rw [pow_succ, ← mul_assoc]
      _ = (q ^ n) • (x ^ n * (y * x)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = (q ^ (n + 1)) • (x ^ (n + 1) * y) := by
          rw [h, mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- If $y x = q \cdot (x y)$ in a $k$-algebra $A$, then $y^m x^n = q^{m n} \cdot (x^n y^m)$ for all
$m, n \in \mathbb{N}$. -/
theorem pow_mul_pow_of_qCommute {q : k} {x y : A} (h : y * x = q • (x * y)) (m n : ℕ) :
    y ^ m * x ^ n = (q ^ (m * n)) • (x ^ n * y ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc y ^ (m + 1) * x ^ n
        = y ^ m * (y * x ^ n) := by rw [pow_succ, mul_assoc]
      _ = (q ^ n) • ((y ^ m * x ^ n) * y) := by
          rw [y_mul_pow_of_qCommute h n, mul_smul_comm, mul_assoc]
      _ = (q ^ ((m + 1) * n)) • (x ^ n * y ^ (m + 1)) := by
          rw [ih, smul_mul_assoc, smul_smul, ← pow_add, add_comm n (m * n), ← add_one_mul,
            mul_assoc, ← pow_succ]

/-- Noncommutative Gaussian $q$-binomial theorem: if $y x = q \cdot (x y)$ in a $k$-algebra $A$,
then $(x + y)^n = \sum_{j=0}^n \binom{n}{j}_q \cdot (x^j y^{n-j})$ for all $n \in \mathbb{N}$. -/
theorem add_pow_of_qCommute {q : k} {x y : A} (h : y * x = q • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ j ∈ Finset.range (n + 1), qBinom q n j • (x ^ j * y ^ (n - j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', add_mul, ih, Finset.mul_sum, Finset.mul_sum]
    have hx :
        (∑ j ∈ Finset.range (n + 1), x * (qBinom q n j • (x ^ j * y ^ (n - j)))) =
          ∑ j ∈ Finset.range (n + 1), qBinom q n j • (x ^ (j + 1) * y ^ (n - j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
    have hy :
        (∑ j ∈ Finset.range (n + 1), y * (qBinom q n j • (x ^ j * y ^ (n - j)))) =
          ∑ j ∈ Finset.range (n + 1),
            (q ^ j * qBinom q n j) • (x ^ j * y ^ (n + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [mul_smul_comm, ← mul_assoc, y_mul_pow_of_qCommute h j, smul_mul_assoc, mul_assoc,
        ← pow_succ', (by omega : n - j + 1 = n + 1 - j), smul_smul, mul_comm (qBinom q n j)]
    rw [hx, hy]
    rw [Finset.sum_range_succ' (f := fun j ↦
      (q ^ j * qBinom q n j) • (x ^ j * y ^ (n + 1 - j)))]
    rw [Finset.sum_range_succ (f := fun j ↦
      qBinom q n j • (x ^ (j + 1) * y ^ (n - j)))]
    rw [Finset.sum_range_succ' (f := fun j ↦
      qBinom q (n + 1) j • (x ^ j * y ^ (n + 1 - j)))]
    rw [Finset.sum_range_succ (f := fun j ↦
      qBinom q (n + 1) (j + 1) • (x ^ (j + 1) * y ^ (n + 1 - (j + 1))))]
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, qBinom_self, qBinom_zero_right,
      one_smul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmid :
        (∑ j ∈ Finset.range n, qBinom q n j • (x ^ (j + 1) * y ^ (n - j))) +
          (∑ j ∈ Finset.range n,
            (q ^ (j + 1) * qBinom q n (j + 1)) • (x ^ (j + 1) * y ^ (n - j))) =
        ∑ j ∈ Finset.range n,
          qBinom q (n + 1) (j + 1) • (x ^ (j + 1) * y ^ (n - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, add_comm (qBinom q n j), ← qBinom_succ_succ]
    rw [← hmid]
    ac_rfl

end NoncommQBinomial

section CoalgebraTensorCongr

variable {k A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [CommSemiring k]
  [AddCommMonoid A₁] [Module k A₁] [Coalgebra k A₁]
  [AddCommMonoid A₂] [Module k A₂] [Coalgebra k A₂]
  [AddCommMonoid A₃] [Module k A₃] [Coalgebra k A₃]
  [AddCommMonoid B₁] [Module k B₁] [Coalgebra k B₁]
  [AddCommMonoid B₂] [Module k B₂] [Coalgebra k B₂]
  [AddCommMonoid B₃] [Module k B₃] [Coalgebra k B₃]

/-- The tensor product of two $k$-coalgebra equivalences $e_A : A_1 \simeq_{\mathrm{coalg}} A_2$
and $e_B : B_1 \simeq_{\mathrm{coalg}} B_2$ as a $k$-coalgebra equivalence
$(A_1 \otimes_k B_1) \simeq_{\mathrm{coalg}} (A_2 \otimes_k B_2)$. -/
noncomputable def Coalgebra.TensorProduct.congr (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂) :
    (A₁ ⊗[k] B₁) ≃ₗc[k] (A₂ ⊗[k] B₂) :=
  { Coalgebra.TensorProduct.map eA.toCoalgHom eB.toCoalgHom,
    _root_.TensorProduct.congr (eA : A₁ ≃ₗ[k] A₂) (eB : B₁ ≃ₗ[k] B₂) with }

/-- Explicit structural unfolding of `Coalgebra.TensorProduct.congr`. -/
theorem Coalgebra.TensorProduct.congr_def (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂) :
    Coalgebra.TensorProduct.congr eA eB =
      { Coalgebra.TensorProduct.map eA.toCoalgHom eB.toCoalgHom,
        _root_.TensorProduct.congr (eA : A₁ ≃ₗ[k] A₂) (eB : B₁ ≃ₗ[k] B₂) with } := rfl

/-- Applying `Coalgebra.TensorProduct.congr eA eB` to `x` agrees with the underlying tensor
product of linear maps `(eA : A₁ →ₗ[k] A₂) ⊗ (eB : B₁ →ₗ[k] B₂)`. -/
@[simp, grind =]
theorem Coalgebra.TensorProduct.congr_apply (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂)
    (x : A₁ ⊗[k] B₁) :
    Coalgebra.TensorProduct.congr eA eB x =
      _root_.TensorProduct.map (eA : A₁ →ₗ[k] A₂) (eB : B₁ →ₗ[k] B₂) x := rfl

/-- Evaluation of `Coalgebra.TensorProduct.congr` on pure tensors. -/
@[grind =]
theorem Coalgebra.TensorProduct.congr_tmul (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂)
    (a : A₁) (b : B₁) :
    Coalgebra.TensorProduct.congr eA eB (a ⊗ₜ[k] b) = eA a ⊗ₜ[k] eB b := rfl

/-- Evaluation of `(Coalgebra.TensorProduct.congr eA eB).symm` on pure tensors. -/
@[grind =]
theorem Coalgebra.TensorProduct.congr_symm_tmul (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂)
    (a : A₂) (b : B₂) :
    (Coalgebra.TensorProduct.congr eA eB).symm (a ⊗ₜ[k] b) = eA.symm a ⊗ₜ[k] eB.symm b :=
  _root_.TensorProduct.congr_symm_tmul (eA : A₁ ≃ₗ[k] A₂) (eB : B₁ ≃ₗ[k] B₂) a b

/-- The tensor product of identity coalgebra equivalences is the identity coalgebra equivalence. -/
@[simp, grind =]
theorem Coalgebra.TensorProduct.congr_refl :
    Coalgebra.TensorProduct.congr (CoalgEquiv.refl k A₁) (CoalgEquiv.refl k B₁) =
      CoalgEquiv.refl k (A₁ ⊗[k] B₁) :=
  CoalgEquiv.ext <| LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl)

/-- Symmetry of `Coalgebra.TensorProduct.congr` distributes over inverse coalgebra equivalences. -/
@[simp, grind =]
theorem Coalgebra.TensorProduct.congr_symm (eA : A₁ ≃ₗc[k] A₂) (eB : B₁ ≃ₗc[k] B₂) :
    (Coalgebra.TensorProduct.congr eA eB).symm = Coalgebra.TensorProduct.congr eA.symm eB.symm :=
  CoalgEquiv.ext <| LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦
    (Coalgebra.TensorProduct.congr_symm_tmul eA eB a b).trans
      (Coalgebra.TensorProduct.congr_tmul eA.symm eB.symm a b).symm)

/-- Composition of tensor-product coalgebra equivalences distributes over the factors. -/
@[simp, grind =]
theorem Coalgebra.TensorProduct.congr_trans (eA₁ : A₁ ≃ₗc[k] A₂) (eB₁ : B₁ ≃ₗc[k] B₂)
    (eA₂ : A₂ ≃ₗc[k] A₃) (eB₂ : B₂ ≃ₗc[k] B₃) :
    (Coalgebra.TensorProduct.congr eA₁ eB₁).trans (Coalgebra.TensorProduct.congr eA₂ eB₂) =
      Coalgebra.TensorProduct.congr (eA₁.trans eA₂) (eB₁.trans eB₂) :=
  CoalgEquiv.ext <| LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl)

end CoalgebraTensorCongr

/-- Every $R$-bialgebra isomorphism between $R$-Hopf algebras commutes with the antipodes. -/
@[grind =]
theorem BialgEquiv.map_antipode {R A B : Type*} [CommSemiring R]
    [Semiring A] [HopfAlgebra R A] [Semiring B] [HopfAlgebra R B]
    (e : A ≃ₐc[R] B) (a : A) :
    e (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (e a) :=
  BialgHomClass.map_antipode e a

section CoalgebraIteratedComul

variable {k C D : Type*} [CommSemiring k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]

/-- Opposite comultiplication
$\Delta^{\mathrm{op}} = \tau_{C, C} \circ \Delta : C \to_k C \otimes_k C$ on a $k$-coalgebra $C$. -/
noncomputable def Coalgebra.comulOp : C →ₗ[k] C ⊗[k] C :=
  (TensorProduct.comm k C C).toLinearMap ∘ₗ Coalgebra.comul

/-- Explicit composition definition of `Coalgebra.comulOp`. -/
theorem Coalgebra.comulOp_def :
    (Coalgebra.comulOp (k := k) (C := C)) =
      (TensorProduct.comm k C C).toLinearMap ∘ₗ Coalgebra.comul := rfl

/-- Applying the opposite comultiplication `Coalgebra.comulOp` to `c : C` swaps the tensor
factors of `Coalgebra.comul c`. -/
@[simp, grind =]
theorem Coalgebra.comulOp_apply (c : C) :
    Coalgebra.comulOp (k := k) c = TensorProduct.comm k C C (Coalgebra.comul c) := rfl

variable (k C) in
/-- Left-associated second iterated coproduct
$\Delta^{(2)} = (\Delta \otimes \mathrm{id}_C) \circ \Delta : C \to_k (C \otimes_k C) \otimes_k C$
on a $k$-coalgebra $C$. -/
noncomputable def Coalgebra.comulTwo : C →ₗ[k] (C ⊗[k] C) ⊗[k] C :=
  (Coalgebra.comul (R := k) (A := C)).rTensor C ∘ₗ Coalgebra.comul

/-- Explicit composition definition of `Coalgebra.comulTwo`. -/
theorem Coalgebra.comulTwo_def :
    Coalgebra.comulTwo k C =
      (Coalgebra.comul (R := k) (A := C)).rTensor C ∘ₗ Coalgebra.comul := rfl

/-- Evaluating the second iterated coproduct `Coalgebra.comulTwo k C` at `c : C` applies
`(Coalgebra.comul).rTensor C` to `Coalgebra.comul c`. -/
@[simp, grind =]
theorem Coalgebra.comulTwo_apply (c : C) :
    Coalgebra.comulTwo k C c =
      (Coalgebra.comul (R := k) (A := C)).rTensor C (Coalgebra.comul c) := rfl

/-- Every $k$-coalgebra homomorphism $\Phi : C \to_{\mathrm{coalg}} D$ intertwines the second
iterated coproducts $\Delta_C^{(2)}$ and $\Delta_D^{(2)}$. -/
theorem CoalgHom.map_comulTwo (Φ : C →ₗc[k] D) (c : C) :
    Coalgebra.comulTwo k D (Φ c) =
      TensorProduct.map (TensorProduct.map Φ.toLinearMap Φ.toLinearMap)
        Φ.toLinearMap (Coalgebra.comulTwo k C c) := by
  rw [Coalgebra.comulTwo_apply, ← CoalgHomClass.map_comp_comul_apply (R := k) Φ c]
  have hcomp : LinearMap.rTensor D (Coalgebra.comul (R := k) (A := D)) ∘ₗ
        TensorProduct.map Φ.toLinearMap Φ.toLinearMap =
      TensorProduct.map (TensorProduct.map Φ.toLinearMap Φ.toLinearMap)
        Φ.toLinearMap ∘ₗ LinearMap.rTensor C (Coalgebra.comul (R := k) (A := C)) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun hcomp (Coalgebra.comul c)

end CoalgebraIteratedComul

namespace Bialgebra

section TensorPairing

variable {k A B C D : Type*} [CommSemiring k]
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D]

/-- Tensor product of two $k$-bilinear pairings $P : A \to_k B \to_k k$ and
$Q : C \to_k D \to_k k$, characterized on pure tensors by
$(P \otimes Q)(a \otimes c, b \otimes d) = P(a, b) Q(c, d)$. -/
noncomputable def tensorPairing (P : A →ₗ[k] B →ₗ[k] k) (Q : C →ₗ[k] D →ₗ[k] k) :
    (A ⊗[k] C) →ₗ[k] (B ⊗[k] D) →ₗ[k] k :=
  (LinearMap.llcomp k (B ⊗[k] D) (k ⊗[k] k) k (_root_.TensorProduct.lid k k).toLinearMap).comp
    ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) B D k k).comp
      (_root_.TensorProduct.map P Q))

/-- Explicit linear-map composition definition of `Bialgebra.tensorPairing`. -/
theorem tensorPairing_def (P : A →ₗ[k] B →ₗ[k] k) (Q : C →ₗ[k] D →ₗ[k] k) :
    tensorPairing P Q =
      (LinearMap.llcomp k (B ⊗[k] D) (k ⊗[k] k) k (_root_.TensorProduct.lid k k).toLinearMap).comp
        ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) B D k k).comp
          (_root_.TensorProduct.map P Q)) := rfl

/-- Evaluation of the tensor-product $k$-bilinear pairing `tensorPairing P Q` on pure tensors
`a ⊗ₜ[k] c` and `b ⊗ₜ[k] d`. -/
@[simp, grind =]
theorem tensorPairing_tmul (P : A →ₗ[k] B →ₗ[k] k) (Q : C →ₗ[k] D →ₗ[k] k)
    (a : A) (c : C) (b : B) (d : D) :
    tensorPairing P Q (a ⊗ₜ[k] c) (b ⊗ₜ[k] d) = P a b * Q c d := by
  simp [tensorPairing]

end TensorPairing

section SkewPairing

variable {k A A' B B' : Type*} [CommSemiring k]
  [Semiring A] [Bialgebra k A] [Semiring A'] [Bialgebra k A']
  [Semiring B] [Bialgebra k B] [Semiring B'] [Bialgebra k B']

/-- A $k$-bilinear form $P : A \to_k B \to_k k$ between two $k$-bialgebras $A$ and $B$ is a
skew (Drinfeld) bialgebra pairing if multiplication in $B$ is dual to $\Delta_A$, multiplication
in $A$ is dual to $\Delta_B^{\mathrm{op}}$, and the multiplicative units $1_A$ and $1_B$ are dual
to the counits $\varepsilon_B$ and $\varepsilon_A$. -/
structure IsSkewPairing (P : A →ₗ[k] B →ₗ[k] k) : Prop where
  /-- Right multiplication-comultiplication duality:
  $P(a, b_1 b_2) = (P \otimes P)(\Delta_A(a), b_1 \otimes b_2)$. -/
  pair_mul_right (a : A) (b₁ b₂ : B) :
    P a (b₁ * b₂) = tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[k] b₂)
  /-- Skew left multiplication-comultiplication duality:
  $P(a_1 a_2, b) = (P \otimes P)(a_1 \otimes a_2, \Delta_B^{\mathrm{op}}(b))$. -/
  pair_mul_left (a₁ a₂ : A) (b : B) :
    P (a₁ * a₂) b = tensorPairing P P (a₁ ⊗ₜ[k] a₂) (Coalgebra.comulOp b)
  /-- Left unit-counit duality: $P(1_A, b) = \varepsilon_B(b)$. -/
  pair_one_left (b : B) : P 1 b = Coalgebra.counit b
  /-- Right unit-counit duality: $P(a, 1_B) = \varepsilon_A(a)$. -/
  pair_one_right (a : A) : P a 1 = Coalgebra.counit a

/-- Characterization of `Bialgebra.IsSkewPairing` by its four defining identities. -/
@[grind =]
theorem isSkewPairing_iff (P : A →ₗ[k] B →ₗ[k] k) :
    IsSkewPairing P ↔
      (∀ (a : A) (b₁ b₂ : B),
        P a (b₁ * b₂) = tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[k] b₂)) ∧
      (∀ (a₁ a₂ : A) (b : B),
        P (a₁ * a₂) b = tensorPairing P P (a₁ ⊗ₜ[k] a₂) (Coalgebra.comulOp b)) ∧
      (∀ b : B, P 1 b = Coalgebra.counit b) ∧
      (∀ a : A, P a 1 = Coalgebra.counit a) :=
  ⟨fun h ↦ ⟨h.pair_mul_right, h.pair_mul_left, h.pair_one_left, h.pair_one_right⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Under a skew bialgebra pairing $P$, pairing a product $a_1 a_2$ on the left against an element
$b \in B$ with pure coproduct $\Delta_B(b) = b_1 \otimes b_2$ factors as $P(a_1, b_2) P(a_2, b_1)$.
-/
theorem IsSkewPairing.pair_mul_left_of_comul_eq_tmul {P : A →ₗ[k] B →ₗ[k] k}
    (hP : IsSkewPairing P) {b b₁ b₂ : B} (hb : Coalgebra.comul (R := k) b = b₁ ⊗ₜ[k] b₂)
    (a₁ a₂ : A) :
    P (a₁ * a₂) b = P a₁ b₂ * P a₂ b₁ := by
  rw [hP.pair_mul_left, Coalgebra.comulOp_apply, hb, _root_.TensorProduct.comm_tmul,
    tensorPairing_tmul]

/-- Under a skew bialgebra pairing $P$, pairing an element $a \in A$ with pure coproduct
$\Delta_A(a) = a_1 \otimes a_2$ against a product $b_1 b_2$ factors as $P(a_1, b_1) P(a_2, b_2)$. -/
theorem IsSkewPairing.pair_mul_right_of_comul_eq_tmul {P : A →ₗ[k] B →ₗ[k] k}
    (hP : IsSkewPairing P) {a a₁ a₂ : A} (ha : Coalgebra.comul (R := k) a = a₁ ⊗ₜ[k] a₂)
    (b₁ b₂ : B) :
    P a (b₁ * b₂) = P a₁ b₁ * P a₂ b₂ := by
  rw [hP.pair_mul_right, ha, tensorPairing_tmul]

/-- Under a skew bialgebra pairing $P$, pairing a power $a^n$ on the left against a group-like
element $g \in B$ yields $P(a, g)^n$. -/
theorem IsSkewPairing.pair_pow_left_of_isGroupLikeElem {P : A →ₗ[k] B →ₗ[k] k}
    (hP : IsSkewPairing P) {g : B} (hg : IsGroupLikeElem k g) (a : A) (n : ℕ) :
    P (a ^ n) g = (P a g) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hP.pair_one_left, hg.counit_eq_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, hP.pair_mul_left_of_comul_eq_tmul hg.comul_eq_tmul_self, ih]

/-- Under a skew bialgebra pairing $P$, pairing a group-like element $g \in A$ against a power
$b^n$ on the right yields $P(g, b)^n$. -/
theorem IsSkewPairing.pair_pow_right_of_isGroupLikeElem {P : A →ₗ[k] B →ₗ[k] k}
    (hP : IsSkewPairing P) {g : A} (hg : IsGroupLikeElem k g) (b : B) (n : ℕ) :
    P g (b ^ n) = (P g b) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hP.pair_one_right, hg.counit_eq_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, hP.pair_mul_right_of_comul_eq_tmul hg.comul_eq_tmul_self, ih]

/-- For a skew bialgebra pairing $P$, an invertible element $u \in A^\times$, and a group-like unit
$v \in B^\times$, the Cartan pairing $P(u, v) \in k^\times$ is invertible with inverse
$P(u^{-1}, v)$. -/
noncomputable def IsSkewPairing.pairUnits {P : A →ₗ[k] B →ₗ[k] k} (hP : IsSkewPairing P)
    (u : Aˣ) (v : Bˣ) (hv : IsGroupLikeElem k (v : B)) : kˣ where
  val := P u v
  inv := P ↑u⁻¹ v
  val_inv := by
    rw [← hP.pair_mul_left_of_comul_eq_tmul hv.comul_eq_tmul_self, Units.mul_inv,
      hP.pair_one_left, hv.counit_eq_one]
  inv_val := by
    rw [← hP.pair_mul_left_of_comul_eq_tmul hv.comul_eq_tmul_self, Units.inv_mul,
      hP.pair_one_left, hv.counit_eq_one]

/-- The underlying scalar of the Cartan pairing unit `hP.pairUnits u v hv` is `P u v`. -/
@[simp, grind =]
theorem IsSkewPairing.val_pairUnits {P : A →ₗ[k] B →ₗ[k] k} (hP : IsSkewPairing P)
    (u : Aˣ) (v : Bˣ) (hv : IsGroupLikeElem k (v : B)) :
    (hP.pairUnits u v hv : k) = P u v := rfl

/-- The underlying scalar of the inverse Cartan pairing unit `(hP.pairUnits u v hv)⁻¹` is
`P ↑u⁻¹ v`. -/
@[simp, grind =]
theorem IsSkewPairing.val_inv_pairUnits {P : A →ₗ[k] B →ₗ[k] k} (hP : IsSkewPairing P)
    (u : Aˣ) (v : Bˣ) (hv : IsGroupLikeElem k (v : B)) :
    (↑(hP.pairUnits u v hv)⁻¹ : k) = P ↑u⁻¹ v := rfl

/-- When both $u \in A^\times$ and $v \in B^\times$ are group-like under a skew bialgebra pairing
$P$, the inverse of $P(u, v)$ also equals $P(u, v^{-1})$. -/
theorem IsSkewPairing.pair_inv_right_eq {P : A →ₗ[k] B →ₗ[k] k} (hP : IsSkewPairing P)
    (u : Aˣ) (v : Bˣ) (hu : IsGroupLikeElem k (u : A)) (hv : IsGroupLikeElem k (v : B)) :
    P u ↑v⁻¹ = P ↑u⁻¹ v := by
  apply (Units.mul_right_inj (hP.pairUnits u v hv)).mp
  change P u v * P u ↑v⁻¹ = P u v * P ↑u⁻¹ v
  rw [← hP.pair_mul_right_of_comul_eq_tmul hu.comul_eq_tmul_self, Units.mul_inv,
    hP.pair_one_right, hu.counit_eq_one,
    ← hP.pair_mul_left_of_comul_eq_tmul hv.comul_eq_tmul_self, Units.mul_inv,
    hP.pair_one_left, hv.counit_eq_one]

/-- Pullback of a skew $k$-bialgebra pairing along $k$-bialgebra homomorphisms
$f : A \to_{\mathrm{bialg}} A'$ and $g : B \to_{\mathrm{bialg}} B'$. -/
theorem IsSkewPairing.comp_bialgHom {P' : A' →ₗ[k] B' →ₗ[k] k} (hP' : IsSkewPairing P')
    (f : A →ₐc[k] A') (g : B →ₐc[k] B') :
    IsSkewPairing ((P'.comp f.toAlgHom.toLinearMap).compl₂ g.toAlgHom.toLinearMap) where
  pair_mul_right a b₁ b₂ := by
    let Q := (P'.comp f.toAlgHom.toLinearMap).compl₂ g.toAlgHom.toLinearMap
    have htp : ∀ x : A ⊗[k] A, tensorPairing Q Q x (b₁ ⊗ₜ[k] b₂) =
        tensorPairing P' P' (_root_.TensorProduct.map (f : A →ₗ[k] A') (f : A →ₗ[k] A') x)
          (g b₁ ⊗ₜ[k] g b₂) := fun x ↦
      _root_.TensorProduct.inductionOn x (fun _ _ ↦ by simp [Q])
        (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    simpa [Q, map_mul, hP'.pair_mul_right, CoalgHomClass.map_comp_comul_apply] using
      (htp (Coalgebra.comul a)).symm
  pair_mul_left a₁ a₂ b := by
    let Q := (P'.comp f.toAlgHom.toLinearMap).compl₂ g.toAlgHom.toLinearMap
    have htp : ∀ y : B ⊗[k] B,
        tensorPairing Q Q (a₁ ⊗ₜ[k] a₂) (_root_.TensorProduct.comm k B B y) =
          tensorPairing P' P' (f a₁ ⊗ₜ[k] f a₂)
            (_root_.TensorProduct.comm k B' B'
              (_root_.TensorProduct.map (g : B →ₗ[k] B') (g : B →ₗ[k] B') y)) :=
      fun y ↦ _root_.TensorProduct.inductionOn y (fun _ _ ↦ by simp [Q])
        (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    simpa [Q, map_mul, hP'.pair_mul_left, Coalgebra.comulOp_apply,
      CoalgHomClass.map_comp_comul_apply] using (htp (Coalgebra.comul b)).symm
  pair_one_left b := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      BialgHom.coe_toAlgHom, map_one, hP'.pair_one_left, CoalgHomClass.counit_comp_apply]
  pair_one_right a := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      BialgHom.coe_toAlgHom, map_one, hP'.pair_one_right, CoalgHomClass.counit_comp_apply]

/-- Invariance of `Bialgebra.IsSkewPairing` under $k$-bialgebra equivalences
$e_A : A \simeq_{\mathrm{bialg}} A'$ and $e_B : B \simeq_{\mathrm{bialg}} B'$. -/
theorem isSkewPairing_comp_iff (eA : A ≃ₐc[k] A') (eB : B ≃ₐc[k] B')
    (P' : A' →ₗ[k] B' →ₗ[k] k) :
    IsSkewPairing ((P'.comp eA.toBialgHom.toAlgHom.toLinearMap).compl₂
      eB.toBialgHom.toAlgHom.toLinearMap) ↔ IsSkewPairing P' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_bialgHom eA.toBialgHom eB.toBialgHom⟩
  have h' := h.comp_bialgHom eA.symm.toBialgHom eB.symm.toBialgHom
  have hP : (((P'.comp eA.toBialgHom.toAlgHom.toLinearMap).compl₂
      eB.toBialgHom.toAlgHom.toLinearMap).comp
      eA.symm.toBialgHom.toAlgHom.toLinearMap).compl₂
      eB.symm.toBialgHom.toAlgHom.toLinearMap = P' := by ext a' b'; simp
  rwa [hP] at h'

/-- On any commutative semiring $k$ viewed as a $k$-bialgebra over itself, scalar multiplication
`LinearMap.mul k k` is a skew bialgebra pairing. -/
theorem isSkewPairing_mul : IsSkewPairing (LinearMap.mul k k) where
  pair_mul_right a b₁ b₂ := by
    simp only [CommSemiring.comul_apply, tensorPairing_tmul, LinearMap.mul_apply', one_mul,
      mul_left_comm]
  pair_mul_left a₁ a₂ b := by
    simp only [Coalgebra.comulOp_apply, CommSemiring.comul_apply, _root_.TensorProduct.comm_tmul,
      tensorPairing_tmul, LinearMap.mul_apply', mul_one, mul_assoc, mul_comm b]
  pair_one_left b := by simp
  pair_one_right a := by simp

/-- Positive witness on $\mathbb{Q}$: `LinearMap.mul ℚ ℚ` is a skew bialgebra pairing. -/
theorem isSkewPairing_mul_rat : IsSkewPairing (LinearMap.mul ℚ ℚ) :=
  isSkewPairing_mul

/-- Over any nontrivial commutative semiring $k$ and $k$-bialgebras $A, B$, the zero
bilinear form $0 : A \to_k B \to_k k$ is not a skew bialgebra pairing. -/
theorem not_isSkewPairing_zero [Nontrivial k] :
    ¬ IsSkewPairing (0 : A →ₗ[k] B →ₗ[k] k) := fun h ↦ by
  simpa using h.pair_one_left (1 : B)

/-- Negative witness on $\mathbb{Q}$: the zero bilinear form $0 : \mathbb{Q} \to_{\mathbb{Q}}
\mathbb{Q} \to_{\mathbb{Q}} \mathbb{Q}$ is not a skew bialgebra pairing. -/
theorem not_isSkewPairing_zero_rat : ¬ IsSkewPairing (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) :=
  not_isSkewPairing_zero

end SkewPairing

section TripleDrinfeldMap

variable {k A₁ B₁ : Type*} [CommSemiring k]
  [AddCommMonoid A₁] [Module k A₁]
  [Semiring B₁] [HopfAlgebra k B₁]

/-- Triple Drinfeld contraction map
$\mathcal{T}_P : ((A_1 \otimes_k A_1) \otimes_k A_1) \to_k ((B_1 \otimes_k B_1) \otimes_k B_1)
\to_k A_1 \otimes_k B_1$ sending
$((a_1 \otimes a_2) \otimes a_3, (b_1 \otimes b_2) \otimes b_3) \mapsto
P(a_1, S(b_1)) P(a_3, b_3) (a_2 \otimes b_2)$. -/
noncomputable def tripleDrinfeldMap (P : A₁ →ₗ[k] B₁ →ₗ[k] k) :
    ((A₁ ⊗[k] A₁) ⊗[k] A₁) →ₗ[k] ((B₁ ⊗[k] B₁) ⊗[k] B₁) →ₗ[k] A₁ ⊗[k] B₁ :=
  (LinearMap.llcomp k ((B₁ ⊗[k] B₁) ⊗[k] B₁) ((k ⊗[k] (A₁ ⊗[k] B₁)) ⊗[k] k) (A₁ ⊗[k] B₁)
    ((_root_.TensorProduct.lid k (A₁ ⊗[k] B₁)).toLinearMap ∘ₗ
      (_root_.TensorProduct.rid k (k ⊗[k] (A₁ ⊗[k] B₁))).toLinearMap)).comp <|
    (_root_.TensorProduct.homTensorHomMap (RingHom.id k) (B₁ ⊗[k] B₁) B₁
        (k ⊗[k] (A₁ ⊗[k] B₁)) k).comp <|
      _root_.TensorProduct.map
        ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) B₁ B₁ k (A₁ ⊗[k] B₁)).comp
          (_root_.TensorProduct.map
            (P.compl₂ (HopfAlgebra.antipode k))
            (_root_.TensorProduct.mk k A₁ B₁)))
        P

/-- Explicit linear-map composition definition of `Bialgebra.tripleDrinfeldMap`. -/
theorem tripleDrinfeldMap_def (P : A₁ →ₗ[k] B₁ →ₗ[k] k) :
    tripleDrinfeldMap P =
      (LinearMap.llcomp k ((B₁ ⊗[k] B₁) ⊗[k] B₁) ((k ⊗[k] (A₁ ⊗[k] B₁)) ⊗[k] k) (A₁ ⊗[k] B₁)
        ((_root_.TensorProduct.lid k (A₁ ⊗[k] B₁)).toLinearMap ∘ₗ
          (_root_.TensorProduct.rid k (k ⊗[k] (A₁ ⊗[k] B₁))).toLinearMap)).comp
        ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) (B₁ ⊗[k] B₁) B₁
            (k ⊗[k] (A₁ ⊗[k] B₁)) k).comp
          (_root_.TensorProduct.map
            ((_root_.TensorProduct.homTensorHomMap (RingHom.id k) B₁ B₁ k (A₁ ⊗[k] B₁)).comp
              (_root_.TensorProduct.map
                (P.compl₂ (HopfAlgebra.antipode k))
                (_root_.TensorProduct.mk k A₁ B₁)))
            P)) := rfl

/-- Evaluation of `tripleDrinfeldMap P` on threefold pure tensors yields
`(P a₁ (S b₁) * P a₃ b₃) • (a₂ ⊗ₜ[k] b₂)`. -/
@[simp, grind =]
theorem tripleDrinfeldMap_tmul (P : A₁ →ₗ[k] B₁ →ₗ[k] k)
    (a₁ a₂ a₃ : A₁) (b₁ b₂ b₃ : B₁) :
    tripleDrinfeldMap P ((a₁ ⊗ₜ[k] a₂) ⊗ₜ[k] a₃) ((b₁ ⊗ₜ[k] b₂) ⊗ₜ[k] b₃) =
      (P a₁ (HopfAlgebra.antipode k b₁) * P a₃ b₃) • (a₂ ⊗ₜ[k] b₂) := by
  simp [tripleDrinfeldMap, mul_comm, mul_smul]

end TripleDrinfeldMap

section DrinfeldCommTerm

variable {k A₁ A₂ B₁ B₂ : Type*} [CommSemiring k]
  [AddCommMonoid A₁] [Module k A₁] [Coalgebra k A₁]
  [AddCommMonoid A₂] [Module k A₂] [Coalgebra k A₂]
  [Semiring B₁] [HopfAlgebra k B₁]
  [Semiring B₂] [HopfAlgebra k B₂]

/-- Drinfeld double commutation map $\mathcal{D}_P : A_1 \to_k B_1 \to_k A_1 \otimes_k B_1$
associated to a $k$-bilinear pairing $P : A_1 \to_k B_1 \to_k k$, defined by
$\mathcal{D}_P(a, b) = \mathcal{T}_P(\Delta_{A_1}^{(2)}(a), \Delta_{B_1}^{(2)}(b))$. -/
noncomputable def drinfeldCommTerm (P : A₁ →ₗ[k] B₁ →ₗ[k] k) :
    A₁ →ₗ[k] B₁ →ₗ[k] A₁ ⊗[k] B₁ :=
  ((tripleDrinfeldMap P).comp (Coalgebra.comulTwo k A₁)).compl₂ (Coalgebra.comulTwo k B₁)

/-- Explicit linear-map composition definition of `Bialgebra.drinfeldCommTerm`. -/
theorem drinfeldCommTerm_def (P : A₁ →ₗ[k] B₁ →ₗ[k] k) :
    drinfeldCommTerm P =
      ((tripleDrinfeldMap P).comp (Coalgebra.comulTwo k A₁)).compl₂ (Coalgebra.comulTwo k B₁) :=
  rfl

/-- Evaluating `drinfeldCommTerm P` at `(a, b)` contracts the second iterated coproducts
`Coalgebra.comulTwo k A₁ a` and `Coalgebra.comulTwo k B₁ b` via `tripleDrinfeldMap P`. -/
@[simp, grind =]
theorem drinfeldCommTerm_apply (P : A₁ →ₗ[k] B₁ →ₗ[k] k) (a : A₁) (b : B₁) :
    drinfeldCommTerm P a b =
      tripleDrinfeldMap P (Coalgebra.comulTwo k A₁ a) (Coalgebra.comulTwo k B₁ b) := rfl

/-- If coalgebra morphisms $\Phi_A : A_1 \to_{\mathrm{coalg}} A_2$ and
$\Phi_B : B_1 \to_{\mathrm{coalg}} B_2$ preserve bilinear pairings and $\Phi_B$ commutes with the
antipode $S$, then $\Phi_A \otimes \Phi_B$ intertwines $\mathcal{D}_{P_1}$ and
$\mathcal{D}_{P_2}$. -/
theorem map_drinfeldCommTerm_of_pair_eq (P₁ : A₁ →ₗ[k] B₁ →ₗ[k] k)
    (P₂ : A₂ →ₗ[k] B₂ →ₗ[k] k) (ΦA : A₁ →ₗc[k] A₂) (ΦB : B₁ →ₗc[k] B₂)
    (hpair : ∀ a b, P₂ (ΦA a) (ΦB b) = P₁ a b)
    (hSB : ∀ b, HopfAlgebra.antipode k (ΦB b) = ΦB (HopfAlgebra.antipode k b))
    (a : A₁) (b : B₁) :
    _root_.TensorProduct.map ΦA.toLinearMap ΦB.toLinearMap (drinfeldCommTerm P₁ a b) =
      drinfeldCommTerm P₂ (ΦA a) (ΦB b) := by
  let L : ((A₁ ⊗[k] A₁) ⊗[k] A₁) →ₗ[k] ((B₁ ⊗[k] B₁) ⊗[k] B₁) →ₗ[k] A₂ ⊗[k] B₂ :=
    ((tripleDrinfeldMap P₂).comp
      (_root_.TensorProduct.map (_root_.TensorProduct.map ΦA.toLinearMap ΦA.toLinearMap)
        ΦA.toLinearMap)).compl₂
      (_root_.TensorProduct.map (_root_.TensorProduct.map ΦB.toLinearMap ΦB.toLinearMap)
        ΦB.toLinearMap)
  let R : ((A₁ ⊗[k] A₁) ⊗[k] A₁) →ₗ[k] ((B₁ ⊗[k] B₁) ⊗[k] B₁) →ₗ[k] A₂ ⊗[k] B₂ :=
    (LinearMap.llcomp k ((B₁ ⊗[k] B₁) ⊗[k] B₁) (A₁ ⊗[k] B₁) (A₂ ⊗[k] B₂)
      (_root_.TensorProduct.map ΦA.toLinearMap ΦB.toLinearMap)).comp (tripleDrinfeldMap P₁)
  have hLR : L = R := _root_.TensorProduct.ext_threefold fun _ _ _ ↦
    _root_.TensorProduct.ext_threefold fun _ _ _ ↦ by simp [L, R, hSB, hpair]
  rw [drinfeldCommTerm_apply, drinfeldCommTerm_apply,
    CoalgHom.map_comulTwo ΦA a, CoalgHom.map_comulTwo ΦB b]
  exact (LinearMap.congr_fun
    (LinearMap.congr_fun hLR (Coalgebra.comulTwo k A₁ a)) (Coalgebra.comulTwo k B₁ b)).symm

/-- Any coalgebra morphism $\Phi_A : A_1 \to_{\mathrm{coalg}} A_2$ paired with a bialgebra
homomorphism $\Phi_B : B_1 \to_{\mathrm{bialg}} B_2$ between Hopf algebras that preserves the
bilinear pairings automatically intertwines $\mathcal{D}_{P_1}$ and $\mathcal{D}_{P_2}$. -/
theorem map_drinfeldCommTerm_of_bialgHom (P₁ : A₁ →ₗ[k] B₁ →ₗ[k] k)
    (P₂ : A₂ →ₗ[k] B₂ →ₗ[k] k) (ΦA : A₁ →ₗc[k] A₂) (ΦB : B₁ →ₐc[k] B₂)
    (hpair : ∀ a b, P₂ (ΦA a) (ΦB b) = P₁ a b) (a : A₁) (b : B₁) :
    _root_.TensorProduct.map ΦA.toLinearMap ΦB.toCoalgHom.toLinearMap
      (drinfeldCommTerm P₁ a b) = drinfeldCommTerm P₂ (ΦA a) (ΦB b) :=
  map_drinfeldCommTerm_of_pair_eq P₁ P₂ ΦA ΦB.toCoalgHom hpair
    (fun x ↦ (BialgHomClass.map_antipode ΦB x).symm) a b

end DrinfeldCommTerm

section OrthogonalPairingLinearIndependence

variable {R A B ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- If $(u_i)_{i \in \iota}$ in $A$ and $(v_i)_{i \in \iota}$ in $B$ are pairwise orthogonal under
an $R$-bilinear pairing $P : A \to_R B \to_R R$ and each diagonal value $P(u_i, v_i)$ is right
regular in $R$, then $(u_i)_{i \in \iota}$ is $R$-linearly independent in $A$. -/
theorem linearIndependent_left_of_pair_eq_zero (P : A →ₗ[R] B →ₗ[R] R) {u : ι → A} {v : ι → B}
    (horth : ∀ ⦃i j : ι⦄, i ≠ j → P (u i) (v j) = 0)
    (hreg : ∀ i : ι, IsRightRegular (P (u i) (v i))) : LinearIndependent R u := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hpair : P (∑ j ∈ s, g j • u j) (v i) = 0 := by
    rw [hsum, map_zero, LinearMap.zero_apply]
  have hexpand : P (∑ j ∈ s, g j • u j) (v i) = g i * P (u i) (v i) := by
    rw [map_sum, LinearMap.sum_apply]
    refine (Finset.sum_eq_single i ?_ (fun hnot ↦ absurd hi hnot)).trans ?_
    · intro j _ hji
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, horth hji, mul_zero]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact hreg i ((hexpand ▸ hpair).trans (zero_mul (P (u i) (v i))).symm)

/-- If $(u_i)_{i \in \iota}$ in $A$ and $(v_i)_{i \in \iota}$ in $B$ are pairwise orthogonal under
an $R$-bilinear pairing $P : A \to_R B \to_R R$ and each diagonal value $P(u_i, v_i)$ is right
regular in $R$, then $(v_i)_{i \in \iota}$ is $R$-linearly independent in $B$. -/
theorem linearIndependent_right_of_pair_eq_zero (P : A →ₗ[R] B →ₗ[R] R) {u : ι → A} {v : ι → B}
    (horth : ∀ ⦃i j : ι⦄, i ≠ j → P (u i) (v j) = 0)
    (hreg : ∀ i : ι, IsRightRegular (P (u i) (v i))) : LinearIndependent R v :=
  linearIndependent_left_of_pair_eq_zero P.flip (v := u) (fun _ _ hij ↦ horth hij.symm) hreg

end OrthogonalPairingLinearIndependence

end Bialgebra
