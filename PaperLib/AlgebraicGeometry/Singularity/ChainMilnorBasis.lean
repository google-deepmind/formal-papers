module

public import PaperLib.AlgebraicGeometry.Singularity.AtomicExponent
public import PaperLib.AlgebraicGeometry.Singularity.MonomialMilnorBasis

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Monomial Bases and Poincaré Duality for Chain Invertible Milnor Algebras

Constructive Kreuzer--Krawitz monomial `Module.Basis` structures for the polynomial Milnor algebras
`MvPolynomial.MilnorAlgebra` and weighted-homogeneous Jacobian pieces
`MvPolynomial.weightedJacobianPiece` of Kreuzer--Skarke atomic chain invertible polynomials
$W_{C(a)} = \sum_{i = 0}^{n - 2} X_i^{a_i} X_{i + 1} + X_{n - 1}^{a_{n - 1}}$ and their
Berglund--Hübsch transposes $W_{C(a)^{\mathsf{T}}}$, together with the combinatorial Poincaré
duality exponent involution $\mu \mapsto \hat{\mu}$, top-degree vanishing, and Gorenstein symmetry
of graded-piece dimensions, established under standard Lean axioms.

## Main declarations

- `Matrix.IsChainMilnorExponent`, `Matrix.instDecidableIsChainMilnorExponent`,
  `Matrix.instFintypeSubtypeIsChainMilnorExponent`, `Matrix.zero_isChainMilnorExponent`,
  `Matrix.chainDualExponent`, `Matrix.isChainMilnorExponent_chainDualExponent`,
  `Matrix.chainDualExponent_chainDualExponent`, `Matrix.sum_mul_add_chainDualExponent_eq`,
  `Matrix.sum_mul_le_of_isChainMilnorExponent`.
- `MvPolynomial.X_zero_pow_pred_mul_X_one_mem_jacobianIdeal_chain`,
  `MvPolynomial.X_pow_mul_X_succ_mem_jacobianIdeal_chain`,
  `MvPolynomial.X_last_pow_mem_jacobianIdeal_chain`, `MvPolynomial.chainMilnorBasis`,
  `MvPolynomial.finrank_milnorAlgebra_chainExponentMatrix`,
  `MvPolynomial.chainWeightedJacobianBasis`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainExponentMatrix`,
  `MvPolynomial.chainTransposeMilnorBasis`, `MvPolynomial.chainTransposeWeightedJacobianBasis`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainTranspose`,
  `MvPolynomial.chainWeight_eq_of_isWeightedHomogeneous`,
  `MvPolynomial.weightedJacobianPiece_chainExponentMatrix_eq_bot_of_gt`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainExponentMatrix_symm`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainExponentMatrix_zero`,
  `MvPolynomial.weightedJacobianPiece_chainTranspose_eq_bot_of_gt`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainTranspose_symm`,
  `MvPolynomial.finrank_weightedJacobianPiece_chainTranspose_zero`,
  `MvPolynomial.finrank_milnorAlgebra_d4ExponentMatrix`.

## References

* Alexander Belavin, Vladimir Belavin, Gleb Koshevoy, *Periods of the multiple
  Berglund–Hübsch–Krawitz mirrors*, arXiv:2012.03320 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-- Kreuzer--Krawitz admissible Milnor exponent predicate for the $n$-variable chain polynomial
$W_{C(a)} = \sum_{i = 0}^{n - 2} X_i^{a_i} X_{i + 1} + X_{n - 1}^{a_{n - 1}}$. -/
def IsChainMilnorExponent : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | 0, _, _ => True
  | 1, a, μ => μ 0 + 1 < a 0
  | n + 2, a, μ =>
    (∀ i : Fin (n + 2), μ i < a i) ∧ (μ 0 + 1 < a 0 ∨ (μ 0 + 1 = a 0 ∧ μ 1 = 0 ∧
      IsChainMilnorExponent (fun i : Fin n ↦ a i.succ.succ) (fun i : Fin n ↦ μ i.succ.succ)))

/-- Zero-variable base case for `Matrix.IsChainMilnorExponent`. -/
@[simp, grind =]
theorem isChainMilnorExponent_zero (a μ : Fin 0 → ℕ) : IsChainMilnorExponent a μ ↔ True := by rfl

/-- One-variable base case for `Matrix.IsChainMilnorExponent`. -/
@[simp, grind =]
theorem isChainMilnorExponent_one (a μ : Fin 1 → ℕ) :
    IsChainMilnorExponent a μ ↔ μ 0 + 1 < a 0 := by rfl

/-- Two-step recursive unfolding of `Matrix.IsChainMilnorExponent`. -/
theorem isChainMilnorExponent_add_two {n : ℕ} (a μ : Fin (n + 2) → ℕ) :
    IsChainMilnorExponent a μ ↔ (∀ i : Fin (n + 2), μ i < a i) ∧ (μ 0 + 1 < a 0 ∨
      (μ 0 + 1 = a 0 ∧ μ 1 = 0 ∧ IsChainMilnorExponent (fun i : Fin n ↦ a i.succ.succ)
        (fun i : Fin n ↦ μ i.succ.succ))) := by rfl

/-- Admissible chain Milnor exponents satisfy $\mu_i < a_i$ for all $i$. -/
theorem IsChainMilnorExponent.lt :
    {n : ℕ} → {a μ : Fin n → ℕ} → IsChainMilnorExponent a μ → ∀ i : Fin n, μ i < a i
  | 0, _, _, _, i => Fin.elim0 i
  | 1, a, μ, h, i => by rw [Fin.eq_zero i]; rw [isChainMilnorExponent_one] at h; omega
  | _ + 2, _, _, h, i => h.1 i

/-- Decidability of `Matrix.IsChainMilnorExponent`. -/
instance instDecidableIsChainMilnorExponent :
    {n : ℕ} → (a μ : Fin n → ℕ) → Decidable (IsChainMilnorExponent a μ)
  | 0, a, μ => decidable_of_iff True (isChainMilnorExponent_zero a μ).symm
  | 1, a, μ => decidable_of_iff (μ 0 + 1 < a 0) (isChainMilnorExponent_one a μ).symm
  | n + 2, a, μ =>
    let _ := instDecidableIsChainMilnorExponent (fun i : Fin n ↦ a i.succ.succ)
      (fun i : Fin n ↦ μ i.succ.succ)
    decidable_of_iff _ (isChainMilnorExponent_add_two a μ).symm

/-- Finite-type instance on the subtype of admissible chain Milnor exponents. -/
instance instFintypeSubtypeIsChainMilnorExponent {n : ℕ} (a : Fin n → ℕ) :
    Fintype { μ : Fin n → ℕ // IsChainMilnorExponent a μ } :=
  Fintype.ofEquiv { f : ∀ i : Fin n, Fin (a i) // IsChainMilnorExponent a (fun i ↦ (f i).val) }
    { toFun := fun f ↦ ⟨fun i ↦ (f.val i).val, f.property⟩
      invFun := fun μ ↦ ⟨fun i ↦ ⟨μ.val i, μ.property.lt i⟩, μ.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The zero exponent tuple $0 \in \mathbb{N}^n$ is admissible when $a_i \ge 2$ for all $i$. -/
theorem zero_isChainMilnorExponent {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) :
    IsChainMilnorExponent a 0 := by
  match n, a, ha with
  | 0, _, _ => trivial
  | 1, a, ha => rw [isChainMilnorExponent_one]; simp only [Pi.zero_apply]; have := ha 0; omega
  | _ + 2, a, ha =>
    rw [isChainMilnorExponent_add_two]
    exact ⟨fun i ↦ by simp only [Pi.zero_apply]; have := ha i; omega,
      Or.inl (by simp only [Pi.zero_apply]; have := ha 0; omega)⟩

/-- Poincaré duality involution $\mu \mapsto \hat{\mu}$ on chain Milnor exponents for $W_{C(a)}$. -/
def chainDualExponent : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ℕ)
  | 0, _, μ => μ
  | 1, a, μ => fun _ ↦ a 0 - 2 - μ 0
  | n + 2, a, μ =>
    if μ 0 + 1 < a 0 then fun i ↦ if i = 0 then a 0 - 2 - μ 0 else a i - 1 - μ i
    else Fin.cons (a 0 - 1) (Fin.cons 0
      (chainDualExponent (fun i : Fin n ↦ a i.succ.succ) (fun i : Fin n ↦ μ i.succ.succ)))

/-- Zero-variable base case for `Matrix.chainDualExponent`. -/
@[simp, grind =]
theorem chainDualExponent_zero (a μ : Fin 0 → ℕ) : chainDualExponent a μ = μ := by rfl

/-- One-variable base case for `Matrix.chainDualExponent`. -/
@[simp, grind =]
theorem chainDualExponent_one (a μ : Fin 1 → ℕ) :
    chainDualExponent a μ = fun _ ↦ a 0 - 2 - μ 0 := by rfl

/-- Two-step recursive unfolding of `Matrix.chainDualExponent`. -/
theorem chainDualExponent_add_two {n : ℕ} (a μ : Fin (n + 2) → ℕ) :
    chainDualExponent a μ =
      if μ 0 + 1 < a 0 then fun i ↦ if i = 0 then a 0 - 2 - μ 0 else a i - 1 - μ i
      else Fin.cons (a 0 - 1) (Fin.cons 0
        (chainDualExponent (fun i : Fin n ↦ a i.succ.succ)
          (fun i : Fin n ↦ μ i.succ.succ))) := by rfl

/-- `Matrix.chainDualExponent` preserves `Matrix.IsChainMilnorExponent` when $a_i \ge 2$. -/
theorem isChainMilnorExponent_chainDualExponent :
    {n : ℕ} → {a μ : Fin n → ℕ} → (∀ i, 2 ≤ a i) → IsChainMilnorExponent a μ →
      IsChainMilnorExponent a (chainDualExponent a μ)
  | 0, _, _, _, _ => trivial
  | 1, a, μ, ha, hμ => by
    rw [isChainMilnorExponent_one] at hμ ⊢; have := ha 0; dsimp [chainDualExponent]; omega
  | n + 2, a, μ, ha, hμ => by
    rw [isChainMilnorExponent_add_two] at hμ ⊢; rw [chainDualExponent_add_two]
    rcases hμ with ⟨hlt, h0 | ⟨heq0, h1, htail⟩⟩
    · rw [ite_eq_left h0]
      refine ⟨fun i ↦ ?_, Or.inl (by simp only [↓reduceIte]; have := ha 0; omega)⟩
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> have := ha i <;> omega
    · rw [ite_eq_right (by omega)]
      have ih := isChainMilnorExponent_chainDualExponent (fun i : Fin n ↦ ha i.succ.succ) htail
      refine ⟨Fin.cases (by simp; have := ha 0; omega)
          (Fin.cases (by simp; have := ha 1; omega) fun k ↦ by simpa using ih.lt k),
        Or.inr ⟨by simp only [Fin.cons_zero]; have := ha 0; omega,
          by rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero],
          by simpa only [Fin.cons_succ] using ih⟩⟩

/-- `Matrix.chainDualExponent` is an involution on admissible chain exponents when $a_i \ge 2$. -/
theorem chainDualExponent_chainDualExponent :
    {n : ℕ} → {a μ : Fin n → ℕ} → (∀ i, 2 ≤ a i) → IsChainMilnorExponent a μ →
      chainDualExponent a (chainDualExponent a μ) = μ
  | 0, _, _, _, _ => rfl
  | 1, a, μ, ha, hμ => by
    ext i; rw [Fin.eq_zero i]; rw [isChainMilnorExponent_one] at hμ
    have := ha 0; dsimp [chainDualExponent]; omega
  | n + 2, a, μ, ha, hμ => by
    rw [isChainMilnorExponent_add_two] at hμ
    rcases hμ with ⟨hlt, h0 | ⟨heq0, h1, htail⟩⟩
    · have h0' : chainDualExponent a μ 0 + 1 < a 0 := by
        rw [chainDualExponent_add_two, ite_eq_left h0]; simp only [↓reduceIte]; have := ha 0; omega
      rw [chainDualExponent_add_two, ite_eq_left h0', chainDualExponent_add_two, ite_eq_left h0]
      ext i; by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;>
        have := hlt i <;> have := ha i <;> omega
    · have hnot' : ¬ (chainDualExponent a μ 0 + 1 < a 0) := by
        rw [chainDualExponent_add_two, ite_eq_right (by omega)]
        simp only [Fin.cons_zero]; have := ha 0; omega
      have hsub : (fun i : Fin n ↦ chainDualExponent a μ i.succ.succ) =
          chainDualExponent (fun i : Fin n ↦ a i.succ.succ) (fun i : Fin n ↦ μ i.succ.succ) :=
        funext fun i ↦ by rw [chainDualExponent_add_two, ite_eq_right (by omega)]; simp
      rw [chainDualExponent_add_two, ite_eq_right hnot', hsub,
        chainDualExponent_chainDualExponent (fun i : Fin n ↦ ha i.succ.succ) htail]
      ext i; revert i
      refine Fin.cases (by simp only [Fin.cons_zero]; have := ha 0; omega)
        (Fin.cases (by rw [Fin.cons_succ, Fin.cons_zero, Fin.succ_zero_eq_one, h1])
          (fun _ ↦ by simp only [Fin.cons_succ]))

private lemma sum_chain_caseA :
    {k : ℕ} → {a w : Fin (k + 1) → ℕ} → {D : ℕ} →
      (∀ t (ht : t + 1 < k + 1), a ⟨t, by omega⟩ * w ⟨t, by omega⟩ + w ⟨t + 1, ht⟩ = D) →
      a ⟨k, by omega⟩ * w ⟨k, by omega⟩ = D →
      w 0 * a 0 + ∑ i : Fin k, w i.succ * (a i.succ + 1) = (k + 1) * D
  | 0, _, _, _, _, hlast => by simpa [mul_comm] using hlast
  | k + 1, a, w, D, hadj, hlast => by
    rw [Fin.sum_univ_succ]
    have h0 : w 0 * a 0 + w (0 : Fin (k + 1)).succ = D := by
      simpa [mul_comm] using hadj 0 (by omega)
    have ih := sum_chain_caseA (a := fun i : Fin (k + 1) ↦ a i.succ)
      (w := fun i : Fin (k + 1) ↦ w i.succ) (fun t ht ↦ hadj (t + 1) (by omega)) hlast
    rw [mul_add, mul_one]; linarith

/-- Weighted degree complementarity
$\sum_i w_i \mu_i + \sum_i w_i \hat{\mu}_i + 2 \sum_i w_i = n D$. -/
theorem sum_mul_add_chainDualExponent_eq :
    {n : ℕ} → {a w μ : Fin n → ℕ} → {D : ℕ} →
      (ha : ∀ i, 2 ≤ a i) → (hμ : IsChainMilnorExponent a μ) →
      (hw_adj : ∀ t (ht : t + 1 < n),
        a ⟨t, by omega⟩ * w ⟨t, by omega⟩ + w ⟨t + 1, ht⟩ = D) →
      (hw_last : ∀ _ : 0 < n, a ⟨n - 1, by omega⟩ * w ⟨n - 1, by omega⟩ = D) →
      ∑ i : Fin n, w i * μ i + ∑ i : Fin n, w i * chainDualExponent a μ i +
        2 * ∑ i : Fin n, w i = n * D
  | 0, _, _, _, _, _, _, _, _ => by simp
  | 1, a, w, μ, D, ha, hμ, _, hw_last => by
    simp only [Fin.sum_univ_one, chainDualExponent_one]; rw [isChainMilnorExponent_one] at hμ
    have := ha 0; have hl : a 0 * w 0 = D := by simpa using hw_last (by omega)
    rw [show w 0 * μ 0 + w 0 * (a 0 - 2 - μ 0) + 2 * w 0 =
        w 0 * (μ 0 + (a 0 - 2 - μ 0) + 2) by ring,
      show μ 0 + (a 0 - 2 - μ 0) + 2 = a 0 by omega, mul_comm, hl, one_mul]
  | m + 2, a, w, μ, D, ha, hμ, hw_adj, hw_last => by
    rw [isChainMilnorExponent_add_two] at hμ; rw [chainDualExponent_add_two]
    rcases hμ with ⟨hlt, h0 | ⟨heq0, h1, htail⟩⟩
    · rw [ite_eq_left h0]
      have hcomb : ∑ i : Fin (m + 2), w i * μ i +
            ∑ i : Fin (m + 2), w i * (if i = 0 then a 0 - 2 - μ 0 else a i - 1 - μ i) +
            2 * ∑ i : Fin (m + 2), w i =
          w 0 * a 0 + ∑ i : Fin (m + 1), w i.succ * (a i.succ + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
        · simp only [↓reduceIte]; have := ha 0
          have h0a : μ 0 + (a 0 - 2 - μ 0) + 2 = a 0 := by omega
          linear_combination w 0 * h0a
        · simp only [Fin.succ_ne_zero, ↓reduceIte]; have hai := ha i.succ; have hlti := hlt i.succ
          have hia : μ i.succ + (a i.succ - 1 - μ i.succ) + 2 = a i.succ + 1 := by omega
          linear_combination w i.succ * hia
      rw [hcomb]; exact sum_chain_caseA hw_adj (hw_last (by omega))
    · rw [ite_eq_right (by omega)]
      have ih := sum_mul_add_chainDualExponent_eq (a := fun i : Fin m ↦ a i.succ.succ)
        (w := fun i : Fin m ↦ w i.succ.succ) (μ := fun i : Fin m ↦ μ i.succ.succ)
        (fun i ↦ ha i.succ.succ) htail (fun t ht ↦ hw_adj (t + 2) (by omega))
        (fun _ ↦ by simpa [show m - 1 + 2 = m + 2 - 1 by omega] using hw_last (by omega))
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.succ_zero_eq_one, h1]
      have hadj0 : a 0 * w 0 + w 1 = D := by simpa using hw_adj 0 (by omega)
      have ha0 := ha 0; have hμ0 : μ 0 + 1 = a 0 := by omega
      have hhead : w 0 * μ 0 + (w 0 * (a 0 - 1) + (w 1 * 0 + 0)) +
          2 * (w 0 + (w 1 + 0)) = 2 * D := by
        rw [show a 0 - 1 = μ 0 by omega]; linear_combination 2 * (w 0 * hμ0) + 2 * hadj0
      linarith

/-- Upper bound $\sum_i w_i \mu_i + 2 \sum_i w_i \le n D$ for admissible chain exponents $\mu$. -/
theorem sum_mul_le_of_isChainMilnorExponent {n : ℕ} {a w μ : Fin n → ℕ} {D : ℕ}
    (ha : ∀ i, 2 ≤ a i) (hμ : IsChainMilnorExponent a μ)
    (hw_adj : ∀ t (ht : t + 1 < n),
      a ⟨t, by omega⟩ * w ⟨t, by omega⟩ + w ⟨t + 1, ht⟩ = D)
    (hw_last : ∀ _ : 0 < n, a ⟨n - 1, by omega⟩ * w ⟨n - 1, by omega⟩ = D) :
    ∑ i : Fin n, w i * μ i + 2 * ∑ i : Fin n, w i ≤ n * D := by
  have heq := sum_mul_add_chainDualExponent_eq ha hμ hw_adj hw_last; omega

end Matrix

namespace MvPolynomial

open scoped Matrix

private lemma sum_erase_pair_eq_mv {ι M : Type*} [Fintype ι] [AddCommMonoid M] {i j : ι}
    (hij : j ≠ i) (f : ι → M) (h0 : ∀ k : ι, k ≠ i → k ≠ j → f k = 0) :
    (∑ k : ι, f k) = f i + f j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun k hk ↦ h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, add_zero]

section ChainMilnorBasis

private lemma chainExponentMatrix_eq_zero {n : ℕ} (a : Fin n → ℕ) {i j : Fin n}
    (hij : i ≠ j) (hsucc : i.val + 1 ≠ j.val) : Matrix.chainExponentMatrix a i j = 0 := by
  simp [hij, hsucc]

private lemma prod_X_pow_chain_row {K : Type*} [CommSemiring K] {n : ℕ} (a : Fin n → ℕ)
    (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j,
      (X k : MvPolynomial (Fin n) K) ^ Matrix.chainExponentMatrix a j k) =
    if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else 1 := by
  by_cases hlt : j.val + 1 < n
  · rw [dite_eq_left hlt]; let j1 : Fin n := ⟨j.val + 1, hlt⟩
    have hj1_ne : j1 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
    rw [Finset.prod_eq_single j1 (fun k hk hkj1 ↦ by
        rw [chainExponentMatrix_eq_zero a (Finset.mem_erase.mp hk).1.symm
          (fun h ↦ hkj1 (Fin.ext h.symm)), pow_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩))),
      show Matrix.chainExponentMatrix a j j1 = 1 by
        simp [Matrix.chainExponentMatrix_apply, hj1_ne.symm, j1], pow_one]
  · rw [dite_eq_right hlt]; exact Finset.prod_eq_one fun k hk ↦ by
      rw [chainExponentMatrix_eq_zero a (Finset.mem_erase.mp hk).1.symm (by omega), pow_zero]

private lemma pderiv_invertiblePoly_chainExponentMatrix {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin n → ℕ) (j : Fin n) :
    pderiv j (invertiblePoly K (Matrix.chainExponentMatrix a)) =
      C (a j : K) * (X j : MvPolynomial (Fin n) K) ^ (a j - 1) *
          (if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else 1) +
        (if hj : 0 < j.val then
          (X ⟨j.val - 1, by omega⟩ : MvPolynomial (Fin n) K) ^ a ⟨j.val - 1, by omega⟩
        else 0) := by
  rw [pderiv_invertiblePoly]
  have hdiag : Matrix.chainExponentMatrix a j j = a j := by simp
  by_cases hj0 : 0 < j.val
  · rw [dite_eq_left hj0]; let jp : Fin n := ⟨j.val - 1, by omega⟩
    have hjp_ne : jp ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [jp] at this; omega
    have hprod_jp : (∏ k ∈ Finset.univ.erase j,
        (X k : MvPolynomial (Fin n) K) ^ Matrix.chainExponentMatrix a jp k) = X jp ^ a jp := by
      rw [Finset.prod_eq_single jp (fun k hk hkj ↦ by
          rw [chainExponentMatrix_eq_zero a hkj.symm
            (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [jp] at h; omega))), pow_zero])
        (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hjp_ne, Finset.mem_univ jp⟩)))]
      simp
    rw [sum_erase_pair_eq_mv hjp_ne _ fun i hij hijp ↦ by
      rw [chainExponentMatrix_eq_zero a hij (fun h ↦ hijp (Fin.ext (by dsimp [jp]; omega))),
        Nat.cast_zero, map_zero, zero_mul]]
    rw [hdiag, prod_X_pow_chain_row, hprod_jp,
      show Matrix.chainExponentMatrix a jp j = 1 by
        simp [Matrix.chainExponentMatrix_apply, hjp_ne,
          show jp.val + 1 = j.val by dsimp [jp]; omega]]
    simp only [Nat.cast_one, map_one, Nat.sub_self, pow_zero, one_mul, mul_assoc, jp]
  · rw [dite_eq_right hj0, add_zero, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [chainExponentMatrix_eq_zero a hij (by omega), Nat.cast_zero, map_zero, zero_mul])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j))), hdiag, prod_X_pow_chain_row, mul_assoc]

private lemma cancel_lead_chain_mem {K : Type*} [Field K] {n : ℕ} (c : ℕ) (hc : (c : K) ≠ 0)
    {W p q : MvPolynomial (Fin n) K} (hp : C (c : K) * p + q ∈ jacobianIdeal W)
    (hq : q ∈ jacobianIdeal W) : p ∈ jacobianIdeal W := by
  have hsub := Ideal.sub_mem _ hp hq; rw [add_sub_cancel_right] at hsub
  have hmul := Ideal.mul_mem_left _ (C (c : K)⁻¹) hsub
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hmul

private lemma X_mul_chain_lead {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) (k : Fin n) (q : MvPolynomial (Fin n) K) :
    X k * (C (a k : K) * X k ^ (a k - 1) * q) =
      C (a k : K) * ((X k : MvPolynomial (Fin n) K) ^ a k * q) := by
  rw [show X k * (C (a k : K) * X k ^ (a k - 1) * q) =
    C (a k : K) * ((X k ^ (a k - 1) * X k) * q) by ring, ← pow_succ, Nat.sub_add_cancel (ha k)]

private lemma pderiv_chain_mem_jacobianIdeal (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → ℕ)
    (j : Fin n) :
    C (a j : K) * (X j : MvPolynomial (Fin n) K) ^ (a j - 1) *
        (if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else 1) +
      (if hj : 0 < j.val then
        (X ⟨j.val - 1, by omega⟩ : MvPolynomial (Fin n) K) ^ a ⟨j.val - 1, by omega⟩ else 0) ∈
      jacobianIdeal (invertiblePoly K (Matrix.chainExponentMatrix a)) := by
  simpa only [pderiv_invertiblePoly_chainExponentMatrix] using
    RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := K))
      (invertiblePoly K (Matrix.chainExponentMatrix a)) j

/-- In an $(m + 2)$-variable chain polynomial with $(a_0 : K) \neq 0$,
$X_0^{a_0 - 1} X_1 \in J(W_{C(a)})$. -/
theorem X_zero_pow_pred_mul_X_one_mem_jacobianIdeal_chain {K : Type*} [Field K] {m : ℕ}
    {a : Fin (m + 2) → ℕ} (ha0 : (a 0 : K) ≠ 0) :
    (X 0 : MvPolynomial (Fin (m + 2)) K) ^ (a 0 - 1) * X 1 ∈
      jacobianIdeal (invertiblePoly K (Matrix.chainExponentMatrix a)) := by
  have hpd := pderiv_chain_mem_jacobianIdeal K a (0 : Fin (m + 2))
  simp only [Fin.val_zero, Nat.zero_add, ↓reduceDIte, lt_self_iff_false,
    add_zero, show (⟨1, by omega⟩ : Fin (m + 2)) = 1 from rfl, mul_assoc] at hpd
  exact cancel_lead_chain_mem (a 0) ha0 (by simpa using hpd) (Ideal.zero_mem _)

/-- For $a_i \ge 1$ and $(a_i : K) \neq 0$, each $X_k^{a_k} X_{k + 1}$ ($k + 1 < n$)
lies in $J(W_{C(a)})$. -/
theorem X_pow_mul_X_succ_mem_jacobianIdeal_chain {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i : Fin n, 1 ≤ a i) (haK : ∀ i : Fin n, (a i : K) ≠ 0) :
    ∀ (t : ℕ) (ht : t + 1 < n),
      (X ⟨t, by omega⟩ : MvPolynomial (Fin n) K) ^ a ⟨t, by omega⟩ * X ⟨t + 1, ht⟩ ∈
        jacobianIdeal (invertiblePoly K (Matrix.chainExponentMatrix a))
  | 0, ht => by
    let k0 : Fin n := ⟨0, by omega⟩
    have hpd := pderiv_chain_mem_jacobianIdeal K a k0
    simp only [k0, ↓reduceDIte, lt_self_iff_false, add_zero, Nat.zero_add, ht] at hpd
    refine cancel_lead_chain_mem (a k0) (haK k0) ?_ (Ideal.zero_mem _)
    rw [add_zero, ← X_mul_chain_lead a ha k0 (X ⟨1, ht⟩)]
    exact Ideal.mul_mem_left _ (X k0) hpd
  | t + 1, ht => by
    let kt : Fin n := ⟨t, by omega⟩; let k1 : Fin n := ⟨t + 1, by omega⟩
    have hpd := pderiv_chain_mem_jacobianIdeal K a k1
    rw [dite_eq_left (show k1.val + 1 < n from ht),
      dite_eq_left (show 0 < k1.val by dsimp [k1]; omega),
      show (⟨k1.val - 1, by omega⟩ : Fin n) = kt from rfl,
      show (⟨k1.val + 1, ht⟩ : Fin n) = ⟨t + 2, ht⟩ from rfl] at hpd
    refine cancel_lead_chain_mem (a k1) (haK k1) ?_
      (by simpa [mul_comm] using X_pow_mul_X_succ_mem_jacobianIdeal_chain ha haK t (by omega))
    rw [← X_mul_chain_lead a ha k1 (X ⟨t + 2, ht⟩), ← mul_add]
    exact Ideal.mul_mem_left _ (X k1) hpd

/-- For $a_i \ge 1$ and $(a_i : K) \neq 0$, the last pure power $X_m^{a_m}$ lies in
$J(W_{C(a)})$. -/
theorem X_last_pow_mem_jacobianIdeal_chain {K : Type*} [Field K] {m : ℕ}
    {a : Fin (m + 1) → ℕ} (ha : ∀ i : Fin (m + 1), 1 ≤ a i)
    (haK : ∀ i : Fin (m + 1), (a i : K) ≠ 0) :
    (X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ a (Fin.last m) ∈
      jacobianIdeal (invertiblePoly K (Matrix.chainExponentMatrix a)) := by
  let kl : Fin (m + 1) := Fin.last m
  have hpd := pderiv_chain_mem_jacobianIdeal K a kl
  rw [dite_eq_right (show ¬ kl.val + 1 < m + 1 by dsimp [kl]; omega), mul_one] at hpd
  have hmul := Ideal.mul_mem_left _ (X kl) hpd
  have hpow : X kl * (C (a kl : K) * X kl ^ (a kl - 1)) = C (a kl : K) * X kl ^ a kl := by
    simpa only [mul_one] using X_mul_chain_lead a ha kl 1
  cases m with
  | zero =>
    rw [dite_eq_right (show ¬ 0 < kl.val by dsimp [kl]; omega), add_zero, hpow] at hmul
    exact cancel_lead_chain_mem (a kl) (haK kl) (by rwa [add_zero]) (Ideal.zero_mem _)
  | succ r =>
    rw [dite_eq_left (show 0 < kl.val by dsimp [kl]; omega), mul_add, hpow,
      show (⟨kl.val - 1, by omega⟩ : Fin (r + 2)) = ⟨r, by omega⟩ from rfl] at hmul
    exact cancel_lead_chain_mem (a kl) (haK kl) hmul
      (by simpa [mul_comm, show (⟨r + 1, by omega⟩ : Fin (r + 2)) = kl from rfl] using
        X_pow_mul_X_succ_mem_jacobianIdeal_chain ha haK r (by omega))

private def chainTailUpdate {m : ℕ} (a μ : Fin (m + 2) → ℕ) : Fin (m + 1) → ℕ :=
  fun i ↦ (μ i.succ + if i = 0 then a 1 - 1 else 0) + if i.val = 1 then 1 else 0

private def chainPass (K : Type*) [CommRing K] :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Option (K × (Fin n → ℕ))
  | 0, _, μ => some (1, μ)
  | 1, a, μ => if μ 0 < a 0 then some (1, μ) else none
  | _ + 2, a, μ =>
    if μ 0 < a 0 then
      (chainPass K (fun i ↦ a i.succ) (fun i ↦ μ i.succ)).map fun p ↦ (p.1, Fin.cons (μ 0) p.2)
    else if μ 0 < 2 * a 0 ∧ μ 1 = 0 then
      (chainPass K (fun i ↦ a i.succ) (chainTailUpdate a μ)).map
        fun p ↦ (-(a 1 : K) * p.1, Fin.cons (μ 0 - a 0) p.2)
    else none

private lemma chainPass_of_lt (K : Type*) [CommRing K] :
    {n : ℕ} → {a μ : Fin n → ℕ} → (∀ i, μ i < a i) → chainPass K a μ = some (1, μ)
  | 0, _, _, _ => rfl
  | 1, _, _, h => by simp [chainPass, h 0]
  | m + 2, a, μ, h => by
    rw [chainPass, ite_eq_left (h 0),
      chainPass_of_lt K (a := fun i : Fin (m + 1) ↦ a i.succ) (fun i ↦ h i.succ)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma chainPass_lt {K : Type*} [CommRing K] :
    {n : ℕ} → {a μ : Fin n → ℕ} → {c : K} → {d : Fin n → ℕ} →
      chainPass K a μ = some (c, d) → ∀ i, d i < a i
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | 1, a, μ, _, d, h, i => by
    simp only [chainPass] at h; split_ifs at h with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2, Fin.eq_zero i]; exact h0
  | m + 2, a, μ, _, d, h, i => by
    rw [chainPass] at h; split_ifs at h with h0 h1
    all_goals
      rcases Option.mem_map.mp h with ⟨⟨_, τ⟩, hτ, heq⟩; rcases Prod.mk.inj heq with ⟨_, rfl⟩
    · exact Fin.cases h0 (fun j ↦ chainPass_lt hτ j) i
    · exact Fin.cases (by simp only [Fin.cons_zero]; omega) (fun j ↦ chainPass_lt hτ j) i

private def IsChainRelTuple (K : Type*) [CommRing K] {A : Type*} [CommRing A] [Algebra K A] :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → A) → Prop
  | 0, _, _ => True
  | 1, a, x => x 0 ^ a 0 = 0
  | _ + 2, a, x =>
    x 0 ^ a 0 * x 1 = 0 ∧ x 0 ^ (2 * a 0) = 0 ∧
      x 0 ^ a 0 = -(a 1 : K) • (x 1 ^ (a 1 - 1) * if h : 2 < _ + 2 then x ⟨2, h⟩ else 1) ∧
      IsChainRelTuple K (fun i ↦ a i.succ) (fun i ↦ x i.succ)

private lemma isChainRelTuple_of_forall {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    {n : ℕ} → {a : Fin n → ℕ} → {x : Fin n → A} →
      (∀ t (ht : t + 1 < n), x ⟨t, by omega⟩ ^ a ⟨t, by omega⟩ * x ⟨t + 1, ht⟩ = 0) →
      (∀ t (ht : t + 1 < n), x ⟨t, by omega⟩ ^ (2 * a ⟨t, by omega⟩) = 0) →
      (∀ t (ht : t + 1 < n), x ⟨t, by omega⟩ ^ a ⟨t, by omega⟩ =
        -(a ⟨t + 1, ht⟩ : K) • (x ⟨t + 1, ht⟩ ^ (a ⟨t + 1, ht⟩ - 1) *
          if h : t + 2 < n then x ⟨t + 2, h⟩ else 1)) →
      (∀ _ : 0 < n, x ⟨n - 1, by omega⟩ ^ a ⟨n - 1, by omega⟩ = 0) → IsChainRelTuple K a x
  | 0, _, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _, hlast => hlast (by omega)
  | m + 2, a, x, hadj, h2a, hrel, hlast =>
    ⟨hadj 0 (by omega), h2a 0 (by omega), by simpa using hrel 0 (by omega),
      isChainRelTuple_of_forall (fun t ht ↦ hadj (t + 1) (by omega))
        (fun t ht ↦ h2a (t + 1) (by omega)) (fun t ht ↦ by
          refine (hrel (t + 1) (by omega)).trans ?_
          congr 2; split_ifs with h1 h2 <;> first | rfl | omega) (fun _ ↦ hlast (by omega))⟩

private lemma isChainRelTuple_mkMilnor {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) : IsChainRelTuple K a
      (fun i ↦ mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)) (X i)) := by
  let W := invertiblePoly K (Matrix.chainExponentMatrix a)
  have ha1 : ∀ i, 1 ≤ a i := fun i ↦ le_trans (by omega) (ha i)
  have hadj : ∀ t (ht : t + 1 < n),
      mkMilnor W (X ⟨t, by omega⟩) ^ a ⟨t, by omega⟩ * mkMilnor W (X ⟨t + 1, ht⟩) = 0 :=
    fun t ht ↦ by
      rw [← map_pow, ← map_mul]
      exact RingTheory.mkMilnor_eq_zero_iff.mpr
        (X_pow_mul_X_succ_mem_jacobianIdeal_chain ha1 haK t ht)
  have hrel : ∀ t (ht : t + 1 < n), mkMilnor W (X ⟨t, by omega⟩) ^ a ⟨t, by omega⟩ =
      -(a ⟨t + 1, ht⟩ : K) • (mkMilnor W (X ⟨t + 1, ht⟩) ^ (a ⟨t + 1, ht⟩ - 1) *
        if h : t + 2 < n then mkMilnor W (X ⟨t + 2, h⟩) else 1) := fun t ht ↦ by
    let i1 : Fin n := ⟨t + 1, ht⟩
    have hpd : mkMilnor W (pderiv i1 W) = 0 := RingTheory.mkMilnor_derivation _ W i1
    rw [pderiv_invertiblePoly_chainExponentMatrix,
      dite_eq_left (show 0 < i1.val by dsimp [i1]; omega),
      show (⟨i1.val - 1, by omega⟩ : Fin n) = ⟨t, by omega⟩ from rfl,
      map_add, map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, map_pow] at hpd
    have hnext : mkMilnor W (if h : i1.val + 1 < n then X ⟨i1.val + 1, h⟩ else 1) =
        if h : t + 2 < n then mkMilnor W (X ⟨t + 2, h⟩) else 1 := by
      split_ifs <;> first | rfl | exact map_one _
    rw [hnext, mul_assoc, ← Algebra.smul_def, map_pow] at hpd
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
    exact hpd
  refine isChainRelTuple_of_forall hadj (fun t ht ↦ ?_) hrel (fun hn ↦ ?_)
  · have hpow : mkMilnor W (X ⟨t + 1, ht⟩) ^ (a ⟨t + 1, ht⟩ - 1) =
        mkMilnor W (X ⟨t + 1, ht⟩) * mkMilnor W (X ⟨t + 1, ht⟩) ^ (a ⟨t + 1, ht⟩ - 2) := by
      rw [← pow_succ', show a ⟨t + 1, ht⟩ - 2 + 1 = a ⟨t + 1, ht⟩ - 1 by
        have := ha ⟨t + 1, ht⟩; omega]
    conv_lhs => rw [two_mul, pow_add]; rhs; rw [hrel t ht, hpow]
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hadj t ht, zero_mul, zero_mul, smul_zero]
  · cases n with | zero => omega | succ m =>
      rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, ← map_pow]
      exact RingTheory.mkMilnor_eq_zero_iff.mpr (X_last_pow_mem_jacobianIdeal_chain ha1 haK)

private lemma prod_cons_eq {A : Type*} [CommMonoid A] {m : ℕ} (x : Fin (m + 2) → A) (e : ℕ)
    (τ : Fin (m + 1) → ℕ) :
    (∏ i : Fin (m + 2), x i ^ Fin.cons e τ i) = x 0 ^ e * ∏ i : Fin (m + 1), x i.succ ^ τ i := by
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

private lemma prod_eq_of_chainPass {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    {n : ℕ} → {a : Fin n → ℕ} → {x : Fin n → A} → IsChainRelTuple K a x → ∀ μ : Fin n → ℕ,
      match chainPass K a μ with
      | none => ∏ i : Fin n, x i ^ μ i = 0
      | some (c, d) => ∏ i : Fin n, x i ^ μ i = c • ∏ i : Fin n, x i ^ d i
  | 0, _, _, _, _ => by simp [chainPass]
  | 1, a, x, hx, μ => by
    simp only [chainPass]; split_ifs with h0
    · simp
    · rw [Fin.prod_univ_one, ← Nat.sub_add_cancel (show a 0 ≤ μ 0 by omega), pow_add, hx, mul_zero]
  | m + 2, a, x, ⟨hadj, h2a, hrel, htail⟩, μ => by
    rw [chainPass]; split_ifs with h0 h1
    · have ih := prod_eq_of_chainPass htail (fun i ↦ μ i.succ)
      cases hcp : chainPass K (fun i ↦ a i.succ) (fun i ↦ μ i.succ) with
      | none => rw [hcp] at ih; simp [Fin.prod_univ_succ, ih]
      | some p =>
        rcases p with ⟨c, τ⟩
        rw [hcp] at ih; simp only [Option.map_some]
        rw [Fin.prod_univ_succ, ih, prod_cons_eq, Algebra.smul_def, Algebra.smul_def]; ring
    · rcases h1 with ⟨hlt2, hμ1⟩
      have hfactor : ∏ i : Fin (m + 2), x i ^ μ i = -(a 1 : K) •
          (x 0 ^ (μ 0 - a 0) * ∏ i : Fin (m + 1), x i.succ ^ chainTailUpdate a μ i) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.succ_zero_eq_one,
          show x 0 ^ μ 0 = x 0 ^ (μ 0 - a 0) * x 0 ^ a 0 by
            rw [← pow_add, Nat.sub_add_cancel (by omega)],
          hμ1, pow_zero, one_mul, hrel, Algebra.smul_def, Algebra.smul_def, Fin.prod_univ_succ,
          Fin.succ_zero_eq_one, show chainTailUpdate a μ 0 = a 1 - 1 by simp [chainTailUpdate, hμ1]]
        cases m with
        | zero => simp; ring
        | succ p =>
          simp only [show 2 < p + 3 by omega, ↓reduceDIte]
          conv_lhs => rw [Fin.prod_univ_succ]
          conv_rhs => rw [Fin.prod_univ_succ]
          have hupdt : ∀ j : Fin p, chainTailUpdate a μ j.succ.succ = μ j.succ.succ.succ :=
            fun j ↦ by simp [chainTailUpdate, Fin.succ_ne_zero]
          simp_rw [hupdt]
          rw [show chainTailUpdate a μ (0 : Fin (p + 1)).succ = μ ⟨2, by omega⟩ + 1 by
            simp [chainTailUpdate]; rfl, pow_succ,
            show (⟨2, by omega⟩ : Fin (p + 3)) = (0 : Fin (p + 1)).succ.succ from rfl]; ring
      have ih := prod_eq_of_chainPass htail (chainTailUpdate a μ)
      cases hcp : chainPass K (fun i ↦ a i.succ) (chainTailUpdate a μ) with
      | none => rw [hcp] at ih; simp [hfactor, ih]
      | some p =>
        rcases p with ⟨c, τ⟩
        rw [hcp] at ih; simp only [Option.map_some]
        rw [hfactor, ih, prod_cons_eq, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          map_mul]; ring
    · simp only [not_and_or, not_lt] at h1
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.succ_zero_eq_one]
      rcases h1 with hge2 | hne0
      · rw [← Nat.sub_add_cancel hge2, pow_add, h2a, mul_zero, zero_mul]
      · rw [← Nat.sub_add_cancel (show a 0 ≤ μ 0 by omega),
          ← Nat.sub_add_cancel (show 1 ≤ μ 1 by omega), pow_add, pow_succ,
          show (x 0 ^ (μ 0 - a 0) * x 0 ^ a 0) * ((x 1 ^ (μ 1 - 1) * x 1) *
            ∏ i : Fin m, x i.succ.succ ^ μ i.succ.succ) = (x 0 ^ a 0 * x 1) *
            (x 0 ^ (μ 0 - a 0) * x 1 ^ (μ 1 - 1) * ∏ i : Fin m, x i.succ.succ ^ μ i.succ.succ) by
            ring, hadj, zero_mul]

private def ChainHeadAnn {A : Type*} [CommRing A] :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → A) → A → Prop
  | 0, _, _, _ => True
  | 1, a, x, u => u * x 0 ^ (a 0 - 1) = 0
  | _ + 2, a, x, u => u * (x 0 ^ (a 0 - 1) * x 1) = 0

private lemma ann_prod_of_not_isChain {K A : Type*} [Field K] [CommRing A] [Algebra K A] :
    {n : ℕ} → {a : Fin n → ℕ} → (∀ i, 2 ≤ a i) → (∀ i, (a i : K) ≠ 0) →
      {x : Fin n → A} → IsChainRelTuple K a x → ∀ (u : A), ChainHeadAnn a x u →
        ∀ {d : Fin n → ℕ}, (∀ i, d i < a i) → ¬ Matrix.IsChainMilnorExponent a d →
          u * ∏ i : Fin n, x i ^ d i = 0
  | 0, _, _, _, _, _, _, _, _, _, hnot => False.elim (hnot trivial)
  | 1, a, _, _, x, _, u, hu, d, hd, hnot => by
    rw [Matrix.isChainMilnorExponent_one] at hnot
    rw [Fin.prod_univ_one, show d 0 = a 0 - 1 by have := hd 0; omega]; exact hu
  | m + 2, a, ha, haK, x, ⟨_, _, _, htail⟩, u, hu, d, hd, hnot => by
    dsimp [ChainHeadAnn] at hu; rw [Matrix.isChainMilnorExponent_add_two] at hnot
    have hd0 : d 0 = a 0 - 1 := by
      have := hd 0; by_contra hne; exact hnot ⟨hd, Or.inl (by omega)⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.succ_zero_eq_one, hd0]
    by_cases hd1 : d 1 = 0
    · have hnot_tail : ¬ Matrix.IsChainMilnorExponent (fun i : Fin m ↦ a i.succ.succ)
          (fun i : Fin m ↦ d i.succ.succ) := fun ht ↦
        hnot ⟨hd, Or.inr ⟨by have := ha 0; omega, hd1, ht⟩⟩
      rw [hd1, pow_zero, one_mul, ← mul_assoc]
      cases m with
      | zero => exact False.elim (hnot_tail trivial)
      | succ p =>
        rcases htail with ⟨_, _, hrel1, htail2⟩
        refine ann_prod_of_not_isChain (fun i ↦ ha i.succ.succ) (fun i ↦ haK i.succ.succ)
          htail2 (u * x 0 ^ (a 0 - 1)) ?_ (fun i ↦ hd i.succ.succ) hnot_tail
        have hux1 : (u * x 0 ^ (a 0 - 1)) * x 1 ^ a 1 = 0 := by
          rw [← Nat.sub_add_cancel (show 1 ≤ a 1 by have := ha 1; omega), pow_succ',
            ← mul_assoc, mul_assoc u, hu, zero_mul]
        dsimp only at hrel1
        rw [Fin.succ_zero_eq_one] at hrel1
        rw [hrel1, mul_smul_comm] at hux1
        have hkill := (smul_eq_zero.mp hux1).resolve_left (neg_ne_zero.mpr (haK _))
        cases p with
        | zero => simpa [ChainHeadAnn, Fin.succ_one_eq_two] using hkill
        | succ q =>
          dsimp [ChainHeadAnn]
          simpa only [show 2 < q + 3 by omega, ↓reduceDIte, Fin.succ_one_eq_two,
            show (⟨2, by omega⟩ : Fin (q + 3)).succ = (Fin.succ 2 : Fin (q + 4)) from rfl]
            using hkill
    · rw [← Nat.sub_add_cancel (show 1 ≤ d 1 by omega), pow_add, pow_one,
        show u * (x 0 ^ (a 0 - 1) * ((x 1 ^ (d 1 - 1) * x 1) *
          ∏ i : Fin m, x i.succ.succ ^ d i.succ.succ)) = (u * (x 0 ^ (a 0 - 1) * x 1)) *
          (x 1 ^ (d 1 - 1) * ∏ i : Fin m, x i.succ.succ ^ d i.succ.succ) by ring, hu, zero_mul]

private lemma span_chainMilnor_eq_top {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) :
    Submodule.span K (Set.range fun μ : { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ } ↦
      mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)) (∏ i, X i ^ μ.val i)) = ⊤ := by
  let W := invertiblePoly K (Matrix.chainExponentMatrix a)
  rw [eq_top_iff]; rintro y -; obtain ⟨p, rfl⟩ := RingTheory.mkMilnor_surjective _ W y
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [show monomial e r = C r * ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ e i by
        rw [prod_X_pow_eq_monomial_equivFun, C_mul_monomial, mul_one]; congr 1; ext i; simp,
      map_mul, ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, map_prod]
    simp only [map_pow]; refine Submodule.smul_mem _ r ?_
    have hrel := isChainRelTuple_mkMilnor ha haK; have hcp := prod_eq_of_chainPass hrel e
    cases hres : chainPass K a e with
    | none => rw [hres] at hcp; rw [hcp]; exact Submodule.zero_mem _
    | some p =>
      rcases p with ⟨c, d⟩
      rw [hres] at hcp; rw [hcp]; refine Submodule.smul_mem _ c ?_
      by_cases hd : Matrix.IsChainMilnorExponent a d
      · rw [show (∏ i : Fin n, mkMilnor W (X i) ^ d i) = mkMilnor W (∏ i, X i ^ d i) by
          simp [map_prod]]
        exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      · have hann : ChainHeadAnn a (fun i ↦ mkMilnor W (X i)) 1 := by
          cases n with
          | zero => trivial
          | succ m => cases m with
            | zero =>
              dsimp [ChainHeadAnn]; rw [one_mul, ← map_pow]
              have hpd := pderiv_chain_mem_jacobianIdeal K a (0 : Fin 1)
              simp only [Fin.val_zero, Nat.zero_add, lt_self_iff_false, ↓reduceDIte, mul_one] at hpd
              exact RingTheory.mkMilnor_eq_zero_iff.mpr
                (cancel_lead_chain_mem (a 0) (haK 0) hpd (Ideal.zero_mem _))
            | succ _ =>
              dsimp [ChainHeadAnn]; rw [one_mul, ← map_pow, ← map_mul]
              exact RingTheory.mkMilnor_eq_zero_iff.mpr
                (X_zero_pow_pred_mul_X_one_mem_jacobianIdeal_chain (haK 0))
        have h0 := ann_prod_of_not_isChain ha haK hrel 1 hann (chainPass_lt hres) hd
        rw [one_mul] at h0; rw [h0]; exact Submodule.zero_mem _
  | add _ _ ihp ihq => rw [map_add]; exact Submodule.add_mem _ ihp ihq

private noncomputable def chainPassVec (K : Type*) [CommRing K] {n : ℕ} (a μ : Fin n → ℕ) :
    (Fin n → ℕ) →₀ K :=
  match chainPass K a μ with | none => 0 | some (c, d) => Finsupp.single d c

private lemma chainPassVec_add_two (K : Type*) [CommRing K] {m : ℕ} (a μ : Fin (m + 2) → ℕ) :
    chainPassVec K a μ = if μ 0 < a 0 then
        Finsupp.lmapDomain K K (Fin.cons (μ 0))
          (chainPassVec K (fun i ↦ a i.succ) (fun i ↦ μ i.succ))
      else if μ 0 < 2 * a 0 ∧ μ 1 = 0 then
        -(a 1 : K) • Finsupp.lmapDomain K K (Fin.cons (μ 0 - a 0))
          (chainPassVec K (fun i ↦ a i.succ) (chainTailUpdate a μ))
      else 0 := by
  dsimp only [chainPassVec]; rw [chainPass]; split_ifs with h0 h1
  · cases chainPass K (fun i ↦ a i.succ) (fun i ↦ μ i.succ) <;> simp
  · cases chainPass K (fun i ↦ a i.succ) (chainTailUpdate a μ) <;>
      simp [Finsupp.smul_single, smul_eq_mul]
  · rfl

private lemma chainPassVec_kill_head (K : Type*) [CommRing K] :
    {m : ℕ} → {a τ : Fin (m + 1) → ℕ} → a 0 ≤ τ 0 →
      (∀ h : 1 < m + 1, 1 ≤ τ ⟨1, h⟩) → chainPassVec K a τ = 0
  | 0, a, τ, hge, _ => by simp [chainPassVec, chainPass, Nat.not_lt.mpr hge]
  | p + 1, a, τ, hge, h1 => by
    have h1' : τ 1 ≠ 0 := by
      have hle := h1 (by omega); rw [show (⟨1, by omega⟩ : Fin (p + 2)) = 1 from rfl] at hle; omega
    simp [chainPassVec_add_two, Nat.not_lt.mpr hge, h1']

private lemma chainPassVec_pderiv_succ {K : Type*} [CommRing K] :
    {n : ℕ} → {a : Fin n → ℕ} → (∀ i, 2 ≤ a i) → (r : ℕ) → (hr : r + 1 < n) → (ν : Fin n → ℕ) →
      chainPassVec K a (fun i ↦ ν i + if i.val = r then a ⟨r, by omega⟩ else 0) +
        (a ⟨r + 1, hr⟩ : K) • chainPassVec K a
          (fun i ↦ (ν i + if i.val = r + 1 then a ⟨r + 1, hr⟩ - 1 else 0) +
            if i.val = r + 2 then 1 else 0) = 0
  | 0, _, _, _, hr, _ | 1, _, _, _, hr, _ => by omega
  | m + 2, a, ha, 0, hr, ν => by
    let μ₁ : Fin (m + 2) → ℕ := fun i ↦ ν i + if i.val = 0 then a ⟨0, by omega⟩ else 0
    let μ₂ : Fin (m + 2) → ℕ := fun i ↦
      (ν i + if i.val = 1 then a ⟨1, hr⟩ - 1 else 0) + if i.val = 2 then 1 else 0
    change chainPassVec K a μ₁ + (a 1 : K) • chainPassVec K a μ₂ = 0
    have hμ₂1 : μ₂ 1 = ν 1 + (a 1 - 1) := by simp [μ₂]
    rw [chainPassVec_add_two K a μ₁, chainPassVec_add_two K a μ₂]
    simp only [show μ₁ 0 = ν 0 + a 0 by simp [μ₁], show μ₁ 1 = ν 1 by simp [μ₁],
      show μ₂ 0 = ν 0 by simp [μ₂], hμ₂1, show ¬ ν 0 + a 0 < a 0 by have := ha 0; omega,
      ↓reduceIte]
    by_cases hv0 : ν 0 < a 0
    · simp only [hv0, show ν 0 + a 0 < 2 * a 0 by omega, true_and, ↓reduceIte,
        add_tsub_cancel_right]
      by_cases hv1 : ν 1 = 0
      · have hupd : chainTailUpdate a μ₁ = fun i ↦ μ₂ i.succ := funext fun i ↦ by
          dsimp [chainTailUpdate, μ₁, μ₂]; simp only [Fin.ext_iff, Fin.val_zero]
          split_ifs <;> simp_all
        simp only [hv1, ↓reduceIte, hupd]; rw [neg_smul, neg_add_cancel]
      · simp only [hv1, ↓reduceIte, zero_add]
        rw [chainPassVec_kill_head K (a := fun i ↦ a i.succ) (τ := fun i ↦ μ₂ i.succ)
          (by simp [Fin.succ_zero_eq_one, hμ₂1]; have := ha 1; omega)
          (fun h ↦ by dsimp [μ₂]; simp), map_zero, smul_zero]
    · simp [hv0, show ¬ ν 0 + a 0 < 2 * a 0 by omega, show a 1 - 1 ≠ 0 by have := ha 1; omega]
  | p + 3, a, ha, s + 1, hr, ν => by
    let μ₁ : Fin (p + 3) → ℕ := fun i ↦ ν i + if i.val = s + 1 then a ⟨s + 1, by omega⟩ else 0
    let μ₂ : Fin (p + 3) → ℕ := fun i ↦
      (ν i + if i.val = s + 2 then a ⟨s + 2, hr⟩ - 1 else 0) + if i.val = s + 3 then 1 else 0
    change chainPassVec K a μ₁ + (a ⟨s + 2, hr⟩ : K) • chainPassVec K a μ₂ = 0
    rw [chainPassVec_add_two K a μ₁, chainPassVec_add_two K a μ₂,
      show μ₁ 0 = ν 0 by simp [μ₁], show μ₂ 0 = ν 0 by simp [μ₂]]
    by_cases hv0 : ν 0 < a 0
    · simp only [hv0, ↓reduceIte]
      have ht1 : (fun i : Fin (p + 2) ↦ μ₁ i.succ) =
          fun i ↦ ν i.succ + if i.val = s then a (⟨s, by omega⟩ : Fin (p + 2)).succ else 0 :=
        funext fun i ↦ by dsimp [μ₁]; split_ifs <;> omega
      have ht2 : (fun i : Fin (p + 2) ↦ μ₂ i.succ) = fun i ↦ (ν i.succ +
          if i.val = s + 1 then a (⟨s + 1, by omega⟩ : Fin (p + 2)).succ - 1 else 0) +
          if i.val = s + 2 then 1 else 0 :=
        funext fun i ↦ by dsimp [μ₂]; split_ifs <;> first | rfl | omega
      rw [ht1, ht2, show (⟨s + 2, hr⟩ : Fin (p + 3)) = (⟨s + 1, by omega⟩ : Fin (p + 2)).succ from
        rfl, ← map_smul, ← map_add,
        chainPassVec_pderiv_succ (a := fun i : Fin (p + 2) ↦ a i.succ) (fun i ↦ ha i.succ) s
          (by omega) (fun i ↦ ν i.succ), map_zero]
    · by_cases hv : ν 0 < 2 * a 0 ∧ ν 1 = 0
      · rcases hv with ⟨hv02, hv1⟩; simp only [hv0, hv02, true_and, ↓reduceIte]
        cases s with
        | zero =>
          simp only [show μ₁ 1 ≠ 0 by dsimp [μ₁]; have := ha 1; omega,
            show μ₂ 1 = 0 by dsimp [μ₂]; exact hv1, ↓reduceIte, zero_add]
          rw [chainPassVec_add_two, ite_eq_left (by
              simp [chainTailUpdate, μ₂, hv1, Fin.succ_zero_eq_one]; have := ha 1; omega),
            chainPassVec_kill_head K (a := fun i : Fin (p + 1) ↦ a i.succ.succ)
              (τ := fun i : Fin (p + 1) ↦ chainTailUpdate a μ₂ i.succ)
              (by have h2 : (⟨2, hr⟩ : Fin (p + 3)) = (0 : Fin (p + 1)).succ.succ := rfl
                  have := ha ((0 : Fin (p + 1)).succ.succ)
                  simp only [chainTailUpdate, μ₂, Fin.val_succ, Fin.val_zero, Nat.zero_add,
                    Nat.reduceAdd, ↓reduceIte, Fin.succ_ne_zero, add_zero, h2]
                  omega)
              (fun h ↦ by dsimp [chainTailUpdate, μ₂]; omega),
            map_zero, map_zero, smul_zero, smul_zero]
        | succ q =>
          simp only [show μ₁ 1 = 0 by simp [μ₁, hv1], show μ₂ 1 = 0 by simp [μ₂, hv1], ↓reduceIte]
          have hupd1 : chainTailUpdate a μ₁ = fun i : Fin (p + 2) ↦ chainTailUpdate a ν i +
              if i.val = q + 1 then a (⟨q + 1, by omega⟩ : Fin (p + 2)).succ else 0 :=
            funext fun i ↦ by
              dsimp [chainTailUpdate, μ₁]; simp only [Fin.ext_iff, Fin.val_zero]
              split_ifs <;> omega
          have hupd2 : chainTailUpdate a μ₂ = fun i : Fin (p + 2) ↦ (chainTailUpdate a ν i +
              if i.val = q + 2 then a (⟨q + 2, by omega⟩ : Fin (p + 2)).succ - 1 else 0) +
              if i.val = q + 3 then 1 else 0 :=
            funext fun i ↦ by
              dsimp [chainTailUpdate, μ₂]; simp only [Fin.ext_iff, Fin.val_zero]
              split_ifs <;> first | rfl | omega
          rw [hupd1, hupd2, show (⟨q + 1 + 2, hr⟩ : Fin (p + 3)) =
              (⟨q + 2, by omega⟩ : Fin (p + 2)).succ from rfl,
            smul_comm _ (-(a 1 : K)), ← smul_add, ← map_smul, ← map_add,
            chainPassVec_pderiv_succ (a := fun i : Fin (p + 2) ↦ a i.succ) (fun i ↦ ha i.succ)
              (q + 1) (by omega) (chainTailUpdate a ν), map_zero, smul_zero]
      · have h1 : ¬ (ν 0 < 2 * a 0 ∧ μ₁ 1 = 0) :=
          fun ⟨h1, h2⟩ ↦ hv ⟨h1, by dsimp [μ₁] at h2; omega⟩
        have h2 : ¬ (ν 0 < 2 * a 0 ∧ μ₂ 1 = 0) :=
          fun ⟨h1, h2⟩ ↦ hv ⟨h1, by dsimp [μ₂] at h2; exact h2⟩
        simp [hv0, h1, h2]

private def ChainHeadViol {n : ℕ} (a μ : Fin n → ℕ) : Prop :=
  ∃ h0 : 0 < n, a ⟨0, h0⟩ - 1 ≤ μ ⟨0, h0⟩ ∧ ∀ h1 : 1 < n, 1 ≤ μ ⟨1, h1⟩

private lemma chainPass_not_isChain_of_head {K : Type*} [CommRing K] :
    {n : ℕ} → {a μ : Fin n → ℕ} → (∀ i, 2 ≤ a i) → ChainHeadViol a μ →
      ∀ {c : K} {d : Fin n → ℕ}, chainPass K a μ = some (c, d) →
        ¬ Matrix.IsChainMilnorExponent a d
  | 0, _, _, _, ⟨h0, _⟩, _, _, _ => by omega
  | 1, a, μ, _, ⟨_, h0ge, _⟩, _, d, hcp => by
    dsimp [chainPass] at hcp; split_ifs at hcp with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at hcp
    rw [← hcp.2, Matrix.isChainMilnorExponent_one]
    change a 0 - 1 ≤ μ 0 at h0ge; omega
  | m + 2, a, μ, ha, ⟨_, h0ge, h1ge⟩, _, d, hcp => by
    have h1ge' : 1 ≤ μ 1 := h1ge (Nat.one_lt_succ_succ m)
    rw [chainPass] at hcp; split_ifs at hcp with h0 h1
    · rcases Option.mem_map.mp hcp with ⟨⟨_, τ⟩, hτ, heq⟩; rcases Prod.mk.inj heq with ⟨_, rfl⟩
      rw [Matrix.isChainMilnorExponent_add_two]; rintro ⟨_, hlt | ⟨_, hc1, hct⟩⟩
      · simp only [Fin.cons_zero] at hlt; change a 0 - 1 ≤ μ 0 at h0ge; omega
      · rw [← Fin.succ_zero_eq_one, Fin.cons_succ] at hc1
        cases m with
        | zero =>
          dsimp [chainPass] at hτ; split_ifs at hτ with ht0
          · rcases Prod.mk.inj (Option.some.inj hτ) with ⟨_, rfl⟩; change μ 1 = 0 at hc1; omega
          · nomatch hτ
        | succ q =>
          rw [chainPass] at hτ; split_ifs at hτ with ht0 ht1
          · rcases Option.mem_map.mp hτ with ⟨⟨_, _⟩, _, heq'⟩
            rcases Prod.mk.inj heq' with ⟨_, rfl⟩
            simp only [Fin.cons_zero, Fin.succ_zero_eq_one] at hc1; omega
          · rcases Option.mem_map.mp hτ with ⟨⟨_, σ⟩, hσ, heq'⟩
            rcases Prod.mk.inj heq' with ⟨_, rfl⟩
            refine chainPass_not_isChain_of_head (a := fun i : Fin (q + 1) ↦ a i.succ.succ)
              (μ := chainTailUpdate (fun j ↦ a j.succ) (fun j ↦ μ j.succ))
              (fun i ↦ ha i.succ.succ) ⟨Nat.zero_lt_succ q, by dsimp [chainTailUpdate]; omega,
                fun h1' ↦ by dsimp [chainTailUpdate]; omega⟩ hσ (by simpa using hct)
          · nomatch hτ
    · have := h1.2; omega

private noncomputable def restrictChainFinsupp (K : Type*) [CommRing K] {n : ℕ}
    (a : Fin n → ℕ) :
    ((Fin n → ℕ) →₀ K) →ₗ[K] ({ d : Fin n → ℕ // Matrix.IsChainMilnorExponent a d } →₀ K) :=
  Finsupp.lsum K fun d ↦
    if hd : Matrix.IsChainMilnorExponent a d then Finsupp.lsingle ⟨d, hd⟩ else 0

private lemma restrictChainFinsupp_single {K : Type*} [CommRing K] {n : ℕ} (a d : Fin n → ℕ)
    (c : K) : restrictChainFinsupp K a (Finsupp.single d c) =
      if hd : Matrix.IsChainMilnorExponent a d then Finsupp.single ⟨d, hd⟩ c else 0 := by
  rw [restrictChainFinsupp, Finsupp.lsum_single]; split_ifs with hd <;> simp

private lemma monomial_mul_chainTerm {K : Type*} [CommSemiring K] {n : ℕ}
    (a ν : Fin n → ℕ) (j : Fin n) :
    monomial (Finsupp.equivFunOnFinite.symm ν) (1 : K) *
      (C (a j : K) * X j ^ (a j - 1) * if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else 1) =
    (a j : K) • monomial (Finsupp.equivFunOnFinite.symm fun k ↦
      (ν k + if k.val = j.val then a j - 1 else 0) + if k.val = j.val + 1 then 1 else 0) 1 := by
  rw [Algebra.smul_def, algebraMap_eq, ← mul_assoc, show monomial (Finsupp.equivFunOnFinite.symm ν)
    (1 : K) * (C (a j : K) * X j ^ (a j - 1)) = C (a j : K) * monomial
      (Finsupp.equivFunOnFinite.symm fun k ↦ ν k + if k = j then a j - 1 else 0) 1 by
      rw [← monomial_equivFun_mul_X_pow]; ring, mul_assoc]; congr 1
  by_cases h2 : j.val + 1 < n
  · rw [dite_eq_left h2, ← pow_one (X (R := K) (⟨j.val + 1, h2⟩ : Fin n)),
      monomial_equivFun_mul_X_pow]
    congr 2; ext k; simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.ext_iff]
  · rw [dite_eq_right h2, mul_one]
    congr 2; ext k
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.ext_iff,
      show k.val ≠ j.val + 1 by omega, ↓reduceIte, add_zero]

private lemma linearIndependent_chainMilnor {K : Type*} [CommRing K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) : LinearIndependent K
      (fun μ : { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ } ↦
        mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)) (∏ i, X i ^ μ.val i)) := by
  let g : (Fin n → ℕ) → ({ d : Fin n → ℕ // Matrix.IsChainMilnorExponent a d } →₀ K) :=
    fun μ ↦ restrictChainFinsupp K a (chainPassVec K a μ)
  refine linearIndependent_mkMilnor_of_monomialProj g (fun μ ↦ ?_) (fun ν j ↦ ?_)
  · dsimp only [g, chainPassVec]
    rw [chainPass_of_lt K μ.property.lt, restrictChainFinsupp_single, dite_eq_left μ.property]
  · let Φ := (basisMonomials (Fin n) K).constr K (fun e : Fin n →₀ ℕ ↦ g e)
    have hΦ_mon : ∀ τ : Fin n → ℕ, Φ (monomial (Finsupp.equivFunOnFinite.symm τ) 1) = g τ :=
      fun τ ↦ by
        rw [show (monomial (Finsupp.equivFunOnFinite.symm τ) (1 : K)) =
          basisMonomials (Fin n) K (Finsupp.equivFunOnFinite.symm τ) by simp,
          Module.Basis.constr_basis]
        exact congrArg g (funext fun i ↦ Finsupp.equivFunOnFinite_symm_apply_apply τ i)
    by_cases hj : 0 < j.val
    · let r : ℕ := j.val - 1; have hr : r + 1 < n := by dsimp [r]; omega
      rw [show j = ⟨r + 1, hr⟩ from Fin.ext (by dsimp [r]; omega),
        pderiv_invertiblePoly_chainExponentMatrix,
        dite_eq_left (show 0 < (⟨r + 1, hr⟩ : Fin n).val by simp), mul_add, map_add,
        show (⟨(⟨r + 1, hr⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ from rfl,
        monomial_equivFun_mul_X_pow, monomial_mul_chainTerm,
        show (fun k : Fin n ↦ ν k + if k = ⟨r, by omega⟩ then a ⟨r, by omega⟩ else 0) =
          fun k ↦ ν k + if k.val = r then a ⟨r, by omega⟩ else 0 from
          funext fun k ↦ by simp only [Fin.ext_iff], map_smul, hΦ_mon, hΦ_mon]
      dsimp [g]; rw [← map_smul, add_comm, ← map_add, chainPassVec_pderiv_succ ha r hr ν, map_zero]
    · cases n with
      | zero => exact Fin.elim0 j
      | succ m =>
        obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [pderiv_invertiblePoly_chainExponentMatrix,
          dite_eq_right (show ¬ 0 < (0 : Fin (m + 1)).val by simp), add_zero,
          monomial_mul_chainTerm, map_smul, hΦ_mon]
        generalize hμ₀ : (fun k : Fin (m + 1) ↦
          (ν k + if k.val = (0 : Fin (m + 1)).val then a 0 - 1 else 0) +
            if k.val = (0 : Fin (m + 1)).val + 1 then 1 else 0) = μ₀
        have hv : ChainHeadViol a μ₀ := ⟨Nat.zero_lt_succ m,
          by subst hμ₀; simp [show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 from rfl],
          fun h1 ↦ by subst hμ₀; simp⟩
        suffices g μ₀ = 0 by simp [this]
        dsimp only [g, chainPassVec]
        cases hcp : chainPass K a μ₀ with
        | none => simp
        | some p =>
          rcases p with ⟨c, d⟩
          rw [restrictChainFinsupp_single, dite_eq_right (chainPass_not_isChain_of_head ha hv hcp)]

/-- Canonical Kreuzer--Krawitz monomial $K$-basis of $M(W_{C(a)})$ when $a_i \ge 2$ and
$(a_i : K) \neq 0$. -/
noncomputable def chainMilnorBasis {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) :
    Module.Basis { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ } K
      (MilnorAlgebra (invertiblePoly K (Matrix.chainExponentMatrix a))) :=
  Module.Basis.mk (linearIndependent_chainMilnor ha)
    (le_of_eq (span_chainMilnor_eq_top ha haK).symm)

/-- Evaluation of `MvPolynomial.chainMilnorBasis` at an admissible exponent tuple. -/
@[simp, grind =]
theorem chainMilnorBasis_apply {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (μ : { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ }) :
    chainMilnorBasis ha haK μ =
      mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)) (∏ i : Fin n, X i ^ μ.val i) := by
  simp [chainMilnorBasis]

/-- Dimension formula for the Milnor algebra of a chain invertible polynomial. -/
theorem finrank_milnorAlgebra_chainExponentMatrix {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) :
    Module.finrank K (MilnorAlgebra (invertiblePoly K (Matrix.chainExponentMatrix a))) =
      Fintype.card { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ } :=
  Module.finrank_eq_card_basis (chainMilnorBasis ha haK)

/-- Canonical monomial $K$-basis of `MvPolynomial.weightedJacobianPiece w W m` for
$W = W_{C(a)}$. -/
noncomputable def chainWeightedJacobianBasis {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.Basis { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ ∧ ∑ i, w i * μ i = m } K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)) m) :=
  monomialWeightedJacobianBasis hW (chainMilnorBasis ha haK) (chainMilnorBasis_apply ha haK) m

/-- Coercion to `MilnorAlgebra` of `MvPolynomial.chainWeightedJacobianBasis`. -/
@[simp, grind =]
theorem coe_chainWeightedJacobianBasis_apply {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ)
    (μ : { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ ∧ ∑ i, w i * μ i = m }) :
    (chainWeightedJacobianBasis ha haK hW m μ :
      MilnorAlgebra (invertiblePoly K (Matrix.chainExponentMatrix a))) =
      mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)) (∏ i : Fin n, X i ^ μ.val i) :=
  coe_monomialWeightedJacobianBasis_apply hW (chainMilnorBasis ha haK)
    (chainMilnorBasis_apply ha haK) m μ

/-- Dimension of the weighted-homogeneous Jacobian piece of a chain invertible polynomial. -/
theorem finrank_weightedJacobianPiece_chainExponentMatrix {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)) m) =
      Nat.card { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent a μ ∧ ∑ i, w i * μ i = m } :=
  Module.finrank_eq_nat_card_basis (chainWeightedJacobianBasis ha haK hW m)

/-- Canonical monomial $K$-basis of $M(W_{C(a)^{\mathsf{T}}})$ indexed by reversed chain
exponents. -/
noncomputable def chainTransposeMilnorBasis {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) :
    Module.Basis { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) } K
      (MilnorAlgebra (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ)) :=
  transposeMonomialMilnorBasis (Matrix.reindex_revPerm_chainExponentMatrix_transpose a)
    (fun _ ↦ Iff.rfl) (chainMilnorBasis (fun i ↦ ha (Fin.rev i)) (fun i ↦ haK (Fin.rev i)))

/-- Evaluation of `MvPolynomial.chainTransposeMilnorBasis` at an admissible exponent tuple. -/
@[simp, grind =]
theorem chainTransposeMilnorBasis_apply {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (μ : { μ : Fin n → ℕ // Matrix.IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) }) :
    chainTransposeMilnorBasis ha haK μ =
      mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) (∏ i : Fin n, X i ^ μ.val i) :=
  transposeMonomialMilnorBasis_apply (Matrix.reindex_revPerm_chainExponentMatrix_transpose a)
    (fun _ ↦ Iff.rfl) (chainMilnorBasis (fun i ↦ ha (Fin.rev i)) (fun i ↦ haK (Fin.rev i)))
    (chainMilnorBasis_apply (fun i ↦ ha (Fin.rev i)) (fun i ↦ haK (Fin.rev i))) μ

/-- Canonical monomial $K$-basis of the weighted-homogeneous Jacobian piece of
$W_{C(a)^{\mathsf{T}}}$. -/
noncomputable def chainTransposeWeightedJacobianBasis {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.Basis { μ : Fin n → ℕ //
        Matrix.IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i, w i * μ i = m } K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) m) :=
  monomialWeightedJacobianBasis hW (chainTransposeMilnorBasis ha haK)
    (chainTransposeMilnorBasis_apply ha haK) m

/-- Coercion to `MilnorAlgebra` of `MvPolynomial.chainTransposeWeightedJacobianBasis`. -/
@[simp, grind =]
theorem coe_chainTransposeWeightedJacobianBasis_apply {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ)
    (μ : { μ : Fin n → ℕ //
      Matrix.IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i, w i * μ i = m }) :
    (chainTransposeWeightedJacobianBasis ha haK hW m μ :
      MilnorAlgebra (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ)) =
      mkMilnor (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) (∏ i : Fin n, X i ^ μ.val i) :=
  coe_monomialWeightedJacobianBasis_apply hW (chainTransposeMilnorBasis ha haK)
    (chainTransposeMilnorBasis_apply ha haK) m μ

/-- Dimension of the weighted-homogeneous Jacobian piece of $W_{C(a)^{\mathsf{T}}}$. -/
theorem finrank_weightedJacobianPiece_chainTranspose {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) m) =
      Nat.card { μ : Fin n → ℕ //
        Matrix.IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i, w i * μ i = m } :=
  Module.finrank_eq_nat_card_basis (chainTransposeWeightedJacobianBasis ha haK hW m)

end ChainMilnorBasis

section ChainPoincareDuality

/-- Weighted homogeneity of $W_{C(a)}$ ($a_i \ge 1$) implies $a_t w_t + w_{t+1} = D$ and
$a_{n-1} w_{n-1} = D$. -/
theorem chainWeight_eq_of_isWeightedHomogeneous {K : Type*} [CommSemiring K] [Nontrivial K]
    {n : ℕ} {a w : Fin n → ℕ} {D : ℕ} (ha : ∀ i, 1 ≤ a i)
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) :
    (∀ t (ht : t + 1 < n), a ⟨t, by omega⟩ * w ⟨t, by omega⟩ + w ⟨t + 1, ht⟩ = D) ∧
      (∀ _ : 0 < n, a ⟨n - 1, by omega⟩ * w ⟨n - 1, by omega⟩ = D) := by
  let e : Fin n → (Fin n →₀ ℕ) :=
    fun i ↦ Finsupp.equivFunOnFinite.symm (Matrix.chainExponentMatrix a i)
  have he_inj : Function.Injective e := fun u v heq ↦ by
    by_contra hne
    wlog hlt : u.val < v.val generalizing u v
    · exact this v u heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
    have hu := congrArg (fun f : Fin n →₀ ℕ ↦ f u) heq
    simp only [e, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.chainExponentMatrix_apply,
      ↓reduceIte, ite_eq_right (Fin.ne_of_lt hlt).symm,
      ite_eq_right (show v.val + 1 ≠ u.val by omega), add_zero] at hu
    have := ha u; omega
  have hwt_row : ∀ k : Fin n, ∑ j : Fin n, Matrix.chainExponentMatrix a k j * w j = D := fun k ↦ by
    have hcoeff : (invertiblePoly K (Matrix.chainExponentMatrix a)).coeff (e k) = 1 := by
      rw [invertiblePoly_def]; simp_rw [prod_X_pow_eq_monomial_equivFun]
      change (∑ i : Fin n, monomial (e i) (1 : K)).coeff (e k) = 1
      rw [coeff_sum, Finset.sum_eq_single k
        (fun i _ hik ↦ by rw [coeff_monomial, ite_eq_right (fun h ↦ hik (he_inj h.symm))])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp
    have hwk := hW (by rw [hcoeff]; exact one_ne_zero)
    rw [Finsupp.weight_eq_sum] at hwk
    simpa [e, Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul] using hwk
  refine ⟨fun t ht ↦ ?_, fun hn ↦ ?_⟩
  · let k₀ : Fin n := ⟨t, by omega⟩; let k₁ : Fin n := ⟨t + 1, ht⟩
    have hk10 : k₁ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; simp only [k₀, k₁] at this; omega
    have hsum := hwt_row k₀
    rw [sum_erase_pair_eq_mv hk10 _ fun j hj0 hj1 ↦ by
      rw [chainExponentMatrix_eq_zero a hj0.symm
        (fun h ↦ hj1 (Fin.ext (by simp only [k₀, k₁] at h ⊢; omega))), zero_mul],
      show Matrix.chainExponentMatrix a k₀ k₀ = a k₀ by simp,
      show Matrix.chainExponentMatrix a k₀ k₁ = 1 by
        simp [Matrix.chainExponentMatrix_apply, hk10.symm, k₀, k₁], one_mul] at hsum
    exact hsum
  · let kl : Fin n := ⟨n - 1, by omega⟩
    have hsum := hwt_row kl
    rw [Finset.sum_eq_single kl
      (fun j _ hjl ↦ by rw [chainExponentMatrix_eq_zero a hjl.symm
        (by simp only [kl]; have := j.isLt; omega), zero_mul])
      (fun hkl ↦ False.elim (hkl (Finset.mem_univ kl)))] at hsum
    simpa [kl] using hsum

/-- Vanishing of $M(W_{C(a)})_m$ above the Gorenstein top degree $n D - 2 \sum_i w_i$. -/
theorem weightedJacobianPiece_chainExponentMatrix_eq_bot_of_gt {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) {m : ℕ}
    (hm : n * D < m + 2 * ∑ i : Fin n, w i) :
    weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)) m = ⊥ := by
  have ⟨hw_adj, hw_last⟩ :=
    chainWeight_eq_of_isWeightedHomogeneous (fun i ↦ by have := ha i; omega) hW
  rw [weightedJacobianPiece_eq_span_of_monomialBasis hW (chainMilnorBasis ha haK)
    (chainMilnorBasis_apply ha haK) m, Submodule.span_eq_bot]
  rintro _ ⟨⟨μ, hμ, hwm⟩, rfl⟩
  have hle := Matrix.sum_mul_le_of_isChainMilnorExponent ha hμ hw_adj hw_last; omega

/-- Gorenstein Poincaré duality symmetry
$\dim_K M(W_{C(a)})_m = \dim_K M(W_{C(a)})_{n D - 2 \sum_i w_i - m}$. -/
theorem finrank_weightedJacobianPiece_chainExponentMatrix_symm {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)).IsWeightedHomogeneous w D) {m : ℕ}
    (hm : m + 2 * ∑ i : Fin n, w i ≤ n * D) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)) m) =
      Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a))
          (n * D - 2 * ∑ i : Fin n, w i - m)) := by
  have ⟨hw_adj, hw_last⟩ :=
    chainWeight_eq_of_isWeightedHomogeneous (fun i ↦ by have := ha i; omega) hW
  rw [finrank_weightedJacobianPiece_chainExponentMatrix ha haK hW m,
    finrank_weightedJacobianPiece_chainExponentMatrix ha haK hW _]
  refine Nat.card_congr
    { toFun := fun μ ↦ ⟨Matrix.chainDualExponent a μ.val,
        Matrix.isChainMilnorExponent_chainDualExponent ha μ.property.1,
        by have := Matrix.sum_mul_add_chainDualExponent_eq ha μ.property.1 hw_adj hw_last
           have := μ.property.2; omega⟩
      invFun := fun ν ↦ ⟨Matrix.chainDualExponent a ν.val,
        Matrix.isChainMilnorExponent_chainDualExponent ha ν.property.1,
        by have := Matrix.sum_mul_add_chainDualExponent_eq ha ν.property.1 hw_adj hw_last
           have := ν.property.2; omega⟩
      left_inv := fun μ ↦ Subtype.ext (Matrix.chainDualExponent_chainDualExponent ha μ.property.1)
      right_inv := fun ν ↦
        Subtype.ext (Matrix.chainDualExponent_chainDualExponent ha ν.property.1) }

private lemma finrank_weightedJacobianPiece_zero_of_diag_ge_two {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hdiag : ∀ i, 2 ≤ A i i) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) :
    Module.finrank K (weightedJacobianPiece w (invertiblePoly K A) 0) = 1 := by
  classical
  let W := invertiblePoly K A
  have hle : jacobianIdeal W ≤ RingHom.ker (eval (0 : Fin n → K)) :=
    RingTheory.jacobianIdeal_le_iff.mpr fun j ↦ by
      rw [RingHom.mem_ker, pderiv_invertiblePoly, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, map_mul, eval_C, map_pow, eval_X, map_prod, Pi.zero_apply]
      by_cases hij : i = j
      · subst hij; rw [zero_pow (by have := hdiag i; omega), zero_mul, mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
          (by rw [map_pow, eval_X, Pi.zero_apply, zero_pow (by have := hdiag i; omega)]),
          mul_zero, mul_zero]
  let oneM : weightedJacobianPiece w W 0 :=
    ⟨mkMilnor W 1, mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_one K w)⟩
  have honeM_ne : oneM ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hq : mkMilnor W 1 = 0 := by
      simpa only [oneM, ZeroMemClass.coe_zero] using congrArg Subtype.val h0
    simpa only [RingHom.mem_ker, map_one] using hle (RingTheory.mkMilnor_eq_zero_iff.mp hq)
  have hspan : Submodule.span K {oneM} = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ -
    obtain ⟨p, hp, rfl⟩ := mem_weightedJacobianPiece_iff.mp hx
    have hp0 : p = C (p.coeff 0) := by
      ext d; by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [coeff_C, ite_eq_right hd0]; by_contra hc
        have hwd := hp hc; rw [Finsupp.weight_eq_sum, Finset.sum_eq_zero_iff] at hwd
        exact hd0 (Finsupp.ext fun i ↦ by
          have hi := hwd i (Finset.mem_univ i); have hwi := hw i
          simp only [smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at hi ⊢
          exact (mul_eq_zero.mp hi).resolve_right (by omega))
    refine Submodule.mem_span_singleton.mpr ⟨p.coeff 0, Subtype.ext ?_⟩
    change p.coeff 0 • mkMilnor W (1 : MvPolynomial (Fin n) K) = mkMilnor W p
    conv_rhs => rw [hp0, ← algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul]
  rw [← finrank_top K, ← hspan, finrank_span_singleton honeM_ne]

/-- The degree-$0$ weighted Jacobian piece of $W_{C(a)}$ ($a_i \ge 2$, $w_i > 0$) has
dimension $1$. -/
theorem finrank_weightedJacobianPiece_chainExponentMatrix_zero {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)) 0) = 1 :=
  finrank_weightedJacobianPiece_zero_of_diag_ge_two (fun i ↦ by simpa using ha i) hw

private lemma isWeightedHomogeneous_rename_equiv {K σ τ : Type*} [CommSemiring K]
    (e : σ ≃ τ) {w : σ → ℕ} {D : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsWeightedHomogeneous w D) :
    (rename e p).IsWeightedHomogeneous (w ∘ e.symm) D := by
  intro d hd
  have hd_eq : Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) = d := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [← hd_eq, coeff_rename_mapDomain e e.injective] at hd
  rw [← hd_eq, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Nat.add_mul])]
  simpa [Finsupp.weight_apply] using hp hd

private lemma isWeightedHomogeneous_chain_rev {K : Type*} [CommSemiring K] {n : ℕ}
    {a w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) :
    (invertiblePoly K (Matrix.chainExponentMatrix (a ∘ Fin.rev))).IsWeightedHomogeneous
      (w ∘ Fin.rev) D := by
  rw [← Matrix.reindex_revPerm_chainExponentMatrix_transpose, invertiblePoly_reindex]
  exact isWeightedHomogeneous_rename_equiv Fin.revPerm hW

private lemma finrank_weightedJacobianPiece_chainTranspose_eq_rev {K : Type*} [Field K]
    {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ}
    {D : ℕ} (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D)
    (m : ℕ) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) m) =
      Module.finrank K
        (weightedJacobianPiece (w ∘ Fin.rev)
          (invertiblePoly K (Matrix.chainExponentMatrix (a ∘ Fin.rev))) m) := by
  rw [finrank_weightedJacobianPiece_chainTranspose ha haK hW m,
    finrank_weightedJacobianPiece_chainExponentMatrix (a := a ∘ Fin.rev)
      (fun i ↦ ha i.rev) (fun i ↦ haK i.rev) (isWeightedHomogeneous_chain_rev hW) m]
  have hsum : ∀ μ : Fin n → ℕ, ∑ i : Fin n, w i.rev * μ i.rev = ∑ i : Fin n, w i * μ i :=
    fun μ ↦ Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ w i * μ i)
  refine Nat.card_congr
    { toFun := fun μ ↦ ⟨μ.val ∘ Fin.rev, μ.property.1, (hsum μ.val).trans μ.property.2⟩
      invFun := fun ν ↦ ⟨ν.val ∘ Fin.rev, by simpa [Function.comp_def] using ν.property.1,
        (hsum (ν.val ∘ Fin.rev)).symm.trans (by simpa [Function.comp_def] using ν.property.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext i; simp) }

/-- Vanishing of $M(W_{C(a)^{\mathsf{T}}})_m$ above the Gorenstein top degree
$n D - 2 \sum_i w_i$. -/
theorem weightedJacobianPiece_chainTranspose_eq_bot_of_gt {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) {m : ℕ}
    (hm : n * D < m + 2 * ∑ i : Fin n, w i) :
    weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) m = ⊥ := by
  have ⟨hw_adj, hw_last⟩ := chainWeight_eq_of_isWeightedHomogeneous (a := a ∘ Fin.rev)
    (fun i ↦ by dsimp; have := ha i.rev; omega) (isWeightedHomogeneous_chain_rev hW)
  rw [weightedJacobianPiece_eq_span_of_monomialBasis hW (chainTransposeMilnorBasis ha haK)
    (chainTransposeMilnorBasis_apply ha haK) m, Submodule.span_eq_bot]
  rintro _ ⟨⟨μ, hμ, hwm⟩, rfl⟩
  have hle := Matrix.sum_mul_le_of_isChainMilnorExponent
    (a := a ∘ Fin.rev) (w := w ∘ Fin.rev) (μ := μ ∘ Fin.rev)
    (fun i ↦ ha i.rev) hμ hw_adj hw_last
  have h1 : ∑ i : Fin n, (w ∘ Fin.rev) i * (μ ∘ Fin.rev) i = m :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ w i * μ i)).trans hwm
  have h2 : ∑ i : Fin n, (w ∘ Fin.rev) i = ∑ i : Fin n, w i := Equiv.sum_comp Fin.revPerm w
  omega

/-- Gorenstein Poincaré duality
$\dim_K M(W_{C(a)^{\mathsf{T}}})_m = \dim_K M(W_{C(a)^{\mathsf{T}}})_{n D - 2 \sum_i w_i - m}$. -/
theorem finrank_weightedJacobianPiece_chainTranspose_symm {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) {m : ℕ}
    (hm : m + 2 * ∑ i : Fin n, w i ≤ n * D) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) m) =
      Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ)
          (n * D - 2 * ∑ i : Fin n, w i - m)) := by
  have hsum_w : ∑ i : Fin n, (w ∘ Fin.rev) i = ∑ i : Fin n, w i := Equiv.sum_comp Fin.revPerm w
  rw [finrank_weightedJacobianPiece_chainTranspose_eq_rev ha haK hW m,
    finrank_weightedJacobianPiece_chainTranspose_eq_rev ha haK hW _,
    finrank_weightedJacobianPiece_chainExponentMatrix_symm (a := a ∘ Fin.rev)
      (fun i ↦ ha i.rev) (fun i ↦ haK i.rev) (isWeightedHomogeneous_chain_rev hW)
      (by simpa [show ∑ i : Fin n, w i.rev = ∑ i : Fin n, w i from hsum_w] using hm), hsum_w]

/-- The degree-$0$ weighted Jacobian piece of $W_{C(a)^{\mathsf{T}}}$ ($a_i \ge 2$, $w_i > 0$)
has dimension $1$. -/
theorem finrank_weightedJacobianPiece_chainTranspose_zero {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.chainExponentMatrix a)ᵀ) 0) = 1 :=
  finrank_weightedJacobianPiece_zero_of_diag_ge_two (fun i ↦ by simpa using ha i) hw

end ChainPoincareDuality

section Witness

/-- The $D_4$ chain polynomial $X_0^2 X_1 + X_1^3$ has Milnor dimension $4$ over any
characteristic-zero field. -/
theorem finrank_milnorAlgebra_d4ExponentMatrix (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (MilnorAlgebra (invertiblePoly K Matrix.d4ExponentMatrix)) = 4 := by
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
  have ha : ∀ i : Fin 2, 2 ≤ a i := fun i ↦ by fin_cases i <;> decide
  have haK : ∀ i : Fin 2, (a i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)
  rw [Matrix.d4ExponentMatrix_def, finrank_milnorAlgebra_chainExponentMatrix ha haK]
  decide

end Witness

end MvPolynomial
