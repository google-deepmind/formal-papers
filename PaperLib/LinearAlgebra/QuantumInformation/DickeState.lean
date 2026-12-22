/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.InformationTheory.Hamming

import TauCeti.InformationTheory.Hamming

/-!
# Multi-Qubit Dicke States, Hamming Weight Calculus, and Tensor Product Entanglement

This module develops the combinatorial and Hilbert-space theory of multi-qubit Dicke states
$|D_k^n\rangle \in \mathrm{QubitSpace}(n)$, the multi-qubit tensor product on
`QuantumInformation.QubitSpace`, and projective state proportionality, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Hamming weight `QuantumInformation.bitWeight` of Boolean bitstrings
   $x : \mathrm{Fin}\,n \to \mathrm{Bool}$, additivity under bitstring concatenation
   (`Fin.append`) and block decomposition (`Fin.castAdd` / `Fin.natAdd`), bridge to
   `hammingNorm` (via `TauCeti.hammingNorm_eq_ncard_support`), canonical bijection
   `QuantumInformation.weightBitstringEquiv` with $k$-element subsets of $\mathrm{Fin}\,n$, and
   the binomial cardinality identity $\lvert\{x : \mathrm{wt}(x) = k\}\rvert = \binom{n}{k}$.
2. Unnormalized Dicke vectors `QuantumInformation.dickeUnnorm` and normalized Dicke states
   `QuantumInformation.dickeState`, $\ell^2$ norm evaluations
   $\lVert \sum_{\mathrm{wt}(x)=k} |x\rangle \rVert = \sqrt{\binom{n}{k}}$, power-law
   normalization $\binom{n}{k}^{-1/2}$, unit-norm state verification for $k \le n$, computational
   basis limits at $k = 0$ and $k = n$, and the non-normalized boundary case at $k = n + 1$.
3. Multi-qubit tensor product `QuantumInformation.qubitTensor` from
   $\mathrm{QubitSpace}(a) \times \mathrm{QubitSpace}(b)$ to $\mathrm{QubitSpace}(a + b)$,
   bilinearity, action on computational basis kets $|x\rangle \otimes |y\rangle =
   |\mathrm{append}(x, y)\rangle$, multiplicativity of the $\ell^2$ norm, preservation of
   normalized states, coordinate formula for $|D_k^a\rangle \otimes |0^b\rangle$, and projective
   proportionality `QuantumInformation.AreProportional` with equivalence-relation properties and
   entanglement separation showing $|D_k^a\rangle \otimes |0^b\rangle \not\propto |D_k^{a+b}\rangle$
   for $0 < k \le a$ and $b > 0$.

## Main definitions

- `QuantumInformation.bitWeight`: Hamming weight (number of `true` coordinates) of an $n$-bit
  string `x : Fin n → Bool`.
- `QuantumInformation.weightBitstringEquiv`: canonical bijection between weight-$k$ $n$-bit
  strings and $k$-element subsets of `Fin n`.
- `QuantumInformation.dickeUnnorm`: unnormalized $n$-qubit Dicke vector
  $\sum_{\mathrm{wt}(x) = k} |x\rangle$ in `QubitSpace n`.
- `QuantumInformation.dickeState`: normalized $n$-qubit Dicke state
  $|D_k^n\rangle = \binom{n}{k}^{-1/2} |\widetilde{D}_k^n\rangle$ in `QubitSpace n`.
- `QuantumInformation.qubitTensor`: multi-qubit tensor product
  `QubitSpace a → QubitSpace b → QubitSpace (a + b)` on concatenated bitstrings.
- `QuantumInformation.AreProportional`: projective proportionality `∃ c : ℂ, c ≠ 0 ∧ ψ = c • φ`
  of vectors in a complex module.

## Main results

- `QuantumInformation.bitWeight_zero`, `QuantumInformation.bitWeight_one`,
  `QuantumInformation.bitWeight_le`, `QuantumInformation.bitWeight_eq_add_castAdd_natAdd`,
  `QuantumInformation.bitWeight_append`, `QuantumInformation.bitWeight_eq_hammingNorm`,
  `QuantumInformation.card_bitWeight_eq`: Hamming weight bounds, concatenation additivity,
  `hammingNorm` bridge, and binomial cardinality $\binom{n}{k}$.
- `QuantumInformation.dickeUnnorm_eq_zero_of_lt`, `QuantumInformation.norm_dickeUnnorm_sq`,
  `QuantumInformation.norm_dickeUnnorm`, `QuantumInformation.dickeState_eq_rpow_smul`,
  `QuantumInformation.isNormalizedState_dickeState`, `QuantumInformation.dickeState_zero`,
  `QuantumInformation.dickeState_self`, `QuantumInformation.not_isNormalizedState_dickeState_succ`:
  Dicke-vector norm formulas, unit-norm normalization for $k \le n$, computational basis limits at
  $k = 0$ and $k = n$, and vanishing/non-normalization at $k = n + 1$.
- `QuantumInformation.qubitTensor_add_left`, `QuantumInformation.qubitTensor_add_right`,
  `QuantumInformation.qubitTensor_smul_left`, `QuantumInformation.qubitTensor_smul_right`,
  `QuantumInformation.qubitTensor_zero_left`, `QuantumInformation.qubitTensor_zero_right`,
  `QuantumInformation.qubitTensor_ket`, `QuantumInformation.norm_qubitTensor`,
  `QuantumInformation.IsNormalizedState.qubitTensor`,
  `QuantumInformation.qubitTensor_dickeState_zero_apply`: tensor-product bilinearity, ket
  concatenation, $\ell^2$ norm multiplicativity, state preservation, and Dicke–vacuum amplitudes.
- `QuantumInformation.areProportional_of_pos_real`, `QuantumInformation.AreProportional.refl`,
  `QuantumInformation.AreProportional.symm`, `QuantumInformation.AreProportional.trans`,
  `QuantumInformation.not_areProportional_of_coord_ne`,
  `QuantumInformation.qubitTensor_dickeState_zero_of_zero`,
  `QuantumInformation.not_areProportional_qubitTensor_dickeState_zero`,
  `QuantumInformation.not_areProportional_qubitTensor_dickeState_two_one`: projective equivalence,
  coordinate non-proportionality criterion, $k = 0$ vacuum factorization, and $W$/Dicke
  entanglement separation.

## References

- R. H. Dicke, *Coherence in Spontaneous Radiation Processes*, Phys. Rev. **93** (1954), 99–110,
  doi:10.1103/PhysRev.93.99.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  edition, Cambridge University Press (2010), Ch. 2 & Ch. 4, ISBN 978-1-107-00217-3.
- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed., Cambridge Studies
  in Advanced Mathematics **49**, Cambridge University Press (2012), Ch. 1 (§1.2),
  ISBN 978-1-107-60262-5.
* Rebekah Herrman, *Generating Dicke State Graphs*, arXiv:2609.22564 (2026) (source licensed
  under CC BY 4.0).

## Tags

Dicke state, W state, Hamming weight, qubit tensor product, projective proportionality, entanglement
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

section BitWeight

/-- The Hamming weight (number of `true` coordinates) of an $n$-bit string
$x : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
@[expose]
def bitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Definitional unfolding of `bitWeight`. -/
theorem bitWeight_def {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = (Finset.univ.filter fun i ↦ x i = true).card :=
  rfl

/-- The all-`false` bitstring has Hamming weight $0$. -/
@[simp]
theorem bitWeight_zero {n : ℕ} : bitWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [bitWeight_def]

/-- The all-`true` bitstring of length $n$ has Hamming weight $n$. -/
@[simp]
theorem bitWeight_one {n : ℕ} : bitWeight (fun _ : Fin n ↦ true) = n := by
  simp [bitWeight_def]

/-- The Hamming weight of an $n$-bit string is at most $n$. -/
theorem bitWeight_le {n : ℕ} (x : Fin n → Bool) : bitWeight x ≤ n := by
  simpa [bitWeight_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Coordinate split of `bitWeight` on `Fin (a + b) → Bool` into the left block `Fin.castAdd b`
and the right block `Fin.natAdd a`. -/
theorem bitWeight_eq_add_castAdd_natAdd {a b : ℕ} (z : Fin (a + b) → Bool) :
    bitWeight z =
      bitWeight (fun i : Fin a ↦ z (Fin.castAdd b i)) +
        bitWeight (fun j : Fin b ↦ z (Fin.natAdd a j)) := by
  simp only [bitWeight_def, Finset.card_filter, Fin.sum_univ_add]

/-- Concatenating bitstrings adds their Hamming weights:
$\mathrm{wt}(\mathrm{append}(x, y)) = \mathrm{wt}(x) + \mathrm{wt}(y)$. -/
theorem bitWeight_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    bitWeight (Fin.append x y) = bitWeight x + bitWeight y := by
  rw [bitWeight_eq_add_castAdd_natAdd]
  simp [Fin.append_left, Fin.append_right]

/-- Bridge identifying `bitWeight x` with `hammingNorm` of the $\{0, 1\}$-valued indicator vector
of $x$. -/
theorem bitWeight_eq_hammingNorm {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = hammingNorm (fun i ↦ if x i then (1 : ℕ) else 0) := by
  rw [TauCeti.hammingNorm_eq_ncard_support, bitWeight_def, ← Set.ncard_coe_finset]
  congr 1
  ext i
  cases x i <;> simp

/-- Canonical bijection between $n$-bit strings of Hamming weight $k$ and $k$-element subsets
of $\mathrm{Fin}\,n$. -/
@[expose]
def weightBitstringEquiv (n k : ℕ) :
    {x : Fin n → Bool // bitWeight x = k} ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun x :=
    ⟨Finset.univ.filter fun i ↦ x.val i = true,
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, x.property⟩⟩
  invFun s :=
    ⟨fun i ↦ decide (i ∈ (s : Finset (Fin n))), by
      rw [bitWeight_def]
      simpa [Finset.filter_univ_mem] using (Finset.mem_powersetCard.mp s.property).2⟩
  left_inv x := by
    ext i
    simp
  right_inv s := by
    ext i
    simp

/-- Forward evaluation of `weightBitstringEquiv` maps a weight-$k$ bitstring $x$ to the finset
of coordinates where $x_i = \mathrm{true}$. -/
@[simp]
theorem weightBitstringEquiv_apply (n k : ℕ) (x : {x : Fin n → Bool // bitWeight x = k}) :
    (weightBitstringEquiv n k x : Finset (Fin n)) = Finset.univ.filter fun i ↦ x.val i = true :=
  rfl

/-- Inverse evaluation of `weightBitstringEquiv` maps a $k$-element subset $s \subseteq
\mathrm{Fin}\,n$ to its Boolean indicator bitstring. -/
@[simp]
theorem weightBitstringEquiv_symm_apply (n k : ℕ)
    (s : (Finset.univ : Finset (Fin n)).powersetCard k) (i : Fin n) :
    ((weightBitstringEquiv n k).symm s).val i = decide (i ∈ (s : Finset (Fin n))) :=
  rfl

/-- The number of $n$-bit strings of Hamming weight $k$ equals the binomial coefficient
$\binom{n}{k}$. -/
theorem card_bitWeight_eq (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ bitWeight x = k).card = Nat.choose n k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (weightBitstringEquiv n k),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma bitWeight_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = 0 ↔ x = fun _ ↦ false := by
  rw [bitWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

private lemma bitWeight_eq_self_iff {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = n ↔ x = fun _ ↦ true := by
  constructor
  · intro h
    have huniv : (Finset.univ.filter fun i : Fin n ↦ x i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [bitWeight_def] using h)
    ext i
    exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp huniv i)).2
  · rintro rfl
    exact bitWeight_one

end BitWeight

section DickeStates

/-- The unnormalized $n$-qubit Dicke state $\sum_{\mathrm{wt}(x) = k} |x\rangle$ of Hamming weight
$k$. -/
@[expose]
noncomputable def dickeUnnorm (n k : ℕ) : QubitSpace n :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ bitWeight x = k), ket x

/-- Definitional expansion of `dickeUnnorm n k`. -/
theorem dickeUnnorm_def (n k : ℕ) :
    dickeUnnorm n k =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ bitWeight x = k), ket x :=
  rfl

/-- Coordinate amplitude of `dickeUnnorm n k` at bitstring $x$: equals $1$ if
$\mathrm{wt}(x) = k$ and $0$ otherwise. -/
@[simp, grind =]
theorem dickeUnnorm_apply (n k : ℕ) (x : Fin n → Bool) :
    (dickeUnnorm n k).ofLp x = if bitWeight x = k then 1 else 0 := by
  rw [dickeUnnorm_def, WithLp.ofLp_sum, Finset.sum_apply]
  simp [ket_apply]

/-- When $n < k$, no $n$-bit string has Hamming weight $k$, so `dickeUnnorm n k = 0`. -/
theorem dickeUnnorm_eq_zero_of_lt {n k : ℕ} (hk : n < k) : dickeUnnorm n k = 0 := by
  ext x
  have hne : bitWeight x ≠ k := Nat.ne_of_lt (lt_of_le_of_lt (bitWeight_le x) hk)
  simp [hne]

/-- The squared $\ell^2$ norm of `dickeUnnorm n k` equals $\binom{n}{k}$. -/
theorem norm_dickeUnnorm_sq (n k : ℕ) : ‖dickeUnnorm n k‖ ^ 2 = (Nat.choose n k : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dickeUnnorm_apply]
  have hterm : ∀ x : Fin n → Bool,
      ‖if bitWeight x = k then (1 : ℂ) else 0‖ ^ 2 = if bitWeight x = k then (1 : ℝ) else 0 := by
    intro x
    split_ifs <;> simp
  have hsum : (∑ x : Fin n → Bool, if bitWeight x = k then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : Fin n → Bool ↦ bitWeight x = k).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  simp_rw [hterm]
  rw [hsum, card_bitWeight_eq]

/-- The $\ell^2$ norm of `dickeUnnorm n k` equals $\sqrt{\binom{n}{k}}$. -/
theorem norm_dickeUnnorm (n k : ℕ) : ‖dickeUnnorm n k‖ = Real.sqrt (Nat.choose n k : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_dickeUnnorm_sq]

/-- The normalized $n$-qubit Dicke state
$|D_k^n\rangle = \binom{n}{k}^{-1/2} \sum_{\mathrm{wt}(x) = k} |x\rangle$. -/
@[expose]
noncomputable def dickeState (n k : ℕ) : QubitSpace n :=
  ((Real.sqrt (Nat.choose n k : ℝ))⁻¹ : ℂ) • dickeUnnorm n k

/-- Definitional expansion of `dickeState n k`. -/
theorem dickeState_def (n k : ℕ) :
    dickeState n k = ((Real.sqrt (Nat.choose n k : ℝ))⁻¹ : ℂ) • dickeUnnorm n k :=
  rfl

/-- Coordinate amplitude of `dickeState n k` at bitstring $x$: equals $\binom{n}{k}^{-1/2}$ if
$\mathrm{wt}(x) = k$ and $0$ otherwise. -/
@[simp, grind =]
theorem dickeState_apply (n k : ℕ) (x : Fin n → Bool) :
    (dickeState n k).ofLp x =
      if bitWeight x = k then ((Real.sqrt (Nat.choose n k : ℝ))⁻¹ : ℂ) else 0 := by
  rw [dickeState_def]
  simp only [PiLp.smul_apply, smul_eq_mul, dickeUnnorm_apply]
  split_ifs <;> simp

/-- Power-law scalar form of the Dicke state:
$|D_k^n\rangle = \binom{n}{k}^{-1/2} \sum_{\mathrm{wt}(x) = k} |x\rangle$. -/
theorem dickeState_eq_rpow_smul (n k : ℕ) :
    dickeState n k = (((Nat.choose n k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • dickeUnnorm n k := by
  have hscalar : ((Real.sqrt (Nat.choose n k : ℝ))⁻¹ : ℂ) =
      (((Nat.choose n k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)]
  rw [dickeState_def, hscalar]

/-- For every $k \le n$, the Dicke state $|D_k^n\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_dickeState {n k : ℕ} (hk : k ≤ n) :
    IsNormalizedState (dickeState n k) := by
  rw [isNormalizedState_iff, dickeState_def, norm_smul, norm_inv, Complex.norm_real,
    norm_dickeUnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : (0 : ℝ) < Real.sqrt (Nat.choose n k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))
  exact inv_mul_cancel₀ hpos.ne'

/-- The weight-$0$ Dicke state $|D_0^n\rangle$ equals the all-zero computational basis state
$|0^n\rangle$. -/
theorem dickeState_zero (n : ℕ) : dickeState n 0 = ket (fun _ ↦ false) := by
  ext x
  simp [dickeState_apply, ket_apply, bitWeight_eq_zero_iff]

/-- The full-weight Dicke state $|D_n^n\rangle$ equals the all-one computational basis state
$|1^n\rangle$. -/
theorem dickeState_self (n : ℕ) : dickeState n n = ket (fun _ ↦ true) := by
  ext x
  simp [dickeState_apply, ket_apply, bitWeight_eq_self_iff]

/-- Negative witness: for $k = n + 1 > n$, `dickeState n (n + 1)` vanishes and is not a
normalized state. -/
theorem not_isNormalizedState_dickeState_succ (n : ℕ) :
    ¬ IsNormalizedState (dickeState n (n + 1)) := by
  have hzero : dickeState n (n + 1) = 0 := by
    rw [dickeState_def, dickeUnnorm_eq_zero_of_lt (Nat.lt_succ_self n), smul_zero]
  rw [hzero]
  exact not_isNormalizedState_zero

end DickeStates

section QubitTensor

private def appendBitstringEquiv (a b : ℕ) :
    (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd b i), fun j ↦ z (Fin.natAdd a j))
  left_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  right_inv z := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma eq_append_iff {a b : ℕ} (z : Fin (a + b) → Bool)
    (x : Fin a → Bool) (y : Fin b → Bool) :
    z = Fin.append x y ↔
      (fun i ↦ z (Fin.castAdd b i)) = x ∧ (fun j ↦ z (Fin.natAdd a j)) = y := by
  have h := ((appendBitstringEquiv a b).symm_apply_eq (x := z) (y := (x, y))).symm
  exact h.trans Prod.ext_iff

/-- Multi-qubit tensor product $\psi \otimes \varphi \in \mathrm{QubitSpace}(a + b)$ of
$\psi \in \mathrm{QubitSpace}(a)$ and $\varphi \in \mathrm{QubitSpace}(b)$, defined on
concatenated bitstrings by
$(\psi \otimes \varphi)(z) = \psi(z_{0 \dots a-1}) \, \varphi(z_{a \dots a+b-1})$. -/
@[expose]
def qubitTensor {a b : ℕ} (ψ : QubitSpace a) (φ : QubitSpace b) : QubitSpace (a + b) :=
  WithLp.toLp 2 fun z : Fin (a + b) → Bool ↦
    ψ.ofLp (fun i ↦ z (Fin.castAdd b i)) * φ.ofLp (fun j ↦ z (Fin.natAdd a j))

/-- Definitional expansion of `qubitTensor ψ φ`. -/
theorem qubitTensor_def {a b : ℕ} (ψ : QubitSpace a) (φ : QubitSpace b) :
    qubitTensor ψ φ =
      WithLp.toLp 2 fun z : Fin (a + b) → Bool ↦
        ψ.ofLp (fun i ↦ z (Fin.castAdd b i)) * φ.ofLp (fun j ↦ z (Fin.natAdd a j)) :=
  rfl

/-- Coordinate evaluation of `qubitTensor ψ φ` at bitstring
$z : \mathrm{Fin}\,(a + b) \to \mathrm{Bool}$. -/
@[simp, grind =]
theorem qubitTensor_apply {a b : ℕ} (ψ : QubitSpace a) (φ : QubitSpace b)
    (z : Fin (a + b) → Bool) :
    (qubitTensor ψ φ).ofLp z =
      ψ.ofLp (fun i ↦ z (Fin.castAdd b i)) * φ.ofLp (fun j ↦ z (Fin.natAdd a j)) :=
  rfl

/-- Left additivity of `qubitTensor`: $(\psi_1 + \psi_2) \otimes \varphi =
\psi_1 \otimes \varphi + \psi_2 \otimes \varphi$. -/
theorem qubitTensor_add_left {a b : ℕ} (ψ₁ ψ₂ : QubitSpace a) (φ : QubitSpace b) :
    qubitTensor (ψ₁ + ψ₂) φ = qubitTensor ψ₁ φ + qubitTensor ψ₂ φ := by
  ext z
  simp [add_mul]

/-- Right additivity of `qubitTensor`: $\psi \otimes (\varphi_1 + \varphi_2) =
\psi \otimes \varphi_1 + \psi \otimes \varphi_2$. -/
theorem qubitTensor_add_right {a b : ℕ} (ψ : QubitSpace a) (φ₁ φ₂ : QubitSpace b) :
    qubitTensor ψ (φ₁ + φ₂) = qubitTensor ψ φ₁ + qubitTensor ψ φ₂ := by
  ext z
  simp [mul_add]

/-- Left $\mathbb{C}$-homogeneity of `qubitTensor`: $(c\psi) \otimes \varphi =
c(\psi \otimes \varphi)$. -/
theorem qubitTensor_smul_left {a b : ℕ} (c : ℂ) (ψ : QubitSpace a) (φ : QubitSpace b) :
    qubitTensor (c • ψ) φ = c • qubitTensor ψ φ := by
  ext z
  simp [mul_assoc]

/-- Right $\mathbb{C}$-homogeneity of `qubitTensor`: $\psi \otimes (c\varphi) =
c(\psi \otimes \varphi)$. -/
theorem qubitTensor_smul_right {a b : ℕ} (c : ℂ) (ψ : QubitSpace a) (φ : QubitSpace b) :
    qubitTensor ψ (c • φ) = c • qubitTensor ψ φ := by
  ext z
  simp [mul_left_comm]

/-- Tensoring with $0$ on the left yields $0$. -/
@[simp]
theorem qubitTensor_zero_left {a b : ℕ} (φ : QubitSpace b) :
    qubitTensor (0 : QubitSpace a) φ = 0 := by
  ext z
  simp

/-- Tensoring with $0$ on the right yields $0$. -/
@[simp]
theorem qubitTensor_zero_right {a b : ℕ} (ψ : QubitSpace a) :
    qubitTensor ψ (0 : QubitSpace b) = 0 := by
  ext z
  simp

/-- Tensor product of computational basis kets:
$|x\rangle \otimes |y\rangle = |\mathrm{append}(x, y)\rangle$. -/
theorem qubitTensor_ket {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    qubitTensor (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  simp only [qubitTensor_apply, ket_apply, eq_append_iff]
  split_ifs <;> simp_all

/-- Multiplicativity of the $\ell^2$ norm under the multi-qubit tensor product:
$\|\psi \otimes \varphi\| = \|\psi\|\,\|\varphi\|$. -/
theorem norm_qubitTensor {a b : ℕ} (ψ : QubitSpace a) (φ : QubitSpace b) :
    ‖qubitTensor ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow]
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hmul : (∑ x : Fin a → Bool, ‖ψ.ofLp x‖ ^ 2) * (∑ y : Fin b → Bool, ‖φ.ofLp y‖ ^ 2) =
      ∑ x : Fin a → Bool, ∑ y : Fin b → Bool, ‖ψ.ofLp x‖ ^ 2 * ‖φ.ofLp y‖ ^ 2 :=
    Fintype.sum_mul_sum _ _
  have hprod : ∑ p : (Fin a → Bool) × (Fin b → Bool), ‖ψ.ofLp p.1‖ ^ 2 * ‖φ.ofLp p.2‖ ^ 2 =
      ∑ x : Fin a → Bool, ∑ y : Fin b → Bool, ‖ψ.ofLp x‖ ^ 2 * ‖φ.ofLp y‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [hmul, ← hprod]
  refine (Fintype.sum_equiv (appendBitstringEquiv a b) _ _ fun p ↦ ?_).symm
  simp only [appendBitstringEquiv, Equiv.coe_fn_mk, qubitTensor_apply, norm_mul, mul_pow,
    Fin.append_left, Fin.append_right]

/-- The multi-qubit tensor product of two normalized quantum states is a normalized state. -/
theorem IsNormalizedState.qubitTensor {a b : ℕ} {ψ : QubitSpace a} {φ : QubitSpace b}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    IsNormalizedState (qubitTensor ψ φ) := by
  rw [isNormalizedState_iff] at hψ hφ ⊢
  rw [norm_qubitTensor, hψ, hφ, mul_one]

/-- Coordinate amplitude of the tensor product $|D_k^a\rangle \otimes |0^b\rangle$ at a bitstring
$z : \mathrm{Fin}\,(a + b) \to \mathrm{Bool}$. -/
theorem qubitTensor_dickeState_zero_apply {a b k : ℕ} (z : Fin (a + b) → Bool) :
    (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false))).ofLp z =
      if (∀ j : Fin b, z (Fin.natAdd a j) = false) ∧
          bitWeight (fun i : Fin a ↦ z (Fin.castAdd b i)) = k then
        ((Real.sqrt (Nat.choose a k : ℝ))⁻¹ : ℂ)
      else 0 := by
  simp only [qubitTensor_apply, dickeState_apply, ket_apply, funext_iff]
  split_ifs <;> simp_all

/-- Projective proportionality of vectors in a complex module: $\psi$ and $\varphi$ are
proportional if $\psi = c\,\varphi$ for some nonzero scalar $c \in \mathbb{C}^{\times}$. -/
@[expose]
def AreProportional {H : Type*} [AddCommMonoid H] [Module ℂ H] (ψ φ : H) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ψ = c • φ

/-- Definitional unfolding of `AreProportional`. -/
theorem areProportional_iff {H : Type*} [AddCommMonoid H] [Module ℂ H] (ψ φ : H) :
    AreProportional ψ φ ↔ ∃ c : ℂ, c ≠ 0 ∧ ψ = c • φ :=
  Iff.rfl

/-- If $\psi = r\,\varphi$ for a strictly positive real scalar $r > 0$, then $\psi$ and
$\varphi$ are proportional. -/
theorem areProportional_of_pos_real {H : Type*} [AddCommMonoid H] [Module ℂ H] {ψ φ : H}
    {r : ℝ} (hr : 0 < r) (h : ψ = (r : ℂ) • φ) : AreProportional ψ φ :=
  ⟨(r : ℂ), Complex.ofReal_ne_zero.mpr hr.ne', h⟩

/-- Projective proportionality is reflexive. -/
@[refl]
theorem AreProportional.refl {H : Type*} [AddCommMonoid H] [Module ℂ H] (ψ : H) :
    AreProportional ψ ψ :=
  ⟨1, one_ne_zero, (one_smul ℂ ψ).symm⟩

/-- Projective proportionality is symmetric. -/
@[symm]
theorem AreProportional.symm {H : Type*} [AddCommMonoid H] [Module ℂ H] {ψ φ : H}
    (h : AreProportional ψ φ) : AreProportional φ ψ := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- Projective proportionality is transitive. -/
@[trans]
theorem AreProportional.trans {H : Type*} [AddCommMonoid H] [Module ℂ H] {ψ φ χ : H}
    (h₁ : AreProportional ψ φ) (h₂ : AreProportional φ χ) : AreProportional ψ χ := by
  rcases h₁ with ⟨c₁, hc₁, rfl⟩
  rcases h₂ with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (mul_smul c₁ c₂ χ).symm⟩

/-- Coordinate criterion for non-proportionality in `EuclideanSpace ℂ ι`: if $\varphi$ takes
equal values at two coordinates $x, y \in \iota$ where $\psi$ takes distinct values, then $\psi$
and $\varphi$ are not proportional. -/
theorem not_areProportional_of_coord_ne {ι : Type*} {ψ φ : EuclideanSpace ℂ ι} {x y : ι}
    (hφ : φ.ofLp x = φ.ofLp y) (hψ : ψ.ofLp x ≠ ψ.ofLp y) :
    ¬ AreProportional ψ φ := by
  rintro ⟨c, _, rfl⟩
  exact hψ (by simp [hφ])

private lemma bitWeight_lt_nat (n m : ℕ) (hm : m ≤ n) :
    bitWeight (fun i : Fin n ↦ decide (i.val < m)) = m := by
  rw [bitWeight_def]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ decide (i.val < m) = true).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by simpa using hi⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩, by simp, rfl⟩
  simpa using hcard

private lemma bitWeight_eq_zero_nat (b : ℕ) (hb : 0 < b) :
    bitWeight (fun j : Fin b ↦ decide (j.val = 0)) = 1 := by
  rw [bitWeight_def]
  have hfilt : (Finset.univ.filter fun j : Fin b ↦ decide (j.val = 0) = true) = {⟨0, hb⟩} := by
    ext j
    simp [Fin.ext_iff]
  rw [hfilt, Finset.card_singleton]

/-- Positive factorization witness: at $k = 0$, $|D_0^a\rangle \otimes |0^b\rangle =
|D_0^{a+b}\rangle$ (and in particular the two states are proportional). -/
theorem qubitTensor_dickeState_zero_of_zero (a b : ℕ) :
    qubitTensor (dickeState a 0) (ket (fun _ : Fin b ↦ false)) = dickeState (a + b) 0 := by
  rw [dickeState_zero a, dickeState_zero (a + b), qubitTensor_ket]
  congr 1
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- General entanglement separation witness for Dicke states: for $0 < k \le a$ and $b > 0$,
$|D_k^a\rangle \otimes |0^b\rangle$ is not proportional to $|D_k^{a+b}\rangle$. -/
theorem not_areProportional_qubitTensor_dickeState_zero {a b k : ℕ}
    (hk0 : 0 < k) (hka : k ≤ a) (hb : 0 < b) :
    ¬ AreProportional (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false)))
      (dickeState (a + b) k) := by
  -- Step 1: Build two weight-`k` bitstrings `z₁` (all `k` ones in prefix) and `z₂` (one in suffix).
  let x₁ : Fin a → Bool := fun i ↦ decide (i.val < k)
  let y₁ : Fin b → Bool := fun _ ↦ false
  let z₁ : Fin (a + b) → Bool := Fin.append x₁ y₁
  let x₂ : Fin a → Bool := fun i ↦ decide (i.val < k - 1)
  let y₂ : Fin b → Bool := fun j ↦ decide (j.val = 0)
  let z₂ : Fin (a + b) → Bool := Fin.append x₂ y₂
  have hw₁ : bitWeight z₁ = k := by
    rw [bitWeight_append, bitWeight_lt_nat a k hka, bitWeight_zero, add_zero]
  have hw₂ : bitWeight z₂ = k := by
    rw [bitWeight_append, bitWeight_lt_nat a (k - 1) (by omega), bitWeight_eq_zero_nat b hb]
    omega
  -- Step 2: `|D_k^{a+b}⟩` assigns equal amplitudes to `z₁` and `z₂`.
  have hdicke : (dickeState (a + b) k).ofLp z₁ = (dickeState (a + b) k).ofLp z₂ := by
    simp [dickeState_apply, hw₁, hw₂]
  -- Step 3: `|D_k^a⟩ ⊗ |0^b⟩` is nonzero at `z₁` and `0` at `z₂`.
  have hprod₁ : (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false))).ofLp z₁ =
      ((Real.sqrt (Nat.choose a k : ℝ))⁻¹ : ℂ) := by
    rw [qubitTensor_dickeState_zero_apply]
    have hy₁ : ∀ j : Fin b, z₁ (Fin.natAdd a j) = false := fun j ↦ by simp [z₁, y₁]
    have hx₁ : bitWeight (fun i : Fin a ↦ z₁ (Fin.castAdd b i)) = k := by
      simpa [z₁, Fin.append_left] using bitWeight_lt_nat a k hka
    simp [hy₁, hx₁]
  have hprod₂ : (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false))).ofLp z₂ = 0 := by
    rw [qubitTensor_dickeState_zero_apply]
    have hnot : ¬ ∀ j : Fin b, z₂ (Fin.natAdd a j) = false := fun h ↦ by
      have h0 := h ⟨0, hb⟩
      dsimp only [z₂] at h0
      rw [Fin.append_right] at h0
      simp [y₂] at h0
    simp [hnot]
  have hne : (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false))).ofLp z₁ ≠
      (qubitTensor (dickeState a k) (ket (fun _ : Fin b ↦ false))).ofLp z₂ := by
    rw [hprod₁, hprod₂]
    have hpos : (0 : ℝ) < Real.sqrt (Nat.choose a k : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hka))
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  exact not_areProportional_of_coord_ne hdicke hne

/-- Concrete $3$-qubit $W$-state entanglement witness: $|D_1^2\rangle \otimes |0\rangle$ is not
proportional to $|D_1^3\rangle$. -/
theorem not_areProportional_qubitTensor_dickeState_two_one :
    ¬ AreProportional (qubitTensor (dickeState 2 1) (ket (fun _ : Fin 1 ↦ false)))
      (dickeState 3 1) :=
  not_areProportional_qubitTensor_dickeState_zero (a := 2) (b := 1) (k := 1)
    Nat.one_pos (by omega) Nat.one_pos

end QubitTensor

end QuantumInformation
