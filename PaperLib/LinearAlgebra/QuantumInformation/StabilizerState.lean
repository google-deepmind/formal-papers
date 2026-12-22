module

public import PaperLib.LinearAlgebra.QuantumInformation.CliffordGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.Complex.Circle

import Mathlib.GroupTheory.QuotientGroup.Basic
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Multi-Qubit Stabilizer States, Clifford Preparability, and the $W_n$ Non-Stabilizer Theorem

This module builds on `PaperLib.LinearAlgebra.QuantumInformation.CliffordGroup` to develop
Clifford-preparable states, the circle-phase characterization of `IsCliffordUnitary`, the
computational-basis alias `cliffordQubitGroup`, the Gottesman–Aaronson equivalence
`isStabilizerState_iff_exists_clifford` between stabilizer-subgroup and Clifford-orbit
characterizations of `IsStabilizerState`, the stabilizer cardinality theorem
`IsStabilizerState.natCard_pauliStabilizer`, and the $n$-qubit $W_n$ state on `QubitSpace n`
under standard Lean axioms (Gottesman 1997; Nielsen & Chuang, §10.5; Bravyi & Gosset,
*Phys. Rev. Lett.* 116, 250501 (2016)). We prove that $W_2$ is Clifford-preparable and a
stabilizer state, and prove that for $n \ge 3$ the Pauli stabilizer of $W_n$ has order $2$
($\{+I, -Z^{\otimes n}\}$), so $W_n$ is neither a stabilizer state nor Clifford-preparable.

## Main declarations

- `QuantumInformation.oneHotBitstring`, `QuantumInformation.oneHotKet`,
  `QuantumInformation.wState`, `QuantumInformation.card_filter_oneHotBitstring`,
  `QuantumInformation.wState_apply_oneHotBitstring`,
  `QuantumInformation.wState_apply_of_ne_oneHotBitstring`, `QuantumInformation.wState_apply_eq_ite`,
  `QuantumInformation.isNormalizedState_wState`,
  `QuantumInformation.bornProb_wState_oneHotBitstring`,
  `QuantumInformation.bornProb_wState_of_ne_oneHotBitstring`,
  `QuantumInformation.bornProb_wState_eq_ite`: one-hot bitstrings, kets, and $W_n$.
- `QuantumInformation.toEuclideanLin_pauliNMat_apply`,
  `QuantumInformation.two_pow_le_natCard_pauliStabilizer_of_isStabilizerState`,
  `QuantumInformation.isCliffordUnitary_iff_forall_exists_circle_smul`,
  `QuantumInformation.cliffordQubitGroup`,
  `QuantumInformation.pauliQubitGroup_le_cliffordQubitGroup`,
  `QuantumInformation.IsCliffordPreparable`: $\mathrm{Cl}_n$ aliases and Clifford preparability.
- `QuantumInformation.isStabilizerState_ket_false`,
  `QuantumInformation.isCliffordPreparable_ket_false`,
  `QuantumInformation.IsStabilizerState.clifford_smul`,
  `QuantumInformation.IsCliffordPreparable.isStabilizerState`,
  `QuantumInformation.isStabilizerState_iff_exists_clifford`,
  `QuantumInformation.IsStabilizerState.natCard_pauliStabilizer`,
  `QuantumInformation.pauliXX_mem_pauliStabilizer_wState_two`,
  `QuantumInformation.pauliYY_mem_pauliStabilizer_wState_two`,
  `QuantumInformation.isCliffordPreparable_wState_two`,
  `QuantumInformation.isStabilizerState_wState_two`,
  `QuantumInformation.mem_pauliStabilizer_wState_iff`,
  `QuantumInformation.natCard_pauliStabilizer_wState`,
  `QuantumInformation.not_isStabilizerState_wState`,
  `QuantumInformation.not_isCliffordPreparable_wState`: Clifford invariance, orbit equivalence,
  $W_2$ preparability, and the $n \ge 3$ non-stabilizer theorem for $W_n$.

## References

* Chinonso Onah, Roman Firt, Kristel Michielsen, *Empirical Quantum Advantage in Constrained
  Optimization from Encoded Unitary Designs*, arXiv:2511.14296 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix MatrixGroups

namespace QuantumInformation

section OneHotAndWState

/-- The $k$-th one-hot computational-basis bitstring $e_k : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
@[expose] def oneHotBitstring {n : ℕ} (k : Fin n) : Fin n → Bool := fun j ↦ decide (j = k)

/-- Definitional expansion of `oneHotBitstring`. -/
lemma oneHotBitstring_def {n : ℕ} (k : Fin n) : oneHotBitstring k = fun j ↦ decide (j = k) := rfl

/-- Coordinate evaluation of `oneHotBitstring`. -/
@[simp, grind =] lemma oneHotBitstring_apply {n : ℕ} (k j : Fin n) :
    oneHotBitstring k j = decide (j = k) := rfl

/-- The assignment $k \mapsto e_k$ of one-hot bitstrings is injective. -/
theorem oneHotBitstring_injective {n : ℕ} : Function.Injective (oneHotBitstring (n := n)) := by
  intro k₁ k₂ h; simpa using (congrFun h k₁).symm

/-- Equality of one-hot bitstrings holds if and only if their active indices coincide. -/
@[simp, grind =] lemma oneHotBitstring_inj {n : ℕ} {k₁ k₂ : Fin n} :
    oneHotBitstring k₁ = oneHotBitstring k₂ ↔ k₁ = k₂ := oneHotBitstring_injective.eq_iff

/-- A bitstring $x$ has Hamming weight $1$ iff $x = \mathrm{oneHotBitstring}\,k$ for some $k$. -/
theorem card_filter_eq_one_iff_exists_oneHotBitstring {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun j ↦ x j).card = 1 ↔ ∃ k : Fin n, x = oneHotBitstring k := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, funext fun j ↦ ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by subst hk; ext j; simp⟩⟩
  have hmem := Finset.ext_iff.mp hk j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
  exact Bool.eq_iff_iff.mpr (hmem.trans decide_eq_true_iff.symm)

/-- Every one-hot bitstring $e_k$ has Hamming weight $1$. -/
theorem card_filter_oneHotBitstring {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ oneHotBitstring k j).card = 1 :=
  (card_filter_eq_one_iff_exists_oneHotBitstring (oneHotBitstring k)).mpr ⟨k, rfl⟩

/-- The $k$-th one-hot computational-basis ket $|e_k\rangle \in \mathrm{QubitSpace}(n)$. -/
@[expose] noncomputable def oneHotKet {n : ℕ} (k : Fin n) : QubitSpace n := ket (oneHotBitstring k)

/-- Definitional representation of `oneHotKet k` as `ket (oneHotBitstring k)`. -/
lemma oneHotKet_def {n : ℕ} (k : Fin n) : oneHotKet k = ket (oneHotBitstring k) := rfl

/-- Coordinate evaluation of `oneHotKet k`. -/
@[simp, grind =] lemma oneHotKet_apply {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    (oneHotKet k).ofLp x = if x = oneHotBitstring k then 1 else 0 := by
  rw [oneHotKet_def, ket_apply]

/-- Every one-hot ket $|e_k\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_oneHotKet {n : ℕ} (k : Fin n) : IsNormalizedState (oneHotKet k) :=
  isNormalizedState_ket (oneHotBitstring k)

/-- Orthonormality of one-hot kets: $\langle e_{k_1}, e_{k_2} \rangle_{\mathbb{C}} = \delta$. -/
theorem inner_oneHotKet_oneHotKet {n : ℕ} (k₁ k₂ : Fin n) :
    ⟪oneHotKet k₁, oneHotKet k₂⟫_ℂ = if k₁ = k₂ then 1 else 0 := by
  simp [oneHotKet_def, inner_ket_ket]

/-- The $n$-qubit $W_n$ state $\frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} |e_k\rangle$. -/
@[expose] noncomputable def wState (n : ℕ) : QubitSpace n :=
  ((Real.sqrt n : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, oneHotKet k

/-- Definitional expansion of `wState n`. -/
lemma wState_def (n : ℕ) : wState n = ((Real.sqrt n : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, oneHotKet k := rfl

/-- Coordinate evaluation of `wState n`. -/
@[simp, grind =] lemma wState_apply {n : ℕ} (x : Fin n → Bool) :
    (wState n).ofLp x =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ k : Fin n, if x = oneHotBitstring k then 1 else 0 := by
  simp [wState_def]

/-- Coordinate evaluation of `wState n` at a one-hot bitstring $e_k$. -/
theorem wState_apply_oneHotBitstring {n : ℕ} (k : Fin n) :
    (wState n).ofLp (oneHotBitstring k) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by simp

/-- Coordinate evaluation of `wState n` outside the one-hot bitstrings. -/
theorem wState_apply_of_ne_oneHotBitstring {n : ℕ} {x : Fin n → Bool}
    (hx : ∀ k : Fin n, x ≠ oneHotBitstring k) : (wState n).ofLp x = 0 := by
  rw [wState_apply,
    Finset.sum_eq_zero (fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hx k)), mul_zero]

/-- Hamming-weight piecewise amplitude formula for `wState n`. -/
theorem wState_apply_eq_ite {n : ℕ} (x : Fin n → Bool) :
    (wState n).ofLp x =
      if (Finset.univ.filter fun j : Fin n ↦ x j).card = 1 then
        ((Real.sqrt n : ℝ) : ℂ)⁻¹
      else 0 := by
  split_ifs with hx
  · obtain ⟨k, rfl⟩ := (card_filter_eq_one_iff_exists_oneHotBitstring x).mp hx
    exact wState_apply_oneHotBitstring k
  · exact wState_apply_of_ne_oneHotBitstring fun k hk ↦
      hx ((card_filter_eq_one_iff_exists_oneHotBitstring x).mpr ⟨k, hk⟩)

/-- Born-rule probability of `wState n` at `oneHotBitstring k` equals $n^{-1}$. -/
theorem bornProb_wState_oneHotBitstring {n : ℕ} (k : Fin n) :
    bornProb (wState n) (oneHotBitstring k) = (n : ℝ)⁻¹ := by
  rw [bornProb_apply, wState_apply_oneHotBitstring, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Born-rule probability of `wState n` vanishes outside one-hot bitstrings. -/
theorem bornProb_wState_of_ne_oneHotBitstring {n : ℕ} {x : Fin n → Bool}
    (hx : ∀ k : Fin n, x ≠ oneHotBitstring k) : bornProb (wState n) x = 0 := by
  rw [bornProb_apply, wState_apply_of_ne_oneHotBitstring hx, norm_zero, sq, zero_mul]

/-- Hamming-weight piecewise Born-rule distribution for `wState n`. -/
theorem bornProb_wState_eq_ite {n : ℕ} (x : Fin n → Bool) :
    bornProb (wState n) x =
      if (Finset.univ.filter fun j : Fin n ↦ x j).card = 1 then (n : ℝ)⁻¹ else 0 := by
  split_ifs with hx
  · obtain ⟨k, rfl⟩ := (card_filter_eq_one_iff_exists_oneHotBitstring x).mp hx
    exact bornProb_wState_oneHotBitstring k
  · exact bornProb_wState_of_ne_oneHotBitstring fun k hk ↦
      hx ((card_filter_eq_one_iff_exists_oneHotBitstring x).mpr ⟨k, hk⟩)

/-- For every $n > 0$, the $n$-qubit state `wState n` is normalized ($\|W_n\| = 1$). -/
theorem isNormalizedState_wState {n : ℕ} (hn : 0 < n) : IsNormalizedState (wState n) := by
  rw [← isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨bornProb_nonneg (wState n), ?_⟩
  have hite : ∀ x : Fin n → Bool, bornProb (wState n) x =
      if x ∈ Finset.univ.image (oneHotBitstring (n := n)) then (n : ℝ)⁻¹ else 0 := fun x ↦ by
    split_ifs with hx
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact bornProb_wState_oneHotBitstring k
    · exact bornProb_wState_of_ne_oneHotBitstring fun k hk ↦
        hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
  simp_rw [hite]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.card_image_of_injective _ oneHotBitstring_injective, Finset.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

end OneHotAndWState

section StabilizerAndClifford

private lemma pauliBitMat_apply_finTwoEquiv_symm (xb zb ai bi : Bool) :
    pauliBitMat xb zb (finTwoEquiv.symm ai) (finTwoEquiv.symm bi) =
      if bi = xor ai xb then
        (if xb ∧ zb then -Complex.I else 1) * (if zb then (bitSpin ai : ℂ) else 1)
      else 0 := by
  cases xb <;> cases zb <;> cases ai <;> cases bi <;> simp [finTwoEquiv]

/-- Coordinate evaluation of `Matrix.toEuclideanLin (pauliNMat k x z)` on `QubitSpace n`. -/
theorem toEuclideanLin_pauliNMat_apply {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool)
    (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat k x z) ψ).ofLp a =
      pauliPhase k *
        (∏ i : Fin n,
          (if x i ∧ z i then -Complex.I else 1) * (if z i then (bitSpin (a i) : ℂ) else 1)) *
        ψ.ofLp (fun i ↦ xor (a i) (x i)) := by
  classical
  change (pauliNMat k x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ xor (a i) (x i))]
  · rw [pauliNMat_def]; congr 1; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [pauliBitMat_apply_finTwoEquiv_symm, ↓reduceIte]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [pauliNMat_def, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [pauliBitMat_apply_finTwoEquiv_symm, ite_eq_right_iff.mpr fun h ↦ absurd h hi]),
      mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every $n$-qubit stabilizer state $\psi$ has full Pauli stabilizer of size at least $2^n$. -/
theorem two_pow_le_natCard_pauliStabilizer_of_isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : 2 ^ n ≤ Nat.card (pauliStabilizer ψ) := by
  obtain ⟨_, S, _, hcard, hfix⟩ := hψ
  have : Finite ↥(pauliQubitGroup n) := finite_pauliQubitGroup n
  exact hcard ▸ Subgroup.card_le_of_le fun g hg ↦ hfix g hg

/-- Phase-up-to-$\mathrm{U}(1)$ characterization of Clifford unitaries. -/
theorem isCliffordUnitary_iff_forall_exists_circle_smul {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U ↔
      ∀ P ∈ pauliQubitGroup n, ∃ c : Circle, ∃ Q ∈ pauliQubitGroup n,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
          (c : ℂ) • (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine ⟨fun hU P hP ↦
      ⟨1, U * P * U⁻¹, hU P hP, by simp [Matrix.star_eq_conjTranspose, mul_assoc]⟩,
    fun h P hP ↦ ?_⟩
  obtain ⟨c, Q, hQ, hcQ⟩ := h P hP
  have hconj : ((U * P * U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (c : ℂ) • (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simpa [Matrix.star_eq_conjTranspose, mul_assoc] using hcQ
  have hpowL : (U * P * U⁻¹) ^ 4 = 1 := by
    rw [← MulAut.conj_apply, ← map_pow, pow_four_eq_one_of_mem_pauliQubitGroup hP, map_one]
  have hmat4 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((c : ℂ) ^ 4) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        = (((U * P * U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ^ 4 := by
            rw [← SubmonoidClass.coe_pow, hpowL, OneMemClass.coe_one]
      _ = ((c : ℂ) ^ 4) • (((Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ^ 4) := by
            rw [hconj, smul_pow]
      _ = ((c : ℂ) ^ 4) • 1 := by
            rw [← SubmonoidClass.coe_pow, pow_four_eq_one_of_mem_pauliQubitGroup hQ,
              OneMemClass.coe_one]
  have hc4 : (c : ℂ) ^ 4 = 1 := by
    simpa using (congrFun (congrFun hmat4 (fun _ ↦ false)) (fun _ ↦ false)).symm
  have hfac :
      ((c : ℂ) - 1) * ((c : ℂ) + 1) * ((c : ℂ) - Complex.I) * ((c : ℂ) + Complex.I) = 0 := by
    calc ((c : ℂ) - 1) * ((c : ℂ) + 1) * ((c : ℂ) - Complex.I) * ((c : ℂ) + Complex.I)
        = ((c : ℂ) ^ 2 - 1) * ((c : ℂ) ^ 2 - Complex.I ^ 2) := by ring
      _ = (c : ℂ) ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := sub_eq_zero.mpr hc4
  have hm : ∃ m : ZMod 4, (c : ℂ) = pauliPhase m := by
    rcases mul_eq_zero.mp hfac with h123 | h4'
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨0, (sub_eq_zero.mp h1).trans pauliPhase_zero.symm⟩
        · exact ⟨2, (eq_neg_of_add_eq_zero_left h2).trans pauliPhase_two.symm⟩
      · exact ⟨1, (sub_eq_zero.mp h3).trans pauliPhase_one.symm⟩
    · exact ⟨3, (eq_neg_of_add_eq_zero_left h4').trans pauliPhase_three.symm⟩
  obtain ⟨m, hm⟩ := hm; obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hQ
  have hsmul : U * P * U⁻¹ = pauliNUnitary (m + k) x z := by
    apply Subtype.ext; rw [hconj, hm, coe_pauliNUnitary, coe_pauliNUnitary]
    ext a b; simp [pauliNMat_def, pauliPhase_add, mul_assoc]
  exact hsmul ▸ pauliNUnitary_mem_pauliQubitGroup _ _ _

/-- The $n$-qubit Clifford group $\mathrm{Cl}_n = N_{\mathrm{U}(2^n)}(P_n) \le \mathrm{U}(2^n)$,
aliasing the canonical `cliffordGroup n`. -/
abbrev cliffordQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  cliffordGroup n

/-- Membership characterization of `cliffordQubitGroup n`. -/
@[simp, grind =] theorem mem_cliffordQubitGroup_iff {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordQubitGroup n ↔ IsCliffordUnitary U := mem_cliffordGroup_iff

/-- Every $n$-qubit Pauli unitary belongs to the $n$-qubit Clifford group. -/
theorem pauliQubitGroup_le_cliffordQubitGroup (n : ℕ) : pauliQubitGroup n ≤ cliffordQubitGroup n :=
  pauliQubitGroup_le_cliffordGroup n

/-- An $n$-qubit state $\psi$ is *Clifford-preparable* if $\psi = c \cdot U|0^n\rangle$ for some
$c \in \mathrm{U}(1)$ and $U \in \mathrm{Cl}_n$. -/
@[expose] def IsCliffordPreparable {n : ℕ} (ψ : QubitSpace n) : Prop :=
  ∃ (c : Circle) (U : cliffordQubitGroup n),
    ψ = (c : ℂ) • Matrix.toEuclideanLin U.val.val (ket (fun _ ↦ false))

/-- Definitional expansion of `IsCliffordPreparable`. -/
lemma isCliffordPreparable_def {n : ℕ} (ψ : QubitSpace n) :
    IsCliffordPreparable ψ = ∃ (c : Circle) (U : cliffordQubitGroup n),
      ψ = (c : ℂ) • Matrix.toEuclideanLin U.val.val (ket (fun _ ↦ false)) := rfl

/-- Logical equivalence characterization of `IsCliffordPreparable`. -/
lemma isCliffordPreparable_iff {n : ℕ} (ψ : QubitSpace n) :
    IsCliffordPreparable ψ ↔ ∃ (c : Circle) (U : cliffordQubitGroup n),
      ψ = (c : ℂ) • Matrix.toEuclideanLin U.val.val (ket (fun _ ↦ false)) := Iff.rfl

end StabilizerAndClifford

section CliffordInvariance

/-- The computational-basis state $|0^n\rangle$ is an $n$-qubit stabilizer state. -/
theorem isStabilizerState_ket_false (n : ℕ) :
    IsStabilizerState (ket (fun _ : Fin n ↦ false)) :=
  isStabilizerState_ket (fun _ : Fin n ↦ false)

/-- The computational-basis state $|0^n\rangle$ is Clifford-preparable. -/
theorem isCliffordPreparable_ket_false (n : ℕ) :
    IsCliffordPreparable (ket (fun _ : Fin n ↦ false)) := by
  refine ⟨1, 1, ?_⟩
  ext a
  change (ket (fun _ : Fin n ↦ false)).ofLp a =
    ((1 : ℂ) * ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
      (ket (fun _ : Fin n ↦ false)).ofLp) a)
  simp

/-- Acting on a stabilizer state by $U \in \mathrm{Cl}_n$ and $c \in \mathrm{U}(1)$ yields a
stabilizer state. -/
theorem IsStabilizerState.clifford_smul {n : ℕ} {ψ : QubitSpace n} (hψ : IsStabilizerState ψ)
    (c : Circle) (U : cliffordQubitGroup n) :
    IsStabilizerState ((c : ℂ) • Matrix.toEuclideanLin U.val.val ψ) := by
  rw [← unitaryAct_apply]
  exact (isStabilizerState_smul_iff (Circle.norm_coe c) (unitaryAct U.val ψ)).mpr
    (hψ.unitaryAct_of_mem_cliffordGroup U.property)

/-- Every Clifford-preparable $n$-qubit state is a stabilizer state. -/
theorem IsCliffordPreparable.isStabilizerState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsCliffordPreparable ψ) : IsStabilizerState ψ := by
  obtain ⟨c, U, rfl⟩ := hψ; exact (isStabilizerState_ket_false n).clifford_smul c U

private lemma smul_eq_self_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {c : ℂ} (hc : c • ψ = ψ) : c = 1 := by
  rcases smul_eq_zero.mp (by rw [sub_smul, one_smul, hc, sub_self] : (c - 1) • ψ = 0) with
    h0 | hψ0
  · exact sub_eq_zero.mp h0
  · have hn : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
    rw [hψ0, norm_zero] at hn; exact absurd hn zero_ne_one

private lemma pauliStabilizer_mem_iff_k {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {g : pauliQubitGroup n} (hg : g ∈ pauliStabilizer ψ) :
    ∃ (k : ZMod 4) (x z : Fin n → Bool), (k = 0 ∨ k = 2) ∧ g.val = pauliNUnitary k x z := by
  obtain ⟨s, x, z, rfl | rfl, hmat⟩ := hψ.pauliStabilizer_mem_iff_sign hg
  · refine ⟨0, x, z, Or.inl rfl, Subtype.ext ?_⟩
    rw [coe_pauliNUnitary, hmat]; simp
  · refine ⟨2, x, z, Or.inr rfl, Subtype.ext ?_⟩
    rw [coe_pauliNUnitary, pauliNMat_smul_zero, pauliPhase_two, hmat]; simp

private lemma conj_pauliPiQuarter_of_sym {n : ℕ} (qx qz : Fin n → Bool) (k : ZMod 4)
    (x z : Fin n → Bool) (h : pauliSymplectic qx qz x z ≠ 0) :
    ∃ k' : ZMod 4, pauliPiQuarterUnitary qx qz * pauliNUnitary k x z *
      (pauliPiQuarterUnitary qx qz)⁻¹ = pauliNUnitary k' (fun i ↦ xor (qx i) (x i))
        (fun i ↦ xor (qz i) (z i)) :=
  ⟨_, by rw [pauliPiQuarterUnitary_conj_eq_code qx qz (k, x, z), pauliPiQuarterConjCode_def,
    ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]⟩

private lemma exists_clifford_conj_pauliSiteZ_zero {m : ℕ} {ψ : QubitSpace (m + 1)}
    (hψ : IsNormalizedState ψ) {g : pauliQubitGroup (m + 1)} (hg : g ∈ pauliStabilizer ψ)
    (hg1 : g ≠ 1) : ∃ U ∈ cliffordGroup (m + 1), U * g.val * U⁻¹ = pauliSiteZ 0 := by
  obtain ⟨k, x, z, hk, hgk⟩ := pauliStabilizer_mem_iff_k hψ hg
  have hxz : ¬ (x = (fun _ ↦ false) ∧ z = (fun _ ↦ false)) := by
    rintro ⟨rfl, rfl⟩; rcases hk with rfl | rfl
    · exact hg1 (Subtype.ext (hgk.trans pauliNUnitary_zero_false_false))
    · have hact : unitaryAct g.val ψ = (-1 : ℂ) • ψ := by
        rw [unitaryAct_apply, hgk, coe_pauliNUnitary, pauliNMat_smul_zero, pauliPhase_two,
          pauliNMat_zero_false_false]
        ext a; simp
      have hfix : unitaryAct g.val ψ = ψ := by
        rw [unitaryAct_apply]; exact mem_pauliStabilizer_iff.mp hg
      rw [hfix] at hact
      have hc := smul_eq_self_of_isNormalizedState hψ hact.symm; norm_num at hc
  let e₀ : Fin (m + 1) → Bool := fun i ↦ decide (i = 0)
  have he₀_upd : Function.update (fun _ : Fin (m + 1) ↦ false) 0 true = e₀ := by
    funext i; by_cases hi : i = 0 <;> simp [e₀, hi]
  have hstep1 : ∃ V₁ ∈ cliffordGroup (m + 1), ∃ (k₁ : ZMod 4) (x₁ z₁ : Fin (m + 1) → Bool),
      x₁ 0 = true ∧ V₁ * g.val * V₁⁻¹ = pauliNUnitary k₁ x₁ z₁ := by
    by_cases hx0 : x 0 = true
    · exact ⟨1, (cliffordGroup (m + 1)).one_mem, k, x, z, hx0, by simpa using hgk⟩
    · have hx0f : x 0 = false := by cases h : x 0 <;> simp_all
      by_cases hz0 : z 0 = true
      · obtain ⟨k₁, hk₁⟩ := conj_pauliPiQuarter_of_sym e₀ (fun _ ↦ false) k x z (by
          rw [pauliSymplectic_def, Fin.sum_univ_succ]
          have hr : (∑ j : Fin m, if xor (e₀ j.succ && z j.succ) (false && x j.succ) then
              (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [e₀, Fin.succ_ne_zero]
          simp [e₀, hz0])
        exact ⟨_, pauliPiQuarterUnitary_mem_cliffordGroup _ _, k₁, _, _, by simp [e₀, hx0f],
          hgk.symm ▸ hk₁⟩
      · have hz0f : z 0 = false := by cases h : z 0 <;> simp_all
        obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), x j = true ∨ z j = true := by
          by_contra hno; push Not at hno
          exact hxz ⟨funext fun i ↦ Bool.eq_false_iff.mpr (hno i).1,
            funext fun i ↦ Bool.eq_false_iff.mpr (hno i).2⟩
        have hj0 : j ≠ 0 := fun hj0 ↦ by subst hj0; simp [hx0f, hz0f] at hj
        let qx : Fin (m + 1) → Bool := fun i ↦ decide (i = 0) || (decide (i = j) && z j)
        let qz : Fin (m + 1) → Bool := fun i ↦ decide (i = j) && !(z j)
        obtain ⟨k₁, hk₁⟩ := conj_pauliPiQuarter_of_sym qx qz k x z (by
          rw [pauliSymplectic_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hr : (∑ i ∈ Finset.univ.erase j,
              if xor (qx i && z i) (qz i && x i) then (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              by_cases hi0 : i = 0
              · subst hi0; simp [qx, qz, hij, hz0f]
              · simp [qx, qz, hij, hi0]
          have ht : (if xor (qx j && z j) (qz j && x j) then (1 : ZMod 2) else 0) = 1 := by
            rcases hzj : z j <;> rcases hxj : x j <;> simp_all [qx, qz]
          rw [ht, hr, add_zero]; decide)
        exact ⟨_, pauliPiQuarterUnitary_mem_cliffordGroup _ _, k₁, _, _, by simp [qx, hx0f],
          hgk.symm ▸ hk₁⟩
  obtain ⟨V₁, hV₁, k₁, x₁, z₁, hx₁0, hV₁g⟩ := hstep1
  let qz₂ : Fin (m + 1) → Bool := fun i ↦ xor (z₁ i) (e₀ i)
  obtain ⟨k₂, hk₂⟩ := conj_pauliPiQuarter_of_sym x₁ qz₂ k₁ x₁ z₁ (by
    rw [pauliSymplectic_def, Fin.sum_univ_succ]
    have hr : (∑ j : Fin m, if xor (x₁ j.succ && z₁ j.succ) (qz₂ j.succ && x₁ j.succ) then
        (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [qz₂, e₀, Fin.succ_ne_zero, Bool.and_comm]
    have h0 : (if xor (x₁ 0 && z₁ 0) (qz₂ 0 && x₁ 0) then (1 : ZMod 2) else 0) = 1 := by
      cases hz : z₁ 0 <;> simp [qz₂, e₀, hx₁0, hz]
    rw [h0, hr, add_zero]; decide)
  let V := pauliPiQuarterUnitary x₁ qz₂ * V₁
  have hV : V ∈ cliffordGroup (m + 1) :=
    (cliffordGroup (m + 1)).mul_mem (pauliPiQuarterUnitary_mem_cliffordGroup _ _) hV₁
  have hVg : V * g.val * V⁻¹ = pauliNUnitary k₂ (fun _ ↦ false) e₀ := by
    calc V * g.val * V⁻¹
        = pauliPiQuarterUnitary x₁ qz₂ * (V₁ * g.val * V₁⁻¹) *
            (pauliPiQuarterUnitary x₁ qz₂)⁻¹ := by
          dsimp only [V]; rw [mul_inv_rev]; group
      _ = pauliNUnitary k₂ (fun i ↦ xor (x₁ i) (x₁ i)) (fun i ↦ xor (qz₂ i) (z₁ i)) := by
            rw [hV₁g, hk₂]
      _ = pauliNUnitary k₂ (fun _ ↦ false) e₀ := by
            congr 1
            · funext i; exact Bool.xor_self _
            · funext i; rw [show qz₂ i = xor (z₁ i) (e₀ i) from rfl]
              cases z₁ i <;> cases e₀ i <;> rfl
  have hVfix : ⟨V * g.val * V⁻¹, conj_mem_pauliQubitGroup_of_mem_cliffordGroup hV g.property⟩ ∈
      pauliStabilizer (unitaryAct V ψ) := by
    have hgf : unitaryAct g.val ψ = ψ := by
        rw [unitaryAct_apply]; exact mem_pauliStabilizer_iff.mp hg
    rw [mem_pauliStabilizer_iff, ← unitaryAct_apply, ← unitaryAct_mul_apply, mul_assoc,
      inv_mul_cancel, mul_one, unitaryAct_mul_apply, hgf]
  obtain ⟨k', x', z', hk', hVg'⟩ :=
    pauliStabilizer_mem_iff_k ((isNormalizedState_unitaryAct_iff V ψ).mpr hψ) hVfix
  have hk2_eq : k₂ = k' := congrArg Prod.fst
    (@pauliNUnitary_injective (m + 1) (k₂, _, e₀) (k', x', z') (hVg.symm.trans hVg'))
  rcases hk2_eq ▸ hk' with hk0 | hk2
  · exact ⟨V, hV, by rw [hVg, hk0, pauliSiteZ_def, he₀_upd]⟩
  · refine ⟨pauliSiteX 0 * V, (cliffordGroup (m + 1)).mul_mem
        (pauliQubitGroup_le_cliffordGroup _ (pauliSiteX_mem_pauliQubitGroup 0)) hV, ?_⟩
    calc (pauliSiteX 0 * V) * g.val * (pauliSiteX 0 * V)⁻¹
        = pauliSiteX 0 * (V * g.val * V⁻¹) * (pauliSiteX 0)⁻¹ := by group
      _ = pauliSiteX 0 * pauliNUnitary 2 (fun _ ↦ false) e₀ * (pauliSiteX 0)⁻¹ := by rw [hVg, hk2]
      _ = pauliSiteZ 0 := by
          rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
          rw [Submonoid.coe_mul, Submonoid.coe_mul, pauliSiteX_def, pauliSiteZ_def, he₀_upd,
            coe_pauliNUnitary, coe_pauliNUnitary, coe_pauliNUnitary]
          have hanti : pauliNMat 0 e₀ (fun _ ↦ false) * pauliNMat 0 (fun _ ↦ false) e₀ =
              -(pauliNMat 0 (fun _ ↦ false) e₀ * pauliNMat 0 e₀ (fun _ ↦ false)) :=
            pauliNMat_zero_anticomm_of_pauliSymplectic_ne_zero (by
              rw [pauliSymplectic_def, Fin.sum_univ_succ]
              have hr : (∑ j : Fin m, if xor (e₀ j.succ && e₀ j.succ)
                  (false && false) then (1 : ZMod 2) else 0) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [e₀, Fin.succ_ne_zero]
              simp [e₀])
          rw [pauliNMat_smul_zero 2, pauliPhase_two, Matrix.mul_smul, hanti, neg_smul, smul_neg,
            neg_neg, one_smul]

private def liftQubitMat {m : ℕ} (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
  Matrix.of fun a b ↦ if a 0 = b 0 then M (fun j ↦ a j.succ) (fun j ↦ b j.succ) else 0

private lemma liftQubitMat_one {m : ℕ} :
    liftQubitMat (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  ext a b; by_cases hab : a = b
  · subst hab; simp [liftQubitMat]
  · rw [liftQubitMat, Matrix.of_apply, Matrix.one_apply_ne hab]
    split_ifs with h0
    · exact Matrix.one_apply_ne fun hs ↦ hab (funext fun i ↦ Fin.cases h0 (congrFun hs) i)
    · rfl

private lemma liftQubitMat_mul {m : ℕ} (A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    liftQubitMat A * liftQubitMat B = liftQubitMat (A * B) := by
  ext x y
  change ∑ j : Fin (m + 1) → Bool, liftQubitMat A x j * liftQubitMat B j y =
    liftQubitMat (A * B) x y
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, liftQubitMat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases hxy : x 0 = y 0
  · rw [Fintype.sum_eq_single (x 0) fun d hd ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hd]]
    simp [hxy, Matrix.mul_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hd : x 0 = d
      · have hdy : d ≠ y 0 := fun h ↦ hxy (hd.trans h)
        simp [hd, hdy]
      · simp [hd]

private lemma liftQubitMat_star {m : ℕ} (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    star (liftQubitMat A) = liftQubitMat (star A) := by
  ext a b; simp only [Matrix.star_apply, liftQubitMat, Matrix.of_apply, eq_comm]; split_ifs <;> simp

private noncomputable def liftUnitary {m : ℕ} (C : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (m + 1) → Bool) ℂ :=
  ⟨liftQubitMat C.val, by
    rw [Matrix.mem_unitaryGroup_iff, liftQubitMat_star, liftQubitMat_mul,
      Matrix.mem_unitaryGroup_iff.mp C.property, liftQubitMat_one]⟩

private lemma liftUnitary_pauliNUnitary {m : ℕ} (k : ZMod 4) (x z : Fin m → Bool) :
    liftUnitary (pauliNUnitary k x z) = pauliNUnitary k (Fin.cons false x) (Fin.cons false z) := by
  apply Subtype.ext; ext a b
  change (if a 0 = b 0 then pauliNMat k x z (fun j ↦ a j.succ) (fun j ↦ b j.succ) else 0) =
    pauliNMat k (Fin.cons false x) (Fin.cons false z) a b
  rw [pauliNMat_def, pauliNMat_def, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hab : a 0 = b 0
  · simp [hab]
  · simp [hab, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hab)]

private lemma liftUnitary_conj_mem {m : ℕ} (C : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    {P : Matrix.unitaryGroup (Fin m → Bool) ℂ} (hP : C * P * C⁻¹ ∈ pauliQubitGroup m) :
    liftUnitary C * liftUnitary P * (liftUnitary C)⁻¹ ∈ pauliQubitGroup (m + 1) := by
  obtain ⟨k, x, z, hk⟩ := mem_pauliQubitGroup_iff.mp hP
  have hconj : liftUnitary C * liftUnitary P * (liftUnitary C)⁻¹ = liftUnitary (C * P * C⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
    change liftQubitMat C.val * liftQubitMat P.val =
        liftQubitMat (C * P * C⁻¹).val * liftQubitMat C.val
    rw [liftQubitMat_mul, liftQubitMat_mul, ← Submonoid.coe_mul, ← Submonoid.coe_mul, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [hconj, hk, liftUnitary_pauliNUnitary]; exact pauliNUnitary_mem_pauliQubitGroup _ _ _

private lemma liftUnitary_mem_cliffordGroup {m : ℕ}
    {C : Matrix.unitaryGroup (Fin m → Bool) ℂ} (hC : C ∈ cliffordGroup m) :
    liftUnitary C ∈ cliffordGroup (m + 1) := by
  refine isCliffordUnitary_of_pauliSite (fun i ↦ ?_) (fun i ↦ ?_) <;>
    refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hcomm : liftUnitary C * pauliSiteX 0 = pauliSiteX 0 * liftUnitary C := by
      apply Subtype.ext; ext a b
      rw [Submonoid.coe_mul, Submonoid.coe_mul]
      change ∑ c : Fin (m + 1) → Bool, (liftQubitMat C.val) a c * (pauliSiteX 0).val c b =
        ∑ c : Fin (m + 1) → Bool, (pauliSiteX 0).val a c * (liftQubitMat C.val) c b
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)),
        ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, liftQubitMat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
        pauliSiteX_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul,
        Fin.prod_univ_succ, Function.update_self, pauliBitMat_true_false]
      have hrest : ∀ (u v : Fin m → Bool),
          (∏ k : Fin m, pauliBitMat (Function.update (fun _ ↦ false) (0 : Fin (m + 1)) true
            k.succ) false (finTwoEquiv.symm (u k)) (finTwoEquiv.symm (v k))) =
          if u = v then 1 else 0 := fun u v ↦ by
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]
          exact Finset.prod_eq_one fun k _ ↦ by simp [Fin.succ_ne_zero]
        · obtain ⟨k, hk⟩ := Function.ne_iff.mp huv
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by
            simp [Fin.succ_ne_zero, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hk)])
      simp only [hrest, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases a 0 <;> cases b 0 <;> simp [finTwoEquiv]
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]; exact pauliSiteX_mem_pauliQubitGroup 0
  · have hsite : pauliSiteX j.succ = liftUnitary (pauliSiteX j) := by
      rw [pauliSiteX_def, pauliSiteX_def, liftUnitary_pauliNUnitary]; congr 1
      · exact funext (Fin.cases (by simp [(Fin.succ_ne_zero j).symm]) (fun s ↦ by
          by_cases hs : s = j <;> simp [hs, Fin.succ_inj]))
      · exact funext (Fin.cases rfl (fun _ ↦ rfl))
    rw [hsite]; exact liftUnitary_conj_mem C (hC _ (pauliSiteX_mem_pauliQubitGroup j))
  · have hcomm : liftUnitary C * pauliSiteZ 0 = pauliSiteZ 0 * liftUnitary C := by
      apply Subtype.ext; ext a b
      rw [Submonoid.coe_mul, Submonoid.coe_mul]
      change ∑ c : Fin (m + 1) → Bool, (liftQubitMat C.val) a c * (pauliSiteZ 0).val c b =
        ∑ c : Fin (m + 1) → Bool, (pauliSiteZ 0).val a c * (liftQubitMat C.val) c b
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)),
        ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, liftQubitMat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
        pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul,
        Fin.prod_univ_succ, Function.update_self, pauliBitMat_false_true]
      have hrest : ∀ (u v : Fin m → Bool),
          (∏ k : Fin m, pauliBitMat false (Function.update (fun _ ↦ false) (0 : Fin (m + 1)) true
            k.succ) (finTwoEquiv.symm (u k)) (finTwoEquiv.symm (v k))) =
          if u = v then 1 else 0 := fun u v ↦ by
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]
          exact Finset.prod_eq_one fun k _ ↦ by simp [Fin.succ_ne_zero]
        · obtain ⟨k, hk⟩ := Function.ne_iff.mp huv
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by
            simp [Fin.succ_ne_zero, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hk)])
      simp only [hrest, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases a 0 <;> cases b 0 <;> simp [finTwoEquiv]
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]; exact pauliSiteZ_mem_pauliQubitGroup 0
  · have hsite : pauliSiteZ j.succ = liftUnitary (pauliSiteZ j) := by
      rw [pauliSiteZ_def, pauliSiteZ_def, liftUnitary_pauliNUnitary]; congr 1
      · exact funext (Fin.cases rfl (fun _ ↦ rfl))
      · exact funext (Fin.cases (by simp [(Fin.succ_ne_zero j).symm]) (fun s ↦ by
          by_cases hs : s = j <;> simp [hs, Fin.succ_inj]))
    rw [hsite]; exact liftUnitary_conj_mem C (hC _ (pauliSiteZ_mem_pauliQubitGroup j))

/-- **Gottesman–Aaronson Equivalence**: a pure $n$-qubit state $\psi \in \mathrm{QubitSpace}(n)$
is a stabilizer state (fixed by a commutative $2^n$-element Pauli subgroup) if and only if
$\psi = C|0^n\rangle$ for some Clifford unitary $C \in \mathrm{Cl}_n$. -/
theorem isStabilizerState_iff_exists_clifford {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔ ∃ C ∈ cliffordGroup n, ψ = unitaryAct C (ket (fun _ ↦ false)) := by
  refine ⟨?_, fun ⟨C, hC, hψ⟩ ↦
    hψ ▸ (isStabilizerState_ket (fun _ ↦ false)).unitaryAct_of_mem_cliffordGroup hC⟩
  induction n with
  | zero =>
    intro hψ
    have hnorm : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ.isNormalizedState
    have hsq : ‖ψ.ofLp (fun _ ↦ false)‖ ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_unique] at hn
      exact (congrArg (fun x ↦ ‖ψ.ofLp x‖ ^ 2) (Subsingleton.elim _ _)).trans hn
    have hnorm1 : ‖ψ.ofLp (fun _ ↦ false)‖ = 1 := by
      have hnonneg : 0 ≤ ‖ψ.ofLp (fun _ ↦ false)‖ := norm_nonneg _
      nlinarith
    have hu : ψ.ofLp (fun _ ↦ false) ∈ unitary ℂ := by
      have hmul : ψ.ofLp (fun _ ↦ false) * star (ψ.ofLp (fun _ ↦ false)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj]; simp [Complex.normSq_eq_norm_sq, hnorm1]
      exact Unitary.mem_iff.mpr ⟨(mul_comm (star _) _).trans hmul, hmul⟩
    refine ⟨phaseUnitary 0 ⟨ψ.ofLp (fun _ ↦ false), hu⟩, phaseUnitary_mem_cliffordGroup 0 _, ?_⟩
    rw [unitaryAct_phaseUnitary]; ext a; rw [Subsingleton.elim a (fun _ ↦ false)]; simp
  | succ m ih =>
    intro hψ
    rcases (isStabilizerState_iff_unitaryAct ψ).mp hψ with ⟨_, S, _, hcard, hfix⟩
    have : Finite ↥(pauliQubitGroup (m + 1)) := finite_pauliQubitGroup (m + 1)
    have : Finite ↥S := Subtype.finite
    have hnt : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp <| by
      rw [hcard]
      exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (Nat.succ_pos m))
    obtain ⟨⟨g, hgS⟩, hg1⟩ := exists_ne (1 : S)
    obtain ⟨U, hU, hUg⟩ := exists_clifford_conj_pauliSiteZ_zero hψ.1
      (mem_pauliStabilizer_iff.mpr (by rw [← unitaryAct_apply]; exact hfix g hgS))
      (fun h ↦ hg1 (Subtype.ext h))
    let φ := unitaryAct U ψ
    have hφ : IsStabilizerState φ := hψ.unitaryAct_of_mem_cliffordGroup hU
    let S' : Subgroup ↥(pauliQubitGroup (m + 1)) :=
      S.map (cliffordConjAut (m + 1) ⟨U, hU⟩).toMonoidHom
    have hS'_comm : ∀ a ∈ S', ∀ b ∈ S', a * b = b * a := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul]
      exact congrArg _ (congrArg Subtype.val ((hψ.1.isMulCommutative_pauliStabilizer).is_comm.comm
        ⟨a, mem_pauliStabilizer_iff.mpr (by rw [← unitaryAct_apply]; exact hfix a ha)⟩
        ⟨b, mem_pauliStabilizer_iff.mpr (by rw [← unitaryAct_apply]; exact hfix b hb)⟩))
    have hS'_card : Nat.card ↥S' = 2 ^ (m + 1) := by
      let e := S.equivMapOfInjective (cliffordConjAut (m + 1) ⟨U, hU⟩).toMonoidHom
        (cliffordConjAut (m + 1) ⟨U, hU⟩).injective
      rw [← Nat.card_congr e.toEquiv, hcard]
    have hS'_fix : ∀ q ∈ S', unitaryAct q.val φ = φ := by
      rintro _ ⟨a, ha, rfl⟩
      have hcoe : ((cliffordConjAut (m + 1) ⟨U, hU⟩).toMonoidHom a).val = U * a.val * U⁻¹ :=
        cliffordConjAut_apply_coe ⟨U, hU⟩ a
      rw [hcoe]
      change unitaryAct (U * a.val * U⁻¹) (unitaryAct U ψ) = unitaryAct U ψ
      rw [← unitaryAct_mul_apply, mul_assoc, inv_mul_cancel, mul_one, unitaryAct_mul_apply,
        hfix a ha]
    let pZ0 : ↥(pauliQubitGroup (m + 1)) := ⟨pauliSiteZ 0, pauliSiteZ_mem_pauliQubitGroup 0⟩
    have hpZ0_mem : pZ0 ∈ S' := by
      refine ⟨g, hgS, Subtype.ext ?_⟩
      change ((cliffordConjAut (m + 1) ⟨U, hU⟩) g).val = pZ0.val
      rw [cliffordConjAut_apply_coe, hUg]
    have hφ_zero : ∀ a : Fin (m + 1) → Bool, a 0 = true → φ.ofLp a = 0 := fun a ha0 ↦ by
      have ha := congrArg (fun x : QubitSpace (m + 1) ↦ x.ofLp a) (hS'_fix pZ0 hpZ0_mem)
      rw [unitaryAct_pauliSiteZ, pauliZOp_apply] at ha
      rw [ha0, bitSpin_true] at ha; push_cast at ha
      exact (mul_eq_zero.mp (by linear_combination -ha : (2 : ℂ) * φ.ofLp a = 0)).resolve_left
        two_ne_zero
    let φ' : QubitSpace m := WithLp.toLp 2 (fun b : Fin m → Bool ↦ φ.ofLp (Fin.cons false b))
    have hφ'_norm : IsNormalizedState φ' := by
      rw [isNormalizedState_iff]
      have hsq : ‖φ'‖ ^ 2 = 1 := by
        have hsplit := congrArg (· ^ 2) ((isNormalizedState_iff φ).mp hφ.1)
        rw [one_pow, EuclideanSpace.norm_sq_eq,
          ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)), Fintype.sum_prod_type,
          Fintype.sum_bool] at hsplit
        have htrue : (∑ b : Fin m → Bool, ‖φ.ofLp (Fin.cons true b)‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by rw [hφ_zero _ rfl, norm_zero, sq, zero_mul]
        rw [EuclideanSpace.norm_sq_eq]; simpa [φ', htrue] using hsplit
      nlinarith [norm_nonneg φ']
    have hS'_x0 : ∀ h : S', ((equivPauliQubitGroup (m + 1)).symm h.val).2.1 0 = false := fun h ↦ by
      set t := (equivPauliQubitGroup (m + 1)).symm h.val
      have hheq : h.val.val = pauliNUnitary t.1 t.2.1 t.2.2 :=
        congrArg Subtype.val ((equivPauliQubitGroup (m + 1)).apply_symm_apply h.val).symm
      have hc := congrArg (fun u : pauliQubitGroup (m +
          1) ↦ u.val.val) (hS'_comm h.val h.property pZ0 hpZ0_mem)
      change h.val.val.val * (pauliSiteZ 0).val = (pauliSiteZ 0).val * h.val.val.val at hc
      rw [hheq, coe_pauliNUnitary, pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_smul_zero t.1,
        Matrix.smul_mul, Matrix.mul_smul] at hc
      have hsym := (pauliNMat_zero_comm_iff _ _ _ _).mp
        (smul_right_injective (Matrix _ _ ℂ) (pauliPhase_ne_zero t.1) hc)
      rw [pauliSymplectic_def, Fin.sum_univ_succ] at hsym
      have hr : (∑ j : Fin m, if xor (t.2.1 j.succ && Function.update (fun _ ↦ false) 0 true
          j.succ) (t.2.2 j.succ && false) then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Fin.succ_ne_zero]
      rw [hr, add_zero, Function.update_self] at hsym
      cases hx : t.2.1 0
      · rfl
      · simp [hx] at hsym
    let dropHom : S' →* pauliQubitGroup m :=
      { toFun := fun h ↦
          let t := (equivPauliQubitGroup (m + 1)).symm h.val
          ⟨pauliNUnitary t.1 (fun j ↦ t.2.1 j.succ) (fun j ↦ t.2.2 j.succ),
            pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
        map_one' := by
          apply Subtype.ext
          have h1 : (equivPauliQubitGroup (m + 1)).symm (1 : pauliQubitGroup (m + 1)) =
              (0, fun _ ↦ false, fun _ ↦ false) := by
            rw [show (1 : pauliQubitGroup (m + 1)) = ⟨pauliNUnitary 0 _ _,
              pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ from
                Subtype.ext pauliNUnitary_zero_false_false.symm]
            exact equivPauliQubitGroup_symm_apply _ _ _
          simp [h1]
        map_mul' := fun h₁ h₂ ↦ by
          apply Subtype.ext
          set t₁ := (equivPauliQubitGroup (m + 1)).symm h₁.val
          set t₂ := (equivPauliQubitGroup (m + 1)).symm h₂.val
          have he₁ : h₁.val.val = pauliNUnitary t₁.1 t₁.2.1 t₁.2.2 :=
            congrArg Subtype.val ((equivPauliQubitGroup (m + 1)).apply_symm_apply h₁.val).symm
          have he₂ : h₂.val.val = pauliNUnitary t₂.1 t₂.2.1 t₂.2.2 :=
            congrArg Subtype.val ((equivPauliQubitGroup (m + 1)).apply_symm_apply h₂.val).symm
          have hprod : (h₁ * h₂).val = ⟨pauliNUnitary
              (t₁.1 + t₂.1 + ∑ i : Fin (m + 1),
                pauliMulPhase (t₁.2.1 i) (t₁.2.2 i) (t₂.2.1 i) (t₂.2.2 i))
              (fun i ↦ xor (t₁.2.1 i) (t₂.2.1 i)) (fun i ↦ xor (t₁.2.2 i) (t₂.2.2 i)),
              pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
            apply Subtype.ext; change h₁.val.val * h₂.val.val = _; rw [he₁, he₂, pauliNUnitary_mul]
          rw [hprod, equivPauliQubitGroup_symm_apply]
          change pauliNUnitary _ _ _ = pauliNUnitary _ _ _ * pauliNUnitary _ _ _
          rw [pauliNUnitary_mul, Fin.sum_univ_succ]
          have h0 : pauliMulPhase (t₁.2.1 0) (t₁.2.2 0) (t₂.2.1 0) (t₂.2.2 0) = 0 := by
            rw [hS'_x0 h₁, hS'_x0 h₂]; cases t₁.2.2 0 <;> cases t₂.2.2 0 <;> rfl
          rw [h0, zero_add] }
    have hpZ0_ker : (⟨pZ0, hpZ0_mem⟩ : S') ∈ dropHom.ker := by
      apply Subtype.ext
      have hp : (equivPauliQubitGroup (m + 1)).symm pZ0 =
          (0, fun _ ↦ false, Function.update (fun _ ↦ false) 0 true) := by
        have hp' : pZ0 = ⟨pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) 0 true),
            pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := Subtype.ext (pauliSiteZ_def 0)
        rw [hp']
        exact equivPauliQubitGroup_symm_apply _ _ _
      simp [dropHom, hp, Fin.succ_ne_zero]
    let fker : dropHom.ker → Bool := fun h ↦ ((equivPauliQubitGroup (m + 1)).symm h.val.val).2.2 0
    have hker_bij : Function.Bijective fker := by
      refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
      · have ha' := @pauliNUnitary_injective m (_, _, _) (0, fun _ ↦ false, fun _ ↦ false)
          (congrArg Subtype.val a.property |>.trans pauliNUnitary_zero_false_false.symm)
        have hb' := @pauliNUnitary_injective m (_, _, _) (0, fun _ ↦ false, fun _ ↦ false)
          (congrArg Subtype.val b.property |>.trans pauliNUnitary_zero_false_false.symm)
        apply Subtype.ext; apply Subtype.ext
        rw [← (equivPauliQubitGroup (m + 1)).apply_symm_apply a.val.val,
          ← (equivPauliQubitGroup (m + 1)).apply_symm_apply b.val.val]
        congr 1; ext1
        · exact (Prod.ext_iff.mp ha').1.trans (Prod.ext_iff.mp hb').1.symm
        · ext1
          · funext i; refine Fin.cases ((hS'_x0 a.val).trans (hS'_x0 b.val).symm) (fun j ↦ ?_) i
            exact (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp ha').2).1 j).trans
              (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hb').2).1 j).symm
          · funext i; refine Fin.cases hab (fun j ↦ ?_) i
            exact (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp ha').2).2 j).trans
              (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hb').2).2 j).symm
      · cases b
        · refine ⟨1, ?_⟩
          have h1 : (equivPauliQubitGroup (m + 1)).symm (1 : pauliQubitGroup (m + 1)) =
              (0, fun _ ↦ false, fun _ ↦ false) := by
            rw [show (1 : pauliQubitGroup (m + 1)) = ⟨pauliNUnitary 0 _ _,
              pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ from
                Subtype.ext pauliNUnitary_zero_false_false.symm]
            exact equivPauliQubitGroup_symm_apply _ _ _
          simp [fker, h1]
        · refine ⟨⟨⟨pZ0, hpZ0_mem⟩, hpZ0_ker⟩, ?_⟩
          have hp : (equivPauliQubitGroup (m + 1)).symm pZ0 =
              (0, fun _ ↦ false, Function.update (fun _ ↦ false) 0 true) := by
            have hp' : pZ0 = ⟨pauliNUnitary 0 (fun _ ↦ false)
                (Function.update (fun _ ↦ false) 0 true),
                pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := Subtype.ext (pauliSiteZ_def 0)
            rw [hp']
            exact equivPauliQubitGroup_symm_apply _ _ _
          simp [fker, hp]
    have hker_card : Nat.card dropHom.ker = 2 := by
      rw [Nat.card_congr (Equiv.ofBijective fker hker_bij), Nat.card_eq_fintype_card,
        Fintype.card_bool]
    have hcard_prod := Subgroup.card_mul_index dropHom.ker
    rw [hker_card, hS'_card] at hcard_prod
    change 2 * Nat.card (S' ⧸ dropHom.ker) = 2 ^ (m + 1) at hcard_prod
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange dropHom).toEquiv,
      pow_succ', Nat.mul_left_cancel_iff (by omega : 0 < 2)] at hcard_prod
    have hφ'_stab : IsStabilizerState φ' := by
      rw [isStabilizerState_iff_unitaryAct]
      refine ⟨hφ'_norm, dropHom.range, ?_, hcard_prod, ?_⟩
      · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        have hab : a * b = b * a := Subtype.ext (hS'_comm a.val a.property b.val b.property)
        rw [← map_mul, ← map_mul, hab]
      · rintro _ ⟨h, rfl⟩; ext b
        set t := (equivPauliQubitGroup (m + 1)).symm h.val
        have heh : h.val.val = pauliNUnitary t.1 t.2.1 t.2.2 :=
          congrArg Subtype.val ((equivPauliQubitGroup (m + 1)).apply_symm_apply h.val).symm
        have hfb := congrArg (fun x : QubitSpace (m + 1) ↦ x.ofLp (Fin.cons false b))
          (hS'_fix h.val h.property)
        rw [unitaryAct_apply, heh, coe_pauliNUnitary] at hfb
        rw [unitaryAct_apply]
        change (pauliNMat t.1 t.2.1 t.2.2 *ᵥ φ.ofLp) (Fin.cons false b) =
            φ.ofLp (Fin.cons false b) at hfb
        change (pauliNMat t.1 (fun j ↦ t.2.1 j.succ) (fun j ↦ t.2.2 j.succ) *ᵥ φ'.ofLp) b =
            φ'.ofLp b
        rw [← hfb, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool))]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue : (∑ a' : Fin m → Bool,
            pauliNMat t.1 t.2.1 t.2.2 (Fin.cons false b)
              (Fin.consEquiv (fun _ ↦ Bool) (true, a')) *
              φ.ofLp (Fin.consEquiv (fun _ ↦ Bool) (true, a'))) = 0 :=
          Finset.sum_eq_zero fun a' _ ↦ by
            simp only [Fin.consEquiv_apply]; rw [hφ_zero _ rfl, mul_zero]
        rw [htrue, zero_add]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        simp only [Fin.consEquiv_apply, pauliNMat_def, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        have hx0 : t.2.1 0 = false := hS'_x0 h
        have h0 : pauliBitMat (t.2.1 0) (t.2.2 0) (finTwoEquiv.symm false)
            (finTwoEquiv.symm false) = 1 := by
          rw [hx0]; cases t.2.2 0 <;> simp [finTwoEquiv]
        simp [h0, φ']
    obtain ⟨C', hC', hφ'⟩ := ih φ' hφ'_stab
    refine ⟨U⁻¹ * liftUnitary C',
      (cliffordGroup (m + 1)).mul_mem ((cliffordGroup (m + 1)).inv_mem hU)
        (liftUnitary_mem_cliffordGroup hC'), ?_⟩
    have hlift : unitaryAct (liftUnitary C') (ket (fun _ : Fin (m + 1) ↦ false)) = φ := by
      ext a; rw [unitaryAct_apply]
      change ((liftUnitary C').val *ᵥ (ket (fun _ ↦ false)).ofLp) a = φ.ofLp a
      simp only [Matrix.mulVec, dotProduct, liftUnitary, liftQubitMat, Matrix.of_apply, ket_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases ha0 : a 0
      · have hket := congrArg (fun v : QubitSpace m ↦ v.ofLp (fun j ↦ a j.succ)) hφ'.symm
        rw [unitaryAct_apply] at hket
        change (C'.val *ᵥ (ket (fun _ ↦ false)).ofLp) (fun j ↦ a j.succ) =
          φ.ofLp (Fin.cons false (fun j ↦ a j.succ)) at hket
        simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hket
        have hcons : Fin.cons false (fun j : Fin m ↦ a j.succ) = a :=
          funext (Fin.cases ha0.symm fun _ ↦ rfl)
        simpa [hcons] using hket
      · simp [hφ_zero a ha0]
    rw [unitaryAct_mul_apply, hlift, unitaryAct_inv_apply_unitaryAct]

private lemma natCard_pauliStabilizer_ket_false (n : ℕ) :
    Nat.card (pauliStabilizer (ket (fun _ : Fin n ↦ false))) = 2 ^ n := by
  let f : (Fin n → Bool) → pauliStabilizer (ket (fun _ : Fin n ↦ false)) := fun z ↦
    ⟨⟨pauliNUnitary 0 (fun _ ↦ false) z, pauliNUnitary_mem_pauliQubitGroup _ _ _⟩, by
      rw [mem_pauliStabilizer_iff]; ext a
      rw [show (pauliNUnitary 0 (fun _ ↦ false) z :
        Matrix.unitaryGroup (Fin n → Bool) ℂ).val = pauliNMat 0 (fun _ ↦ false) z from rfl,
        toEuclideanLin_pauliNMat_apply]
      simp only [pauliPhase_zero, Bool.false_eq_true, false_and, ↓reduceIte, one_mul,
        Bool.xor_false, ket_apply]
      by_cases ha : a = fun _ ↦ false
      · simp [ha]
      · simp [ha]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun z₁ z₂ h ↦ congrArg (fun p ↦ p.2.2) (@pauliNUnitary_injective n (0, _, z₁)
        (0, _, z₂) (congrArg (fun q : pauliStabilizer _ ↦ q.val.val) h)), fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨k, x, z, hk, hgk⟩ :=
      pauliStabilizer_mem_iff_k (isNormalizedState_ket (fun _ ↦ false)) hg
    have h0 := congrArg (fun v : QubitSpace n ↦ v.ofLp (fun _ ↦ false))
      (mem_pauliStabilizer_iff.mp hg)
    rw [show (g.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z from
      congrArg Subtype.val hgk, toEuclideanLin_pauliNMat_apply] at h0
    simp only [ket_apply, ↓reduceIte] at h0
    have hx : x = fun _ ↦ false := by
      by_contra hne
      have hzero : (if (fun i ↦ xor false (x i)) = fun _ : Fin n ↦ false then (1 : ℂ) else 0) =
          0 := ite_eq_right_iff.mpr fun h ↦ absurd (by funext i; simpa using congrFun h i) hne
      rw [hzero, mul_zero] at h0
      exact zero_ne_one h0
    subst hx
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false, mul_one] at h0
    rcases hk with rfl | rfl
    · exact ⟨z, Subtype.ext (Subtype.ext hgk.symm)⟩
    · rw [pauliPhase_two] at h0; norm_num at h0
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Every stabilizer state has a Pauli stabilizer subgroup of cardinality $2^n$. -/
theorem IsStabilizerState.natCard_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : Nat.card (pauliStabilizer ψ) = 2 ^ n := by
  obtain ⟨C, hC, rfl⟩ := (isStabilizerState_iff_exists_clifford ψ).mp hψ
  let φ := cliffordConjAut n ⟨C, hC⟩
  let e : pauliStabilizer (unitaryAct C (ket (fun _ ↦ false))) ≃
      pauliStabilizer (ket (fun _ ↦ false)) :=
    { toFun := fun g ↦ ⟨φ.symm g.val, by
        rw [mem_pauliStabilizer_iff, ← unitaryAct_apply]
        have hg : unitaryAct g.val.val (unitaryAct C (ket (fun _ ↦ false))) =
            unitaryAct C (ket (fun _ ↦ false)) := by
          rw [unitaryAct_apply]; exact mem_pauliStabilizer_iff.mp g.property
        have hcoe : (φ.symm g.val).val = C⁻¹ * g.val.val * C :=
            cliffordConjAut_symm_apply_coe ⟨C, hC⟩ g.val
        rw [hcoe, unitaryAct_mul_apply, unitaryAct_mul_apply, hg, unitaryAct_inv_apply_unitaryAct]⟩
      invFun := fun g ↦ ⟨φ g.val, by
        rw [mem_pauliStabilizer_iff, ← unitaryAct_apply]
        have hg : unitaryAct g.val.val (ket (fun _ ↦ false)) = ket (fun _ ↦ false) := by
          rw [unitaryAct_apply]; exact mem_pauliStabilizer_iff.mp g.property
        have hcoe : (φ g.val).val = C * g.val.val * C⁻¹ := cliffordConjAut_apply_coe ⟨C, hC⟩ g.val
        rw [hcoe, ← unitaryAct_mul_apply, mul_assoc, inv_mul_cancel, mul_one,
          unitaryAct_mul_apply, hg]⟩
      left_inv := fun g ↦ Subtype.ext (φ.apply_symm_apply g.val)
      right_inv := fun g ↦ Subtype.ext (φ.symm_apply_apply g.val) }
  rw [Nat.card_congr e, natCard_pauliStabilizer_ket_false]

end CliffordInvariance

section WStateTwoAndNonStabilizer

/-- The parity operator $-Z^{\otimes n}$ stabilizes `wState n` for every $n \in \mathbb{N}$. -/
theorem negAllZPauli_mem_pauliStabilizer_wState (n : ℕ) :
    ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩ ∈
      pauliStabilizer (wState n) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true) :
      Matrix.unitaryGroup (Fin n →
          Bool) ℂ).val = pauliNMat 2 (fun _ ↦ false) (fun _ ↦ true) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_two, Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false]
  by_cases ha : ∃ k : Fin n, a = oneHotBitstring k
  · obtain ⟨k, rfl⟩ := ha
    have hprod : (∏ i : Fin n, (bitSpin (oneHotBitstring k i) : ℂ)) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (∏ i ∈ Finset.univ.erase k, (bitSpin (oneHotBitstring k i) : ℂ)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest]; simp
    rw [hprod]; ring
  · push Not at ha; rw [wState_apply_of_ne_oneHotBitstring ha, mul_zero]

private def mkTwoBits (b₀ b₁ : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then b₀ else b₁

private lemma fin_two_bool_eq_mk (a : Fin 2 → Bool) : a = mkTwoBits (a 0) (a 1) := by
  ext i; fin_cases i <;> rfl

/-- The two-qubit Pauli operator $+X_0 X_1$ stabilizes `wState 2`. -/
theorem pauliXX_mem_pauliStabilizer_wState_two :
    ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup 0 (fun _ ↦ true) (fun _ ↦ false)⟩ ∈
      pauliStabilizer (wState 2) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false) :
      Matrix.unitaryGroup (Fin 2 →
          Bool) ℂ).val = pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_zero, Bool.false_eq_true, and_false, ↓reduceIte, mul_one, one_mul,
    Bool.xor_true]
  rw [fin_two_bool_eq_mk a, wState_apply, wState_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases ha0 : a 0 <;> rcases ha1 : a 1 <;>
    simp [mkTwoBits, oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

/-- The two-qubit Pauli operator $+Y_0 Y_1$ stabilizes `wState 2`. -/
theorem pauliYY_mem_pauliStabilizer_wState_two :
    ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 0 (fun _ ↦ true) (fun _ ↦ true)⟩ ∈
      pauliStabilizer (wState 2) := by
  rw [mem_pauliStabilizer_iff]; ext a
  rw [show (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ true) :
      Matrix.unitaryGroup (Fin 2 →
          Bool) ℂ).val = pauliNMat 0 (fun _ ↦ true) (fun _ ↦ true) from rfl,
    toEuclideanLin_pauliNMat_apply]
  simp only [pauliPhase_zero, ↓reduceIte, one_mul, Bool.xor_true, Fin.prod_univ_two, Fin.isValue]
  rw [fin_two_bool_eq_mk a, wState_apply, wState_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases ha0 : a 0 <;> rcases ha1 : a 1 <;>
    simp [mkTwoBits, oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ a : Fin 2 → Bool, f a) = f (mkTwoBits false false) + f (mkTwoBits false true) +
      f (mkTwoBits true false) + f (mkTwoBits true true) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun a ↦ (a 0, a 1), invFun := fun p ↦ mkTwoBits p.1 p.2
      left_inv := fun a ↦ (fin_two_bool_eq_mk a).symm, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f (mkTwoBits p.1 p.2))
    (fun a ↦ congrArg f (fin_two_bool_eq_mk a)),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  abel

private lemma matrix_fin_two_bool_ext {A B : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ}
    (h : ∀ a₀ a₁ b₀ b₁ : Bool,
      A (mkTwoBits a₀ a₁) (mkTwoBits b₀ b₁) = B (mkTwoBits a₀ a₁) (mkTwoBits b₀ b₁)) : A = B := by
  ext a b; rw [fin_two_bool_eq_mk a, fin_two_bool_eq_mk b]; exact h (a 0) (a 1) (b 0) (b 1)

private def wTwoSignMat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun r c ↦ if xor (r 0) (r 1) = !(c 1) then if r 0 && c 0 then -1 else 1 else 0

/-- At $n = 2$, the state $W_2 = \frac{1}{\sqrt{2}}(|10\rangle + |01\rangle)$ is
Clifford-preparable from $|00\rangle$ via $\mathrm{CNOT}_{0,1}(H_0 \otimes X_1)$. -/
theorem isCliffordPreparable_wState_two : IsCliffordPreparable (wState 2) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_mul : star s * s * 2 = 1 := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    rw [show star s = s by simp [s]]
    calc s * s * 2 = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ * 2 := by simp [s]
      _ = 1 := by rw [hsq, inv_mul_cancel₀ two_ne_zero]
  have hsign_unit : wTwoSignMat * wTwoSignMatᴴ = (2 : ℂ) • 1 := by
    apply matrix_fin_two_bool_ext; intro a₀ a₁ b₀ b₁
    cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
      simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, funext_iff,
        Fin.forall_fin_two] <;> norm_num
  have hmemU : s • wTwoSignMat ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (s • wTwoSignMat) * (s • wTwoSignMat)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsign_unit,
      smul_smul, hs_mul, one_smul]
  let U₀ : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := ⟨s • wTwoSignMat, hmemU⟩
  have hcliff : IsCliffordUnitary U₀ := by
    have hconj_eq : ∀ (P Q : Matrix.unitaryGroup (Fin 2 → Bool) ℂ),
        wTwoSignMat * P.val = Q.val * wTwoSignMat → U₀ * P * U₀⁻¹ = Q := fun P Q hPQ ↦ by
      rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
      change (s • wTwoSignMat) * P.val = Q.val * (s • wTwoSignMat)
      rw [Matrix.smul_mul, Matrix.mul_smul, hPQ]
    refine isCliffordUnitary_of_pauliSite (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i
      · rw [hconj_eq _ (pauliSiteZ 0) (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
          simp_rw [pauliSiteX_def, pauliSiteZ_def, coe_pauliNUnitary]
          cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
            simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
              Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliSiteZ_mem_pauliQubitGroup 0
      · rw [hconj_eq _ (pauliSiteX 1) (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
          simp_rw [pauliSiteX_def, coe_pauliNUnitary]
          cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
            simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
              Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliSiteX_mem_pauliQubitGroup 1
    · fin_cases i
      · rw [hconj_eq _ (pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false))
          (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
            simp_rw [pauliSiteZ_def, coe_pauliNUnitary]
            cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
              simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
                Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliNUnitary_mem_pauliQubitGroup _ _ _
      · rw [hconj_eq _ (pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true))
          (matrix_fin_two_bool_ext fun a₀ a₁ b₀ b₁ ↦ by
            simp_rw [pauliSiteZ_def, coe_pauliNUnitary]
            cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
              simp [Matrix.mul_apply, sum_fin_two_bool, wTwoSignMat, mkTwoBits, pauliNMat_def,
                Fin.prod_univ_two, pauliBitMat_apply_finTwoEquiv_symm])]
        exact pauliNUnitary_mem_pauliQubitGroup _ _ _
  refine ⟨1, ⟨U₀, hcliff⟩, ?_⟩
  ext a; rw [fin_two_bool_eq_mk a]
  change (wState 2).ofLp (mkTwoBits (a 0) (a 1)) =
    (1 : ℂ) * ((s • wTwoSignMat) *ᵥ (ket (fun _ : Fin 2 ↦ false)).ofLp) (mkTwoBits (a 0) (a 1))
  rw [wState_apply, Fin.sum_univ_two]
  rcases a 0 <;> rcases a 1 <;>
    simp [Matrix.mulVec, dotProduct, sum_fin_two_bool, wTwoSignMat, mkTwoBits, s,
      oneHotBitstring_def, funext_iff, Fin.forall_fin_two]

/-- At $n = 2$, the two-qubit state `wState 2` is a stabilizer state. -/
theorem isStabilizerState_wState_two : IsStabilizerState (wState 2) :=
  isCliffordPreparable_wState_two.isStabilizerState

/-- For every $n \ge 3$, the Pauli stabilizer of `wState n` consists solely of $+I$ and
$-Z^{\otimes n}$. -/
theorem mem_pauliStabilizer_wState_iff {n : ℕ} (hn : 3 ≤ n) (g : pauliQubitGroup n) :
    g ∈ pauliStabilizer (wState n) ↔
      g = 1 ∨ g = ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
        pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩ := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨k, x, z, hkxz⟩ := mem_pauliQubitGroup_iff.mp g.property
    rw [mem_pauliStabilizer_iff] at hg
    have hact : ∀ a : Fin n → Bool,
        pauliPhase k *
          (∏ i : Fin n,
            (if x i ∧ z i then -Complex.I else 1) * (if z i then (bitSpin (a i) : ℂ) else 1)) *
          (wState n).ofLp (fun i ↦ xor (a i) (x i)) = (wState n).ofLp a := fun a ↦ by
      have ha := congrArg (fun ψ : QubitSpace n ↦ ψ.ofLp a) hg
      rwa [show g.val.val = pauliNMat k x z from congrArg Subtype.val hkxz,
        toEuclideanLin_pauliNMat_apply] at ha
    have hcoef_ne : ∀ a : Fin n → Bool, pauliPhase k *
        (∏ i : Fin n, (if x i ∧ z i then -Complex.I else 1) *
          (if z i then (bitSpin (a i) : ℂ) else 1)) ≠ 0 := fun a ↦
      mul_ne_zero (pauliPhase_ne_zero k) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero])
          (by by_cases hzi : z i <;> simp [hzi, bitSpin_ne_zero]))
    have hamp_ne : (((Real.sqrt n : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne')
    have hsupp : ∀ a : Fin n → Bool,
        (∃ j : Fin n, (fun i ↦ xor (a i) (x i)) = oneHotBitstring j) ↔
          (∃ j : Fin n, a = oneHotBitstring j) := fun a ↦ by
      have hiff : (wState n).ofLp (fun i ↦ xor (a i) (x i)) ≠ 0 ↔ (wState n).ofLp a ≠ 0 :=
        ⟨fun hne h0 ↦ mul_ne_zero (hcoef_ne a) hne (by rw [hact a, h0]),
         fun hne h0 ↦ hne (by rw [← hact a, h0, mul_zero])⟩
      have hchar : ∀ b : Fin n → Bool, (wState n).ofLp b ≠ 0 ↔ ∃ j : Fin n, b = oneHotBitstring j :=
        fun b ↦ ⟨fun hne ↦ by
          by_contra hno; push Not at hno; exact hne (wState_apply_of_ne_oneHotBitstring hno),
          fun ⟨j, hj⟩ ↦ hj ▸ (wState_apply_oneHotBitstring j).symm ▸ hamp_ne⟩
      rwa [hchar, hchar] at hiff
    have hx : x = fun _ ↦ false := by
      funext i₀; by_contra hxi₀
      have hxi₀_true : x i₀ = true := by cases hx0 : x i₀ <;> simp_all
      have hx_not_oh : ¬ ∃ j : Fin n, x = oneHotBitstring j := by
        simpa using (hsupp (fun _ ↦ false)).not.mpr fun ⟨j, hj⟩ ↦ by simpa using congrFun hj j
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (show x ≠ oneHotBitstring i₀ from fun h ↦
        hx_not_oh ⟨i₀, h⟩)
      have hi₁_ne_i₀ : i₁ ≠ i₀ := fun h ↦ hi₁ (by subst h; simp [hxi₀_true])
      have hxi₁_true : x i₁ = true := by
        simp only [oneHotBitstring_apply, hi₁_ne_i₀, decide_false] at hi₁
        cases hx1 : x i₁ <;> simp_all
      obtain ⟨k₁, hk₁⟩ := (hsupp (oneHotBitstring i₀)).mpr ⟨i₀, rfl⟩
      have hk₁_eq : i₁ = k₁ := by
        have hval := congrFun hk₁ i₁
        simp only [oneHotBitstring_apply, hi₁_ne_i₀, decide_false, hxi₁_true,
          Bool.false_xor] at hval
        exact of_decide_eq_true hval.symm
      rw [← hk₁_eq] at hk₁
      have hcard_erase : 0 < ((Finset.univ.erase i₀).erase i₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne_i₀, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hcard_erase
      have hi₂_ne_i₁ : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
      have hi₂_ne_i₀ : i₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1
      have hxi₂_false : x i₂ = false := by simpa [hi₂_ne_i₀, hi₂_ne_i₁] using congrFun hk₁ i₂
      obtain ⟨k₂, hk₂⟩ := (hsupp (oneHotBitstring i₂)).mpr ⟨i₂, rfl⟩
      have hi₀_eq_k₂ : i₀ = k₂ := of_decide_eq_true (by
        simpa [hi₂_ne_i₀.symm, hxi₀_true] using (congrFun hk₂ i₀).symm)
      have hi₁_eq_k₂ : i₁ = k₂ := of_decide_eq_true (by
        simpa [hi₂_ne_i₁.symm, hxi₁_true] using (congrFun hk₂ i₁).symm)
      exact hi₁_ne_i₀ (hi₁_eq_k₂.trans hi₀_eq_k₂.symm)
    subst hx
    have hspin_eq : ∀ j : Fin n, pauliPhase k * (bitSpin (z j) : ℂ) = 1 := fun j ↦ by
      have hj := hact (oneHotBitstring j)
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_mul, Bool.xor_false,
        wState_apply_oneHotBitstring] at hj
      have hprod : (∏ i : Fin n,
          if z i then (bitSpin (oneHotBitstring j i) : ℂ) else 1) = (bitSpin (z j) : ℂ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : (∏ i ∈ Finset.univ.erase j,
            if z i then (bitSpin (oneHotBitstring j i) : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest, mul_one]; cases z j <;> simp
      rw [hprod] at hj
      exact mul_right_cancel₀ hamp_ne (hj.trans (one_mul _).symm)
    let j₀ : Fin n := ⟨0, by omega⟩
    rcases hzj₀ : z j₀ with _ | _
    · left
      have hk0 : k = 0 := pauliPhase_injective (by simpa [hzj₀, pauliPhase_zero] using hspin_eq j₀)
      have hz0 : z = fun _ ↦ false := funext fun j ↦ by
        have h := hspin_eq j; rw [hk0, pauliPhase_zero, one_mul] at h
        cases hzj : z j <;> simp [hzj] at h ⊢; norm_num at h
      subst hk0 hz0; exact Subtype.ext (hkxz.trans pauliNUnitary_zero_false_false)
    · right
      have hk2 : k = 2 := pauliPhase_injective (by
        have h := hspin_eq j₀; rw [hzj₀, bitSpin_true] at h; push_cast at h
        have h' : pauliPhase k = -1 := by linear_combination -h
        rwa [pauliPhase_two])
      have hz1 : z = fun _ ↦ true := funext fun j ↦ by
        have h := hspin_eq j; rw [hk2, pauliPhase_two] at h
        cases hzj : z j <;> simp [hzj] at h ⊢; norm_num at h
      subst hk2 hz1; exact Subtype.ext hkxz
  · rintro (rfl | rfl)
    · exact (pauliStabilizer (wState n)).one_mem
    · exact negAllZPauli_mem_pauliStabilizer_wState n

/-- For every $n \ge 3$, the Pauli stabilizer subgroup of `wState n` has cardinality $2$. -/
theorem natCard_pauliStabilizer_wState {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (pauliStabilizer (wState n)) = 2 := by
  let g₁ : pauliQubitGroup n :=
    ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true),
      pauliNUnitary_mem_pauliQubitGroup 2 (fun _ ↦ false) (fun _ ↦ true)⟩
  have hne : (1 : pauliQubitGroup n) ≠ g₁ := fun h ↦ by
    have hval : pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) =
        pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ true) :=
      pauliNUnitary_zero_false_false.trans (congrArg Subtype.val h)
    have hk0 : (0 : ZMod 4) = 2 := congrArg Prod.fst
      (@pauliNUnitary_injective n (0, fun _ ↦ false, fun _ ↦ false)
        (2, fun _ ↦ false, fun _ ↦ true) hval)
    exact absurd hk0 (by decide)
  let e : Bool ≃ pauliStabilizer (wState n) := Equiv.ofBijective
    (fun b ↦ if b then ⟨g₁, negAllZPauli_mem_pauliStabilizer_wState n⟩
      else ⟨1, (pauliStabilizer (wState n)).one_mem⟩)
    ⟨fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (congrArg Subtype.val hb) hne
      · exact absurd (congrArg Subtype.val hb).symm hne
      · rfl,
     fun ⟨g, hg⟩ ↦ by
      rcases (mem_pauliStabilizer_wState_iff hn g).mp hg with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For every $n \ge 3$, the $n$-qubit $W_n$ state is *not* a stabilizer state. -/
theorem not_isStabilizerState_wState {n : ℕ} (hn : 3 ≤ n) : ¬ IsStabilizerState (wState n) := by
  intro hstab
  have hle := two_pow_le_natCard_pauliStabilizer_of_isStabilizerState hstab
  rw [natCard_pauliStabilizer_wState hn] at hle
  have hpow : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

/-- For every $n \ge 3$, the $n$-qubit $W_n$ state is *not* Clifford-preparable. -/
theorem not_isCliffordPreparable_wState {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCliffordPreparable (wState n) :=
  fun h ↦ not_isStabilizerState_wState hn h.isStabilizerState

end WStateTwoAndNonStabilizer

end QuantumInformation
