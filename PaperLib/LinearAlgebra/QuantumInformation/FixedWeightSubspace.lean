module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Data.Finset.Powerset

/-!
# Fixed-Hamming-Weight Qubit Subspaces, One-Hot Bases, and Dicke States

This module formalizes fixed-Hamming-weight qubit subspaces, one-hot basis kets, uniform one-hot
$W$-states, and Dicke states on `QubitSpace n` (`EuclideanSpace ℂ (Fin n → Bool)`):
1. Bitstring Hamming weight (`qubitBitWeight`), boundedness (`qubitBitWeight_le`), preservation
   under unequal two-bit flips (`qubitBitWeight_bitFlip_of_ne`), and binomial cardinality
   (`card_qubitBitWeight_eq`).
2. Fixed-Hamming-weight subspaces (`fixedWeightSubspace`), coordinate vanishing characterization
   (`mem_fixedWeightSubspace_iff`), computational basis expansion and membership
   (`eq_sum_ket_of_mem_fixedWeightSubspace`, `ket_mem_fixedWeightSubspace_iff`), and orthogonality
   across distinct Hamming weights (`inner_eq_zero_of_mem_fixedWeightSubspace_of_ne`).
3. One-hot bitstrings (`oneHotBits`), one-hot basis kets (`qubitOneHotKet`), orthonormality and
   normalization API, and the canonical $\mathbb{C}$-linear isometric equivalence
   `oneHotSubspaceEquiv` between `fixedWeightSubspace n 1` and `EuclideanSpace ℂ (Fin n)`.
4. Uniform one-hot $W$-states (`uniformOneHotState`) and general Dicke states (`qubitDickeState`),
   with subspace membership, inner products, unit-norm proofs, and a concrete $4$-qubit weight-$2$
   Dicke witness (`witness_qubitDickeState_fin_four_two`).

## Main declarations

- `QuantumInformation.qubitBitWeight`, `QuantumInformation.qubitBitWeight_le`,
  `QuantumInformation.qubitBitWeight_bitFlip_of_ne`, `QuantumInformation.card_qubitBitWeight_eq`:
  Hamming weight of $n$-bit strings and binomial enumeration.
- `QuantumInformation.fixedWeightSubspace`, `QuantumInformation.mem_fixedWeightSubspace_iff`,
  `QuantumInformation.eq_sum_ket_of_mem_fixedWeightSubspace`,
  `QuantumInformation.ket_mem_fixedWeightSubspace_iff`,
  `QuantumInformation.inner_eq_zero_of_mem_fixedWeightSubspace_of_ne`:
  fixed-Hamming-weight subspaces of `QubitSpace n`.
- `QuantumInformation.oneHotBits`, `QuantumInformation.qubitOneHotKet`,
  `QuantumInformation.orthonormal_qubitOneHotKet`,
  `QuantumInformation.eq_sum_qubitOneHotKet_of_mem`, `QuantumInformation.oneHotSubspaceEquiv`:
  one-hot basis states and isometric equivalence `fixedWeightSubspace n 1 ≃ₗᵢ[ℂ] ℂ^n`.
- `QuantumInformation.uniformOneHotState`,
  `QuantumInformation.isNormalizedState_uniformOneHotState`, `QuantumInformation.qubitDickeState`,
  `QuantumInformation.isNormalizedState_qubitDickeState`,
  `QuantumInformation.uniformOneHotState_eq_qubitDickeState`,
  `QuantumInformation.witness_qubitDickeState_fin_four_two`:
  uniform one-hot $W$-states, Dicke states, and concrete $4$-qubit Dicke state witness.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section HammingWeight

/-- The Hamming weight of an $n$-bit string $x : \mathrm{Fin}\,n \to \mathrm{Bool}$, defined as
the number of coordinates $i$ with $x_i = \mathrm{true}$. -/
def qubitBitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Definitional expansion of `qubitBitWeight`. -/
lemma qubitBitWeight_def {n : ℕ} (x : Fin n → Bool) :
    qubitBitWeight x = (Finset.univ.filter fun i ↦ x i = true).card := by
  rfl

/-- The Hamming weight of an $n$-bit string is at most $n$. -/
lemma qubitBitWeight_le {n : ℕ} (x : Fin n → Bool) : qubitBitWeight x ≤ n := by
  simpa [qubitBitWeight_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i ↦ x i = true)

/-- The all-`false` bitstring has Hamming weight $0$. -/
@[simp]
lemma qubitBitWeight_const_false (n : ℕ) : qubitBitWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [qubitBitWeight_def]

/-- The all-`true` bitstring has Hamming weight $n$. -/
@[simp]
lemma qubitBitWeight_const_true (n : ℕ) : qubitBitWeight (fun _ : Fin n ↦ true) = n := by
  simp [qubitBitWeight_def]

private lemma qubitBitWeight_bitFlip_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hi : x i = false) : qubitBitWeight (bitFlip i x) = qubitBitWeight x + 1 := by
  have hins :
      (Finset.univ.filter fun j : Fin n ↦ bitFlip i x j = true) =
        insert i (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [bitFlip_ne x hj, hj]
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ x j = true) := by simp [hi]
  rw [qubitBitWeight_def, hins, Finset.card_insert_of_notMem hnot, qubitBitWeight_def]

private lemma qubitBitWeight_bitFlip_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hi : x i = true) : qubitBitWeight (bitFlip i x) + 1 = qubitBitWeight x := by
  have hins :
      insert i (Finset.univ.filter fun j : Fin n ↦ bitFlip i x j = true) =
        Finset.univ.filter (fun j : Fin n ↦ x j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [bitFlip_ne x hj, hj]
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ bitFlip i x j = true) := by simp [hi]
  rw [qubitBitWeight_def, ← Finset.card_insert_of_notMem hnot, hins, qubitBitWeight_def]

/-- Flipping two coordinates $u, v$ carrying unequal bits ($x_u \ne x_v$) preserves the Hamming
weight of $x$. -/
lemma qubitBitWeight_bitFlip_of_ne {n : ℕ} {x : Fin n → Bool} {u v : Fin n} (huv : x u ≠ x v) :
    qubitBitWeight (bitFlip u (bitFlip v x)) = qubitBitWeight x := by
  have hne : u ≠ v := fun h ↦ huv (h ▸ rfl)
  cases hv : x v <;> cases hu : x u
  · exact absurd (hu.trans hv.symm) huv
  · have h1 := qubitBitWeight_bitFlip_of_false hv
    have hu' : bitFlip v x u = true := by rw [bitFlip_ne x hne, hu]
    have h2 := qubitBitWeight_bitFlip_of_true hu'
    omega
  · have h1 := qubitBitWeight_bitFlip_of_true hv
    have hu' : bitFlip v x u = false := by rw [bitFlip_ne x hne, hu]
    have h2 := qubitBitWeight_bitFlip_of_false hu'
    omega
  · exact absurd (hu.trans hv.symm) huv

/-- The number of $n$-bit strings of Hamming weight $k$ equals $\binom{n}{k}$. -/
theorem card_qubitBitWeight_eq (n k : ℕ) :
    Fintype.card {x : Fin n → Bool // qubitBitWeight x = k} = Nat.choose n k := by
  let e : {x : Fin n → Bool // qubitBitWeight x = k} ≃
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    { toFun := fun x ↦ ⟨Finset.univ.filter fun i ↦ x.val i = true,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.property⟩⟩
      invFun := fun s ↦ ⟨fun i ↦ decide (i ∈ s.val), by
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ s.val) = true) = s.val := by
          ext i; simp
        rw [qubitBitWeight_def, hfilt]
        exact (Finset.mem_powersetCard.mp s.property).2⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

end HammingWeight

section FixedWeightSubspace

/-- The fixed-Hamming-weight subspace of `QubitSpace n` spanned by all computational basis
states $|x\rangle$ with `qubitBitWeight x = k`. -/
noncomputable def fixedWeightSubspace (n k : ℕ) : Submodule ℂ (QubitSpace n) :=
  Submodule.span ℂ (Set.range fun x : {x : Fin n → Bool // qubitBitWeight x = k} ↦ ket x.val)

/-- Definitional expansion of `fixedWeightSubspace`. -/
lemma fixedWeightSubspace_def (n k : ℕ) :
    fixedWeightSubspace n k =
      Submodule.span ℂ (Set.range fun x : {x : Fin n →
        Bool // qubitBitWeight x = k} ↦ ket x.val) := by
  rfl

private lemma eq_sum_ket_of_forall_qubitBitWeight_ne {n k : ℕ} {ψ : QubitSpace n}
    (hψ : ∀ x, qubitBitWeight x ≠ k → ψ.ofLp x = 0) :
    ψ = ∑ x : {x : Fin n → Bool // qubitBitWeight x = k}, ψ.ofLp x.val • ket x.val := by
  ext y
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun x : Fin n → Bool ↦ qubitBitWeight x = k) (fun x ↦ ψ.ofLp x * (ket x).ofLp y)
  have hzero :
      (∑ x : {x : Fin n → Bool // ¬ qubitBitWeight x = k}, ψ.ofLp x.val * (ket x.val).ofLp y) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [hψ x.val x.property, zero_mul]
  have hfull : (∑ x : Fin n → Bool, ψ.ofLp x * (ket x).ofLp y) = ψ.ofLp y := by simp
  rw [hzero, add_zero, hfull] at hsum
  simpa using hsum.symm

/-- A state $\psi \in \mathrm{QubitSpace}(n)$ belongs to `fixedWeightSubspace n k` if and only if
all of its computational-basis amplitudes outside Hamming weight $k$ vanish. -/
theorem mem_fixedWeightSubspace_iff (n k : ℕ) (ψ : QubitSpace n) :
    ψ ∈ fixedWeightSubspace n k ↔ ∀ x, qubitBitWeight x ≠ k → ψ.ofLp x = 0 := by
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · induction hψ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨z, hz⟩, rfl⟩ := hy
      intro x hx
      have hne : x ≠ z := fun h ↦ hx (h ▸ hz)
      simp [hne]
    | zero => intro x _; simp
    | add u v _ _ ihu ihv => intro x hx; simp [ihu x hx, ihv x hx]
    | smul c u _ ihu => intro x hx; simp [ihu x hx]
  · rw [eq_sum_ket_of_forall_qubitBitWeight_ne hψ]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

/-- Every state in `fixedWeightSubspace n k` expands in the Hamming-weight-$k$ computational basis
kets. -/
lemma eq_sum_ket_of_mem_fixedWeightSubspace {n k : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ fixedWeightSubspace n k) :
    ψ = ∑ x : {x : Fin n → Bool // qubitBitWeight x = k}, ψ.ofLp x.val • ket x.val :=
  eq_sum_ket_of_forall_qubitBitWeight_ne ((mem_fixedWeightSubspace_iff n k ψ).mp hψ)

/-- A computational basis ket $|x\rangle$ belongs to `fixedWeightSubspace n k` if and only if
`qubitBitWeight x = k`. -/
lemma ket_mem_fixedWeightSubspace_iff (n k : ℕ) (x : Fin n → Bool) :
    ket x ∈ fixedWeightSubspace n k ↔ qubitBitWeight x = k := by
  rw [mem_fixedWeightSubspace_iff]
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · have h1 := h x hx; simp at h1
  · have hne : y ≠ x := fun h ↦ hy (h ▸ hx); simp [hne]

/-- States lying in fixed-Hamming-weight subspaces of distinct weights $k_1 \ne k_2$ are
orthogonal. -/
theorem inner_eq_zero_of_mem_fixedWeightSubspace_of_ne {n k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
    {ψ φ : QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n k₁)
    (hφ : φ ∈ fixedWeightSubspace n k₂) :
    ⟪ψ, φ⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : qubitBitWeight x = k₁
  · have hx2 : qubitBitWeight x ≠ k₂ := hx ▸ hk
    rw [(mem_fixedWeightSubspace_iff n k₂ φ).mp hφ x hx2, RCLike.inner_apply, zero_mul]
  · rw [(mem_fixedWeightSubspace_iff n k₁ ψ).mp hψ x hx, RCLike.inner_apply, map_zero, mul_zero]

end FixedWeightSubspace

section OneHotBasis

/-- The $r$-th one-hot bitstring of length $n$, taking `true` at index $r$ and `false`
elsewhere. -/
def oneHotBits (n : ℕ) (r : Fin n) : Fin n → Bool :=
  fun i ↦ decide (i = r)

/-- Definitional expansion of `oneHotBits`. -/
lemma oneHotBits_def (n : ℕ) (r : Fin n) :
    oneHotBits n r = fun i ↦ decide (i = r) := by
  rfl

/-- Coordinate evaluation of `oneHotBits`. -/
@[simp, grind =]
lemma oneHotBits_apply (n : ℕ) (r i : Fin n) :
    oneHotBits n r i = decide (i = r) := by
  rfl

/-- Every one-hot bitstring has Hamming weight $1$. -/
@[simp]
lemma qubitBitWeight_oneHotBits (n : ℕ) (r : Fin n) :
    qubitBitWeight (oneHotBits n r) = 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ oneHotBits n r i = true) = {r} := by
    ext i; simp
  rw [qubitBitWeight_def, hfilt, Finset.card_singleton]

/-- The map $r \mapsto \mathrm{oneHotBits}(n, r)$ is injective. -/
lemma oneHotBits_injective (n : ℕ) : Function.Injective (oneHotBits n) := by
  intro r₁ r₂ h
  have h1 := congrFun h r₁
  simpa using h1.symm

/-- Two one-hot bitstrings of length $n$ are equal if and only if their active indices agree. -/
@[simp]
lemma oneHotBits_inj (n : ℕ) (r₁ r₂ : Fin n) :
    oneHotBits n r₁ = oneHotBits n r₂ ↔ r₁ = r₂ :=
  (oneHotBits_injective n).eq_iff

/-- Every $n$-bit string of Hamming weight $1$ is a one-hot bitstring. -/
lemma exists_oneHotBits_of_qubitBitWeight_eq_one {n : ℕ} {x : Fin n →
    Bool} (hx : qubitBitWeight x = 1) :
    ∃ r : Fin n, x = oneHotBits n r := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (qubitBitWeight_def x ▸ hx)
  refine ⟨r, funext fun i ↦ ?_⟩
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j = true) ↔ i = r := by
    rw [hr, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases hxi : x i
  · have hne : i ≠ r := fun h ↦ by simpa [hxi] using hmem.mpr h
    simp [hne]
  · simp [hmem.mp hxi]

/-- The $r$-th one-hot computational basis state $|e_r\rangle \in \mathrm{QubitSpace}(n)$. -/
noncomputable def qubitOneHotKet {n : ℕ} (r : Fin n) : QubitSpace n :=
  ket (oneHotBits n r)

/-- Definitional expansion of `qubitOneHotKet`. -/
lemma qubitOneHotKet_def {n : ℕ} (r : Fin n) :
    qubitOneHotKet r = ket (oneHotBits n r) := by
  rfl

/-- Coordinate evaluation of `qubitOneHotKet r`. -/
@[simp, grind =]
lemma qubitOneHotKet_apply {n : ℕ} (r : Fin n) (x : Fin n → Bool) :
    (qubitOneHotKet r).ofLp x = if x = oneHotBits n r then 1 else 0 := by
  rw [qubitOneHotKet_def, ket_apply]

/-- Every one-hot basis ket lies in the Hamming-weight-$1$ subspace `fixedWeightSubspace n 1`. -/
@[simp]
lemma qubitOneHotKet_mem_fixedWeightSubspace {n : ℕ} (r : Fin n) :
    qubitOneHotKet r ∈ fixedWeightSubspace n 1 := by
  rw [qubitOneHotKet_def, ket_mem_fixedWeightSubspace_iff, qubitBitWeight_oneHotBits]

/-- The one-hot basis kets $\{|e_r\rangle\}_{r \in \mathrm{Fin}\,n}$ form an orthonormal family in
`QubitSpace n`. -/
lemma orthonormal_qubitOneHotKet (n : ℕ) : Orthonormal ℂ (qubitOneHotKet (n := n)) := by
  rw [show (qubitOneHotKet (n := n)) = ket ∘ oneHotBits n from funext qubitOneHotKet_def]
  exact (orthonormal_ket n).comp (oneHotBits n) (oneHotBits_injective n)

/-- Inner product of two one-hot basis kets: $\langle e_r, e_s \rangle = \delta_{r,s}$. -/
lemma inner_qubitOneHotKet {n : ℕ} (r s : Fin n) :
    ⟪qubitOneHotKet r, qubitOneHotKet s⟫_ℂ = if r = s then 1 else 0 := by
  rw [qubitOneHotKet_def, qubitOneHotKet_def, inner_ket_ket]
  simp only [oneHotBits_inj]

/-- Self-inner product of any one-hot basis ket equals $1$. -/
lemma inner_qubitOneHotKet_self {n : ℕ} (r : Fin n) :
    ⟪qubitOneHotKet r, qubitOneHotKet r⟫_ℂ = 1 := by
  rw [inner_qubitOneHotKet]; simp

/-- Distinct one-hot basis kets are orthogonal. -/
lemma inner_qubitOneHotKet_of_ne {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    ⟪qubitOneHotKet r, qubitOneHotKet s⟫_ℂ = 0 := by
  rw [inner_qubitOneHotKet]; simp [hrs]

/-- Every one-hot basis ket has unit norm. -/
@[simp]
lemma norm_qubitOneHotKet {n : ℕ} (r : Fin n) : ‖qubitOneHotKet r‖ = 1 := by
  rw [qubitOneHotKet_def, norm_ket]

/-- Every one-hot basis ket is a normalized quantum state. -/
lemma isNormalizedState_qubitOneHotKet {n : ℕ} (r : Fin n) :
    IsNormalizedState (qubitOneHotKet r) :=
  norm_qubitOneHotKet r

/-- The map $r \mapsto \mathrm{qubitOneHotKet}(r)$ is injective. -/
lemma qubitOneHotKet_injective (n : ℕ) : Function.Injective (qubitOneHotKet (n := n)) := by
  rw [show (qubitOneHotKet (n := n)) = ket ∘ oneHotBits n from funext qubitOneHotKet_def]
  exact ket_injective.comp (oneHotBits_injective n)

/-- Two one-hot basis kets are equal if and only if their indices agree. -/
@[simp]
lemma qubitOneHotKet_inj {n : ℕ} {r s : Fin n} :
    qubitOneHotKet r = qubitOneHotKet s ↔ r = s :=
  (qubitOneHotKet_injective n).eq_iff

/-- Every state in the Hamming-weight-$1$ subspace `fixedWeightSubspace n 1` expands uniquely in
the one-hot basis kets `{qubitOneHotKet r}`. -/
lemma eq_sum_qubitOneHotKet_of_mem {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ fixedWeightSubspace n 1) :
    ψ = ∑ r : Fin n, ψ.ofLp (oneHotBits n r) • qubitOneHotKet r := by
  ext x
  by_cases hx : qubitBitWeight x = 1
  · obtain ⟨r₀, rfl⟩ := exists_oneHotBits_of_qubitBitWeight_eq_one hx
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  · have hzero : ψ.ofLp x = 0 := (mem_fixedWeightSubspace_iff n 1 ψ).mp hψ x hx
    rw [hzero]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      qubitOneHotKet_apply]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    have hne : x ≠ oneHotBits n r := fun h ↦ hx (h ▸ qubitBitWeight_oneHotBits n r)
    simp [hne]

/-- Canonical $\mathbb{C}$-linear isometric equivalence between the Hamming-weight-$1$ subspace
`fixedWeightSubspace n 1` and `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def oneHotSubspaceEquiv (n : ℕ) :
    fixedWeightSubspace n 1 ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun ψ := WithLp.toLp 2 fun r : Fin n ↦ ψ.val.ofLp (oneHotBits n r)
  invFun v := ⟨∑ r : Fin n, v.ofLp r • qubitOneHotKet r,
    Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (qubitOneHotKet_mem_fixedWeightSubspace r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := Subtype.ext (eq_sum_qubitOneHotKet_of_mem ψ.property).symm
  right_inv v := by ext s; simp [WithLp.ofLp_sum, Finset.sum_apply]
  norm_map' ψ := by
    have hnormSq :
        ‖(WithLp.toLp 2 fun r : Fin n ↦ ψ.val.ofLp (oneHotBits n r) :
          EuclideanSpace ℂ (Fin n))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hleft := eq_sum_qubitOneHotKet_of_mem ψ.property
      rw [EuclideanSpace.norm_sq_eq]
      have hψnorm : ‖ψ‖ ^ 2 = (⟪ψ.val, ψ.val⟫_ℂ).re := by
        change ‖ψ.val‖ ^ 2 = (⟪ψ.val, ψ.val⟫_ℂ).re
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), Real.sq_sqrt inner_self_nonneg]
        rfl
      rw [hψnorm]
      conv_rhs => rw [hleft]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_qubitOneHotKet,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormSq

/-- Coordinate evaluation of `oneHotSubspaceEquiv`. -/
@[simp, grind =]
lemma oneHotSubspaceEquiv_apply (n : ℕ) (ψ : fixedWeightSubspace n 1) (r : Fin n) :
    (oneHotSubspaceEquiv n ψ).ofLp r = ψ.val.ofLp (oneHotBits n r) := by
  rfl

/-- Definitional expansion of `oneHotSubspaceEquiv`. -/
lemma oneHotSubspaceEquiv_def (n : ℕ) :
    oneHotSubspaceEquiv n =
      { toFun := fun ψ ↦ WithLp.toLp 2 fun r : Fin n ↦ ψ.val.ofLp (oneHotBits n r)
        invFun := fun v ↦ ⟨∑ r : Fin n, v.ofLp r • qubitOneHotKet r,
          Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (qubitOneHotKet_mem_fixedWeightSubspace r)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ψ ↦ Subtype.ext (eq_sum_qubitOneHotKet_of_mem ψ.property).symm
        right_inv := fun v ↦ by ext s; simp [WithLp.ofLp_sum, Finset.sum_apply]
        norm_map' := fun ψ ↦ by
          change ‖(WithLp.toLp 2 fun r : Fin n ↦ ψ.val.ofLp (oneHotBits n r) :
              EuclideanSpace ℂ (Fin n))‖ = ‖ψ‖
          have heq : (WithLp.toLp 2 fun r : Fin n ↦ ψ.val.ofLp (oneHotBits n r) :
              EuclideanSpace ℂ (Fin n)) = oneHotSubspaceEquiv n ψ := by
            ext r; simp
          rw [heq]
          exact (oneHotSubspaceEquiv n).norm_map' ψ } := by
  rfl

/-- Ambient `QubitSpace n` coercion of `(oneHotSubspaceEquiv n).symm`. -/
@[simp, grind =]
lemma oneHotSubspaceEquiv_symm_coe (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    ((oneHotSubspaceEquiv n).symm v : QubitSpace n) = ∑ r : Fin n, v.ofLp r • qubitOneHotKet r := by
  rfl

/-- Forward evaluation of `oneHotSubspaceEquiv` on the $r$-th one-hot basis ket returns the
$r$-th standard basis vector of $\mathbb{C}^n$. -/
@[simp]
lemma oneHotSubspaceEquiv_qubitOneHotKet (n : ℕ) (r : Fin n) :
    oneHotSubspaceEquiv n ⟨qubitOneHotKet r, qubitOneHotKet_mem_fixedWeightSubspace r⟩ =
      EuclideanSpace.single r (1 : ℂ) := by
  rw [← EuclideanSpace.basisFun_apply]
  ext s
  simp [EuclideanSpace.basisFun_apply]

/-- Inverse evaluation of `oneHotSubspaceEquiv` on the $r$-th standard basis vector
`EuclideanSpace.single r 1` returns the $r$-th one-hot basis ket. -/
@[simp]
lemma oneHotSubspaceEquiv_symm_single (n : ℕ) (r : Fin n) :
    (oneHotSubspaceEquiv n).symm (EuclideanSpace.single r (1 : ℂ)) =
      ⟨qubitOneHotKet r, qubitOneHotKet_mem_fixedWeightSubspace r⟩ := by
  rw [(oneHotSubspaceEquiv n).symm_apply_eq, oneHotSubspaceEquiv_qubitOneHotKet]

/-- Inverse evaluation of `oneHotSubspaceEquiv` on `EuclideanSpace.basisFun (Fin n) ℂ r`
returns the $r$-th one-hot basis ket. -/
lemma oneHotSubspaceEquiv_symm_basisFun (n : ℕ) (r : Fin n) :
    (oneHotSubspaceEquiv n).symm (EuclideanSpace.basisFun (Fin n) ℂ r) =
      ⟨qubitOneHotKet r, qubitOneHotKet_mem_fixedWeightSubspace r⟩ := by
  rw [EuclideanSpace.basisFun_apply, oneHotSubspaceEquiv_symm_single]

end OneHotBasis

section UniformAndDickeStates

/-- The uniform one-hot $W$-state
$|W_n\rangle = \frac{1}{\sqrt{n}} \sum_{r=0}^{n-1} |e_r\rangle \in \mathrm{QubitSpace}(n)$. -/
noncomputable def uniformOneHotState (n : ℕ) : QubitSpace n :=
  ((1 / Real.sqrt n : ℝ) : ℂ) • ∑ r : Fin n, qubitOneHotKet r

/-- Definitional expansion of `uniformOneHotState`. -/
lemma uniformOneHotState_def (n : ℕ) :
    uniformOneHotState n = ((1 / Real.sqrt n : ℝ) : ℂ) • ∑ r : Fin n, qubitOneHotKet r := by
  rfl

/-- Coordinate evaluation of `uniformOneHotState`. -/
@[simp, grind =]
lemma uniformOneHotState_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformOneHotState n).ofLp x =
      if qubitBitWeight x = 1 then ((1 / Real.sqrt n : ℝ) : ℂ) else 0 := by
  rw [uniformOneHotState_def]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, qubitOneHotKet_apply]
  split_ifs with hx
  · obtain ⟨r₀, rfl⟩ := exists_oneHotBits_of_qubitBitWeight_eq_one hx
    simp
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
    have hne : x ≠ oneHotBits n r := fun h ↦ hx (h ▸ qubitBitWeight_oneHotBits n r)
    simp [hne]

/-- The uniform one-hot $W$-state lies in `fixedWeightSubspace n 1`. -/
lemma uniformOneHotState_mem (n : ℕ) :
    uniformOneHotState n ∈ fixedWeightSubspace n 1 := by
  rw [uniformOneHotState_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun r _ ↦ qubitOneHotKet_mem_fixedWeightSubspace r)

/-- Overlap of any one-hot basis ket with `uniformOneHotState n`. -/
lemma inner_qubitOneHotKet_uniformOneHotState (n : ℕ) (r : Fin n) :
    ⟪qubitOneHotKet r, uniformOneHotState n⟫_ℂ = ((1 / Real.sqrt n : ℝ) : ℂ) := by
  rw [uniformOneHotState_def, inner_smul_right, inner_sum]
  simp [inner_qubitOneHotKet]

/-- For $n \ge 1$, the uniform one-hot $W$-state is a normalized quantum state. -/
theorem isNormalizedState_uniformOneHotState {n : ℕ} (hn : 1 ≤ n) :
    IsNormalizedState (uniformOneHotState n) := by
  have hinner : ⟪uniformOneHotState n, uniformOneHotState n⟫_ℂ = 1 := by
    nth_rw 1 [uniformOneHotState_def]
    rw [inner_smul_left, sum_inner]
    have hsum :
        (∑ r : Fin n, ⟪qubitOneHotKet r, uniformOneHotState n⟫_ℂ) =
          ∑ _r : Fin n, ((1 / Real.sqrt n : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun r _ ↦ inner_qubitOneHotKet_uniformOneHotState n r
    rw [hsum]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : (1 / Real.sqrt n : ℝ) * (1 / Real.sqrt n : ℝ) = (n : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hnpos.le, one_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_left_comm, hsq,
      mul_inv_cancel₀ hnpos.ne', Complex.ofReal_one]
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  simp

/-- The Dicke state
$|D_n^k\rangle = \frac{1}{\sqrt{\binom{n}{k}}} \sum_{\mathrm{wt}(x) = k} |x\rangle \in
\mathrm{QubitSpace}(n)$. -/
noncomputable def qubitDickeState (n k : ℕ) : QubitSpace n :=
  ((1 / Real.sqrt (Nat.choose n k) : ℝ) : ℂ) •
    ∑ x : {x : Fin n → Bool // qubitBitWeight x = k}, ket x.val

/-- Definitional expansion of `qubitDickeState`. -/
lemma qubitDickeState_def (n k : ℕ) :
    qubitDickeState n k =
      ((1 / Real.sqrt (Nat.choose n k) : ℝ) : ℂ) •
        ∑ x : {x : Fin n → Bool // qubitBitWeight x = k}, ket x.val := by
  rfl

/-- Coordinate evaluation of `qubitDickeState`. -/
@[simp, grind =]
lemma qubitDickeState_apply (n k : ℕ) (x : Fin n → Bool) :
    (qubitDickeState n k).ofLp x =
      if qubitBitWeight x = k then ((1 / Real.sqrt (Nat.choose n k) : ℝ) : ℂ) else 0 := by
  rw [qubitDickeState_def]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
  split_ifs with hx
  · have hsum : (∑ y : {y : Fin n → Bool // qubitBitWeight y = k},
        if x = y.val then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨x, hx⟩ : {y : Fin n → Bool // qubitBitWeight y = k})]
      · simp
      · intro y _ hy
        have hne : x ≠ y.val := fun h ↦ hy (Subtype.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨x, hx⟩ : {y : Fin n → Bool // qubitBitWeight y = k})) hmem
    rw [hsum, mul_one]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
    have hne : x ≠ y.val := fun h ↦ hx (h ▸ y.property)
    simp [hne]

/-- The Dicke state `qubitDickeState n k` lies in `fixedWeightSubspace n k`. -/
lemma qubitDickeState_mem (n k : ℕ) :
    qubitDickeState n k ∈ fixedWeightSubspace n k := by
  rw [qubitDickeState_def, fixedWeightSubspace_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun x _ ↦ Submodule.subset_span (Set.mem_range_self x))

/-- Overlap of a Hamming-weight-$k$ computational basis ket with `qubitDickeState n k`. -/
lemma inner_ket_qubitDickeState {n k : ℕ} {x : Fin n → Bool} (hx : qubitBitWeight x = k) :
    ⟪ket x, qubitDickeState n k⟫_ℂ = ((1 / Real.sqrt (Nat.choose n k) : ℝ) : ℂ) := by
  rw [inner_ket_left, qubitDickeState_apply]
  split_ifs
  rfl

/-- For $k \le n$, the Dicke state `qubitDickeState n k` is a normalized quantum state. -/
theorem isNormalizedState_qubitDickeState {n k : ℕ} (hk : k ≤ n) :
    IsNormalizedState (qubitDickeState n k) := by
  have hinner : ⟪qubitDickeState n k, qubitDickeState n k⟫_ℂ = 1 := by
    nth_rw 1 [qubitDickeState_def]
    rw [inner_smul_left, sum_inner]
    have hsum :
        (∑ x : {x : Fin n → Bool // qubitBitWeight x = k}, ⟪ket x.val, qubitDickeState n k⟫_ℂ) =
          ∑ _x : {x : Fin n → Bool // qubitBitWeight x = k},
            ((1 / Real.sqrt (Nat.choose n k) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun x _ ↦ inner_ket_qubitDickeState x.property
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, card_qubitBitWeight_eq, nsmul_eq_mul,
      Complex.conj_ofReal]
    have hcpos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hsq :
        (1 / Real.sqrt (Nat.choose n k) : ℝ) * (1 / Real.sqrt (Nat.choose n k) : ℝ) =
          (Nat.choose n k : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hcpos.le, one_div]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_left_comm, hsq,
      mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one]
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  simp

/-- The uniform one-hot $W$-state `uniformOneHotState n` coincides with the Dicke state
`qubitDickeState n 1`. -/
lemma uniformOneHotState_eq_qubitDickeState (n : ℕ) :
    uniformOneHotState n = qubitDickeState n 1 := by
  ext x
  simp [Nat.choose_one_right]

/-- Concrete $4$-qubit witness: the weight-$2$ slice of $4$-bit strings has cardinality $6$,
`qubitDickeState 4 2` is normalized,
  and `qubitDickeState 4 1` is orthogonal to `qubitDickeState 4 2`. -/
theorem witness_qubitDickeState_fin_four_two :
    Fintype.card {x : Fin 4 → Bool // qubitBitWeight x = 2} = 6 ∧
      IsNormalizedState (qubitDickeState 4 2) ∧
      ⟪qubitDickeState 4 1, qubitDickeState 4 2⟫_ℂ = 0 :=
  ⟨by rw [card_qubitBitWeight_eq]; decide,
   isNormalizedState_qubitDickeState (by omega),
   inner_eq_zero_of_mem_fixedWeightSubspace_of_ne (by omega)
     (qubitDickeState_mem 4 1) (qubitDickeState_mem 4 2)⟩

end UniformAndDickeStates

end QuantumInformation
