module

public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Multi-Register One-Hot Qubit Product Spaces and Block-Local Operators

This module formalizes multi-register product spaces `QubitSpace (m * n)` packed via
`blockBitsEquiv`, multi-register one-hot bitstrings and kets (`productOneHotBits`,
`productOneHotKet`), the multi-register one-hot subspace (`productOneHotSubspace`), the uniform
multi-register one-hot state (`productUniformOneHotState`), single-block lifted operators
(`blockLiftOp`), and multi-register tensor-product operators (`productLiftOp`), including
ordered fold-right factorization, matrix-element factorization, inner-product preservation, and
invariance of `productOneHotSubspace`.

## Main declarations

- `QuantumInformation.blockBitsEquiv`, `QuantumInformation.productOneHotBits`,
  `QuantumInformation.exists_productOneHotBits_iff`: register-packing equivalence and blockwise
  weight-$1$ characterization of multi-register one-hot bitstrings.
- `QuantumInformation.productOneHotKet`, `QuantumInformation.productOneHotSubspace`,
  `QuantumInformation.mem_productOneHotSubspace_iff`,
  `QuantumInformation.eq_sum_productOneHotKet_of_mem`,
  `QuantumInformation.orthonormal_productOneHotKet`: multi-register one-hot kets, subspace
  characterization, basis expansion, and orthonormality.
- `QuantumInformation.productUniformOneHotState`,
  `QuantumInformation.isNormalizedState_productUniformOneHotState`,
  `QuantumInformation.witness_productUniformOneHotState_two_three`: uniform multi-register one-hot
  product state $|W_n\rangle^{\otimes m}$, unit-norm theorem, and $(m, n) = (2, 3)$ witness.
- `QuantumInformation.blockLiftOp`, `QuantumInformation.blockLiftOp_comm`,
  `QuantumInformation.blockLiftOp_comp`, `QuantumInformation.inner_blockLiftOp`,
  `QuantumInformation.productLiftOp`, `QuantumInformation.productLiftOp_eq_foldr`,
  `QuantumInformation.inner_ket_productLiftOp_ket`,
  `QuantumInformation.inner_productOneHotKet_productLiftOp`,
  `QuantumInformation.inner_productLiftOp`,
  `QuantumInformation.blockLiftOp_mapsTo_productOneHotSubspace`,
  `QuantumInformation.productLiftOp_mapsTo_productOneHotSubspace`: single-block and
  multi-register product operator algebra, unitarity transport, and subspace invariance.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section MultiRegisterProductSpace

/-- Canonical equivalence packing $m$ registers of $n$-bit strings into an $(m \cdot n)$-bit
string via `finProdFinEquiv`. -/
def blockBitsEquiv (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin (m * n) → Bool) where
  toFun X idx := X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun y b i := y (finProdFinEquiv (b, i))
  left_inv X := by ext b i; simp
  right_inv y := by ext idx; exact congrArg y (finProdFinEquiv.apply_symm_apply idx)

/-- Definitional expansion of `blockBitsEquiv`. -/
lemma blockBitsEquiv_def (m n : ℕ) :
    blockBitsEquiv m n =
      { toFun := fun X idx ↦ X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        invFun := fun y b i ↦ y (finProdFinEquiv (b, i))
        left_inv := fun X ↦ by ext b i; simp
        right_inv := fun y ↦ by
          ext idx; exact congrArg y (finProdFinEquiv.apply_symm_apply idx) } := by rfl

/-- Forward coordinate evaluation of `blockBitsEquiv`. -/
@[simp, grind =]
lemma blockBitsEquiv_apply (m n : ℕ) (X : Fin m → Fin n → Bool) (idx : Fin (m * n)) :
    blockBitsEquiv m n X idx = X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Inverse block-coordinate evaluation of `blockBitsEquiv`. -/
@[simp, grind =]
lemma blockBitsEquiv_symm_apply (m n : ℕ) (y : Fin (m * n) → Bool) (b : Fin m) (i : Fin n) :
    (blockBitsEquiv m n).symm y b i = y (finProdFinEquiv (b, i)) := by rfl

/-- The multi-register one-hot bitstring encoding $x : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ across
$m$ registers of $n$ qubits each. -/
def productOneHotBits {m n : ℕ} (x : Fin m → Fin n) : Fin (m * n) → Bool :=
  blockBitsEquiv m n (fun b ↦ oneHotBits n (x b))

/-- Definitional expansion of `productOneHotBits`. -/
lemma productOneHotBits_def {m n : ℕ} (x : Fin m → Fin n) :
    productOneHotBits x = blockBitsEquiv m n (fun b ↦ oneHotBits n (x b)) := by rfl

/-- Unpacking the $b$-th block of `productOneHotBits x` yields `oneHotBits n (x b)`. -/
@[simp]
lemma blockBitsEquiv_symm_productOneHotBits {m n : ℕ} (x : Fin m → Fin n) :
    (blockBitsEquiv m n).symm (productOneHotBits x) = fun b ↦ oneHotBits n (x b) := by
  simp [productOneHotBits_def]

/-- The map $x \mapsto \mathrm{productOneHotBits}(x)$ is injective. -/
lemma productOneHotBits_injective (m n : ℕ) :
    Function.Injective (productOneHotBits (m := m) (n := n)) := by
  intro x₁ x₂ h
  rw [productOneHotBits_def, productOneHotBits_def] at h
  have h' := (blockBitsEquiv m n).injective h
  exact funext fun b ↦ oneHotBits_injective n (congrFun h' b)

/-- Two multi-register one-hot bitstrings are equal if and only if their index tuples agree. -/
@[simp]
lemma productOneHotBits_inj {m n : ℕ} (x₁ x₂ : Fin m → Fin n) :
    productOneHotBits x₁ = productOneHotBits x₂ ↔ x₁ = x₂ :=
  (productOneHotBits_injective m n).eq_iff

/-- A bitstring $y : \mathrm{Fin}\,(m \cdot n) \to \mathrm{Bool}$ is of the form
`productOneHotBits x` if and only if each of its $m$ blocks has Hamming weight $1$. -/
lemma exists_productOneHotBits_iff {m n : ℕ} (y : Fin (m * n) → Bool) :
    (∃ x : Fin m → Fin n, y = productOneHotBits x) ↔
      ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) = 1 := by
  refine ⟨fun ⟨x, hx⟩ b ↦ by simp [hx], fun hy ↦ ?_⟩
  choose x hx using fun b ↦ exists_oneHotBits_of_qubitBitWeight_eq_one (hy b)
  refine ⟨x, (blockBitsEquiv m n).symm.injective (funext fun b ↦ ?_)⟩
  rw [blockBitsEquiv_symm_productOneHotBits, hx b]

/-- The multi-register one-hot computational basis ket $|x_0, \dots, x_{m-1}\rangle \in
\mathrm{QubitSpace}(m \cdot n)$. -/
noncomputable def productOneHotKet {m n : ℕ} (x : Fin m → Fin n) : QubitSpace (m * n) :=
  ket (productOneHotBits x)

/-- Definitional expansion of `productOneHotKet`. -/
lemma productOneHotKet_def {m n : ℕ} (x : Fin m → Fin n) :
    productOneHotKet x = ket (productOneHotBits x) := by rfl

/-- Coordinate evaluation of `productOneHotKet`. -/
@[simp, grind =]
lemma productOneHotKet_apply {m n : ℕ} (x : Fin m → Fin n) (y : Fin (m * n) → Bool) :
    (productOneHotKet x).ofLp y = if y = productOneHotBits x then 1 else 0 := by
  rw [productOneHotKet_def, ket_apply]

/-- The multi-register one-hot subspace of `QubitSpace (m * n)` spanned by all
`productOneHotKet x`. -/
noncomputable def productOneHotSubspace (m n : ℕ) : Submodule ℂ (QubitSpace (m * n)) :=
  Submodule.span ℂ (Set.range (productOneHotKet (m := m) (n := n)))

/-- Definitional expansion of `productOneHotSubspace`. -/
lemma productOneHotSubspace_def (m n : ℕ) :
    productOneHotSubspace m n =
      Submodule.span ℂ (Set.range (productOneHotKet (m := m) (n := n))) := by rfl

/-- Every multi-register one-hot basis ket belongs to `productOneHotSubspace m n`. -/
@[simp]
lemma productOneHotKet_mem_productOneHotSubspace {m n : ℕ} (x : Fin m → Fin n) :
    productOneHotKet x ∈ productOneHotSubspace m n := by
  rw [productOneHotSubspace_def]; exact Submodule.subset_span (Set.mem_range_self x)

private lemma eq_sum_productOneHotKet_of_forall {m n : ℕ} {ψ : QubitSpace (m * n)}
    (hψ : ∀ y : Fin (m * n) → Bool,
      (∃ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) ≠ 1) → ψ.ofLp y = 0) :
    ψ = ∑ x : Fin m → Fin n, ψ.ofLp (productOneHotBits x) • productOneHotKet x := by
  ext y
  by_cases hy : ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) = 1
  · obtain ⟨x₀, rfl⟩ := (exists_productOneHotBits_iff y).mpr hy; simp
  · push Not at hy
    rw [hψ y hy]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      productOneHotKet_apply]
    obtain ⟨b, hb⟩ := hy
    exact (Finset.sum_eq_zero fun x _ ↦ by
      simp [show y ≠ productOneHotBits x from fun h ↦ hb (by simp [h])]).symm

/-- A state $\psi \in \mathrm{QubitSpace}(m \cdot n)$ belongs to `productOneHotSubspace m n` if
and only if all of its coordinates outside the multi-register one-hot locus vanish. -/
theorem mem_productOneHotSubspace_iff (m n : ℕ) (ψ : QubitSpace (m * n)) :
    ψ ∈ productOneHotSubspace m n ↔
      ∀ y : Fin (m * n) → Bool,
        (∃ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) ≠ 1) → ψ.ofLp y = 0 := by
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · rw [productOneHotSubspace_def] at hψ
    induction hψ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      intro y ⟨b, hb⟩
      simp [show y ≠ productOneHotBits x from fun h ↦ hb (by simp [h])]
    | zero => intro y _; simp
    | add u v _ _ ihu ihv => intro y hy; simp [ihu y hy, ihv y hy]
    | smul c u _ ihu => intro y hy; simp [ihu y hy]
  · rw [eq_sum_productOneHotKet_of_forall hψ]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (productOneHotKet_mem_productOneHotSubspace x)

/-- Every state in `productOneHotSubspace m n` expands uniquely in the multi-register one-hot
basis kets `{productOneHotKet x}`. -/
lemma eq_sum_productOneHotKet_of_mem {m n : ℕ} {ψ : QubitSpace (m * n)}
    (hψ : ψ ∈ productOneHotSubspace m n) :
    ψ = ∑ x : Fin m → Fin n, ψ.ofLp (productOneHotBits x) • productOneHotKet x :=
  eq_sum_productOneHotKet_of_forall ((mem_productOneHotSubspace_iff m n ψ).mp hψ)

/-- The multi-register one-hot basis kets form an orthonormal family in `QubitSpace (m * n)`. -/
lemma orthonormal_productOneHotKet (m n : ℕ) :
    Orthonormal ℂ (productOneHotKet (m := m) (n := n)) := by
  rw [show (productOneHotKet (m := m) (n := n)) = ket ∘ productOneHotBits from
    funext productOneHotKet_def]
  exact (orthonormal_ket (m * n)).comp productOneHotBits (productOneHotBits_injective m n)

/-- Inner product of two multi-register one-hot basis kets. -/
lemma inner_productOneHotKet {m n : ℕ} (x y : Fin m → Fin n) :
    ⟪productOneHotKet x, productOneHotKet y⟫_ℂ = if x = y then 1 else 0 := by
  rw [productOneHotKet_def, productOneHotKet_def, inner_ket_ket]; simp only [productOneHotBits_inj]

/-- Self-inner product of any multi-register one-hot basis ket equals $1$. -/
lemma inner_productOneHotKet_self {m n : ℕ} (x : Fin m → Fin n) :
    ⟪productOneHotKet x, productOneHotKet x⟫_ℂ = 1 := by rw [inner_productOneHotKet]; simp

/-- Distinct multi-register one-hot basis kets are orthogonal. -/
lemma inner_productOneHotKet_of_ne {m n : ℕ} {x y : Fin m → Fin n} (hxy : x ≠ y) :
    ⟪productOneHotKet x, productOneHotKet y⟫_ℂ = 0 := by rw [inner_productOneHotKet]; simp [hxy]

/-- Every multi-register one-hot basis ket has unit norm. -/
@[simp]
lemma norm_productOneHotKet {m n : ℕ} (x : Fin m → Fin n) :
    ‖productOneHotKet x‖ = 1 := by rw [productOneHotKet_def, norm_ket]

/-- Every multi-register one-hot basis ket is a normalized quantum state. -/
lemma isNormalizedState_productOneHotKet {m n : ℕ} (x : Fin m → Fin n) :
    IsNormalizedState (productOneHotKet x) :=
  norm_productOneHotKet x

/-- The map $x \mapsto \mathrm{productOneHotKet}(x)$ is injective. -/
lemma productOneHotKet_injective (m n : ℕ) :
    Function.Injective (productOneHotKet (m := m) (n := n)) := by
  rw [show (productOneHotKet (m := m) (n := n)) = ket ∘ productOneHotBits from
    funext productOneHotKet_def]
  exact ket_injective.comp (productOneHotBits_injective m n)

/-- Two multi-register one-hot basis kets are equal if and only if their index tuples agree. -/
@[simp]
lemma productOneHotKet_inj {m n : ℕ} {x y : Fin m → Fin n} :
    productOneHotKet x = productOneHotKet y ↔ x = y :=
  (productOneHotKet_injective m n).eq_iff

/-- The uniform multi-register one-hot product state
$|W_n\rangle^{\otimes m} = \frac{1}{\sqrt{n^m}} \sum_{x : \mathrm{Fin}\,m \to \mathrm{Fin}\,n}
|\mathrm{productOneHotBits}(x)\rangle \in \mathrm{QubitSpace}(m \cdot n)$. -/
noncomputable def productUniformOneHotState (m n : ℕ) : QubitSpace (m * n) :=
  ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) • ∑ x : Fin m → Fin n, productOneHotKet x

/-- Definitional expansion of `productUniformOneHotState`. -/
lemma productUniformOneHotState_def (m n : ℕ) :
    productUniformOneHotState m n =
      ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) • ∑ x : Fin m → Fin n, productOneHotKet x := by rfl

/-- Coordinate evaluation of `productUniformOneHotState`. -/
@[simp, grind =]
lemma productUniformOneHotState_apply (m n : ℕ) (y : Fin (m * n) → Bool) :
    (productUniformOneHotState m n).ofLp y =
      if ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) = 1
      then ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) else 0 := by
  rw [productUniformOneHotState_def]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    productOneHotKet_apply]
  split_ifs with hy
  · obtain ⟨x₀, rfl⟩ := (exists_productOneHotBits_iff y).mpr hy; simp
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ ?_)
    simp [show y ≠ productOneHotBits x from fun h ↦ hy (fun b ↦ by simp [h])]

/-- On any multi-register one-hot bitstring `productOneHotBits x`,
`productUniformOneHotState m n` has amplitude $\frac{1}{\sqrt{n^m}}$. -/
lemma productUniformOneHotState_apply_productOneHotBits (m n : ℕ) (x : Fin m → Fin n) :
    (productUniformOneHotState m n).ofLp (productOneHotBits x) =
      ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) := by
  rw [productUniformOneHotState_apply]; simp

/-- The uniform multi-register one-hot state lies in `productOneHotSubspace m n`. -/
lemma productUniformOneHotState_mem (m n : ℕ) :
    productUniformOneHotState m n ∈ productOneHotSubspace m n := by
  rw [productUniformOneHotState_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun x _ ↦ productOneHotKet_mem_productOneHotSubspace x)

/-- Overlap of any multi-register one-hot basis ket with `productUniformOneHotState m n`. -/
lemma inner_productOneHotKet_productUniformOneHotState (m n : ℕ) (x : Fin m → Fin n) :
    ⟪productOneHotKet x, productUniformOneHotState m n⟫_ℂ =
      ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) := by
  rw [productOneHotKet_def, inner_ket_left, productUniformOneHotState_apply_productOneHotBits]

/-- For $n \ge 1$, the uniform multi-register one-hot product state is a normalized quantum
state. -/
theorem isNormalizedState_productUniformOneHotState {m n : ℕ} (hn : 1 ≤ n) :
    IsNormalizedState (productUniformOneHotState m n) := by
  have hinner : ⟪productUniformOneHotState m n, productUniformOneHotState m n⟫_ℂ = 1 := by
    nth_rw 1 [productUniformOneHotState_def]
    rw [inner_smul_left, sum_inner, Finset.sum_congr rfl fun x _ ↦
      inner_productOneHotKet_productUniformOneHotState m n x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Complex.conj_ofReal]
    have hpowpos : (0 : ℝ) < (n ^ m : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hn)
    have hsq : (1 / Real.sqrt (n ^ m : ℕ) : ℝ) * (1 / Real.sqrt (n ^ m : ℕ) : ℝ) =
        ((n ^ m : ℕ) : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpowpos.le, one_div]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_left_comm, hsq,
      mul_inv_cancel₀ hpowpos.ne', Complex.ofReal_one]
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; simp

private noncomputable def blockSlice {m n : ℕ} (b : Fin m) (y : Fin (m * n) → Bool) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun z ↦
    ψ.ofLp (blockBitsEquiv m n (Function.update ((blockBitsEquiv m n).symm y) b z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Lifting a single-register operator $U : \mathrm{QubitSpace}(n) \to_{\mathbb{C}}
\mathrm{QubitSpace}(n)$ to act on block $b \in \mathrm{Fin}\,m$ of $\mathrm{QubitSpace}(m \cdot n)$
and as the identity on all other blocks. -/
noncomputable def blockLiftOp {m n : ℕ} (b : Fin m) (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) where
  toFun ψ := WithLp.toLp 2 fun y ↦ (U (blockSlice b y ψ)).ofLp ((blockBitsEquiv m n).symm y b)
  map_add' ψ φ := by ext y; simp [PiLp.add_apply, map_add]
  map_smul' c ψ := by ext y; simp [PiLp.smul_apply, map_smul]

/-- Definitional action of `blockLiftOp b U`. -/
lemma blockLiftOp_def {m n : ℕ} (b : Fin m) (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace (m * n)) :
    blockLiftOp b U ψ = WithLp.toLp 2 fun y ↦
      (U (WithLp.toLp 2 fun z ↦
        ψ.ofLp (blockBitsEquiv m n (Function.update ((blockBitsEquiv m n).symm y) b z)) :
        QubitSpace n)).ofLp ((blockBitsEquiv m n).symm y b) := by rfl

/-- Coordinate evaluation of `blockLiftOp b U`. -/
@[simp, grind =]
lemma blockLiftOp_apply {m n : ℕ} (b : Fin m) (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace (m * n)) (y : Fin (m * n) → Bool) :
    (blockLiftOp b U ψ).ofLp y =
      (U (WithLp.toLp 2 fun z ↦
        ψ.ofLp (blockBitsEquiv m n (Function.update ((blockBitsEquiv m n).symm y) b z)) :
        QubitSpace n)).ofLp ((blockBitsEquiv m n).symm y b) := by rfl

private lemma linearMap_qubitSpace_apply {n : ℕ} (V : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (φ : QubitSpace n) (w : Fin n → Bool) :
    (V φ).ofLp w = ∑ z : Fin n → Bool, φ.ofLp z * (V (ket z)).ofLp w := by
  have hφ : φ = ∑ z : Fin n → Bool, φ.ofLp z • ket z := by
    ext w'; simp [WithLp.ofLp_sum, Finset.sum_apply]
  conv_lhs => rw [hφ]
  rw [map_sum]; simp_rw [map_smul]; simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- Single-block lifted operators on distinct blocks $b_1 \ne b_2$ commute. -/
theorem blockLiftOp_comm {m n : ℕ} {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (U₁ U₂ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    blockLiftOp b₁ U₁ ∘ₗ blockLiftOp b₂ U₂ = blockLiftOp b₂ U₂ ∘ₗ blockLiftOp b₁ U₁ := by
  ext ψ y
  set Y := (blockBitsEquiv m n).symm y
  simp only [LinearMap.comp_apply, blockLiftOp_apply]
  rw [linearMap_qubitSpace_apply U₁, linearMap_qubitSpace_apply U₂]
  have h12 :
      (∑ z₁ : Fin n → Bool,
        (U₂ (WithLp.toLp 2 fun z₂ ↦ ψ.ofLp (blockBitsEquiv m n
          (Function.update ((blockBitsEquiv m n).symm
            (blockBitsEquiv m n (Function.update Y b₁ z₁))) b₂ z₂)) : QubitSpace n)).ofLp
          ((blockBitsEquiv m n).symm (blockBitsEquiv m n (Function.update Y b₁ z₁)) b₂) *
          (U₁ (ket z₁)).ofLp (Y b₁)) =
      ∑ z₁ : Fin n → Bool, ∑ z₂ : Fin n → Bool,
        ψ.ofLp (blockBitsEquiv m n (Function.update (Function.update Y b₁ z₁) b₂ z₂)) *
          (U₁ (ket z₁)).ofLp (Y b₁) * (U₂ (ket z₂)).ofLp (Y b₂) := by
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    simp only [Equiv.symm_apply_apply, Function.update_of_ne hb.symm]
    rw [linearMap_qubitSpace_apply U₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z₂ _ ↦ by ring
  have h21 :
      (∑ z₂ : Fin n → Bool,
        (U₁ (WithLp.toLp 2 fun z₁ ↦ ψ.ofLp (blockBitsEquiv m n
          (Function.update ((blockBitsEquiv m n).symm
            (blockBitsEquiv m n (Function.update Y b₂ z₂))) b₁ z₁)) : QubitSpace n)).ofLp
          ((blockBitsEquiv m n).symm (blockBitsEquiv m n (Function.update Y b₂ z₂)) b₁) *
          (U₂ (ket z₂)).ofLp (Y b₂)) =
      ∑ z₂ : Fin n → Bool, ∑ z₁ : Fin n → Bool,
        ψ.ofLp (blockBitsEquiv m n (Function.update (Function.update Y b₁ z₁) b₂ z₂)) *
          (U₁ (ket z₁)).ofLp (Y b₁) * (U₂ (ket z₂)).ofLp (Y b₂) := by
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    simp only [Equiv.symm_apply_apply, Function.update_of_ne hb, Function.update_comm hb]
    rw [linearMap_qubitSpace_apply U₁, Finset.sum_mul]
  rw [h12, h21, Finset.sum_comm]

/-- Single-block lifting is functorial in composition on the same block $b$. -/
theorem blockLiftOp_comp {m n : ℕ} (b : Fin m) (U₁ U₂ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    blockLiftOp b U₁ ∘ₗ blockLiftOp b U₂ = blockLiftOp b (U₁ ∘ₗ U₂) := by
  ext ψ y
  set Y := (blockBitsEquiv m n).symm y
  simp only [LinearMap.comp_apply, blockLiftOp_apply]
  have hvec :
      (WithLp.toLp 2 fun z₁ ↦
        (U₂ (WithLp.toLp 2 fun z₂ ↦ ψ.ofLp (blockBitsEquiv m n
          (Function.update ((blockBitsEquiv m n).symm
            (blockBitsEquiv m n (Function.update Y b z₁))) b z₂)) : QubitSpace n)).ofLp
          ((blockBitsEquiv m n).symm (blockBitsEquiv m n (Function.update Y b z₁)) b) :
        QubitSpace n) =
      U₂ (WithLp.toLp 2 fun z₂ ↦ ψ.ofLp (blockBitsEquiv m n (Function.update Y b z₂)) :
        QubitSpace n) :=
    WithLp.ofLp_injective 2 (funext fun z₁ ↦ by simp)
  rw [hvec]

/-- Lifting the identity operator on any block $b$ yields the identity operator on
`QubitSpace (m * n)`. -/
@[simp]
lemma blockLiftOp_id {m n : ℕ} (b : Fin m) :
    blockLiftOp (m := m) (n := n) b LinearMap.id = LinearMap.id := by
  ext ψ y
  rw [blockLiftOp_apply, LinearMap.id_apply, LinearMap.id_apply, WithLp.ofLp_toLp,
    Function.update_eq_self, Equiv.apply_symm_apply]

private def blockSplitEquiv (m n : ℕ) (b : Fin m) :
    (Fin m → Fin n → Bool) ≃ (Fin n → Bool) × ({b' : Fin m // b' ≠ b} → Fin n → Bool) where
  toFun X := (X b, fun b' ↦ X b'.val)
  invFun p b' := if h : b' = b then p.1 else p.2 ⟨b', h⟩
  left_inv X := by ext b'; dsimp; split_ifs with h <;> [subst h; skip] <;> rfl
  right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun _ ↦ by simp)
    (funext fun ⟨b', hb'⟩ ↦ funext fun _ ↦ by
      dsimp; split_ifs with h
      · exact absurd h hb'
      · rfl)

private lemma blockSplitEquiv_symm_update (m n : ℕ) (b : Fin m)
    (z₀ z : Fin n → Bool) (X' : {b' : Fin m // b' ≠ b} → Fin n → Bool) :
    Function.update ((blockSplitEquiv m n b).symm (z₀, X')) b z =
      (blockSplitEquiv m n b).symm (z, X') := by
  funext b'; by_cases h : b' = b <;> simp [blockSplitEquiv, h]

/-- Lifting an inner-product-preserving operator on `QubitSpace n` to block $b$ preserves inner
products on `QubitSpace (m * n)`. -/
lemma inner_blockLiftOp {m n : ℕ} (b : Fin m) {U : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ φ : QubitSpace (m * n)) :
    ⟪blockLiftOp b U ψ, blockLiftOp b U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let e : (Fin n → Bool) × ({b' : Fin m // b' ≠ b} → Fin n → Bool) ≃ (Fin (m * n) → Bool) :=
    (blockSplitEquiv m n b).symm.trans (blockBitsEquiv m n)
  let slice : QubitSpace (m * n) → ({b' : Fin m // b' ≠ b} → Fin n → Bool) → QubitSpace n :=
    fun χ X' ↦ WithLp.toLp 2 fun z ↦ χ.ofLp (e (z, X'))
  have hcoord : ∀ (χ : QubitSpace (m * n)) (z : Fin n → Bool)
      (X' : {b' : Fin m // b' ≠ b} → Fin n → Bool),
      (blockLiftOp b U χ).ofLp (e (z, X')) = (U (slice χ X')).ofLp z := fun χ z X' ↦ by
    have he1 : (blockBitsEquiv m n).symm (e (z, X')) =
        (blockSplitEquiv m n b).symm (z, X') := by simp [e]
    have he2 : (blockBitsEquiv m n).symm (e (z, X')) b = z := by rw [he1]; simp [blockSplitEquiv]
    have hslice :
        (WithLp.toLp 2 fun w ↦ χ.ofLp (blockBitsEquiv m n
          (Function.update ((blockBitsEquiv m n).symm (e (z, X'))) b w)) : QubitSpace n) =
        slice χ X' := by ext w; rw [WithLp.ofLp_toLp, he1, blockSplitEquiv_symm_update]; rfl
    rw [blockLiftOp_apply, he2, hslice]
  rw [PiLp.inner_apply, PiLp.inner_apply,
    ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun X' _ ↦ ?_
  have hinner :
      (∑ z : Fin n → Bool,
        ⟪(blockLiftOp b U ψ).ofLp (e (z, X')), (blockLiftOp b U φ).ofLp (e (z, X'))⟫_ℂ) =
      ⟪U (slice ψ X'), U (slice φ X')⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hcoord ψ z X', hcoord φ z X']
  rw [hinner, hU (slice ψ X') (slice φ X'), PiLp.inner_apply]

/-- The tensor-product operator $\bigotimes_{b=0}^{m-1} U_b$ on `QubitSpace (m * n)` induced by
an $m$-tuple of single-register operators $U : \mathrm{Fin}\,m \to \mathrm{QubitSpace}(n)
\to_{\mathbb{C}} \mathrm{QubitSpace}(n)$. -/
noncomputable def productLiftOp {m n : ℕ}
    (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) where
  toFun ψ := WithLp.toLp 2 fun y ↦
    ∑ X : Fin m → Fin n → Bool,
      (∏ b : Fin m, (U b (ket (X b))).ofLp ((blockBitsEquiv m n).symm y b)) *
        ψ.ofLp (blockBitsEquiv m n X)
  map_add' ψ φ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext y; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional action of `productLiftOp U`. -/
lemma productLiftOp_def {m n : ℕ} (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace (m * n)) :
    productLiftOp U ψ = WithLp.toLp 2 fun y ↦
      ∑ X : Fin m → Fin n → Bool,
        (∏ b : Fin m, (U b (ket (X b))).ofLp ((blockBitsEquiv m n).symm y b)) *
          ψ.ofLp (blockBitsEquiv m n X) := by rfl

/-- Coordinate evaluation of `productLiftOp U`. -/
@[simp, grind =]
lemma productLiftOp_apply {m n : ℕ} (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace (m * n)) (y : Fin (m * n) → Bool) :
    (productLiftOp U ψ).ofLp y =
      ∑ X : Fin m → Fin n → Bool,
        (∏ b : Fin m, (U b (ket (X b))).ofLp ((blockBitsEquiv m n).symm y b)) *
          ψ.ofLp (blockBitsEquiv m n X) := by rfl

private noncomputable def blockLiftList {m n : ℕ}
    (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) (l : List (Fin m)) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  (l.map (fun b ↦ blockLiftOp b (U b))).foldr LinearMap.comp LinearMap.id

private lemma blockLiftList_cons {m n : ℕ} (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n)
    (b : Fin m) (l : List (Fin m)) :
    blockLiftList U (b :: l) = blockLiftOp b (U b) ∘ₗ blockLiftList U l := rfl

private lemma blockLiftList_ket_of_nodup {m n : ℕ}
    (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) (l : List (Fin m)) (hl : l.Nodup)
    (X : Fin m → Fin n → Bool) (y : Fin (m * n) → Bool) :
    (blockLiftList U l (ket (blockBitsEquiv m n X))).ofLp y =
      if ∀ b, b ∉ l → (blockBitsEquiv m n).symm y b = X b
      then ∏ b ∈ l.toFinset, (U b (ket (X b))).ofLp ((blockBitsEquiv m n).symm y b)
      else 0 := by
  induction l generalizing y with
  | nil =>
    simp only [blockLiftList, List.map_nil, List.foldr_nil, LinearMap.id_apply, ket_apply,
      List.not_mem_nil, not_false_eq_true, forall_true_left, List.toFinset_nil, Finset.prod_empty]
    by_cases heq : y = blockBitsEquiv m n X
    · subst heq; simp
    · split_ifs with h
      · have h' : (blockBitsEquiv m n).symm y = X := funext h
        rw [← (blockBitsEquiv m n).symm_apply_apply X] at h'
        exact absurd ((blockBitsEquiv m n).symm.injective h') heq
      · rfl
  | cons b₀ l ih =>
    obtain ⟨hb₀, hl'⟩ := List.nodup_cons.mp hl
    rw [blockLiftList_cons, LinearMap.comp_apply, blockLiftOp_apply]
    set Y : Fin m → Fin n → Bool := (blockBitsEquiv m n).symm y
    have hcond : ∀ z : Fin n → Bool,
        (∀ b, b ∉ l → Function.update Y b₀ z b = X b) ↔
          (∀ b, b ∉ b₀ :: l → Y b = X b) ∧ z = X b₀ := fun z ↦ by
      refine ⟨fun h ↦ ⟨fun b hb ↦ ?_, by simpa using h b₀ hb₀⟩, fun ⟨h1, h2⟩ b hb ↦ ?_⟩
      · have hbne : b ≠ b₀ := fun heq ↦ hb (heq ▸ List.mem_cons_self)
        simpa [Function.update_of_ne hbne] using h b (fun hm ↦ hb (List.mem_cons_of_mem b₀ hm))
      · by_cases heq : b = b₀
        · subst heq; simpa using h2
        · rw [Function.update_of_ne heq]; exact h1 b (by simp [heq, hb])
    have hslice : ∀ z : Fin n → Bool,
        (blockLiftList U l (ket (blockBitsEquiv m n X))).ofLp
          (blockBitsEquiv m n (Function.update Y b₀ z)) =
        if (∀ b, b ∉ b₀ :: l → Y b = X b) ∧ z = X b₀
        then ∏ b ∈ l.toFinset, (U b (ket (X b))).ofLp (Y b) else 0 := fun z ↦ by
      rw [ih hl' (blockBitsEquiv m n (Function.update Y b₀ z)), Equiv.symm_apply_apply]
      have hprod :
          (∏ b ∈ l.toFinset, (U b (ket (X b))).ofLp (Function.update Y b₀ z b)) =
            ∏ b ∈ l.toFinset, (U b (ket (X b))).ofLp (Y b) :=
        Finset.prod_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (fun heq : b = b₀ ↦ hb₀ (heq ▸ List.mem_toFinset.mp hb))]
      split_ifs with h1 h2 h3
      · exact hprod
      · exact absurd ((hcond z).mp h1) h2
      · exact absurd ((hcond z).mpr h3) h1
      · rfl
    by_cases houter : ∀ b, b ∉ b₀ :: l → Y b = X b
    · have hvec :
          (WithLp.toLp 2 fun z ↦
            (blockLiftList U l (ket (blockBitsEquiv m n X))).ofLp
              (blockBitsEquiv m n (Function.update Y b₀ z)) : QubitSpace n) =
          (∏ b ∈ l.toFinset, (U b (ket (X b))).ofLp (Y b)) • ket (X b₀) := by
        ext z; rw [hslice z]; split_ifs with h
        · simp [h.2]
        · simp [show z ≠ X b₀ from fun heq ↦ h ⟨houter, heq⟩]
      rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul, List.toFinset_cons,
        Finset.prod_insert (List.mem_toFinset.not.mpr hb₀)]
      split_ifs; ring
    · have hvec :
          (WithLp.toLp 2 fun z ↦
            (blockLiftList U l (ket (blockBitsEquiv m n X))).ofLp
              (blockBitsEquiv m n (Function.update Y b₀ z)) : QubitSpace n) = 0 := by
        ext z; rw [hslice z]; split_ifs with h
        · exact absurd h.1 houter
        · rfl
      rw [hvec, map_zero, PiLp.zero_apply]; split_ifs; rfl

/-- Factorization of `productLiftOp U` as the ordered composition of single-block lifts
`blockLiftOp b (U b)` over `List.finRange m`. -/
theorem productLiftOp_eq_foldr {m n : ℕ} (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) :
    productLiftOp U =
      ((List.finRange m).map (fun b ↦ blockLiftOp b (U b))).foldr LinearMap.comp LinearMap.id := by
  change productLiftOp U = blockLiftList U (List.finRange m)
  have hket : ∀ X : Fin m → Fin n → Bool,
      productLiftOp U (ket (blockBitsEquiv m n X)) =
        blockLiftList U (List.finRange m) (ket (blockBitsEquiv m n X)) := fun X ↦ by
    ext y
    rw [blockLiftList_ket_of_nodup U (List.finRange m) (List.nodup_finRange m) X y]
    have hmem : ∀ b : Fin m, b ∈ List.finRange m := List.mem_finRange
    have htoFinset : (List.finRange m).toFinset = Finset.univ := by ext b; simp
    simp only [hmem, not_true_eq_false, IsEmpty.forall_iff, htoFinset, productLiftOp_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single X]
      · simp
      · intro X' _ hne
        simp [ket_apply, show blockBitsEquiv m n X' ≠ blockBitsEquiv m n X from
          fun heq ↦ hne ((blockBitsEquiv m n).injective heq)]
      · intro hnot; exact absurd (Finset.mem_univ X) hnot
    · exact absurd (fun _ ↦ True.intro) h
  ext ψ y
  have hψ : ψ = ∑ X : Fin m → Fin n → Bool,
      ψ.ofLp (blockBitsEquiv m n X) • ket (blockBitsEquiv m n X) := by
    ext y'
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single ((blockBitsEquiv m n).symm y')]
    · simp
    · intro X' _ hne
      simp [show y' ≠ blockBitsEquiv m n X' from fun h ↦ hne (by rw [h, Equiv.symm_apply_apply])]
    · intro hnot; exact absurd (Finset.mem_univ ((blockBitsEquiv m n).symm y')) hnot
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  simp_rw [map_sum, map_smul, hket]

/-- Computational-basis matrix elements of `productLiftOp U` factor as the product of single-block
matrix elements. -/
theorem inner_ket_productLiftOp_ket {m n : ℕ}
    (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) (x y : Fin (m * n) → Bool) :
    ⟪ket x, productLiftOp U (ket y)⟫_ℂ =
      ∏ b : Fin m,
        ⟪ket ((blockBitsEquiv m n).symm x b), U b (ket ((blockBitsEquiv m n).symm y b))⟫_ℂ := by
  rw [inner_ket_left, productLiftOp_apply]
  have hsum :
      (∑ X : Fin m → Fin n → Bool,
        (∏ b : Fin m, (U b (ket (X b))).ofLp ((blockBitsEquiv m n).symm x b)) *
          (ket y).ofLp (blockBitsEquiv m n X)) =
      ∏ b : Fin m, (U b (ket ((blockBitsEquiv m n).symm y b))).ofLp
        ((blockBitsEquiv m n).symm x b) := by
    rw [Finset.sum_eq_single ((blockBitsEquiv m n).symm y)]
    · simp
    · intro X _ hne
      simp [ket_apply, show blockBitsEquiv m n X ≠ y from fun h ↦ hne (by simp [← h])]
    · intro hnot; exact absurd (Finset.mem_univ ((blockBitsEquiv m n).symm y)) hnot
  rw [hsum]
  exact Finset.prod_congr rfl fun b _ ↦ (inner_ket_left _ _).symm

/-- Multi-register one-hot matrix elements of `productLiftOp U` factor as the product of
single-register one-hot matrix elements. -/
theorem inner_productOneHotKet_productLiftOp {m n : ℕ}
    (U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n) (x y : Fin m → Fin n) :
    ⟪productOneHotKet x, productLiftOp U (productOneHotKet y)⟫_ℂ =
      ∏ b : Fin m, ⟪qubitOneHotKet (x b), U b (qubitOneHotKet (y b))⟫_ℂ := by
  rw [productOneHotKet_def, productOneHotKet_def, inner_ket_productLiftOp_ket]
  exact Finset.prod_congr rfl fun b _ ↦ by simp [qubitOneHotKet_def]

private lemma inner_blockLiftList {m n : ℕ}
    {U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ b ψ φ, ⟪U b ψ, U b φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (l : List (Fin m))
    (ψ φ : QubitSpace (m * n)) :
    ⟪blockLiftList U l ψ, blockLiftList U l φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction l with
  | nil => simp [blockLiftList]
  | cons b l ih =>
    rw [blockLiftList_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      inner_blockLiftOp b (hU b), ih]

/-- If every single-register operator $U_b$ preserves inner products on `QubitSpace n`, then
`productLiftOp U` preserves inner products on `QubitSpace (m * n)`. -/
theorem inner_productLiftOp {m n : ℕ}
    {U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ b ψ φ, ⟪U b ψ, U b φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ φ : QubitSpace (m * n)) :
    ⟪productLiftOp U ψ, productLiftOp U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [productLiftOp_eq_foldr]; exact inner_blockLiftList hU (List.finRange m) ψ φ

private lemma blockLiftOp_productOneHotKet_of_mem {m n : ℕ} (b : Fin m)
    {U : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (x : Fin m → Fin n) :
    blockLiftOp b U (productOneHotKet x) =
      ∑ r : Fin n,
        (U (qubitOneHotKet (x b))).ofLp (oneHotBits n r) •
          productOneHotKet (Function.update x b r) := by
  have hmem : U (qubitOneHotKet (x b)) ∈ fixedWeightSubspace n 1 :=
    hU (qubitOneHotKet_mem_fixedWeightSubspace (x b))
  ext y
  rw [blockLiftOp_apply]
  set Y : Fin m → Fin n → Bool := (blockBitsEquiv m n).symm y
  have hvec :
      (WithLp.toLp 2 fun z ↦
        (productOneHotKet x).ofLp (blockBitsEquiv m n (Function.update Y b z)) : QubitSpace n) =
      if ∀ b', b' ≠ b → Y b' = oneHotBits n (x b') then qubitOneHotKet (x b) else 0 := by
    ext z
    split_ifs with hother
    · have heq : blockBitsEquiv m n (Function.update Y b z) = productOneHotBits x ↔
          z = oneHotBits n (x b) := by
        rw [productOneHotBits_def, (blockBitsEquiv m n).injective.eq_iff, funext_iff]
        refine ⟨fun h ↦ by simpa using h b, fun hz b' ↦ ?_⟩
        by_cases hb' : b' = b
        · subst hb'; simpa using hz
        · rw [Function.update_of_ne hb']; exact hother b' hb'
      simp [productOneHotKet_apply, qubitOneHotKet_apply, heq]
    · simp only [productOneHotKet_apply, PiLp.zero_apply]
      simp [show blockBitsEquiv m n (Function.update Y b z) ≠ productOneHotBits x from fun heq ↦
        hother fun b' hb' ↦ by
          simpa [Function.update_of_ne hb', productOneHotBits_def] using
            congrFun ((blockBitsEquiv m n).injective heq) b']
  rw [hvec]
  split_ifs with hother
  · by_cases hyb : qubitBitWeight (Y b) = 1
    · obtain ⟨r₀, hr₀⟩ := exists_oneHotBits_of_qubitBitWeight_eq_one hyb
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        productOneHotKet_apply]
      have hsum :
          (∑ r : Fin n, (U (qubitOneHotKet (x b))).ofLp (oneHotBits n r) *
            (if y = productOneHotBits (Function.update x b r) then 1 else 0)) =
          (U (qubitOneHotKet (x b))).ofLp (oneHotBits n r₀) := by
        rw [Finset.sum_eq_single r₀]
        · have hyr : y = productOneHotBits (Function.update x b r₀) := by
            apply (blockBitsEquiv m n).symm.injective; funext b'
            by_cases hb' : b' = b
            · subst hb'; simpa [productOneHotBits_def] using hr₀
            · simpa [productOneHotBits_def, Function.update_of_ne hb'] using hother b' hb'
          simp [hyr]
        · intro r _ hr
          simp [show y ≠ productOneHotBits (Function.update x b r) from fun heq ↦
            hr (oneHotBits_injective n (show oneHotBits n r = oneHotBits n r₀ by
              simpa [Y, hr₀, productOneHotBits_def] using
                (congrFun (congrArg (blockBitsEquiv m n).symm heq) b).symm))]
        · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
      rw [hsum, hr₀]
    · rw [(mem_fixedWeightSubspace_iff n 1 _).mp hmem (Y b) hyb]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        productOneHotKet_apply]
      refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      simp [show y ≠ productOneHotBits (Function.update x b r) from fun heq ↦ hyb <| by
        rw [show Y b = oneHotBits n r by
          simpa [Y, productOneHotBits_def] using
            congrFun (congrArg (blockBitsEquiv m n).symm heq) b, qubitBitWeight_oneHotBits]]
  · simp only [map_zero, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, productOneHotKet_apply]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    simp [show y ≠ productOneHotBits (Function.update x b r) from fun heq ↦ hother fun b' hb' ↦ by
      simpa [Y, productOneHotBits_def, Function.update_of_ne hb'] using
        congrFun (congrArg (blockBitsEquiv m n).symm heq) b']

/-- If $U$ preserves `fixedWeightSubspace n 1`, then `blockLiftOp b U` preserves
`productOneHotSubspace m n`. -/
theorem blockLiftOp_mapsTo_productOneHotSubspace {m n : ℕ} (b : Fin m)
    {U : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) :
    Set.MapsTo (blockLiftOp b U) (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    rw [blockLiftOp_productOneHotKet_of_mem b hU x]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (productOneHotKet_mem_productOneHotSubspace _)
  | zero => simp
  | add u v _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
  | smul c u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ _ ihu

private lemma blockLiftList_mapsTo_productOneHotSubspace {m n : ℕ}
    {U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ b : Fin m, Set.MapsTo (U b) (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (l : List (Fin m)) :
    Set.MapsTo (blockLiftList U l) (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  induction l with
  | nil => intro ψ hψ; simpa [blockLiftList] using hψ
  | cons b l ih =>
    intro ψ hψ; rw [blockLiftList_cons, LinearMap.comp_apply]
    exact blockLiftOp_mapsTo_productOneHotSubspace b (hU b) (ih hψ)

/-- If each single-register operator $U_b$ maps `fixedWeightSubspace n 1` into itself, then
`productLiftOp U` maps `productOneHotSubspace m n` into itself. -/
theorem productLiftOp_mapsTo_productOneHotSubspace {m n : ℕ}
    {U : Fin m → QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ b : Fin m, Set.MapsTo (U b) (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) :
    Set.MapsTo (productLiftOp U) (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  rw [productLiftOp_eq_foldr]; exact blockLiftList_mapsTo_productOneHotSubspace hU (List.finRange m)

/-- Concrete $(m, n) = (2, 3)$ witness on `QubitSpace 6`: `productUniformOneHotState 2 3` is a
normalized state in `productOneHotSubspace 2 3`, and distinct multi-register one-hot kets are
orthogonal. -/
theorem witness_productUniformOneHotState_two_three :
    IsNormalizedState (productUniformOneHotState 2 3) ∧
      productUniformOneHotState 2 3 ∈ productOneHotSubspace 2 3 ∧
      ⟪productOneHotKet (fun _ : Fin 2 ↦ (0 : Fin 3)),
        productOneHotKet (fun b : Fin 2 ↦ if b = 0 then 0 else 1)⟫_ℂ = 0 :=
  ⟨isNormalizedState_productUniformOneHotState (by omega),
   productUniformOneHotState_mem 2 3,
   inner_productOneHotKet_of_ne (fun h ↦ by have h1 := congrFun h 1; simp at h1)⟩

end MultiRegisterProductSpace

end QuantumInformation
