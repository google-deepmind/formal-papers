module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Monoid

/-!
# Periodic Two-Dimensional Convolution and Rectified Power Units

This module provides paper-independent foundations for two-dimensional periodic "same" discrete
convolutions, multichannel convolutional layers, kernel zero-padding embeddings, and Rectified
Power Unit (`RePU`) / `LeakyReLU` algebraic decompositions:

1. **Periodic index wrapping & padding**: `NeuralNetwork.conv2DWrapIndex` and
   `NeuralNetwork.conv2DPadPeriodic` map coordinates of a `(2 * r + 1) × (2 * r + 1)` stencil
   into a periodic `p × p` grid (`[NeZero p]`).
2. **2D periodic "same" convolution**: `NeuralNetwork.conv2DSame` computes the discrete
   cross-correlation `(K * U) i j = ∑ a, ∑ b, K a b * U (wrap i r a) (wrap j r b)`, together with
   linearity, `1 × 1` scaling (`r = 0`), centered kernel embedding (`embedKernel2D` for `r ≤ r'`),
   periodic translation equivariance, and `ContDiff ℝ n` smoothness.
3. **Multichannel 2D convolution & biases**: `NeuralNetwork.ChannelTensor2D`,
   `NeuralNetwork.FilterTensor2D`, `NeuralNetwork.conv2DMultiSame`,
   `NeuralNetwork.addChannelBias`, and `NeuralNetwork.actChannelTensor`, with entrywise
   characterizations, linearity, and `ContDiff ℝ n` regularity.
4. **Activation identities**: `NeuralNetwork.repu` (`RePU q`) and `NeuralNetwork.leakyRelu`,
   including the polynomial decomposition `x ^ q = repu q x + (-1) ^ q * repu q (-x)` and
   `leakyRelu a x - leakyRelu a (-x) = (1 + a) * x`.

## Main declarations

- Periodic indexing & padding: `NeuralNetwork.conv2DWrapIndex`,
  `NeuralNetwork.conv2DWrapIndex_def`, `NeuralNetwork.conv2DWrapIndex_zero_radius`,
  `NeuralNetwork.conv2DWrapIndex_center`, `NeuralNetwork.conv2DWrapIndex_embed`,
  `NeuralNetwork.conv2DWrapIndex_add_left`, `NeuralNetwork.conv2DPadPeriodic`,
  `NeuralNetwork.conv2DPadPeriodic_def`, `NeuralNetwork.conv2DPadPeriodic_apply`,
  `NeuralNetwork.conv2DPadPeriodic_center`.
- Single-channel 2D convolution: `NeuralNetwork.conv2DSame`, `NeuralNetwork.conv2DSame_def`,
  `NeuralNetwork.conv2DSame_apply`, `NeuralNetwork.conv2DSame_zero_left`,
  `NeuralNetwork.conv2DSame_zero_right`, `NeuralNetwork.conv2DSame_add_left`,
  `NeuralNetwork.conv2DSame_add_right`, `NeuralNetwork.conv2DSame_sub_left`,
  `NeuralNetwork.conv2DSame_sub_right`, `NeuralNetwork.conv2DSame_neg_left`,
  `NeuralNetwork.conv2DSame_neg_right`, `NeuralNetwork.conv2DSame_smul_left`,
  `NeuralNetwork.conv2DSame_smul_right`, `NeuralNetwork.conv2DSame_one_by_one`,
  `NeuralNetwork.embedKernel2D`, `NeuralNetwork.embedKernel2D_apply`,
  `NeuralNetwork.conv2DSame_embedKernel2D`, `NeuralNetwork.conv2DSame_shift`,
  `NeuralNetwork.continuous_conv2DSame`, `NeuralNetwork.contDiff_conv2DSame`.
- Multichannel 2D convolution: `NeuralNetwork.ChannelTensor2D`, `NeuralNetwork.FilterTensor2D`,
  `NeuralNetwork.conv2DMultiSame`, `NeuralNetwork.conv2DMultiSame_def`,
  `NeuralNetwork.conv2DMultiSame_apply`, `NeuralNetwork.conv2DMultiSame_zero_left`,
  `NeuralNetwork.conv2DMultiSame_zero_right`, `NeuralNetwork.conv2DMultiSame_add_left`,
  `NeuralNetwork.conv2DMultiSame_add_right`, `NeuralNetwork.conv2DMultiSame_smul_left`,
  `NeuralNetwork.conv2DMultiSame_smul_right`, `NeuralNetwork.continuous_conv2DMultiSame`,
  `NeuralNetwork.contDiff_conv2DMultiSame`, `NeuralNetwork.addChannelBias`,
  `NeuralNetwork.addChannelBias_apply`, `NeuralNetwork.actChannelTensor`,
  `NeuralNetwork.actChannelTensor_apply`.
- Activation functions & witnesses: `NeuralNetwork.repu`, `NeuralNetwork.repu_def`,
  `NeuralNetwork.repu_zero`, `NeuralNetwork.repu_one`, `NeuralNetwork.repu_nonneg`,
  `NeuralNetwork.repu_eq_pow_of_nonneg`, `NeuralNetwork.repu_eq_zero_of_nonpos`,
  `NeuralNetwork.pow_eq_repu_add_neg`, `NeuralNetwork.leakyRelu`, `NeuralNetwork.leakyRelu_def`,
  `NeuralNetwork.leakyRelu_sub_neg`, `NeuralNetwork.exists_conv2d_laplacian_witness`.

## References

* Elena Celledoni, James Jackaman, Davide Murari, Brynjulf Owren, *Predictions Based on Pixel
  Data: Insights from PDEs and Finite Differences*, arXiv:2305.00723 (2023) (source licensed
  under CC BY 4.0).
-/

open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace NeuralNetwork

/-! ### Periodic Index Wrapping and Padding -/

section PeriodicIndex

/-- Periodic wraparound index on `Fin p` (`[NeZero p]`) for a centered window of radius `r`,
mapping `(i, a) : Fin p × Fin (2 * r + 1)` to `(i + a - r) mod p`. -/
def conv2DWrapIndex {p : ℕ} [NeZero p] (i : Fin p) (r : ℕ) (a : Fin (2 * r + 1)) : Fin p :=
  ⟨(((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ)).toNat, by
    have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hmod_nonneg : 0 ≤ ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hp)
    have hmod_lt : ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ hp
    omega⟩

lemma conv2DWrapIndex_def {p : ℕ} [NeZero p] (i : Fin p) (r : ℕ) (a : Fin (2 * r + 1)) :
    conv2DWrapIndex i r a =
      ⟨(((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ)).toNat, by
        have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
        have hmod_nonneg : 0 ≤ ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hp)
        have hmod_lt : ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) < (p : ℤ) :=
          Int.emod_lt_of_pos _ hp
        omega⟩ :=
  rfl

/-- For radius `r = 0` (`1 × 1` window), periodic wrapping is the identity on `Fin p`. -/
@[simp, grind =]
theorem conv2DWrapIndex_zero_radius {p : ℕ} [NeZero p] (i : Fin p) (a : Fin 1) :
    conv2DWrapIndex i 0 a = i := by
  ext
  have ha : a.val = 0 := by omega
  have hi : (i.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr i.isLt
  have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg i.val
  have hmod : ((i.val : ℤ) + (a.val : ℤ) - (0 : ℕ)) % (p : ℤ) = (i.val : ℤ) := by
    rw [ha]
    simpa using Int.emod_eq_of_lt hi0 hi
  simp only [conv2DWrapIndex_def, hmod, Int.toNat_natCast]

/-- Evaluating `conv2DWrapIndex` at the center index `r` returns `i`. -/
@[simp, grind =]
theorem conv2DWrapIndex_center {p : ℕ} [NeZero p] (i : Fin p) (r : ℕ) :
    conv2DWrapIndex i r ⟨r, by omega⟩ = i := by
  ext
  have hi : (i.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr i.isLt
  have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg i.val
  have hmod : ((i.val : ℤ) + (r : ℤ) - (r : ℤ)) % (p : ℤ) = (i.val : ℤ) := by
    simpa using Int.emod_eq_of_lt hi0 hi
  simp only [conv2DWrapIndex_def, hmod, Int.toNat_natCast]

/-- Shifting a window index `a : Fin (2 * r + 1)` by `r' - r` (`r ≤ r'`) preserves the
wrapped coordinate. -/
theorem conv2DWrapIndex_embed {p : ℕ} [NeZero p] (i : Fin p) {r r' : ℕ} (hr : r ≤ r')
    (a : Fin (2 * r + 1)) :
    conv2DWrapIndex i r' ⟨a.val + (r' - r), by omega⟩ = conv2DWrapIndex i r a := by
  ext
  have hdiff :
      ((i.val : ℤ) + ((a.val + (r' - r) : ℕ) : ℤ) - (r' : ℤ)) =
        (i.val : ℤ) + (a.val : ℤ) - (r : ℤ) := by
    omega
  simp only [conv2DWrapIndex_def, hdiff]

/-- Periodic wrapping commutes with `Fin p` translation `i ↦ i + s`. -/
theorem conv2DWrapIndex_add_left {p : ℕ} [NeZero p] (i s : Fin p) (r : ℕ)
    (a : Fin (2 * r + 1)) :
    conv2DWrapIndex (i + s) r a = conv2DWrapIndex i r a + s := by
  ext
  have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hmod_nonneg : 0 ≤ ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hp)
  have hmod_nonneg' : 0 ≤ (((i + s).val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hp)
  have h1 : (((i + s).val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) =
      (((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) + (s.val : ℤ)) % (p : ℤ) := by
    have hfin : ((i + s).val : ℤ) = ((i.val : ℤ) + (s.val : ℤ)) % (p : ℤ) := by
      simp [Fin.val_add, Int.natCast_emod]
    rw [hfin, show ((i.val : ℤ) + (s.val : ℤ)) % (p : ℤ) + (a.val : ℤ) - (r : ℤ) =
        ((i.val : ℤ) + (s.val : ℤ)) % (p : ℤ) + ((a.val : ℤ) - (r : ℤ)) by ring,
      Int.emod_add_emod]
    have hrearr : (i.val : ℤ) + (s.val : ℤ) + ((a.val : ℤ) - (r : ℤ)) =
        ((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) + (s.val : ℤ) := by ring
    rw [hrearr, Int.emod_add_emod]
  have hlhs : (((conv2DWrapIndex (i + s) r a).val : ℕ) : ℤ) =
      (((i + s).val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) := by
    simp only [conv2DWrapIndex_def, Int.toNat_of_nonneg hmod_nonneg']
  have hrhs : (((conv2DWrapIndex i r a + s).val : ℕ) : ℤ) =
      (((i.val : ℤ) + (a.val : ℤ) - (r : ℤ)) % (p : ℤ) + (s.val : ℤ)) % (p : ℤ) := by
    simp only [conv2DWrapIndex_def, Fin.val_add, Int.natCast_emod, Int.natCast_add,
      Int.toNat_of_nonneg hmod_nonneg]
  exact Int.ofNat.inj (hlhs.trans (h1.trans hrhs.symm))

/-- Periodic border padding of a `p × p` matrix `U` by `r` rows and `r` columns on every side,
producing a `(p + 2 * r) × (p + 2 * r)` matrix. -/
def conv2DPadPeriodic {R : Type*} {p : ℕ} [NeZero p] (r : ℕ) (U : Matrix (Fin p) (Fin p) R) :
    Matrix (Fin (p + 2 * r)) (Fin (p + 2 * r)) R :=
  Matrix.of fun i j ↦
    U ⟨(i.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
      ⟨(j.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

lemma conv2DPadPeriodic_def {R : Type*} {p : ℕ} [NeZero p] (r : ℕ)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DPadPeriodic r U =
      Matrix.of fun i j ↦
        U ⟨(i.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
          ⟨(j.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ :=
  rfl

@[simp, grind =]
lemma conv2DPadPeriodic_apply {R : Type*} {p : ℕ} [NeZero p] (r : ℕ)
    (U : Matrix (Fin p) (Fin p) R) (i j : Fin (p + 2 * r)) :
    conv2DPadPeriodic r U i j =
      U ⟨(i.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
        ⟨(j.val + (p - r % p)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ :=
  rfl

/-- The interior `p × p` block starting at `(r, r)` of `conv2DPadPeriodic r U` equals `U`. -/
theorem conv2DPadPeriodic_center {R : Type*} {p : ℕ} [NeZero p] (r : ℕ)
    (U : Matrix (Fin p) (Fin p) R) (i j : Fin p) :
    conv2DPadPeriodic r U ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩ = U i j := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmod_le : r % p ≤ p := Nat.le_of_lt (Nat.mod_lt r hp)
  have hdiv : p * (r / p) + r % p = r := Nat.div_add_mod r p
  have hidx (k : Fin p) : (k.val + r + (p - r % p)) % p = k.val := by
    have hsplit : k.val + r + (p - r % p) = k.val + (r / p + 1) * p := by
      have hmul : (r / p + 1) * p = p * (r / p) + p := by ring
      omega
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  simp only [conv2DPadPeriodic_apply, hidx]

end PeriodicIndex

/-! ### Single-Channel Periodic 2D Same Convolution -/

section Conv2DSame

/-- Two-dimensional periodic "same" cross-correlation of a `(2 * r + 1) × (2 * r + 1)` filter
kernel `K` with a `p × p` matrix `U` (`[NeZero p]`). -/
def conv2DSame {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j ↦
    ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
      K a b * U (conv2DWrapIndex i r a) (conv2DWrapIndex j r b)

lemma conv2DSame_def {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame K U =
      Matrix.of fun i j ↦
        ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
          K a b * U (conv2DWrapIndex i r a) (conv2DWrapIndex j r b) :=
  rfl

@[simp, grind =]
lemma conv2DSame_apply {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) (i j : Fin p) :
    conv2DSame K U i j =
      ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
        K a b * U (conv2DWrapIndex i r a) (conv2DWrapIndex j r b) :=
  rfl

@[simp, grind =]
theorem conv2DSame_zero_left {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (0 : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) U = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem conv2DSame_zero_right {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) :
    conv2DSame K (0 : Matrix (Fin p) (Fin p) R) = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem conv2DSame_add_left {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K₁ K₂ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (K₁ + K₂) U = conv2DSame K₁ U + conv2DSame K₂ U := by
  ext i j
  simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem conv2DSame_add_right {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U₁ U₂ : Matrix (Fin p) (Fin p) R) :
    conv2DSame K (U₁ + U₂) = conv2DSame K U₁ + conv2DSame K U₂ := by
  ext i j
  simp [mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem conv2DSame_sub_left {R : Type*} [Ring R] {p r : ℕ} [NeZero p]
    (K₁ K₂ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (K₁ - K₂) U = conv2DSame K₁ U - conv2DSame K₂ U := by
  ext i j
  simp [sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem conv2DSame_sub_right {R : Type*} [Ring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U₁ U₂ : Matrix (Fin p) (Fin p) R) :
    conv2DSame K (U₁ - U₂) = conv2DSame K U₁ - conv2DSame K U₂ := by
  ext i j
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem conv2DSame_neg_left {R : Type*} [Ring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (-K) U = -conv2DSame K U := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem conv2DSame_neg_right {R : Type*} [Ring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame K (-U) = -conv2DSame K U := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem conv2DSame_smul_left {R : Type*} [CommSemiring R] {p r : ℕ} [NeZero p]
    (c : R) (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (c • K) U = c • conv2DSame K U := by
  ext i j
  simp [mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem conv2DSame_smul_right {R : Type*} [CommSemiring R] {p r : ℕ} [NeZero p]
    (c : R) (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame K (c • U) = c • conv2DSame K U := by
  ext i j
  simp [mul_left_comm, Finset.mul_sum]

/-- A `1 × 1` periodic convolution (`r = 0`) scales `U` entrywise by `K 0 0`. -/
@[simp, grind =]
theorem conv2DSame_one_by_one {R : Type*} [CommSemiring R] {p : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * 0 + 1)) (Fin (2 * 0 + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame K U = K 0 0 • U := by
  ext i j
  simp

/-- Embeds a `(2 * r + 1) × (2 * r + 1)` filter kernel into the center of a larger
`(2 * r' + 1) × (2 * r' + 1)` kernel (`r ≤ r'`) by zero-padding the outer border. -/
def embedKernel2D {R : Type*} [Zero R] {r r' : ℕ} (hr : r ≤ r')
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) :
    Matrix (Fin (2 * r' + 1)) (Fin (2 * r' + 1)) R :=
  Matrix.of fun a' b' ↦
    if ha : r' - r ≤ a'.val ∧ a'.val ≤ r' + r then
      if hb : r' - r ≤ b'.val ∧ b'.val ≤ r' + r then
        K ⟨a'.val - (r' - r), by omega⟩ ⟨b'.val - (r' - r), by omega⟩
      else 0
    else 0

@[simp, grind =]
lemma embedKernel2D_apply {R : Type*} [Zero R] {r r' : ℕ} (hr : r ≤ r')
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (a' b' : Fin (2 * r' + 1)) :
    embedKernel2D hr K a' b' =
      if ha : r' - r ≤ a'.val ∧ a'.val ≤ r' + r then
        if hb : r' - r ≤ b'.val ∧ b'.val ≤ r' + r then
          K ⟨a'.val - (r' - r), by omega⟩ ⟨b'.val - (r' - r), by omega⟩
        else 0
      else 0 :=
  rfl

private def embedKernelIdx {r r' : ℕ} (hr : r ≤ r') (a : Fin (2 * r + 1)) :
    Fin (2 * r' + 1) :=
  ⟨a.val + (r' - r), by omega⟩

private lemma embedKernelIdx_injective {r r' : ℕ} (hr : r ≤ r') :
    Function.Injective (embedKernelIdx hr) := by
  intro a₁ a₂ h
  ext
  have hv := congrArg Fin.val h
  dsimp [embedKernelIdx] at hv
  omega

private lemma embedKernel2D_center {R : Type*} [Zero R] {r r' : ℕ} (hr : r ≤ r')
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) (a b : Fin (2 * r + 1)) :
    embedKernel2D hr K (embedKernelIdx hr a) (embedKernelIdx hr b) = K a b := by
  rw [embedKernel2D_apply]
  split_ifs with h₁ h₂
  · congr 1 <;> ext <;> dsimp [embedKernelIdx] <;> omega
  · exfalso; apply h₂; dsimp [embedKernelIdx]; omega
  · exfalso; apply h₁; dsimp [embedKernelIdx]; omega

private lemma embedKernel2D_eq_zero_of_not_left {R : Type*} [Zero R] {r r' : ℕ} (hr : r ≤ r')
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) {a' : Fin (2 * r' + 1)}
    (ha : ¬(r' - r ≤ a'.val ∧ a'.val ≤ r' + r)) (b' : Fin (2 * r' + 1)) :
    embedKernel2D hr K a' b' = 0 := by
  rw [embedKernel2D_apply]
  split_ifs
  rfl

private lemma embedKernel2D_eq_zero_of_not_right {R : Type*} [Zero R] {r r' : ℕ} (hr : r ≤ r')
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R) (a' : Fin (2 * r' + 1))
    {b' : Fin (2 * r' + 1)} (hb : ¬(r' - r ≤ b'.val ∧ b'.val ≤ r' + r)) :
    embedKernel2D hr K a' b' = 0 := by
  rw [embedKernel2D_apply]
  split_ifs <;> rfl

/-- Convolving with a zero-padded centered kernel `embedKernel2D hr K` produces the exact same
output as convolving with the original kernel `K`. -/
theorem conv2DSame_embedKernel2D {R : Type*} [Semiring R] {p r r' : ℕ} [NeZero p]
    (hr : r ≤ r') (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) :
    conv2DSame (embedKernel2D hr K) U = conv2DSame K U := by
  ext i j
  simp only [conv2DSame_apply]
  have houter :
      (∑ a' : Fin (2 * r' + 1), ∑ b' : Fin (2 * r' + 1),
        embedKernel2D hr K a' b' * U (conv2DWrapIndex i r' a') (conv2DWrapIndex j r' b')) =
      ∑ a : Fin (2 * r + 1), ∑ b' : Fin (2 * r' + 1),
        embedKernel2D hr K (embedKernelIdx hr a) b' *
          U (conv2DWrapIndex i r' (embedKernelIdx hr a)) (conv2DWrapIndex j r' b') := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embedKernelIdx hr)))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ embedKernelIdx_injective hr h)]
    · intro a' _ ha'
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at ha'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hnot : ¬(r' - r ≤ a'.val ∧ a'.val ≤ r' + r) := by
        rintro ⟨hlo, hhi⟩
        exact ha' ⟨a'.val - (r' - r), by omega⟩ (by ext; dsimp [embedKernelIdx]; omega)
      rw [embedKernel2D_eq_zero_of_not_left hr K hnot b', zero_mul]
  rw [houter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner :
      (∑ b' : Fin (2 * r' + 1),
        embedKernel2D hr K (embedKernelIdx hr a) b' *
          U (conv2DWrapIndex i r' (embedKernelIdx hr a)) (conv2DWrapIndex j r' b')) =
      ∑ b : Fin (2 * r + 1),
        embedKernel2D hr K (embedKernelIdx hr a) (embedKernelIdx hr b) *
          U (conv2DWrapIndex i r' (embedKernelIdx hr a))
            (conv2DWrapIndex j r' (embedKernelIdx hr b)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embedKernelIdx hr)))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ embedKernelIdx_injective hr h)]
    · intro b' _ hb'
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hb'
      have hnot : ¬(r' - r ≤ b'.val ∧ b'.val ≤ r' + r) := by
        rintro ⟨hlo, hhi⟩
        exact hb' ⟨b'.val - (r' - r), by omega⟩ (by ext; dsimp [embedKernelIdx]; omega)
      rw [embedKernel2D_eq_zero_of_not_right hr K _ hnot, zero_mul]
  rw [hinner]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [embedKernel2D_center]
  dsimp [embedKernelIdx]
  rw [conv2DWrapIndex_embed i hr a, conv2DWrapIndex_embed j hr b]

/-- Periodic 2D "same" convolution is equivariant under cyclic translations on `Fin p × Fin p`. -/
theorem conv2DSame_shift {R : Type*} [Semiring R] {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) R)
    (U : Matrix (Fin p) (Fin p) R) (s₁ s₂ : Fin p) (i j : Fin p) :
    conv2DSame K (Matrix.of fun x y ↦ U (x + s₁) (y + s₂)) i j =
      conv2DSame K U (i + s₁) (j + s₂) := by
  simp [conv2DSame_apply, conv2DWrapIndex_add_left]

/-- Single-channel 2D periodic convolution `U ↦ conv2DSame K U` is continuous on
`Matrix (Fin p) (Fin p) ℝ`. -/
theorem continuous_conv2DSame {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) :
    Continuous (conv2DSame (p := p) K) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [conv2DSame_apply]
  fun_prop

/-- Single-channel 2D periodic convolution `U ↦ conv2DSame K U` is `ContDiff ℝ n` for every
regularity order `n`. -/
theorem contDiff_conv2DSame {p r : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (conv2DSame (p := p) K) := by
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := conv2DSame K
        map_add' := conv2DSame_add_right K
        map_smul' := fun c U ↦ conv2DSame_smul_right c K U }
  exact L.contDiff

end Conv2DSame

/-! ### Multichannel 2D Convolution and Channel Biases -/

section MultiChannel

/-- A multichannel 2D feature tensor with `C` channels of spatial size `p × p`. -/
abbrev ChannelTensor2D (C p : ℕ) (R : Type*) := Fin C → Matrix (Fin p) (Fin p) R

/-- A fourth-order convolutional filter bank of shape `Co × Ci × k × k`. -/
abbrev FilterTensor2D (Co Ci k : ℕ) (R : Type*) := Fin Co → Fin Ci → Matrix (Fin k) (Fin k) R

/-- Multichannel periodic 2D "same" convolution mapping `U : ChannelTensor2D Ci p R` via
`K : FilterTensor2D Co Ci (2 * r + 1) R` to `ChannelTensor2D Co p R`. -/
def conv2DMultiSame {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) R)
    (U : ChannelTensor2D Ci p R) : ChannelTensor2D Co p R :=
  fun co ↦ ∑ ci : Fin Ci, conv2DSame (K co ci) (U ci)

lemma conv2DMultiSame_def {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) R) (U : ChannelTensor2D Ci p R) :
    conv2DMultiSame K U = fun co ↦ ∑ ci : Fin Ci, conv2DSame (K co ci) (U ci) :=
  rfl

@[simp, grind =]
lemma conv2DMultiSame_apply {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) R) (U : ChannelTensor2D Ci p R) (co : Fin Co) :
    conv2DMultiSame K U co = ∑ ci : Fin Ci, conv2DSame (K co ci) (U ci) :=
  rfl

@[simp, grind =]
theorem conv2DMultiSame_zero_left {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (U : ChannelTensor2D Ci p R) :
    conv2DMultiSame (0 : FilterTensor2D Co Ci (2 * r + 1) R) U = 0 := by
  ext co i j
  simp

@[simp, grind =]
theorem conv2DMultiSame_zero_right {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) R) :
    conv2DMultiSame K (0 : ChannelTensor2D Ci p R) = 0 := by
  ext co i j
  simp

@[simp, grind =]
theorem conv2DMultiSame_add_left {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K₁ K₂ : FilterTensor2D Co Ci (2 * r + 1) R) (U : ChannelTensor2D Ci p R) :
    conv2DMultiSame (K₁ + K₂) U = conv2DMultiSame K₁ U + conv2DMultiSame K₂ U := by
  ext co i j
  simp [Finset.sum_add_distrib]

@[simp, grind =]
theorem conv2DMultiSame_add_right {R : Type*} [Semiring R] {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) R) (U₁ U₂ : ChannelTensor2D Ci p R) :
    conv2DMultiSame K (U₁ + U₂) = conv2DMultiSame K U₁ + conv2DMultiSame K U₂ := by
  ext co i j
  simp [Finset.sum_add_distrib]

@[simp, grind =]
theorem conv2DMultiSame_smul_left {R : Type*} [CommSemiring R] {Co Ci p r : ℕ} [NeZero p]
    (c : R) (K : FilterTensor2D Co Ci (2 * r + 1) R) (U : ChannelTensor2D Ci p R) :
    conv2DMultiSame (c • K) U = c • conv2DMultiSame K U := by
  ext co i j
  simp [Matrix.sum_apply, Finset.mul_sum]

@[simp, grind =]
theorem conv2DMultiSame_smul_right {R : Type*} [CommSemiring R] {Co Ci p r : ℕ} [NeZero p]
    (c : R) (K : FilterTensor2D Co Ci (2 * r + 1) R) (U : ChannelTensor2D Ci p R) :
    conv2DMultiSame K (c • U) = c • conv2DMultiSame K U := by
  ext co i j
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Multichannel 2D periodic convolution is continuous on `ChannelTensor2D Ci p ℝ`. -/
theorem continuous_conv2DMultiSame {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) ℝ) :
    Continuous (conv2DMultiSame (p := p) K) := by
  refine continuous_pi fun co ↦ ?_
  simp only [conv2DMultiSame_apply]
  have hterm : ∀ ci : Fin Ci, Continuous (fun U : ChannelTensor2D Ci p ℝ ↦
      conv2DSame (K co ci) (U ci)) := fun ci ↦
    (continuous_conv2DSame (K co ci)).comp (continuous_apply ci)
  fun_prop

/-- Multichannel 2D periodic convolution is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_conv2DMultiSame {Co Ci p r : ℕ} [NeZero p]
    (K : FilterTensor2D Co Ci (2 * r + 1) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (conv2DMultiSame (p := p) K) := by
  let L : ChannelTensor2D Ci p ℝ →L[ℝ] ChannelTensor2D Co p ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := conv2DMultiSame K
        map_add' := conv2DMultiSame_add_right K
        map_smul' := fun c U ↦ conv2DMultiSame_smul_right c K U }
  exact L.contDiff

/-- Adds a constant per-channel scalar bias `b : Fin C → R` to every spatial entry of
`U : ChannelTensor2D C p R`. -/
def addChannelBias {R : Type*} [Add R] {C p : ℕ}
    (U : ChannelTensor2D C p R) (b : Fin C → R) : ChannelTensor2D C p R :=
  fun c ↦ Matrix.of fun i j ↦ U c i j + b c

@[simp, grind =]
lemma addChannelBias_apply {R : Type*} [Add R] {C p : ℕ}
    (U : ChannelTensor2D C p R) (b : Fin C → R) (c : Fin C) (i j : Fin p) :
    addChannelBias U b c i j = U c i j + b c :=
  rfl

/-- Applies a scalar activation function `σ : R → S` entrywise across all channels and spatial
locations of `U : ChannelTensor2D C p R`. -/
def actChannelTensor {R S : Type*} {C p : ℕ}
    (σ : R → S) (U : ChannelTensor2D C p R) : ChannelTensor2D C p S :=
  fun c ↦ Matrix.of fun i j ↦ σ (U c i j)

@[simp, grind =]
lemma actChannelTensor_apply {R S : Type*} {C p : ℕ}
    (σ : R → S) (U : ChannelTensor2D C p R) (c : Fin C) (i j : Fin p) :
    actChannelTensor σ U c i j = σ (U c i j) :=
  rfl

end MultiChannel

/-! ### Rectified Power Units and LeakyReLU Identities -/

section Activations

/-- Rectified Power Unit (`RePU`) of exponent `q : ℕ`, defined as `(relu x) ^ q`. -/
def repu (q : ℕ) (x : ℝ) : ℝ := (relu x) ^ q

lemma repu_def (q : ℕ) (x : ℝ) : repu q x = (relu x) ^ q := rfl

@[simp, grind =]
lemma repu_zero (x : ℝ) : repu 0 x = 1 := by
  simp [repu_def]

@[simp, grind =]
lemma repu_one (x : ℝ) : repu 1 x = relu x := by
  simp [repu_def]

lemma repu_nonneg (q : ℕ) (x : ℝ) : 0 ≤ repu q x :=
  pow_nonneg (relu_nonneg x) q

lemma repu_eq_pow_of_nonneg (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : repu q x = x ^ q := by
  simp [repu_def, relu_eq_self_of_nonneg hx]

lemma repu_eq_zero_of_nonpos {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ≤ 0) : repu q x = 0 := by
  simp [repu_def, relu_eq_zero_of_nonpos hx, zero_pow (Nat.ne_of_gt hq)]

/-- Exact polynomial decomposition of `x ^ q` via `RePU q` at `x` and `-x`:
`x ^ q = repu q x + (-1) ^ q * repu q (-x)` for every positive integer `q` and `x : ℝ`. -/
theorem pow_eq_repu_add_neg {q : ℕ} (hq : 0 < q) (x : ℝ) :
    x ^ q = repu q x + (-1 : ℝ) ^ q * repu q (-x) := by
  rcases le_total 0 x with hx | hx
  · have hneg : -x ≤ 0 := neg_nonpos.mpr hx
    rw [repu_eq_pow_of_nonneg q hx, repu_eq_zero_of_nonpos hq hneg, mul_zero, add_zero]
  · have hpos : 0 ≤ -x := neg_nonneg.mpr hx
    rw [repu_eq_zero_of_nonpos hq hx, repu_eq_pow_of_nonneg q hpos, zero_add, ← mul_pow]
    ring

/-- Leaky ReLU activation `max (a * x) x` with negative-slope parameter `a : ℝ`. -/
def leakyRelu (a x : ℝ) : ℝ := max (a * x) x

lemma leakyRelu_def (a x : ℝ) : leakyRelu a x = max (a * x) x := rfl

/-- Exact linear identity for `leakyRelu`:
`leakyRelu a x - leakyRelu a (-x) = (1 + a) * x` for all `a, x : ℝ`. -/
theorem leakyRelu_sub_neg (a x : ℝ) :
    leakyRelu a x - leakyRelu a (-x) = (1 + a) * x := by
  dsimp [leakyRelu]
  rcases le_total 0 x with hx | hx
  · rcases le_total (a * x) x with hax | hax
    · have h2 : -x ≤ a * (-x) := by linarith
      rw [max_eq_right hax, max_eq_left h2]
      ring
    · have h2 : a * (-x) ≤ -x := by linarith
      rw [max_eq_left hax, max_eq_right h2]
      ring
  · rcases le_total (a * x) x with hax | hax
    · have h2 : -x ≤ a * (-x) := by linarith
      rw [max_eq_right hax, max_eq_left h2]
      ring
    · have h2 : a * (-x) ≤ -x := by linarith
      rw [max_eq_left hax, max_eq_right h2]
      ring

end Activations

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete witness on a `3 × 3` periodic grid showing that the 5-point discrete Laplacian kernel
`K_Δ` annihilates constant matrices under `conv2DSame` and recovers exact second differences on a
Kronecker-delta impulse. -/
theorem exists_conv2d_laplacian_witness :
    ∃ (K : Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ)
      (U_const U_imp : Matrix (Fin 3) (Fin 3) ℝ),
      conv2DSame K U_const = 0 ∧
      conv2DSame K U_imp 1 1 = -4 ∧
      conv2DSame K U_imp 0 1 = 1 := by
  let K : Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ :=
    Matrix.of fun a b ↦
      if a = 1 ∧ b = 1 then -4
      else if (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ ((a = 0 ∨ a = 2) ∧ b = 1) then 1
      else 0
  let U_const : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 3
  let U_imp : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨K, U_const, U_imp, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, U_const, conv2DSame_apply, conv2DWrapIndex_def, Fin.sum_univ_three] <;>
      norm_num
  · simp [K, U_imp, conv2DSame_apply, conv2DWrapIndex_def, Fin.sum_univ_three]
  · simp [K, U_imp, conv2DSame_apply, conv2DWrapIndex_def, Fin.sum_univ_three]

end Witness

end NeuralNetwork
