module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Two-Dimensional Periodic Correlation, Perfect Arrays, and Aperiodic Array Correlation

Foundational correlation theory for complex $M \times N$ array codes modeled as matrices
`Matrix (Fin M) (Fin N) ℂ`:

1. **Cyclic shift on `Fin M`**: `PaperLib.Fin.cyclicShift` translates residue indices modulo $M$
   (when `[NeZero M]`) via `ZMod.finEquiv M`, avoiding unguarded zero-modulus defaults, together
   with its group action laws and permutation equivalence `PaperLib.Fin.cyclicShiftEquiv`.
2. **Two-dimensional periodic correlation and perfect arrays**:
   `PaperLib.Matrix.periodicCrossCorr2D`, `PaperLib.Matrix.periodicAutoCorr2D`, and
   `PaperLib.Matrix.IsPerfectArray`, capturing the periodic autocorrelation
   $\mathcal{P}(C)(\tau_1, \tau_2) = \sum_{i,j} C_{i,j}\,\overline{C_{i+\tau_1, j+\tau_2}}$ and
   impulse characterization $\mathcal{P}(C)(\tau_1, \tau_2) = MN\,\delta_{(\tau_1,\tau_2),(0,0)}$
   on $|\tau_1| < M$, $|\tau_2| < N$.
3. **Aperiodic correlation sums**: `PaperLib.Matrix.aperiodicCrossCorrSum` and
   `PaperLib.Matrix.aperiodicAutoCorrSum`, defining $\mathcal{C}(C_1, C_2)(\tau)$ uniformly over
   all integer shifts $\tau \in \mathbb{Z}$, with explicit shifted-window formulas for $\tau \ge 0$
   and $\tau < 0$, conjugate reflection symmetry, sesquilinearity, zero-lag Frobenius energy, row
   reindexing invariance, and entrywise norm bounds.

## Main declarations

* `PaperLib.Fin.cyclicShift`, `PaperLib.Fin.cyclicShiftEquiv`: modular index translation on
  `Fin M`.
* `PaperLib.Matrix.periodicCrossCorr2D`, `PaperLib.Matrix.periodicAutoCorr2D`,
  `PaperLib.Matrix.IsPerfectArray`, `PaperLib.Matrix.isPerfectArray_iff_forall_mod`:
  two-dimensional periodic correlation and perfect arrays.
* `PaperLib.Matrix.aperiodicCrossCorrSum`, `PaperLib.Matrix.aperiodicAutoCorrSum`,
  `PaperLib.Matrix.aperiodicCrossCorrSum_of_nonneg`,
  `PaperLib.Matrix.aperiodicCrossCorrSum_of_neg`, `PaperLib.Matrix.aperiodicCrossCorrSum_neg`,
  `PaperLib.Matrix.aperiodicAutoCorrSum_zero`: aperiodic array cross-correlation and
  autocorrelation sums.

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A New Construction of Optimal
  Symmetrical ZCCS*, arXiv:2405.16048 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * star b‖ ≤ 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_mul ha hb (norm_nonneg b) zero_le_one).trans_eq (one_mul 1)

end PrivateHelpers

/-! ### Cyclic Index Shifts on `Fin M` -/

namespace PaperLib.Fin

section CyclicShift

variable {M : ℕ} [NeZero M]

/-- Cyclic shift of `i : Fin M` by an integer offset `τ : ℤ` modulo `M`. -/
def cyclicShift (i : Fin M) (τ : ℤ) : Fin M :=
  (ZMod.finEquiv M).symm (ZMod.finEquiv M i + (τ : ZMod M))

/-- Definitional formula for `PaperLib.Fin.cyclicShift`. -/
theorem cyclicShift_def (i : Fin M) (τ : ℤ) :
    cyclicShift i τ = (ZMod.finEquiv M).symm (ZMod.finEquiv M i + (τ : ZMod M)) := by rfl

/-- Applying `ZMod.finEquiv M` to a cyclic shift adds `(τ : ZMod M)`. -/
@[grind =]
theorem zmodFinEquiv_cyclicShift (i : Fin M) (τ : ℤ) :
    ZMod.finEquiv M (cyclicShift i τ) = ZMod.finEquiv M i + (τ : ZMod M) := by
  rw [cyclicShift_def, RingEquiv.apply_symm_apply]

/-- Casting `PaperLib.Fin.cyclicShift i τ` to `ZMod M` yields `(i : ZMod M) + (τ : ZMod M)`. -/
@[simp]
theorem natCast_cyclicShift (i : Fin M) (τ : ℤ) :
    ((cyclicShift i τ : ℕ) : ZMod M) = (i : ZMod M) + (τ : ZMod M) := by
  have hcast : ∀ x : Fin M, ((x : ℕ) : ZMod M) = ZMod.finEquiv M x := by
    rcases M with _ | n
    · exact (NeZero.ne 0 rfl).elim
    · intro x
      exact @ZMod.natCast_zmod_val (n + 1) _ x
  rw [hcast, hcast, zmodFinEquiv_cyclicShift]

/-- Cyclic shift by `0` is the identity. -/
@[simp, grind =]
theorem cyclicShift_zero (i : Fin M) : cyclicShift i 0 = i := by
  rw [cyclicShift_def, Int.cast_zero, add_zero, RingEquiv.symm_apply_apply]

/-- Successive cyclic shifts add their integer offsets. -/
theorem cyclicShift_add (i : Fin M) (τ₁ τ₂ : ℤ) :
    cyclicShift i (τ₁ + τ₂) = cyclicShift (cyclicShift i τ₁) τ₂ := by
  apply (ZMod.finEquiv M).injective
  simp [zmodFinEquiv_cyclicShift, Int.cast_add, add_assoc]

/-- Cyclic shifts by offsets congruent modulo `M` agree. -/
theorem cyclicShift_eq_cyclicShift_of_zmod {i : Fin M} {τ₁ τ₂ : ℤ}
    (h : (τ₁ : ZMod M) = (τ₂ : ZMod M)) : cyclicShift i τ₁ = cyclicShift i τ₂ := by
  apply (ZMod.finEquiv M).injective
  simp [zmodFinEquiv_cyclicShift, h]

/-- Cyclic shift by an integer multiple of `M` fixes every index. -/
@[simp]
theorem cyclicShift_mul_self (i : Fin M) (k : ℤ) :
    cyclicShift i (k * (M : ℤ)) = i := by
  rw [cyclicShift_def, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
    RingEquiv.symm_apply_apply]

/-- Equality criterion for cyclic shifts from a common index. -/
theorem cyclicShift_eq_iff (i : Fin M) (τ₁ τ₂ : ℤ) :
    cyclicShift i τ₁ = cyclicShift i τ₂ ↔ (τ₁ : ZMod M) = (τ₂ : ZMod M) := by
  constructor
  · intro h
    have h' := congrArg (ZMod.finEquiv M) h
    simp only [zmodFinEquiv_cyclicShift, add_right_inj] at h'
    exact h'
  · exact cyclicShift_eq_cyclicShift_of_zmod

/-- Cyclic shift by `τ : ℤ` as an equivalence `Fin M ≃ Fin M`. -/
def cyclicShiftEquiv (τ : ℤ) : Fin M ≃ Fin M where
  toFun i := cyclicShift i τ
  invFun i := cyclicShift i (-τ)
  left_inv i := by dsimp only; rw [← cyclicShift_add, add_neg_cancel, cyclicShift_zero]
  right_inv i := by dsimp only; rw [← cyclicShift_add, neg_add_cancel, cyclicShift_zero]

/-- Forward evaluation of `PaperLib.Fin.cyclicShiftEquiv`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_apply (τ : ℤ) (i : Fin M) :
    cyclicShiftEquiv τ i = cyclicShift i τ := by rfl

/-- Inverse evaluation of `PaperLib.Fin.cyclicShiftEquiv`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_symm_apply (τ : ℤ) (i : Fin M) :
    (cyclicShiftEquiv τ).symm i = cyclicShift i (-τ) := by rfl

end CyclicShift

end PaperLib.Fin

namespace PaperLib.Matrix

/-! ### Two-Dimensional Periodic Correlation and Perfect Arrays -/

section Periodic2D

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- Two-dimensional periodic cross-correlation
$\mathcal{P}(C_1, C_2)(\tau_1, \tau_2) = \sum_{i, j} C_{1,i,j}\,\overline{C_{2,i+\tau_1,j+\tau_2}}$
with row and column indices added modulo `M` and `N`. -/
def periodicCrossCorr2D (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  ∑ i : Fin M, ∑ j : Fin N,
    C₁ i j * star (C₂ (PaperLib.Fin.cyclicShift i τ₁) (PaperLib.Fin.cyclicShift j τ₂))

/-- Function-level definitional formula for `PaperLib.Matrix.periodicCrossCorr2D`. -/
theorem periodicCrossCorr2D_def (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) :
    periodicCrossCorr2D C₁ C₂ = fun τ₁ τ₂ : ℤ ↦
      ∑ i : Fin M, ∑ j : Fin N, C₁ i j *
        star (C₂ (PaperLib.Fin.cyclicShift i τ₁) (PaperLib.Fin.cyclicShift j τ₂)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Matrix.periodicCrossCorr2D`. -/
@[grind =]
theorem periodicCrossCorr2D_apply (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D C₁ C₂ τ₁ τ₂ =
      ∑ i : Fin M, ∑ j : Fin N, C₁ i j *
        star (C₂ (PaperLib.Fin.cyclicShift i τ₁) (PaperLib.Fin.cyclicShift j τ₂)) := by
  rfl

/-- Two-dimensional periodic autocorrelation $\mathcal{P}(C)(\tau_1, \tau_2)$ of an $M \times N$
complex array. -/
def periodicAutoCorr2D (C : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  periodicCrossCorr2D C C τ₁ τ₂

/-- Function-level definitional formula for `PaperLib.Matrix.periodicAutoCorr2D`. -/
theorem periodicAutoCorr2D_def (C : Matrix (Fin M) (Fin N) ℂ) :
    periodicAutoCorr2D C = periodicCrossCorr2D C C := by rfl

/-- Pointwise evaluation of `PaperLib.Matrix.periodicAutoCorr2D` in terms of
`PaperLib.Matrix.periodicCrossCorr2D`. -/
theorem periodicAutoCorr2D_apply (C : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicAutoCorr2D C τ₁ τ₂ = periodicCrossCorr2D C C τ₁ τ₂ := by rfl

/-- Pointwise sum expansion of `PaperLib.Matrix.periodicAutoCorr2D`. -/
@[grind =]
theorem periodicAutoCorr2D_eq_sum (C : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicAutoCorr2D C τ₁ τ₂ =
      ∑ i : Fin M, ∑ j : Fin N, C i j *
        star (C (PaperLib.Fin.cyclicShift i τ₁) (PaperLib.Fin.cyclicShift j τ₂)) := by
  rfl

/-- Two-dimensional periodic cross-correlation with `0` on the right vanishes identically. -/
@[simp]
theorem periodicCrossCorr2D_zero_right (C₁ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D C₁ 0 τ₁ τ₂ = 0 := by
  simp [periodicCrossCorr2D_apply]

/-- Two-dimensional periodic cross-correlation with `0` on the left vanishes identically. -/
@[simp]
theorem periodicCrossCorr2D_zero_left (C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D 0 C₂ τ₁ τ₂ = 0 := by
  simp [periodicCrossCorr2D_apply]

/-- Additivity of `PaperLib.Matrix.periodicCrossCorr2D` in its first matrix argument. -/
theorem periodicCrossCorr2D_add_left (C₁ C₁' C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D (C₁ + C₁') C₂ τ₁ τ₂ =
      periodicCrossCorr2D C₁ C₂ τ₁ τ₂ + periodicCrossCorr2D C₁' C₂ τ₁ τ₂ := by
  simp only [periodicCrossCorr2D_apply, _root_.Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `PaperLib.Matrix.periodicCrossCorr2D` in its second matrix argument. -/
theorem periodicCrossCorr2D_add_right (C₁ C₂ C₂' : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D C₁ (C₂ + C₂') τ₁ τ₂ =
      periodicCrossCorr2D C₁ C₂ τ₁ τ₂ + periodicCrossCorr2D C₁ C₂' τ₁ τ₂ := by
  simp only [periodicCrossCorr2D_apply, _root_.Matrix.add_apply, star_add, mul_add,
    Finset.sum_add_distrib]

/-- Complex linearity of `PaperLib.Matrix.periodicCrossCorr2D` in its first matrix argument. -/
theorem periodicCrossCorr2D_smul_left (c : ℂ) (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D (c • C₁) C₂ τ₁ τ₂ = c * periodicCrossCorr2D C₁ C₂ τ₁ τ₂ := by
  simp only [periodicCrossCorr2D_apply, _root_.Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- Conjugate linearity of `PaperLib.Matrix.periodicCrossCorr2D` in its second matrix argument.
-/
theorem periodicCrossCorr2D_smul_right (c : ℂ) (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D C₁ (c • C₂) τ₁ τ₂ = star c * periodicCrossCorr2D C₁ C₂ τ₁ τ₂ := by
  rw [periodicCrossCorr2D_apply, periodicCrossCorr2D_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Matrix.smul_apply, smul_eq_mul, star_mul']
  ring

/-- Conjugate reflection symmetry of 2D periodic cross-correlation:
$\mathcal{P}(C_1, C_2)(-\tau_1, -\tau_2) = \overline{\mathcal{P}(C_2, C_1)(\tau_1, \tau_2)}$. -/
theorem periodicCrossCorr2D_neg (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D C₁ C₂ (-τ₁) (-τ₂) = star (periodicCrossCorr2D C₂ C₁ τ₁ τ₂) := by
  rw [periodicCrossCorr2D_apply, periodicCrossCorr2D_apply, star_sum]
  refine Fintype.sum_equiv (PaperLib.Fin.cyclicShiftEquiv (-τ₁)) _ _ fun i ↦ ?_
  rw [star_sum]
  refine Fintype.sum_equiv (PaperLib.Fin.cyclicShiftEquiv (-τ₂)) _ _ fun j ↦ ?_
  rw [PaperLib.Fin.cyclicShiftEquiv_apply, PaperLib.Fin.cyclicShiftEquiv_apply,
    ← PaperLib.Fin.cyclicShift_add, ← PaperLib.Fin.cyclicShift_add, neg_add_cancel,
    neg_add_cancel, PaperLib.Fin.cyclicShift_zero, PaperLib.Fin.cyclicShift_zero, star_mul',
    star_star, mul_comm]

/-- Conjugate reflection symmetry of 2D periodic autocorrelation. -/
theorem periodicAutoCorr2D_neg (C : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicAutoCorr2D C (-τ₁) (-τ₂) = star (periodicAutoCorr2D C τ₁ τ₂) :=
  periodicCrossCorr2D_neg C C τ₁ τ₂

/-- Periodicity of `PaperLib.Matrix.periodicCrossCorr2D` modulo `M` and `N`. -/
theorem periodicCrossCorr2D_mod (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) {τ₁ τ₁' τ₂ τ₂' : ℤ}
    (h₁ : (τ₁ : ZMod M) = (τ₁' : ZMod M)) (h₂ : (τ₂ : ZMod N) = (τ₂' : ZMod N)) :
    periodicCrossCorr2D C₁ C₂ τ₁ τ₂ = periodicCrossCorr2D C₁ C₂ τ₁' τ₂' := by
  rw [periodicCrossCorr2D_apply, periodicCrossCorr2D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PaperLib.Fin.cyclicShift_eq_cyclicShift_of_zmod h₁,
    PaperLib.Fin.cyclicShift_eq_cyclicShift_of_zmod h₂]

/-- Zero-shift 2D periodic autocorrelation equals the squared Frobenius norm. -/
theorem periodicAutoCorr2D_zero (C : Matrix (Fin M) (Fin N) ℂ) :
    periodicAutoCorr2D C 0 0 = ∑ i : Fin M, ∑ j : Fin N, ((‖C i j‖ : ℝ) : ℂ) ^ 2 := by
  rw [periodicAutoCorr2D_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PaperLib.Fin.cyclicShift_zero, PaperLib.Fin.cyclicShift_zero, mul_star_eq_ofReal_norm_sq]

/-- Zero-shift 2D periodic autocorrelation of a unit-modulus array equals `M * N`. -/
theorem periodicAutoCorr2D_zero_of_norm_eq_one {C : Matrix (Fin M) (Fin N) ℂ}
    (hC : ∀ i j, ‖C i j‖ = 1) :
    periodicAutoCorr2D C 0 0 = (M * N : ℂ) := by
  rw [periodicAutoCorr2D_zero]
  have hterm : ∀ i : Fin M, ∀ j : Fin N, ((‖C i j‖ : ℝ) : ℂ) ^ 2 = 1 := fun i j ↦ by
    rw [hC i j]
    simp
  simp [hterm]

/-- Triangle-inequality bound on 2D periodic cross-correlation when entries have norm at most `1`.
-/
theorem norm_periodicCrossCorr2D_le_of_norm_le {C₁ C₂ : Matrix (Fin M) (Fin N) ℂ}
    (h₁ : ∀ i j, ‖C₁ i j‖ ≤ 1) (h₂ : ∀ i j, ‖C₂ i j‖ ≤ 1) (τ₁ τ₂ : ℤ) :
    ‖periodicCrossCorr2D C₁ C₂ τ₁ τ₂‖ ≤ M * N := by
  rw [periodicCrossCorr2D_apply]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ i : Fin M, ‖∑ j : Fin N, C₁ i j *
          star (C₂ (PaperLib.Fin.cyclicShift i τ₁) (PaperLib.Fin.cyclicShift j τ₂))‖
      ≤ ∑ i : Fin M, ∑ j : Fin N,
          ‖C₁ i j * star (C₂ (PaperLib.Fin.cyclicShift i τ₁)
            (PaperLib.Fin.cyclicShift j τ₂))‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le Finset.univ _
    _ ≤ ∑ i : Fin M, ∑ j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_norm_le_one (h₁ i j) (h₂ _ _)
    _ = M * N := by simp

/-- An $M \times N$ complex matrix $C$ is a *2D perfect array* if its 2D periodic autocorrelation
satisfies $\mathcal{P}(C)(\tau_1, \tau_2) = MN$ at $(\tau_1, \tau_2) = (0, 0)$ and vanishes for all
$(\tau_1, \tau_2) \neq (0, 0)$ with $|\tau_1| < M$ and $|\tau_2| < N$. -/
def IsPerfectArray (C : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  ∀ τ₁ τ₂ : ℤ, |τ₁| < M → |τ₂| < N →
    periodicAutoCorr2D C τ₁ τ₂ = if τ₁ = 0 ∧ τ₂ = 0 then (M * N : ℂ) else 0

/-- Definitional unfolding equation for `PaperLib.Matrix.IsPerfectArray`. -/
theorem isPerfectArray_def (C : Matrix (Fin M) (Fin N) ℂ) :
    IsPerfectArray C = (∀ τ₁ τ₂ : ℤ, |τ₁| < M → |τ₂| < N →
      periodicAutoCorr2D C τ₁ τ₂ = if τ₁ = 0 ∧ τ₂ = 0 then (M * N : ℂ) else 0) := by
  rfl

/-- Logical equivalence characterizing `PaperLib.Matrix.IsPerfectArray`. -/
@[grind =]
theorem isPerfectArray_iff {C : Matrix (Fin M) (Fin N) ℂ} :
    IsPerfectArray C ↔ ∀ τ₁ τ₂ : ℤ, |τ₁| < M → |τ₂| < N →
      periodicAutoCorr2D C τ₁ τ₂ = if τ₁ = 0 ∧ τ₂ = 0 then (M * N : ℂ) else 0 := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsPerfectArray` across arbitrary integer shifts
`(τ₁, τ₂) : ℤ × ℤ` in terms of divisibility by `M` and `N`. -/
theorem isPerfectArray_iff_forall_mod {C : Matrix (Fin M) (Fin N) ℂ} :
    IsPerfectArray C ↔
      ∀ τ₁ τ₂ : ℤ, periodicAutoCorr2D C τ₁ τ₂ =
        if (M : ℤ) ∣ τ₁ ∧ (N : ℤ) ∣ τ₂ then (M * N : ℂ) else 0 := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  constructor
  · intro hC τ₁ τ₂
    let r₁ : ℤ := τ₁ % (M : ℤ)
    let r₂ : ℤ := τ₂ % (N : ℤ)
    have hr₁_nonneg : 0 ≤ r₁ := Int.emod_nonneg τ₁ hMpos.ne'
    have hr₁_lt : r₁ < M := Int.emod_lt_of_pos τ₁ hMpos
    have hr₂_nonneg : 0 ≤ r₂ := Int.emod_nonneg τ₂ hNpos.ne'
    have hr₂_lt : r₂ < N := Int.emod_lt_of_pos τ₂ hNpos
    have hr₁_abs : |r₁| < M := by rw [abs_of_nonneg hr₁_nonneg]; exact hr₁_lt
    have hr₂_abs : |r₂| < N := by rw [abs_of_nonneg hr₂_nonneg]; exact hr₂_lt
    have hz₁ : (τ₁ : ZMod M) = (r₁ : ZMod M) := by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      refine ⟨-(τ₁ / M), ?_⟩
      dsimp only [r₁]
      linarith [Int.mul_ediv_add_emod τ₁ M]
    have hz₂ : (τ₂ : ZMod N) = (r₂ : ZMod N) := by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      refine ⟨-(τ₂ / N), ?_⟩
      dsimp only [r₂]
      linarith [Int.mul_ediv_add_emod τ₂ N]
    rw [periodicAutoCorr2D_apply, periodicCrossCorr2D_mod C C hz₁ hz₂, ← periodicAutoCorr2D_apply,
      hC r₁ r₂ hr₁_abs hr₂_abs]
    have hdvd₁ : r₁ = 0 ↔ (M : ℤ) ∣ τ₁ := Int.dvd_iff_emod_eq_zero.symm
    have hdvd₂ : r₂ = 0 ↔ (N : ℤ) ∣ τ₂ := Int.dvd_iff_emod_eq_zero.symm
    simp [hdvd₁, hdvd₂]
  · intro hC τ₁ τ₂ hτ₁ hτ₂
    have hm : (M : ℤ) ∣ τ₁ ↔ τ₁ = 0 := by
      constructor
      · intro hd
        by_contra hne
        have hda : (M : ℤ) ∣ |τ₁| := by
          rcases abs_choice τ₁ with h | h <;> rw [h]
          · exact hd
          · exact dvd_neg.mpr hd
        have hle : (M : ℤ) ≤ |τ₁| := Int.le_of_dvd (abs_pos.mpr hne) hda
        omega
      · rintro rfl
        exact dvd_zero _
    have hn : (N : ℤ) ∣ τ₂ ↔ τ₂ = 0 := by
      constructor
      · intro hd
        by_contra hne
        have hda : (N : ℤ) ∣ |τ₂| := by
          rcases abs_choice τ₂ with h | h <;> rw [h]
          · exact hd
          · exact dvd_neg.mpr hd
        have hle : (N : ℤ) ≤ |τ₂| := Int.le_of_dvd (abs_pos.mpr hne) hda
        omega
      · rintro rfl
        exact dvd_zero _
    simpa [hm, hn] using hC τ₁ τ₂

end Periodic2D

/-! ### Aperiodic Correlation Sums of Matrix Array Codes -/

section Aperiodic

/-- Aperiodic cross-correlation sum $\mathcal{C}(C_1, C_2)(\tau)$ between two $M \times N$
complex matrices at integer shift $\tau \in \mathbb{Z}$, summing
$C_{1,i,j_1}\,\overline{C_{2,i,j_2}}$ over all in-bounds column pairs satisfying
$j_2 = j_1 + \tau$. -/
def aperiodicCrossCorrSum {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) : ℂ :=
  ∑ i : Fin M, ∑ j₁ : Fin N, ∑ j₂ : Fin N,
    if (j₂ : ℤ) = (j₁ : ℤ) + τ then C₁ i j₁ * star (C₂ i j₂) else 0

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicCrossCorrSum`. -/
theorem aperiodicCrossCorrSum_def {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorrSum C₁ C₂ = fun τ : ℤ ↦
      ∑ i : Fin M, ∑ j₁ : Fin N, ∑ j₂ : Fin N,
        if (j₂ : ℤ) = (j₁ : ℤ) + τ then C₁ i j₁ * star (C₂ i j₂) else 0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Matrix.aperiodicCrossCorrSum`. -/
theorem aperiodicCrossCorrSum_apply {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicCrossCorrSum C₁ C₂ τ =
      ∑ i : Fin M, ∑ j₁ : Fin N, ∑ j₂ : Fin N,
        if (j₂ : ℤ) = (j₁ : ℤ) + τ then C₁ i j₁ * star (C₂ i j₂) else 0 := by
  rfl

/-- Aperiodic autocorrelation sum $\mathcal{C}(C)(\tau) = \mathcal{C}(C, C)(\tau)$ of an
$M \times N$ complex matrix at integer shift $\tau \in \mathbb{Z}$. -/
def aperiodicAutoCorrSum {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) : ℂ :=
  aperiodicCrossCorrSum C C τ

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicAutoCorrSum`. -/
theorem aperiodicAutoCorrSum_def {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorrSum C = aperiodicCrossCorrSum C C := by rfl

/-- Pointwise evaluation of `PaperLib.Matrix.aperiodicAutoCorrSum` in terms of
`PaperLib.Matrix.aperiodicCrossCorrSum`. -/
theorem aperiodicAutoCorrSum_apply {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicAutoCorrSum C τ = aperiodicCrossCorrSum C C τ := by rfl

/-- Pointwise sum expansion of `PaperLib.Matrix.aperiodicAutoCorrSum`. -/
theorem aperiodicAutoCorrSum_eq_sum {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicAutoCorrSum C τ =
      ∑ i : Fin M, ∑ j₁ : Fin N, ∑ j₂ : Fin N,
        if (j₂ : ℤ) = (j₁ : ℤ) + τ then C i j₁ * star (C i j₂) else 0 := by
  rfl

/-- Aperiodic cross-correlation sum with `0` on the right vanishes identically. -/
@[simp]
theorem aperiodicCrossCorrSum_zero_right {M N : ℕ} (C₁ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicCrossCorrSum C₁ 0 τ = 0 := by
  simp [aperiodicCrossCorrSum_apply]

/-- Aperiodic cross-correlation sum with `0` on the left vanishes identically. -/
@[simp]
theorem aperiodicCrossCorrSum_zero_left {M N : ℕ} (C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicCrossCorrSum 0 C₂ τ = 0 := by
  simp [aperiodicCrossCorrSum_apply]

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorrSum` in its first matrix argument. -/
theorem aperiodicCrossCorrSum_add_left {M N : ℕ} (C₁ C₁' C₂ : Matrix (Fin M) (Fin N) ℂ)
    (τ : ℤ) :
    aperiodicCrossCorrSum (C₁ + C₁') C₂ τ =
      aperiodicCrossCorrSum C₁ C₂ τ + aperiodicCrossCorrSum C₁' C₂ τ := by
  simp only [aperiodicCrossCorrSum_apply, _root_.Matrix.add_apply, add_mul]
  have hite : ∀ (p : Prop) [Decidable p] (a b : ℂ),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_add_distrib]

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorrSum` in its second matrix argument. -/
theorem aperiodicCrossCorrSum_add_right {M N : ℕ} (C₁ C₂ C₂' : Matrix (Fin M) (Fin N) ℂ)
    (τ : ℤ) :
    aperiodicCrossCorrSum C₁ (C₂ + C₂') τ =
      aperiodicCrossCorrSum C₁ C₂ τ + aperiodicCrossCorrSum C₁ C₂' τ := by
  simp only [aperiodicCrossCorrSum_apply, _root_.Matrix.add_apply, star_add, mul_add]
  have hite : ∀ (p : Prop) [Decidable p] (a b : ℂ),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_add_distrib]

/-- Complex linearity of `PaperLib.Matrix.aperiodicCrossCorrSum` in its first matrix argument. -/
theorem aperiodicCrossCorrSum_smul_left {M N : ℕ} (c : ℂ) (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ)
    (τ : ℤ) :
    aperiodicCrossCorrSum (c • C₁) C₂ τ = c * aperiodicCrossCorrSum C₁ C₂ τ := by
  simp only [aperiodicCrossCorrSum_apply, _root_.Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ ?_
  split_ifs <;> simp

/-- Conjugate linearity of `PaperLib.Matrix.aperiodicCrossCorrSum` in its second matrix argument.
-/
theorem aperiodicCrossCorrSum_smul_right {M N : ℕ} (c : ℂ) (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ)
    (τ : ℤ) :
    aperiodicCrossCorrSum C₁ (c • C₂) τ = star c * aperiodicCrossCorrSum C₁ C₂ τ := by
  simp only [aperiodicCrossCorrSum_apply, _root_.Matrix.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ ?_
  split_ifs <;> ring

/-- Conjugate reflection symmetry of aperiodic cross-correlation:
$\mathcal{C}(C_1, C_2)(-\tau) = \overline{\mathcal{C}(C_2, C_1)(\tau)}$. -/
theorem aperiodicCrossCorrSum_neg {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicCrossCorrSum C₁ C₂ (-τ) = star (aperiodicCrossCorrSum C₂ C₁ τ) := by
  simp only [aperiodicCrossCorrSum_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have heq : ((j₂ : ℤ) = (j₁ : ℤ) + -τ) ↔ ((j₁ : ℤ) = (j₂ : ℤ) + τ) := by omega
  rw [apply_ite star, star_zero]
  split_ifs with h₁ h₂ h₂
  · rw [star_mul', star_star, mul_comm]
  · exact absurd (heq.mp h₁) h₂
  · exact absurd (heq.mpr h₂) h₁
  · rfl

/-- Conjugate reflection symmetry of aperiodic autocorrelation:
$\mathcal{C}(C)(-\tau) = \overline{\mathcal{C}(C)(\tau)}$. -/
theorem aperiodicAutoCorrSum_neg {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicAutoCorrSum C (-τ) = star (aperiodicAutoCorrSum C τ) :=
  aperiodicCrossCorrSum_neg C C τ

/-- Explicit shifted-sum formula for `PaperLib.Matrix.aperiodicCrossCorrSum` at non-negative lag
`0 ≤ τ`:
$\mathcal{C}(C_1, C_2)(\tau) = \sum_{i=0}^{M-1} \sum_{j=0}^{N-\tau-1}
C_{1,i,j}\,\overline{C_{2,i,j+\tau}}$. -/
theorem aperiodicCrossCorrSum_of_nonneg {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) {τ : ℤ}
    (hτ : 0 ≤ τ) :
    aperiodicCrossCorrSum C₁ C₂ τ =
      ∑ i : Fin M, ∑ j : Fin (N - τ.toNat),
        C₁ i ⟨j.val, by omega⟩ * star (C₂ i ⟨j.val + τ.toNat, by omega⟩) := by
  have hτ_eq : (τ.toNat : ℤ) = τ := Int.toNat_of_nonneg hτ
  rw [aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fintype.sum_prod_type']
  have hstep :
      (∑ p : Fin N × Fin N,
        if (p.2 : ℤ) = (p.1 : ℤ) + τ then C₁ i p.1 * star (C₂ i p.2) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ (p.2 : ℤ) = (p.1 : ℤ) + τ),
        C₁ i p.1 * star (C₂ i p.2) := by
    rw [Finset.sum_filter]
  rw [hstep]
  refine (Finset.sum_bij
    (fun (j : Fin (N - τ.toNat)) _ ↦
      ((⟨j.val, by omega⟩ : Fin N), (⟨j.val + τ.toNat, by omega⟩ : Fin N)))
    ?_ ?_ ?_ ?_).symm
  · intro j _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro j₁ _ j₂ _ heq
    ext
    exact congrArg (fun p : Fin N × Fin N ↦ p.1.val) heq
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hp1 : p.1.val < N - τ.toNat := by omega
    refine ⟨⟨p.1.val, hp1⟩, Finset.mem_univ _, ?_⟩
    refine Prod.ext (_root_.Fin.ext ?_) (_root_.Fin.ext ?_)
    · simp only
    · simp only; omega
  · intro j _
    rfl

/-- Explicit shifted-sum formula for `PaperLib.Matrix.aperiodicCrossCorrSum` at negative lag
`τ < 0`:
$\mathcal{C}(C_1, C_2)(\tau) = \sum_{i=0}^{M-1} \sum_{j=0}^{N+\tau-1}
C_{1,i,j-\tau}\,\overline{C_{2,i,j}}$. -/
theorem aperiodicCrossCorrSum_of_neg {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) {τ : ℤ}
    (hτ : τ < 0) :
    aperiodicCrossCorrSum C₁ C₂ τ =
      ∑ i : Fin M, ∑ j : Fin (N - (-τ).toNat),
        C₁ i ⟨j.val + (-τ).toNat, by omega⟩ * star (C₂ i ⟨j.val, by omega⟩) := by
  have heq : τ = -(-τ) := (neg_neg τ).symm
  conv_lhs => rw [heq]
  rw [aperiodicCrossCorrSum_neg, aperiodicCrossCorrSum_of_nonneg C₂ C₁ (by omega), star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul', star_star, mul_comm]

/-- Aperiodic cross-correlation vanishes whenever `|τ| ≥ N`. -/
theorem aperiodicCrossCorrSum_eq_zero_of_le {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) {τ : ℤ}
    (hτ : (N : ℤ) ≤ |τ|) : aperiodicCrossCorrSum C₁ C₂ τ = 0 := by
  rw [aperiodicCrossCorrSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j₁ _ ↦
    Finset.sum_eq_zero fun j₂ _ ↦ ?_
  have hj₁ : (j₁.val : ℤ) < N := Nat.cast_lt.mpr j₁.isLt
  have hj₂ : (j₂.val : ℤ) < N := Nat.cast_lt.mpr j₂.isLt
  have h0₁ : (0 : ℤ) ≤ j₁.val := Nat.cast_nonneg _
  have h0₂ : (0 : ℤ) ≤ j₂.val := Nat.cast_nonneg _
  rcases abs_choice τ with h | h
  · split_ifs with heq
    · exfalso; omega
    · rfl
  · split_ifs with heq
    · exfalso; omega
    · rfl

/-- Zero-lag aperiodic cross-correlation is the Frobenius inner product of `C₁` and `C₂`. -/
theorem aperiodicCrossCorrSum_zero {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorrSum C₁ C₂ 0 = ∑ i : Fin M, ∑ j : Fin N, C₁ i j * star (C₂ i j) := by
  rw [aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro j₂ _ hne
    split_ifs with heq
    · exfalso
      apply hne
      ext
      omega
    · rfl
  · intro hnot
    exact absurd (Finset.mem_univ j₁) hnot

/-- Zero-lag aperiodic autocorrelation equals the squared Frobenius norm. -/
theorem aperiodicAutoCorrSum_zero {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorrSum C 0 = ∑ i : Fin M, ∑ j : Fin N, ((‖C i j‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorrSum_apply, aperiodicCrossCorrSum_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_star_eq_ofReal_norm_sq _

/-- Zero-lag aperiodic autocorrelation of a unit-modulus matrix equals `M * N`. -/
theorem aperiodicAutoCorrSum_zero_of_norm_eq_one {M N : ℕ} {C : Matrix (Fin M) (Fin N) ℂ}
    (hC : ∀ i j, ‖C i j‖ = 1) :
    aperiodicAutoCorrSum C 0 = (M * N : ℂ) := by
  rw [aperiodicAutoCorrSum_zero]
  have hterm : ∀ i : Fin M, ∀ j : Fin N, ((‖C i j‖ : ℝ) : ℂ) ^ 2 = 1 := fun i j ↦ by
    rw [hC i j]
    simp
  simp [hterm]

/-- Triangle-inequality bound on `PaperLib.Matrix.aperiodicCrossCorrSum` when entries have norm
at most `1`. -/
theorem norm_aperiodicCrossCorrSum_le_of_norm_le {M N : ℕ} {C₁ C₂ : Matrix (Fin M) (Fin N) ℂ}
    (h₁ : ∀ i j, ‖C₁ i j‖ ≤ 1) (h₂ : ∀ i j, ‖C₂ i j‖ ≤ 1) (τ : ℤ) :
    ‖aperiodicCrossCorrSum C₁ C₂ τ‖ ≤ M * N := by
  by_cases hτ : 0 ≤ τ
  · rw [aperiodicCrossCorrSum_of_nonneg C₁ C₂ hτ]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ i : Fin M, ‖∑ j : Fin (N - τ.toNat),
            C₁ i ⟨j.val, by omega⟩ * star (C₂ i ⟨j.val + τ.toNat, by omega⟩)‖
        ≤ ∑ i : Fin M, ∑ j : Fin (N - τ.toNat),
            ‖C₁ i ⟨j.val, by omega⟩ * star (C₂ i ⟨j.val + τ.toNat, by omega⟩)‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le Finset.univ _
      _ ≤ ∑ i : Fin M, ∑ j : Fin (N - τ.toNat), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_norm_le_one (h₁ _ _) (h₂ _ _)
      _ = M * ((N - τ.toNat : ℕ) : ℝ) := by simp
      _ ≤ M * N := by
            gcongr
            exact Nat.sub_le N _
  · have hneg : τ < 0 := not_le.mp hτ
    rw [aperiodicCrossCorrSum_of_neg C₁ C₂ hneg]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ i : Fin M, ‖∑ j : Fin (N - (-τ).toNat),
            C₁ i ⟨j.val + (-τ).toNat, by omega⟩ * star (C₂ i ⟨j.val, by omega⟩)‖
        ≤ ∑ i : Fin M, ∑ j : Fin (N - (-τ).toNat),
            ‖C₁ i ⟨j.val + (-τ).toNat, by omega⟩ * star (C₂ i ⟨j.val, by omega⟩)‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le Finset.univ _
      _ ≤ ∑ i : Fin M, ∑ j : Fin (N - (-τ).toNat), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_norm_le_one (h₁ _ _) (h₂ _ _)
      _ = M * ((N - (-τ).toNat : ℕ) : ℝ) := by simp
      _ ≤ M * N := by
            gcongr
            exact Nat.sub_le N _

/-- Permuting the rows of both matrices preserves `Matrix.aperiodicCrossCorrSum`. -/
theorem aperiodicCrossCorrSum_submatrix_row_equiv {M M' N : ℕ} (e : Fin M' ≃ Fin M)
    (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    aperiodicCrossCorrSum (C₁.submatrix e id) (C₂.submatrix e id) τ =
      aperiodicCrossCorrSum C₁ C₂ τ := by
  rw [aperiodicCrossCorrSum_apply, aperiodicCrossCorrSum_apply]
  exact Fintype.sum_equiv e _ _ fun i ↦ by simp

end Aperiodic

end PaperLib.Matrix
