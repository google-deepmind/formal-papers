module

public import PaperLib.Combinatorics.Riordan.Basic

import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# A-Sequence and Z-Sequence Characterizations of Riordan Arrays

This module develops the $A$-sequence and $Z$-sequence theory of proper Riordan arrays over
arbitrary commutative rings, including the Second Fundamental Theorem of Riordan Matrices (SFTRA),
horizontal recurrence characterizations and unique reconstruction theorems, and concrete
specializations to Pascal's triangle, the Catalan triangle, and Raney $m$-Fuss–Catalan arrays.

## Main declarations

- **The $A$-sequence and SFTRA**: `Combinatorics.RiordanArray.aSeries`,
  `Combinatorics.RiordanArray.aSeq`, `Combinatorics.RiordanArray.aSeries_def`,
  `Combinatorics.RiordanArray.aSeq_def`, `Combinatorics.RiordanArray.coeff_aSeries`,
  `Combinatorics.RiordanArray.constantCoeff_aSeries`,
  `Combinatorics.RiordanArray.isUnit_constantCoeff_aSeries`,
  `Combinatorics.RiordanArray.f_eq_X_mul_subst_aSeries`,
  `Combinatorics.RiordanArray.inv_f_mul_aSeries_eq_X`,
  `Combinatorics.RiordanArray.f_eq_lagrangeSeries_aSeries`,
  `Combinatorics.RiordanArray.eq_aSeries_of_f_eq_X_mul_subst`,
  `Combinatorics.RiordanArray.entry_succ_succ_eq_sum_aSeq`,
  `Combinatorics.RiordanArray.existsUnique_riordanArray_of_aSeq_recurrence`.
- **The $Z$-sequence and joint $(A, Z)$-characterization**: `Combinatorics.RiordanArray.zSeries`,
  `Combinatorics.RiordanArray.zSeq`, `Combinatorics.RiordanArray.zSeries_def`,
  `Combinatorics.RiordanArray.zSeq_def`, `Combinatorics.RiordanArray.coeff_zSeries`,
  `Combinatorics.RiordanArray.g_mul_one_sub_X_mul_subst_zSeries`,
  `Combinatorics.RiordanArray.one_sub_X_mul_subst_zSeries_mul_g`,
  `Combinatorics.RiordanArray.zSeries_eq_shift_mul_inv`,
  `Combinatorics.RiordanArray.entry_succ_zero_eq_sum_zSeq`,
  `Combinatorics.RiordanArray.existsUnique_normalized_of_aSeq_zSeq`,
  `Combinatorics.RiordanArray.existsUnique_normalized_of_aSeq_zSeq_recurrence`.
- **Canonical specializations and witnesses**: `Combinatorics.RiordanArray.aSeries_pascal`,
  `Combinatorics.RiordanArray.aSeq_pascal`, `Combinatorics.RiordanArray.zSeries_pascal`,
  `Combinatorics.RiordanArray.zSeq_pascal`, `Combinatorics.RiordanArray.aSeries_fussCatalan`,
  `Combinatorics.RiordanArray.zSeries_fussCatalan`, `Combinatorics.RiordanArray.aSeries_catalan`,
  `Combinatorics.RiordanArray.aSeq_catalan`, `Combinatorics.RiordanArray.zSeries_catalan`,
  `Combinatorics.RiordanArray.zSeq_catalan`.

## References

* Tian-Xiao He, *The Vertical Recursive Relation of Riordan Arrays and Their Matrix
  Representation*, arXiv:2206.12898 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

open scoped PowerSeries

namespace RiordanArray

section Sequence

variable {R : Type*} [CommRing R]

private theorem constantCoeff_subst_eq {φ ψ : R⟦X⟧} (hψ : PowerSeries.constantCoeff ψ = 0) :
    PowerSeries.constantCoeff (φ.subst ψ) = PowerSeries.constantCoeff φ := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hψ φ
  simpa [PowerSeries.constantCoeff_eq] using h

private theorem f_subst_inv_f (D : RiordanArray R) : D.f.subst (D⁻¹).f = PowerSeries.X := by
  rw [← mul_f (D⁻¹) D, inv_mul_cancel, one_f]

private theorem inv_f_subst_f (D : RiordanArray R) : (D⁻¹).f.subst D.f = PowerSeries.X := by
  rw [← mul_f D D⁻¹, mul_inv_cancel, one_f]

private theorem sum_range_shift_mul {M : ℕ → R} {n : ℕ} (hM : ∀ m, n < m → M m = 0)
    (a : ℕ → R) (k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), M m * (if k ≤ m then a (m - k) else 0) =
      ∑ j ∈ Finset.range (n - k + 1), a j * M (k + j) := by
  by_cases hkn : k ≤ n
  · have hsplit : n + 1 = k + (n - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ m ∈ Finset.range k, M m * (if k ≤ m then a (m - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : ¬k ≤ m := by simp only [Finset.mem_range] at hm; omega
      simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hsub, zero_add, Finset.sum_range_one, add_zero, hM k hlt, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : ¬k ≤ m := by simp only [Finset.mem_range] at hm; omega
    simp [hmk]

private theorem seq_eq_of_unit_diag_recurrence {M : ℕ → ℕ → R} (hd : ∀ n, IsUnit (M n n))
    {a b : ℕ → R}
    (hrec : ∀ n, ∑ j ∈ Finset.range (n + 1), a j * M n j =
      ∑ j ∈ Finset.range (n + 1), b j * M n j) :
    a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := hrec n
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hn
    have hsum :
        ∑ j ∈ Finset.range n, a j * M n j = ∑ j ∈ Finset.range n, b j * M n j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
    rw [hsum] at hn
    exact (hd n).mul_right_cancel (add_left_cancel hn)

/-! ### 1. The A-Sequence and Second Fundamental Theorem of Riordan Matrices -/

/-- The $A$-series `A(X) = (shift D.f)(f^{\langle -1 \rangle})` of a proper Riordan array
`D = (g, f)`, characterized by the functional equation `D.f = X · A(D.f)`. -/
noncomputable def aSeries (D : RiordanArray R) : R⟦X⟧ :=
  (PowerSeries.shift D.f).subst (D⁻¹).f

/-- Unfolding formula for `Combinatorics.RiordanArray.aSeries`. -/
theorem aSeries_def (D : RiordanArray R) :
    D.aSeries = (PowerSeries.shift D.f).subst (D⁻¹).f :=
  rfl

/-- The $A$-sequence `(a_j)_{j \in \mathbb{N}}` of a proper Riordan array `D`, extracted as the
coefficients of `D.aSeries`. -/
noncomputable def aSeq (D : RiordanArray R) (j : ℕ) : R :=
  PowerSeries.coeff j D.aSeries

/-- Unfolding formula for `Combinatorics.RiordanArray.aSeq`. -/
theorem aSeq_def (D : RiordanArray R) (j : ℕ) :
    D.aSeq j = PowerSeries.coeff j D.aSeries :=
  rfl

/-- Coefficient evaluation for `Combinatorics.RiordanArray.aSeries`. -/
@[simp, grind =]
theorem coeff_aSeries (D : RiordanArray R) (j : ℕ) :
    PowerSeries.coeff j D.aSeries = D.aSeq j :=
  rfl

/-- Reconstructing `D.aSeries` from its coefficient sequence `D.aSeq`. -/
@[simp]
theorem mk_aSeq (D : RiordanArray R) : PowerSeries.mk D.aSeq = D.aSeries := by
  ext j
  simp

/-- The constant coefficient of `D.aSeries` equals `[X¹] D.f`. -/
@[simp]
theorem constantCoeff_aSeries (D : RiordanArray R) :
    PowerSeries.constantCoeff D.aSeries = PowerSeries.coeff 1 D.f := by
  rw [aSeries_def, constantCoeff_subst_eq (D⁻¹).constantCoeff_f,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift]

/-- The initial term `D.aSeq 0` equals `[X¹] D.f`. -/
theorem aSeq_zero (D : RiordanArray R) : D.aSeq 0 = PowerSeries.coeff 1 D.f := by
  rw [aSeq_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aSeries]

/-- The constant coefficient of `D.aSeries` is a unit in `R`. -/
theorem isUnit_constantCoeff_aSeries (D : RiordanArray R) :
    IsUnit (PowerSeries.constantCoeff D.aSeries) := by
  rw [constantCoeff_aSeries]
  exact D.isUnit_coeff_one_f

/-- The $A$-series `D.aSeries` is a unit in `R⟦X⟧`. -/
theorem isUnit_aSeries (D : RiordanArray R) : IsUnit D.aSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_aSeries

/-- Substituting `D.f` into `D.aSeries` recovers `PowerSeries.shift D.f`. -/
theorem subst_f_aSeries (D : RiordanArray R) :
    D.aSeries.subst D.f = PowerSeries.shift D.f := by
  rw [aSeries_def, PowerSeries.subst_comp_subst_apply (D⁻¹).hasSubst_f D.hasSubst_f,
    inv_f_subst_f, PowerSeries.X_subst]

/-- **Second Fundamental Theorem of Riordan Matrices (SFTRA).** Every proper Riordan array
`D = (g, f)` satisfies `D.f = X · D.aSeries(D.f)`. -/
theorem f_eq_X_mul_subst_aSeries (D : RiordanArray R) :
    D.f = PowerSeries.X * D.aSeries.subst D.f := by
  rw [subst_f_aSeries, PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]

/-- Compositional inverse form of the $A$-series relation: `(D⁻¹).f * D.aSeries = X`. -/
theorem inv_f_mul_aSeries_eq_X (D : RiordanArray R) :
    (D⁻¹).f * D.aSeries = PowerSeries.X := by
  calc
    (D⁻¹).f * D.aSeries
      = PowerSeries.X.subst (D⁻¹).f * (PowerSeries.shift D.f).subst (D⁻¹).f := by
        rw [PowerSeries.subst_X (D⁻¹).hasSubst_f, aSeries_def]
    _ = (PowerSeries.X * PowerSeries.shift D.f).subst (D⁻¹).f :=
        (PowerSeries.subst_mul (D⁻¹).hasSubst_f _ _).symm
    _ = D.f.subst (D⁻¹).f := by
        rw [PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
    _ = PowerSeries.X := f_subst_inv_f D

/-- Commuted inverse relation for the $A$-series: `D.aSeries * (D⁻¹).f = X`. -/
theorem aSeries_mul_inv_f_eq_X (D : RiordanArray R) :
    D.aSeries * (D⁻¹).f = PowerSeries.X := by
  rw [mul_comm, inv_f_mul_aSeries_eq_X]

/-- Lagrange inversion presentation of the multiplier series:
`D.f = PowerSeries.lagrangeSeries D.aSeries D.isUnit_constantCoeff_aSeries`. -/
theorem f_eq_lagrangeSeries_aSeries (D : RiordanArray R) :
    D.f = PowerSeries.lagrangeSeries D.aSeries D.isUnit_constantCoeff_aSeries :=
  (PowerSeries.eq_lagrangeSeries_iff D.aSeries D.isUnit_constantCoeff_aSeries).mpr
    ⟨D.constantCoeff_f, D.f_eq_X_mul_subst_aSeries⟩

/-- Characterization of `D.aSeries` by the implicit equation `D.f = X · A(D.f)`. -/
theorem f_eq_X_mul_subst_iff (D : RiordanArray R) {A : R⟦X⟧} :
    D.f = PowerSeries.X * A.subst D.f ↔ A = D.aSeries := by
  constructor
  · intro hA
    have hs : A.subst D.f = PowerSeries.shift D.f := by
      calc
        A.subst D.f = PowerSeries.shift (PowerSeries.X * A.subst D.f) :=
          (PowerSeries.shift_X_mul _).symm
        _ = PowerSeries.shift D.f := by rw [← hA]
    rwa [PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit
      D.constantCoeff_f D.isUnit_coeff_one_f, ← inv_f, ← aSeries_def] at hs
  · rintro rfl
    exact D.f_eq_X_mul_subst_aSeries

/-- Uniqueness of the $A$-series: any `A ∈ R⟦X⟧` satisfying `D.f = X · A(D.f)` equals
`D.aSeries`. -/
theorem eq_aSeries_of_f_eq_X_mul_subst (D : RiordanArray R) {A : R⟦X⟧}
    (hA : D.f = PowerSeries.X * A.subst D.f) : A = D.aSeries :=
  D.f_eq_X_mul_subst_iff.mp hA

/-- **Horizontal $A$-sequence recurrence.** For every proper Riordan array `D` and all
`n, k : ℕ`,
`D.entry (n + 1) (k + 1) = ∑ j ∈ Finset.range (n - k + 1), D.aSeq j * D.entry n (k + j)`. -/
theorem entry_succ_succ_eq_sum_aSeq (D : RiordanArray R) (n k : ℕ) :
    D.entry (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n - k + 1), D.aSeq j * D.entry n (k + j) := by
  have hsub : (PowerSeries.X ^ k * D.aSeries).subst D.f = D.f ^ k * D.aSeries.subst D.f := by
    rw [PowerSeries.subst_mul D.hasSubst_f, PowerSeries.subst_pow D.hasSubst_f,
      PowerSeries.subst_X D.hasSubst_f]
  have hprod : D.g * D.f ^ (k + 1) =
      PowerSeries.X * (D.g * (PowerSeries.X ^ k * D.aSeries).subst D.f) := by
    rw [pow_succ]
    conv_lhs => rhs; rhs; rw [D.f_eq_X_mul_subst_aSeries]
    rw [hsub, ← mul_assoc (D.f ^ k), mul_comm (D.f ^ k) PowerSeries.X, mul_assoc,
      mul_left_comm D.g PowerSeries.X]
  have hftra := D.ltMulVec_toMatrix_apply (PowerSeries.X ^ k * D.aSeries) n
  rw [entry_def, hprod, PowerSeries.coeff_succ_X_mul, ← hftra]
  simp_rw [PowerSeries.coeff_X_pow_mul', coeff_aSeries]
  exact sum_range_shift_mul (fun m hm ↦ D.entry_eq_zero_of_lt hm) D.aSeq k

/-- Uniqueness of the $A$-sequence from the column-`1` recurrence of a proper Riordan array `D`.
-/
theorem aSeq_eq_of_entry_recurrence (D : RiordanArray R) {a : ℕ → R}
    (hrec : ∀ n : ℕ, D.entry (n + 1) 1 = ∑ j ∈ Finset.range (n + 1), a j * D.entry n j) :
    D.aSeq = a := by
  refine seq_eq_of_unit_diag_recurrence D.isUnit_entry_diag fun n ↦ ?_
  have h0 := D.entry_succ_succ_eq_sum_aSeq n 0
  rw [Nat.sub_zero] at h0
  simpa only [zero_add] using h0.symm.trans (hrec n)

/-- **Converse $A$-sequence characterization.** If a lower-triangular matrix `M : Matrix ℕ ℕ R`
with `IsUnit (M 0 0)` satisfies the horizontal $A$-sequence recurrence for a sequence `a : ℕ → R`
with `IsUnit (a 0)`, then there exists a unique proper Riordan array `D` such that `D.toMatrix = M`
and `D.aSeq = a`. -/
theorem existsUnique_riordanArray_of_aSeq_recurrence {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (hM₀ : IsUnit (M 0 0)) {a : ℕ → R} (ha₀ : IsUnit (a 0))
    (hrec : ∀ n k : ℕ, M (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j)) :
    ∃! D : RiordanArray R, D.toMatrix = M ∧ D.aSeq = a := by
  let A : R⟦X⟧ := PowerSeries.mk a
  have hA₀ : IsUnit (PowerSeries.constantCoeff A) := by
    simpa only [A, PowerSeries.constantCoeff_mk] using ha₀
  let D : RiordanArray R :=
    { g := PowerSeries.mk fun n ↦ M n 0
      f := PowerSeries.lagrangeSeries A hA₀
      isUnit_constantCoeff_g := by simpa only [PowerSeries.constantCoeff_mk] using hM₀
      constantCoeff_f := PowerSeries.constantCoeff_lagrangeSeries A hA₀
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_one_lagrangeSeries]
        exact hA₀ }
  have hDa : D.aSeq = a := by
    have hA_eq : A = D.aSeries := D.eq_aSeries_of_f_eq_X_mul_subst
      (PowerSeries.lagrangeSeries_eq_X_mul_subst A hA₀)
    funext j
    rw [aSeq_def, ← hA_eq, PowerSeries.coeff_mk]
  have hDM_entry : ∀ n k : ℕ, D.entry n k = M n k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rw [entry_def, pow_zero, mul_one, PowerSeries.coeff_mk]
      | succ k =>
        rw [D.entry_eq_zero_of_lt (Nat.zero_lt_succ k),
          hM (OrderDual.toDual_lt_toDual.mpr (Nat.zero_lt_succ k))]
    | succ n ih =>
      intro k
      cases k with
      | zero => rw [entry_def, pow_zero, mul_one, PowerSeries.coeff_mk]
      | succ k =>
        rw [D.entry_succ_succ_eq_sum_aSeq n k, hDa, hrec n k]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (k + j)]
  have hDM : D.toMatrix = M := by
    ext n k
    rw [toMatrix_apply, hDM_entry n k]
  refine ⟨D, ⟨hDM, hDa⟩, ?_⟩
  rintro D' ⟨hD'M, _⟩
  exact toMatrix_injective (hD'M.trans hDM.symm)

/-! ### 2. The Z-Sequence and Joint (A, Z)-Characterization -/

/-- The $Z$-series `Z(X) = (shift (1 - g⁻¹))(f^{\langle -1 \rangle})` of a normalized Riordan
array `D = (g, f)`, characterized by `D.g * (1 - X · Z(D.f)) = 1`. -/
noncomputable def zSeries (D : RiordanArray R) (hD : D.IsNormalized) : R⟦X⟧ :=
  let U : R⟦X⟧ˣ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr ((D.isNormalized_iff.mp hD) ▸ isUnit_one)).unit
  (PowerSeries.shift (1 - (↑(U⁻¹) : R⟦X⟧))).subst (D⁻¹).f

/-- Unfolding formula for `Combinatorics.RiordanArray.zSeries`. -/
theorem zSeries_def (D : RiordanArray R) (hD : D.IsNormalized) :
    D.zSeries hD =
      (PowerSeries.shift (1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧))).subst (D⁻¹).f :=
  rfl

/-- The $Z$-sequence `(z_j)_{j \in \mathbb{N}}` of a normalized Riordan array `D`, extracted as
the coefficients of `D.zSeries hD`. -/
noncomputable def zSeq (D : RiordanArray R) (hD : D.IsNormalized) (j : ℕ) : R :=
  PowerSeries.coeff j (D.zSeries hD)

/-- Unfolding formula for `Combinatorics.RiordanArray.zSeq`. -/
theorem zSeq_def (D : RiordanArray R) (hD : D.IsNormalized) (j : ℕ) :
    D.zSeq hD j = PowerSeries.coeff j (D.zSeries hD) :=
  rfl

/-- Coefficient evaluation for `Combinatorics.RiordanArray.zSeries`. -/
@[simp, grind =]
theorem coeff_zSeries (D : RiordanArray R) (hD : D.IsNormalized) (j : ℕ) :
    PowerSeries.coeff j (D.zSeries hD) = D.zSeq hD j :=
  rfl

/-- Reconstructing `D.zSeries hD` from its coefficient sequence `D.zSeq hD`. -/
@[simp]
theorem mk_zSeq (D : RiordanArray R) (hD : D.IsNormalized) :
    PowerSeries.mk (D.zSeq hD) = D.zSeries hD := by
  ext j
  simp

private theorem g_mul_unit_inv (D : RiordanArray R) :
    D.g * (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) = 1 := by
  have h := Units.mul_inv D.isUnit_g.unit
  rwa [IsUnit.unit_spec] at h

private theorem unit_inv_constantCoeff_eq_one {D : RiordanArray R} (hD : D.IsNormalized) :
    PowerSeries.constantCoeff (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) = 1 := by
  have hc := congrArg PowerSeries.constantCoeff (g_mul_unit_inv D)
  rw [map_mul, map_one, D.isNormalized_iff.mp hD, one_mul] at hc
  exact hc

/-- Substituting `D.f` into `D.zSeries hD` recovers `PowerSeries.shift (1 - g⁻¹)`. -/
theorem subst_f_zSeries (D : RiordanArray R) (hD : D.IsNormalized) :
    (D.zSeries hD).subst D.f =
      PowerSeries.shift (1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧)) := by
  rw [zSeries_def, PowerSeries.subst_comp_subst_apply (D⁻¹).hasSubst_f D.hasSubst_f,
    inv_f_subst_f, PowerSeries.X_subst]

/-- Fundamental $Z$-series identity on the right:
`D.g * (1 - PowerSeries.X * (D.zSeries hD).subst D.f) = 1`. -/
theorem g_mul_one_sub_X_mul_subst_zSeries (D : RiordanArray R) (hD : D.IsNormalized) :
    D.g * (1 - PowerSeries.X * (D.zSeries hD).subst D.f) = 1 := by
  have hc : PowerSeries.constantCoeff (1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧)) = 0 := by
    rw [map_sub, map_one, unit_inv_constantCoeff_eq_one hD, sub_self]
  have hX : PowerSeries.X * (D.zSeries hD).subst D.f =
      1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) := by
    rw [subst_f_zSeries, PowerSeries.X_mul_shift_of_constantCoeff_zero hc]
  rw [hX, sub_sub_cancel]
  exact g_mul_unit_inv D

/-- Fundamental $Z$-series identity on the left:
`(1 - PowerSeries.X * (D.zSeries hD).subst D.f) * D.g = 1`. -/
theorem one_sub_X_mul_subst_zSeries_mul_g (D : RiordanArray R) (hD : D.IsNormalized) :
    (1 - PowerSeries.X * (D.zSeries hD).subst D.f) * D.g = 1 := by
  rw [mul_comm, g_mul_one_sub_X_mul_subst_zSeries]

/-- Shifted column-`0` series identity:
`D.g - 1 = PowerSeries.X * (D.g * (D.zSeries hD).subst D.f)`. -/
theorem g_sub_one_eq_X_mul_g_mul_subst_zSeries (D : RiordanArray R) (hD : D.IsNormalized) :
    D.g - 1 = PowerSeries.X * (D.g * (D.zSeries hD).subst D.f) := by
  have h := D.g_mul_one_sub_X_mul_subst_zSeries hD
  linear_combination h

/-- Product identity for the $Z$-series:
`D.g * (D.zSeries hD).subst D.f = PowerSeries.shift (D.g - 1)`. -/
theorem g_mul_subst_zSeries (D : RiordanArray R) (hD : D.IsNormalized) :
    D.g * (D.zSeries hD).subst D.f = PowerSeries.shift (D.g - 1) := by
  rw [g_sub_one_eq_X_mul_g_mul_subst_zSeries, PowerSeries.shift_X_mul]

/-- Characterization of `D.zSeries hD` by `D.g * (1 - PowerSeries.X * Z.subst D.f) = 1`. -/
theorem g_mul_one_sub_X_mul_subst_iff (D : RiordanArray R) (hD : D.IsNormalized) {Z : R⟦X⟧} :
    D.g * (1 - PowerSeries.X * Z.subst D.f) = 1 ↔ Z = D.zSeries hD := by
  constructor
  · intro hZ
    have hinv : 1 - PowerSeries.X * Z.subst D.f = (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) := by
      refine D.isUnit_g.mul_left_cancel ?_
      rw [hZ, g_mul_unit_inv D]
    have hXZ : PowerSeries.X * Z.subst D.f = 1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) := by
      linear_combination -hinv
    have hshift : Z.subst D.f = PowerSeries.shift (1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧)) := by
      calc
        Z.subst D.f = PowerSeries.shift (PowerSeries.X * Z.subst D.f) :=
          (PowerSeries.shift_X_mul _).symm
        _ = PowerSeries.shift (1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧)) := by rw [hXZ]
    rwa [PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit
      D.constantCoeff_f D.isUnit_coeff_one_f, ← inv_f, ← zSeries_def D hD] at hshift
  · rintro rfl
    exact D.g_mul_one_sub_X_mul_subst_zSeries hD

/-- Uniqueness of the $Z$-series: any `Z ∈ R⟦X⟧` satisfying `D.g * (1 - X · Z(D.f)) = 1`
equals `D.zSeries hD`. -/
theorem eq_zSeries_of_g_mul_one_sub_X_mul_subst (D : RiordanArray R) (hD : D.IsNormalized)
    {Z : R⟦X⟧} (hZ : D.g * (1 - PowerSeries.X * Z.subst D.f) = 1) :
    Z = D.zSeries hD :=
  (D.g_mul_one_sub_X_mul_subst_iff hD).mp hZ

/-- Explicit expression of `D.zSeries hD` as the substituted shift of `D.g - 1` times the
inverse array's column-`0` series `(D⁻¹).g`:
`D.zSeries hD = (PowerSeries.shift (D.g - 1)).subst (D⁻¹).f * (D⁻¹).g`. -/
theorem zSeries_eq_shift_mul_inv (D : RiordanArray R) (hD : D.IsNormalized) :
    D.zSeries hD = (PowerSeries.shift (D.g - 1)).subst (D⁻¹).f * (D⁻¹).g := by
  have hg1 : PowerSeries.constantCoeff (D.g - 1) = 0 := by
    rw [map_sub, map_one, D.isNormalized_iff.mp hD, sub_self]
  have h1g : 1 - (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) =
      (D.g - 1) * (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧) := by
    have hmul := g_mul_unit_inv D
    linear_combination -hmul
  have hinv_subst : (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧).subst (D⁻¹).f = (D⁻¹).g := by
    have hsub := congrArg (PowerSeries.subst (D⁻¹).f) (g_mul_unit_inv D)
    rw [PowerSeries.subst_mul (D⁻¹).hasSubst_f, PowerSeries.subst_one] at hsub
    have hinv_eq :
        (D⁻¹).g * (D.g.subst (D⁻¹).f * (↑(D.isUnit_g.unit⁻¹) : R⟦X⟧).subst (D⁻¹).f) =
          (D⁻¹).g * 1 := congrArg ((D⁻¹).g * ·) hsub
    rwa [← mul_assoc, D.inv_g_mul_subst_inv, one_mul, mul_one] at hinv_eq
  rw [zSeries_def, h1g, PowerSeries.shift_mul_of_constantCoeff_zero hg1,
    PowerSeries.subst_mul (D⁻¹).hasSubst_f, hinv_subst]

/-- Inverse-array identity for the $Z$-series:
`D.zSeries hD * PowerSeries.shift (D⁻¹).f = PowerSeries.shift (1 - (D⁻¹).g)`. -/
theorem zSeries_mul_shift_inv_f (D : RiordanArray R) (hD : D.IsNormalized) :
    D.zSeries hD * PowerSeries.shift (D⁻¹).f = PowerSeries.shift (1 - (D⁻¹).g) := by
  have hsub := congrArg (PowerSeries.subst (D⁻¹).f) (D.g_mul_one_sub_X_mul_subst_zSeries hD)
  rw [PowerSeries.subst_mul (D⁻¹).hasSubst_f, PowerSeries.subst_sub (D⁻¹).hasSubst_f,
    PowerSeries.subst_one, PowerSeries.subst_mul (D⁻¹).hasSubst_f,
    PowerSeries.subst_X (D⁻¹).hasSubst_f,
    PowerSeries.subst_comp_subst_apply D.hasSubst_f (D⁻¹).hasSubst_f, f_subst_inv_f,
    PowerSeries.X_subst] at hsub
  have hinv := congrArg ((D⁻¹).g * ·) hsub
  rw [← mul_assoc, D.inv_g_mul_subst_inv, one_mul, mul_one] at hinv
  have hfz : (D⁻¹).f * D.zSeries hD = 1 - (D⁻¹).g := by linear_combination -hinv
  calc
    D.zSeries hD * PowerSeries.shift (D⁻¹).f = PowerSeries.shift (D⁻¹).f * D.zSeries hD :=
      mul_comm _ _
    _ = PowerSeries.shift (PowerSeries.X * (PowerSeries.shift (D⁻¹).f * D.zSeries hD)) :=
      (PowerSeries.shift_X_mul _).symm
    _ = PowerSeries.shift ((D⁻¹).f * D.zSeries hD) := by
      rw [← mul_assoc, PowerSeries.X_mul_shift_of_constantCoeff_zero (D⁻¹).constantCoeff_f]
    _ = PowerSeries.shift (1 - (D⁻¹).g) := by rw [hfz]

/-- **Horizontal $Z$-sequence recurrence.** For every normalized Riordan array `D` and every
`n : ℕ`, `D.entry (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), D.zSeq hD j * D.entry n j`. -/
theorem entry_succ_zero_eq_sum_zSeq (D : RiordanArray R) (hD : D.IsNormalized) (n : ℕ) :
    D.entry (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), D.zSeq hD j * D.entry n j := by
  have hg : D.g = 1 + PowerSeries.X * (D.g * (D.zSeries hD).subst D.f) := by
    linear_combination D.g_sub_one_eq_X_mul_g_mul_subst_zSeries hD
  rw [entry_def, pow_zero, mul_one]
  conv_lhs => rw [hg]
  rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
    PowerSeries.coeff_succ_X_mul, ← D.ltMulVec_toMatrix_apply (D.zSeries hD) n]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_zSeries, mul_comm]

/-- Uniqueness of the $Z$-sequence from the column-`0` recurrence of a normalized Riordan array
`D`. -/
theorem zSeq_eq_of_entry_recurrence (D : RiordanArray R) (hD : D.IsNormalized) {z : ℕ → R}
    (hrec : ∀ n : ℕ, D.entry (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), z j * D.entry n j) :
    D.zSeq hD = z :=
  seq_eq_of_unit_diag_recurrence D.isUnit_entry_diag fun n ↦
    (D.entry_succ_zero_eq_sum_zSeq hD n).symm.trans (hrec n)

/-- Two normalized Riordan arrays with the same $A$-sequence and $Z$-sequence are equal. -/
theorem ext_of_aSeq_zSeq {D₁ D₂ : RiordanArray R} (h₁ : D₁.IsNormalized) (h₂ : D₂.IsNormalized)
    (ha : D₁.aSeq = D₂.aSeq) (hz : D₁.zSeq h₁ = D₂.zSeq h₂) : D₁ = D₂ := by
  have haS : D₁.aSeries = D₂.aSeries := by
    rw [← D₁.mk_aSeq, ← D₂.mk_aSeq, ha]
  have hf : D₁.f = D₂.f := by
    rw [D₂.f_eq_lagrangeSeries_aSeries]
    refine (PowerSeries.eq_lagrangeSeries_iff D₂.aSeries D₂.isUnit_constantCoeff_aSeries).mpr
      ⟨D₁.constantCoeff_f, ?_⟩
    rw [← haS]
    exact D₁.f_eq_X_mul_subst_aSeries
  have hzS : D₁.zSeries h₁ = D₂.zSeries h₂ := by
    rw [← D₁.mk_zSeq h₁, ← D₂.mk_zSeq h₂, hz]
  have hmul₁ := D₁.g_mul_one_sub_X_mul_subst_zSeries h₁
  have hmul₂ := D₂.g_mul_one_sub_X_mul_subst_zSeries h₂
  rw [hf, hzS] at hmul₁
  have hg : D₁.g = D₂.g := by
    calc
      D₁.g = D₁.g * ((1 - PowerSeries.X * (D₂.zSeries h₂).subst D₂.f) * D₂.g) := by
        rw [D₂.one_sub_X_mul_subst_zSeries_mul_g h₂, mul_one]
      _ = (D₁.g * (1 - PowerSeries.X * (D₂.zSeries h₂).subst D₂.f)) * D₂.g :=
        (mul_assoc _ _ _).symm
      _ = D₂.g := by rw [hmul₁, one_mul]
  exact RiordanArray.ext hg hf

/-- **Joint $(A, Z)$-characterization of normalized Riordan arrays.** For any sequences
`a, z : ℕ → R` with `IsUnit (a 0)`, there exists a unique normalized proper Riordan array `D`
having $A$-sequence `a` and $Z$-sequence `z`. -/
theorem existsUnique_normalized_of_aSeq_zSeq {a z : ℕ → R} (ha₀ : IsUnit (a 0)) :
    ∃! D : RiordanArray R, ∃ hD : D.IsNormalized, D.aSeq = a ∧ D.zSeq hD = z := by
  let A : R⟦X⟧ := PowerSeries.mk a
  let Z : R⟦X⟧ := PowerSeries.mk z
  have hA₀ : IsUnit (PowerSeries.constantCoeff A) := by
    simpa only [A, PowerSeries.constantCoeff_mk] using ha₀
  let f : R⟦X⟧ := PowerSeries.lagrangeSeries A hA₀
  let q : R⟦X⟧ := 1 - PowerSeries.X * Z.subst f
  have hq₀ : PowerSeries.constantCoeff q = ((1 : Rˣ) : R) := by
    simp [q]
  let g : R⟦X⟧ := PowerSeries.invOfUnit q 1
  have hg₀ : PowerSeries.constantCoeff g = 1 := by
    simp [g]
  let D : RiordanArray R :=
    { g := g
      f := f
      isUnit_constantCoeff_g := by rw [hg₀]; exact isUnit_one
      constantCoeff_f := PowerSeries.constantCoeff_lagrangeSeries A hA₀
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_one_lagrangeSeries]
        exact hA₀ }
  have hD : D.IsNormalized := D.isNormalized_iff.mpr hg₀
  have hDa : D.aSeq = a := by
    have hA_eq : A = D.aSeries := D.eq_aSeries_of_f_eq_X_mul_subst
      (PowerSeries.lagrangeSeries_eq_X_mul_subst A hA₀)
    funext j
    rw [aSeq_def, ← hA_eq, PowerSeries.coeff_mk]
  have hDz : D.zSeq hD = z := by
    have hmul : D.g * (1 - PowerSeries.X * Z.subst D.f) = 1 :=
      PowerSeries.invOfUnit_mul q 1 hq₀
    have hZ_eq : Z = D.zSeries hD := D.eq_zSeries_of_g_mul_one_sub_X_mul_subst hD hmul
    funext j
    rw [zSeq_def, ← hZ_eq, PowerSeries.coeff_mk]
  refine ⟨D, ⟨hD, hDa, hDz⟩, ?_⟩
  rintro D' ⟨hD', ha', hz'⟩
  exact ext_of_aSeq_zSeq hD' hD (ha'.trans hDa.symm) (hz'.trans hDz.symm)

/-- **Matrix-recurrence $(A, Z)$-characterization.** A lower-triangular matrix `M : Matrix ℕ ℕ R`
with `M 0 0 = 1` satisfies the column-`0` recurrence for `z : ℕ → R` and the off-diagonal
horizontal recurrence for `a : ℕ → R` (with `IsUnit (a 0)`) if and only if `M = D.toMatrix` for a
unique normalized proper Riordan array `D`, whose $A$- and $Z$-sequences are `a` and `z`. -/
theorem existsUnique_normalized_of_aSeq_zSeq_recurrence {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (hM₀ : M 0 0 = 1) {a z : ℕ → R} (ha₀ : IsUnit (a 0))
    (hzrec : ∀ n : ℕ, M (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), z j * M n j)
    (harec : ∀ n k : ℕ, M (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j)) :
    ∃! D : RiordanArray R,
      D.toMatrix = M ∧ ∃ hD : D.IsNormalized, D.aSeq = a ∧ D.zSeq hD = z := by
  obtain ⟨D, ⟨hDM, hDa⟩, huniq⟩ :=
    existsUnique_riordanArray_of_aSeq_recurrence hM (hM₀ ▸ isUnit_one) ha₀ harec
  have hD : D.IsNormalized := by
    rw [isNormalized_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h00 : D.entry 0 0 = 1 := by
      rw [← toMatrix_apply, hDM, hM₀]
    simpa only [entry_def, pow_zero, mul_one] using h00
  have hDz : D.zSeq hD = z := by
    refine D.zSeq_eq_of_entry_recurrence hD fun n ↦ ?_
    simp_rw [← D.toMatrix_apply, hDM]
    exact hzrec n
  refine ⟨D, ⟨hDM, hD, hDa, hDz⟩, ?_⟩
  rintro D' ⟨hD'M, _, hD'a, _⟩
  exact huniq D' ⟨hD'M, hD'a⟩

/-! ### 3. Concrete Specializations and Witnesses -/

/-- The $A$-series of the identity Riordan array `(1, X)` is `1`. -/
@[simp]
theorem aSeries_one : (1 : RiordanArray R).aSeries = 1 := by
  refine ((1 : RiordanArray R).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  rw [one_f, PowerSeries.subst_one, mul_one]

/-- The $A$-sequence of the identity Riordan array `(1, X)` is `1` at `0` and `0` elsewhere. -/
theorem aSeq_one (j : ℕ) : (1 : RiordanArray R).aSeq j = if j = 0 then 1 else 0 := by
  rw [aSeq_def, aSeries_one, PowerSeries.coeff_one]

/-- The $Z$-series of the identity Riordan array `(1, X)` is `0`. -/
@[simp]
theorem zSeries_one : (1 : RiordanArray R).zSeries isNormalized_one = 0 := by
  refine ((1 : RiordanArray R).eq_zSeries_of_g_mul_one_sub_X_mul_subst isNormalized_one ?_).symm
  rw [one_g, PowerSeries.subst_zero, mul_zero, sub_zero, mul_one]

/-- The $Z$-sequence of the identity Riordan array `(1, X)` vanishes identically. -/
theorem zSeq_one (j : ℕ) : (1 : RiordanArray R).zSeq isNormalized_one j = 0 := by
  rw [zSeq_def, zSeries_one, map_zero]

end Sequence

section Specializations

private theorem zSeries_congr {R : Type*} [CommRing R] {D₁ D₂ : RiordanArray R} (h : D₁ = D₂)
    (h₁ : D₁.IsNormalized) (h₂ : D₂.IsNormalized) : D₁.zSeries h₁ = D₂.zSeries h₂ := by
  subst h
  rfl

/-- The $A$-series of Pascal's Riordan array `pascal R` is `1 + X`. -/
@[simp]
theorem aSeries_pascal (R : Type*) [CommRing R] :
    (pascal R).aSeries = 1 + PowerSeries.X := by
  refine ((pascal R).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  have hsub : (1 + PowerSeries.X : R⟦X⟧).subst (pascal R).f = invOneSubX R := by
    rw [PowerSeries.subst_add (pascal R).hasSubst_f, PowerSeries.subst_one,
      PowerSeries.subst_X (pascal R).hasSubst_f, pascal_f,
      ← one_sub_X_mul_invOneSubX R, ← add_mul, sub_add_cancel, one_mul]
  rw [hsub, pascal_f]

/-- The $A$-sequence of Pascal's Riordan array `pascal R` is `1` for `j = 0, 1` and `0` for
`j ≥ 2`. -/
theorem aSeq_pascal (R : Type*) [CommRing R] (j : ℕ) :
    (pascal R).aSeq j = if j = 0 ∨ j = 1 then 1 else 0 := by
  rw [aSeq_def, aSeries_pascal, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases j with _ | _ | j <;> simp

/-- The $Z$-series of Pascal's Riordan array `pascal R` is `1`. -/
@[simp]
theorem zSeries_pascal (R : Type*) [CommRing R] :
    (pascal R).zSeries (isNormalized_pascal R) = 1 := by
  refine ((pascal R).eq_zSeries_of_g_mul_one_sub_X_mul_subst (isNormalized_pascal R) ?_).symm
  rw [pascal_g, PowerSeries.subst_one, mul_one, invOneSubX_mul_one_sub_X]

/-- The $Z$-sequence of Pascal's Riordan array `pascal R` is `1` at `0` and `0` for `j ≥ 1`. -/
theorem zSeq_pascal (R : Type*) [CommRing R] (j : ℕ) :
    (pascal R).zSeq (isNormalized_pascal R) j = if j = 0 then 1 else 0 := by
  rw [zSeq_def, zSeries_pascal, PowerSeries.coeff_one]

private theorem subst_f_raneyCatalanSeries (R : Type*) [CommRing R] (m : ℕ) :
    ((PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)).subst
        (fussCatalan R (m + 1)).f =
      (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R) := by
  let Gm1 : R⟦X⟧ := (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R)
  let Gm : R⟦X⟧ := (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)
  let fInv : R⟦X⟧ := ((fussCatalan R (m + 1))⁻¹).f
  have hGm1_eq : Gm1 = 1 + (fussCatalan R (m + 1)).f * Gm1 ^ m := by
    have hnat := congrArg (PowerSeries.map (Nat.castRingHom R))
      (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow (m + 1))
    simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at hnat
    calc
      Gm1 = 1 + PowerSeries.X * Gm1 ^ (m + 1) := hnat
      _ = 1 + (PowerSeries.X * Gm1) * Gm1 ^ m := by rw [pow_succ', mul_assoc]
      _ = 1 + (fussCatalan R (m + 1)).f * Gm1 ^ m := by rw [fussCatalan_f]
  have hfInv : (fussCatalan R (m + 1)).f.subst fInv = PowerSeries.X :=
    f_subst_inv_f (fussCatalan R (m + 1))
  have hGm1_subst : Gm1.subst fInv = 1 + PowerSeries.X * (Gm1.subst fInv) ^ m := by
    have h := congrArg (PowerSeries.subst fInv) hGm1_eq
    have hs := ((fussCatalan R (m + 1))⁻¹).hasSubst_f
    rwa [PowerSeries.subst_add hs, PowerSeries.subst_one, PowerSeries.subst_mul hs,
      PowerSeries.subst_pow hs, hfInv] at h
  have hGm_eq : Gm1.subst fInv = Gm :=
    (PowerSeries.eq_map_raneyCatalanSeries_iff m).mpr hGm1_subst
  exact (PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit
    (fussCatalan R (m + 1)).constantCoeff_f
    (fussCatalan R (m + 1)).isUnit_coeff_one_f).mpr hGm_eq.symm

/-- The $A$-series of the `(m + 1)`-Fuss–Catalan Riordan array `fussCatalan R (m + 1)` is the
cast of `PowerSeries.raneyCatalanSeries m`. -/
theorem aSeries_fussCatalan (R : Type*) [CommRing R] (m : ℕ) :
    (fussCatalan R (m + 1)).aSeries =
      (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R) := by
  refine ((fussCatalan R (m + 1)).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  rw [subst_f_raneyCatalanSeries, fussCatalan_f]

/-- The $Z$-series of the `(m + 1)`-Fuss–Catalan Riordan array `fussCatalan R (m + 1)` is the
`m`-th power of the cast of `PowerSeries.raneyCatalanSeries m`. -/
theorem zSeries_fussCatalan (R : Type*) [CommRing R] (m : ℕ) :
    (fussCatalan R (m + 1)).zSeries (isNormalized_fussCatalan R (m + 1)) =
      ((PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)) ^ m := by
  refine ((fussCatalan R (m + 1)).eq_zSeries_of_g_mul_one_sub_X_mul_subst
    (isNormalized_fussCatalan R (m + 1)) ?_).symm
  rw [PowerSeries.subst_pow (fussCatalan R (m + 1)).hasSubst_f,
    subst_f_raneyCatalanSeries, fussCatalan_g]
  have hnat := congrArg (PowerSeries.map (Nat.castRingHom R))
    (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow (m + 1))
  simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at hnat
  calc
    (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R) *
        (1 - PowerSeries.X *
          ((PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R)) ^ m)
      = (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R) -
          PowerSeries.X *
            ((PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom R)) ^ (m + 1) := by
        rw [mul_sub, mul_one, mul_left_comm, ← pow_succ']
    _ = 1 := by linear_combination hnat

/-- The $A$-series of the Catalan Riordan array `catalan R` is `invOneSubX R = (1 - X)⁻¹`. -/
@[simp]
theorem aSeries_catalan (R : Type*) [CommRing R] :
    (catalan R).aSeries = invOneSubX R := by
  rw [catalan_def, aSeries_fussCatalan]
  ext n
  simp [Nat.raneyCatalan_one_left]

/-- Every term of the $A$-sequence of the Catalan Riordan array `catalan R` equals `1`. -/
theorem aSeq_catalan (R : Type*) [CommRing R] (j : ℕ) : (catalan R).aSeq j = 1 := by
  rw [aSeq_def, aSeries_catalan, coeff_invOneSubX]

/-- The $Z$-series of the Catalan Riordan array `catalan R` is `invOneSubX R = (1 - X)⁻¹`. -/
@[simp]
theorem zSeries_catalan (R : Type*) [CommRing R] :
    (catalan R).zSeries (isNormalized_catalan R) = invOneSubX R := by
  have h := (zSeries_congr (catalan_def R) (isNormalized_catalan R)
    (isNormalized_fussCatalan R 2)).trans (zSeries_fussCatalan R 1)
  rw [pow_one] at h
  refine h.trans ?_
  ext n
  simp [Nat.raneyCatalan_one_left]

/-- Every term of the $Z$-sequence of the Catalan Riordan array `catalan R` equals `1`. -/
theorem zSeq_catalan (R : Type*) [CommRing R] (j : ℕ) :
    (catalan R).zSeq (isNormalized_catalan R) j = 1 := by
  rw [zSeq_def, zSeries_catalan, coeff_invOneSubX]

/-- Concrete witness over `ℤ`: Pascal's horizontal $A$-sequence identity at row `4`, column `2`
recovers `6 = 4 + 2` from row `3`. -/
theorem pascal_int_aSeq_witness :
    ∑ j ∈ Finset.range 3, (pascal ℤ).aSeq j * (pascal ℤ).entry 3 (1 + j) = 6 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [aSeq_pascal, pascal_entry]

/-- Concrete witness over `ℤ`: the Catalan horizontal $Z$-sequence identity at row `3`, column `0`
recovers `C_3 = 5` from row `2` (`2 + 2 + 1 = 5`). -/
theorem catalan_int_zSeq_witness :
    ∑ j ∈ Finset.range 3,
      (catalan ℤ).zSeq (isNormalized_catalan ℤ) j * (catalan ℤ).entry 2 j = 5 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zSeq_catalan, one_mul, catalan_entry]
  decide

end Specializations

end RiordanArray

end Combinatorics
