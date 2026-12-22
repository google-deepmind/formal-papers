module

public import PaperLib.Combinatorics.Ramsey.PartitionRegular

import PaperLib.Combinatorics.HypergraphRegularity.RadoColumns
import PaperLib.Combinatorics.Ramsey.EchelonSkeleton
import PaperLib.Combinatorics.Ramsey.SingleEqCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rado's Partition Regularity Theorem for Finite Homogeneous Linear Systems

This module establishes the full Rado characterization of partition regular finite homogeneous
linear systems over `ℕ+`, extends it to arbitrary rings, semirings, additive commutative monoids,
and multiplicative commutative monoids, and records positive multi-equation base cases and joint
sharpness counterexamples.

## Main declarations

- `Matrix.IsPartitionRegular.of_satisfiesColumnsCondition`: sufficiency of Rado's columns condition
  over `ℚ` for partition regularity of any column-finite integer matrix `A : Matrix m n ℤ` over
  `ℕ+`, proved via echelon-skeleton solutions and the Hales--Jewett Deuber Ramsey theorem.
- `Matrix.isPartitionRegular_iff_satisfiesColumnsCondition_int`,
  `Matrix.isPartitionRegular_iff_satisfiesColumnsCondition_rat`: Rado's theorem over `ℤ` and `ℚ`.
- `Matrix.IsPartitionRegular.exists_mono_pow_eq_commMonoid`,
  `Matrix.IsPartitionRegular.exists_mono_mulVec_eq_zero_addCommMonoid`,
  `Matrix.IsPartitionRegular.exists_mono_zsmul_eq_zero_addCommGroup`: monochromatic solutions in
  arbitrary commutative monoids, additive commutative monoids, and abelian groups.
- `Combinatorics.exists_mono_linearRado_in_ring`,
  `Combinatorics.exists_mono_nonzero_linearRado_in_ring`,
  `Combinatorics.exists_mono_linearRado_in_semiring`: Rado's theorem in rings, characteristic-zero
  rings (with nonzero solutions), and semirings.
- `Matrix.isPartitionRegular_schurMatrix_int`, `Combinatorics.exists_mono_mul_schur_commMonoid`,
  `Matrix.schurChainMatrix`, `Matrix.satisfiesColumnsCondition_schurChainMatrix`,
  `Matrix.isPartitionRegular_schurChainMatrix`: positive single- and multi-equation instances.
- `Matrix.not_isPartitionRegular_doubleValueMatrix_int`,
  `Matrix.not_satisfiesColumnsCondition_doubleValueMatrix_int_rat`,
  `Matrix.exists_one_color_sol_doubleValueMatrix_int`, `Matrix.coupledSchurArithProgMatrix`,
  `Matrix.exists_pos_sol_coupledSchurArithProgMatrix`,
  `Matrix.isPartitionRegular_coupledSchurArithProgMatrix_row0`,
  `Matrix.isPartitionRegular_coupledSchurArithProgMatrix_row1`,
  `Matrix.not_isPartitionRegular_coupledSchurArithProgMatrix`,
  `Matrix.not_satisfiesColumnsCondition_coupledSchurArithProgMatrix`: sharpness counterexamples.

## References

* Matt Bowen, *Composite Ramsey theorems via trees*, arXiv:2210.14311 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Rado's Partition Regularity Theorem over `ℤ` and `ℚ` -/

section RadoMain

private def baseEncode (P : ℕ) {M : ℕ} (u : Fin M → Fin (P + 1)) : ℕ+ :=
  let s : ℕ := ∑ k : Fin M, (u k : ℕ) * (P + 1) ^ k.val
  ⟨max 1 s, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s)⟩

private lemma baseEncode_coe_of_ne_zero (P : ℕ) {M : ℕ} {v : Fin M → ℤ} (hv0 : v ≠ 0)
    (hv : ∀ k : Fin M, 0 ≤ v k ∧ v k ≤ (P : ℤ)) :
    ((baseEncode P (fun k ↦
      ⟨(v k).toNat, by have := (hv k).1; have := (hv k).2; omega⟩) : ℕ+) : ℤ) =
      ∑ k : Fin M, v k * ((P + 1 : ℤ) ^ k.val) := by
  have hk0 : ∃ k₀ : Fin M, v k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨k₀, hk₀⟩ := hk0
  have hs_pos : 1 ≤ ∑ k : Fin M, (v k).toNat * (P + 1) ^ k.val := by
    have h1 : 1 ≤ (v k₀).toNat := by have := (hv k₀).1; omega
    have h2 : 1 ≤ (P + 1) ^ k₀.val := Nat.one_le_pow k₀.val (P + 1) (Nat.succ_pos P)
    have h3 : 1 ≤ (v k₀).toNat * (P + 1) ^ k₀.val := Nat.le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    exact le_trans h3
      (Finset.single_le_sum (f := fun k : Fin M ↦ (v k).toNat * (P + 1) ^ k.val)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
  have hval : ((baseEncode P (fun k ↦
      ⟨(v k).toNat, by have := (hv k).1; have := (hv k).2; omega⟩) : ℕ+) : ℕ) =
      ∑ k : Fin M, (v k).toNat * (P + 1) ^ k.val :=
    max_eq_right hs_pos
  have hcast : ((baseEncode P (fun k ↦
      ⟨(v k).toNat, by have := (hv k).1; have := (hv k).2; omega⟩) : ℕ+) : ℤ) =
      ((∑ k : Fin M, (v k).toNat * (P + 1) ^ k.val : ℕ) : ℤ) := by
    exact_mod_cast hval
  rw [hcast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (hv k).1, Nat.cast_pow]
  norm_cast

/-- **Rado's Sufficiency Theorem**: if a column-finite integer matrix `A : Matrix m n ℤ` satisfies
Rado's columns condition over `ℚ`, then `A` is partition regular over `ℕ+`. -/
theorem IsPartitionRegular.of_satisfiesColumnsCondition {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    A.IsPartitionRegular := by
  classical
  rcases isEmpty_or_nonempty n with h_empty | h_ne
  · rw [isPartitionRegular_iff]
    intro κ _ hκ _
    refine ⟨isEmptyElim, isMonoVec_iff.mpr ⟨hκ.some, fun j ↦ isEmptyElim j⟩, ?_⟩
    ext i
    simp [mulVec, dotProduct]
  · let N : ℕ := Fintype.card n
    let e : Fin N ≃ n := (Fintype.equivFin n).symm
    let A' : Matrix m (Fin N) ℤ := A.submatrix id e
    have hA' : (A'.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition :=
      (satisfiesColumnsCondition_submatrix_equiv_iff (A.map (Int.cast : ℤ → ℚ)) e).mpr hA
    obtain ⟨y, hy_mem, hy_sol⟩ :=
      exists_sol_in_echelonSkeleton hA' (fun a : Fin N ↦ Pi.single a (1 : ℚ))
    have hlead : ∀ j : Fin N,
        ∃ t₀ : Fin N, Combinatorics.leadingEntry (y j) = some t₀ ∧ y j t₀ = 1 :=
      fun j ↦ Combinatorics.exists_leadingEntry_of_mem_echelonSkeleton_stdBasis (hy_mem j)
    choose t₀ ht₀_le ht₀_one using hlead
    let q : ℕ := ∏ pair : Fin N × Fin N, (y pair.1 pair.2).den
    have hq_pos : 1 ≤ q :=
      Finset.prod_pos fun (pair : Fin N × Fin N) _ ↦ (y pair.1 pair.2).den_pos
    let coeff : Fin N → Fin N → ℤ := fun j t ↦ (y j t).num * ((q / (y j t).den : ℕ) : ℤ)
    have hcoeff_rat (j t : Fin N) : (coeff j t : ℚ) = (q : ℚ) * y j t := by
      have hdvd : (y j t).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ (j, t))
      have hdiv : ((q / (y j t).den : ℕ) : ℚ) * ((y j t).den : ℚ) = (q : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      dsimp only [coeff]
      rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc,
        mul_comm ((y j t).den : ℚ), hdiv, mul_comm]
    have hcoeff_lt (j : Fin N) {t : Fin N} (ht : t < t₀ j) : coeff j t = 0 :=
      Int.cast_eq_zero (α := ℚ).mp <| by
        rw [hcoeff_rat, Combinatorics.apply_eq_zero_of_lt_leadingEntry (ht₀_le j) ht, mul_zero]
    have hcoeff_pivot (j : Fin N) : coeff j (t₀ j) = (q : ℤ) := by
      exact_mod_cast (by rw [hcoeff_rat, ht₀_one j, mul_one] : (coeff j (t₀ j) : ℚ) = (q : ℚ))
    let p : ℕ := Finset.univ.sup fun pair : Fin N × Fin N ↦ (coeff pair.1 pair.2).natAbs
    have hcoeff_le (j t : Fin N) : |coeff j t| ≤ (p : ℤ) := by
      have h1 : (coeff j t).natAbs ≤ p :=
        Finset.le_sup (f := fun pair : Fin N × Fin N ↦ (coeff pair.1 pair.2).natAbs)
          (Finset.mem_univ (j, t))
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    have hcoeff_sol (i : m) (t : Fin N) : ∑ j : Fin N, A' i j * coeff j t = 0 := by
      apply Int.cast_eq_zero (α := ℚ).mp
      push_cast
      simp_rw [hcoeff_rat, mul_left_comm (A' i _ : ℚ) (q : ℚ), ← Finset.mul_sum]
      have hi := congrFun (hy_sol i) t
      rw [Finset.sum_apply, Pi.zero_apply] at hi
      simp only [map_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, mul_zero]
    rw [← isPartitionRegular_submatrix_equiv_iff A e, isPartitionRegular_iff_forall_fin]
    intro r _ c
    obtain ⟨M, P, _, _, hDeub⟩ := Combinatorics.exists_mono_deuberSet q p r N hq_pos
    obtain ⟨col, z, _, hz_deub⟩ := hDeub (fun u ↦ c (baseEncode P u))
    let v : Fin N → Fin M → ℤ := fun j ↦ ∑ t : Fin N, coeff j t • z t
    have hv_mem (j : Fin N) : v j ∈ Combinatorics.deuberSet q p z :=
      Combinatorics.mem_deuberSet_iff.mpr
        ⟨t₀ j, coeff j, fun _ ht ↦ hcoeff_lt j ht, hcoeff_pivot j, fun t _ ↦ hcoeff_le j t, rfl⟩
    have hv_ne (j : Fin N) : v j ≠ 0 := (hz_deub (v j) (hv_mem j)).1
    choose hy_bd hy_col using fun j ↦ (hz_deub (v j) (hv_mem j)).2
    let x : Fin N → ℕ+ := fun j ↦
      baseEncode P (fun k ↦ ⟨(v j k).toNat, by have := (hy_bd j k).1; have := (hy_bd j k).2; omega⟩)
    have hx_mono : IsMonoVec c x := isMonoVec_iff.mpr ⟨col, hy_col⟩
    have hx_cast (j : Fin N) : (x j : ℤ) = ∑ k : Fin M, v j k * ((P + 1 : ℤ) ^ k.val) :=
      baseEncode_coe_of_ne_zero P (hv_ne j) (hy_bd j)
    refine ⟨x, hx_mono, ?_⟩
    ext i
    simp only [mulVec, dotProduct, Pi.zero_apply, hx_cast]
    have hv_apply (j : Fin N) (k : Fin M) : v j k = ∑ t : Fin N, coeff j t * z t k := by
      simp [v]
    simp_rw [hv_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hfact : ∑ j : Fin N, A' i j * (coeff j t * z t k * (P + 1 : ℤ) ^ k.val) =
        (∑ j : Fin N, A' i j * coeff j t) * (z t k * (P + 1 : ℤ) ^ k.val) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact, hcoeff_sol i t, zero_mul]

/-- **Rado's Partition Regularity Theorem** (over `ℤ`): a finite integer matrix `A : Matrix m n ℤ`
is partition regular over `ℕ+` if and only if `A.map (Int.cast : ℤ → ℚ)` satisfies Rado's columns
condition over `ℚ`. -/
theorem isPartitionRegular_iff_satisfiesColumnsCondition_int {m n : Type*}
    [Finite m] [Fintype n] (A : Matrix m n ℤ) :
    A.IsPartitionRegular ↔ (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition :=
  ⟨satisfiesColumnsCondition_of_isPartitionRegular A,
   IsPartitionRegular.of_satisfiesColumnsCondition⟩

/-- **Rado's Partition Regularity Theorem** (over `ℚ`): a finite rational matrix
`A : Matrix m n ℚ` is partition regular over `ℕ+` if and only if it satisfies Rado's columns
condition over `ℚ`. -/
theorem isPartitionRegular_iff_satisfiesColumnsCondition_rat {m n : Type*}
    [Finite m] [Fintype n] (A : Matrix m n ℚ) :
    A.IsPartitionRegular ↔ A.SatisfiesColumnsCondition := by
  cases nonempty_fintype m
  let D : ℕ := ∏ p : m × n, (A p.1 p.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (A p.1 p.2).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let A' : Matrix m n ℤ := of fun i j ↦ (A i j).num * ((D / (A i j).den : ℕ) : ℤ)
  have hsmul : (D : ℚ) • A = A'.map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hdvd : (A i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hdiv : ((D / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change (D : ℚ) * A i j = ((A' i j : ℤ) : ℚ)
    simp only [A', of_apply, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, mul_assoc, mul_comm ((A i j).den : ℚ), hdiv, mul_comm]
  rw [← isPartitionRegular_smul_iff hD_ne A, hsmul, isPartitionRegular_map_intCast_iff,
    isPartitionRegular_iff_satisfiesColumnsCondition_int, ← hsmul,
    satisfiesColumnsCondition_smul_iff hD_ne A]

end RadoMain

/-! ### 2. Extensions to Commutative Monoids, Additive Monoids, Semirings, and Rings -/

section AlgebraicRado

private lemma sum_pos_natAbs_mul_eq_neg_natAbs_mul {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} {x : n → ℕ+} (hx : A.mulVec (fun j ↦ (x j : ℤ)) = 0) (i : m) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < A i j), (A i j).natAbs * (x j : ℕ) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ A i j < 0), (A i j).natAbs * (x j : ℕ) := by
  classical
  have hrow : ∑ j : n, A i j * (x j : ℤ) = 0 := congrFun hx i
  have hsplit : ∀ j : n, A i j * (x j : ℤ) =
      (if 0 < A i j then ((A i j).natAbs * (x j : ℕ) : ℤ) else 0) -
        (if A i j < 0 then ((A i j).natAbs * (x j : ℕ) : ℤ) else 0) := fun j ↦ by
    rcases lt_trichotomy (A i j) 0 with hneg | hzero | hpos
    · simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg, zero_sub]
      rw [Int.ofNat_natAbs_of_nonpos hneg.le]; ring
    · simp [hzero]
    · simp only [hpos, ↓reduceIte, not_lt.mpr hpos.le, sub_zero]
      rw [Int.natAbs_of_nonneg hpos.le]
  simp_rw [hsplit, Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_filter] at hrow
  exact_mod_cast hrow

/-- Multiplicative Rado solutions in an arbitrary commutative monoid `G`: for any partition
regular `A : Matrix m n ℤ`, fixed `g : G`, and finite coloring `c : G → κ`, there exist `col : κ`
and `x : n → ℕ+` such that `g ^ (x j : ℕ)` is `col`-monochromatic and balances the positive- and
negative-entry powers row by row. -/
theorem IsPartitionRegular.exists_mono_pow_eq_commMonoid
    {m n G κ : Type*} [CommMonoid G] [Fintype n] [Finite κ] [Nonempty κ]
    {A : Matrix m n ℤ} (hA : A.IsPartitionRegular) (g : G) (c : G → κ) :
    ∃ (col : κ) (x : n → ℕ+),
      (∀ j : n, c (g ^ (x j : ℕ)) = col) ∧
      (∀ i : m,
        ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < A i j), (g ^ (x j : ℕ)) ^ (A i j).natAbs =
          ∏ j ∈ Finset.univ.filter (fun j ↦ A i j < 0), (g ^ (x j : ℕ)) ^ (A i j).natAbs) ∧
      A.mulVec (fun j ↦ (x j : ℤ)) = 0 := by
  classical
  obtain ⟨col, x, hx_col, hx_sol⟩ := hA.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c (g ^ (k : ℕ)))
  refine ⟨col, x, hx_col, fun i ↦ ?_, hx_sol⟩
  have h1 : ∀ S : Finset n,
      (∏ j ∈ S, (g ^ (x j : ℕ)) ^ (A i j).natAbs) =
        g ^ (∑ j ∈ S, (A i j).natAbs * (x j : ℕ)) := fun S ↦ by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [h1, h1, sum_pos_natAbs_mul_eq_neg_natAbs_mul hx_sol i]

/-- Additive Rado solutions in an arbitrary additive commutative monoid `M`: for any partition
regular `A : Matrix m n ℤ`, fixed `d : M`, and finite coloring `c : M → κ`, there exist `col : κ`
and `x : n → ℕ+` such that `(x j : ℕ) • d` is `col`-monochromatic and balances the positive- and
negative-entry `ℕ`-multiples row by row. -/
theorem IsPartitionRegular.exists_mono_mulVec_eq_zero_addCommMonoid
    {m n M κ : Type*} [AddCommMonoid M] [Fintype n] [Finite κ] [Nonempty κ]
    {A : Matrix m n ℤ} (hA : A.IsPartitionRegular) (d : M) (c : M → κ) :
    ∃ (col : κ) (x : n → ℕ+),
      (∀ j : n, c ((x j : ℕ) • d) = col) ∧
      (∀ i : m,
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < A i j), (A i j).natAbs • ((x j : ℕ) • d) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ A i j < 0), (A i j).natAbs • ((x j : ℕ) • d)) ∧
      A.mulVec (fun j ↦ (x j : ℤ)) = 0 := by
  classical
  obtain ⟨col, x, hx_col, hx_sol⟩ := hA.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c ((k : ℕ) • d))
  refine ⟨col, x, hx_col, fun i ↦ ?_, hx_sol⟩
  have h1 : ∀ S : Finset n,
      (∑ j ∈ S, (A i j).natAbs • ((x j : ℕ) • d)) =
        (∑ j ∈ S, (A i j).natAbs * (x j : ℕ)) • d := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_nsmul, mul_nsmul']
  rw [h1, h1, sum_pos_natAbs_mul_eq_neg_natAbs_mul hx_sol i]

/-- Additive Rado solutions in an arbitrary abelian group `M` (`zsmul` form). -/
theorem IsPartitionRegular.exists_mono_zsmul_eq_zero_addCommGroup
    {m n M κ : Type*} [AddCommGroup M] [Fintype n] [Finite κ] [Nonempty κ]
    {A : Matrix m n ℤ} (hA : A.IsPartitionRegular) (d : M) (c : M → κ) :
    ∃ (col : κ) (x : n → ℕ+),
      (∀ j : n, c ((x j : ℕ) • d) = col) ∧
      (∀ i : m, ∑ j : n, A i j • ((x j : ℕ) • d) = 0) ∧
      A.mulVec (fun j ↦ (x j : ℤ)) = 0 := by
  classical
  obtain ⟨col, x, hx_col, hx_sol⟩ := hA.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c ((k : ℕ) • d))
  refine ⟨col, x, hx_col, fun i ↦ ?_, hx_sol⟩
  have hrow : ∑ j : n, A i j * (x j : ℤ) = 0 := congrFun hx_sol i
  have hsum : ∀ S : Finset n,
      (∑ j ∈ S, A i j • ((x j : ℕ) • d)) = (∑ j ∈ S, A i j * (x j : ℤ)) • d := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_zsmul, ← natCast_zsmul, mul_zsmul]
  rw [hsum, hrow, zero_zsmul]

end AlgebraicRado

end Matrix

namespace Combinatorics

/-- **Rado's Theorem in Arbitrary Rings**: for any column-finite matrix `A : Matrix m n ℤ`
satisfying Rado's columns condition over `ℚ`, any ring `R`, fixed `d : R`, and finite coloring
`c : R → κ`, there exist `col : κ` and `y : n → ℕ+` such that `(y j : R) * d` is
`col`-monochromatic and satisfies both `A.mulVec (fun j ↦ (y j : ℤ)) = 0` and
`(A.map (Int.castRingHom R)).mulVec (fun j ↦ (y j : R) * d) = 0`. -/
theorem exists_mono_linearRado_in_ring {m n R κ : Type*} [Ring R] [Fintype n]
    [Finite κ] [Nonempty κ] {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) (d : R) (c : R → κ) :
    ∃ (col : κ) (y : n → ℕ+),
      (∀ j : n, c ((y j : R) * d) = col) ∧
      A.mulVec (fun j ↦ (y j : ℤ)) = 0 ∧
      (A.map (Int.castRingHom R)).mulVec (fun j ↦ (y j : R) * d) = 0 := by
  have hpr : A.IsPartitionRegular := Matrix.IsPartitionRegular.of_satisfiesColumnsCondition hA
  obtain ⟨col, y, hy_col, hy_sol⟩ :=
    hpr.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c ((k : R) * d))
  refine ⟨col, y, hy_col, hy_sol, ?_⟩
  ext i
  change ∑ j : n, (A i j : R) * ((y j : R) * d) = 0
  have hrow : ∑ j : n, A i j * (y j : ℤ) = 0 := congrFun hy_sol i
  have hcast : (∑ j : n, (A i j : R) * ((y j : R) * d)) =
      ((∑ j : n, A i j * (y j : ℤ) : ℤ) : R) * d := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
  rw [hcast, hrow, Int.cast_zero, zero_mul]

/-- **Nonzero Monochromatic Rado Solutions in Characteristic-Zero Rings**: for any matrix
`A : Matrix m n ℤ` satisfying Rado's columns condition over `ℚ`, any characteristic-zero ring `R`,
and any finite coloring `c : R → κ`, there exist `col : κ` and a monochromatic nonzero vector
`x : n → R` satisfying `(A.map (Int.castRingHom R)).mulVec x = 0`. -/
theorem exists_mono_nonzero_linearRado_in_ring {m n R κ : Type*} [Ring R] [CharZero R]
    [Fintype n] [Finite κ] [Nonempty κ] {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) (c : R → κ) :
    ∃ (col : κ) (x : n → R),
      (∀ j : n, x j ≠ 0) ∧ (∀ j : n, c (x j) = col) ∧
      (A.map (Int.castRingHom R)).mulVec x = 0 := by
  obtain ⟨col, y, hy_col, _, hy_sol⟩ := exists_mono_linearRado_in_ring hA (1 : R) c
  refine ⟨col, fun j ↦ (y j : R), fun j ↦ Nat.cast_ne_zero.mpr (y j).ne_zero, ?_, ?_⟩
  · intro j; simpa using hy_col j
  · simpa using hy_sol

/-- **Rado's Theorem in Arbitrary Semirings**: for any matrix `A : Matrix m n ℤ` satisfying Rado's
columns condition over `ℚ`, any semiring `R`, fixed `d : R`, and finite coloring `c : R → κ`,
there exist `col : κ` and `y : n → ℕ+` such that `(y j : R) * d` is `col`-monochromatic and
balances the positive- and negative-entry `R`-multiples row by row. -/
theorem exists_mono_linearRado_in_semiring {m n R κ : Type*} [Semiring R] [Fintype n]
    [Finite κ] [Nonempty κ] {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) (d : R) (c : R → κ) :
    ∃ (col : κ) (y : n → ℕ+),
      (∀ j : n, c ((y j : R) * d) = col) ∧
      (∀ i : m,
        ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < A i j), ((A i j).natAbs : R) * ((y j : R) * d) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ A i j < 0),
            ((A i j).natAbs : R) * ((y j : R) * d)) ∧
      A.mulVec (fun j ↦ (y j : ℤ)) = 0 := by
  classical
  have hpr : A.IsPartitionRegular := Matrix.IsPartitionRegular.of_satisfiesColumnsCondition hA
  obtain ⟨col, y, hy_col, hy_sum, hy_sol⟩ :=
    hpr.exists_mono_mulVec_eq_zero_addCommMonoid d c
  refine ⟨col, y, ?_, fun i ↦ ?_, hy_sol⟩
  · intro j; simpa [nsmul_eq_mul] using hy_col j
  · simpa [nsmul_eq_mul] using hy_sum i

end Combinatorics

namespace Matrix

/-! ### 3. Base Cases and Sharpness Counterexamples -/

section BaseAndSharpness

/-- Schur's integer matrix `[1, 1, -1]` is partition regular over `ℕ+`. -/
theorem isPartitionRegular_schurMatrix_int : (schurMatrix ℤ).IsPartitionRegular := by
  have hmap : (schurMatrix ℤ).map (Int.cast : ℤ → ℚ) = schurMatrix ℚ := by
    ext u j; fin_cases j <;> simp [schurMatrix_apply]
  exact IsPartitionRegular.of_satisfiesColumnsCondition
    (hmap ▸ satisfiesColumnsCondition_schurMatrix)

/-- The `2 × 4` coupled Schur-chain matrix representing `x₀ + x₁ - x₂ = 0` and
`x₀ + x₂ - x₃ = 0` (`(x₀, x₁, x₀ + x₁, 2x₀ + x₁)`). -/
def schurChainMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 4) R :=
  of fun i j ↦ if i = 0 then (![1, 1, -1, 0] : Fin 4 → R) j else (![1, 0, 1, -1] : Fin 4 → R) j

/-- Definitional equality for `Matrix.schurChainMatrix`. -/
lemma schurChainMatrix_def (R : Type*) [Ring R] :
    schurChainMatrix R =
      of fun i j ↦ if i = 0 then (![1, 1, -1, 0] : Fin 4 → R) j
        else (![1, 0, 1, -1] : Fin 4 → R) j := by rfl

/-- Entry evaluation of `Matrix.schurChainMatrix R` at `(i, j)`. -/
@[simp, grind =]
lemma schurChainMatrix_apply (R : Type*) [Ring R] (i : Fin 2) (j : Fin 4) :
    schurChainMatrix R i j =
      if i = 0 then (![1, 1, -1, 0] : Fin 4 → R) j else (![1, 0, 1, -1] : Fin 4 → R) j := by rfl

/-- The `2 × 4` matrix `Matrix.schurChainMatrix ℚ` satisfies Rado's columns condition via
`B₀ = {1, 2, 3}` and `B₁ = {0}` (`col 0 = col 1 - col 3`). -/
theorem satisfiesColumnsCondition_schurChainMatrix :
    (schurChainMatrix ℚ).SatisfiesColumnsCondition := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  let B : Fin 2 → Finset (Fin 4) := ![{1, 2, 3}, {0}]
  refine ⟨1, B, fun s ↦ by fin_cases s <;> decide, ?_,
    fun j ↦ by fin_cases j; exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩],
    ?_, ?_⟩
  · intro s₁ s₂ hs j hj₁ hj₂
    fin_cases s₁ <;> fin_cases s₂ <;>
      first | exact hs rfl | (revert hj₁ hj₂; fin_cases j <;> decide)
  · ext i
    change (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), (schurChainMatrix ℚ).col j) i = 0
    rw [Finset.sum_apply, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    fin_cases i <;> norm_num [col, schurChainMatrix]
  · intro s
    have hs : s.succ = (1 : Fin 2) := by fin_cases s; rfl
    rw [hs]
    have hmem (j : Fin 4) (hj : j ∈ B 0) : (schurChainMatrix ℚ).col j ∈ Submodule.span ℚ
        {v : Fin 2 → ℚ | ∃ u : Fin 2, u < (1 : Fin 2) ∧
          ∃ k ∈ B u, (schurChainMatrix ℚ).col k = v} :=
      Submodule.subset_span ⟨0, by decide, j, hj, rfl⟩
    have heq : ∑ j ∈ B 1, (schurChainMatrix ℚ).col j =
        (schurChainMatrix ℚ).col 1 - (schurChainMatrix ℚ).col 3 := by
      ext i; change (∑ j ∈ ({0} : Finset (Fin 4)), (schurChainMatrix ℚ).col j) i = _
      rw [Finset.sum_singleton]; fin_cases i <;> simp [col, schurChainMatrix_apply]
    rw [heq]
    exact Submodule.sub_mem _ (hmem 1 (by decide)) (hmem 3 (by decide))

/-- The coupled `2 × 4` integer system `Matrix.schurChainMatrix ℤ` is partition regular over
`ℕ+`. -/
theorem isPartitionRegular_schurChainMatrix : (schurChainMatrix ℤ).IsPartitionRegular := by
  have hmap : (schurChainMatrix ℤ).map (Int.cast : ℤ → ℚ) = schurChainMatrix ℚ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [schurChainMatrix_apply]
  exact IsPartitionRegular.of_satisfiesColumnsCondition
    (hmap ▸ satisfiesColumnsCondition_schurChainMatrix)

/-- The integer double-value matrix `doubleValueMatrix ℤ` (`2 x₀ - x₁ = 0`) is not partition
regular over `ℕ+`. -/
theorem not_isPartitionRegular_doubleValueMatrix_int :
    ¬ (doubleValueMatrix ℤ).IsPartitionRegular := by
  have hmap : (doubleValueMatrix ℤ).map (Int.cast : ℤ → ℚ) = doubleValueMatrix ℚ := by
    ext u j; fin_cases j <;> simp [doubleValueMatrix_apply]
  rw [← isPartitionRegular_map_intCast_iff, hmap]
  exact not_isPartitionRegular_doubleValueMatrix

/-- The rational cast of `doubleValueMatrix ℤ` fails Rado's columns condition over `ℚ`. -/
theorem not_satisfiesColumnsCondition_doubleValueMatrix_int_rat :
    ¬ ((doubleValueMatrix ℤ).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition := by
  have hmap : (doubleValueMatrix ℤ).map (Int.cast : ℤ → ℚ) = doubleValueMatrix ℚ := by
    ext u j; fin_cases j <;> simp [doubleValueMatrix_apply]
  exact hmap ▸ not_satisfiesColumnsCondition_doubleValueMatrix

/-- Although `2 x₀ - x₁ = 0` is not partition regular, it admits a positive integer solution
`(1, 2)` (showing `1`-color solvability is strictly weaker than partition regularity). -/
theorem exists_one_color_sol_doubleValueMatrix_int :
    ∃ x : Fin 2 → ℕ+, (doubleValueMatrix ℤ).mulVec (fun j ↦ (x j : ℤ)) = 0 := by
  refine ⟨![1, 2], ?_⟩
  rw [doubleValueMatrix_def, singleEqMatrix_mulVec_eq_zero_iff]
  simp [Fin.sum_univ_two]

/-- The `2 × 3` matrix coupling Schur's equation `x₀ + x₁ - x₂ = 0` (row `0`) with the `3`-term
arithmetic progression equation `x₀ - 2 x₁ + x₂ = 0` (row `1`). -/
def coupledSchurArithProgMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 3) R :=
  of fun i j ↦ if i = 0 then (![1, 1, -1] : Fin 3 → R) j else (![1, -2, 1] : Fin 3 → R) j

/-- Definitional equality for `Matrix.coupledSchurArithProgMatrix`. -/
lemma coupledSchurArithProgMatrix_def (R : Type*) [Ring R] :
    coupledSchurArithProgMatrix R =
      of fun i j ↦ if i = 0 then (![1, 1, -1] : Fin 3 → R) j
        else (![1, -2, 1] : Fin 3 → R) j := by rfl

/-- Entry evaluation of `Matrix.coupledSchurArithProgMatrix R` at `(i, j)`. -/
@[simp, grind =]
lemma coupledSchurArithProgMatrix_apply (R : Type*) [Ring R] (i : Fin 2) (j : Fin 3) :
    coupledSchurArithProgMatrix R i j =
      if i = 0 then (![1, 1, -1] : Fin 3 → R) j else (![1, -2, 1] : Fin 3 → R) j := by rfl

/-- The coupled system `Matrix.coupledSchurArithProgMatrix ℤ` admits the positive solution
`(1, 2, 3)`. -/
theorem exists_pos_sol_coupledSchurArithProgMatrix :
    ∃ x : Fin 3 → ℕ+, (coupledSchurArithProgMatrix ℤ).mulVec (fun j ↦ (x j : ℤ)) = 0 := by
  refine ⟨![1, 2, 3], ?_⟩
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Row `0` of `Matrix.coupledSchurArithProgMatrix ℤ` (`x₀ + x₁ - x₂ = 0`) is individually
partition regular over `ℕ+`. -/
theorem isPartitionRegular_coupledSchurArithProgMatrix_row0 :
    (of fun (_ : Unit) (j : Fin 3) ↦ coupledSchurArithProgMatrix ℤ 0 j).IsPartitionRegular := by
  have heq : (of fun (_ : Unit) (j : Fin 3) ↦ coupledSchurArithProgMatrix ℤ 0 j) =
      schurMatrix ℤ := by
    ext u j; fin_cases j <;> simp [coupledSchurArithProgMatrix_apply, schurMatrix_apply]
  exact heq ▸ isPartitionRegular_schurMatrix_int

/-- Row `1` of `Matrix.coupledSchurArithProgMatrix ℤ` (`x₀ - 2 x₁ + x₂ = 0`) is individually
partition regular over `ℕ+`. -/
theorem isPartitionRegular_coupledSchurArithProgMatrix_row1 :
    (of fun (_ : Unit) (j : Fin 3) ↦ coupledSchurArithProgMatrix ℤ 1 j).IsPartitionRegular := by
  have heq : ((of fun (_ : Unit) (j : Fin 3) ↦ coupledSchurArithProgMatrix ℤ 1 j).map
      (Int.cast : ℤ → ℚ)) = arithProgMatrix ℚ := by
    ext u j; fin_cases j <;> simp [coupledSchurArithProgMatrix_apply, arithProgMatrix_apply]
  rw [← isPartitionRegular_map_intCast_iff, heq]
  exact isPartitionRegular_arithProgMatrix

/-- Sharpness of joint columns condition: even though each row of
`Matrix.coupledSchurArithProgMatrix ℤ` is individually partition regular and the system has
positive integer solutions, the coupled `2 × 3` system is not partition regular over `ℕ+`. -/
theorem not_isPartitionRegular_coupledSchurArithProgMatrix :
    ¬ (coupledSchurArithProgMatrix ℤ).IsPartitionRegular := by
  intro hpr
  apply not_isPartitionRegular_doubleValueMatrix_int
  rw [isPartitionRegular_iff] at hpr ⊢
  intro κ _ _ c
  obtain ⟨x, hx_mono, hx_sol⟩ := hpr κ c
  obtain ⟨col, hx_col⟩ := isMonoVec_iff.mp hx_mono
  have h0 : (x 0 : ℤ) + (x 1 : ℤ) - (x 2 : ℤ) = 0 := by
    have hr := congrFun hx_sol 0
    simp [mulVec, dotProduct, Fin.sum_univ_three] at hr
    linarith
  have h1 : (x 0 : ℤ) - 2 * (x 1 : ℤ) + (x 2 : ℤ) = 0 := by
    have hr := congrFun hx_sol 1
    simp [mulVec, dotProduct, Fin.sum_univ_three] at hr
    linarith
  refine ⟨![x 0, x 1], isMonoVec_iff.mpr ⟨col, fun j ↦ by fin_cases j <;> exact hx_col _⟩, ?_⟩
  rw [doubleValueMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Consequently, `Matrix.coupledSchurArithProgMatrix ℤ` fails Rado's columns condition over
`ℚ`. -/
theorem not_satisfiesColumnsCondition_coupledSchurArithProgMatrix :
    ¬ ((coupledSchurArithProgMatrix ℤ).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition := by
  rw [← isPartitionRegular_iff_satisfiesColumnsCondition_int]
  exact not_isPartitionRegular_coupledSchurArithProgMatrix

end BaseAndSharpness

end Matrix

namespace Combinatorics

/-- **Multiplicative Schur Theorem** in any commutative monoid `G`: for every `g : G` and nonempty
finite coloring `c : G → κ`, there exist `col : κ` and `x y z : ℕ+` such that `g ^ (x : ℕ)`,
`g ^ (y : ℕ)`, and `g ^ (z : ℕ)` all receive color `col` and satisfy
`g ^ (x : ℕ) * g ^ (y : ℕ) = g ^ (z : ℕ)`. -/
theorem exists_mono_mul_schur_commMonoid {G κ : Type*} [CommMonoid G] [Finite κ] [Nonempty κ]
    (g : G) (c : G → κ) :
    ∃ (col : κ) (x y z : ℕ+),
      c (g ^ (x : ℕ)) = col ∧ c (g ^ (y : ℕ)) = col ∧ c (g ^ (z : ℕ)) = col ∧
      g ^ (x : ℕ) * g ^ (y : ℕ) = g ^ (z : ℕ) := by
  obtain ⟨col, v, hv_col, hv_eq, _⟩ :=
    Matrix.isPartitionRegular_schurMatrix_int.exists_mono_pow_eq_commMonoid g c
  refine ⟨col, v 0, v 1, v 2, hv_col 0, hv_col 1, hv_col 2, ?_⟩
  have heq := hv_eq ()
  have hpos : (Finset.univ.filter fun j : Fin 3 ↦ (0 : ℤ) < Matrix.schurMatrix ℤ () j) =
      {0, 1} := by
    ext j; fin_cases j <;> simp [Matrix.schurMatrix_apply]
  have hneg : (Finset.univ.filter fun j : Fin 3 ↦ Matrix.schurMatrix ℤ () j < 0) = {2} := by
    ext j; fin_cases j <;> simp [Matrix.schurMatrix_apply]
  rw [hpos, hneg, Finset.prod_pair (by decide), Finset.prod_singleton] at heq
  simpa [Matrix.schurMatrix_apply] using heq

end Combinatorics
