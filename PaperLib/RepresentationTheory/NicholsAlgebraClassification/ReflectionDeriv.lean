module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.ReflectionOps

/-!
# Skew-Derivations and Reflected Nichols Surjection on the Truncated Ore Extension

This file constructs the right skew-derivations on `oreAlgebra q i N` realizing
`r3Rsd Q' k` for the reflected braiding `Q' = valMatrix (reflMatrix q i)`:

1. **Self-direction derivation (`k = i`)**: `oreDerivOpI`, `oreDerivI_oreMulLeft`, `oreDerivI_oreZ`.
2. **Off-diagonal derivation (`k ≠ i`)**: `phiK`, `deltaK`, `coinvDeltaK`, `oreDerivOpNe`,
   `oreDerivNe_oreMulLeft`, `oreDerivNe_oreZ`.
3. **Canonical quotient morphism**: `oreDeriv`, `oreDeriv_orePsiEnd`,
   `ker_orePsi_le_nicholsRadical`, `oreToReflected : oreAlgebra q i N →ₐ[K] NicholsAlgebra Q'`,
   and `oreToReflected_surjective`.
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue
open scoped TensorProduct

section OreDerivations

variable {I K : Type*} [Field K]

/-- Operator `Y_i` on `Fin N → coinvSubalg q i` implementing `∂'^R_i` via graded commutator. -/
noncomputable def oreDerivOpI (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r :=
    coinvBraidedAdjoint q i (v r) +
      if h : (r : ℕ) + 1 < N then
        (-(((q i i)⁻¹ : Kˣ).val ^ ((r : ℕ) + 1) * qInt (q i i : K) ((r : ℕ) + 1))) •
          coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩)
      else 0
  map_add' u v := funext fun r ↦ by
    let c : K := -(((q i i)⁻¹ : Kˣ).val ^ ((r : ℕ) + 1) * qInt (q i i : K) ((r : ℕ) + 1))
    change coinvBraidedAdjoint q i (u r + v r) +
        (if h : (r : ℕ) + 1 < N then
          c • coinvRowTwist q i i (u ⟨(r : ℕ) + 1, h⟩ + v ⟨(r : ℕ) + 1, h⟩)
        else 0) =
      (coinvBraidedAdjoint q i (u r) +
        if h : (r : ℕ) + 1 < N then c • coinvRowTwist q i i (u ⟨(r : ℕ) + 1, h⟩) else 0) +
      (coinvBraidedAdjoint q i (v r) +
        if h : (r : ℕ) + 1 < N then c • coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩) else 0)
    rw [map_add]
    split_ifs with h
    · rw [map_add, smul_add]; abel
    · abel
  map_smul' c v := funext fun r ↦ by
    change coinvBraidedAdjoint q i (c • v r) +
        (if h : (r : ℕ) + 1 < N then
          (-(((q i i)⁻¹ : Kˣ).val ^ ((r : ℕ) + 1) * qInt (q i i : K) ((r : ℕ) + 1))) •
            coinvRowTwist q i i (c • v ⟨(r : ℕ) + 1, h⟩)
        else 0) =
      c • (coinvBraidedAdjoint q i (v r) +
        if h : (r : ℕ) + 1 < N then
          (-(((q i i)⁻¹ : Kˣ).val ^ ((r : ℕ) + 1) * qInt (q i i : K) ((r : ℕ) + 1))) •
            coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩)
        else 0)
    rw [map_smul, smul_add]
    congr 1
    split_ifs with h
    · rw [map_smul, smul_comm]
    · simp

theorem oreDerivI_oreMulLeft (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a : coinvSubalg q i) :
    oreMulLeft q i N a * oreDerivOpI q i N -
        oreDerivOpI q i N * oreConj q i i N (oreMulLeft q i N a) =
      oreMulLeft q i N (-coinvBraidedAdjoint q i (coinvInvRowTwist q i i a)) := by
  rw [oreConj_oreMulLeft]
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  have htw : coinvTwistOp q i i a = coinvInvRowTwist q i i a :=
    Subtype.ext (coinvTwistOp_self_apply q i a)
  rw [htw]
  let c_r : K := -(((q i i)⁻¹ : Kˣ).val ^ ((r : ℕ) + 1) * qInt (q i i : K) ((r : ℕ) + 1))
  have had_mul : ∀ x y : NicholsAlgebra (valMatrix q),
      nicholsBraidedAdjoint (valMatrix q) i (x * y) =
        nicholsBraidedAdjoint (valMatrix q) i x * y +
          nicholsRowTwist (valMatrix q) i x * nicholsBraidedAdjoint (valMatrix q) i y :=
    fun x y ↦ by
      simp only [nicholsBraidedAdjoint_apply, map_mul, mul_sub, sub_mul, mul_assoc]; abel
  change a.val * (nicholsBraidedAdjoint (valMatrix q) i (v r).val +
      (if h : (r : ℕ) + 1 < N then
        c_r • coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩) else 0).val) -
    (nicholsBraidedAdjoint (valMatrix q) i (nicholsInvRowTwist q i a.val * (v r).val) +
      (if h : (r : ℕ) + 1 < N then
        c_r • coinvRowTwist q i i (coinvInvRowTwist q i i a * v ⟨(r : ℕ) + 1, h⟩) else 0).val) =
    -(nicholsBraidedAdjoint (valMatrix q) i (nicholsInvRowTwist q i a.val)) * (v r).val
  rw [had_mul, nicholsRowTwist_invRowTwist, mul_add, neg_mul]
  split_ifs with h
  · change a.val * nicholsBraidedAdjoint (valMatrix q) i (v r).val +
        a.val * (c_r • nicholsRowTwist (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) -
      (nicholsBraidedAdjoint (valMatrix q) i (nicholsInvRowTwist q i a.val) * (v r).val +
          a.val * nicholsBraidedAdjoint (valMatrix q) i (v r).val +
        c_r • nicholsRowTwist (valMatrix q) i (nicholsInvRowTwist q i a.val *
          (v ⟨(r : ℕ) + 1, h⟩).val)) = _
    rw [map_mul, nicholsRowTwist_invRowTwist, Algebra.mul_smul_comm]
    abel
  · simp only [Subalgebra.coe_zero, mul_zero, add_zero]
    abel

theorem oreDerivI_oreZ (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreZ q i N * oreDerivOpI q i N -
        oreDerivOpI q i N * oreConj q i i N (oreZ q i N) = 1 := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  rw [oreConj_oreZ, reflMatrix_self_self, Algebra.mul_smul_comm]
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  let u : K := (q i i : K)
  let uinv : K := ((q i i)⁻¹ : Kˣ).val
  have hu_inv : u * uinv = 1 := Units.mul_inv (q i i)
  have hinv_u : uinv * u = 1 := Units.inv_mul (q i i)
  let c : ℕ → K := fun k ↦ -(uinv ^ (k + 1) * qInt u (k + 1))
  have hDad : ∀ x : NicholsAlgebra (valMatrix q),
      nicholsSkewDeriv (valMatrix q) i (nicholsBraidedAdjoint (valMatrix q) i x) -
          u • nicholsBraidedAdjoint (valMatrix q) i (nicholsSkewDeriv (valMatrix q) i x) =
        x - nicholsColTwist (valMatrix q) i (nicholsRowTwist (valMatrix q) i x) := fun x ↦ by
    rw [nicholsBraidedAdjoint_apply, nicholsBraidedAdjoint_apply, map_sub, nicholsSkewDeriv_mul,
      nicholsSkewDeriv_mul, nicholsSkewDeriv_ι_self, one_mul, mul_one, nicholsColTwist_ι,
      nicholsSkewDeriv_rowTwist, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_sub]
    change x + u • (ι (valMatrix q) i * nicholsSkewDeriv (valMatrix q) i x) -
        (u • (nicholsRowTwist (valMatrix q) i (nicholsSkewDeriv (valMatrix q) i x) *
            ι (valMatrix q) i) +
          nicholsColTwist (valMatrix q) i (nicholsRowTwist (valMatrix q) i x)) -
      (u • (ι (valMatrix q) i * nicholsSkewDeriv (valMatrix q) i x) -
        u • (nicholsRowTwist (valMatrix q) i (nicholsSkewDeriv (valMatrix q) i x) *
          ι (valMatrix q) i)) = _
    abel
  have hTad : ∀ x : NicholsAlgebra (valMatrix q),
      nicholsColTwist (valMatrix q) i (nicholsBraidedAdjoint (valMatrix q) i x) =
        u • nicholsBraidedAdjoint (valMatrix q) i (nicholsColTwist (valMatrix q) i x) := fun x ↦ by
    rw [nicholsBraidedAdjoint_apply, nicholsBraidedAdjoint_apply, map_sub, map_mul, map_mul,
      nicholsColTwist_ι, ← nicholsRowTwist_colTwist_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_sub]
    rfl
  change ((oreZ q i N (oreDerivOpI q i N v) r).val -
      u • (oreDerivOpI q i N (oreZ q i N v) r).val) = (v r).val
  simp only [oreZ_apply, Subalgebra.coe_add]
  change (nicholsSkewDeriv (valMatrix q) i
        (nicholsBraidedAdjoint (valMatrix q) i (v r).val +
          (if h : (r : ℕ) + 1 < N then
            c (r : ℕ) • coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩) else 0).val) +
      (if h : 0 < (r : ℕ) then
        coinvColTwist q i i (oreDerivOpI q i N v ⟨(r : ℕ) - 1, by omega⟩) else 0).val) -
    u • (nicholsBraidedAdjoint (valMatrix q) i
        (nicholsSkewDeriv (valMatrix q) i (v r).val +
          (if h : 0 < (r : ℕ) then
            coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0).val) +
      (if h : (r : ℕ) + 1 < N then
        c (r : ℕ) • coinvRowTwist q i i (oreZ q i N v ⟨(r : ℕ) + 1, h⟩) else 0).val) = (v r).val
  rw [map_add, map_add, smul_add, smul_add]
  -- Decompose the shift-`Y_i` terms into `ad` and `R_i` pieces
  have hS_Y : (if h : 0 < (r : ℕ) then
      coinvColTwist q i i (oreDerivOpI q i N v ⟨(r : ℕ) - 1, by omega⟩) else 0).val =
      (if h : 0 < (r : ℕ) then
        u • nicholsBraidedAdjoint (valMatrix q) i
          (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) +
        c ((r : ℕ) - 1) • nicholsColTwist (valMatrix q) i (nicholsRowTwist (valMatrix q) i
            (v r).val)
      else 0) := by
    split_ifs with h
    · have hlt : (r : ℕ) - 1 + 1 < N := by omega
      have hfin : (⟨(r : ℕ) - 1 + 1, hlt⟩ : Fin N) = r := Fin.ext (by dsimp; omega)
      change nicholsColTwist (valMatrix q) i
        (nicholsBraidedAdjoint (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val +
          (if h' : (r : ℕ) - 1 + 1 < N then
            c ((r : ℕ) - 1) • coinvRowTwist q i i (v ⟨(r : ℕ) - 1 + 1, h'⟩) else 0).val) = _
      simp only [hlt, ↓reduceDIte, hfin, map_add, SetLike.val_smul, map_smul, hTad]
      rfl
    · rfl
  have hY_S : (if h : (r : ℕ) + 1 < N then
      c (r : ℕ) • coinvRowTwist q i i (oreZ q i N v ⟨(r : ℕ) + 1, h⟩) else 0).val =
      (if h : (r : ℕ) + 1 < N then
        c (r : ℕ) • nicholsRowTwist (valMatrix q) i
          (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) +
        c (r : ℕ) • nicholsColTwist (valMatrix q) i (nicholsRowTwist (valMatrix q) i (v r).val)
      else 0) := by
    split_ifs with h
    · have hpos : 0 < (r : ℕ) + 1 := Nat.succ_pos _
      have hfin : (⟨(r : ℕ) + 1 - 1, by omega⟩ : Fin N) = r := Fin.ext (by dsimp)
      change c (r : ℕ) • nicholsRowTwist (valMatrix q) i
        (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val +
          (if h' : 0 < (r : ℕ) + 1 then
            coinvColTwist q i i (v ⟨(r : ℕ) + 1 - 1, by omega⟩) else 0).val) = _
      simp only [hpos, ↓reduceDIte, hfin, map_add, smul_add]
      exact congrArg (_ + c (r : ℕ) • ·) (nicholsRowTwist_colTwist_comm (valMatrix q) i i (v r).val)
    · rfl
  have hD_Y1 : nicholsSkewDeriv (valMatrix q) i
      (if h : (r : ℕ) + 1 < N then
        c (r : ℕ) • coinvRowTwist q i i (v ⟨(r : ℕ) + 1, h⟩) else 0).val =
      u • (if h : (r : ℕ) + 1 < N then
        c (r : ℕ) • nicholsRowTwist (valMatrix q) i
          (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) else 0) := by
    split_ifs with h
    · change nicholsSkewDeriv (valMatrix q) i
        (c (r : ℕ) • nicholsRowTwist (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) = _
      rw [map_smul, nicholsSkewDeriv_rowTwist, smul_comm]
      rfl
    · simp
  have had_T : u • nicholsBraidedAdjoint (valMatrix q) i
      (if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0).val =
      (if h : 0 < (r : ℕ) then
        u • nicholsBraidedAdjoint (valMatrix q) i
          (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) else 0) := by
    split_ifs with h
    · rfl
    · simp
  rw [hS_Y, hY_S, hD_Y1, had_T]
  -- Simplify the scalar coefficient of `T_i (R_i (v r))`
  let tr := nicholsColTwist (valMatrix q) i (nicholsRowTwist (valMatrix q) i (v r).val)
  have hcoeff :
      (if h : 0 < (r : ℕ) then c ((r : ℕ) - 1) else 0) -
        u * (if h : (r : ℕ) + 1 < N then c (r : ℕ) else 0) = 1 := by
    by_cases hr0 : 0 < (r : ℕ)
    · by_cases hr1 : (r : ℕ) + 1 < N
      · simp only [hr0, hr1, ↓reduceDIte, c, Nat.sub_add_cancel hr0]
        calc -(uinv ^ (r : ℕ) * qInt u (r : ℕ)) - u * -(uinv ^ ((r : ℕ) + 1) * qInt u ((r : ℕ) + 1))
            = -(uinv ^ (r : ℕ) * qInt u (r : ℕ)) +
                u * (uinv ^ (r : ℕ) * uinv * (qInt u (r : ℕ) + u ^ (r : ℕ))) := by
              rw [pow_succ, qInt_succ]; ring
          _ = -(uinv ^ (r : ℕ) * qInt u (r : ℕ)) +
                uinv ^ (r : ℕ) * (u * uinv) * qInt u (r : ℕ) +
                (uinv * u) ^ (r : ℕ) * (u * uinv) := by
              rw [mul_pow]; ring
          _ = 1 := by rw [hu_inv, hinv_u, one_pow]; ring
      · simp only [hr0, hr1, ↓reduceDIte, mul_zero, sub_zero, c, Nat.sub_add_cancel hr0]
        have hrN : (r : ℕ) + 1 = N := by omega
        have hqN : qInt u N = 0 := qInt_eq_zero_of_quantumTruncOrder_eq_coe hN
        have hqN' : qInt u (r : ℕ) + u ^ (r : ℕ) = 0 := by
          rw [← qInt_succ, hrN]; exact hqN
        have hqr : qInt u (r : ℕ) = -(u ^ (r : ℕ)) := eq_neg_of_add_eq_zero_left hqN'
        rw [hqr, mul_neg, neg_neg, ← mul_pow, hinv_u, one_pow]
    · have hr_lt : (r : ℕ) + 1 < N := by omega
      have hreq0 : (r : ℕ) = 0 := by omega
      simp only [hr0, hr_lt, ↓reduceDIte, c]
      rw [hreq0, zero_add, pow_one, qInt_one_right, mul_one, zero_sub, mul_neg, neg_neg, hu_inv]
  have hcomb :
      (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) +
          c ((r : ℕ) - 1) • tr else 0) -
        (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) else 0) +
      (u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) else 0) -
        u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) +
          c (r : ℕ) • tr else 0)) =
      tr := by
    have hA : (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) +
          c ((r : ℕ) - 1) • tr else 0) -
        (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) else 0) =
        (if h : 0 < (r : ℕ) then c ((r : ℕ) - 1) else 0) • tr := by
      split_ifs <;> simp
    have hB : u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) else 0) -
        u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) +
          c (r : ℕ) • tr else 0) =
        -((u * (if h : (r : ℕ) + 1 < N then c (r : ℕ) else 0)) • tr) := by
      split_ifs with h
      · rw [smul_add, smul_smul, smul_smul]; abel
      · simp
    rw [hA, hB, ← sub_eq_add_neg, Algebra.smul_def, Algebra.smul_def, ← sub_mul, ← map_sub,
      hcoeff, map_one, one_mul]
  have hDad_v := hDad (v r).val
  calc
    nicholsSkewDeriv (valMatrix q) i (nicholsBraidedAdjoint (valMatrix q) i (v r).val) +
        u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) else 0) +
        (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) +
          c ((r : ℕ) - 1) • tr else 0) -
      (u • nicholsBraidedAdjoint (valMatrix q) i (nicholsSkewDeriv (valMatrix q) i (v r).val) +
        (if h : 0 < (r : ℕ) then
          u • nicholsBraidedAdjoint (valMatrix q) i
            (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) else 0) +
        u • (if h : (r : ℕ) + 1 < N then
          c (r : ℕ) • nicholsRowTwist (valMatrix q) i
            (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) +
          c (r : ℕ) • tr else 0))
        = (nicholsSkewDeriv (valMatrix q) i (nicholsBraidedAdjoint (valMatrix q) i (v r).val) -
            u • nicholsBraidedAdjoint (valMatrix q) i (nicholsSkewDeriv (valMatrix q) i
                (v r).val)) +
          ((if h : 0 < (r : ℕ) then
              u • nicholsBraidedAdjoint (valMatrix q) i
                (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) +
              c ((r : ℕ) - 1) • tr else 0) -
            (if h : 0 < (r : ℕ) then
              u • nicholsBraidedAdjoint (valMatrix q) i
                (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) else 0) +
          (u • (if h : (r : ℕ) + 1 < N then
              c (r : ℕ) • nicholsRowTwist (valMatrix q) i
                (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) else 0) -
            u • (if h : (r : ℕ) + 1 < N then
              c (r : ℕ) • nicholsRowTwist (valMatrix q) i
                (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) + 1, h⟩).val) +
              c (r : ℕ) • tr else 0))) := by abel
    _ = ((v r).val - tr) + tr := by rw [hDad_v, hcomb]
    _ = (v r).val := sub_add_cancel _ _

private theorem tensor_eq_zero_of_forall_lid_map {M : Type*} [Ring M] [Algebra K M]
    {z : M ⊗[K] M}
    (h : ∀ f : M →ₗ[K] K, TensorProduct.lid K M (TensorProduct.map f LinearMap.id z) = 0) :
    z = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace K M
  have hexp : ∀ t : M ⊗[K] M, ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex K M))
      (g : Module.Basis.ofVectorSpaceIndex K M → M), t = ∑ b ∈ s, B b ⊗ₜ[K] g b := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      refine ⟨(B.repr m).support, fun b ↦ B.repr m b • n, ?_⟩
      have hrepr : ∑ b ∈ (B.repr m).support, B.repr m b • B b = m := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr m
      conv_lhs => rw [← hrepr]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun b _ ↦ TensorProduct.smul_tmul _ _ _
    | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, g₁, ht₁⟩
      rcases ih₂ with ⟨s₂, g₂, ht₂⟩
      refine ⟨s₁ ∪ s₂, fun b ↦ (if b ∈ s₁ then g₁ b else 0) + (if b ∈ s₂ then g₂ b else 0), ?_⟩
      rw [ht₁, ht₂]
      have h1 : ∑ b ∈ s₁, B b ⊗ₜ[K] g₁ b =
          ∑ b ∈ s₁ ∪ s₂, B b ⊗ₜ[K] (if b ∈ s₁ then g₁ b else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun b hb ↦ by simp [hb]
        · intro b _ hb; simp [hb]
      have h2 : ∑ b ∈ s₂, B b ⊗ₜ[K] g₂ b =
          ∑ b ∈ s₁ ∪ s₂, B b ⊗ₜ[K] (if b ∈ s₂ then g₂ b else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun b hb ↦ by simp [hb]
        · intro b _ hb; simp [hb]
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ (TensorProduct.tmul_add _ _ _).symm
  rcases hexp z with ⟨s, g, hz⟩
  rw [hz]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hgb : g b = 0 := by
    have h0 := h (B.coord b)
    rw [hz, map_sum, map_sum, Finset.sum_eq_single b] at h0
    · simpa using h0
    · intro b' _ hb'
      simp [B.coord_apply, B.repr_self, hb']
    · intro hnot; exact absurd hb hnot
  rw [hgb, TensorProduct.tmul_zero]

private theorem sum_left_nicholsMultiDegProj_eq (q : Matrix I I K)
    (z : NicholsAlgebra q ⊗[K] NicholsAlgebra q) :
    ∃ s : Finset (I →₀ ℕ), ∀ s' : Finset (I →₀ ℕ), s ⊆ s' →
      z = ∑ d ∈ s', TensorProduct.map (nicholsMultiDegProj q d) LinearMap.id z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rcases sum_nicholsMultiDegProj_eq q a with ⟨s, hs⟩
    refine ⟨s, fun s' hss' ↦ ?_⟩
    have ha' : ∑ d ∈ s', nicholsMultiDegProj q d a = a := by
      conv_lhs => rw [← hs]
      simp only [map_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ d₀ ∈ s, ∑ d ∈ s', nicholsMultiDegProj q d (nicholsMultiDegProj q d₀ a) =
          nicholsMultiDegProj q d₀ a := fun d₀ hd₀ ↦ by
        rw [Finset.sum_eq_single d₀]
        · exact nicholsMultiDegProj_idempotent q d₀ a
        · intro d _ hdd0; exact nicholsMultiDegProj_comp_of_ne q hdd0 a
        · intro hnot; exact absurd (hss' hd₀) hnot
      rw [Finset.sum_congr rfl hterm, hs]
    conv_lhs => rw [← ha']
    rw [TensorProduct.sum_tmul]
    rfl
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, h₁⟩
    rcases ih₂ with ⟨s₂, h₂⟩
    refine ⟨s₁ ∪ s₂, fun s' hs' ↦ ?_⟩
    conv_lhs =>
      rw [h₁ s' (Finset.subset_union_left.trans hs'), h₂ s' (Finset.subset_union_right.trans hs')]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ (map_add _ _ _).symm

private theorem map_proj_zero_nicholsCoproduct (q : Matrix I I K) (x : NicholsAlgebra q) :
    TensorProduct.map (nicholsMultiDegProj q 0) LinearMap.id (nicholsCoproduct q x) =
      (1 : NicholsAlgebra q) ⊗ₜ[K] x := by
  have hgen : ∀ z : NicholsAlgebra q ⊗[K] NicholsAlgebra q,
      TensorProduct.map (nicholsMultiDegProj q 0) LinearMap.id z =
        (1 : NicholsAlgebra q) ⊗ₜ[K]
          TensorProduct.lid K (NicholsAlgebra q)
            (TensorProduct.map (counit q).toLinearMap LinearMap.id z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, TensorProduct.lid_tmul]
      have h0 : nicholsMultiDegProj q 0 a = counit q a • (1 : NicholsAlgebra q) := by
        have hmem : nicholsMultiDegProj q 0 a ∈ nicholsMultiDegSubmodule q 0 := ⟨a, rfl⟩
        rw [nicholsMultiDegSubmodule_zero_eq_span_one q hmem, counit_nicholsMultiDegProj_zero,
          Algebra.algebraMap_eq_smul_one]
      rw [h0, TensorProduct.smul_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, ih₁, ih₂]
  rw [hgen, counit_left_nicholsCoproduct]

private theorem nicholsCoproduct_coinv_right_proj_self_eq_zero (q : Matrix I I Kˣ) (i : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    {s : ℕ} (hs : s ≠ 0) {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    TensorProduct.map LinearMap.id (nicholsMultiDegProj (valMatrix q) (s • Finsupp.single i 1))
        (nicholsCoproduct (valMatrix q) x) = 0 := by
  refine tensor_eq_zero_of_forall_lid_map fun f ↦ ?_
  let y : NicholsAlgebra (valMatrix q) :=
    TensorProduct.lid K (NicholsAlgebra (valMatrix q))
      (TensorProduct.map f LinearMap.id (nicholsCoproduct (valMatrix q) x))
  have hlid_comm : ∀ (g : NicholsAlgebra (valMatrix q) →ₗ[K] NicholsAlgebra (valMatrix q))
      (z : NicholsAlgebra (valMatrix q) ⊗[K] NicholsAlgebra (valMatrix q)),
      g (TensorProduct.lid K (NicholsAlgebra (valMatrix q)) (TensorProduct.map f LinearMap.id z)) =
        TensorProduct.lid K (NicholsAlgebra (valMatrix q))
          (TensorProduct.map f LinearMap.id (TensorProduct.map LinearMap.id g z)) := fun g z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [map_smul]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hy_coinv : y ∈ coinvSubalg q i := by
    rw [mem_coinvSubalg_iff, hlid_comm, nicholsCoproduct_rightSkewDeriv, hx, map_zero, map_zero,
      map_zero]
  rw [← hlid_comm]
  exact coinvSubalg_multiDeg_self_eq_zero q i hN hadm hs hy_coinv

/-- The cumulative nonzero Serre scalar `∏_{s < m_k} serreFactor Q i k s`. -/
noncomputable def serreScale (q : Matrix I I Kˣ) (i k : I) : K :=
  ∏ s ∈ Finset.range (rootStringLen (valMatrix q) i k), serreFactor (valMatrix q) i k s

theorem serreScale_ne_zero (q : Matrix I I Kˣ) (i k : I) : serreScale q i k ≠ 0 := by
  rw [serreScale, Finset.prod_ne_zero_iff]
  intro s hs
  exact serreFactor_ne_zero_of_lt_rootStringLen (Finset.mem_range.mp hs)

/-- Linear functional `φ_k : NicholsAlgebra (valMatrix q) →ₗ[K] K` supported on multi-degree
`d_k = m_k • e_i + e_k`, normalized so `φ_k (y_{k, m_k}) = 1`. -/
noncomputable def phiK (q : Matrix I I Kˣ) (i k : I) :
    NicholsAlgebra (valMatrix q) →ₗ[K] K :=
  let d_k : I →₀ ℕ := rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1
  (serreScale q i k)⁻¹ •
    ((counit (valMatrix q)).toLinearMap.comp
      ((nicholsSkewDeriv (valMatrix q) k).comp
        (((nicholsSkewDeriv (valMatrix q) i) ^ rootStringLen (valMatrix q) i k).comp
          (nicholsMultiDegProj (valMatrix q) d_k))))

theorem phiK_multiDegProj (q : Matrix I I Kˣ) (i k : I) (y : NicholsAlgebra (valMatrix q)) :
    phiK q i k y =
      phiK q i k (nicholsMultiDegProj (valMatrix q)
        (rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1) y) := by
  simp only [phiK, LinearMap.smul_apply, LinearMap.comp_apply, nicholsMultiDegProj_idempotent]

theorem phiK_rootVector_self (q : Matrix I I Kˣ) {i k : I} (hik : i ≠ k) :
    phiK q i k (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k)) = 1 := by
  let m := rootStringLen (valMatrix q) i k
  let d_k := m • Finsupp.single i 1 + Finsupp.single k 1
  have hmem := nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i k m
  have hproj : nicholsMultiDegProj (valMatrix q) d_k (nicholsRootVector (valMatrix q) i k m) =
      nicholsRootVector (valMatrix q) i k m :=
    (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp hmem
  have hiter : ∀ s : ℕ,
      ((nicholsSkewDeriv (valMatrix q) i) ^ s) (nicholsRootVector (valMatrix q) i k s) =
        (∏ t ∈ Finset.range s, serreFactor (valMatrix q) i k t) • ι (valMatrix q) k := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, mul_apply_eq_comp, nicholsSkewDeriv_nicholsRootVector_self_succ _ hik s,
        map_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm]
  simp only [phiK, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change (serreScale q i k)⁻¹ • counit (valMatrix q) (nicholsSkewDeriv (valMatrix q) k
    (((nicholsSkewDeriv (valMatrix q) i) ^ m)
      (nicholsMultiDegProj (valMatrix q) d_k (nicholsRootVector (valMatrix q) i k m)))) = 1
  rw [hproj, hiter m, map_smul, nicholsSkewDeriv_ι_self, map_smul, map_one, smul_eq_mul,
    smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (serreScale_ne_zero q i k)

/-- Coproduct contraction `δ_k(x) = rid ((id ⊗ φ_k) (Δ_B x))` on `NicholsAlgebra (valMatrix q)`. -/
noncomputable def deltaK (q : Matrix I I Kˣ) (i k : I) :
    NicholsAlgebra (valMatrix q) →ₗ[K] NicholsAlgebra (valMatrix q) :=
  (TensorProduct.rid K (NicholsAlgebra (valMatrix q))).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (phiK q i k)).comp (nicholsCoproduct (valMatrix q)))

theorem deltaK_one (q : Matrix I I Kˣ) (i k : I) : deltaK q i k 1 = 0 := by
  simp only [deltaK, LinearMap.comp_apply, nicholsCoproduct_one, TensorProduct.map_tmul,
    LinearMap.id_apply]
  have hd_ne : rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1 ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : I →₀ ℕ ↦ f k) h0
    simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.single_eq_same,
      zero_apply] at hk
    omega
  have h1proj : nicholsMultiDegProj (valMatrix q)
      (rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1) 1 = 0 := by
    have h1 := one_mem_nicholsMultiDegSubmodule_zero (valMatrix q)
    rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp h1]
    exact nicholsMultiDegProj_comp_of_ne (valMatrix q) hd_ne _
  rw [phiK_multiDegProj, h1proj, map_zero, TensorProduct.tmul_zero, map_zero]

theorem deltaK_skewDeriv (q : Matrix I I Kˣ) (i k : I) (x : NicholsAlgebra (valMatrix q)) :
    nicholsSkewDeriv (valMatrix q) i (deltaK q i k x) =
      deltaK q i k (nicholsSkewDeriv (valMatrix q) i x) := by
  simp only [deltaK, LinearMap.comp_apply, ← nicholsCoproduct_skewDeriv]
  have hcomm : ∀ z : NicholsAlgebra (valMatrix q) ⊗[K] NicholsAlgebra (valMatrix q),
      nicholsSkewDeriv (valMatrix q) i
          (TensorProduct.rid K (NicholsAlgebra (valMatrix q))
            (TensorProduct.map LinearMap.id (phiK q i k) z)) =
        TensorProduct.rid K (NicholsAlgebra (valMatrix q))
          (TensorProduct.map LinearMap.id (phiK q i k)
            (TensorProduct.map (nicholsSkewDeriv (valMatrix q) i) LinearMap.id z)) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [map_smul]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  exact hcomm _

theorem deltaK_mul_coinv (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    {a b : NicholsAlgebra (valMatrix q)} (ha : a ∈ coinvSubalg q i) (hb : b ∈ coinvSubalg q i) :
    deltaK q i k (a * b) =
      a * deltaK q i k b + deltaK q i k a * (coinvTwistOp q i k ⟨b, hb⟩).val := by
  classical
  rcases mk_surjective (valMatrix q) a with ⟨u, rfl⟩
  rcases mk_surjective (valMatrix q) b with ⟨v, rfl⟩
  let d_k : I →₀ ℕ := rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1
  have hd_ne : d_k ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : I →₀ ℕ ↦ f k) h0
    simp only [d_k, add_apply, smul_apply, smul_eq_mul, Finsupp.single_eq_same,
      zero_apply] at hk
    omega
  have hmul := nicholsCoproduct_mul_map_functional (valMatrix q) (phiK q i k) hd_ne
    (phiK_multiDegProj q i k) u v fun a' b' ha' hb' hab x y hx hy ↦ by
      subst hx; subst hy
      have hk_sum : a' k + b' k = 1 := by
        have hk := congrArg (fun f : I →₀ ℕ ↦ f k) hab
        simp only [d_k, add_apply, smul_apply, smul_eq_mul, Finsupp.single_apply,
          hki, ↓reduceIte, mul_zero, zero_add] at hk
        exact hk
      by_cases hak : a' k = 0
      · left
        have ha'_eq : a' = a' i • Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · have hdj : d_k j = 0 ∨ j = k := by
              by_cases hjk : j = k
              · exact Or.inr hjk
              · left
                simp only [d_k, add_apply, smul_apply, smul_eq_mul,
                  Finsupp.single_apply, hji, hjk, ↓reduceIte, mul_zero, add_zero]
            have haj : a' j = 0 := by
              rcases hdj with hdj0 | rfl
              · have := congrArg (fun f : I →₀ ℕ ↦ f j) hab
                rw [add_apply, hdj0] at this; omega
              · exact hak
            simp only [haj, smul_apply, smul_eq_mul, Finsupp.single_apply, hji,
              ↓reduceIte, mul_zero]
        have hai_ne : a' i ≠ 0 := by
          intro h0; apply ha'; rw [ha'_eq, h0, zero_smul]
        rw [ha'_eq]
        exact nicholsCoproduct_coinv_right_proj_self_eq_zero q i hN hadm hai_ne ha
      · right
        have hbk : b' k = 0 := by omega
        have hb'_eq : b' = b' i • Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · have hdj : d_k j = 0 ∨ j = k := by
              by_cases hjk : j = k
              · exact Or.inr hjk
              · left
                simp only [d_k, add_apply, smul_apply, smul_eq_mul,
                  Finsupp.single_apply, hji, hjk, ↓reduceIte, mul_zero, add_zero]
            have hbj : b' j = 0 := by
              rcases hdj with hdj0 | rfl
              · have := congrArg (fun f : I →₀ ℕ ↦ f j) hab
                rw [add_apply, hdj0] at this; omega
              · exact hbk
            simp only [hbj, smul_apply, smul_eq_mul, Finsupp.single_apply, hji,
              ↓reduceIte, mul_zero]
        have hbi_ne : b' i ≠ 0 := by
          intro h0; apply hb'; rw [hb'_eq, h0, zero_smul]
        rw [hb'_eq]
        exact nicholsCoproduct_coinv_right_proj_self_eq_zero q i hN hadm hbi_ne hb
  change (TensorProduct.rid K (NicholsAlgebra (valMatrix q)))
      (TensorProduct.map LinearMap.id (phiK q i k)
        (nicholsCoproduct (valMatrix q) (mk (valMatrix q) u * mk (valMatrix q) v))) = _
  rw [hmul, mk_bicharTwistHom_eq_coinvTwistOp q hki v hb]
  rfl

theorem deltaK_rootVector_self (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) :
    deltaK q i k (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k)) = 1 := by
  classical
  let d_k : I →₀ ℕ := rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1
  have hmem := nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i k
    (rootStringLen (valMatrix q) i k)
  have hphi_comp : phiK q i k = (phiK q i k).comp (nicholsMultiDegProj (valMatrix q) d_k) := by
    ext y; exact phiK_multiDegProj q i k y
  have hproj_r : TensorProduct.map LinearMap.id (phiK q i k)
      (nicholsCoproduct (valMatrix q)
        (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k))) =
      TensorProduct.map LinearMap.id (phiK q i k)
        (TensorProduct.map LinearMap.id (nicholsMultiDegProj (valMatrix q) d_k)
          (nicholsCoproduct (valMatrix q)
            (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k)))) := by
    conv_rhs =>
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, ← hphi_comp]
  rcases sum_left_nicholsMultiDegProj_eq (valMatrix q)
    (nicholsCoproduct (valMatrix q)
      (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k))) with ⟨s, hs⟩
  have hs0 := hs (insert 0 s) (Finset.subset_insert 0 s)
  have hmap : TensorProduct.map LinearMap.id (nicholsMultiDegProj (valMatrix q) d_k)
      (nicholsCoproduct (valMatrix q)
        (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k))) =
      TensorProduct.map (nicholsMultiDegProj (valMatrix q) 0)
        (nicholsMultiDegProj (valMatrix q) d_k)
        (nicholsCoproduct (valMatrix q)
          (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k))) := by
    conv_lhs => rw [hs0]
    rw [map_sum, Finset.sum_eq_single 0]
    · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
    · intro d₁ _ hd₁
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      exact nicholsCoproduct_multiDeg_eq_zero (valMatrix q)
        (fun h ↦ hd₁ (add_right_cancel (h.trans (zero_add d_k).symm))) hmem
    · intro hnot; exact absurd (Finset.mem_insert_self 0 s) hnot
  change TensorProduct.rid K (NicholsAlgebra (valMatrix q))
    (TensorProduct.map LinearMap.id (phiK q i k)
      (nicholsCoproduct (valMatrix q)
        (nicholsRootVector (valMatrix q) i k (rootStringLen (valMatrix q) i k)))) = 1
  rw [hproj_r, hmap, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
    ← hphi_comp,
    show TensorProduct.map (nicholsMultiDegProj (valMatrix q) 0) (phiK q i k) =
      (TensorProduct.map LinearMap.id (phiK q i k)).comp
        (TensorProduct.map (nicholsMultiDegProj (valMatrix q) 0) LinearMap.id) by
      rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id],
    LinearMap.comp_apply, map_proj_zero_nicholsCoproduct, TensorProduct.map_tmul,
    LinearMap.id_apply, phiK_rootVector_self q (Ne.symm hki), TensorProduct.rid_tmul, one_smul]

theorem deltaK_rootVector_of_ne (q : Matrix I I Kˣ) {i k j : I} (hki : k ≠ i)
    {m : ℕ} (hm : m ≤ rootStringLen (valMatrix q) i j)
    (hne : ¬(j = k ∧ m = rootStringLen (valMatrix q) i k)) :
    deltaK q i k (nicholsRootVector (valMatrix q) i j m) = 0 := by
  classical
  let d_k : I →₀ ℕ := rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1
  have hmem := nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i j m
  have hphi_comp : phiK q i k = (phiK q i k).comp (nicholsMultiDegProj (valMatrix q) d_k) := by
    ext y; exact phiK_multiDegProj q i k y
  have hproj_r : TensorProduct.map LinearMap.id (phiK q i k)
      (nicholsCoproduct (valMatrix q) (nicholsRootVector (valMatrix q) i j m)) =
      TensorProduct.map LinearMap.id (phiK q i k)
        (TensorProduct.map LinearMap.id (nicholsMultiDegProj (valMatrix q) d_k)
          (nicholsCoproduct (valMatrix q) (nicholsRootVector (valMatrix q) i j m))) := by
    conv_rhs =>
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, ← hphi_comp]
  rcases sum_left_nicholsMultiDegProj_eq (valMatrix q)
    (nicholsCoproduct (valMatrix q) (nicholsRootVector (valMatrix q) i j m)) with ⟨s, hs⟩
  have hzero : TensorProduct.map LinearMap.id (nicholsMultiDegProj (valMatrix q) d_k)
      (nicholsCoproduct (valMatrix q) (nicholsRootVector (valMatrix q) i j m)) = 0 := by
    conv_lhs => rw [hs s subset_rfl]
    rw [map_sum]
    refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
    refine nicholsCoproduct_multiDeg_eq_zero (valMatrix q) (fun heq ↦ hne ?_) hmem
    by_cases hjk : j = k
    · subst hjk
      have hi := congrArg (fun f : I →₀ ℕ ↦ f i) heq
      simp only [d_k, add_apply, smul_apply, smul_eq_mul,
        Finsupp.single_apply, Ne.symm hki, ↓reduceIte, mul_one, add_zero] at hi
      exact ⟨rfl, by omega⟩
    · exfalso
      have hk := congrArg (fun f : I →₀ ℕ ↦ f k) heq
      simp only [d_k, add_apply, smul_apply, smul_eq_mul,
        Finsupp.single_apply, hki, Ne.symm hjk, ↓reduceIte, mul_zero, zero_add] at hk
      omega
  change TensorProduct.rid K (NicholsAlgebra (valMatrix q))
    (TensorProduct.map LinearMap.id (phiK q i k)
      (nicholsCoproduct (valMatrix q) (nicholsRootVector (valMatrix q) i j m))) = 0
  rw [hproj_r, hzero, map_zero, map_zero]

theorem deltaK_mem_coinvSubalg (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    {a : NicholsAlgebra (valMatrix q)} (ha : a ∈ coinvSubalg q i) :
    deltaK q i k a ∈ coinvSubalg q i := by
  have ha' := ha
  rw [coinvSubalg_eq_adjoin_rootVectors q i hN hadm] at ha'
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ deltaK q i k x ∈ coinvSubalg q i) ?_ ?_ ?_ ?_ ha'
  · rintro _ ⟨j, _, m, hm, rfl⟩
    by_cases hmatch : j = k ∧ m = rootStringLen (valMatrix q) i k
    · rcases hmatch with ⟨rfl, rfl⟩
      rw [deltaK_rootVector_self q hki]
      exact (coinvSubalg q i).one_mem
    · rw [deltaK_rootVector_of_ne q hki hm hmatch]
      exact (coinvSubalg q i).zero_mem
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, deltaK_one, smul_zero]
    exact (coinvSubalg q i).zero_mem
  · intro x y _ _ ihx ihy
    rw [map_add]; exact (coinvSubalg q i).add_mem ihx ihy
  · intro x y hx hy ihx ihy
    have hxc : x ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hx
    have hyc : y ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hy
    rw [deltaK_mul_coinv q hki hN hadm hxc hyc]
    exact (coinvSubalg q i).add_mem ((coinvSubalg q i).mul_mem hxc ihy)
      ((coinvSubalg q i).mul_mem ihx (coinvTwistOp q i k ⟨y, hyc⟩).property)

/-- Restricted coproduct derivation `δ_k : coinvSubalg q i →ₗ[K] coinvSubalg q i` for `k ≠ i`. -/
noncomputable def coinvDeltaK (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    coinvSubalg q i →ₗ[K] coinvSubalg q i where
  toFun a := ⟨deltaK q i k a.val, deltaK_mem_coinvSubalg q hki hN hadm a.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem coinvDeltaK_colTwist (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) (a : coinvSubalg q i) :
    coinvColTwist q i i (coinvDeltaK q hki hN hadm a) =
      (reflMatrix q i k i : K) • coinvDeltaK q hki hN hadm (coinvColTwist q i i a) := by
  rcases a with ⟨x, hx⟩
  have hx' := hx
  rw [coinvSubalg_eq_adjoin_rootVectors q i hN hadm] at hx'
  have hgen : ∀ y (hy : y ∈ Algebra.adjoin K
      { b : NicholsAlgebra (valMatrix q) |
        ∃ j : I, i ≠ j ∧ ∃ m ≤ rootStringLen (valMatrix q) i j,
          b = nicholsRootVector (valMatrix q) i j m }),
      nicholsColTwist (valMatrix q) i (deltaK q i k y) =
        (reflMatrix q i k i : K) • deltaK q i k (nicholsColTwist (valMatrix q) i y) := by
    intro y hy
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ nicholsColTwist (valMatrix q) i (deltaK q i k y) =
        (reflMatrix q i k i : K) • deltaK q i k (nicholsColTwist (valMatrix q) i y))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hij, m, hm, rfl⟩
      rw [nicholsColTwist_nicholsRootVector, map_smul]
      by_cases hmatch : j = k ∧ m = rootStringLen (valMatrix q) i k
      · rcases hmatch with ⟨rfl, rfl⟩
        rw [deltaK_rootVector_self q hki, map_one, smul_smul, reflMatrix_self_right_of_ne q hij]
        change 1 = (((q i i ^ rootStringLen (valMatrix q) i j * q j i)⁻¹ : Kˣ).val *
          (q i i ^ rootStringLen (valMatrix q) i j * q j i : Kˣ).val) • (1 : NicholsAlgebra _)
        rw [Units.inv_mul, one_smul]
      · rw [deltaK_rootVector_of_ne q hki hm hmatch]
        simp
    · intro c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, deltaK_one, smul_zero, map_zero,
        map_smul, map_one, map_smul, deltaK_one, smul_zero, smul_zero]
    · intro x y _ _ ihx ihy
      rw [map_add, map_add, map_add, map_add, smul_add, ihx, ihy]
    · intro x y hx hy ihx ihy
      have hxc : x ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hx
      have hyc : y ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hy
      have hTxc := nicholsColTwist_mem_coinvSubalg q i i hxc
      have hTyc := nicholsColTwist_mem_coinvSubalg q i i hyc
      rw [deltaK_mul_coinv q hki hN hadm hxc hyc, map_add, map_mul, map_mul, map_mul,
        deltaK_mul_coinv q hki hN hadm hTxc hTyc, smul_add, ihx, ihy, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc]
      have hcomm : nicholsColTwist (valMatrix q) i (coinvTwistOp q i k ⟨y, hyc⟩).val =
          (coinvTwistOp q i k ⟨nicholsColTwist (valMatrix q) i y, hTyc⟩).val :=
        (congrArg Subtype.val (coinvTwistOp_colTwist_comm q i k ⟨y, hyc⟩)).symm
      rw [hcomm]
  exact Subtype.ext (hgen x hx')

/-- Operator `Y_k` on `Fin N → coinvSubalg q i` for `k ≠ i`: `(Y_k v) r = -δ_k(ρ_k⁻¹(v r))`. -/
noncomputable def oreDerivOpNe (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := -(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v r)))
  map_add' _ _ := funext fun _ ↦ by rw [Pi.add_apply, map_add, map_add, neg_add]; rfl
  map_smul' c v := funext fun r ↦ by
    change -(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (c • v r))) =
      c • -(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v r)))
    rw [map_smul, map_smul, smul_neg]

theorem oreDerivNe_oreMulLeft (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) (a : coinvSubalg q i) :
    oreMulLeft q i N a * oreDerivOpNe q hki hN hadm -
        oreDerivOpNe q hki hN hadm * oreConj q i k N (oreMulLeft q i N a) =
      oreMulLeft q i N (coinvDeltaK q hki hN hadm a) := by
  rw [oreConj_oreMulLeft]
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  change a.val * -(deltaK q i k (coinvInvTwistOp q i k (v r)).val) -
      -(deltaK q i k (coinvInvTwistOp q i k (coinvTwistOp q i k a * v r)).val) =
    deltaK q i k a.val * (v r).val
  rw [map_mul, coinvInvTwistOp_self_inv]
  change a.val * -(deltaK q i k (coinvInvTwistOp q i k (v r)).val) -
      -(deltaK q i k (a.val * (coinvInvTwistOp q i k (v r)).val)) = _
  rw [deltaK_mul_coinv q hki hN hadm a.property (coinvInvTwistOp q i k (v r)).property,
    coinvTwistOp_inv]
  rw [mul_neg, sub_neg_eq_add]
  abel

theorem oreDerivNe_oreZ (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    oreZ q i N * oreDerivOpNe q hki hN hadm -
        oreDerivOpNe q hki hN hadm * oreConj q i k N (oreZ q i N) = 0 := by
  rw [oreConj_oreZ, Algebra.mul_smul_comm]
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  change (coinvSkewDeriv q i (-(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v r)))) +
      if h : 0 < (r : ℕ) then
        coinvColTwist q i i
          (-(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v ⟨(r : ℕ) - 1, by omega⟩))))
      else 0).val -
    ((reflMatrix q i k i : K) • -(coinvDeltaK q hki hN hadm
      (coinvInvTwistOp q i k (coinvSkewDeriv q i (v r) +
        if h : 0 < (r : ℕ) then
          coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0)))).val = 0
  rw [map_neg, map_add, map_add, smul_neg, Subalgebra.coe_add, Subalgebra.coe_neg,
    Subalgebra.coe_neg, SetLike.val_smul, Subalgebra.coe_add]
  have hD : (coinvSkewDeriv q i (coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v r)))).val =
      (reflMatrix q i k i : K) •
        (coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (coinvSkewDeriv q i (v r)))).val := by
    change nicholsSkewDeriv (valMatrix q) i (deltaK q i k (coinvInvTwistOp q i k (v r)).val) = _
    rw [deltaK_skewDeriv]
    have hsk := congrArg Subtype.val (coinvSkewDeriv_invTwistOp q i k (v r))
    change deltaK q i k (coinvSkewDeriv q i (coinvInvTwistOp q i k (v r))).val = _
    rw [hsk, SetLike.val_smul, map_smul]
    rfl
  have hS : (if h : 0 < (r : ℕ) then
        coinvColTwist q i i
          (-(coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k (v ⟨(r : ℕ) - 1, by omega⟩))))
      else 0).val =
      -((reflMatrix q i k i : K) • (coinvDeltaK q hki hN hadm (coinvInvTwistOp q i k
        (if h : 0 < (r : ℕ) then
          coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0))).val) := by
    split_ifs with h
    · rw [map_neg, Subalgebra.coe_neg, coinvDeltaK_colTwist q hki hN hadm,
        ← coinvInvTwistOp_colTwist_comm]
      rfl
    · simp
  rw [hD, hS, smul_add]
  abel

/-- Unified graded commutator `∂'^R_k` on `Module.End K (Fin N → coinvSubalg q i)`. -/
noncomputable def oreDeriv (q : Matrix I I Kˣ) (i k : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    (f : Module.End K (Fin N → coinvSubalg q i)) :
    Module.End K (Fin N → coinvSubalg q i) := by
  classical
  exact if h : k = i then
    f * oreDerivOpI q i N - oreDerivOpI q i N * oreConj q i i N f
  else
    f * oreDerivOpNe q h hN hadm - oreDerivOpNe q h hN hadm * oreConj q i k N f

@[simp] theorem oreDeriv_zero (q : Matrix I I Kˣ) (i k : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    oreDeriv q i k hN hadm 0 = 0 := by
  classical
  simp [oreDeriv]

theorem oreDeriv_orePsiEnd (q : Matrix I I Kˣ) (i k : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) (u : FreeAlgebra K I) :
    oreDeriv q i k hN hadm (orePsiEnd q i N u) =
      orePsiEnd q i N (r3Rsd (valMatrix (reflMatrix q i)) k u) := by
  classical
  have hadd : ∀ f g, oreDeriv q i k hN hadm (f + g) =
      oreDeriv q i k hN hadm f + oreDeriv q i k hN hadm g := fun f g ↦ by
    simp only [oreDeriv]
    split_ifs <;> (rw [oreConj_add, add_mul, mul_add]; abel)
  have hmul : ∀ f g, oreDeriv q i k hN hadm (f * g) =
      f * oreDeriv q i k hN hadm g + oreDeriv q i k hN hadm f * oreConj q i k N g := fun f g ↦ by
    simp only [oreDeriv]
    split_ifs with h
    · subst h; rw [oreConj_mul, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]; abel
    · rw [oreConj_mul, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]; abel
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, r3_rsd_algebraMap, map_zero]
    simp only [oreDeriv, Algebra.algebraMap_eq_smul_one, oreConj_smul, oreConj_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
    split_ifs <;> rfl
  | grade1 a =>
    by_cases hki : k = i
    · subst hki
      simp only [oreDeriv, ↓reduceDIte]
      by_cases hai : a = k
      · subst hai
        rw [orePsiEnd_ι_self, r3_rsd_ι_self, map_one]
        exact oreDerivI_oreZ q a hN
      · rw [orePsiEnd_ι_of_ne q hai N, r3_rsd_ι_of_ne _ hai, map_zero,
          oreDerivI_oreMulLeft]
        have hzero : coinvBraidedAdjoint q k (coinvInvRowTwist q k k
            ⟨nicholsRootVector (valMatrix q) k a (rootStringLen (valMatrix q) k a),
              nicholsRootVector_mem_coinvSubalg q (Ne.symm hai) _⟩) = 0 := by
          apply Subtype.ext
          change nicholsBraidedAdjoint (valMatrix q) k (nicholsInvRowTwist q k
            (nicholsRootVector (valMatrix q) k a (rootStringLen (valMatrix q) k a))) = 0
          have htw := congrArg Subtype.val (coinvTwistOp_rootVector q (Ne.symm hai) k)
          rw [coinvTwistOp_self_apply] at htw
          change nicholsInvRowTwist q k
            (nicholsRootVector (valMatrix q) k a (rootStringLen (valMatrix q) k a)) =
            (reflMatrix q k k a : K) •
              nicholsRootVector (valMatrix q) k a (rootStringLen (valMatrix q) k a) at htw
          rw [htw, map_smul, ← nicholsRootVector_succ,
            nicholsRootVector_rootStringLen_succ_eq_zero (Ne.symm hai) (hadm a), smul_zero]
        rw [hzero, neg_zero, oreMulLeft_zero]
    · simp only [oreDeriv, hki, ↓reduceDIte]
      by_cases hai : a = i
      · subst hai
        rw [orePsiEnd_ι_self, r3_rsd_ι_of_ne _ (Ne.symm hki), map_zero]
        exact oreDerivNe_oreZ q hki hN hadm
      · rw [orePsiEnd_ι_of_ne q hai N, oreDerivNe_oreMulLeft q hki hN hadm]
        by_cases hak : a = k
        · subst hak
          rw [r3_rsd_ι_self, map_one]
          have h1 : coinvDeltaK q hki hN hadm
              ⟨nicholsRootVector (valMatrix q) i a (rootStringLen (valMatrix q) i a),
                nicholsRootVector_mem_coinvSubalg q (Ne.symm hai) _⟩ = 1 :=
            Subtype.ext (by
              change deltaK q i a _ = 1
              exact deltaK_rootVector_self q hki)
          rw [h1, oreMulLeft_one]
        · rw [r3_rsd_ι_of_ne _ hak, map_zero]
          have h0 : coinvDeltaK q hki hN hadm
              ⟨nicholsRootVector (valMatrix q) i a (rootStringLen (valMatrix q) i a),
                nicholsRootVector_mem_coinvSubalg q (Ne.symm hai) _⟩ = 0 :=
            Subtype.ext (by
              change deltaK q i k _ = 0
              exact deltaK_rootVector_of_ne q hki le_rfl (fun h ↦ hak h.1))
          rw [h0, oreMulLeft_zero]
  | mul u v ihu ihv =>
    rw [map_mul, r3_rsd_mul, map_add, map_mul, map_mul, hmul, ihu, ihv, oreConj_orePsiEnd]
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, hadd, ihu, ihv]

theorem ker_orePsi_le_nicholsRadical (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    LinearMap.ker (orePsi q i N).toLinearMap ≤
      nicholsRadical (valMatrix (reflMatrix q i)) := by
  refine nicholsRadical_maximal_right (LinearMap.ker (orePsi q i N).toLinearMap) ?_ ?_
  · intro u hu
    have h0 : orePsi q i N u = 0 := hu
    rw [← oreCounit_orePsi q i hN u, h0, map_zero]
  · intro k u hu
    change orePsi q i N (r3Rsd (valMatrix (reflMatrix q i)) k u) = 0
    apply Subtype.ext
    change orePsiEnd q i N (r3Rsd (valMatrix (reflMatrix q i)) k u) = 0
    rw [← oreDeriv_orePsiEnd q i k hN hadm u]
    have h0 : orePsiEnd q i N u = 0 := congrArg Subtype.val hu
    rw [h0, oreDeriv_zero]

/-- Canonical surjective `K`-algebra homomorphism `oreAlgebra q i N →ₐ[K] NicholsAlgebra Q'`. -/
noncomputable def oreToReflected (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    oreAlgebra q i N →ₐ[K] NicholsAlgebra (valMatrix (reflMatrix q i)) := by
  have hsurj := orePsi_surjective q i hN hadm
  have hwd : ∀ u v : FreeAlgebra K I, orePsi q i N u = orePsi q i N v →
      mk (valMatrix (reflMatrix q i)) u = mk (valMatrix (reflMatrix q i)) v := fun u v huv ↦ by
    rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
    exact ker_orePsi_le_nicholsRadical q i hN hadm
      (by change orePsi q i N (u - v) = 0; rw [map_sub, huv, sub_self])
  let fn : oreAlgebra q i N → NicholsAlgebra (valMatrix (reflMatrix q i)) :=
    fun f ↦ mk (valMatrix (reflMatrix q i)) (Classical.choose (hsurj f))
  have hfn_psi : ∀ u, fn (orePsi q i N u) = mk (valMatrix (reflMatrix q i)) u := fun u ↦
    hwd _ _ (Classical.choose_spec (hsurj (orePsi q i N u)))
  exact
    { toFun := fn
      map_one' := by rw [← map_one (orePsi q i N), hfn_psi, map_one]
      map_mul' := fun f g ↦ by
        rcases hsurj f with ⟨u, rfl⟩
        rcases hsurj g with ⟨v, rfl⟩
        rw [← map_mul, hfn_psi, hfn_psi, hfn_psi, map_mul]
      map_zero' := by rw [← map_zero (orePsi q i N), hfn_psi, map_zero]
      map_add' := fun f g ↦ by
        rcases hsurj f with ⟨u, rfl⟩
        rcases hsurj g with ⟨v, rfl⟩
        rw [← map_add, hfn_psi, hfn_psi, hfn_psi, map_add]
      commutes' := fun c ↦ by
        rw [← (orePsi q i N).commutes c, hfn_psi, AlgHom.commutes] }

theorem oreToReflected_orePsi (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) (u : FreeAlgebra K I) :
    oreToReflected q i hN hadm (orePsi q i N u) = mk (valMatrix (reflMatrix q i)) u := by
  have hsurj := orePsi_surjective q i hN hadm
  have hwd : ∀ u₁ u₂ : FreeAlgebra K I, orePsi q i N u₁ = orePsi q i N u₂ →
      mk (valMatrix (reflMatrix q i)) u₁ = mk (valMatrix (reflMatrix q i)) u₂ := fun u₁ u₂ huv ↦ by
    rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
    exact ker_orePsi_le_nicholsRadical q i hN hadm
      (by change orePsi q i N (u₁ - u₂) = 0; rw [map_sub, huv, sub_self])
  exact hwd _ _ (Classical.choose_spec (hsurj (orePsi q i N u)))

theorem oreToReflected_surjective (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    Function.Surjective (oreToReflected q i hN hadm) := by
  intro y
  rcases mk_surjective (valMatrix (reflMatrix q i)) y with ⟨u, rfl⟩
  exact ⟨orePsi q i N u, oreToReflected_orePsi q i hN hadm u⟩

end OreDerivations

end NicholsAlgebra
