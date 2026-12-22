module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.UnitarySimilarity

/-!
# Sibirskii's Seven-Trace Criterion for $3 \times 3$ Unitary Similarity

The polarized multilinear $3 \times 3$ Cayley--Hamilton identity over an arbitrary commutative ring
and Sibirskii's minimal seven-trace criterion (1968) characterizing unitary similarity of
$3 \times 3$ complex matrices, together with concrete positive and six-trace sharpness witnesses.

## Main declarations

- `Matrix.multilinearCayleyHamilton_fin_three` and `Matrix.cayleyHamilton_fin_three`
.
- `Matrix.exists_mem_unitaryGroup_conj_eq_fin_three_iff`,
  `Matrix.exists_mem_unitaryGroup_conjTranspose_mul_mul_eq_fin_three_iff`, and
  `Matrix.exists_mem_unitaryGroup_conj_eq_fin_three_iff'`.
- `Matrix.exists_mem_unitaryGroup_conj_eq_jordan_fin_three` and
  `Matrix.not_exists_mem_unitaryGroup_conj_eq_weighted_jordan_fin_three` (concrete `Fin 3`
  positive and six-trace sharpness witnesses, ).

## References

* Ryan O'Loughlin, *Describing the Numerical Range and $C$-Numerical Range of Matrices via Their
  Unitary Orbits and the Joukowsky Transform*, arXiv:2504.05481 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix

section MultilinearCayleyHamilton

private def polarCH3 {R : Type*} [CommRing R] (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  (X * Y * Z + X * Z * Y + Y * X * Z + Y * Z * X + Z * X * Y + Z * Y * X)
    - X.trace • (Y * Z + Z * Y) - Y.trace • (X * Z + Z * X) - Z.trace • (X * Y + Y * X)
    + (X.trace * Y.trace - (X * Y).trace) • Z
    + (X.trace * Z.trace - (X * Z).trace) • Y
    + (Y.trace * Z.trace - (Y * Z).trace) • X
    + (-X.trace * Y.trace * Z.trace + X.trace * (Y * Z).trace + Y.trace * (X * Z).trace
      + Z.trace * (X * Y).trace - (X * Y * Z).trace - (X * Z * Y).trace) •
      (1 : Matrix (Fin 3) (Fin 3) R)

private lemma trace_submatrix_perm {R : Type*} [AddCommMonoid R] (σ : Equiv.Perm (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) R) : (A.submatrix σ σ).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp σ (fun i ↦ A i i)

private lemma submatrix_mul_perm {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3))
    (A B : Matrix (Fin 3) (Fin 3) R) :
    A.submatrix σ σ * B.submatrix σ σ = (A * B).submatrix σ σ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp σ fun k ↦ A (σ i) k * B k (σ j)

private lemma polarCH3_submatrix {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3))
    (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    polarCH3 (X.submatrix σ σ) (Y.submatrix σ σ) (Z.submatrix σ σ) =
      (polarCH3 X Y Z).submatrix σ σ := by
  ext i j
  simp only [polarCH3, submatrix_mul_perm, trace_submatrix_perm, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

private def vec3 {R : Type*} (a b c : R) : Fin 3 → R
  | 0 => a
  | 1 => b
  | 2 => c

private lemma vec3_zero {R : Type*} (a b c : R) : vec3 a b c 0 = a := rfl

private lemma vec3_one {R : Type*} (a b c : R) : vec3 a b c 1 = b := rfl

private lemma vec3_two {R : Type*} (a b c : R) : vec3 a b c 2 = c := rfl

private lemma polarCH3_00_scalar {R : Type*} [CommRing R]
    (x00 x01 x02 x10 x11 x12 x20 x21 x22
     y00 y01 y02 y10 y11 y12 y20 y21 y22
     z00 z01 z02 z10 z11 z12 z20 z21 z22 : R) :
    let X : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 x00 x01 x02) (vec3 x10 x11 x12) (vec3 x20 x21 x22))
    let Y : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 y00 y01 y02) (vec3 y10 y11 y12) (vec3 y20 y21 y22))
    let Z : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 z00 z01 z02) (vec3 z10 z11 z12) (vec3 z20 z21 z22))
    polarCH3 X Y Z 0 0 = 0 := by
  intro X Y Z
  simp only [polarCH3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply_eq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, smul_eq_mul,
    X, Y, Z, Matrix.of_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two]
  ring

private lemma polarCH3_01_scalar {R : Type*} [CommRing R]
    (x00 x01 x02 x10 x11 x12 x20 x21 x22
     y00 y01 y02 y10 y11 y12 y20 y21 y22
     z00 z01 z02 z10 z11 z12 z20 z21 z22 : R) :
    let X : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 x00 x01 x02) (vec3 x10 x11 x12) (vec3 x20 x21 x22))
    let Y : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 y00 y01 y02) (vec3 y10 y11 y12) (vec3 y20 y21 y22))
    let Z : Matrix (Fin 3) (Fin 3) R := Matrix.of
      (vec3 (vec3 z00 z01 z02) (vec3 z10 z11 z12) (vec3 z20 z21 z22))
    polarCH3 X Y Z 0 1 = 0 := by
  intro X Y Z
  simp only [polarCH3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three, smul_eq_mul, X, Y, Z, Matrix.of_apply, Fin.isValue,
    vec3_zero, vec3_one, vec3_two, mul_zero, add_zero]
  ring

private lemma matrix_eq_of_fin_three {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) :
    M = Matrix.of (vec3 (vec3 (M 0 0) (M 0 1) (M 0 2))
      (vec3 (M 1 0) (M 1 1) (M 1 2)) (vec3 (M 2 0) (M 2 1) (M 2 2))) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma polarCH3_00 {R : Type*} [CommRing R] (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    polarCH3 X Y Z 0 0 = 0 := by
  conv_lhs => rw [matrix_eq_of_fin_three X, matrix_eq_of_fin_three Y, matrix_eq_of_fin_three Z]
  exact polarCH3_00_scalar (X 0 0) (X 0 1) (X 0 2) (X 1 0) (X 1 1) (X 1 2) (X 2 0) (X 2 1) (X 2 2)
    (Y 0 0) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 1) (Y 1 2) (Y 2 0) (Y 2 1) (Y 2 2)
    (Z 0 0) (Z 0 1) (Z 0 2) (Z 1 0) (Z 1 1) (Z 1 2) (Z 2 0) (Z 2 1) (Z 2 2)

private lemma polarCH3_01 {R : Type*} [CommRing R] (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    polarCH3 X Y Z 0 1 = 0 := by
  conv_lhs => rw [matrix_eq_of_fin_three X, matrix_eq_of_fin_three Y, matrix_eq_of_fin_three Z]
  exact polarCH3_01_scalar (X 0 0) (X 0 1) (X 0 2) (X 1 0) (X 1 1) (X 1 2) (X 2 0) (X 2 1) (X 2 2)
    (Y 0 0) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 1) (Y 1 2) (Y 2 0) (Y 2 1) (Y 2 2)
    (Z 0 0) (Z 0 1) (Z 0 2) (Z 1 0) (Z 1 1) (Z 1 2) (Z 2 0) (Z 2 1) (Z 2 2)

/-- **Polarized $3 \times 3$ Cayley--Hamilton identity** over any commutative ring `R`: for all
$X, Y, Z \in M_3(R)$, the completely polarized degree-three matrix trace polynomial vanishes
identically. -/
theorem multilinearCayleyHamilton_fin_three {R : Type*} [CommRing R]
    (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    (X * Y * Z + X * Z * Y + Y * X * Z + Y * Z * X + Z * X * Y + Z * Y * X)
      - X.trace • (Y * Z + Z * Y) - Y.trace • (X * Z + Z * X) - Z.trace • (X * Y + Y * X)
      + (X.trace * Y.trace - (X * Y).trace) • Z
      + (X.trace * Z.trace - (X * Z).trace) • Y
      + (Y.trace * Z.trace - (Y * Z).trace) • X
      + (-X.trace * Y.trace * Z.trace + X.trace * (Y * Z).trace + Y.trace * (X * Z).trace
        + Z.trace * (X * Y).trace - (X * Y * Z).trace - (X * Z * Y).trace) •
        (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  change polarCH3 X Y Z = 0
  ext i j
  by_cases hij : i = j
  · subst hij
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have hsub := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 0 0) (polarCH3_submatrix σ X Y Z)
    have h00 := polarCH3_00 (X.submatrix σ σ) (Y.submatrix σ σ) (Z.submatrix σ σ)
    simpa [σ] using hsub.symm.trans h00
  · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    let σ : Equiv.Perm (Fin 3) := τ * Equiv.swap 1 (τ.symm j)
    have hne : τ j ≠ 0 := by
      intro heq
      apply hij
      simpa [τ] using congrArg τ heq.symm
    have hσ0 : σ 0 = i := by
      rw [Equiv.Perm.mul_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) hne.symm]
      rfl
    have hσ1 : σ 1 = j := by
      simp [σ, τ]
    have hsub := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 0 1) (polarCH3_submatrix σ X Y Z)
    have h01 := polarCH3_01 (X.submatrix σ σ) (Y.submatrix σ σ) (Z.submatrix σ σ)
    simpa [hσ0, hσ1] using hsub.symm.trans h01

/-- Specialization of `Matrix.multilinearCayleyHamilton_fin_three` to $X = Y = Z$ over $\mathbb{C}$:
$X^3 - \mathrm{tr}(X) X^2 + \frac{1}{2}(\mathrm{tr}(X)^2 - \mathrm{tr}(X^2)) X - \det(X) I_3 = 0$.
-/
theorem cayleyHamilton_fin_three (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ^ 3 - X.trace • X ^ 2 + ((2 : ℂ)⁻¹ * (X.trace ^ 2 - (X ^ 2).trace)) • X -
      X.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
  have hch := multilinearCayleyHamilton_fin_three X X X
  have hdet : 6 * X.det = X.trace ^ 3 - 3 * X.trace * (X ^ 2).trace + 2 * (X ^ 3).trace := by
    simp only [det_fin_three, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, pow_succ,
      pow_zero, Matrix.one_mul, Matrix.mul_apply, Fin.isValue]
    ring
  have hsix : (6 : ℂ) • (X ^ 3 - X.trace • X ^ 2 +
      ((2 : ℂ)⁻¹ * (X.trace ^ 2 - (X ^ 2).trace)) • X -
      X.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
    have h1 : (6 : ℂ) • X ^ 3 = X * X * X + X * X * X + X * X * X + X * X * X + X * X * X +
        X * X * X := by
      ext i j; simp [pow_succ, pow_zero]; ring
    have h2 : (6 : ℂ) • (X.trace • X ^ 2) =
        X.trace • (X * X + X * X) + X.trace • (X * X + X * X) + X.trace • (X * X + X * X) := by
      ext i j; simp [sq]; ring
    have h3 : (6 : ℂ) • (((2 : ℂ)⁻¹ * (X.trace ^ 2 - (X ^ 2).trace)) • X) =
        (X.trace * X.trace - (X * X).trace) • X + (X.trace * X.trace - (X * X).trace) • X +
        (X.trace * X.trace - (X * X).trace) • X := by
      ext i j; simp [sq]; ring
    have h4 : (6 : ℂ) • (X.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        -((-X.trace * X.trace * X.trace + X.trace * (X * X).trace + X.trace * (X * X).trace +
          X.trace * (X * X).trace - (X * X * X).trace - (X * X * X).trace) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hpow2 : X ^ 2 = X * X := sq X
      have hpow3 : X ^ 3 = X * X * X := by rw [pow_succ, sq]
      rw [hpow2, hpow3] at hdet
      split_ifs
      · rw [mul_one, mul_one, hdet]; ring
      · ring
    rw [smul_sub, smul_add, smul_sub, h1, h2, h3, h4, sub_neg_eq_add]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hch
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
    rw [← hij]
    ring
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℂ) ≠ 0)).mp hsix

end MultilinearCayleyHamilton

section Sibirskii

private abbrev trWord (A : Matrix (Fin 3) (Fin 3) ℂ) (l : List Bool) : ℂ :=
  (evalStarWord A (FreeMonoid.ofList l)).trace

private lemma trWord_nil (A : Matrix (Fin 3) (Fin 3) ℂ) : trWord A [] = 3 := by
  simp [trWord]

private lemma trWord_append_comm (A : Matrix (Fin 3) (Fin 3) ℂ) (l₁ l₂ : List Bool) :
    trWord A (l₁ ++ l₂) = trWord A (l₂ ++ l₁) := by
  simp only [trWord, FreeMonoid.ofList_append, map_mul]
  exact Matrix.trace_mul_comm _ _

private lemma trWord_eq_of_isRotated (A : Matrix (Fin 3) (Fin 3) ℂ) {l₁ l₂ : List Bool}
    (h : l₁ ~r l₂) : trWord A l₁ = trWord A l₂ := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn, trWord_append_comm, List.take_append_drop]

private lemma trWord_flip_reverse (A : Matrix (Fin 3) (Fin 3) ℂ) (l : List Bool) :
    trWord A (l.reverse.map (!·)) = star (trWord A l) := by
  have h := congrArg Matrix.trace (star_evalStarWord A (FreeMonoid.ofList l))
  rw [star_eq_conjTranspose, Matrix.trace_conjTranspose] at h
  simpa [trWord, FreeMonoid.toList_ofList] using h.symm

private lemma trWord_eq_flip_reverse {A B : Matrix (Fin 3) (Fin 3) ℂ} {l : List Bool}
    (h : trWord A l = trWord B l) :
    trWord A (l.reverse.map (!·)) = trWord B (l.reverse.map (!·)) := by
  rw [trWord_flip_reverse, trWord_flip_reverse, h]

private def ch3LowerTrace {R : Type*} [CommRing R] (X Y Z M : Matrix (Fin 3) (Fin 3) R) : R :=
  X.trace * ((Y * Z * M).trace + (Z * Y * M).trace)
    + Y.trace * ((X * Z * M).trace + (Z * X * M).trace)
    + Z.trace * ((X * Y * M).trace + (Y * X * M).trace)
    - (X.trace * Y.trace - (X * Y).trace) * (Z * M).trace
    - (X.trace * Z.trace - (X * Z).trace) * (Y * M).trace
    - (Y.trace * Z.trace - (Y * Z).trace) * (X * M).trace
    - (-X.trace * Y.trace * Z.trace + X.trace * (Y * Z).trace + Y.trace * (X * Z).trace
      + Z.trace * (X * Y).trace - (X * Y * Z).trace - (X * Z * Y).trace) * M.trace

private lemma trace_ch3_mul_eq {R : Type*} [CommRing R] (X Y Z M : Matrix (Fin 3) (Fin 3) R) :
    (X * Y * Z * M).trace + (X * Z * Y * M).trace + (Y * X * Z * M).trace +
      (Y * Z * X * M).trace + (Z * X * Y * M).trace + (Z * Y * X * M).trace =
        ch3LowerTrace X Y Z M := by
  have h := congrArg (fun P : Matrix (Fin 3) (Fin 3) R ↦ (P * M).trace)
    (multilinearCayleyHamilton_fin_three X Y Z)
  simp only [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul,
    Matrix.zero_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_zero, smul_eq_mul] at h
  rw [← sub_eq_zero]
  rw [← h]
  simp only [ch3LowerTrace]
  ring

private lemma trWord_mul₂ {A B : Matrix (Fin 3) (Fin 3) ℂ} {L : ℕ}
    (hsh : ∀ u : List Bool, u.length < L → trWord A u = trWord B u)
    {u v : List Bool} (huv : u.length + v.length < L) :
    (evalStarWord A (FreeMonoid.ofList u) * evalStarWord A (FreeMonoid.ofList v)).trace =
      (evalStarWord B (FreeMonoid.ofList u) * evalStarWord B (FreeMonoid.ofList v)).trace := by
  rw [← map_mul, ← FreeMonoid.ofList_append, ← map_mul, ← FreeMonoid.ofList_append]
  exact hsh (u ++ v) (by simpa [List.length_append] using huv)

private lemma trWord_mul₃ {A B : Matrix (Fin 3) (Fin 3) ℂ} {L : ℕ}
    (hsh : ∀ u : List Bool, u.length < L → trWord A u = trWord B u)
    {u v w : List Bool} (huvw : u.length + v.length + w.length < L) :
    (evalStarWord A (FreeMonoid.ofList u) * evalStarWord A (FreeMonoid.ofList v) *
        evalStarWord A (FreeMonoid.ofList w)).trace =
      (evalStarWord B (FreeMonoid.ofList u) * evalStarWord B (FreeMonoid.ofList v) *
        evalStarWord B (FreeMonoid.ofList w)).trace := by
  rw [← map_mul, ← FreeMonoid.ofList_append, ← map_mul, ← FreeMonoid.ofList_append,
    ← map_mul, ← FreeMonoid.ofList_append, ← map_mul, ← FreeMonoid.ofList_append]
  exact hsh (u ++ v ++ w) (by simpa [List.length_append, add_assoc] using huvw)

private lemma ch3LowerTrace_evalStarWord_eq {A B : Matrix (Fin 3) (Fin 3) ℂ}
    {x y z m : List Bool} (hx : x ≠ []) (hy : y ≠ []) (hz : z ≠ []) (hm : m ≠ [])
    (hsh : ∀ u : List Bool, u.length < (x ++ y ++ z ++ m).length →
      trWord A u = trWord B u) :
    ch3LowerTrace (evalStarWord A (FreeMonoid.ofList x)) (evalStarWord A (FreeMonoid.ofList y))
        (evalStarWord A (FreeMonoid.ofList z)) (evalStarWord A (FreeMonoid.ofList m)) =
      ch3LowerTrace (evalStarWord B (FreeMonoid.ofList x)) (evalStarWord B (FreeMonoid.ofList y))
        (evalStarWord B (FreeMonoid.ofList z)) (evalStarWord B (FreeMonoid.ofList m)) := by
  have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
  have hypos : 0 < y.length := List.length_pos_of_ne_nil hy
  have hzpos : 0 < z.length := List.length_pos_of_ne_nil hz
  have hmpos : 0 < m.length := List.length_pos_of_ne_nil hm
  have hL : (x ++ y ++ z ++ m).length = x.length + y.length + z.length + m.length := by
    simp [List.length_append, add_assoc]
  rw [hL] at hsh
  have hx_eq := hsh x (by omega)
  have hy_eq := hsh y (by omega)
  have hz_eq := hsh z (by omega)
  have hm_eq := hsh m (by omega)
  have hxy_eq := trWord_mul₂ hsh (u := x) (v := y) (by omega)
  have hxz_eq := trWord_mul₂ hsh (u := x) (v := z) (by omega)
  have hyz_eq := trWord_mul₂ hsh (u := y) (v := z) (by omega)
  have hxm_eq := trWord_mul₂ hsh (u := x) (v := m) (by omega)
  have hym_eq := trWord_mul₂ hsh (u := y) (v := m) (by omega)
  have hzm_eq := trWord_mul₂ hsh (u := z) (v := m) (by omega)
  have hxyz_eq := trWord_mul₃ hsh (u := x) (v := y) (w := z) (by omega)
  have hxzy_eq := trWord_mul₃ hsh (u := x) (v := z) (w := y) (by omega)
  have hyzm_eq := trWord_mul₃ hsh (u := y) (v := z) (w := m) (by omega)
  have hzym_eq := trWord_mul₃ hsh (u := z) (v := y) (w := m) (by omega)
  have hxzm_eq := trWord_mul₃ hsh (u := x) (v := z) (w := m) (by omega)
  have hzxm_eq := trWord_mul₃ hsh (u := z) (v := x) (w := m) (by omega)
  have hxym_eq := trWord_mul₃ hsh (u := x) (v := y) (w := m) (by omega)
  have hyxm_eq := trWord_mul₃ hsh (u := y) (v := x) (w := m) (by omega)
  dsimp only [trWord] at hx_eq hy_eq hz_eq hm_eq
  simp only [ch3LowerTrace]
  rw [hx_eq, hy_eq, hz_eq, hm_eq, hxy_eq, hxz_eq, hyz_eq, hxm_eq, hym_eq, hzm_eq,
    hxyz_eq, hxzy_eq, hyzm_eq, hzym_eq, hxzm_eq, hzxm_eq, hxym_eq, hyxm_eq]

private lemma trWord_eq_of_ch3_cube {A B : Matrix (Fin 3) (Fin 3) ℂ} (b : Bool)
    {m : List Bool} (hm : m ≠ [])
    (hsh : ∀ u : List Bool, u.length < (b :: b :: b :: m).length →
      trWord A u = trWord B u) :
    trWord A (b :: b :: b :: m) = trWord B (b :: b :: b :: m) := by
  have hlow := ch3LowerTrace_evalStarWord_eq (A := A) (B := B) (x := [b]) (y := [b]) (z := [b])
    (m := m) (by simp) (by simp) (by simp) hm (by simpa [List.singleton_append] using hsh)
  have hA := trace_ch3_mul_eq (evalStarWord A (FreeMonoid.ofList [b]))
    (evalStarWord A (FreeMonoid.ofList [b])) (evalStarWord A (FreeMonoid.ofList [b]))
    (evalStarWord A (FreeMonoid.ofList m))
  have hB := trace_ch3_mul_eq (evalStarWord B (FreeMonoid.ofList [b]))
    (evalStarWord B (FreeMonoid.ofList [b])) (evalStarWord B (FreeMonoid.ofList [b]))
    (evalStarWord B (FreeMonoid.ofList m))
  have hmul : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      trWord M (b :: b :: b :: m) =
        (evalStarWord M (FreeMonoid.ofList [b]) * evalStarWord M (FreeMonoid.ofList [b]) *
          evalStarWord M (FreeMonoid.ofList [b]) * evalStarWord M (FreeMonoid.ofList m)).trace :=
    fun M ↦ by
      simp only [trWord, ← map_mul, ← FreeMonoid.ofList_append]
      rfl
  rw [hmul A, hmul B]
  apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
  have hsum := hA.trans (hlow.trans hB.symm)
  calc
    6 * (evalStarWord A (FreeMonoid.ofList [b]) * evalStarWord A (FreeMonoid.ofList [b]) *
        evalStarWord A (FreeMonoid.ofList [b]) * evalStarWord A (FreeMonoid.ofList m)).trace
      = _ := by ring
    _ = _ := hsum
    _ = 6 * (evalStarWord B (FreeMonoid.ofList [b]) * evalStarWord B (FreeMonoid.ofList [b]) *
        evalStarWord B (FreeMonoid.ofList [b]) * evalStarWord B (FreeMonoid.ofList m)).trace := by
      ring

private lemma trWord_eq_of_ch3 {A B : Matrix (Fin 3) (Fin 3) ℂ} {x y z m : List Bool}
    (hx : x ≠ []) (hy : y ≠ []) (hz : z ≠ []) (hm : m ≠ [])
    (hsh : ∀ u : List Bool, u.length < (x ++ y ++ z ++ m).length →
      trWord A u = trWord B u)
    (hxzy : trWord A (x ++ z ++ y ++ m) = trWord B (x ++ z ++ y ++ m))
    (hyxz : trWord A (y ++ x ++ z ++ m) = trWord B (y ++ x ++ z ++ m))
    (hyzx : trWord A (y ++ z ++ x ++ m) = trWord B (y ++ z ++ x ++ m))
    (hzxy : trWord A (z ++ x ++ y ++ m) = trWord B (z ++ x ++ y ++ m))
    (hzyx : trWord A (z ++ y ++ x ++ m) = trWord B (z ++ y ++ x ++ m)) :
    trWord A (x ++ y ++ z ++ m) = trWord B (x ++ y ++ z ++ m) := by
  have hlow := ch3LowerTrace_evalStarWord_eq hx hy hz hm hsh
  have hA := trace_ch3_mul_eq (evalStarWord A (FreeMonoid.ofList x))
    (evalStarWord A (FreeMonoid.ofList y)) (evalStarWord A (FreeMonoid.ofList z))
    (evalStarWord A (FreeMonoid.ofList m))
  have hB := trace_ch3_mul_eq (evalStarWord B (FreeMonoid.ofList x))
    (evalStarWord B (FreeMonoid.ofList y)) (evalStarWord B (FreeMonoid.ofList z))
    (evalStarWord B (FreeMonoid.ofList m))
  have hsum := hA.trans (hlow.trans hB.symm)
  simp only [← map_mul, ← FreeMonoid.ofList_append] at hsum
  change trWord A (x ++ y ++ z ++ m) + trWord A (x ++ z ++ y ++ m) +
      trWord A (y ++ x ++ z ++ m) + trWord A (y ++ z ++ x ++ m) +
      trWord A (z ++ x ++ y ++ m) + trWord A (z ++ y ++ x ++ m) =
    trWord B (x ++ y ++ z ++ m) + trWord B (x ++ z ++ y ++ m) +
      trWord B (y ++ x ++ z ++ m) + trWord B (y ++ z ++ x ++ m) +
      trWord B (z ++ x ++ y ++ m) + trWord B (z ++ y ++ x ++ m) at hsum
  rw [hxzy, hyxz, hyzx, hzxy, hzyx] at hsum
  simp only [add_assoc] at hsum
  exact add_right_cancel hsum

private lemma trWord_eq_of_ch3_symm {A B : Matrix (Fin 3) (Fin 3) ℂ} {x y m : List Bool}
    (hx : x ≠ []) (hy : y ≠ []) (hm : m ≠ [])
    (hsh : ∀ u : List Bool, u.length < (x ++ y ++ x ++ m).length →
      trWord A u = trWord B u)
    (hxxy : trWord A (x ++ x ++ y ++ m) = trWord B (x ++ x ++ y ++ m))
    (hyxx : trWord A (y ++ x ++ x ++ m) = trWord B (y ++ x ++ x ++ m)) :
    trWord A (x ++ y ++ x ++ m) = trWord B (x ++ y ++ x ++ m) := by
  have hlow := ch3LowerTrace_evalStarWord_eq hx hy hx hm hsh
  have hA := trace_ch3_mul_eq (evalStarWord A (FreeMonoid.ofList x))
    (evalStarWord A (FreeMonoid.ofList y)) (evalStarWord A (FreeMonoid.ofList x))
    (evalStarWord A (FreeMonoid.ofList m))
  have hB := trace_ch3_mul_eq (evalStarWord B (FreeMonoid.ofList x))
    (evalStarWord B (FreeMonoid.ofList y)) (evalStarWord B (FreeMonoid.ofList x))
    (evalStarWord B (FreeMonoid.ofList m))
  have hsum := hA.trans (hlow.trans hB.symm)
  simp only [← map_mul, ← FreeMonoid.ofList_append] at hsum
  change trWord A (x ++ y ++ x ++ m) + trWord A (x ++ x ++ y ++ m) +
      trWord A (y ++ x ++ x ++ m) + trWord A (y ++ x ++ x ++ m) +
      trWord A (x ++ x ++ y ++ m) + trWord A (x ++ y ++ x ++ m) =
    trWord B (x ++ y ++ x ++ m) + trWord B (x ++ x ++ y ++ m) +
      trWord B (y ++ x ++ x ++ m) + trWord B (y ++ x ++ x ++ m) +
      trWord B (x ++ x ++ y ++ m) + trWord B (x ++ y ++ x ++ m) at hsum
  rw [hxxy, hyxx] at hsum
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  have h2 : 2 * trWord A (x ++ y ++ x ++ m) +
        (2 * trWord B (x ++ x ++ y ++ m) + 2 * trWord B (y ++ x ++ x ++ m)) =
      2 * trWord B (x ++ y ++ x ++ m) +
        (2 * trWord B (x ++ x ++ y ++ m) + 2 * trWord B (y ++ x ++ x ++ m)) := by
    calc 2 * trWord A (x ++ y ++ x ++ m) +
          (2 * trWord B (x ++ x ++ y ++ m) + 2 * trWord B (y ++ x ++ x ++ m))
      _ = _ := by ring
      _ = _ := hsum
      _ = _ := by ring
  exact add_right_cancel h2

private lemma trWord_eq_of_ch3_yz {A B : Matrix (Fin 3) (Fin 3) ℂ} {x y m : List Bool}
    (hx : x ≠ []) (hy : y ≠ []) (hm : m ≠ [])
    (hsh : ∀ u : List Bool, u.length < (x ++ y ++ y ++ m).length →
      trWord A u = trWord B u)
    (hxyy : trWord A (x ++ y ++ y ++ m) = trWord B (x ++ y ++ y ++ m))
    (hyyx : trWord A (y ++ y ++ x ++ m) = trWord B (y ++ y ++ x ++ m)) :
    trWord A (y ++ x ++ y ++ m) = trWord B (y ++ x ++ y ++ m) := by
  have hlow := ch3LowerTrace_evalStarWord_eq hx hy hy hm hsh
  have hA := trace_ch3_mul_eq (evalStarWord A (FreeMonoid.ofList x))
    (evalStarWord A (FreeMonoid.ofList y)) (evalStarWord A (FreeMonoid.ofList y))
    (evalStarWord A (FreeMonoid.ofList m))
  have hB := trace_ch3_mul_eq (evalStarWord B (FreeMonoid.ofList x))
    (evalStarWord B (FreeMonoid.ofList y)) (evalStarWord B (FreeMonoid.ofList y))
    (evalStarWord B (FreeMonoid.ofList m))
  have hsum := hA.trans (hlow.trans hB.symm)
  simp only [← map_mul, ← FreeMonoid.ofList_append] at hsum
  change trWord A (x ++ y ++ y ++ m) + trWord A (x ++ y ++ y ++ m) +
      trWord A (y ++ x ++ y ++ m) + trWord A (y ++ y ++ x ++ m) +
      trWord A (y ++ x ++ y ++ m) + trWord A (y ++ y ++ x ++ m) =
    trWord B (x ++ y ++ y ++ m) + trWord B (x ++ y ++ y ++ m) +
      trWord B (y ++ x ++ y ++ m) + trWord B (y ++ y ++ x ++ m) +
      trWord B (y ++ x ++ y ++ m) + trWord B (y ++ y ++ x ++ m) at hsum
  rw [hxyy, hyyx] at hsum
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  have h2 : 2 * trWord A (y ++ x ++ y ++ m) +
        (2 * trWord B (x ++ y ++ y ++ m) + 2 * trWord B (y ++ y ++ x ++ m)) =
      2 * trWord B (y ++ x ++ y ++ m) +
        (2 * trWord B (x ++ y ++ y ++ m) + 2 * trWord B (y ++ y ++ x ++ m)) := by
    calc 2 * trWord A (y ++ x ++ y ++ m) +
          (2 * trWord B (x ++ y ++ y ++ m) + 2 * trWord B (y ++ y ++ x ++ m))
      _ = _ := by ring
      _ = _ := hsum
      _ = _ := by ring
  exact add_right_cancel h2

private def adjTransitions : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a ≠ b then 1 else 0) + adjTransitions (b :: l)

private def cyclicTransitions : List Bool → ℕ
  | [] => 0
  | a :: l => adjTransitions (a :: l) + if (a :: l).getLast (List.cons_ne_nil a l) ≠ a then 1 else 0

private lemma cyclicTransitions_of_ne_nil {l : List Bool} (hl : l ≠ []) :
    cyclicTransitions l = adjTransitions l + if l.getLast hl ≠ l.head hl then 1 else 0 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rfl

private lemma adjTransitions_append {l₁ l₂ : List Bool} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    adjTransitions (l₁ ++ l₂) =
      adjTransitions l₁ + adjTransitions l₂ + if l₁.getLast h₁ ≠ l₂.head h₂ then 1 else 0 := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨b, t₂, rfl⟩ := List.exists_cons_of_ne_nil h₂
      by_cases hab : a = b <;> simp [adjTransitions, hab, Nat.add_comm]
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have ih' := ih ht
      change adjTransitions (a :: ((b :: t') ++ l₂)) = _
      rw [show adjTransitions (a :: ((b :: t') ++ l₂)) =
        (if a ≠ b then 1 else 0) + adjTransitions ((b :: t') ++ l₂) from rfl, ih']
      simp only [adjTransitions, List.getLast_cons ht]
      omega

private lemma cyclicTransitions_append_comm (l₁ l₂ : List Bool) :
    cyclicTransitions (l₁ ++ l₂) = cyclicTransitions (l₂ ++ l₁) := by
  by_cases h₁ : l₁ = []
  · simp [h₁]
  · by_cases h₂ : l₂ = []
    · simp [h₂]
    · have h12 : l₁ ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ l₂
      have h21 : l₂ ++ l₁ ≠ [] := List.append_ne_nil_of_left_ne_nil h₂ l₁
      rw [cyclicTransitions_of_ne_nil h12, adjTransitions_append h₁ h₂,
        cyclicTransitions_of_ne_nil h21, adjTransitions_append h₂ h₁,
        List.getLast_append_of_ne_nil _ h₂, List.getLast_append_of_ne_nil _ h₁,
        List.head_append_of_ne_nil h₁, List.head_append_of_ne_nil h₂]
      omega

private lemma cyclicTransitions_eq_of_isRotated {l₁ l₂ : List Bool} (h : l₁ ~r l₂) :
    cyclicTransitions l₁ = cyclicTransitions l₂ := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn, cyclicTransitions_append_comm, List.take_append_drop]

private lemma cyclicTransitions_append_four {p₁ p₂ p₃ m : List Bool}
    (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) (h₃ : p₃ ≠ []) (hm : m ≠ []) :
    cyclicTransitions (p₁ ++ p₂ ++ p₃ ++ m) =
      adjTransitions p₁ + adjTransitions p₂ + adjTransitions p₃ + adjTransitions m +
        (if p₁.getLast h₁ ≠ p₂.head h₂ then 1 else 0) +
        (if p₂.getLast h₂ ≠ p₃.head h₃ then 1 else 0) +
        (if p₃.getLast h₃ ≠ m.head hm then 1 else 0) +
        (if m.getLast hm ≠ p₁.head h₁ then 1 else 0) := by
  have h12 : p₁ ++ p₂ ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ p₂
  have h123 : p₁ ++ p₂ ++ p₃ ≠ [] := List.append_ne_nil_of_left_ne_nil h12 p₃
  have h123m : p₁ ++ p₂ ++ p₃ ++ m ≠ [] := List.append_ne_nil_of_left_ne_nil h123 m
  rw [cyclicTransitions_of_ne_nil h123m, adjTransitions_append h123 hm,
    adjTransitions_append h12 h₃, adjTransitions_append h₁ h₂]
  have hh1 : (p₁ ++ p₂ ++ p₃ ++ m).head h123m = p₁.head h₁ := by
    simp [List.head_append_of_ne_nil h₁]
  have hl123 : (p₁ ++ p₂ ++ p₃).getLast h123 = p₃.getLast h₃ := List.getLast_append_of_ne_nil _ h₃
  have hl12 : (p₁ ++ p₂).getLast h12 = p₂.getLast h₂ := List.getLast_append_of_ne_nil _ h₂
  have hl123m : (p₁ ++ p₂ ++ p₃ ++ m).getLast h123m = m.getLast hm :=
    List.getLast_append_of_ne_nil _ hm
  rw [hh1, hl123, hl12, hl123m]
  omega

private def noThreeConsec (l : List Bool) : Prop :=
  ∀ p b q, l ≠ p ++ [b, b, b] ++ q

private lemma noThreeConsec_tail {a : Bool} {l : List Bool} (h : noThreeConsec (a :: l)) :
    noThreeConsec l := fun p b q heq ↦
  h (a :: p) b q (by simp [heq])

private lemma noThreeConsec_of_not_rotated {l : List Bool}
    (h : ¬ ∃ b u, l ~r (b :: b :: b :: u)) : noThreeConsec l := by
  intro p b q heq
  apply h
  refine ⟨b, q ++ p, ?_⟩
  rw [heq]
  have hrot := List.isRotated_append (l := p) (l' := [b, b, b] ++ q)
  simpa [List.append_assoc] using hrot

private lemma split_leading_trues : ∀ l : List Bool, false ∈ l → l.head? = some true →
    ∃ p q, l = p ++ false :: q ∧ p ≠ [] ∧ ∀ x ∈ p, x = true
  | [], hf, _ => by simp at hf
  | false :: _, _, hh => by simp at hh
  | true :: t, hf, _ => by
    cases t with
    | nil => simp at hf
    | cons a t' =>
      cases a
      · exact ⟨[true], t', rfl, by simp, by simp⟩
      · have hf' : false ∈ true :: t' := by simpa using hf
        obtain ⟨p, q, hpq, hne, htr⟩ := split_leading_trues (true :: t') hf' rfl
        refine ⟨true :: p, q, by simp [hpq], by simp, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact htr x hx'

private lemma exists_rotated_false_true {l : List Bool} (hf : false ∈ l) (ht : true ∈ l) :
    ∃ w : List Bool, l ~r w ∧ w.head? = some false ∧ w.getLast? = some true := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ht
  let l₁ := (true :: q) ++ p
  have hl₁ : (p ++ true :: q) ~r l₁ := List.isRotated_append
  have hf₁ : false ∈ l₁ := hl₁.mem_iff.mp hf
  obtain ⟨pref, rest, hpq, hp_ne, hpref_true⟩ := split_leading_trues l₁ hf₁ rfl
  refine ⟨(false :: rest) ++ pref, ?_, rfl, ?_⟩
  · refine hl₁.trans ?_
    rw [hpq]
    exact List.isRotated_append
  · rw [List.getLast?_append_of_ne_nil _ hp_ne, List.getLast?_eq_some_getLast hp_ne]
    congr 1
    exact hpref_true _ (List.getLast_mem hp_ne)

private lemma peelFalse_aux {l : List Bool} (hh : l.head? = some false)
    (hl : l.getLast? = some true) (h3 : noThreeConsec l) :
    ∃ (e : ℕ) (r : List Bool), (e = 1 ∨ e = 2) ∧ l = List.replicate e false ++ r ∧
      r.head? = some true ∧ r.getLast? = some true ∧ noThreeConsec r := by
  match l with
  | [] => simp at hh
  | [false] => simp at hl
  | [true] => simp at hh
  | true :: _ => simp at hh
  | false :: true :: t =>
    refine ⟨1, true :: t, Or.inl rfl, rfl, rfl, ?_, noThreeConsec_tail h3⟩
    simpa using hl
  | false :: false :: [] => simp at hl
  | false :: false :: true :: t =>
    refine ⟨2, true :: t, Or.inr rfl, rfl, rfl, ?_, noThreeConsec_tail (noThreeConsec_tail h3)⟩
    simpa using hl
  | false :: false :: false :: t =>
    exact absurd rfl (h3 [] false t)

private lemma peelTrue_aux {r : List Bool} (hh : r.head? = some true)
    (hl : r.getLast? = some true) (h3 : noThreeConsec r) :
    ∃ (f : ℕ) (l' : List Bool), (f = 1 ∨ f = 2) ∧ r = List.replicate f true ++ l' ∧
      (l' = [] ∨ (l'.head? = some false ∧ l'.getLast? = some true)) ∧ noThreeConsec l' := by
  match r with
  | [] => simp at hh
  | false :: _ => simp at hh
  | [true] =>
    exact ⟨1, [], Or.inl rfl, rfl, Or.inl rfl, fun p b q heq ↦ by cases p <;> simp at heq⟩
  | true :: false :: t =>
    refine ⟨1, false :: t, Or.inl rfl, rfl, Or.inr ⟨rfl, ?_⟩, noThreeConsec_tail h3⟩
    simpa using hl
  | [true, true] =>
    exact ⟨2, [], Or.inr rfl, rfl, Or.inl rfl, fun p b q heq ↦ by cases p <;> simp at heq⟩
  | true :: true :: false :: t =>
    refine ⟨2, false :: t, Or.inr rfl, rfl, Or.inr ⟨rfl, ?_⟩,
      noThreeConsec_tail (noThreeConsec_tail h3)⟩
    simpa using hl
  | true :: true :: true :: t =>
    exact absurd rfl (h3 [] true t)

private def encodeBlocks : List (ℕ × ℕ) → List Bool
  | [] => []
  | (e, f) :: rest => List.replicate e false ++ List.replicate f true ++ encodeBlocks rest

private lemma encodeBlocks_head_last {bs : List (ℕ × ℕ)} (hbs : bs ≠ [])
    (hbd : ∀ p ∈ bs, (p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 1 ∨ p.2 = 2)) :
    encodeBlocks bs ≠ [] ∧ (encodeBlocks bs).head? = some false ∧
      (encodeBlocks bs).getLast? = some true := by
  induction bs with
  | nil => exact absurd rfl hbs
  | cons p rest ih =>
    obtain ⟨e, f⟩ := p
    obtain ⟨he, hf⟩ := hbd (e, f) (by simp)
    have hfe : List.replicate e false ≠ [] := by rcases he with rfl | rfl <;> simp
    have hft : List.replicate f true ≠ [] := by rcases hf with rfl | rfl <;> simp
    have hne : encodeBlocks ((e, f) :: rest) ≠ [] := by simp [encodeBlocks, hfe]
    refine ⟨hne, ?_, ?_⟩
    · simp only [encodeBlocks]
      rcases he with rfl | rfl <;> simp
    · by_cases hr : rest = []
      · subst hr; simp only [encodeBlocks, List.append_nil]
        rw [List.getLast?_append_of_ne_nil _ hft]
        rcases hf with rfl | rfl <;> simp
      · obtain ⟨hne_r, _, hlast_r⟩ := ih hr fun q hq ↦ hbd q (by simp [hq])
        simp only [encodeBlocks]
        rwa [List.getLast?_append_of_ne_nil _ hne_r]

private lemma exists_encodeBlocks_eq (w : List Bool) :
    ∀ n : ℕ, w.length = n → w.head? = some false → w.getLast? = some true → noThreeConsec w →
      ∃ bs : List (ℕ × ℕ), bs ≠ [] ∧
        (∀ p ∈ bs, (p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 1 ∨ p.2 = 2)) ∧ encodeBlocks bs = w := by
  intro n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro hlen hh hl h3
    obtain ⟨e, r, he, rfl, hr_h, hr_l, hr_3⟩ := peelFalse_aux hh hl h3
    obtain ⟨f, l', hf, rfl, hl'_cases, hl'_3⟩ := peelTrue_aux hr_h hr_l hr_3
    rcases hl'_cases with rfl | ⟨hl'_h, hl'_l⟩
    · refine ⟨[(e, f)], by simp, fun p hp ↦ ?_, by simp [encodeBlocks]⟩
      simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨he, hf⟩
    · have hl'_lt : l'.length < n := by
        rw [← hlen, List.length_append, List.length_append, List.length_replicate,
          List.length_replicate]
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> omega
      obtain ⟨bs, _, hbs_bd, hbs_eq⟩ := ih l'.length hl'_lt l' rfl hl'_h hl'_l hl'_3
      refine ⟨(e, f) :: bs, List.cons_ne_nil _ _, fun p hp ↦ ?_, by simp [encodeBlocks, hbs_eq]⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨he, hf⟩
      · exact hbs_bd p hp'

private lemma adjTransitions_replicate (n : ℕ) (b : Bool) :
    adjTransitions (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.replicate_succ] at ih ⊢
      simp [adjTransitions, ih]

private lemma replicate_head {n : ℕ} (hn : n = 1 ∨ n = 2) (b : Bool) :
    (List.replicate n b).head (by rcases hn with rfl | rfl <;> simp) = b := by
  rcases hn with rfl | rfl <;> rfl

private lemma replicate_getLast {n : ℕ} (hn : n = 1 ∨ n = 2) (b : Bool) :
    (List.replicate n b).getLast (by rcases hn with rfl | rfl <;> simp) = b := by
  rcases hn with rfl | rfl <;> rfl

private lemma trWord_eq_of_len_le_three {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h1 : A.trace = B.trace)
    (h2 : (A ^ 2).trace = (B ^ 2).trace)
    (h3 : (A * Aᴴ).trace = (B * Bᴴ).trace)
    (h4 : (A ^ 3).trace = (B ^ 3).trace)
    (h5 : (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace)
    {l : List Bool} (hl : l.length ≤ 3) :
    trWord A l = trWord B l := by
  have h1' : trWord A [false] = trWord B [false] := by simpa [trWord] using h1
  have h2' : trWord A [false, false] = trWord B [false, false] := by
    simpa [trWord, sq] using h2
  have h3' : trWord A [false, true] = trWord B [false, true] := by
    simpa [trWord, star_eq_conjTranspose] using h3
  have h4' : trWord A [false, false, false] = trWord B [false, false, false] := by
    simpa [trWord, pow_succ, pow_zero, Matrix.mul_assoc] using h4
  have h5' : trWord A [false, false, true] = trWord B [false, false, true] := by
    simpa [trWord, sq, star_eq_conjTranspose, Matrix.mul_assoc] using h5
  rcases l with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨_, _⟩⟩⟩⟩
  · simp [trWord_nil]
  · cases b₁
    · exact h1'
    · exact trWord_eq_flip_reverse h1'
  · cases b₁ <;> cases b₂
    · exact h2'
    · exact h3'
    · rw [show [true, false] = [true] ++ [false] from rfl, trWord_append_comm A,
        trWord_append_comm B]
      exact h3'
    · exact trWord_eq_flip_reverse h2'
  · cases b₁ <;> cases b₂ <;> cases b₃
    · exact h4'
    · exact h5'
    · rw [show [false, true, false] = [false, true] ++ [false] from rfl,
        trWord_append_comm A, trWord_append_comm B]
      exact h5'
    · exact trWord_eq_flip_reverse h5'
    · rw [show [true, false, false] = [true] ++ [false, false] from rfl,
        trWord_append_comm A, trWord_append_comm B]
      exact h5'
    · have hrot : [true, false, true] ~r [false, true, true] := by
        simpa using List.isRotated_append (l := [true]) (l' := [false, true])
      rw [trWord_eq_of_isRotated A hrot, trWord_eq_of_isRotated B hrot]
      exact trWord_eq_flip_reverse h5'
    · have hrot : [true, true, false] ~r [false, true, true] := by
        simpa using List.isRotated_append (l := [true, true]) (l' := [false])
      rw [trWord_eq_of_isRotated A hrot, trWord_eq_of_isRotated B hrot]
      exact trWord_eq_flip_reverse h5'
    · exact trWord_eq_flip_reverse h4'
  · simp only [List.length_cons] at hl; omega

private lemma trWord_eq_all {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h1 : A.trace = B.trace)
    (h2 : (A ^ 2).trace = (B ^ 2).trace)
    (h3 : (A * Aᴴ).trace = (B * Bᴴ).trace)
    (h4 : (A ^ 3).trace = (B ^ 3).trace)
    (h5 : (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace)
    (h6 : (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace)
    (h7 : (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace = (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace) :
    ∀ L : ℕ, ∀ t : ℕ, ∀ l : List Bool, l.length = L → cyclicTransitions l = t →
      trWord A l = trWord B l := by
  have h6' : trWord A [false, false, true, true] = trWord B [false, false, true, true] := by
    simpa [trWord, sq, star_eq_conjTranspose, Matrix.mul_assoc] using h6
  have h7' : trWord A [false, false, true, true, false, true] =
      trWord B [false, false, true, true, false, true] := by
    simpa [trWord, sq, star_eq_conjTranspose, Matrix.mul_assoc] using h7
  intro L
  induction L using Nat.strongRecOn with
  | ind L ihLen =>
    have hsh : ∀ u : List Bool, u.length < L → trWord A u = trWord B u :=
      fun u hu ↦ ihLen u.length hu (cyclicTransitions u) u rfl rfl
    intro t
    induction t using Nat.strongRecOn with
    | ind t ihTrans =>
      intro l hl_len hl_trans
      by_cases hL3 : L ≤ 3
      · exact trWord_eq_of_len_le_three h1 h2 h3 h4 h5 (hl_len ▸ hL3)
      · have hL4 : 4 ≤ L := by omega
        by_cases hcube : ∃ b u, l ~r (b :: b :: b :: u)
        · obtain ⟨b, u, hrot⟩ := hcube
          have hlen_rot : (b :: b :: b :: u).length = L := by
            rw [← hl_len]; exact hrot.perm.length_eq.symm
          have hu_ne : u ≠ [] := by
            intro hnil; simp [hnil] at hlen_rot; omega
          rw [trWord_eq_of_isRotated A hrot, trWord_eq_of_isRotated B hrot]
          exact trWord_eq_of_ch3_cube b hu_ne (fun v hv ↦ hsh v (hlen_rot ▸ hv))
        · have hf_mem : false ∈ l := by
            by_contra hno
            have hall : ∀ x ∈ l, x = true := fun x hx ↦ by
              cases x
              · exact absurd hx hno
              · rfl
            rcases l with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, u⟩⟩⟩ <;> simp at hl_len
            · omega
            · omega
            · omega
            · exact hcube ⟨true, u, by
                have ha₁ := hall a₁ (by simp)
                have ha₂ := hall a₂ (by simp)
                have ha₃ := hall a₃ (by simp)
                subst ha₁ ha₂ ha₃; rfl⟩
          have ht_mem : true ∈ l := by
            by_contra hno
            have hall : ∀ x ∈ l, x = false := fun x hx ↦ by
              cases x
              · rfl
              · exact absurd hx hno
            rcases l with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, u⟩⟩⟩ <;> simp at hl_len
            · omega
            · omega
            · omega
            · exact hcube ⟨false, u, by
                have ha₁ := hall a₁ (by simp)
                have ha₂ := hall a₂ (by simp)
                have ha₃ := hall a₃ (by simp)
                subst ha₁ ha₂ ha₃; rfl⟩
          obtain ⟨w', hrot, hw'_h, hw'_l⟩ := exists_rotated_false_true hf_mem ht_mem
          have hw'_len : w'.length = L := by rw [← hl_len]; exact hrot.perm.length_eq.symm
          have hw'_trans : cyclicTransitions w' = t := by
            rw [← hl_trans]; exact (cyclicTransitions_eq_of_isRotated hrot).symm
          have hw'_3c : noThreeConsec w' := noThreeConsec_of_not_rotated fun ⟨b, u, hr⟩ ↦
            hcube ⟨b, u, hrot.trans hr⟩
          rw [trWord_eq_of_isRotated A hrot, trWord_eq_of_isRotated B hrot]
          obtain ⟨bs, hbs_ne, hbs_bd, hbs_eq⟩ :=
            exists_encodeBlocks_eq w' L hw'_len hw'_h hw'_l hw'_3c
          rw [← hbs_eq] at hw'_len hw'_trans ⊢
          rcases bs with _ | ⟨⟨e₁, f₁⟩, _ | ⟨⟨e₂, f₂⟩, _ | ⟨⟨e₃, f₃⟩, rest⟩⟩⟩
          · exact absurd rfl hbs_ne
          · obtain ⟨he₁, hf₁⟩ := hbs_bd (e₁, f₁) (by simp)
            simp only [encodeBlocks, List.append_nil, List.length_append,
              List.length_replicate] at hw'_len
            have he2 : e₁ = 2 := by
              rcases he₁ with rfl | rfl <;> rcases hf₁ with rfl | rfl <;> omega
            have hf2 : f₁ = 2 := by
              rcases he₁ with rfl | rfl <;> rcases hf₁ with rfl | rfl <;> omega
            subst he2 hf2
            exact h6'
          · obtain ⟨he₁, hf₁⟩ := hbs_bd (e₁, f₁) (by simp)
            obtain ⟨he₂, hf₂⟩ := hbs_bd (e₂, f₂) (by simp)
            have ht4 : t = 4 := by
              have hc := cyclicTransitions_append_four
                (p₁ := List.replicate e₁ false) (p₂ := List.replicate f₁ true)
                (p₃ := List.replicate e₂ false) (m := List.replicate f₂ true)
                (by rcases he₁ with rfl | rfl <;> simp)
                (by rcases hf₁ with rfl | rfl <;> simp)
                (by rcases he₂ with rfl | rfl <;> simp)
                (by rcases hf₂ with rfl | rfl <;> simp)
              simp only [adjTransitions_replicate, replicate_head he₁, replicate_head hf₁,
                replicate_head he₂, replicate_head hf₂, replicate_getLast he₁,
                replicate_getLast hf₁, replicate_getLast he₂, replicate_getLast hf₂, ne_eq,
                Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.true_eq_false] at hc
              simp only [encodeBlocks, List.append_nil, ← List.append_assoc] at hw'_trans
              omega
            by_cases hee : e₁ = e₂
            · subst hee
              let x := List.replicate e₁ false
              let y := List.replicate f₁ true
              let m := List.replicate f₂ true
              have hxne : x ≠ [] := by rcases he₁ with rfl | rfl <;> simp [x]
              have hyne : y ≠ [] := by rcases hf₁ with rfl | rfl <;> simp [y]
              have hmne : m ≠ [] := by rcases hf₂ with rfl | rfl <;> simp [m]
              have hxa : adjTransitions x = 0 := adjTransitions_replicate _ _
              have hya : adjTransitions y = 0 := adjTransitions_replicate _ _
              have hma : adjTransitions m = 0 := adjTransitions_replicate _ _
              have hxh : x.head hxne = false := replicate_head he₁ false
              have hxg : x.getLast hxne = false := replicate_getLast he₁ false
              have hyh : y.head hyne = true := replicate_head hf₁ true
              have hyg : y.getLast hyne = true := replicate_getLast hf₁ true
              have hmh : m.head hmne = true := replicate_head hf₂ true
              have hmg : m.getLast hmne = true := replicate_getLast hf₂ true
              have hw_eq : encodeBlocks [(e₁, f₁), (e₁, f₂)] = x ++ y ++ x ++ m := by
                simp [encodeBlocks, x, y, m, List.append_assoc]
              have hxxy_len : (x ++ x ++ y ++ m).length = L := by
                rw [← hw'_len, hw_eq]
                simp only [List.length_append]
                omega
              have hyxx_len : (y ++ x ++ x ++ m).length = L := by
                rw [← hw'_len, hw_eq]
                simp only [List.length_append]
                omega
              have hxxy_tr : cyclicTransitions (x ++ x ++ y ++ m) < t := by
                have hc := cyclicTransitions_append_four hxne hxne hyne hmne
                rw [hxa, hya, hma, hxg, hxh, hyg, hyh, hmg, hmh] at hc
                simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true,
                  Bool.true_eq_false, ↓reduceIte] at hc
                omega
              have hyxx_tr : cyclicTransitions (y ++ x ++ x ++ m) < t := by
                have hc := cyclicTransitions_append_four hyne hxne hxne hmne
                rw [hxa, hya, hma, hxg, hxh, hyg, hyh, hmg, hmh] at hc
                simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true,
                  Bool.true_eq_false, ↓reduceIte] at hc
                omega
              rw [hw_eq]
              exact trWord_eq_of_ch3_symm hxne hyne hmne
                (fun u hu ↦ hsh u (by rw [← hw'_len, hw_eq]; exact hu))
                (ihTrans _ hxxy_tr _ hxxy_len rfl) (ihTrans _ hyxx_tr _ hyxx_len rfl)
            · by_cases hff : f₁ = f₂
              · subst hff
                let x := List.replicate f₁ true
                let y := List.replicate e₂ false
                let m := List.replicate e₁ false
                have hxne : x ≠ [] := by rcases hf₁ with rfl | rfl <;> simp [x]
                have hyne : y ≠ [] := by rcases he₂ with rfl | rfl <;> simp [y]
                have hmne : m ≠ [] := by rcases he₁ with rfl | rfl <;> simp [m]
                have hxa : adjTransitions x = 0 := adjTransitions_replicate _ _
                have hya : adjTransitions y = 0 := adjTransitions_replicate _ _
                have hma : adjTransitions m = 0 := adjTransitions_replicate _ _
                have hxh : x.head hxne = true := replicate_head hf₁ true
                have hxg : x.getLast hxne = true := replicate_getLast hf₁ true
                have hyh : y.head hyne = false := replicate_head he₂ false
                have hyg : y.getLast hyne = false := replicate_getLast he₂ false
                have hmh : m.head hmne = false := replicate_head he₁ false
                have hmg : m.getLast hmne = false := replicate_getLast he₁ false
                have hw_rot : encodeBlocks [(e₁, f₁), (e₂, f₁)] ~r x ++ y ++ x ++ m := by
                  have h1 : encodeBlocks [(e₁, f₁), (e₂, f₁)] = m ++ (x ++ y ++ x) := by
                    simp [encodeBlocks, x, y, m, List.append_assoc]
                  rw [h1]
                  simpa [List.append_assoc] using
                    List.isRotated_append (l := m) (l' := x ++ y ++ x)
                have hlen_r : (x ++ y ++ x ++ m).length = L := by
                  rw [← hw'_len]; exact hw_rot.perm.length_eq.symm
                have hxxy_len : (x ++ x ++ y ++ m).length = L := by
                  rw [← hlen_r]
                  simp only [List.length_append]
                  omega
                have hyxx_len : (y ++ x ++ x ++ m).length = L := by
                  rw [← hlen_r]
                  simp only [List.length_append]
                  omega
                have hxxy_tr : cyclicTransitions (x ++ x ++ y ++ m) < t := by
                  have hc := cyclicTransitions_append_four hxne hxne hyne hmne
                  rw [hxa, hya, hma, hxg, hxh, hyg, hyh, hmg, hmh] at hc
                  simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true,
                    Bool.true_eq_false, ↓reduceIte] at hc
                  omega
                have hyxx_tr : cyclicTransitions (y ++ x ++ x ++ m) < t := by
                  have hc := cyclicTransitions_append_four hyne hxne hxne hmne
                  rw [hxa, hya, hma, hxg, hxh, hyg, hyh, hmg, hmh] at hc
                  simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true,
                    Bool.true_eq_false, ↓reduceIte] at hc
                  omega
                rw [trWord_eq_of_isRotated A hw_rot, trWord_eq_of_isRotated B hw_rot]
                exact trWord_eq_of_ch3_symm hxne hyne hmne
                  (fun u hu ↦ hsh u (hlen_r ▸ hu))
                  (ihTrans _ hxxy_tr _ hxxy_len rfl) (ihTrans _ hyxx_tr _ hyxx_len rfl)
              · have he_cases : (e₁ = 1 ∧ e₂ = 2) ∨ (e₁ = 2 ∧ e₂ = 1) := by omega
                have hf_cases : (f₁ = 1 ∧ f₂ = 2) ∨ (f₁ = 2 ∧ f₂ = 1) := by omega
                rcases he_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases hf_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hw_rot : encodeBlocks [(1, 1), (2, 2)] ~r
                      [false, false, true, true, false, true] := by
                    simpa [encodeBlocks] using List.isRotated_append
                      (l := [false, true]) (l' := [false, false, true, true])
                  rw [trWord_eq_of_isRotated A hw_rot, trWord_eq_of_isRotated B hw_rot]
                  exact h7'
                · have hlen6 : L = 6 := by simpa [encodeBlocks] using hw'_len.symm
                  subst hlen6
                  have hrot2 : encodeBlocks [(1, 2), (2, 1)] ~r
                      [true, false, false, true, false, true] := by
                    simpa [encodeBlocks] using List.isRotated_append
                      (l := [false, true]) (l' := [true, false, false, true])
                  rw [trWord_eq_of_isRotated A hrot2, trWord_eq_of_isRotated B hrot2]
                  have hyyx_tr :
                      cyclicTransitions ([true] ++ [true] ++ [false, false] ++ [false, true]) <
                        t := by
                    rw [ht4]; decide
                  exact trWord_eq_of_ch3_yz (x := [false, false]) (y := [true]) (m := [false, true])
                    (by simp) (by simp) (by simp) (fun u hu ↦ hsh u (by simpa using hu)) h7'
                    (ihTrans _ hyyx_tr _ rfl rfl)
                · have hlen6 : L = 6 := by simpa [encodeBlocks] using hw'_len.symm
                  subst hlen6
                  have hrot2 : encodeBlocks [(2, 1), (1, 2)] ~r
                      [true, false, false, true, false, true] := by
                    simpa [encodeBlocks] using List.isRotated_append
                      (l := [false, false, true, false, true]) (l' := [true])
                  rw [trWord_eq_of_isRotated A hrot2, trWord_eq_of_isRotated B hrot2]
                  have hyyx_tr :
                      cyclicTransitions ([true] ++ [true] ++ [false, false] ++ [false, true]) <
                        t := by
                    rw [ht4]; decide
                  exact trWord_eq_of_ch3_yz (x := [false, false]) (y := [true]) (m := [false, true])
                    (by simp) (by simp) (by simp) (fun u hu ↦ hsh u (by simpa using hu)) h7'
                    (ihTrans _ hyyx_tr _ rfl rfl)
                · simpa [encodeBlocks] using h7'
          · obtain ⟨he₁, hf₁⟩ := hbs_bd (e₁, f₁) (by simp)
            obtain ⟨he₂, hf₂⟩ := hbs_bd (e₂, f₂) (by simp)
            obtain ⟨he₃, hf₃⟩ := hbs_bd (e₃, f₃) (by simp)
            have hrest_bd : ∀ p ∈ rest, (p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 1 ∨ p.2 = 2) :=
              fun p hp ↦ hbs_bd p (by simp [hp])
            let x := List.replicate e₁ false ++ List.replicate f₁ true
            let y := List.replicate e₂ false
            let z := List.replicate f₂ true ++ List.replicate e₃ false
            let m := List.replicate f₃ true ++ encodeBlocks rest
            have hfe₁ : List.replicate e₁ false ≠ [] := by rcases he₁ with rfl | rfl <;> simp
            have hft₁ : List.replicate f₁ true ≠ [] := by rcases hf₁ with rfl | rfl <;> simp
            have hfe₂ : List.replicate e₂ false ≠ [] := by rcases he₂ with rfl | rfl <;> simp
            have hft₂ : List.replicate f₂ true ≠ [] := by rcases hf₂ with rfl | rfl <;> simp
            have hfe₃ : List.replicate e₃ false ≠ [] := by rcases he₃ with rfl | rfl <;> simp
            have hft₃ : List.replicate f₃ true ≠ [] := by rcases hf₃ with rfl | rfl <;> simp
            have hxne : x ≠ [] := List.append_ne_nil_of_left_ne_nil hfe₁ _
            have hyne : y ≠ [] := hfe₂
            have hzne : z ≠ [] := List.append_ne_nil_of_left_ne_nil hft₂ _
            have hmne : m ≠ [] := List.append_ne_nil_of_left_ne_nil hft₃ _
            have hxg : x.getLast hxne = true := by
              rw [List.getLast_append_of_ne_nil _ hft₁]; exact replicate_getLast hf₁ true
            have hxh : x.head hxne = false := by
              rw [List.head_append_of_ne_nil hfe₁]; exact replicate_head he₁ false
            have hyg : y.getLast hyne = false := replicate_getLast he₂ false
            have hyh : y.head hyne = false := replicate_head he₂ false
            have hzg : z.getLast hzne = false := by
              rw [List.getLast_append_of_ne_nil _ hfe₃]; exact replicate_getLast he₃ false
            have hzh : z.head hzne = true := by
              rw [List.head_append_of_ne_nil hft₂]; exact replicate_head hf₂ true
            have hmh : m.head hmne = true := by
              rw [List.head_append_of_ne_nil hft₃]; exact replicate_head hf₃ true
            have hmg : m.getLast hmne = true := by
              by_cases hr : rest = []
              · subst hr
                simp only [m, encodeBlocks, List.append_nil] at hmne ⊢
                exact replicate_getLast hf₃ true
              · obtain ⟨hne_r, _, hl_r⟩ := encodeBlocks_head_last hr hrest_bd
                rw [List.getLast_append_of_ne_nil _ hne_r]
                rw [List.getLast?_eq_some_getLast hne_r] at hl_r
                exact Option.some.inj hl_r
            have hw_eq : encodeBlocks ((e₁, f₁) :: (e₂, f₂) :: (e₃, f₃) :: rest) =
                x ++ y ++ z ++ m := by
              simp [encodeBlocks, x, y, z, m, List.append_assoc]
            have hc_orig := cyclicTransitions_append_four hxne hyne hzne hmne
            rw [hxg, hyh, hyg, hzh, hzg, hmh, hmg, hxh] at hc_orig
            have hc_xzym := cyclicTransitions_append_four hxne hzne hyne hmne
            rw [hxg, hzh, hzg, hyh, hyg, hmh, hmg, hxh] at hc_xzym
            have hc_yxzm := cyclicTransitions_append_four hyne hxne hzne hmne
            rw [hyg, hxh, hxg, hzh, hzg, hmh, hmg, hyh] at hc_yxzm
            have hc_yzxm := cyclicTransitions_append_four hyne hzne hxne hmne
            rw [hyg, hzh, hzg, hxh, hxg, hmh, hmg, hyh] at hc_yzxm
            have hc_zxym := cyclicTransitions_append_four hzne hxne hyne hmne
            rw [hzg, hxh, hxg, hyh, hyg, hmh, hmg, hzh] at hc_zxym
            have hc_zyxm := cyclicTransitions_append_four hzne hyne hxne hmne
            rw [hzg, hyh, hyg, hxh, hxg, hmh, hmg, hzh] at hc_zyxm
            simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true,
              Bool.true_eq_false, ↓reduceIte] at hc_orig hc_xzym hc_yxzm hc_yzxm hc_zxym hc_zyxm
            rw [hw_eq] at hw'_len hw'_trans
            have hxzym_lt : cyclicTransitions (x ++ z ++ y ++ m) < t := by omega
            have hyxzm_lt : cyclicTransitions (y ++ x ++ z ++ m) < t := by omega
            have hyzxm_lt : cyclicTransitions (y ++ z ++ x ++ m) < t := by omega
            have hzxym_lt : cyclicTransitions (z ++ x ++ y ++ m) < t := by omega
            have hzyxm_lt : cyclicTransitions (z ++ y ++ x ++ m) < t := by omega
            have hxzym_len : (x ++ z ++ y ++ m).length = L := by
              rw [← hw'_len]; simp only [List.length_append]; omega
            have hyxzm_len : (y ++ x ++ z ++ m).length = L := by
              rw [← hw'_len]; simp only [List.length_append]; omega
            have hyzxm_len : (y ++ z ++ x ++ m).length = L := by
              rw [← hw'_len]; simp only [List.length_append]; omega
            have hzxym_len : (z ++ x ++ y ++ m).length = L := by
              rw [← hw'_len]; simp only [List.length_append]; omega
            have hzyxm_len : (z ++ y ++ x ++ m).length = L := by
              rw [← hw'_len]; simp only [List.length_append]; omega
            rw [hw_eq]
            exact trWord_eq_of_ch3 hxne hyne hzne hmne
              (fun u hu ↦ hsh u (hw'_len ▸ hu))
              (ihTrans _ hxzym_lt _ hxzym_len rfl)
              (ihTrans _ hyxzm_lt _ hyxzm_len rfl)
              (ihTrans _ hyzxm_lt _ hyzxm_len rfl)
              (ihTrans _ hzxym_lt _ hzxym_len rfl)
              (ihTrans _ hzyxm_lt _ hzyxm_len rfl)

/-- **Sibirskii's seven-trace criterion (1968)** for $3 \times 3$ complex matrices: `A` and `B`
are unitarily similar ($\exists U \in U(3, \mathbb{C}),\, U A U^{\mathrm{H}} = B$) if and only if
they share the seven traces $\mathrm{tr}(A)$, $\mathrm{tr}(A^2)$, $\mathrm{tr}(A A^{\mathrm{H}})$,
$\mathrm{tr}(A^3)$, $\mathrm{tr}(A^2 A^{\mathrm{H}})$, $\mathrm{tr}(A^2 (A^{\mathrm{H}})^2)$, and
$\mathrm{tr}(A^2 (A^{\mathrm{H}})^2 A A^{\mathrm{H}})$. -/
theorem exists_mem_unitaryGroup_conj_eq_fin_three_iff (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (∃ U ∈ unitaryGroup (Fin 3) ℂ, U * A * Uᴴ = B) ↔
      A.trace = B.trace ∧
      (A ^ 2).trace = (B ^ 2).trace ∧
      (A * Aᴴ).trace = (B * Bᴴ).trace ∧
      (A ^ 3).trace = (B ^ 3).trace ∧
      (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace = (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [trWord] using (trace_evalStarWord_conj_unitary hU A (FreeMonoid.of false)).symm
    · rw [← evalStarWord_sq A, ← evalStarWord_sq (U * A * Uᴴ)]
      exact (trace_evalStarWord_conj_unitary hU A _).symm
    · simpa [star_eq_conjTranspose] using
        (trace_evalStarWord_conj_unitary hU A (FreeMonoid.of false * FreeMonoid.of true)).symm
    · simpa [pow_succ, pow_zero, Matrix.mul_assoc] using (trace_evalStarWord_conj_unitary hU A
        (FreeMonoid.of false * FreeMonoid.of false * FreeMonoid.of false)).symm
    · simpa [sq, star_eq_conjTranspose, Matrix.mul_assoc] using
        (trace_evalStarWord_conj_unitary hU A
          (FreeMonoid.of false * FreeMonoid.of false * FreeMonoid.of true)).symm
    · simpa [sq, star_eq_conjTranspose, Matrix.mul_assoc] using
        (trace_evalStarWord_conj_unitary hU A
          ((FreeMonoid.of false * FreeMonoid.of false) *
            (FreeMonoid.of true * FreeMonoid.of true))).symm
    · simpa [sq, star_eq_conjTranspose, Matrix.mul_assoc] using
        (trace_evalStarWord_conj_unitary hU A
          (FreeMonoid.of false * FreeMonoid.of false * FreeMonoid.of true * FreeMonoid.of true *
            FreeMonoid.of false * FreeMonoid.of true)).symm
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord]
    intro w
    rw [← FreeMonoid.ofList_toList w]
    exact trWord_eq_all h1 h2 h3 h4 h5 h6 h7 w.toList.length (cyclicTransitions w.toList) w.toList
      rfl rfl

/-- Variant of `Matrix.exists_mem_unitaryGroup_conj_eq_fin_three_iff` with conjugation written as
$U^{\mathrm{H}} B U = A$. -/
theorem exists_mem_unitaryGroup_conjTranspose_mul_mul_eq_fin_three_iff
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (∃ U ∈ unitaryGroup (Fin 3) ℂ, Uᴴ * B * U = A) ↔
      A.trace = B.trace ∧
      (A ^ 2).trace = (B ^ 2).trace ∧
      (A * Aᴴ).trace = (B * Bᴴ).trace ∧
      (A ^ 3).trace = (B ^ 3).trace ∧
      (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace = (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace := by
  rw [← exists_mem_unitaryGroup_conj_eq_fin_three_iff A B]
  constructor
  · rintro ⟨U, hU, hUA⟩
    refine ⟨U, hU, ?_⟩
    have hmul := congrArg (fun M ↦ U * M * Uᴴ) hUA
    have hU1 : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    calc U * A * Uᴴ = U * (Uᴴ * B * U) * Uᴴ := hmul.symm
      _ = (U * Uᴴ) * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨U, hU, hUB⟩
    refine ⟨U, hU, ?_⟩
    have hmul := congrArg (fun M ↦ Uᴴ * M * U) hUB
    have hU1 : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    calc Uᴴ * B * U = Uᴴ * (U * A * Uᴴ) * U := hmul.symm
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- Variant of `Matrix.exists_mem_unitaryGroup_conj_eq_fin_three_iff` using
$\mathrm{tr}(A^{\mathrm{H}} A) = \mathrm{tr}(B^{\mathrm{H}} B)$ and explicit grouping
$\mathrm{tr}(A^2 (A^{\mathrm{H}})^2 (A A^{\mathrm{H}}))$. -/
theorem exists_mem_unitaryGroup_conj_eq_fin_three_iff' (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (∃ U ∈ unitaryGroup (Fin 3) ℂ, U * A * Uᴴ = B) ↔
      A.trace = B.trace ∧
      (A ^ 2).trace = (B ^ 2).trace ∧
      (Aᴴ * A).trace = (Bᴴ * B).trace ∧
      (A ^ 3).trace = (B ^ 3).trace ∧
      (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2 * (A * Aᴴ)).trace = (B ^ 2 * (Bᴴ) ^ 2 * (B * Bᴴ)).trace := by
  rw [exists_mem_unitaryGroup_conj_eq_fin_three_iff A B, Matrix.trace_mul_comm A Aᴴ,
    Matrix.trace_mul_comm B Bᴴ, Matrix.mul_assoc (A ^ 2 * (Aᴴ) ^ 2) A Aᴴ,
    Matrix.mul_assoc (B ^ 2 * (Bᴴ) ^ 2) B Bᴴ]

/-- Positive nontrivial $3 \times 3$ witness: the nilpotent Jordan block $E_{0,1} + E_{1,2}$ is
unitarily similar to $E_{2,1} + E_{1,0}$ via Sibirskii's seven-trace criterion. -/
theorem exists_mem_unitaryGroup_conj_eq_jordan_fin_three :
    ∃ U ∈ unitaryGroup (Fin 3) ℂ,
      U * Matrix.of (fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℂ) else 0) *
          Uᴴ =
        Matrix.of (fun i j : Fin 3 ↦ if (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℂ) else 0) := by
  rw [exists_mem_unitaryGroup_conj_eq_fin_three_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, pow_succ, pow_zero,
        Matrix.one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.isValue, Complex.star_def, apply_ite (starRingEnd ℂ), map_one, map_zero,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num

/-- Sharpness counterexample for Sibirskii's $3 \times 3$ seven-trace criterion:
$A = E_{0,1} + 2 E_{1,2}$ and $B = E_{1,0} + 2 E_{2,1}$ share all first six traces
$(0, 0, 5, 0, 0, 4)$, yet fail the seventh trace ($4 \neq 16$) and therefore are not unitarily
similar. -/
theorem not_exists_mem_unitaryGroup_conj_eq_weighted_jordan_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 1 then 2 else 0
    (A.trace = B.trace ∧ (A ^ 2).trace = (B ^ 2).trace ∧ (A * Aᴴ).trace = (B * Bᴴ).trace ∧
      (A ^ 3).trace = (B ^ 3).trace ∧ (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace ∧
      (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace) ∧
      (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace ≠ (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace ∧
      ¬ ∃ U ∈ unitaryGroup (Fin 3) ℂ, U * A * Uᴴ = B := by
  intro A B
  have h1 : A.trace = B.trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three]
  have h2 : (A ^ 2).trace = (B ^ 2).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, sq, Matrix.mul_apply]
  have h3 : (A * Aᴴ).trace = (B * Bᴴ).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h4 : (A ^ 3).trace = (B ^ 3).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, pow_succ, pow_zero, Matrix.mul_apply]
  have h5 : (A ^ 2 * Aᴴ).trace = (B ^ 2 * Bᴴ).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, sq, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h6 : (A ^ 2 * (Aᴴ) ^ 2).trace = (B ^ 2 * (Bᴴ) ^ 2).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, sq, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h7 : (A ^ 2 * (Aᴴ) ^ 2 * A * Aᴴ).trace ≠ (B ^ 2 * (Bᴴ) ^ 2 * B * Bᴴ).trace := by
    simp [A, B, Matrix.trace, Fin.sum_univ_three, sq, Matrix.mul_apply, Matrix.conjTranspose_apply]
    norm_num
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, ?_⟩
  rw [exists_mem_unitaryGroup_conj_eq_fin_three_iff]
  rintro ⟨_, _, _, _, _, _, h7eq⟩
  exact h7 h7eq

end Sibirskii

end Matrix
