module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RE
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Tactic
import PaperLib.NumberTheory.Diophantine.DPRM
import PaperLib.NumberTheory.Diophantine.KroneckerMasking
import PaperLib.NumberTheory.Diophantine.RelationCombining
import PaperLib.NumberTheory.Diophantine.SunGenFun
import PaperLib.NumberTheory.Diophantine.SunTenKernel
import PaperLib.NumberTheory.Diophantine.SunTenPell

/-!
# Sun's 10-Unknown Diophantine Representation Theorem

Direct proof under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) of Zhi-Wei Sun's
theorem (Theorem 1.1(ii), *Sci. China Math.* **64** (2021), 281–306): every computably enumerable
subset `S ⊆ ℕ` admits a polynomial `P ∈ MvPolynomial (Fin 1 ⊕ Fin 10) ℤ` such that `a ∈ S` holds if
and only if `P(a, z₀, …, z₉) = 0` has an integer solution `z : Fin 10 → ℤ` with `z 9 ≠ 0`.

## Main declarations

- `PaperLib.SunTenUnknowns.sun_fixedVar_ten_int_nonzero_of_poly`: 10-unknown integer compression
  with `z 9 ≠ 0` for any parameterized Diophantine polynomial over `ℕ`.
- `PaperLib.SunTenUnknowns.sun_fixedVar_ten_int_nonzero_proof`: complete proof of Sun's 10-unknown
  representation theorem for every `REPred` subset `S ⊆ ℕ`.

## References

- Z.-W. Sun (2021), *Further results on Hilbert's tenth problem*, Science China Mathematics **64**,
  no. 2, 281–306, Theorem 1.1(ii), DOI: `10.1007/s11425-020-1813-5`.
- Yu. V. Matiyasevich and J. Robinson (1975), *Reduction of an arbitrary Diophantine equation to
  one in 13 unknowns*, Acta Arithmetica **27**, 521–553.
* Yuchen Ding, Junfeng Li, *An AI Proof of 18-Variable Undecidability for Diophantine Equations
  over $\mathbb Z[i]$*, arXiv:2606.12776 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SunTenUnknowns

open KroneckerMasking PaperLib.SunTenKernel PaperLib.SunGenFun PaperLib.SunTenPell

/-! ### 4. Explicit 10-Unknown Polynomial and Sun's Representation Theorem -/

/-- Polynomial-level Pell + inequality + relation-combining core given the `15` input polynomials
`(R, W₀, F, U, P_shift, P_pow, N₀, w, y', u', q, S', T', M, z₉)`. -/
private noncomputable def pellCombinePoly
    (R_p W₀_p F_p U_p Ps_p Pp_p N₀_p w_p y'_p u'_p q_p S'_p T'_p M_p z9_p :
      MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
  let N : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 4 * N₀_p
  let B₀ : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 2 * N + 8
  let D₁ : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
  let A : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 2 * Pp_p * D₁ * (2 * w_p) ^ 2
  let y : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 2 * y'_p + 1
  let x_sq : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (A ^ 2 - 1) * y ^ 2 + 1
  let D₂ : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := y ^ 4 * (A ^ 2 - 1)
  let u : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 1 + 4 * D₁ * D₂ * u'_p
  let tp : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (N + 1) + 4 * y * q_p
  let bp : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := A + u ^ 2 * (4 * A * y ^ 2 - A + 1)
  let S : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := Pp_p + 2 * Pp_p * S'_p
  let T₂ : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := U_p * T'_p
  let resS : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    (16 * A ^ 2 * x_sq + (4 * A - 1) * S ^ 2) ^ 2 - 16 * S ^ 4 * (A ^ 2 - 1)
  let resT : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ((8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2 - 16 * A ^ 2 * x_sq) ^ 2 -
      (4 * (2 * A - 1)) ^ 2 * T₂ ^ 4 * (A ^ 2 - 1)
  let num : Fin 8 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ![R_p, 8 * W₀_p, 8 * F_p, 2 * N + 3, resS, resT, 16 * A ^ 2 * x_sq, 1]
  let den : Fin 8 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ![U_p, Ps_p, Ps_p, y, 4 * A * S ^ 3, 4 * A ^ 2 * T₂ ^ 3,
      (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2, u'_p]
  let X_ineq : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := ineqCombPoly num den
  let B : Fin 5 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ![(B₀ ^ 2 - 1) * ((2 * w_p) ^ 2 - 1),
      x_sq,
      (A ^ 2 - 1) * (u ^ 2 - 1),
      (bp ^ 2 - 1) * tp ^ 2 + 1,
      (8 * X_ineq + 6) * z9_p ^ 2 + 1]
  let S_div : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := D₁ * u
  let T_div : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ((2 * w_p) ^ 2 - 1) * u + ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁
  RelationCombining.substCombinePoly B S_div T_div M_p

/-- Integer-level evaluation counterpart of `pellCombinePoly`. -/
private noncomputable def pellCombineEval
    (R W₀ F U Ps Pp N₀ w y' u' q S' T' M z9 : ℤ) : ℤ :=
  let N : ℤ := 4 * N₀
  let B₀ : ℤ := 2 * N + 8
  let D₁ : ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
  let A : ℤ := 2 * Pp * D₁ * (2 * w) ^ 2
  let y : ℤ := 2 * y' + 1
  let x_sq : ℤ := (A ^ 2 - 1) * y ^ 2 + 1
  let D₂ : ℤ := y ^ 4 * (A ^ 2 - 1)
  let u : ℤ := 1 + 4 * D₁ * D₂ * u'
  let tp : ℤ := (N + 1) + 4 * y * q
  let bp : ℤ := A + u ^ 2 * (4 * A * y ^ 2 - A + 1)
  let S : ℤ := Pp + 2 * Pp * S'
  let T₂ : ℤ := U * T'
  let num : Fin 8 → ℤ :=
    ![R, 8 * W₀, 8 * F, 2 * N + 3,
      residualS A x_sq S, residualT A x_sq T₂, 16 * A ^ 2 * x_sq, 1]
  let den : Fin 8 → ℤ :=
    ![U, Ps, Ps, y, 4 * A * S ^ 3, 4 * A ^ 2 * T₂ ^ 3,
      (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2, u']
  let X_ineq : ℤ := ineqComb num den
  let B : Fin 5 → ℤ :=
    ![(B₀ ^ 2 - 1) * ((2 * w) ^ 2 - 1), x_sq, (A ^ 2 - 1) * (u ^ 2 - 1),
      (bp ^ 2 - 1) * tp ^ 2 + 1, (8 * X_ineq + 6) * z9 ^ 2 + 1]
  let S_div : ℤ := D₁ * u
  let T_div : ℤ := ((2 * w) ^ 2 - 1) * u + ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁
  MvPolynomial.eval (Sum.elim B ![S_div, T_div, M]) (RelationCombining.combinePoly 5)

private lemma eval_pellCombinePoly (v : Fin 1 ⊕ Fin 10 → ℤ)
    (R_p W₀_p F_p U_p Ps_p Pp_p N₀_p w_p y'_p u'_p q_p S'_p T'_p M_p z9_p :
      MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) :
    MvPolynomial.eval v
      (pellCombinePoly R_p W₀_p F_p U_p Ps_p Pp_p N₀_p w_p y'_p u'_p q_p S'_p T'_p M_p z9_p) =
    pellCombineEval (MvPolynomial.eval v R_p) (MvPolynomial.eval v W₀_p)
      (MvPolynomial.eval v F_p) (MvPolynomial.eval v U_p) (MvPolynomial.eval v Ps_p)
      (MvPolynomial.eval v Pp_p) (MvPolynomial.eval v N₀_p) (MvPolynomial.eval v w_p)
      (MvPolynomial.eval v y'_p) (MvPolynomial.eval v u'_p) (MvPolynomial.eval v q_p)
      (MvPolynomial.eval v S'_p) (MvPolynomial.eval v T'_p) (MvPolynomial.eval v M_p)
      (MvPolynomial.eval v z9_p) := by
  unfold pellCombinePoly pellCombineEval
  rw [RelationCombining.eval_substCombinePoly]
  set N_p := 4 * N₀_p
  set B₀_p := 2 * N_p + 8
  set D₁_p := (B₀_p - 1) ^ 2 * (B₀_p ^ 2 - 1)
  set A_p := 2 * Pp_p * D₁_p * (2 * w_p) ^ 2
  set y_p := 2 * y'_p + 1
  set x_sq_p := (A_p ^ 2 - 1) * y_p ^ 2 + 1
  set D₂_p := y_p ^ 4 * (A_p ^ 2 - 1)
  set u_p := 1 + 4 * D₁_p * D₂_p * u'_p
  set tp_p := (N_p + 1) + 4 * y_p * q_p
  set bp_p := A_p + u_p ^ 2 * (4 * A_p * y_p ^ 2 - A_p + 1)
  set S_p := Pp_p + 2 * Pp_p * S'_p
  set T₂_p := U_p * T'_p
  set resS_p := (16 * A_p ^ 2 * x_sq_p + (4 * A_p - 1) * S_p ^ 2) ^ 2 -
    16 * S_p ^ 4 * (A_p ^ 2 - 1)
  set resT_p := ((8 * A_p ^ 2 - 4 * A_p - 3) * T₂_p ^ 2 - 16 * A_p ^ 2 * x_sq_p) ^ 2 -
    (4 * (2 * A_p - 1)) ^ 2 * T₂_p ^ 4 * (A_p ^ 2 - 1)
  set N := 4 * MvPolynomial.eval v N₀_p
  set B₀ := 2 * N + 8
  set D₁ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
  set A := 2 * MvPolynomial.eval v Pp_p * D₁ * (2 * MvPolynomial.eval v w_p) ^ 2
  set y := 2 * MvPolynomial.eval v y'_p + 1
  set x_sq := (A ^ 2 - 1) * y ^ 2 + 1
  set D₂ := y ^ 4 * (A ^ 2 - 1)
  set u := 1 + 4 * D₁ * D₂ * MvPolynomial.eval v u'_p
  set tp := (N + 1) + 4 * y * MvPolynomial.eval v q_p
  set bp := A + u ^ 2 * (4 * A * y ^ 2 - A + 1)
  set S := MvPolynomial.eval v Pp_p + 2 * MvPolynomial.eval v Pp_p * MvPolynomial.eval v S'_p
  set T₂ := MvPolynomial.eval v U_p * MvPolynomial.eval v T'_p
  have hN : MvPolynomial.eval v N_p = N := by simp only [N_p, N, map_mul, map_ofNat]
  have hB₀ : MvPolynomial.eval v B₀_p = B₀ := by
    simp only [B₀_p, B₀, map_add, map_mul, map_ofNat, hN]
  have hD₁ : MvPolynomial.eval v D₁_p = D₁ := by
    simp only [D₁_p, D₁, map_mul, map_sub, map_pow, map_one, hB₀]
  have hA : MvPolynomial.eval v A_p = A := by
    simp only [A_p, A, map_mul, map_pow, map_ofNat, hD₁]
  have hy : MvPolynomial.eval v y_p = y := by
    simp only [y_p, y, map_add, map_mul, map_one, map_ofNat]
  have hx_sq : MvPolynomial.eval v x_sq_p = x_sq := by
    simp only [x_sq_p, x_sq, map_add, map_mul, map_sub, map_pow, map_one, hA, hy]
  have hD₂ : MvPolynomial.eval v D₂_p = D₂ := by
    simp only [D₂_p, D₂, map_mul, map_sub, map_pow, map_one, hA, hy]
  have hu : MvPolynomial.eval v u_p = u := by
    simp only [u_p, u, map_add, map_mul, map_one, map_ofNat, hD₁, hD₂]
  have htp : MvPolynomial.eval v tp_p = tp := by
    simp only [tp_p, tp, map_add, map_mul, map_one, map_ofNat, hN, hy]
  have hbp : MvPolynomial.eval v bp_p = bp := by
    simp only [bp_p, bp, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hA, hu, hy]
  have hS : MvPolynomial.eval v S_p = S := by
    simp only [S_p, S, map_add, map_mul, map_ofNat]
  have hT₂ : MvPolynomial.eval v T₂_p = T₂ := by simp only [T₂_p, T₂, map_mul]
  have hresS : MvPolynomial.eval v resS_p = residualS A x_sq S := by
    rw [residualS_eq]
    simp only [resS_p, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      hA, hx_sq, hS]
  have hresT : MvPolynomial.eval v resT_p = residualT A x_sq T₂ := by
    rw [residualT_eq]
    simp only [resT_p, map_sub, map_mul, map_pow, map_one, map_ofNat, hA, hx_sq, hT₂]
  set num_p : Fin 8 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ![R_p, 8 * W₀_p, 8 * F_p, 2 * N_p + 3, resS_p, resT_p, 16 * A_p ^ 2 * x_sq_p, 1]
  set den_p : Fin 8 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ![U_p, Ps_p, Ps_p, y_p, 4 * A_p * S_p ^ 3, 4 * A_p ^ 2 * T₂_p ^ 3,
      (8 * A_p ^ 2 - 4 * A_p - 3) * T₂_p ^ 2, u'_p]
  set num : Fin 8 → ℤ :=
    ![MvPolynomial.eval v R_p, 8 * MvPolynomial.eval v W₀_p, 8 * MvPolynomial.eval v F_p,
      2 * N + 3, residualS A x_sq S, residualT A x_sq T₂, 16 * A ^ 2 * x_sq, 1]
  set den : Fin 8 → ℤ :=
    ![MvPolynomial.eval v U_p, MvPolynomial.eval v Ps_p, MvPolynomial.eval v Ps_p, y,
      4 * A * S ^ 3, 4 * A ^ 2 * T₂ ^ 3,
      (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2, MvPolynomial.eval v u'_p]
  have hX : MvPolynomial.eval v (ineqCombPoly num_p den_p) = ineqComb num den := by
    rw [eval_ineqCombPoly]
    congr 1
    · funext k; fin_cases k
      · rfl
      · change MvPolynomial.eval v (8 * W₀_p) = 8 * MvPolynomial.eval v W₀_p
        simp only [map_mul, map_ofNat]
      · change MvPolynomial.eval v (8 * F_p) = 8 * MvPolynomial.eval v F_p
        simp only [map_mul, map_ofNat]
      · change MvPolynomial.eval v (2 * N_p + 3) = 2 * N + 3
        simp only [map_add, map_mul, map_ofNat, hN]
      · exact hresS
      · exact hresT
      · change MvPolynomial.eval v (16 * A_p ^ 2 * x_sq_p) = 16 * A ^ 2 * x_sq
        simp only [map_mul, map_pow, map_ofNat, hA, hx_sq]
      · exact map_one _
    · funext k; fin_cases k
      · rfl
      · rfl
      · rfl
      · exact hy
      · change MvPolynomial.eval v (4 * A_p * S_p ^ 3) = 4 * A * S ^ 3
        simp only [map_mul, map_pow, map_ofNat, hA, hS]
      · change MvPolynomial.eval v (4 * A_p ^ 2 * T₂_p ^ 3) = 4 * A ^ 2 * T₂ ^ 3
        simp only [map_mul, map_pow, map_ofNat, hA, hT₂]
      · change MvPolynomial.eval v ((8 * A_p ^ 2 - 4 * A_p - 3) * T₂_p ^ 2) =
            (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2
        simp only [map_mul, map_sub, map_pow, map_ofNat, hA, hT₂]
      · rfl
  refine congrArg (fun f ↦ MvPolynomial.eval f (RelationCombining.combinePoly 5)) ?_
  ext idx
  rcases idx with i | j
  · fin_cases i
    · change MvPolynomial.eval v ((B₀_p ^ 2 - 1) * ((2 * w_p) ^ 2 - 1)) =
          (B₀ ^ 2 - 1) * ((2 * MvPolynomial.eval v w_p) ^ 2 - 1)
      simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, hB₀]
    · exact hx_sq
    · change MvPolynomial.eval v ((A_p ^ 2 - 1) * (u_p ^ 2 - 1)) = (A ^ 2 - 1) * (u ^ 2 - 1)
      simp only [map_mul, map_sub, map_pow, map_one, hA, hu]
    · change MvPolynomial.eval v ((bp_p ^ 2 - 1) * tp_p ^ 2 + 1) = (bp ^ 2 - 1) * tp ^ 2 + 1
      simp only [map_add, map_mul, map_sub, map_pow, map_one, hbp, htp]
    · change MvPolynomial.eval v ((8 * ineqCombPoly num_p den_p + 6) * z9_p ^ 2 + 1) =
          (8 * ineqComb num den + 6) * (MvPolynomial.eval v z9_p) ^ 2 + 1
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, hX]
  · fin_cases j
    · change MvPolynomial.eval v (D₁_p * u_p) = D₁ * u
      simp only [map_mul, hD₁, hu]
    · change MvPolynomial.eval v (((2 * w_p) ^ 2 - 1) * u_p +
          ((bp_p ^ 2 - 1) * tp_p ^ 2 - (A_p ^ 2 - 1) * y_p ^ 2) * D₁_p) =
          ((2 * MvPolynomial.eval v w_p) ^ 2 - 1) * u +
          ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hD₁, hu, hbp, htp, hA, hy]
    · rfl

/-- Explicit 10-unknown integer polynomial compressing `∃ x : Fin m → ℕ, P(a, x) = 0`
(for `P` with `1 ≤ P.totalDegree`) into `∃ z : Fin 10 → ℤ, eval (Sum.elim ![a] z) Q = 0 ∧ z 9 ≠ 0`.
Variable assignment:
- `z 0 = U₀`, `z 1 = W₀`, `z 2 = w`, `z 3 = y'`, `z 4 = u'`,
- `z 5 = q`, `z 6 = S'`, `z 7 = T'`, `z 8 = M` (combiner), `z 9 = z₉ ≠ 0`. -/
private noncomputable def sunTenPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
  let d : ℕ := P.totalDegree
  let N_K : ℕ := sunTarget d m
  let aP : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := MvPolynomial.X (Sum.inl 0)
  let z : Fin 10 → MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := fun j ↦ MvPolynomial.X (Sum.inr j)
  let U : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (6 * z 0 + 2) ^ 2
  let halfU : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 2 * (3 * z 0 + 1) ^ 2
  let Q : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := U ^ (d + 3)
  let M_nat : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := MvPolynomial.aeval ![U] (sunMaskPoly P)
  let F : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    MvPolynomial.aeval ![aP, U, z 1] (sunConvPoly P) +
      halfU * U ^ (d + 2) * Q ^ (N_K - 1) + Q ^ (2 * N_K + 2)
  let M_F : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    (Q ^ (2 * N_K + 3) - 1) - (Q - 1) * Q ^ N_K
  let P_shift : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := Q ^ (2 * N_K + 5)
  let P_pow : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := P_shift ^ 2
  let A_comb : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := M_nat + P_shift * M_F
  let B_comb : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := z 1 + P_shift * F
  let N₀ : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    B_comb + P_pow * (A_comb - B_comb) + P_pow ^ 2 * (P_pow - 1 - A_comb)
  let radB : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := MvPolynomial.aeval ![aP] (sunRadixBoundPoly P)
  pellCombinePoly radB (z 1) F U P_shift P_pow N₀
    (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)

private lemma eval_sunTenPoly_eq {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) (z : Fin 10 → ℤ) :
    let d : ℕ := P.totalDegree
    let N_K : ℕ := sunTarget d m
    let U : ℤ := (6 * z 0 + 2) ^ 2
    let halfU : ℤ := 2 * (3 * z 0 + 1) ^ 2
    let Q : ℤ := U ^ (d + 3)
    let M_nat : ℤ := MvPolynomial.eval ![U] (sunMaskPoly P)
    let F : ℤ := MvPolynomial.eval ![a, U, z 1] (sunConvPoly P) +
      halfU * U ^ (d + 2) * Q ^ (N_K - 1) + Q ^ (2 * N_K + 2)
    let M_F : ℤ := (Q ^ (2 * N_K + 3) - 1) - (Q - 1) * Q ^ N_K
    let P_shift : ℤ := Q ^ (2 * N_K + 5)
    let P_pow : ℤ := P_shift ^ 2
    let A_comb : ℤ := M_nat + P_shift * M_F
    let B_comb : ℤ := z 1 + P_shift * F
    let N₀ : ℤ := B_comb + P_pow * (A_comb - B_comb) + P_pow ^ 2 * (P_pow - 1 - A_comb)
    MvPolynomial.eval (Sum.elim ![a] z) (sunTenPoly P) =
      pellCombineEval (MvPolynomial.eval ![a] (sunRadixBoundPoly P)) (z 1) F U P_shift P_pow N₀
        (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) := by
  intro d N_K U halfU Q M_nat F M_F P_shift P_pow A_comb B_comb N₀
  unfold sunTenPoly
  rw [eval_pellCombinePoly]
  set v : Fin 1 ⊕ Fin 10 → ℤ := Sum.elim ![a] z
  have hbind1 : ∀ (q : MvPolynomial (Fin 1) ℤ) (e : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ),
      MvPolynomial.eval v (MvPolynomial.aeval ![e] q) =
        MvPolynomial.eval ![MvPolynomial.eval v e] q := fun q e ↦ by
    rw [eval_bind₁_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f q) ?_
    ext i; fin_cases i; rfl
  have hbind3 : ∀ (q : MvPolynomial (Fin 3) ℤ) (e0 e1 e2 : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ),
      MvPolynomial.eval v (MvPolynomial.aeval ![e0, e1, e2] q) =
        MvPolynomial.eval ![MvPolynomial.eval v e0, MvPolynomial.eval v e1,
          MvPolynomial.eval v e2] q := fun q e0 e1 e2 ↦ by
    rw [eval_bind₁_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f q) ?_
    ext i; fin_cases i <;> rfl
  have hev_a : MvPolynomial.eval v (MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) =
      a := by simp [v]
  have hev_z : ∀ j : Fin 10,
      MvPolynomial.eval v (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) =
        z j := fun _ ↦ by simp [v]
  set U_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (6 * MvPolynomial.X (Sum.inr 0) + 2) ^ 2
  set halfU_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := 2 * (3 * MvPolynomial.X (Sum.inr 0) + 1) ^ 2
  set Q_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := U_p ^ (d + 3)
  set M_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := MvPolynomial.aeval ![U_p] (sunMaskPoly P)
  set F_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X (Sum.inl 0), U_p, MvPolynomial.X (Sum.inr 1)]
      (sunConvPoly P) + halfU_p * U_p ^ (d + 2) * Q_p ^ (N_K - 1) + Q_p ^ (2 * N_K + 2)
  set MF_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := (Q_p ^ (2 * N_K + 3) - 1) - (Q_p - 1) * Q_p ^ N_K
  set Ps_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := Q_p ^ (2 * N_K + 5)
  set Pp_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := Ps_p ^ 2
  set Ac_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := M_p + Ps_p * MF_p
  set Bc_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ := MvPolynomial.X (Sum.inr 1) + Ps_p * F_p
  set N₀_p : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    Bc_p + Pp_p * (Ac_p - Bc_p) + Pp_p ^ 2 * (Pp_p - 1 - Ac_p)
  have hU : MvPolynomial.eval v U_p = U := by
    simp only [U_p, U, map_pow, map_add, map_mul, map_ofNat, hev_z]
  have hhalfU : MvPolynomial.eval v halfU_p = halfU := by
    simp only [halfU_p, halfU, map_pow, map_add, map_mul, map_one, map_ofNat, hev_z]
  have hQ : MvPolynomial.eval v Q_p = Q := by simp only [Q_p, Q, map_pow, hU]
  have hM : MvPolynomial.eval v M_p = M_nat := by simp only [M_p, M_nat, hbind1, hU]
  have hF : MvPolynomial.eval v F_p = F := by
    simp only [F_p, F, map_add, map_mul, map_pow, hbind3, hev_a, hU, hev_z, hhalfU, hQ]
  have hMF : MvPolynomial.eval v MF_p = M_F := by
    simp only [MF_p, M_F, map_sub, map_mul, map_pow, map_one, hQ]
  have hPs : MvPolynomial.eval v Ps_p = P_shift := by simp only [Ps_p, P_shift, map_pow, hQ]
  have hPp : MvPolynomial.eval v Pp_p = P_pow := by simp only [Pp_p, P_pow, map_pow, hPs]
  have hAc : MvPolynomial.eval v Ac_p = A_comb := by
    simp only [Ac_p, A_comb, map_add, map_mul, hM, hPs, hMF]
  have hBc : MvPolynomial.eval v Bc_p = B_comb := by
    simp only [Bc_p, B_comb, map_add, map_mul, hev_z, hPs, hF]
  have hN₀ : MvPolynomial.eval v N₀_p = N₀ := by
    simp only [N₀_p, N₀, map_add, map_sub, map_mul, map_pow, map_one, hBc, hPp, hAc]
  have hR : MvPolynomial.eval v
      (MvPolynomial.aeval ![MvPolynomial.X (Sum.inl 0)] (sunRadixBoundPoly P)) =
      MvPolynomial.eval ![a] (sunRadixBoundPoly P) := by
    rw [hbind1, hev_a]
  change pellCombineEval
      (MvPolynomial.eval v (MvPolynomial.aeval ![MvPolynomial.X (Sum.inl 0)] (sunRadixBoundPoly P)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 1)))
      (MvPolynomial.eval v F_p) (MvPolynomial.eval v U_p)
      (MvPolynomial.eval v Ps_p) (MvPolynomial.eval v Pp_p) (MvPolynomial.eval v N₀_p)
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 2)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 3)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 4)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 5)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 6)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 7)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 8)))
      (MvPolynomial.eval v (MvPolynomial.X (Sum.inr 9))) = _
  rw [hR, hF, hU, hPs, hPp, hN₀]
  simp only [hev_z]

private lemma eval_sunTenPoly_eq_of {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) (z : Fin 10 → ℤ) {U halfU Q M_nat F M_F P_shift P_pow A_comb B_comb N₀ : ℤ}
    (hU : (6 * z 0 + 2) ^ 2 = U)
    (hhalfU : 2 * (3 * z 0 + 1) ^ 2 = halfU)
    (hQ : U ^ (P.totalDegree + 3) = Q)
    (hM : MvPolynomial.eval ![U] (sunMaskPoly P) = M_nat)
    (hF : MvPolynomial.eval ![a, U, z 1] (sunConvPoly P) +
        halfU * U ^ (P.totalDegree + 2) * Q ^ (sunTarget P.totalDegree m - 1) +
        Q ^ (2 * sunTarget P.totalDegree m + 2) = F)
    (hMF : (Q ^ (2 * sunTarget P.totalDegree m + 3) - 1) -
        (Q - 1) * Q ^ sunTarget P.totalDegree m = M_F)
    (hPs : Q ^ (2 * sunTarget P.totalDegree m + 5) = P_shift)
    (hPp : P_shift ^ 2 = P_pow)
    (hAc : M_nat + P_shift * M_F = A_comb)
    (hBc : z 1 + P_shift * F = B_comb)
    (hN₀ : B_comb + P_pow * (A_comb - B_comb) + P_pow ^ 2 * (P_pow - 1 - A_comb) = N₀) :
    MvPolynomial.eval (Sum.elim ![a] z) (sunTenPoly P) =
      pellCombineEval (MvPolynomial.eval ![a] (sunRadixBoundPoly P)) (z 1) F U P_shift P_pow N₀
        (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) := by
  subst hU; subst hhalfU; subst hQ; subst hM; subst hF; subst hMF
  subst hPs; subst hPp; subst hAc; subst hBc; subst hN₀
  exact eval_sunTenPoly_eq P a z

private lemma sq_sub_one_eq (x : ℤ) : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring

private lemma pellCombineEval_ratios_012 {R W₀ F U Ps Pp N₀ w y' u' q S' T' M z9 : ℤ}
    (hzero : pellCombineEval R W₀ F U Ps Pp N₀ w y' u' q S' T' M z9 = 0)
    (hz9_ne : z9 ≠ 0) :
    R ^ 2 < U ^ 2 ∧ (8 * W₀) ^ 2 < Ps ^ 2 ∧ (8 * F) ^ 2 < Ps ^ 2 := by
  unfold pellCombineEval at hzero
  set N : ℤ := 4 * N₀
  set B₀ : ℤ := 2 * N + 8
  set D₁ : ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
  set A : ℤ := 2 * Pp * D₁ * (2 * w) ^ 2
  set y : ℤ := 2 * y' + 1
  set x_sq : ℤ := (A ^ 2 - 1) * y ^ 2 + 1
  set D₂ : ℤ := y ^ 4 * (A ^ 2 - 1)
  set u : ℤ := 1 + 4 * D₁ * D₂ * u'
  set tp : ℤ := (N + 1) + 4 * y * q
  set bp : ℤ := A + u ^ 2 * (4 * A * y ^ 2 - A + 1)
  set S : ℤ := Pp + 2 * Pp * S'
  set T₂ : ℤ := U * T'
  set num : Fin 8 → ℤ :=
    ![R, 8 * W₀, 8 * F, 2 * N + 3,
      residualS A x_sq S, residualT A x_sq T₂, 16 * A ^ 2 * x_sq, 1]
  set den : Fin 8 → ℤ :=
    ![U, Ps, Ps, y, 4 * A * S ^ 3, 4 * A ^ 2 * T₂ ^ 3,
      (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2, u']
  set X_ineq : ℤ := ineqComb num den
  set B : Fin 5 → ℤ :=
    ![(B₀ ^ 2 - 1) * ((2 * w) ^ 2 - 1), x_sq, (A ^ 2 - 1) * (u ^ 2 - 1),
      (bp ^ 2 - 1) * tp ^ 2 + 1, (8 * X_ineq + 6) * z9 ^ 2 + 1]
  have hD₁_ne : D₁ ≠ 0 := by
    have h1 : B₀ - 1 ≠ 0 := by dsimp only [B₀]; omega
    have h2 : B₀ + 1 ≠ 0 := by dsimp only [B₀]; omega
    have h3 : B₀ ^ 2 - 1 = (B₀ - 1) * (B₀ + 1) := sq_sub_one_eq B₀
    simp only [D₁, h3]
    exact mul_ne_zero (pow_ne_zero 2 h1) (mul_ne_zero h1 h2)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hdiv : 1 + 4 * (D₁ * D₂ * u') = 0 := by simp only [u] at h0; linarith only [h0]
    omega
  have hS_div_ne : D₁ * u ≠ 0 := mul_ne_zero hD₁_ne hu_ne
  obtain ⟨hB_sq, -⟩ :=
    (RelationCombining.exists_eval_combinePoly_eq_zero_iff B hS_div_ne).mp ⟨M, hzero⟩
  have hX_nn : 0 ≤ X_ineq :=
    (nonneg_iff_exists_nonzero_isSquare_eight_mul_add_six X_ineq).mpr ⟨z9, hz9_ne, hB_sq 4⟩
  have hratios := ratios_of_ineqComb_nonneg hX_nn
  exact ⟨(hratios 0).2, (hratios 1).2, (hratios 2).2⟩

private lemma sunTenPoly_forward_witness {s L U_nat P_shift_nat P_pow_nat W₀_nat N₀_nat : ℕ}
    {R F_int : ℤ} (hU_pow : U_nat = 2 ^ s) (hR2 : 2 ≤ R) (hU_gt_4R : 4 * R < (U_nat : ℤ))
    (h32_W0 : 32 * W₀_nat < P_shift_nat) (hF_nn : 0 ≤ F_int)
    (h32_F : 32 * F_int < (P_shift_nat : ℤ)) (hPs_pos : 1 ≤ P_shift_nat)
    (hP_pow_ge1 : 1 ≤ P_pow_nat) (hP_pow_pow : P_pow_nat = 2 ^ L)
    (hU_dvd_Ppow : U_nat ∣ P_pow_nat) (hN₀_gt16 : 16 < N₀_nat)
    (hP_le_N₀ : P_pow_nat ≤ N₀_nat) (hbw_N0 : bitWeight N₀_nat = L) :
    ∃ w y' u' q S' T' M z9 : ℤ,
      z9 ≠ 0 ∧
      pellCombineEval R (W₀_nat : ℤ) F_int (U_nat : ℤ) (P_shift_nat : ℤ)
        (P_pow_nat : ℤ) (N₀_nat : ℤ) w y' u' q S' T' M z9 = 0 := by
  set N_nat : ℕ := 4 * N₀_nat
  have hN4 : 4 ≤ N_nat := by omega
  have hNeven : Even N_nat := ⟨2 * N₀_nat, by omega⟩
  have hN_cast : (N_nat : ℤ) = 4 * (N₀_nat : ℤ) := by simp [N_nat]
  obtain ⟨w_val, hw_ne, hB0_sq, hD1_dvd_w⟩ := large_base_A_forward hN4
  set B₀_int : ℤ := 2 * (4 * (N₀_nat : ℤ)) + 8
  set D₁_int : ℤ := (B₀_int - 1) ^ 2 * (B₀_int ^ 2 - 1)
  set A_int : ℤ := 2 * (P_pow_nat : ℤ) * D₁_int * (2 * w_val) ^ 2
  have hB0_eq : B₀_int = 2 * (N_nat : ℤ) + 8 := by rw [hN_cast]
  obtain ⟨-, hA_pos, hA_big⟩ := large_base_A_backward hN4 hP_pow_ge1 hB0_sq hD1_dvd_w
  rw [← hB0_eq] at hA_pos hA_big
  set A_nat : ℕ := A_int.toNat
  have hA_cast : (A_nat : ℤ) = A_int := Int.toNat_of_nonneg (le_of_lt hA_pos)
  have hA100 : 100 ≤ A_nat := by
    have h4 : 1 ≤ 4 ^ (N_nat + 2) := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hA_big, h4]
  have hA1 : 1 < A_nat := by omega
  have hD1_ge4 : 4 ≤ D₁_int := by
    have hB0_ge : (16 : ℤ) ≤ B₀_int := by dsimp only [B₀_int]; omega
    have h1 : (15 : ℤ) ≤ B₀_int - 1 := by omega
    have h2 : (15 : ℤ) ^ 2 ≤ (B₀_int - 1) ^ 2 := by nlinarith only [h1]
    have h3 : (255 : ℤ) ≤ B₀_int ^ 2 - 1 := by nlinarith only [hB0_ge]
    dsimp only [D₁_int]
    nlinarith only [h2, h3]
  have hD1_dvd_A : D₁_int ∣ (A_nat : ℤ) := by
    rw [hA_cast]; exact ⟨2 * (P_pow_nat : ℤ) * (2 * w_val) ^ 2, by simp only [A_int]; ring⟩
  obtain ⟨y'_val, u'_val, q_val, hy_eq, hu'_ne, hR3, hR7, hB1_sq, hB2_sq, hB3_sq, hu_dvd⟩ :=
    pell_index_pinning_forward hA1 hA100 hN4 hNeven hD1_ge4 hD1_dvd_A
  have hP_dvd_A : P_pow_nat ∣ A_nat := Int.ofNat_dvd.mp (by
    rw [hA_cast]; exact ⟨2 * D₁_int * (2 * w_val) ^ 2, by simp only [A_int]; ring⟩)
  have h2L1_dvd_2A : 2 ^ (L + 1) ∣ 2 * A_nat := by
    rw [pow_succ', ← hP_pow_pow]; exact mul_dvd_mul_left 2 hP_dvd_A
  have hS0_mod : (targetS hA1 (4 * N₀_nat) : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] :=
    (targetS_modEq_iff_bitWeight hA1 h2L1_dvd_2A).mpr hbw_N0
  have hS0_dvd : 2 * (P_pow_nat : ℤ) ∣ (targetS hA1 N_nat : ℤ) - (P_pow_nat : ℤ) := by
    have h := Int.modEq_iff_dvd.mp hS0_mod
    have h1 : (2 ^ L : ℤ) = (P_pow_nat : ℤ) := by exact_mod_cast hP_pow_pow.symm
    have h2 : (2 ^ (L + 1) : ℤ) = 2 * (P_pow_nat : ℤ) := by rw [pow_succ', h1]
    rw [h1, h2] at h
    rcases h with ⟨c, hc⟩
    exact ⟨-c, by linarith only [hc]⟩
  rcases hS0_dvd with ⟨S'_val, hS'_val⟩
  have hS_eq : (P_pow_nat : ℤ) + 2 * (P_pow_nat : ℤ) * S'_val = (targetS hA1 N_nat : ℤ) := by
    linarith only [hS'_val]
  have hU_dvd_T0 : (U_nat : ℤ) ∣ (targetT hA1 N_nat : ℤ) := by
    have hU_dvd_2A : U_nat ∣ 2 * A_nat :=
      dvd_trans (dvd_trans hU_dvd_Ppow hP_dvd_A) (dvd_mul_left _ _)
    have hU_dvd_2A_z : (U_nat : ℤ) ∣ ((2 * A_nat : ℕ) : ℤ) := Int.ofNat_dvd.mpr hU_dvd_2A
    have hmod := (targetT_modEq hA1 (2 * N₀_nat)).of_dvd hU_dvd_2A_z
    have h4 : 2 * (2 * N₀_nat) = N_nat := by omega
    rw [h4] at hmod
    have hs_le_N : s ≤ N_nat := by
      have h1 : s < 2 ^ s := Nat.lt_two_pow_self
      have h2 : U_nat ≤ P_pow_nat := Nat.le_of_dvd (by omega) hU_dvd_Ppow
      omega
    have hU_dvd_2N : (U_nat : ℤ) ∣ (3 * 2 ^ N_nat : ℤ) := by
      have h1 : U_nat ∣ 2 ^ N_nat := by rw [hU_pow]; exact Nat.pow_dvd_pow 2 hs_le_N
      exact dvd_mul_of_dvd_right (by exact_mod_cast h1) 3
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hU_dvd_2N))
  rcases hU_dvd_T0 with ⟨T'_val, hT'_val⟩
  have hT_eq : (U_nat : ℤ) * T'_val = (targetT hA1 N_nat : ℤ) := hT'_val.symm
  obtain ⟨hS0_pos, hR4, -⟩ := targetS_residual_spec hA1 hN4 hA_big
  obtain ⟨hT0_pos, hR5, hR6, -⟩ := targetT_residual_spec hA1 hN4 hA_big
  have hx_sq_eq : ((A_nat : ℤ) ^ 2 - 1) * (2 * y'_val + 1) ^ 2 + 1 =
      (Pell.xn hA1 (N_nat + 1) : ℤ) ^ 2 := by
    rw [hy_eq]
    linarith only [pell_eqz_sq hA1 (N_nat + 1)]
  set y_val : ℤ := 2 * y'_val + 1
  set D₂_val : ℤ := y_val ^ 4 * (A_int ^ 2 - 1)
  set u_val : ℤ := 1 + 4 * D₁_int * D₂_val * u'_val
  set tp_val : ℤ := (4 * (N₀_nat : ℤ) + 1) + 4 * y_val * q_val
  set bp_val : ℤ := A_int + u_val ^ 2 * (4 * A_int * y_val ^ 2 - A_int + 1)
  set x_sq_val : ℤ := (A_int ^ 2 - 1) * y_val ^ 2 + 1
  set S_val : ℤ := (P_pow_nat : ℤ) + 2 * (P_pow_nat : ℤ) * S'_val
  set T2_val : ℤ := (U_nat : ℤ) * T'_val
  set num_val : Fin 8 → ℤ :=
    ![R, 8 * (W₀_nat : ℤ), 8 * F_int, 2 * (4 * (N₀_nat : ℤ)) + 3,
      residualS A_int x_sq_val S_val, residualT A_int x_sq_val T2_val,
      16 * A_int ^ 2 * x_sq_val, 1]
  set den_val : Fin 8 → ℤ :=
    ![(U_nat : ℤ), (P_shift_nat : ℤ), (P_shift_nat : ℤ), y_val,
      4 * A_int * S_val ^ 3, 4 * A_int ^ 2 * T2_val ^ 3,
      (8 * A_int ^ 2 - 4 * A_int - 3) * T2_val ^ 2, u'_val]
  have hX_nn : 0 ≤ ineqComb num_val den_val := by
    refine ineqComb_nonneg_of_ratios fun j ↦ ?_
    fin_cases j
    · change (U_nat : ℤ) ≠ 0 ∧ 16 * R ^ 2 < (U_nat : ℤ) ^ 2
      exact ⟨by omega, by nlinarith only [hU_gt_4R, hR2]⟩
    · change (P_shift_nat : ℤ) ≠ 0 ∧ 16 * (8 * (W₀_nat : ℤ)) ^ 2 < (P_shift_nat : ℤ) ^ 2
      have h1 : 32 * (W₀_nat : ℤ) < (P_shift_nat : ℤ) := by exact_mod_cast h32_W0
      exact ⟨by omega, by nlinarith only [h1, Nat.cast_nonneg (α := ℤ) W₀_nat]⟩
    · change (P_shift_nat : ℤ) ≠ 0 ∧ 16 * (8 * F_int) ^ 2 < (P_shift_nat : ℤ) ^ 2
      exact ⟨by omega, by nlinarith only [h32_F, hF_nn]⟩
    · change y_val ≠ 0 ∧ 16 * (2 * (4 * (N₀_nat : ℤ)) + 3) ^ 2 < y_val ^ 2
      refine ⟨by rw [hy_eq]; have := Pell.yn_ge_n (a1 := hA1) (N_nat + 1); omega, ?_⟩
      rw [← hN_cast]; exact hR3
    · change 4 * A_int * S_val ^ 3 ≠ 0 ∧
          16 * (residualS A_int x_sq_val S_val) ^ 2 < (4 * A_int * S_val ^ 3) ^ 2
      refine ⟨by rw [← hA_cast, hS_eq]; positivity, ?_⟩
      simpa only [x_sq_val, y_val, ← hA_cast, hx_sq_eq, S_val, hS_eq] using hR4
    · change 4 * A_int ^ 2 * T2_val ^ 3 ≠ 0 ∧
          16 * (residualT A_int x_sq_val T2_val) ^ 2 < (4 * A_int ^ 2 * T2_val ^ 3) ^ 2
      refine ⟨by rw [← hA_cast, hT_eq]; positivity, ?_⟩
      simpa only [x_sq_val, y_val, ← hA_cast, hx_sq_eq, T2_val, hT_eq] using hR5
    · change (8 * A_int ^ 2 - 4 * A_int - 3) * T2_val ^ 2 ≠ 0 ∧
          16 * (16 * A_int ^ 2 * x_sq_val) ^ 2 <
            ((8 * A_int ^ 2 - 4 * A_int - 3) * T2_val ^ 2) ^ 2
      refine ⟨?_, ?_⟩
      · have hA_z : (100 : ℤ) ≤ A_int := by rw [← hA_cast]; exact_mod_cast hA100
        have hcoeff : 0 < 8 * A_int ^ 2 - 4 * A_int - 3 := by nlinarith only [hA_z]
        have hT2_pos : 0 < T2_val ^ 2 := by rw [hT_eq]; positivity
        exact ne_of_gt (mul_pos hcoeff hT2_pos)
      · simpa only [x_sq_val, y_val, ← hA_cast, hx_sq_eq, T2_val, hT_eq] using hR6
    · exact ⟨hu'_ne, hR7⟩
  obtain ⟨z9_val, hz9_ne, hB4_sq⟩ :=
    (nonneg_iff_exists_nonzero_isSquare_eight_mul_add_six (ineqComb num_val den_val)).mp hX_nn
  have hS_div_ne : D₁_int * u_val ≠ 0 := by
    have hu_ne0 : u_val ≠ 0 := by
      intro h0
      have hdiv : 1 + 4 * (D₁_int * D₂_val * u'_val) = 0 := by
        simp only [u_val] at h0; linarith only [h0]
      omega
    exact mul_ne_zero (by omega) hu_ne0
  have htp_eq : tp_val = ((N_nat + 1 : ℕ) : ℤ) + 4 * y_val * q_val := by
    simp only [tp_val, Nat.cast_add, Nat.cast_one, hN_cast]
  have hT_div_dvd : D₁_int * u_val ∣
      ((2 * w_val) ^ 2 - 1) * u_val +
      ((bp_val ^ 2 - 1) * tp_val ^ 2 - (A_int ^ 2 - 1) * y_val ^ 2) * D₁_int := by
    have hd1 : D₁_int * u_val ∣ ((2 * w_val) ^ 2 - 1) * u_val := by
      rw [← hB0_eq] at hD1_dvd_w
      exact mul_dvd_mul_right hD1_dvd_w u_val
    have hu_dvd' : u_val ∣ (bp_val ^ 2 - 1) * tp_val ^ 2 - (A_int ^ 2 - 1) * y_val ^ 2 := by
      rw [htp_eq]
      simpa only [u_val, D₂_val, y_val, bp_val, ← hA_cast] using hu_dvd
    have hd2 : D₁_int * u_val ∣
        ((bp_val ^ 2 - 1) * tp_val ^ 2 - (A_int ^ 2 - 1) * y_val ^ 2) * D₁_int := by
      rw [mul_comm D₁_int u_val]; exact mul_dvd_mul_right hu_dvd' D₁_int
    exact dvd_add hd1 hd2
  set B_val : Fin 5 → ℤ :=
    ![(B₀_int ^ 2 - 1) * ((2 * w_val) ^ 2 - 1),
      x_sq_val,
      (A_int ^ 2 - 1) * (u_val ^ 2 - 1),
      (bp_val ^ 2 - 1) * tp_val ^ 2 + 1,
      (8 * ineqComb num_val den_val + 6) * z9_val ^ 2 + 1]
  have hB_all : ∀ i : Fin 5, IsSquare (B_val i) := fun i ↦ by
    fin_cases i
    · change IsSquare ((B₀_int ^ 2 - 1) * ((2 * w_val) ^ 2 - 1))
      rw [← hB0_eq] at hB0_sq; exact hB0_sq
    · change IsSquare x_sq_val
      simpa only [x_sq_val, y_val, ← hA_cast] using hB1_sq
    · change IsSquare ((A_int ^ 2 - 1) * (u_val ^ 2 - 1))
      simpa only [u_val, D₂_val, y_val, ← hA_cast] using hB2_sq
    · change IsSquare ((bp_val ^ 2 - 1) * tp_val ^ 2 + 1)
      rw [htp_eq]
      simpa only [bp_val, u_val, D₂_val, y_val, ← hA_cast] using hB3_sq
    · exact hB4_sq
  obtain ⟨M_val, hM_val⟩ :=
    (RelationCombining.exists_eval_combinePoly_eq_zero_iff B_val hS_div_ne).mpr
      ⟨hB_all, hT_div_dvd⟩
  exact ⟨w_val, y'_val, u'_val, q_val, S'_val, T'_val, M_val, z9_val, hz9_ne, hM_val⟩

private lemma sunTenPoly_forward {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (hd : 1 ≤ P.totalDegree) (a : ℕ)
    (hroot : ∃ x : Fin m → ℕ,
      MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) :
    ∃ z : Fin 10 → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (sunTenPoly P) = 0 ∧ z 9 ≠ 0 := by
  set d : ℕ := P.totalDegree
  set N_K : ℕ := sunTarget d m
  have hNK1 : 1 ≤ N_K := sunTarget_pos d m
  rcases hroot with ⟨x, hx⟩
  set R : ℤ := MvPolynomial.eval ![(a : ℤ)] (sunRadixBoundPoly P)
  have hR2 : 2 ≤ R := two_le_eval_sunRadixBoundPoly P (a : ℤ)
  set xmax : ℕ := Finset.univ.sup x
  have hx_le_max : ∀ j : Fin m, x j ≤ xmax := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  set k : ℕ := (4 * R).toNat + xmax + 1
  obtain ⟨U₀_nat, hU₀_nat⟩ := exists_six_mul_add_two_eq_two_pow k
  set s : ℕ := 4 * k + 2
  have hs2 : 2 ≤ s := by omega
  set U_nat : ℕ := 2 ^ s
  have hU_eq_sq : (6 * (U₀_nat : ℤ) + 2) ^ 2 = (U_nat : ℤ) := by
    have h1 : (6 * U₀_nat + 2) ^ 2 = U_nat := by
      rw [hU₀_nat, ← pow_mul, show (2 * k + 1) * 2 = s by omega]
    exact_mod_cast h1
  have hU_ge4 : 4 ≤ U_nat :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs2)
  have hU_gt_4R : 4 * R < (U_nat : ℤ) := by
    have hk_lt : k < 2 ^ s := lt_trans (by omega : k < s) Nat.lt_two_pow_self
    have h1 : ((4 * R).toNat : ℤ) < (U_nat : ℤ) := by
      exact_mod_cast (by omega : (4 * R).toNat < U_nat)
    rwa [Int.toNat_of_nonneg (by omega)] at h1
  have hU_bound : R ≤ (2 ^ s : ℤ) := by
    have : (U_nat : ℤ) = (2 ^ s : ℤ) := by simp [U_nat]
    linarith only [hU_gt_4R, hR2, this]
  have hx_lt_U : ∀ j : Fin m, x j < 2 ^ s := fun j ↦ by
    have hk_lt : k < 2 ^ s := lt_trans (by omega : k < s) Nat.lt_two_pow_self
    have := hx_le_max j; omega
  set Q_nat : ℕ := U_nat ^ (d + 3)
  have hQ_ge256 : 256 ≤ Q_nat := by
    calc 256 = 4 ^ 4 := by norm_num
      _ ≤ U_nat ^ 4 := Nat.pow_le_pow_left hU_ge4 4
      _ ≤ U_nat ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  set W₀_nat : ℕ := ∑ j : Fin m, x j * Q_nat ^ kroneckerWeight d j
  have hW0_odd : Odd ((sunRadixMask d m U_nat).choose W₀_nat) := by
    rw [sunRadixMask_two_pow_eq hd]
    exact (odd_choose_radixMask_iff hd).mpr ⟨x, hx_lt_U, rfl⟩
  have hW0_lt_QNK : W₀_nat < Q_nat ^ N_K := by
    have he_lt : ∀ j : Fin m, kroneckerWeight d j < N_K :=
      fun j ↦ kroneckerWeight_lt_sunTarget hd j
    have hx_lt_Q : ∀ j : Fin m, x j < Q_nat := fun j ↦ lt_of_lt_of_le (hx_lt_U j)
      (le_trans (le_of_eq (pow_one U_nat).symm) (Nat.pow_le_pow_right (by omega) (by omega)))
    exact sparseSum_lt_pow (by omega) (kroneckerWeight d) (strictMono_kroneckerWeight hd)
      he_lt hx_lt_Q
  set M_nat : ℕ := sunRadixMask d m U_nat
  have hM_lt_QNK : M_nat < Q_nat ^ N_K := sunRadixMask_lt_pow hd hU_ge4
  have hM_eval : MvPolynomial.eval ![(U_nat : ℤ)] (sunMaskPoly P) = (M_nat : ℤ) :=
    eval_sunMaskPoly P (by omega)
  have hconv_eval : MvPolynomial.eval ![(a : ℤ), (U_nat : ℤ), (W₀_nat : ℤ)] (sunConvPoly P) =
      (sunConvSeries P (a : ℤ) (fun j ↦ (x j : ℤ))).eval (Q_nat : ℤ) := by
    have hW0_z : (W₀_nat : ℤ) =
        ∑ j : Fin m, (x j : ℤ) * ((U_nat : ℤ) ^ (d + 3)) ^ kroneckerWeight d j := by
      simp [W₀_nat, Q_nat]
    rw [hW0_z, eval_sunConvPoly_packed]
    simp [Q_nat, d]
  have hhalf_eq : 2 * (3 * (U₀_nat : ℤ) + 1) ^ 2 * (U_nat : ℤ) ^ (d + 2) *
      (Q_nat : ℤ) ^ (N_K - 1) = ((Q_nat ^ N_K / 2 : ℕ) : ℤ) := by
    have h2half : 2 * (2 * (3 * (U₀_nat : ℤ) + 1) ^ 2) = (U_nat : ℤ) := by
      rw [← hU_eq_sq]; ring
    have hQ_even : 2 ∣ Q_nat ^ N_K := by
      have h2U : 2 ∣ U_nat := dvd_pow_self 2 (by omega)
      exact dvd_pow (dvd_pow h2U (by omega)) (by omega)
    have h2div : 2 * ((Q_nat ^ N_K / 2 : ℕ) : ℤ) = (Q_nat : ℤ) ^ N_K := by
      exact_mod_cast Nat.mul_div_cancel' hQ_even
    have h2lhs : 2 * (2 * (3 * (U₀_nat : ℤ) + 1) ^ 2 * (U_nat : ℤ) ^ (d + 2) *
        (Q_nat : ℤ) ^ (N_K - 1)) = (Q_nat : ℤ) ^ N_K := by
      calc 2 * (2 * (3 * (U₀_nat : ℤ) + 1) ^ 2 * (U_nat : ℤ) ^ (d + 2) *
            (Q_nat : ℤ) ^ (N_K - 1))
          = (2 * (2 * (3 * (U₀_nat : ℤ) + 1) ^ 2)) * (U_nat : ℤ) ^ (d + 2) *
            (Q_nat : ℤ) ^ (N_K - 1) := by ring
        _ = (U_nat : ℤ) * (U_nat : ℤ) ^ (d + 2) * (Q_nat : ℤ) ^ (N_K - 1) := by rw [h2half]
        _ = (U_nat : ℤ) ^ (d + 3) * (Q_nat : ℤ) ^ (N_K - 1) := by rw [← pow_succ']
        _ = (Q_nat : ℤ) ^ N_K := by
            rw [show (U_nat : ℤ) ^ (d + 3) = (Q_nat : ℤ) by simp [Q_nat], ← pow_succ']
            congr 1; omega
    linarith only [h2lhs, h2div]
  obtain ⟨hF_nn, hF_lt, hF_odd_iff⟩ :=
    odd_choose_zeroDigitMask_convSeries_iff P (a : ℤ) hs2 hU_bound x hx_lt_U
  set F_int : ℤ := (sunConvSeries P (a : ℤ) (fun j ↦ (x j : ℤ))).eval (Q_nat : ℤ) +
    ((Q_nat ^ N_K / 2 : ℕ) : ℤ) + (Q_nat : ℤ) ^ (2 * N_K + 2)
  have hF_odd : Odd ((zeroDigitMask Q_nat N_K).choose F_int.toNat) := hF_odd_iff.mpr hx
  set P_shift_nat : ℕ := Q_nat ^ (2 * N_K + 5)
  set P_pow_nat : ℕ := P_shift_nat ^ 2
  set K : ℕ := s * (d + 3) * (2 * N_K + 5)
  set L : ℕ := 2 * K
  have hP_shift_pow : P_shift_nat = 2 ^ K := by
    simp only [P_shift_nat, Q_nat, U_nat, K, ← pow_mul]; rw [mul_assoc]
  have hP_pow_pow : P_pow_nat = 2 ^ L := by
    rw [show P_pow_nat = P_shift_nat ^ 2 by rfl, hP_shift_pow, ← pow_mul, show K * 2 = L by omega]
  have hL4 : 4 ≤ L := by
    have hK_ge2 : 2 ≤ K := by
      have h1 : 1 ≤ (d + 3) * (2 * N_K + 5) := Nat.mul_pos (by omega) (by omega)
      dsimp only [K]; nlinarith only [hs2, h1]
    dsimp only [L]; omega
  set M_F_nat : ℕ := zeroDigitMask Q_nat N_K
  have hMF_cast : (M_F_nat : ℤ) =
      ((Q_nat : ℤ) ^ (2 * N_K + 3) - 1) - ((Q_nat : ℤ) - 1) * (Q_nat : ℤ) ^ N_K :=
    zeroDigitMask_cast_int (by omega)
  have hMF_lt : M_F_nat < Q_nat ^ (2 * N_K + 3) := zeroDigitMask_lt (by omega)
  have hQ2_ge : 65536 ≤ Q_nat ^ 2 := by nlinarith only [hQ_ge256]
  have hP_shift_eq : P_shift_nat = Q_nat ^ 2 * Q_nat ^ (2 * N_K + 3) := by
    simp only [P_shift_nat, ← pow_add]; congr 1; ring
  have h32_W0 : 32 * W₀_nat < P_shift_nat := by
    have h1 : Q_nat ^ N_K ≤ Q_nat ^ (2 * N_K + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith only [hW0_lt_QNK, h1, hP_shift_eq, hQ2_ge]
  have h32_F : 32 * F_int < (P_shift_nat : ℤ) := by
    have h1 : (P_shift_nat : ℤ) = (Q_nat : ℤ) ^ 2 * (Q_nat : ℤ) ^ (2 * N_K + 3) := by
      exact_mod_cast hP_shift_eq
    have h2 : (65536 : ℤ) ≤ (Q_nat : ℤ) ^ 2 := by exact_mod_cast hQ2_ge
    have h3 : (1 : ℤ) ≤ (Q_nat : ℤ) ^ (2 * N_K + 3) := one_le_pow₀ (by omega)
    nlinarith only [hF_lt, h1, h2, h3]
  set A_comb_nat : ℕ := M_nat + P_shift_nat * M_F_nat
  set B_comb_nat : ℕ := W₀_nat + P_shift_nat * F_int.toNat
  have hPs_pos : 1 ≤ P_shift_nat := Nat.one_le_pow _ _ (by omega)
  have hP_pow_ge1 : 1 ≤ P_pow_nat := Nat.one_le_pow _ _ (by omega)
  have hA_comb_lt : 2 * A_comb_nat < 2 ^ L := by
    rw [← hP_pow_pow]
    have hM_lt_Ps : M_nat < P_shift_nat := by
      have h1 : Q_nat ^ N_K ≤ Q_nat ^ (2 * N_K + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith only [hM_lt_QNK, h1, hP_shift_eq, hQ2_ge]
    have hMF_lt_Ps : 4 * M_F_nat < P_shift_nat := by
      nlinarith only [hMF_lt, hP_shift_eq, hQ2_ge]
    have hPs_ge4 : 4 ≤ P_shift_nat := by
      have h1 : 1 ≤ Q_nat ^ (2 * N_K + 3) := Nat.one_le_pow _ _ (by omega)
      nlinarith only [hP_shift_eq, hQ2_ge, h1]
    dsimp only [P_pow_nat, A_comb_nat]
    nlinarith only [hM_lt_Ps, hMF_lt_Ps, hPs_ge4]
  have hB_comb_lt : 2 * |(B_comb_nat : ℤ)| < (2 ^ L : ℤ) := by
    have hF_nat_lt : 32 * F_int.toNat < P_shift_nat := by
      have : (32 * F_int.toNat : ℤ) < (P_shift_nat : ℤ) := by
        rw [Int.toNat_of_nonneg hF_nn]; exact h32_F
      exact_mod_cast this
    have hnat : 2 * B_comb_nat < 2 ^ L := by
      rw [← hP_pow_pow]; dsimp only [P_pow_nat, B_comb_nat]
      nlinarith only [h32_W0, hF_nat_lt, hPs_pos]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat
  have h3blk := signSafe_threeBlock_bitWeight_iff (L := L) (A := A_comb_nat)
    (B := (B_comb_nat : ℤ)) hL4 hA_comb_lt hB_comb_lt
  have hP_pow_z : (P_pow_nat : ℤ) = (2 ^ L : ℤ) := by exact_mod_cast hP_pow_pow
  set N₀_int : ℤ := (B_comb_nat : ℤ) + (P_pow_nat : ℤ) * ((A_comb_nat : ℤ) - (B_comb_nat : ℤ)) +
    (P_pow_nat : ℤ) ^ 2 * ((P_pow_nat : ℤ) - 1 - (A_comb_nat : ℤ))
  have hN₀_eq_3blk : (B_comb_nat : ℤ) + (2 ^ L : ℤ) * ((A_comb_nat : ℤ) - (B_comb_nat : ℤ)) +
      (2 ^ L : ℤ) ^ 2 * ((2 ^ L : ℤ) - 1 - (A_comb_nat : ℤ)) = N₀_int := by
    simp only [N₀_int, hP_pow_z]
  have hN₀_gt16 : 16 < N₀_int := by rw [← hN₀_eq_3blk]; exact h3blk.1
  set N₀_nat : ℕ := N₀_int.toNat
  have hN₀_cast : (N₀_nat : ℤ) = N₀_int := Int.toNat_of_nonneg (by omega)
  have hN₀_nat_gt16 : 16 < N₀_nat := by omega
  have hbw_N0 : bitWeight N₀_nat = L := by
    have hiff : bitWeight N₀_nat = L ↔
        0 ≤ (B_comb_nat : ℤ) ∧ (B_comb_nat : ℤ).toNat ≤ A_comb_nat ∧
        Odd (A_comb_nat.choose (B_comb_nat : ℤ).toNat) := by
      have h2 := h3blk.2
      rwa [hN₀_eq_3blk] at h2
    rw [hiff]
    have hM_lt_Ps : M_nat < 2 ^ K := by
      rw [← hP_shift_pow]
      have h1 : Q_nat ^ N_K ≤ Q_nat ^ (2 * N_K + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith only [hM_lt_QNK, h1, hP_shift_eq, hQ2_ge]
    have hW0_lt_Ps : W₀_nat < 2 ^ K := by rw [← hP_shift_pow]; omega
    have hcomb_odd : Odd (A_comb_nat.choose B_comb_nat) := by
      have hA_eq : A_comb_nat = M_nat + 2 ^ K * M_F_nat := by rw [← hP_shift_pow]
      have hB_eq : B_comb_nat = W₀_nat + 2 ^ K * F_int.toNat := by rw [← hP_shift_pow]
      rw [hA_eq, hB_eq]
      exact (odd_choose_twoBlock_iff hM_lt_Ps hW0_lt_Ps).mpr ⟨hW0_odd, hF_odd⟩
    refine ⟨Nat.cast_nonneg _, ?_, by simpa using hcomb_odd⟩
    simpa using odd_choose_le hcomb_odd
  have hU_dvd_Ppow : U_nat ∣ P_pow_nat := by
    have h1 : U_nat ∣ Q_nat := dvd_pow_self U_nat (by omega)
    have h2 : Q_nat ∣ P_shift_nat := dvd_pow_self Q_nat (by omega)
    exact dvd_trans (dvd_trans h1 h2) (dvd_pow_self P_shift_nat (by decide))
  have hP_le_N₀ : P_pow_nat ≤ N₀_nat := by
    have hP_z : (16 : ℤ) ≤ (P_pow_nat : ℤ) := by
      rw [hP_pow_z]
      exact_mod_cast (le_trans (by norm_num : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) hL4))
    have hB_z : 2 * (B_comb_nat : ℤ) < (P_pow_nat : ℤ) := by
      have h := hB_comb_lt; rw [abs_of_nonneg (Nat.cast_nonneg _), ← hP_pow_z] at h; exact h
    have hA_z : 2 * (A_comb_nat : ℤ) < (P_pow_nat : ℤ) := by
      rw [← hP_pow_pow] at hA_comb_lt; exact_mod_cast hA_comb_lt
    have h7 : (7 : ℤ) ≤ (P_pow_nat : ℤ) - 1 - (A_comb_nat : ℤ) := by omega
    have hN0_big : (P_pow_nat : ℤ) ≤ N₀_int := by
      dsimp only [N₀_int]; nlinarith only [hP_z, hB_z, hA_z, h7]
    omega
  obtain ⟨w_val, y'_val, u'_val, q_val, S'_val, T'_val, M_val, z9_val, hz9_ne, hM_val⟩ :=
    sunTenPoly_forward_witness (s := s) (L := L) (U_nat := U_nat) (P_shift_nat := P_shift_nat)
      (P_pow_nat := P_pow_nat) (W₀_nat := W₀_nat) (N₀_nat := N₀_nat) (R := R) (F_int := F_int)
      rfl hR2 hU_gt_4R h32_W0 hF_nn h32_F hPs_pos hP_pow_ge1 hP_pow_pow hU_dvd_Ppow
      hN₀_nat_gt16 hP_le_N₀ hbw_N0
  set z_sol : Fin 10 → ℤ :=
    ![(U₀_nat : ℤ), (W₀_nat : ℤ), w_val, y'_val, u'_val, q_val, S'_val, T'_val, M_val, z9_val]
  refine ⟨z_sol, ?_, hz9_ne⟩
  have hF_eval_eq : MvPolynomial.eval ![(a : ℤ), (U_nat : ℤ), (W₀_nat : ℤ)] (sunConvPoly P) +
      2 * (3 * (U₀_nat : ℤ) + 1) ^ 2 * (U_nat : ℤ) ^ (d + 2) * (Q_nat : ℤ) ^ (N_K - 1) +
      (Q_nat : ℤ) ^ (2 * N_K + 2) = F_int := by
    rw [hconv_eval, hhalf_eq]
  have hB_comb_eq : (W₀_nat : ℤ) + (P_shift_nat : ℤ) * F_int = (B_comb_nat : ℤ) := by
    simp only [B_comb_nat, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hF_nn]
  have hA_comb_eq : (M_nat : ℤ) + (P_shift_nat : ℤ) * (M_F_nat : ℤ) = (A_comb_nat : ℤ) := by
    simp [A_comb_nat]
  have hQ_cast : (U_nat : ℤ) ^ (d + 3) = (Q_nat : ℤ) := by simp [Q_nat]
  have hPs_cast : (Q_nat : ℤ) ^ (2 * N_K + 5) = (P_shift_nat : ℤ) := by simp [P_shift_nat]
  have hPp_cast : (P_shift_nat : ℤ) ^ 2 = (P_pow_nat : ℤ) := by simp [P_pow_nat]
  have hN₀_eq : (B_comb_nat : ℤ) + (P_pow_nat : ℤ) * ((A_comb_nat : ℤ) - (B_comb_nat : ℤ)) +
      (P_pow_nat : ℤ) ^ 2 * ((P_pow_nat : ℤ) - 1 - (A_comb_nat : ℤ)) = (N₀_nat : ℤ) :=
    hN₀_cast.symm
  rw [eval_sunTenPoly_eq_of P (a : ℤ) z_sol
    (U := (U_nat : ℤ)) (halfU := 2 * (3 * (U₀_nat : ℤ) + 1) ^ 2)
    (Q := (Q_nat : ℤ)) (M_nat := (M_nat : ℤ)) (F := F_int) (M_F := (M_F_nat : ℤ))
    (P_shift := (P_shift_nat : ℤ)) (P_pow := (P_pow_nat : ℤ))
    (A_comb := (A_comb_nat : ℤ)) (B_comb := (B_comb_nat : ℤ)) (N₀ := (N₀_nat : ℤ))
    hU_eq_sq rfl hQ_cast hM_eval hF_eval_eq hMF_cast.symm hPs_cast hPp_cast
    hA_comb_eq hB_comb_eq hN₀_eq]
  exact hM_val

private lemma sunTenPoly_backward_pell {U_nat P_pow_nat N₀_nat e : ℕ}
    {R W₀ F Ps w y' u' q S' T' M z9 : ℤ}
    (hU_ge4 : 4 ≤ U_nat) (hU_cop3 : U_nat.Coprime 3)
    (he : 2 ≤ e) (hP_pow_eq : P_pow_nat = U_nat ^ e) (hN₀_gt16 : 16 < N₀_nat)
    (hz9_ne : z9 ≠ 0)
    (hzero : pellCombineEval R W₀ F (U_nat : ℤ) Ps (P_pow_nat : ℤ) (N₀_nat : ℤ)
      w y' u' q S' T' M z9 = 0) :
    ∃ s : ℕ, 2 ≤ s ∧ U_nat = 2 ^ s ∧ bitWeight N₀_nat = s * e := by
  unfold pellCombineEval at hzero
  set N_nat : ℕ := 4 * N₀_nat
  have hN_cast : (N_nat : ℤ) = 4 * (N₀_nat : ℤ) := by simp [N_nat]
  have hN4 : 4 ≤ N_nat := by omega
  set N : ℤ := 4 * (N₀_nat : ℤ)
  set B₀ : ℤ := 2 * N + 8
  set D₁ : ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
  set A : ℤ := 2 * (P_pow_nat : ℤ) * D₁ * (2 * w) ^ 2
  set y : ℤ := 2 * y' + 1
  set x_sq : ℤ := (A ^ 2 - 1) * y ^ 2 + 1
  set D₂ : ℤ := y ^ 4 * (A ^ 2 - 1)
  set u : ℤ := 1 + 4 * D₁ * D₂ * u'
  set tp : ℤ := (N + 1) + 4 * y * q
  set bp : ℤ := A + u ^ 2 * (4 * A * y ^ 2 - A + 1)
  set S : ℤ := (P_pow_nat : ℤ) + 2 * (P_pow_nat : ℤ) * S'
  set T₂ : ℤ := (U_nat : ℤ) * T'
  set num : Fin 8 → ℤ :=
    ![R, 8 * W₀, 8 * F, 2 * N + 3,
      residualS A x_sq S, residualT A x_sq T₂, 16 * A ^ 2 * x_sq, 1]
  set den : Fin 8 → ℤ :=
    ![(U_nat : ℤ), Ps, Ps, y, 4 * A * S ^ 3, 4 * A ^ 2 * T₂ ^ 3,
      (8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2, u']
  set X_ineq : ℤ := ineqComb num den
  set B : Fin 5 → ℤ :=
    ![(B₀ ^ 2 - 1) * ((2 * w) ^ 2 - 1), x_sq, (A ^ 2 - 1) * (u ^ 2 - 1),
      (bp ^ 2 - 1) * tp ^ 2 + 1, (8 * X_ineq + 6) * z9 ^ 2 + 1]
  have hD₁_ne : D₁ ≠ 0 := by
    have h1 : B₀ - 1 ≠ 0 := by dsimp only [B₀]; omega
    have h2 : B₀ + 1 ≠ 0 := by dsimp only [B₀]; omega
    have h3 : B₀ ^ 2 - 1 = (B₀ - 1) * (B₀ + 1) := sq_sub_one_eq B₀
    simp only [D₁, h3]
    exact mul_ne_zero (pow_ne_zero 2 h1) (mul_ne_zero h1 h2)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hdiv : 1 + 4 * (D₁ * D₂ * u') = 0 := by simp only [u] at h0; linarith only [h0]
    omega
  have hS_div_ne : D₁ * u ≠ 0 := mul_ne_zero hD₁_ne hu_ne
  obtain ⟨hB_sq, hST_dvd⟩ :=
    (RelationCombining.exists_eval_combinePoly_eq_zero_iff B hS_div_ne).mp ⟨M, hzero⟩
  have hX_nn : 0 ≤ X_ineq :=
    (nonneg_iff_exists_nonzero_isSquare_eight_mul_add_six X_ineq).mpr ⟨z9, hz9_ne, hB_sq 4⟩
  have hratios := ratios_of_ineqComb_nonneg hX_nn
  have hR3 := hratios 3
  have hR4 := hratios 4
  have hR5 := hratios 5
  have hR6 := hratios 6
  have hR7 := hratios 7
  -- Split coprime divisibility D₁ * u ∣ T_div
  have hcop_D1_u : IsCoprime D₁ u := ⟨-4 * D₂ * u', 1, by simp only [u]; ring⟩
  have hD1_dvd_w : D₁ ∣ (2 * w) ^ 2 - 1 := by
    have hd1 : D₁ ∣ ((2 * w) ^ 2 - 1) * u +
        ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁ :=
      dvd_trans (dvd_mul_right D₁ u) hST_dvd
    have hd2 : D₁ ∣ ((2 * w) ^ 2 - 1) * u :=
      (Int.dvd_add_left (dvd_mul_left D₁ _)).mp hd1
    exact hcop_D1_u.dvd_of_dvd_mul_right hd2
  have hu_dvd_pell : u ∣ (bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2 := by
    have hd1 : u ∣ ((2 * w) ^ 2 - 1) * u +
        ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁ :=
      dvd_trans (dvd_mul_left u D₁) hST_dvd
    have hd2 : u ∣ ((bp ^ 2 - 1) * tp ^ 2 - (A ^ 2 - 1) * y ^ 2) * D₁ :=
      (Int.dvd_add_right (dvd_mul_left u _)).mp hd1
    exact hcop_D1_u.symm.dvd_of_dvd_mul_right hd2
  -- Large base A ≥ 1024 * 4 ^ (N + 2)
  have hB0_eq : B₀ = 2 * (N_nat : ℤ) + 8 := by rw [hN_cast]
  have hB0_sq' : IsSquare (((2 * (N_nat : ℤ) + 8) ^ 2 - 1) * ((2 * w) ^ 2 - 1)) := by
    rw [← hB0_eq]; exact hB_sq 0
  have hD1_dvd_w' : ((2 * (N_nat : ℤ) + 8) - 1) ^ 2 * ((2 * (N_nat : ℤ) + 8) ^ 2 - 1) ∣
      (2 * w) ^ 2 - 1 := by
    rw [← hB0_eq]; exact hD1_dvd_w
  have hPp_ge1 : 1 ≤ P_pow_nat := by rw [hP_pow_eq]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨-, hA_pos, hA_big⟩ := large_base_A_backward hN4 hPp_ge1 hB0_sq' hD1_dvd_w'
  rw [← hB0_eq] at hA_pos hA_big
  set A_nat : ℕ := A.toNat
  have hA_cast : (A_nat : ℤ) = A := Int.toNat_of_nonneg (le_of_lt hA_pos)
  have hA100 : 100 ≤ A_nat := by
    have h4 : 1 ≤ 4 ^ (N_nat + 2) := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hA_big, h4]
  have hA1 : 1 < A_nat := by omega
  have hD₁_pos : 0 < D₁ := by
    have hB0_ge : 16 ≤ B₀ := by dsimp only [B₀]; omega
    have h1 : 0 < (B₀ - 1) ^ 2 := by nlinarith only [hB0_ge]
    have h2 : 0 < B₀ ^ 2 - 1 := by nlinarith only [hB0_ge]
    exact mul_pos h1 h2
  -- Pell index pinning gives x_sq = (Pell.xn hA1 (N_nat + 1)) ^ 2
  have htp_eq : tp = ((N_nat + 1 : ℕ) : ℤ) + 4 * y * q := by
    simp only [tp, Nat.cast_add, Nat.cast_one, hN_cast]
  have hhy_gt : (2 * (N_nat : ℤ) + 3) ^ 2 < (2 * y' + 1) ^ 2 := by
    have h : (2 * N + 3) ^ 2 < y ^ 2 := hR3.2
    rw [← hN_cast] at h; exact h
  have hB1' : IsSquare (((A_nat : ℤ) ^ 2 - 1) * (2 * y' + 1) ^ 2 + 1) := by
    have h : IsSquare x_sq := hB_sq 1
    simpa only [x_sq, y, ← hA_cast] using h
  have hB2' : IsSquare (((A_nat : ℤ) ^ 2 - 1) *
      ((1 + 4 * D₁ * ((2 * y' + 1) ^ 4 * ((A_nat : ℤ) ^ 2 - 1)) * u') ^ 2 - 1)) := by
    have h : IsSquare ((A ^ 2 - 1) * (u ^ 2 - 1)) := hB_sq 2
    simpa only [u, D₂, y, ← hA_cast] using h
  have hB3' : IsSquare ((((A_nat : ℤ) +
      (1 + 4 * D₁ * ((2 * y' + 1) ^ 4 * ((A_nat : ℤ) ^ 2 - 1)) * u') ^ 2 *
        (4 * (A_nat : ℤ) * (2 * y' + 1) ^ 2 - (A_nat : ℤ) + 1)) ^ 2 - 1) *
      (((N_nat + 1 : ℕ) : ℤ) + 4 * (2 * y' + 1) * q) ^ 2 + 1) := by
    have h : IsSquare ((bp ^ 2 - 1) * tp ^ 2 + 1) := hB_sq 3
    rw [htp_eq] at h
    simpa only [bp, u, D₂, y, ← hA_cast] using h
  have hu_dvd' : 1 + 4 * D₁ * ((2 * y' + 1) ^ 4 * ((A_nat : ℤ) ^ 2 - 1)) * u' ∣
      (((A_nat : ℤ) +
        (1 + 4 * D₁ * ((2 * y' + 1) ^ 4 * ((A_nat : ℤ) ^ 2 - 1)) * u') ^ 2 *
          (4 * (A_nat : ℤ) * (2 * y' + 1) ^ 2 - (A_nat : ℤ) + 1)) ^ 2 - 1) *
        (((N_nat + 1 : ℕ) : ℤ) + 4 * (2 * y' + 1) * q) ^ 2 -
      ((A_nat : ℤ) ^ 2 - 1) * (2 * y' + 1) ^ 2 := by
    rw [htp_eq] at hu_dvd_pell
    simpa only [bp, u, D₂, y, ← hA_cast] using hu_dvd_pell
  obtain ⟨-, hx_sq_eq⟩ := pell_index_pinning_backward hA1 hA100 hN4 hD₁_pos hR7.1 hhy_gt
    hB1' hB2' hB3' hu_dvd'
  have hx_sq_eq' : x_sq = (Pell.xn hA1 (N_nat + 1) : ℤ) ^ 2 := by
    simpa only [x_sq, y, ← hA_cast] using hx_sq_eq
  -- Uniqueness of |S| = targetS and |T₂| = targetT
  have hS_ne : S ≠ 0 := by
    intro h0; have h : 4 * A * S ^ 3 ≠ 0 := hR4.1; rw [h0] at h; norm_num at h
  have hT2_ne : T₂ ≠ 0 := by
    intro h0; have h : 4 * A ^ 2 * T₂ ^ 3 ≠ 0 := hR5.1; rw [h0] at h; norm_num at h
  obtain ⟨-, -, hS_uniq⟩ := targetS_residual_spec hA1 hN4 hA_big
  obtain ⟨-, -, -, hT_uniq⟩ := targetT_residual_spec hA1 hN4 hA_big
  have hS_abs_eq : |S| = (targetS hA1 N_nat : ℤ) := by
    have h : (residualS A x_sq S) ^ 2 < (4 * A * S ^ 3) ^ 2 := hR4.2
    exact hS_uniq S hS_ne (by simpa only [← hA_cast, hx_sq_eq'] using h)
  have hT2_abs_eq : |T₂| = (targetT hA1 N_nat : ℤ) := by
    have h5 : (residualT A x_sq T₂) ^ 2 < (4 * A ^ 2 * T₂ ^ 3) ^ 2 := hR5.2
    have h6 : (16 * A ^ 2 * x_sq) ^ 2 < ((8 * A ^ 2 - 4 * A - 3) * T₂ ^ 2) ^ 2 := hR6.2
    exact hT_uniq T₂ hT2_ne
      (by simpa only [← hA_cast, hx_sq_eq'] using h5)
      (by simpa only [← hA_cast, hx_sq_eq'] using h6)
  -- Deduce U_nat = 2 ^ s (s ≥ 2) from U_nat ∣ T₂
  have hU_dvd_T0 : (U_nat : ℤ) ∣ (targetT hA1 N_nat : ℤ) := by
    rw [← hT2_abs_eq]
    rcases abs_choice T₂ with h | h
    · rw [h]; exact ⟨T', rfl⟩
    · rw [h]; exact ⟨-T', by simp only [T₂]; ring⟩
  have hU_dvd_Ppow : U_nat ∣ P_pow_nat := by
    rw [hP_pow_eq]; exact dvd_pow_self U_nat (by omega)
  have hP_dvd_A : P_pow_nat ∣ A_nat := Int.ofNat_dvd.mp (by
    rw [hA_cast]; exact ⟨2 * D₁ * (2 * w) ^ 2, by simp only [A]; ring⟩)
  have hU_dvd_2A : U_nat ∣ 2 * A_nat :=
    dvd_trans (dvd_trans hU_dvd_Ppow hP_dvd_A) (dvd_mul_left _ _)
  obtain ⟨s, hs2, hU_pow2⟩ := exists_two_pow_of_dvd_targetT hA1 hU_ge4 hU_cop3 hU_dvd_2A
    ⟨2 * N₀_nat, by omega⟩ hU_dvd_T0
  -- Deduce bitWeight N₀_nat = s * e from S = P_pow + 2 * P_pow * S'
  set L : ℕ := s * e
  have hP_pow_pow : P_pow_nat = 2 ^ L := by
    rw [hP_pow_eq, hU_pow2, ← pow_mul]
  have h2L1_dvd_2A : 2 ^ (L + 1) ∣ 2 * A_nat := by
    rw [pow_succ', ← hP_pow_pow]; exact mul_dvd_mul_left 2 hP_dvd_A
  have hS0_mod : (targetS hA1 (4 * N₀_nat) : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
    have hS_mod : S ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
      have h1 : (P_pow_nat : ℤ) = (2 ^ L : ℤ) := by exact_mod_cast hP_pow_pow
      have h2 : (2 ^ (L + 1) : ℤ) = 2 * (P_pow_nat : ℤ) := by rw [pow_succ', h1]
      rw [h2, ← h1]
      exact Int.modEq_iff_dvd.mpr ⟨-S', by simp only [S]; ring⟩
    have hneg_mod : -S ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
      have hneg : -(2 ^ L : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨1, ?_⟩; rw [pow_succ]; ring
      exact hS_mod.neg.trans hneg
    rw [show 4 * N₀_nat = N_nat by rfl, ← hS_abs_eq]
    rcases abs_choice S with hpos | hneg
    · rwa [hpos]
    · rwa [hneg]
  exact ⟨s, hs2, hU_pow2, (targetS_modEq_iff_bitWeight hA1 h2L1_dvd_2A).mp hS0_mod⟩

private lemma threeBlock_gt_16 {P A B : ℤ} (hP : 16 ≤ P) (hA0 : 0 ≤ A)
    (hA : 2 * A < P) (hB : 2 * |B| < P) :
    16 < B + P * (A - B) + P ^ 2 * (P - 1 - A) := by
  have hB_lo : -P < 2 * B := by linarith only [neg_abs_le B, hB]
  have hB_hi : 2 * B < P := by linarith only [le_abs_self B, hB]
  have h2 : -P < A - B := by omega
  have h3 : -P < B := by omega
  have h7 : 7 ≤ P - 1 - A := by omega
  have h4 : P ^ 2 * 7 ≤ P ^ 2 * (P - 1 - A) := by nlinarith only [h7, hP]
  nlinarith only [h2, h3, h4, hP]

private lemma sunTenPoly_backward {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (hd : 1 ≤ P.totalDegree) (a : ℕ)
    (hsol : ∃ z : Fin 10 → ℤ,
      MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (sunTenPoly P) = 0 ∧ z 9 ≠ 0) :
    ∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0 := by
  set d : ℕ := P.totalDegree
  set N_K : ℕ := sunTarget d m
  have hNK1 : 1 ≤ N_K := sunTarget_pos d m
  rcases hsol with ⟨z, hz_zero, hz9_ne⟩
  obtain ⟨U, hU_def⟩ : ∃ U : ℤ, (6 * z 0 + 2) ^ 2 = U := ⟨_, rfl⟩
  obtain ⟨halfU, hhalfU_def⟩ : ∃ halfU : ℤ, 2 * (3 * z 0 + 1) ^ 2 = halfU := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℤ, U ^ (d + 3) = Q := ⟨_, rfl⟩
  obtain ⟨M_nat, hM_def⟩ : ∃ M_nat : ℤ, MvPolynomial.eval ![U] (sunMaskPoly P) = M_nat :=
    ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ F : ℤ,
      MvPolynomial.eval ![(a : ℤ), U, z 1] (sunConvPoly P) +
        halfU * U ^ (d + 2) * Q ^ (N_K - 1) + Q ^ (2 * N_K + 2) = F := ⟨_, rfl⟩
  obtain ⟨M_F, hMF_def⟩ : ∃ M_F : ℤ, (Q ^ (2 * N_K + 3) - 1) - (Q - 1) * Q ^ N_K = M_F := ⟨_, rfl⟩
  obtain ⟨P_shift, hPs_def⟩ : ∃ P_shift : ℤ, Q ^ (2 * N_K + 5) = P_shift := ⟨_, rfl⟩
  obtain ⟨P_pow, hPp_def⟩ : ∃ P_pow : ℤ, P_shift ^ 2 = P_pow := ⟨_, rfl⟩
  obtain ⟨A_comb, hAc_def⟩ : ∃ A_comb : ℤ, M_nat + P_shift * M_F = A_comb := ⟨_, rfl⟩
  obtain ⟨B_comb, hBc_def⟩ : ∃ B_comb : ℤ, z 1 + P_shift * F = B_comb := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀_def⟩ : ∃ N₀ : ℤ,
      B_comb + P_pow * (A_comb - B_comb) + P_pow ^ 2 * (P_pow - 1 - A_comb) = N₀ := ⟨_, rfl⟩
  rw [eval_sunTenPoly_eq_of P (a : ℤ) z hU_def hhalfU_def hQ_def hM_def hF_def hMF_def hPs_def
    hPp_def hAc_def hBc_def hN₀_def] at hz_zero
  -- Step 1: Unpack first three ratio bounds from pellCombineEval = 0
  obtain ⟨hR0_sq, hR1_sq, hR2_sq⟩ := pellCombineEval_ratios_012 hz_zero hz9_ne
  -- Step 2: Unconditional bounds on U, Q, P_shift, P_pow, A_comb, |B_comb|, N₀
  have hU_ge4 : 4 ≤ U := by
    have h1 : 2 ≤ |6 * z 0 + 2| := by
      rcases le_or_gt 0 (z 0) with h | h
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have h2 : (6 * z 0 + 2) ^ 2 = |6 * z 0 + 2| ^ 2 := (sq_abs _).symm
    rw [← hU_def]
    nlinarith only [h1, h2]
  set U_nat : ℕ := U.toNat
  have hU_cast : (U_nat : ℤ) = U := Int.toNat_of_nonneg (by omega)
  have hU_nat_ge4 : 4 ≤ U_nat := by omega
  have hU_cop3 : U_nat.Coprime 3 := by
    have hmod3 : U % 3 = 1 := by
      have : U = 3 * (12 * z 0 ^ 2 + 8 * z 0 + 1) + 1 := by rw [← hU_def]; ring
      omega
    have hnat3 : U_nat % 3 = 1 := by omega
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  set Q_nat : ℕ := U_nat ^ (d + 3)
  have hQ_cast : (Q_nat : ℤ) = Q := by simp only [Q_nat, Nat.cast_pow, hU_cast, hQ_def]
  have hQ_ge256 : 256 ≤ Q_nat := by
    calc 256 = 4 ^ 4 := by norm_num
      _ ≤ U_nat ^ 4 := Nat.pow_le_pow_left hU_nat_ge4 4
      _ ≤ U_nat ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  set P_shift_nat : ℕ := Q_nat ^ (2 * N_K + 5)
  set P_pow_nat : ℕ := P_shift_nat ^ 2
  have hPs_cast : (P_shift_nat : ℤ) = P_shift := by
    simp only [P_shift_nat, Nat.cast_pow, hQ_cast, hPs_def]
  have hPp_cast : (P_pow_nat : ℤ) = P_pow := by
    simp only [P_pow_nat, Nat.cast_pow, hPs_cast, hPp_def]
  have hM_eval : M_nat = (sunRadixMask d m U_nat : ℤ) := by
    rw [← hM_def, ← hU_cast]; exact eval_sunMaskPoly P (by omega)
  set M_F_nat : ℕ := zeroDigitMask Q_nat N_K
  have hMF_cast : (M_F_nat : ℤ) = M_F := by
    rw [show M_F_nat = zeroDigitMask Q_nat N_K from rfl, zeroDigitMask_cast_int (by omega),
      hQ_cast, hMF_def]
  have hQ2_ge : 65536 ≤ Q_nat ^ 2 := by nlinarith only [hQ_ge256]
  have hP_shift_eq : P_shift_nat = Q_nat ^ 2 * Q_nat ^ (2 * N_K + 3) := by
    simp only [P_shift_nat, ← pow_add]; congr 1; ring
  have hM_lt_Ps8 : 8 * sunRadixMask d m U_nat < P_shift_nat := by
    have h1 : sunRadixMask d m U_nat < Q_nat ^ N_K := sunRadixMask_lt_pow (m := m) hd hU_nat_ge4
    have h2 : Q_nat ^ N_K ≤ Q_nat ^ (2 * N_K + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith only [h1, h2, hP_shift_eq, hQ2_ge]
  have hMF_lt_Ps8 : 8 * M_F_nat < P_shift_nat := by
    have h1 : M_F_nat < Q_nat ^ (2 * N_K + 3) := zeroDigitMask_lt (by omega)
    nlinarith only [h1, hP_shift_eq, hQ2_ge]
  set A_comb_nat : ℕ := sunRadixMask d m U_nat + P_shift_nat * M_F_nat
  have hA_comb_cast : (A_comb_nat : ℤ) = A_comb := by
    simp only [A_comb_nat, Nat.cast_add, Nat.cast_mul, ← hM_eval, hPs_cast, hMF_cast, hAc_def]
  have hPs_pos_nat : 1 ≤ P_shift_nat := Nat.one_le_pow _ _ (by omega)
  have hA_comb_lt : 2 * A_comb_nat < P_pow_nat := by
    dsimp only [P_pow_nat, A_comb_nat]
    nlinarith only [hM_lt_Ps8, hMF_lt_Ps8, hPs_pos_nat]
  have hW0_abs : 8 * |z 1| < P_shift := by
    have h1 : (8 * |z 1|) ^ 2 < P_shift ^ 2 := by
      have hsq : (8 * |z 1|) ^ 2 = (8 * z 1) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      rw [hsq]; exact hR1_sq
    have hPs_nn : 0 ≤ P_shift := by rw [← hPs_cast]; positivity
    nlinarith only [h1, hPs_nn, abs_nonneg (z 1)]
  have hF_abs : 8 * |F| < P_shift := by
    have h1 : (8 * |F|) ^ 2 < P_shift ^ 2 := by
      have hsq : (8 * |F|) ^ 2 = (8 * F) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      rw [hsq]; exact hR2_sq
    have hPs_nn : 0 ≤ P_shift := by rw [← hPs_cast]; positivity
    nlinarith only [h1, hPs_nn, abs_nonneg F]
  have hB_comb_lt : 2 * |B_comb| < P_pow := by
    have hPs_pos : 1 ≤ P_shift := by rw [← hPs_cast]; exact_mod_cast hPs_pos_nat
    have htri : |B_comb| ≤ |z 1| + P_shift * |F| := by
      rw [← hBc_def]
      calc |z 1 + P_shift * F| ≤ |z 1| + |P_shift * F| := abs_add_le _ _
        _ = |z 1| + P_shift * |F| := by
          rw [abs_mul, abs_of_pos (a := P_shift) (by linarith only [hPs_pos])]
    have hPp : P_pow = P_shift ^ 2 := hPp_def.symm
    nlinarith only [htri, hW0_abs, hF_abs, hPs_pos, hPp]
  have hN₀_gt16 : 16 < N₀ := by
    have hPp16 : 16 ≤ P_pow := by
      have h1 : 256 ≤ P_shift_nat := le_trans hQ_ge256 (le_trans (le_of_eq (pow_one Q_nat).symm)
        (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : 16 ≤ P_pow_nat := by dsimp only [P_pow_nat]; nlinarith only [h1]
      omega
    have hA_z : 2 * A_comb < P_pow := by
      rw [← hA_comb_cast, ← hPp_cast]; exact_mod_cast hA_comb_lt
    have hA_nn : 0 ≤ A_comb := by rw [← hA_comb_cast]; positivity
    rw [← hN₀_def]
    exact threeBlock_gt_16 hPp16 hA_nn hA_z hB_comb_lt
  set N₀_nat : ℕ := N₀.toNat
  have hN₀_cast : (N₀_nat : ℤ) = N₀ := Int.toNat_of_nonneg (by omega)
  -- Step 3: Pell pinning and targetS/targetT give U = 2 ^ s and bitWeight N₀_nat = L
  set e_exp : ℕ := 2 * ((d + 3) * (2 * N_K + 5))
  have he_ge2 : 2 ≤ e_exp := by
    have h1 : 1 ≤ (d + 3) * (2 * N_K + 5) := Nat.mul_pos (by omega) (by omega)
    dsimp only [e_exp]; omega
  have hP_pow_eq_U : P_pow_nat = U_nat ^ e_exp := by
    simp only [P_pow_nat, P_shift_nat, Q_nat, e_exp, ← pow_mul]
    congr 1; ring
  have hzero_nat : pellCombineEval (MvPolynomial.eval ![(a : ℤ)] (sunRadixBoundPoly P)) (z 1) F
      (U_nat : ℤ) P_shift (P_pow_nat : ℤ) (N₀_nat : ℤ)
      (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) = 0 := by
    rw [hU_cast, hPp_cast, hN₀_cast]; exact hz_zero
  obtain ⟨s, hs2, hU_pow2, hbw_N0'⟩ :=
    sunTenPoly_backward_pell hU_nat_ge4 hU_cop3 he_ge2 hP_pow_eq_U (by omega : 16 < N₀_nat)
      hz9_ne hzero_nat
  set K : ℕ := s * (d + 3) * (2 * N_K + 5)
  set L : ℕ := 2 * K
  have hP_shift_pow : P_shift_nat = 2 ^ K := by
    simp only [P_shift_nat, Q_nat, hU_pow2, K, ← pow_mul]; rw [mul_assoc]
  have hP_pow_pow : P_pow_nat = 2 ^ L := by
    rw [show P_pow_nat = P_shift_nat ^ 2 by rfl, hP_shift_pow, ← pow_mul, show K * 2 = L by omega]
  have hL4 : 4 ≤ L := by
    have hK_ge2 : 2 ≤ K := by
      have h1 : 1 ≤ (d + 3) * (2 * N_K + 5) := Nat.mul_pos (by omega) (by omega)
      dsimp only [K]; nlinarith only [hs2, h1]
    dsimp only [L]; omega
  have hbw_N0 : bitWeight N₀_nat = L := by
    rw [hbw_N0']; dsimp only [L, K, e_exp]; ring
  have hPp_2L : P_pow = (2 ^ L : ℤ) := by rw [← hPp_cast, hP_pow_pow]; push_cast; rfl
  -- Step 4: Unpack sign-safe three-block bitWeight into Odd (A_comb.choose B_comb)
  have h3blk := signSafe_threeBlock_bitWeight_iff (L := L) (A := A_comb_nat) (B := B_comb)
    hL4 (by rwa [← hP_pow_pow]) (by rwa [← hPp_2L])
  have hN₀_eq_3blk : B_comb + (2 ^ L : ℤ) * ((A_comb_nat : ℤ) - B_comb) +
      (2 ^ L : ℤ) ^ 2 * ((2 ^ L : ℤ) - 1 - (A_comb_nat : ℤ)) = N₀ := by
    rw [← hPp_2L, hA_comb_cast, hN₀_def]
  rw [hN₀_eq_3blk] at h3blk
  obtain ⟨hB_comb_nn, -, hcomb_odd⟩ := h3blk.2.mp hbw_N0
  -- Step 5: Deduce 0 ≤ F and 0 ≤ z 1, then split two-block parity
  have hF_nn : 0 ≤ F := by
    by_contra hlt
    have hF_le : F ≤ -1 := by omega
    have h1 : z 1 < P_shift := by linarith only [le_abs_self (z 1), abs_nonneg (z 1), hW0_abs]
    have h2 : P_shift * F ≤ -P_shift := by
      have hPs_pos : 0 ≤ P_shift := by rw [← hPs_cast]; positivity
      nlinarith only [hF_le, hPs_pos]
    have : B_comb < 0 := by rw [← hBc_def]; linarith only [h1, h2]
    omega
  have hW0_nn : 0 ≤ z 1 := by
    by_contra hlt
    push Not at hlt
    by_cases hF0 : F = 0
    · have : B_comb < 0 := by rw [← hBc_def, hF0]; omega
      omega
    · have hF_ge1 : 1 ≤ F := by omega
      set d0 : ℕ := (P_shift + z 1).toNat
      set d1 : ℕ := (F - 1).toNat
      have hW0_lo : -P_shift < 8 * z 1 := by linarith only [neg_abs_le (z 1), hW0_abs]
      have hd0_cast : (d0 : ℤ) = P_shift + z 1 := Int.toNat_of_nonneg (by omega)
      have hd1_cast : (d1 : ℤ) = F - 1 := Int.toNat_of_nonneg (by omega)
      have hB_split : B_comb.toNat = d0 + 2 ^ K * d1 := by
        have : (B_comb.toNat : ℤ) = ((d0 + 2 ^ K * d1 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hB_comb_nn, ← hBc_def]
          push_cast
          rw [hd0_cast, hd1_cast, show (2 ^ K : ℤ) = P_shift by
            rw [← hPs_cast, hP_shift_pow]; push_cast; rfl]
          ring
        exact Int.ofNat.inj this
      have hM_lt_K : sunRadixMask d m U_nat < 2 ^ K := by rw [← hP_shift_pow]; omega
      have hd0_lt_K : d0 < 2 ^ K := by rw [← hP_shift_pow]; omega
      have hodd_M : Odd ((sunRadixMask d m U_nat).choose d0) := by
        have hA_eq : A_comb_nat = sunRadixMask d m U_nat + 2 ^ K * M_F_nat := by
          simp [A_comb_nat, hP_shift_pow]
        rw [hA_eq, hB_split, odd_choose_twoBlock_iff hM_lt_K hd0_lt_K] at hcomb_odd
        exact hcomb_odd.1
      have hle := odd_choose_le hodd_M
      have hd0_big : sunRadixMask d m U_nat < d0 := by
        have h1 : 8 * (sunRadixMask d m U_nat : ℤ) < P_shift := by
          rw [← hPs_cast]; exact_mod_cast hM_lt_Ps8
        omega
      omega
  set W₀_nat : ℕ := (z 1).toNat
  set F_nat : ℕ := F.toNat
  have hW0_cast : (W₀_nat : ℤ) = z 1 := Int.toNat_of_nonneg hW0_nn
  have hF_cast : (F_nat : ℤ) = F := Int.toNat_of_nonneg hF_nn
  have hB_split : B_comb.toNat = W₀_nat + 2 ^ K * F_nat := by
    have : (B_comb.toNat : ℤ) = ((W₀_nat + 2 ^ K * F_nat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hB_comb_nn, ← hBc_def]
      push_cast
      rw [hW0_cast, hF_cast, show (2 ^ K : ℤ) = P_shift by
        rw [← hPs_cast, hP_shift_pow]; push_cast; rfl]
    exact Int.ofNat.inj this
  have hM_lt_K : sunRadixMask d m U_nat < 2 ^ K := by rw [← hP_shift_pow]; omega
  have hW0_lt_K : W₀_nat < 2 ^ K := by
    rw [← hP_shift_pow]
    have : 8 * (W₀_nat : ℤ) < (P_shift_nat : ℤ) := by
      rw [hW0_cast, hPs_cast]; linarith only [le_abs_self (z 1), hW0_abs]
    omega
  have hA_eq : A_comb_nat = sunRadixMask d m U_nat + 2 ^ K * M_F_nat := by
    simp [A_comb_nat, hP_shift_pow]
  rw [hA_eq, hB_split, odd_choose_twoBlock_iff hM_lt_K hW0_lt_K] at hcomb_odd
  obtain ⟨hMW_odd, hMF_odd⟩ := hcomb_odd
  -- Step 6: Unpack x : Fin m → ℕ from Kummer radix mask and deduce P(a, x) = 0
  rw [hU_pow2, sunRadixMask_two_pow_eq hd] at hMW_odd
  obtain ⟨x, hx_lt, hW0_packed⟩ := (odd_choose_radixMask_iff hd).mp hMW_odd
  have hU_bound : MvPolynomial.eval ![(a : ℤ)] (sunRadixBoundPoly P) ≤ (2 ^ s : ℤ) := by
    have hR2 : 2 ≤ MvPolynomial.eval ![(a : ℤ)] (sunRadixBoundPoly P) :=
      two_le_eval_sunRadixBoundPoly P (a : ℤ)
    have hlt : MvPolynomial.eval ![(a : ℤ)] (sunRadixBoundPoly P) < U := by
      nlinarith only [hR0_sq, hR2, hU_ge4]
    rw [← hU_cast, hU_pow2] at hlt
    exact_mod_cast le_of_lt hlt
  have hhalf_eq : halfU * U ^ (d + 2) * Q ^ (N_K - 1) = ((Q_nat ^ N_K / 2 : ℕ) : ℤ) := by
    have h2half : 2 * halfU = U := by rw [← hhalfU_def, ← hU_def]; ring
    have hQ_even : 2 ∣ Q_nat ^ N_K := by
      have h2U : 2 ∣ U_nat := by rw [hU_pow2]; exact dvd_pow_self 2 (by omega)
      exact dvd_pow (dvd_pow h2U (by omega)) (by omega)
    have h2div : 2 * ((Q_nat ^ N_K / 2 : ℕ) : ℤ) = (Q_nat : ℤ) ^ N_K := by
      exact_mod_cast Nat.mul_div_cancel' hQ_even
    have h2lhs : 2 * (halfU * U ^ (d + 2) * Q ^ (N_K - 1)) = (Q_nat : ℤ) ^ N_K := by
      calc 2 * (halfU * U ^ (d + 2) * Q ^ (N_K - 1))
          = (2 * halfU) * U ^ (d + 2) * Q ^ (N_K - 1) := by ring
        _ = U * U ^ (d + 2) * Q ^ (N_K - 1) := by rw [h2half]
        _ = U ^ (d + 3) * Q ^ (N_K - 1) := by rw [← pow_succ']
        _ = Q * Q ^ (N_K - 1) := by rw [hQ_def]
        _ = Q ^ N_K := by rw [← pow_succ']; congr 1; omega
        _ = (Q_nat : ℤ) ^ N_K := by rw [hQ_cast]
    linarith only [h2lhs, h2div]
  have hconv_eq : MvPolynomial.eval ![(a : ℤ), U, z 1] (sunConvPoly P) =
      (sunConvSeries P (a : ℤ) (fun j ↦ (x j : ℤ))).eval (Q_nat : ℤ) := by
    have hz1_eq : z 1 = ∑ j : Fin m, (x j : ℤ) * (U ^ (d + 3)) ^ kroneckerWeight d j := by
      rw [← hW0_cast, hW0_packed, ← hU_cast, hU_pow2]
      push_cast; rfl
    rw [hz1_eq, eval_sunConvPoly_packed, hQ_def, ← hQ_cast]
  have hF_eq : F = (sunConvSeries P (a : ℤ) (fun j ↦ (x j : ℤ))).eval (Q_nat : ℤ) +
      ((Q_nat ^ N_K / 2 : ℕ) : ℤ) + (Q_nat : ℤ) ^ (2 * N_K + 2) := by
    rw [← hF_def, hconv_eq, hhalf_eq, ← hQ_cast]
  obtain ⟨-, -, hiff⟩ := odd_choose_zeroDigitMask_convSeries_iff P (a : ℤ) hs2 hU_bound x hx_lt
  have hQ_eq2 : Q_nat = (2 ^ s) ^ (d + 3) := by simp [Q_nat, hU_pow2]
  refine ⟨x, hiff.mp ?_⟩
  simpa [M_F_nat, F_nat, hF_eq, hQ_eq2, d, N_K] using hMF_odd

private lemma sunTenPoly_spec {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (hd : 1 ≤ P.totalDegree) (a : ℕ) :
    (∃ x : Fin m → ℕ,
      MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
    ∃ z : Fin 10 → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) (sunTenPoly P) = 0 ∧ z 9 ≠ 0 :=
  ⟨sunTenPoly_forward P hd a, sunTenPoly_backward P hd a⟩

/-- **10-Unknown Compression of Any Parameterized Diophantine Equation over `ℕ`**:
every `P ∈ MvPolynomial (Fin 1 ⊕ Fin m) ℤ` admits a polynomial `Q ∈ MvPolynomial (Fin 1 ⊕ Fin 10) ℤ`
representing `{a : ℕ | ∃ x : Fin m → ℕ, eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0}`
over `ℤ` in `10` unknowns with `z 9 ≠ 0`. -/
theorem sun_fixedVar_ten_int_nonzero_of_poly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ Q : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ z : Fin 10 → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) Q = 0 ∧ z 9 ≠ 0 := by
  by_cases hd0 : P.totalDegree = 0
  · have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    by_cases hc : P.coeff 0 = 0
    · refine ⟨0, fun a ↦ ?_⟩
      have hP0 : P = 0 := by rw [hC, hc, map_zero]
      simp only [hP0, map_zero, exists_const, true_and, true_iff]
      exact ⟨fun _ ↦ 1, one_ne_zero⟩
    · refine ⟨1, fun a ↦ ?_⟩
      constructor
      · rintro ⟨x, hx⟩
        rw [hC, MvPolynomial.eval_C] at hx
        exact absurd hx hc
      · rintro ⟨z, hz, -⟩
        simp at hz
  · exact ⟨sunTenPoly P, fun a ↦ sunTenPoly_spec P (by omega) a⟩

/-- **Sun's Fixed-Variable Diophantine Representation Theorem** (Z.-W. Sun, *Sci. China Math.*
**64** (2021), 281–306, Theorem 1.1(ii)), proved directly under standard Lean axioms. -/
theorem sun_fixedVar_ten_int_nonzero_proof {S : Set ℕ} (hS : _root_.REPred fun a : ℕ ↦ a ∈ S) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin 10 → ℤ,
        MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  have hS₁ : _root_.REPred (· ∈ ({v : Fin 1 → ℕ | v 0 ∈ S})) :=
    REPred.of_manyOneReducible
      ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
        fun _ ↦ Iff.rfl⟩ hS
  obtain ⟨m, P₀, hP₀⟩ :=
    MvPolynomial.isNatDiophantine_iff.mp (MvPolynomial.isNatDiophantine_of_rePred hS₁)
  obtain ⟨Q, hQ⟩ := sun_fixedVar_ten_int_nonzero_of_poly P₀
  refine ⟨Q, fun a ↦ ?_⟩
  have hcast : (fun i : Fin 1 ↦ ((![a] i : ℕ) : ℤ)) = ![(a : ℤ)] :=
    funext fun i ↦ Fin.eq_zero i ▸ rfl
  exact (hP₀ ![a]).trans (hcast ▸ hQ a)

end PaperLib.SunTenUnknowns
