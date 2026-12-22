module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic

/-!
# Hurwitz–Dirichlet Character Inversion, Prime Gauss Twists, and Fourth-Moment Reductions

This module develops the analytic and arithmetic bridge between congruence-class Dirichlet series,
the Hurwitz zeta function `HurwitzZeta.hurwitzZeta`, continued Dirichlet $L$-functions
`DirichletCharacter.LFunction`, prime-modulus Gauss-sum additive twists, and functional-equation
fourth-moment reductions on and off the critical line $\mathrm{Re}(s) = 1 / 2$:

1. **Congruence-class Dirichlet series and character-orthogonality inversion**: on
   $\mathrm{Re}(s) > 1$, the indicator Dirichlet series of $a \in \mathbb{Z}/d\mathbb{Z}$ converges
   absolutely to $d^{-s} \zeta(s, \{a / d\})$; globally for every $s \in \mathbb{C}$ and unit
   residue $a \in (\mathbb{Z}/N\mathbb{Z})^\times$, character orthogonality gives
   $\zeta(s, \{a / N\}) = (N^s / \varphi(N)) \sum_{\chi \bmod N} \chi^{-1}(a)\,L(s, \chi)$.
2. **Prime-modulus Gauss-sum additive twist evaluation**: for prime $p$, unit
   $u \in (\mathbb{Z}/p\mathbb{Z})^\times$, character $\chi$ modulo $p$, and $n \in \mathbb{N}$,
   $\sum_{l \in (\mathbb{Z}/p\mathbb{Z})^\times} \chi^{-1}(l)\,e_p(u n l^{-1})$ equals
   $\varphi(p)\mathbf{1}_{\chi = 1}$ when $p \mid n$ and $\chi^{-1}(u)\,g(\chi)\,\chi^{-1}(n)$ when
   $p \nmid n$.
3. **Functional-equation fourth-moment reduction for primitive Dirichlet $L$-functions**: for
   primitive $\chi$ modulo $N \neq 1$, expanding one factor of $L(s, \chi^{-1})$ via the functional
   equation and cancelling Gauss sums via $g(\chi)\,g(\chi^{-1}) = \chi(-1)\,N$ yields parity-split
   identities with factor $+1$ for $\chi$ even and $+i$ (`-1 / I = I`) for $\chi$ odd, accompanied
   by critical-line modulus identities, summed fourth-moment reductions, Riemann zeta
   specialization, and an explicit odd primitive witness modulo $3$.

## Main declarations

* `HurwitzZeta.LSeriesSummable_indicator_zmod`, `HurwitzZeta.LSeries_indicator_zmod_eq_hurwitzZeta`,
  `HurwitzZeta.LSeriesHasSum_indicator_zmod`,
  `HurwitzZeta.hurwitzZeta_toAddCircle_eq_sum_LFunction`,
  `HurwitzZeta.LSeries_indicator_zmod_eq_sum_LFunction`: congruence-class Dirichlet series and
  global character-orthogonality inversion for `HurwitzZeta.hurwitzZeta`.
* `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv`,
  `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv_sign`,
  `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv_principal`,
  `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv_ne_one`: prime-modulus additive twist sums.
* `DirichletCharacter.IsPrimitive.LFunction_inv_eq_completedLFunction_one_sub`,
  `DirichletCharacter.IsPrimitive.LFunction_inv_eq_of_functionalEq`,
  `DirichletCharacter.IsPrimitive.LFunction_inv_eq_of_re_mem_Ioo`,
  `DirichletCharacter.IsPrimitive.gaussSum_mul_LFunction_one_sub_mul_cube_even`,
  `DirichletCharacter.IsPrimitive.gaussSum_mul_LFunction_one_sub_mul_cube_odd`: functional equation
  for $L(s, \chi^{-1})$ and parity-split cubic-to-quadratic $L$-function reductions.
* `DirichletCharacter.LFunction_one_sub_mul_LFunction_inv_eq_normSq`,
  `DirichletCharacter.LFunction_inv_one_sub_mul_LFunction_eq_normSq`,
  `DirichletCharacter.LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four`,
  `DirichletCharacter.LFunction_inv_one_sub_sq_mul_LFunction_sq_eq_norm_pow_four`,
  `DirichletCharacter.LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four_of_isQuadratic`,
  `DirichletCharacter.sum_isPrimitive_even_gaussSum_mul_LFunction_one_sub_mul_cube`,
  `DirichletCharacter.sum_isPrimitive_odd_gaussSum_mul_LFunction_one_sub_mul_cube`,
  `riemannZeta_one_sub_mul_cube_eq_norm_pow_four`: critical-line ($\mathrm{Re}(s) = 1 / 2$) norm
  identities and fourth-moment reductions.
* `DirichletCharacter.oddCharModThree`, `DirichletCharacter.oddCharModThree_def`,
  `DirichletCharacter.oddCharModThree_apply`, `DirichletCharacter.isPrimitive_oddCharModThree`,
  `DirichletCharacter.odd_oddCharModThree`, `DirichletCharacter.oddCharModThree_ne_one`,
  `DirichletCharacter.isQuadratic_oddCharModThree`, `DirichletCharacter.oddCharModThree_inv`,
  `DirichletCharacter.eq_oddCharModThree_of_odd`, `DirichletCharacter.odd_iff_eq_oddCharModThree`,
  `DirichletCharacter.filter_odd_modThree`,
  `DirichletCharacter.oddCharModThree_LFunction_inv_two_ne_rhs`,
  `DirichletCharacter.oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_zero`,
  `DirichletCharacter.oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube`,
  `DirichletCharacter.oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_neg`,
  `DirichletCharacter.sum_odd_modThree_gaussSum_mul_LFunction_zero_mul_cube`,
  `DirichletCharacter.sum_odd_modThree_gaussSum_mul_LFunction_zero_mul_cube_ne_neg`: odd primitive
  witness modulo $3$, sharpness witness at $s = 2$, and $+i$ sign verification at $s = 1$.

## References

* Chung-Hang Kwan, *Spectral Moment Formulae for $GL(3)\times GL(2)$ $L$-functions III: The
  Twisted Case*, arXiv:2311.15417 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

/-! ### 1. Congruence-class Dirichlet series and character-orthogonality inversion -/

namespace HurwitzZeta

/-- For `d ≥ 1` (`[NeZero d]`), `a : ZMod d`, and `Re(s) > 1`, the indicator sequence of integers
`n` congruent to `a` modulo `d` has an absolutely summable Dirichlet series at `s`. -/
theorem LSeriesSummable_indicator_zmod {d : ℕ} [NeZero d] (a : ZMod d) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ if (n : ZMod d) = a then (1 : ℂ) else 0) s :=
  ZMod.LSeriesSummable_of_one_lt_re (fun j : ZMod d ↦ if j = a then (1 : ℂ) else 0) hs

/-- For `d ≥ 1` (`[NeZero d]`), `a : ZMod d`, and `Re(s) > 1`, the Dirichlet series of the
residue-class indicator `n ≡ a (mod d)` equals `d ^ (-s) * hurwitzZeta (ZMod.toAddCircle a) s`. -/
theorem LSeries_indicator_zmod_eq_hurwitzZeta {d : ℕ} [NeZero d] (a : ZMod d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if (n : ZMod d) = a then (1 : ℂ) else 0) s =
      (d : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s := by
  let Φ : ZMod d → ℂ := fun j ↦ if j = a then 1 else 0
  have hL : ZMod.LFunction Φ s = LSeries (Φ ·) s := ZMod.LFunction_eq_LSeries Φ hs
  simpa only [Φ, ZMod.LFunction, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using hL.symm

/-- For `d ≥ 1` (`[NeZero d]`), `a : ZMod d`, and `Re(s) > 1`, the Dirichlet series of the
residue-class indicator `n ≡ a (mod d)` sums to `d ^ (-s) * hurwitzZeta (ZMod.toAddCircle a) s`. -/
theorem LSeriesHasSum_indicator_zmod {d : ℕ} [NeZero d] (a : ZMod d) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ if (n : ZMod d) = a then (1 : ℂ) else 0) s
      ((d : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s) :=
  LSeries_indicator_zmod_eq_hurwitzZeta a hs ▸ (LSeriesSummable_indicator_zmod a hs).LSeriesHasSum

/-- **Character-orthogonality inversion for Hurwitz zeta at coprime rational shifts**: for `N ≥ 1`
(`[NeZero N]`), any unit `a : ZMod N`, and every `s : ℂ`,
`hurwitzZeta (ZMod.toAddCircle a) s = (N ^ s / φ(N)) * ∑ χ, χ⁻¹ a * χ.LFunction s`. -/
theorem hurwitzZeta_toAddCircle_eq_sum_LFunction {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a)
    (s : ℂ) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s =
      ((N : ℂ) ^ s / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hphi0 : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hinv_char (χ : DirichletCharacter ℂ N) : χ⁻¹ a = χ a⁻¹ := by
    calc
      χ⁻¹ a = χ⁻¹ a * (χ a * χ a⁻¹) := by
        rw [← map_mul, mul_comm a a⁻¹, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one,
          mul_one]
      _ = (χ⁻¹ a * χ a) * χ a⁻¹ := by ring
      _ = χ a⁻¹ := by rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ha, one_mul]
  have hsum : ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s =
      (N : ℂ) ^ (-s) * ((N.totient : ℂ) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s) := by
    calc
      ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s
          = ∑ χ : DirichletCharacter ℂ N, (N : ℂ) ^ (-s) * ∑ j : ZMod N,
              (χ a⁻¹ * χ j) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [hinv_char χ, DirichletCharacter.LFunction, ZMod.LFunction, ← mul_assoc,
              mul_comm (χ a⁻¹), mul_assoc, Finset.mul_sum]
            exact congrArg ((N : ℂ) ^ (-s) * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      _ = (N : ℂ) ^ (-s) * ∑ j : ZMod N, (∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ j) *
            HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            exact congrArg ((N : ℂ) ^ (-s) * ·) (Finset.sum_congr rfl fun _ _ ↦
              (Finset.sum_mul _ _ _).symm)
      _ = (N : ℂ) ^ (-s) * ((N.totient : ℂ) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s) := by
            simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]; simp
  have hcpow : (N : ℂ) ^ s * (N : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
  rw [hsum]
  calc
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s
        = ((N : ℂ) ^ s * (N : ℂ) ^ (-s)) *
            (((N.totient : ℂ) / (N.totient : ℂ)) *
              HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s) := by
          rw [hcpow, div_self hphi0, one_mul, one_mul]
    _ = ((N : ℂ) ^ s / (N.totient : ℂ)) * ((N : ℂ) ^ (-s) *
          ((N.totient : ℂ) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s)) := by ring

/-- On `Re(s) > 1`, the Dirichlet series of a unit residue class `a : ZMod N` decomposes into the
character average `φ(N)⁻¹ * ∑ χ, χ⁻¹ a * χ.LFunction s`. -/
theorem LSeries_indicator_zmod_eq_sum_LFunction {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if (n : ZMod N) = a then (1 : ℂ) else 0) s =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s := by
  have hcpow : (N : ℂ) ^ (-s) * (N : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)), neg_add_cancel,
      Complex.cpow_zero]
  rw [LSeries_indicator_zmod_eq_hurwitzZeta a hs, hurwitzZeta_toAddCircle_eq_sum_LFunction ha s]
  calc
    (N : ℂ) ^ (-s) * (((N : ℂ) ^ s / (N.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s)
        = ((N : ℂ) ^ (-s) * (N : ℂ) ^ s) * ((N.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s) := by rw [div_eq_mul_inv]; ring
    _ = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ.LFunction s := by
          rw [hcpow, one_mul]

end HurwitzZeta

/-! ### 2. Prime-modulus Gauss-sum additive twist evaluation -/

namespace DirichletCharacter

/-- **Prime-modulus Gauss-sum additive twist evaluation**: for prime `p`, a Dirichlet character `χ`
modulo `p`, a unit shift `u : (ZMod p)ˣ`, and `n : ℕ`, summing `χ⁻¹ l * e_p(u * n * l⁻¹)` over
`l : (ZMod p)ˣ` yields `φ(p) * 1_{χ = 1}` when `p ∣ n` and `χ⁻¹ u * gaussSum χ e_p * χ⁻¹ n` when
`¬ p ∣ n`. -/
theorem sum_units_inv_mul_stdAddChar_inv {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    [Decidable (χ = 1)] (u : (ZMod p)ˣ) (n : ℕ) :
    ∑ l : (ZMod p)ˣ, χ⁻¹ (l : ZMod p) *
        ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      if p ∣ n then (if χ = 1 then (p.totient : ℂ) else 0)
      else χ⁻¹ (u : ZMod p) * gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod p) := by
  have hreindex :
      ∑ l : (ZMod p)ˣ, χ⁻¹ (l : ZMod p) *
          ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) =
        ∑ m : (ZMod p)ˣ, χ (m : ZMod p) *
          ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * (m : ZMod p)) := by
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun l ↦ ?_
    simp only [Equiv.inv_apply]
    congr 1
    have hprod : χ⁻¹ (l : ZMod p) * χ⁻¹ ((l⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      χ⁻¹ (l : ZMod p)
          = χ⁻¹ (l : ZMod p) * (χ⁻¹ ((l⁻¹ : (ZMod p)ˣ) : ZMod p) *
              χ ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply l⁻¹.isUnit, mul_one]
      _ = (χ⁻¹ (l : ZMod p) * χ⁻¹ ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) *
            χ ((l⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
      _ = χ ((l⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hprod, one_mul]
  have hsum_units (f : ZMod p → ℂ) (hf0 : f 0 = 0) :
      ∑ m : (ZMod p)ˣ, f (m : ZMod p) = ∑ x : ZMod p, f x := by
    classical
    rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
      Finset.sum_insert (Finset.notMem_erase _ _), hf0, zero_add]
    refine Finset.sum_nbij' (fun m ↦ (m : ZMod p))
      (fun x ↦ if hx : x = 0 then 1 else Units.mk0 x hx)
      (fun m _ ↦ Finset.mem_erase.mpr ⟨m.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun m _ ↦ by simp [m.ne_zero])
      (fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]) (fun _ _ ↦ rfl)
  rw [hreindex]
  by_cases hn : p ∣ n
  · rw [ite_eq_left hn]
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hn
    simp_rw [hn0, mul_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    by_cases hχ : χ = 1
    · subst hχ; rw [ite_eq_left rfl]; simp [MulChar.one_apply, ZMod.card_units_eq_totient]
    · rw [ite_eq_right hχ, hsum_units _ (MulChar.map_nonunit _ not_isUnit_zero)]
      exact χ.sum_eq_zero_of_ne_one hχ
  · rw [ite_eq_right hn,
      hsum_units (fun x : ZMod p ↦ χ x * ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * x))
        (by rw [MulChar.map_nonunit _ not_isUnit_zero, zero_mul])]
    let w : (ZMod p)ˣ := u * Units.mk0 (n : ZMod p) (mt (ZMod.natCast_eq_zero_iff n p).mp hn)
    have hw : (w : ZMod p) = (u : ZMod p) * (n : ZMod p) := rfl
    have hg : ∑ x : ZMod p, χ x * ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * x) =
        gaussSum χ (ZMod.stdAddChar.mulShift (w : ZMod p)) := by
      simp only [gaussSum, AddChar.mulShift_apply, hw]
    rw [hg, gaussSum_mulShift_eq, hw, map_mul]; ring

/-- Sign-shift specialization of `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv`: for
`u = 1` or `u = -1`, `χ⁻¹ u = χ u`. -/
theorem sum_units_inv_mul_stdAddChar_inv_sign {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    [Decidable (χ = 1)] {u : (ZMod p)ˣ} (hu : u = 1 ∨ u = -1) (n : ℕ) :
    ∑ l : (ZMod p)ˣ, χ⁻¹ (l : ZMod p) *
        ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      if p ∣ n then (if χ = 1 then (p.totient : ℂ) else 0)
      else χ (u : ZMod p) * gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod p) := by
  rw [sum_units_inv_mul_stdAddChar_inv]
  have hsign : χ⁻¹ (u : ZMod p) = χ (u : ZMod p) := by
    rcases hu with rfl | rfl
    · simp
    · rw [Units.val_neg, Units.val_one]
      calc
        χ⁻¹ (-1 : ZMod p) = χ⁻¹ (-1 : ZMod p) * (χ (-1 : ZMod p) * χ (-1 : ZMod p)) := by
          rw [χ.apply_neg_one_mul_self, mul_one]
        _ = (χ⁻¹ (-1 : ZMod p) * χ (-1 : ZMod p)) * χ (-1 : ZMod p) := by ring
        _ = χ (-1 : ZMod p) := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg, one_mul]
  rw [hsign]

/-- Principal-character specialization of `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv`:
for prime `p`, the principal character twist evaluates to Ramanujan's sum `φ(p)` if `p ∣ n` and
`-1` otherwise. -/
theorem sum_units_inv_mul_stdAddChar_inv_principal {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (n : ℕ) :
    ∑ l : (ZMod p)ˣ, (1 : DirichletCharacter ℂ p)⁻¹ (l : ZMod p) *
        ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      if p ∣ n then (p.totient : ℂ) else -1 := by
  classical
  rw [sum_units_inv_mul_stdAddChar_inv]
  by_cases hn : p ∣ n
  · simp [hn]
  · have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
    have hψ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
      simpa using ZMod.isPrimitive_stdAddChar p (a := 1) one_ne_zero
    rw [ite_eq_right hn, ite_eq_right hn, inv_one, MulChar.one_apply u.isUnit,
      MulChar.one_apply (IsUnit.mk0 (n : ZMod p) hn0), gaussSum_one_left hψ]
    norm_num

/-- Nonprincipal-character specialization of `DirichletCharacter.sum_units_inv_mul_stdAddChar_inv`:
when `χ ≠ 1` modulo prime `p`, both divisibility cases unify to
`χ⁻¹ u * gaussSum χ ZMod.stdAddChar * χ⁻¹ n` for every `n : ℕ`. -/
theorem sum_units_inv_mul_stdAddChar_inv_ne_one {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (u : (ZMod p)ˣ) (n : ℕ) :
    ∑ l : (ZMod p)ˣ, χ⁻¹ (l : ZMod p) *
        ZMod.stdAddChar ((u : ZMod p) * (n : ZMod p) * ((l⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      χ⁻¹ (u : ZMod p) * gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod p) := by
  classical
  rw [sum_units_inv_mul_stdAddChar_inv]
  by_cases hn : p ∣ n
  · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hn
    have h0 : χ⁻¹ (0 : ZMod p) = 0 := MulChar.map_nonunit _ not_isUnit_zero
    rw [ite_eq_left hn, ite_eq_right hχ, hn0, h0, mul_zero]
  · rw [ite_eq_right hn]

/-! ### 3. Functional-equation fourth-moment reduction for primitive Dirichlet $L$-functions -/

private lemma gammaFactor_inv_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ⁻¹.gammaFactor s = χ.gammaFactor s := by
  classical simp only [gammaFactor, even_inv_iff]

/-- For primitive `χ` of level `N ≠ 1` and every `s : ℂ`, `LFunction χ⁻¹ s` equals
`N ^ (1/2 - s) * rootNumber χ⁻¹ * (completedLFunction χ (1 - s) / χ.gammaFactor s)` with
`rootNumber χ⁻¹` expanded explicitly in terms of `gaussSum χ⁻¹ ZMod.stdAddChar` and the parity of
`χ`. -/
theorem IsPrimitive.LFunction_inv_eq_completedLFunction_one_sub {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} [Decidable χ.Even] (hχ : χ.IsPrimitive) (s : ℂ) :
    LFunction χ⁻¹ s =
      (N : ℂ) ^ (1 / 2 - s) *
        (gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) /
          (N : ℂ) ^ (1 / 2 : ℂ)) *
        (completedLFunction χ (1 - s) / χ.gammaFactor s) := by
  have hfe := hχ.inv.completedLFunction_one_sub (1 - s)
  have hexp : 1 - s - (1 / 2 : ℂ) = 1 / 2 - s := by ring
  have hroot : rootNumber χ⁻¹ =
      gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) /
        (N : ℂ) ^ (1 / 2 : ℂ) := by
    rw [rootNumber]; congr 3
    by_cases he : χ.Even <;> simp [even_inv_iff, he]
  rw [sub_sub_cancel, inv_inv, hexp, hroot] at hfe
  rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor s (.inr hN), gammaFactor_inv_eq, hfe,
    mul_div_assoc]

/-- **Asymmetric uncompleted functional equation for `LFunction χ⁻¹ s`**: for primitive `χ` of
level `N ≠ 1` and `s : ℂ` away from the poles of both `χ.gammaFactor s` and
`χ.gammaFactor (1 - s)`, `LFunction χ⁻¹ s` is expressed directly in terms of `LFunction χ (1 - s)`
and the ratio `χ.gammaFactor (1 - s) / χ.gammaFactor s`. -/
theorem IsPrimitive.LFunction_inv_eq_of_functionalEq {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} [Decidable χ.Even] (hχ : χ.IsPrimitive) {s : ℂ}
    (hΓ : χ.gammaFactor s ≠ 0) (hΓ₁ : χ.gammaFactor (1 - s) ≠ 0) :
    LFunction χ⁻¹ s =
      (N : ℂ) ^ (1 / 2 - s) *
        (gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) /
          (N : ℂ) ^ (1 / 2 : ℂ)) *
        (χ.gammaFactor (1 - s) / χ.gammaFactor s) *
        LFunction χ (1 - s) := by
  apply mul_left_cancel₀ hΓ
  have hcomp_inv : χ.gammaFactor s * LFunction χ⁻¹ s = completedLFunction χ⁻¹ s := by
    rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor s (.inr hN), gammaFactor_inv_eq,
      mul_div_cancel₀ _ hΓ]
  have hcomp : completedLFunction χ (1 - s) = χ.gammaFactor (1 - s) * LFunction χ (1 - s) := by
    rw [χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inr hN), mul_div_cancel₀ _ hΓ₁]
  have hmul : χ.gammaFactor s * (χ.gammaFactor (1 - s) / χ.gammaFactor s) =
      χ.gammaFactor (1 - s) := mul_div_cancel₀ _ hΓ
  have hfe := congrArg (χ.gammaFactor s * ·) (hχ.LFunction_inv_eq_completedLFunction_one_sub hN s)
  rw [hcomp_inv, mul_left_comm, mul_div_cancel₀ _ hΓ, hcomp] at hfe
  rw [hcomp_inv, hfe]
  linear_combination -(N : ℂ) ^ (1 / 2 - s) *
    (gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) /
      (N : ℂ) ^ (1 / 2 : ℂ)) * LFunction χ (1 - s) * hmul

/-- Critical-strip specialization of `IsPrimitive.LFunction_inv_eq_of_functionalEq`: for
`0 < s.re < 1`, both gamma factors are automatically nonzero. -/
theorem IsPrimitive.LFunction_inv_eq_of_re_mem_Ioo {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} [Decidable χ.Even] (hχ : χ.IsPrimitive) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    LFunction χ⁻¹ s =
      (N : ℂ) ^ (1 / 2 - s) *
        (gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) /
          (N : ℂ) ^ (1 / 2 : ℂ)) *
        (χ.gammaFactor (1 - s) / χ.gammaFactor s) *
        LFunction χ (1 - s) :=
  hχ.LFunction_inv_eq_of_functionalEq hN (χ.gammaFactor_ne_zero_of_re_pos hs₀)
    (χ.gammaFactor_ne_zero_of_re_pos (by simp; linarith))

private lemma cpow_half_sub_mul_div_cpow_half {N : ℕ} [NeZero N] (s : ℂ) :
    (N : ℂ) ^ (1 / 2 - s) * ((N : ℂ) / (N : ℂ) ^ (1 / 2 : ℂ)) = (N : ℂ) ^ (1 - s) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  conv_lhs => enter [2, 1]; rw [← Complex.cpow_one (N : ℂ)]
  rw [← Complex.cpow_sub _ _ hN0, ← Complex.cpow_add _ _ hN0]; congr 1; ring

/-- **Even primitive fourth-moment reduction**: for an even primitive Dirichlet character `χ` of
level `N ≠ 1` and `s : ℂ` with `Complex.Gammaℝ s ≠ 0`,
`g(χ) L(1 - s, χ) L(s, χ⁻¹)^3 = N^(1 - s) (Γ_ℝ(1 - s) / Γ_ℝ(s)) L(1 - s, χ)^2 L(s, χ⁻¹)^2`. -/
theorem IsPrimitive.gaussSum_mul_LFunction_one_sub_mul_cube_even {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (heven : χ.Even) {s : ℂ}
    (hΓ : Complex.Gammaℝ s ≠ 0) :
    gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3 =
      (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) *
        LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by
  classical
  by_cases hΓ₁ : Complex.Gammaℝ (1 - s) = 0
  · obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓ₁
    have hL0 : LFunction χ (1 - s) = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, mul_zero, neg_zero] at hn
        rw [hn, LFunction, ZMod.LFunction_apply_zero_of_even heven.to_fun, χ.map_zero' hN,
          neg_zero, zero_div]
      · have : NeZero n := ⟨hn0⟩; rw [hn]; exact heven.LFunction_neg_two_mul_nat n
    simp [hL0]
  · have hΓ_fac : χ.gammaFactor s ≠ 0 := by rwa [heven.gammaFactor_def]
    have hΓ₁_fac : χ.gammaFactor (1 - s) ≠ 0 := by rwa [heven.gammaFactor_def]
    have hfe := hχ.LFunction_inv_eq_of_functionalEq hN hΓ_fac hΓ₁_fac
    rw [heven.gammaFactor_def, heven.gammaFactor_def, ite_eq_left heven, pow_zero, div_one] at hfe
    have hg := gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
      (ZMod.isPrimitive_stdAddChar N)
    rw [heven, one_mul, ZMod.card] at hg
    calc
      gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3
          = (gaussSum χ ZMod.stdAddChar * LFunction χ⁻¹ s) * LFunction χ (1 - s) *
              LFunction χ⁻¹ s ^ 2 := by ring
      _ = ((N : ℂ) ^ (1 / 2 - s) *
            ((gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) /
              (N : ℂ) ^ (1 / 2 : ℂ))) *
            (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) *
            LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by nth_rw 1 [hfe]; ring
      _ = (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) *
            LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by
          rw [hg, cpow_half_sub_mul_div_cpow_half]

/-- **Odd primitive fourth-moment reduction**: for an odd primitive Dirichlet character `χ` of
level `N ≠ 1` and `s : ℂ` with `Complex.Gammaℝ (s + 1) ≠ 0`,
`g(χ) L(1 - s, χ) L(s, χ⁻¹)^3 = I * N^(1 - s) (Γ_ℝ(2 - s) / Γ_ℝ(1 + s)) L(1 - s, χ)^2 L(s, χ⁻¹)^2`,
with the factor `+Complex.I` arising from `χ(-1) / I = -1 / I = I`. -/
theorem IsPrimitive.gaussSum_mul_LFunction_one_sub_mul_cube_odd {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) {s : ℂ}
    (hΓ : Complex.Gammaℝ (s + 1) ≠ 0) :
    gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3 =
      Complex.I * (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (1 + s)) *
        LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by
  classical
  have h2s : 1 - s + 1 = 2 - s := by ring
  have h1s : s + 1 = 1 + s := add_comm s 1
  by_cases hΓ₁ : Complex.Gammaℝ (2 - s) = 0
  · obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓ₁
    have h1sub : 1 - s = -(2 * (n : ℂ)) - 1 := by linear_combination hn
    simp [h1sub, hodd.LFunction_neg_two_mul_nat_sub_one n]
  · have hΓ_fac : χ.gammaFactor s ≠ 0 := by rwa [hodd.gammaFactor_def]
    have hΓ₁_fac : χ.gammaFactor (1 - s) ≠ 0 := by rwa [hodd.gammaFactor_def, h2s]
    have hfe := hχ.LFunction_inv_eq_of_functionalEq hN hΓ_fac hΓ₁_fac
    rw [hodd.gammaFactor_def, hodd.gammaFactor_def, h2s, h1s, ite_eq_right (Odd.not_even χ hodd),
      pow_one] at hfe
    have hg := gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
      (ZMod.isPrimitive_stdAddChar N)
    rw [hodd, ZMod.card] at hg
    have hI : (-1 : ℂ) / Complex.I = Complex.I := by
      rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
    calc
      gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3
          = (gaussSum χ ZMod.stdAddChar * LFunction χ⁻¹ s) * LFunction χ (1 - s) *
              LFunction χ⁻¹ s ^ 2 := by ring
      _ = ((N : ℂ) ^ (1 / 2 - s) *
            ((gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) / Complex.I /
              (N : ℂ) ^ (1 / 2 : ℂ))) *
            (Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (1 + s)) *
            LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by nth_rw 1 [hfe]; ring
      _ = ((-1 : ℂ) / Complex.I) *
            ((N : ℂ) ^ (1 / 2 - s) * ((N : ℂ) / (N : ℂ) ^ (1 / 2 : ℂ))) *
            (Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (1 + s)) *
            LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by rw [hg]; ring
      _ = Complex.I * (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (1 + s)) *
            LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 := by
          rw [hI, cpow_half_sub_mul_div_cpow_half]

/-! #### Critical-line modulus identities (`Re(s) = 1 / 2`) -/

private lemma one_sub_eq_conj_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) : 1 - s = conj s := by
  apply Complex.ext; · simp [hs]; ring
  · simp

private lemma ne_one_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) : s ≠ 1 := by
  intro h; rw [h] at hs; norm_num at hs

/-- On the critical line `s.re = 1 / 2`, `LFunction χ⁻¹ (1 - s) * LFunction χ s = ‖LFunction χ s‖^2`
for every Dirichlet character `χ` (including the principal character). -/
theorem LFunction_inv_one_sub_mul_LFunction_eq_normSq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = 1 / 2) :
    LFunction χ⁻¹ (1 - s) * LFunction χ s = ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 2 := by
  rw [one_sub_eq_conj_of_re_eq_half hs, χ.LFunction_inv_conj (.inl (ne_one_of_re_eq_half hs)),
    mul_comm, Complex.mul_conj']

/-- On the critical line `s.re = 1 / 2`,
`LFunction χ (1 - s) * LFunction χ⁻¹ s = ‖LFunction χ⁻¹ s‖^2`. -/
theorem LFunction_one_sub_mul_LFunction_inv_eq_normSq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = 1 / 2) :
    LFunction χ (1 - s) * LFunction χ⁻¹ s = ((‖LFunction χ⁻¹ s‖ : ℝ) : ℂ) ^ 2 := by
  simpa only [inv_inv] using LFunction_inv_one_sub_mul_LFunction_eq_normSq χ⁻¹ hs

/-- On the critical line `s.re = 1 / 2`,
`LFunction χ⁻¹ (1 - s)^2 * LFunction χ s^2 = ‖LFunction χ s‖^4`. -/
theorem LFunction_inv_one_sub_sq_mul_LFunction_sq_eq_norm_pow_four {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = 1 / 2) :
    LFunction χ⁻¹ (1 - s) ^ 2 * LFunction χ s ^ 2 = ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4 := by
  rw [show LFunction χ⁻¹ (1 - s) ^ 2 * LFunction χ s ^ 2 =
      (LFunction χ⁻¹ (1 - s) * LFunction χ s) ^ 2 by ring,
    LFunction_inv_one_sub_mul_LFunction_eq_normSq χ hs]
  ring

/-- On the critical line `s.re = 1 / 2`,
`LFunction χ (1 - s)^2 * LFunction χ⁻¹ s^2 = ‖LFunction χ⁻¹ s‖^4`. -/
theorem LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = 1 / 2) :
    LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 = ((‖LFunction χ⁻¹ s‖ : ℝ) : ℂ) ^ 4 := by
  simpa only [inv_inv] using LFunction_inv_one_sub_sq_mul_LFunction_sq_eq_norm_pow_four χ⁻¹ hs

/-- For a quadratic (real) Dirichlet character `χ` on the critical line `s.re = 1 / 2`,
`LFunction χ (1 - s)^2 * LFunction χ⁻¹ s^2 = ‖LFunction χ s‖^4`. -/
theorem LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four_of_isQuadratic {N : ℕ}
    [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsQuadratic) {s : ℂ} (hs : s.re = 1 / 2) :
    LFunction χ (1 - s) ^ 2 * LFunction χ⁻¹ s ^ 2 = ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4 := by
  rw [LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four χ hs, hχ.inv]

private lemma sum_filter_inv_eq {N : ℕ} {P : DirichletCharacter ℂ N → Prop} [DecidablePred P]
    (hP : ∀ χ, P χ → P χ⁻¹) (f : DirichletCharacter ℂ N → ℂ) :
    ∑ χ ∈ Finset.univ.filter P, f χ⁻¹ = ∑ χ ∈ Finset.univ.filter P, f χ :=
  Finset.sum_nbij' (fun χ ↦ χ⁻¹) (fun χ ↦ χ⁻¹)
    (fun χ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP χ (Finset.mem_filter.mp h).2⟩)
    (fun χ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP χ (Finset.mem_filter.mp h).2⟩)
    (fun _ _ ↦ inv_inv _) (fun _ _ ↦ inv_inv _) (fun _ _ ↦ rfl)

/-- **Summed critical-line fourth-moment reduction for even primitive Dirichlet $L$-functions**:
for `N ≠ 1` and `s.re = 1 / 2`, reindexing `χ ↦ χ⁻¹` replaces `‖L(s, χ⁻¹)‖^4` by `‖L(s, χ)‖^4`. -/
theorem sum_isPrimitive_even_gaussSum_mul_LFunction_one_sub_mul_cube {N : ℕ} [NeZero N]
    [DecidablePred fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Even]
    (hN : N ≠ 1) {s : ℂ} (hs : s.re = 1 / 2) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Even),
        gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3 =
      (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Even),
          ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4 := by
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  conv_rhs =>
    rw [← sum_filter_inv_eq (fun χ ⟨hp, he⟩ ↦ ⟨hp.inv, (even_inv_iff χ).mpr he⟩)
      (fun χ ↦ ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4), Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ_mem ↦ ?_
  obtain ⟨hprim, heven⟩ := (Finset.mem_filter.mp hχ_mem).2
  rw [hprim.gaussSum_mul_LFunction_one_sub_mul_cube_even hN heven hΓ, mul_assoc,
    LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four χ hs]

/-- **Summed critical-line fourth-moment reduction for odd primitive Dirichlet $L$-functions**:
for `N ≠ 1` and `s.re = 1 / 2`, reindexing `χ ↦ χ⁻¹` replaces `‖L(s, χ⁻¹)‖^4` by `‖L(s, χ)‖^4`. -/
theorem sum_isPrimitive_odd_gaussSum_mul_LFunction_one_sub_mul_cube {N : ℕ} [NeZero N]
    [DecidablePred fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Odd]
    (hN : N ≠ 1) {s : ℂ} (hs : s.re = 1 / 2) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Odd),
        gaussSum χ ZMod.stdAddChar * LFunction χ (1 - s) * LFunction χ⁻¹ s ^ 3 =
      Complex.I * (N : ℂ) ^ (1 - s) * (Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (1 + s)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N ↦ χ.IsPrimitive ∧ χ.Odd),
          ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4 := by
  have hΓ : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs]; linarith)
  have hodd_inv (χ : DirichletCharacter ℂ N) (ho : χ.Odd) : χ⁻¹.Odd :=
    χ⁻¹.even_or_odd.resolve_left fun he ↦ Odd.not_even χ ho ((even_inv_iff χ).mp he)
  conv_rhs =>
    rw [← sum_filter_inv_eq (fun χ ⟨hp, ho⟩ ↦ ⟨hp.inv, hodd_inv χ ho⟩)
      (fun χ ↦ ((‖LFunction χ s‖ : ℝ) : ℂ) ^ 4), Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ_mem ↦ ?_
  obtain ⟨hprim, hodd⟩ := (Finset.mem_filter.mp hχ_mem).2
  rw [hprim.gaussSum_mul_LFunction_one_sub_mul_cube_odd hN hodd hΓ, mul_assoc,
    LFunction_one_sub_sq_mul_LFunction_inv_sq_eq_norm_pow_four χ hs]

end DirichletCharacter

/-- **Critical-line fourth-moment functional-equation identity for the Riemann zeta function**:
for `s : ℂ` with `s.re = 1 / 2`,
`riemannZeta (1 - s) * riemannZeta s ^ 3 = (Gammaℝ (1 - s) / Gammaℝ s) * ‖riemannZeta s‖^4`. -/
theorem riemannZeta_one_sub_mul_cube_eq_norm_pow_four {s : ℂ} (hs : s.re = 1 / 2) :
    riemannZeta (1 - s) * riemannZeta s ^ 3 =
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) * ((‖riemannZeta s‖ : ℝ) : ℂ) ^ 4 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h1s0 : 1 - s ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp [hs] at hre; norm_num at hre
  have hΓs : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hΓ1s : Complex.Gammaℝ (1 - s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs]; linarith)
  have hfe : riemannZeta s = (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) * riemannZeta (1 - s) := by
    have heq := completedRiemannZeta_one_sub s
    rw [show completedRiemannZeta (1 - s) = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) by
          rw [riemannZeta_def_of_ne_zero h1s0, mul_div_cancel₀ _ hΓ1s],
      show completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s by
          rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hΓs]] at heq
    have hmul : Complex.Gammaℝ s * (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) =
        Complex.Gammaℝ (1 - s) := mul_div_cancel₀ _ hΓs
    exact mul_left_cancel₀ hΓs (by linear_combination -heq - riemannZeta (1 - s) * hmul)
  have hnorm : riemannZeta (1 - s) ^ 2 * riemannZeta s ^ 2 = ((‖riemannZeta s‖ : ℝ) : ℂ) ^ 4 := by
    simpa only [inv_one, DirichletCharacter.LFunction_modOne_eq] using
      DirichletCharacter.LFunction_inv_one_sub_sq_mul_LFunction_sq_eq_norm_pow_four
        (1 : DirichletCharacter ℂ 1) hs
  calc
    riemannZeta (1 - s) * riemannZeta s ^ 3
        = riemannZeta (1 - s) * riemannZeta s * riemannZeta s ^ 2 := by ring
    _ = (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) *
          (riemannZeta (1 - s) ^ 2 * riemannZeta s ^ 2) := by nth_rw 1 [hfe]; ring
    _ = (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) * ((‖riemannZeta s‖ : ℝ) : ℂ) ^ 4 := by
        rw [hnorm]

namespace DirichletCharacter

/-! ### 4. Concrete odd primitive witness modulo `3` -/

private lemma zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-- The unique odd (quadratic, primitive) complex Dirichlet character modulo `3`, sending `0 ↦ 0`,
`1 ↦ 1`, and `2 ↦ -1`. -/
noncomputable def oddCharModThree : DirichletCharacter ℂ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rcases zmod_three_cases x with rfl | rfl | rfl <;>
      rcases zmod_three_cases y with rfl | rfl | rfl <;> simp [h20, h21, h22]
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [ite_eq_left (Classical.not_not.mp (mt isUnit_iff_ne_zero.mpr hx))]

/-- Definitional unfolding of `DirichletCharacter.oddCharModThree` on `ZMod 3`. -/
theorem oddCharModThree_def (x : ZMod 3) :
    oddCharModThree x = if x = 0 then 0 else if x = 1 then 1 else -1 := rfl

/-- Pointwise evaluation formula for `DirichletCharacter.oddCharModThree`. -/
theorem oddCharModThree_apply (x : ZMod 3) :
    oddCharModThree x = if x = 0 then 0 else if x = 1 then 1 else -1 := rfl

@[simp, grind =]
theorem oddCharModThree_two : oddCharModThree 2 = -1 := by
  rw [oddCharModThree_def]; simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- `oddCharModThree` is an odd Dirichlet character (`oddCharModThree (-1) = -1`). -/
theorem odd_oddCharModThree : oddCharModThree.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 3) = 2 by decide, oddCharModThree_two]

/-- `oddCharModThree` is nonprincipal (`oddCharModThree ≠ 1`). -/
theorem oddCharModThree_ne_one : oddCharModThree ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ (-1)) h
  rw [odd_oddCharModThree, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

/-- `oddCharModThree` is a primitive Dirichlet character of conductor `3`. -/
theorem isPrimitive_oddCharModThree : oddCharModThree.IsPrimitive := by
  rw [isPrimitive_def]
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three oddCharModThree.conductor
      oddCharModThree.conductor_dvd_level with hc | hc
  · exact False.elim (oddCharModThree_ne_one (eq_one_iff_conductor_eq_one.mpr hc))
  · exact hc

/-- `oddCharModThree` is a quadratic (`{0, 1, -1}`-valued) Dirichlet character. -/
theorem isQuadratic_oddCharModThree : oddCharModThree.IsQuadratic := by
  intro x
  rcases zmod_three_cases x with rfl | rfl | rfl
  · left; exact oddCharModThree.map_zero' (by decide)
  · right; left; exact map_one oddCharModThree
  · right; right; exact oddCharModThree_two

@[simp, grind =]
theorem oddCharModThree_inv : oddCharModThree⁻¹ = oddCharModThree :=
  isQuadratic_oddCharModThree.inv

/-- Every odd complex Dirichlet character modulo `3` equals `oddCharModThree`. -/
theorem eq_oddCharModThree_of_odd {χ : DirichletCharacter ℂ 3} (hχ : χ.Odd) :
    χ = oddCharModThree := by
  apply MulChar.ext'; intro x
  rcases zmod_three_cases x with rfl | rfl | rfl
  · rw [χ.map_zero' (by decide), oddCharModThree.map_zero' (by decide)]
  · simp
  · rw [oddCharModThree_two, show (2 : ZMod 3) = -1 by decide]; exact hχ

@[simp, grind =]
theorem odd_iff_eq_oddCharModThree (χ : DirichletCharacter ℂ 3) :
    χ.Odd ↔ χ = oddCharModThree :=
  ⟨eq_oddCharModThree_of_odd, fun h ↦ h ▸ odd_oddCharModThree⟩

/-- The finite set of odd complex Dirichlet characters modulo `3` is `{oddCharModThree}`. -/
theorem filter_odd_modThree
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop)] :
    Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop) =
      {oddCharModThree} := by
  ext χ; simp [odd_iff_eq_oddCharModThree]

/-- Hypothesis-sharpness witness for `IsPrimitive.LFunction_inv_eq_of_functionalEq`: at `s = 2`,
`oddCharModThree.gammaFactor 2 ≠ 0`, yet `oddCharModThree.gammaFactor (1 - 2) = 0` and
`LFunction oddCharModThree (1 - 2) = 0`, so the uncompleted functional-equation RHS vanishes
whereas `LFunction oddCharModThree⁻¹ 2 ≠ 0`. -/
theorem oddCharModThree_LFunction_inv_two_ne_rhs [Decidable oddCharModThree.Even] :
    oddCharModThree.gammaFactor 2 ≠ 0 ∧
      LFunction oddCharModThree⁻¹ 2 ≠
        (3 : ℂ) ^ ((1 : ℂ) / 2 - 2) *
          (gaussSum oddCharModThree⁻¹ ZMod.stdAddChar /
            Complex.I ^ (if oddCharModThree.Even then 0 else 1) / (3 : ℂ) ^ (1 / 2 : ℂ)) *
          (oddCharModThree.gammaFactor (1 - 2) / oddCharModThree.gammaFactor 2) *
          LFunction oddCharModThree (1 - 2) := by
  refine ⟨oddCharModThree.gammaFactor_ne_zero_of_re_pos (by norm_num), ?_⟩
  have h1sub : (1 : ℂ) - 2 = -(2 * (0 : ℕ)) - 1 := by norm_num
  rw [show LFunction oddCharModThree (1 - 2) = 0 by
      rw [h1sub]; exact odd_oddCharModThree.LFunction_neg_two_mul_nat_sub_one 0,
    mul_zero]
  exact LFunction_ne_zero_of_one_le_re oddCharModThree⁻¹
    (.inl (inv_ne_one.mpr oddCharModThree_ne_one)) (by norm_num)

/-- At `s = 1`, `gaussSum oddCharModThree e_3 * LFunction oddCharModThree 0 *
LFunction oddCharModThree⁻¹ 1 ^ 3` is strictly nonzero. -/
theorem oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_zero :
    gaussSum oddCharModThree ZMod.stdAddChar * LFunction oddCharModThree 0 *
      LFunction oddCharModThree⁻¹ 1 ^ 3 ≠ 0 := by
  have hg : gaussSum oddCharModThree ZMod.stdAddChar ≠ 0 :=
    gaussSum_ne_zero_of_isPrimitive isPrimitive_oddCharModThree (ZMod.isPrimitive_stdAddChar 3)
  have hL0 : LFunction oddCharModThree 0 ≠ 0 := by
    intro h0
    have hiff :=
      (LFunction_eq_zero_iff_of_re_nonpos isPrimitive_oddCharModThree (s := 0) (by simp)).mp h0
    have hγ0 : oddCharModThree.gammaFactor 0 ≠ 0 := by
      rw [odd_oddCharModThree.gammaFactor_def, zero_add]
      exact Complex.Gammaℝ_ne_zero_of_re_pos zero_lt_one
    exact hγ0 hiff.1
  have hL1 : LFunction oddCharModThree⁻¹ 1 ≠ 0 :=
    LFunction_ne_zero_of_one_le_re oddCharModThree⁻¹
      (.inl (inv_ne_one.mpr oddCharModThree_ne_one)) (by simp)
  exact mul_ne_zero (mul_ne_zero hg hL0) (pow_ne_zero 3 hL1)

/-- Exact odd fourth-moment evaluation for `oddCharModThree` at `s = 1` with the `+Complex.I`
sign. -/
theorem oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube :
    gaussSum oddCharModThree ZMod.stdAddChar * LFunction oddCharModThree 0 *
        LFunction oddCharModThree⁻¹ 1 ^ 3 =
      Complex.I * (3 : ℂ) ^ (1 - (1 : ℂ)) *
        (Complex.Gammaℝ (2 - 1) / Complex.Gammaℝ (1 + 1)) *
        LFunction oddCharModThree 0 ^ 2 * LFunction oddCharModThree⁻¹ 1 ^ 2 := by
  have hpos :=
    isPrimitive_oddCharModThree.gaussSum_mul_LFunction_one_sub_mul_cube_odd (by decide)
      odd_oddCharModThree (s := 1) (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hsub : (1 : ℂ) - 1 = 0 := sub_self 1
  nth_rw 1 [hsub] at hpos; nth_rw 2 [hsub] at hpos; exact hpos

/-- **Sign-sharpness witness at `N = 3, s = 1`**: the odd functional-equation fourth-moment
reduction requires `+Complex.I` and is provably unequal to the `-Complex.I` expression. -/
theorem oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_neg :
    gaussSum oddCharModThree ZMod.stdAddChar * LFunction oddCharModThree 0 *
        LFunction oddCharModThree⁻¹ 1 ^ 3 ≠
      -Complex.I * (3 : ℂ) ^ (1 - (1 : ℂ)) *
        (Complex.Gammaℝ (2 - 1) / Complex.Gammaℝ (1 + 1)) *
        LFunction oddCharModThree 0 ^ 2 * LFunction oddCharModThree⁻¹ 1 ^ 2 := by
  have hpos := oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube
  intro hneg
  exact oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_zero
    (by linear_combination (hpos + hneg) / 2)

/-- Summed odd fourth-moment evaluation modulo `3` at `s = 1` with the `+Complex.I` sign. -/
theorem sum_odd_modThree_gaussSum_mul_LFunction_zero_mul_cube
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop)] :
    ∑ χ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop),
        gaussSum χ ZMod.stdAddChar * LFunction χ 0 * LFunction χ⁻¹ 1 ^ 3 =
      Complex.I * (3 : ℂ) ^ (1 - (1 : ℂ)) *
        (Complex.Gammaℝ (2 - 1) / Complex.Gammaℝ (1 + 1)) *
        ∑ χ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop),
          LFunction χ 0 ^ 2 * LFunction χ⁻¹ 1 ^ 2 := by
  rw [filter_odd_modThree, Finset.sum_singleton, Finset.sum_singleton, ← mul_assoc]
  exact oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube

/-- Summed odd fourth-moment sign-sharpness witness modulo `3` at `s = 1`: the sum over odd
characters modulo `3` is strictly unequal to the negated `-Complex.I` expression. -/
theorem sum_odd_modThree_gaussSum_mul_LFunction_zero_mul_cube_ne_neg
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop)] :
    ∑ χ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop),
        gaussSum χ ZMod.stdAddChar * LFunction χ 0 * LFunction χ⁻¹ 1 ^ 3 ≠
      -Complex.I * (3 : ℂ) ^ (1 - (1 : ℂ)) *
        (Complex.Gammaℝ (2 - 1) / Complex.Gammaℝ (1 + 1)) *
        ∑ χ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ 3 → Prop),
          LFunction χ 0 ^ 2 * LFunction χ⁻¹ 1 ^ 2 := by
  rw [filter_odd_modThree, Finset.sum_singleton, Finset.sum_singleton, ← mul_assoc]
  exact oddCharModThree_gaussSum_mul_LFunction_zero_mul_cube_ne_neg

end DirichletCharacter
