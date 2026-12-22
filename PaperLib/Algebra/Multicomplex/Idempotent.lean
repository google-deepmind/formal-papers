module

public import PaperLib.Algebra.Multicomplex.Conjugation
public import Mathlib.RingTheory.Idempotents

/-!
# Multicomplex Idempotents, Canonical Decomposition, and Projections

This module develops the standard and canonical idempotent representations of the multicomplex
algebra `Multicomplex R n` over any commutative ring `R` in which `2` is invertible, together with
the specialization `R = ℝ` over `ℂ`:

- Standard idempotents `γ_{n+2} = ⅟2 • (1 + i_{n+1} i_{n+2})` (`Multicomplex.stdGamma`) and
  `γ'_{n+2} = ⅟2 • (1 - i_{n+1} i_{n+2})` (`Multicomplex.stdGammaConj`) in `Multicomplex R (n + 2)`,
  and the induced product splitting `Multicomplex.stdEquivProd`.
- Canonical idempotent family `Multicomplex.canonIdem` of `2 ^ n` pairwise orthogonal complete
  idempotents in `Multicomplex R (n + 1)`, its generating corner `Multicomplex.gammaProd`,
  its conjugation-group orbit characterization, and its invariance under `totalConj`.
- Canonical algebra isomorphism `Multicomplex.canonAlgEquiv` to `Fin (2 ^ n) → Multicomplex R 1`,
  and over `ℝ`, the `ℂ`-algebra isomorphism `Multicomplex.canonComplexEquiv`, projections
  `Multicomplex.projℂ`, `ℂ`-basis `Multicomplex.canonBasis`, and exact zero-divisor / unit
  characterizations.

## Main declarations

- `Multicomplex.stdGamma`, `Multicomplex.stdGammaConj`: standard idempotents of
  `Multicomplex R (n + 2)`.
- `Multicomplex.stdEquivProd`: `R`-algebra equivalence splitting `Multicomplex R (n + 2)` into
  `Multicomplex R (n + 1) × Multicomplex R (n + 1)`.
- `Multicomplex.canonIdem`, `Multicomplex.gammaProd`: canonical `2 ^ n` orthogonal idempotents
  and their generating element `Γ_{n+1}`.
- `Multicomplex.completeOrthogonalIdempotents_canonIdem`: proof that `canonIdem R n` is a
  complete orthogonal family of idempotents.
- `Multicomplex.range_canonIdem_eq_conjGroup_orbit`, `Multicomplex.canonIdem_injective`:
  orbit characterization under `conjGroup` and distinctness of the `2 ^ n` canonical idempotents.
- `Multicomplex.canonAlgEquiv`, `Multicomplex.canonComplexEquiv`, `Multicomplex.projℂ`,
  `Multicomplex.canonBasis`: canonical product decompositions and `ℂ`-projections.
- `Multicomplex.isZeroDivisor_iff_exists_projℂ_eq_zero`,
  `Multicomplex.isUnit_iff_forall_projℂ_ne_zero`, `Multicomplex.ringInverse_eq_sum_canonIdem`:
  zero-divisor criterion and inverse formula via projections.
- `Multicomplex.tricomplex_canonIdem_witness`: concrete non-degenerate witness in
  `Multicomplex ℝ 3`.

## References

* Derek Courchesne, Sébastien Tremblay, *Multicomplex Ideals, Modules and Hilbert Spaces*,
  arXiv:2405.04683 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Multicomplex

section StandardIdempotentDefs

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- Standard idempotent `γ_{n+2} = ⅟2 • (1 + i_{n+1} i_{n+2})` in `Multicomplex R (n + 2)`. -/
def stdGamma (n : ℕ) : Multicomplex R (n + 2) :=
  ⅟(2 : R) • (1 + unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1)))

/-- Conjugate standard idempotent `γ'_{n+2} = ⅟2 • (1 - i_{n+1} i_{n+2})` in
`Multicomplex R (n + 2)`. -/
def stdGammaConj (n : ℕ) : Multicomplex R (n + 2) :=
  ⅟(2 : R) • (1 - unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1)))

end StandardIdempotentDefs

section StandardIdempotentProps

variable {R : Type u} [CommRing R] [Invertible (2 : R)]

private lemma invOf_two_smul_add_self {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    ⅟(2 : R) • x + ⅟(2 : R) • x = x := by
  rw [← add_smul, ← two_mul, mul_invOf_self, one_smul]

omit [Invertible (2 : R)] in
private lemma stdGamma_prod_sq (n : ℕ) :
    (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) *
      (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) = 1 := by
  calc
    (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) *
        (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1)))
        = (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last n).castSucc) *
          (unit R (n + 2) (Fin.last (n + 1)) * unit R (n + 2) (Fin.last (n + 1))) := by ring
    _ = (-1) * (-1) := by rw [unit_mul_unit, unit_mul_unit]
    _ = 1 := by ring

/-- Explicit formula for `stdGamma R n`. -/
theorem stdGamma_def (n : ℕ) :
    stdGamma R n =
      ⅟(2 : R) • (1 + unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) :=
  rfl

/-- Explicit formula for `stdGammaConj R n`. -/
theorem stdGammaConj_def (n : ℕ) :
    stdGammaConj R n =
      ⅟(2 : R) • (1 - unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) :=
  rfl

/-- `stdGamma R n + stdGammaConj R n = 1`. -/
@[simp]
theorem stdGamma_add_stdGammaConj (n : ℕ) : stdGamma R n + stdGammaConj R n = 1 := by
  rw [stdGamma_def, stdGammaConj_def, ← smul_add, add_add_sub_cancel, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

/-- `stdGammaConj R n + stdGamma R n = 1`. -/
@[simp]
theorem stdGammaConj_add_stdGamma (n : ℕ) : stdGammaConj R n + stdGamma R n = 1 :=
  calc
    stdGammaConj R n + stdGamma R n = stdGamma R n + stdGammaConj R n := add_comm _ _
    _ = 1 := stdGamma_add_stdGammaConj n

/-- `1 - stdGamma R n = stdGammaConj R n`. -/
@[simp]
theorem one_sub_stdGamma (n : ℕ) : 1 - stdGamma R n = stdGammaConj R n :=
  sub_eq_of_eq_add (stdGammaConj_add_stdGamma n).symm

/-- `1 - stdGammaConj R n = stdGamma R n`. -/
@[simp]
theorem one_sub_stdGammaConj (n : ℕ) : 1 - stdGammaConj R n = stdGamma R n :=
  sub_eq_of_eq_add (stdGamma_add_stdGammaConj n).symm

/-- `stdGamma R n` and `stdGammaConj R n` are orthogonal: `γ_{n+2} * γ'_{n+2} = 0`. -/
@[simp]
theorem stdGamma_mul_stdGammaConj (n : ℕ) : stdGamma R n * stdGammaConj R n = 0 := by
  rw [stdGamma_def, stdGammaConj_def, smul_mul_smul_comm]
  have hzero :
      (1 + unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) *
        (1 - unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) = 0 := by
    calc
      (1 + unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) *
          (1 - unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1)))
          = 1 - (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) *
              (unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) := by ring
      _ = 1 - 1 := by rw [stdGamma_prod_sq]
      _ = 0 := sub_self 1
  rw [hzero, smul_zero]

/-- `stdGammaConj R n * stdGamma R n = 0`. -/
@[simp]
theorem stdGammaConj_mul_stdGamma (n : ℕ) : stdGammaConj R n * stdGamma R n = 0 := by
  rw [mul_comm, stdGamma_mul_stdGammaConj]

/-- `stdGamma R n` is idempotent. -/
theorem isIdempotentElem_stdGamma (n : ℕ) : IsIdempotentElem (stdGamma R n) := by
  rw [IsIdempotentElem]
  calc
    stdGamma R n * stdGamma R n = stdGamma R n * (stdGamma R n + stdGammaConj R n) := by
      rw [mul_add, stdGamma_mul_stdGammaConj, add_zero]
    _ = stdGamma R n := by rw [stdGamma_add_stdGammaConj, mul_one]

/-- `stdGammaConj R n` is idempotent. -/
theorem isIdempotentElem_stdGammaConj (n : ℕ) : IsIdempotentElem (stdGammaConj R n) := by
  rw [← one_sub_stdGamma]
  exact (isIdempotentElem_stdGamma n).one_sub

/-- `stdGamma R n * stdGamma R n = stdGamma R n`. -/
@[simp]
theorem stdGamma_mul_self (n : ℕ) : stdGamma R n * stdGamma R n = stdGamma R n :=
  (isIdempotentElem_stdGamma n).eq

/-- `stdGammaConj R n * stdGammaConj R n = stdGammaConj R n`. -/
@[simp]
theorem stdGammaConj_mul_self (n : ℕ) : stdGammaConj R n * stdGammaConj R n = stdGammaConj R n :=
  (isIdempotentElem_stdGammaConj n).eq

/-- Formula `i_{n+2} = -i_{n+1} * (γ_{n+2} - γ'_{n+2})`. -/
theorem omegaSucc_eq_sub_stdGamma (n : ℕ) :
    omegaSucc R (n + 1) =
      -(stepHom R (n + 1) (omegaSucc R n)) * (stdGamma R n - stdGammaConj R n) := by
  have hdiff :
      stdGamma R n - stdGammaConj R n =
        unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1)) := by
    rw [stdGamma_def, stdGammaConj_def, ← smul_sub]
    have hsub :
        (1 + unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) -
          (1 - unit R (n + 2) (Fin.last n).castSucc * unit R (n + 2) (Fin.last (n + 1))) =
          (2 : R) • (unit R (n + 2) (Fin.last n).castSucc *
            unit R (n + 2) (Fin.last (n + 1))) := by
      rw [two_smul]
      abel
    rw [hsub, smul_smul, invOf_mul_self, one_smul]
  rw [hdiff, unit_castSucc, unit_last, unit_last]
  calc
    omegaSucc R (n + 1) = -((-1 : Multicomplex R (n + 2)) * omegaSucc R (n + 1)) := by ring
    _ = -((stepHom R (n + 1) (omegaSucc R n) * stepHom R (n + 1) (omegaSucc R n)) *
          omegaSucc R (n + 1)) := by
        rw [← map_mul, omegaSucc_mul_omegaSucc, map_neg, map_one]
    _ = -stepHom R (n + 1) (omegaSucc R n) *
          (stepHom R (n + 1) (omegaSucc R n) * omegaSucc R (n + 1)) := by ring

/-- Action of principal conjugations on `stdGamma R n`. -/
@[simp]
theorem conj_stdGamma (n : ℕ) (j : Fin (n + 2)) :
    conj R (n + 2) j (stdGamma R n) =
      if j = Fin.last (n + 1) ∨ j = (Fin.last n).castSucc then stdGammaConj R n
      else stdGamma R n := by
  rw [stdGamma_def, stdGammaConj_def, map_smul, map_add, map_one, map_mul, conj_unit, conj_unit]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · have hne : (Fin.last (n + 1) : Fin (n + 2)) ≠ (Fin.last n).castSucc :=
      (Fin.castSucc_ne_last _).symm
    simp [hne, sub_eq_add_neg]
  · refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [hne, sub_eq_add_neg]
    · have h1 : m.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        fun h ↦ (Fin.castSucc_ne_last m) (Fin.castSucc_inj.mp h)
      have h2 : m.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [h1, h2]

/-- Action of principal conjugations on `stdGammaConj R n`. -/
@[simp]
theorem conj_stdGammaConj (n : ℕ) (j : Fin (n + 2)) :
    conj R (n + 2) j (stdGammaConj R n) =
      if j = Fin.last (n + 1) ∨ j = (Fin.last n).castSucc then stdGamma R n
      else stdGammaConj R n := by
  rw [← one_sub_stdGamma, map_sub, map_one, conj_stdGamma]
  split_ifs <;> simp

/-- `totalConj R (n + 2)` fixes `stdGamma R n`. -/
@[simp]
theorem totalConj_stdGamma (n : ℕ) : totalConj R (n + 2) (stdGamma R n) = stdGamma R n := by
  rw [stdGamma_def, map_smul, map_add, map_one, map_mul, totalConj_unit, totalConj_unit,
    neg_mul_neg]

/-- `totalConj R (n + 2)` fixes `stdGammaConj R n`. -/
@[simp]
theorem totalConj_stdGammaConj (n : ℕ) :
    totalConj R (n + 2) (stdGammaConj R n) = stdGammaConj R n := by
  rw [← one_sub_stdGamma, map_sub, map_one, totalConj_stdGamma]

end StandardIdempotentProps

section StandardIdempotentSplit

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- Standard idempotent splitting of `Multicomplex R (n + 2)` as an `R`-algebra equivalence
with `Multicomplex R (n + 1) × Multicomplex R (n + 1)`. -/
def stdEquivProd (n : ℕ) :
    Multicomplex R (n + 2) ≃ₐ[R] Multicomplex R (n + 1) × Multicomplex R (n + 1) where
  toFun x := (x.reSucc - omegaSucc R n * x.imSucc, x.reSucc + omegaSucc R n * x.imSucc)
  invFun p := stepHom R (n + 1) p.1 * stdGamma R n + stepHom R (n + 1) p.2 * stdGammaConj R n
  left_inv x := by
    dsimp only
    have hmul : stepHom R (n + 1) (x.reSucc - omegaSucc R n * x.imSucc) * stdGamma R n +
        stepHom R (n + 1) (x.reSucc + omegaSucc R n * x.imSucc) * stdGammaConj R n =
          stepHom R (n + 1) x.reSucc * (stdGamma R n + stdGammaConj R n) +
            (-(stepHom R (n + 1) (omegaSucc R n)) * (stdGamma R n - stdGammaConj R n)) *
              stepHom R (n + 1) x.imSucc := by
      rw [map_sub, map_add, map_mul]
      ring
    rw [hmul, stdGamma_add_stdGammaConj, mul_one, ← omegaSucc_eq_sub_stdGamma, ← mkSucc_eq_add,
      mkSucc_reSucc_imSucc]
  right_inv p := by
    dsimp only
    have hre : (stdGamma R n).reSucc = ⅟(2 : R) • (1 : Multicomplex R (n + 1)) := by
      rw [stdGamma_def, reSucc_smul, reSucc_add, reSucc_one, unit_castSucc, unit_last, unit_last,
        stepHom_apply, omegaSucc_def]
      simp
    have him : (stdGamma R n).imSucc = ⅟(2 : R) • omegaSucc R n := by
      rw [stdGamma_def, imSucc_smul, imSucc_add, imSucc_one, unit_castSucc, unit_last, unit_last,
        stepHom_apply, omegaSucc_def]
      simp
    have hg1 :
        ((stdGamma R n).reSucc - omegaSucc R n * (stdGamma R n).imSucc,
          (stdGamma R n).reSucc + omegaSucc R n * (stdGamma R n).imSucc) = (1, 0) := by
      rw [hre, him, mul_smul_comm, omegaSucc_mul_omegaSucc, smul_neg, sub_neg_eq_add,
        invOf_two_smul_add_self, add_neg_cancel]
    have hre' : (stdGammaConj R n).reSucc = ⅟(2 : R) • (1 : Multicomplex R (n + 1)) := by
      rw [← one_sub_stdGamma, reSucc_sub, reSucc_one, hre]
      calc
        1 - ⅟(2 : R) • (1 : Multicomplex R (n + 1))
            = (⅟(2 : R) • 1 + ⅟(2 : R) • 1) - ⅟(2 : R) • 1 := by rw [invOf_two_smul_add_self]
        _ = ⅟(2 : R) • 1 := add_sub_cancel_right _ _
    have him' : (stdGammaConj R n).imSucc = -(⅟(2 : R) • omegaSucc R n) := by
      rw [← one_sub_stdGamma, imSucc_sub, imSucc_one, him, zero_sub]
    have hg2 :
        ((stdGammaConj R n).reSucc - omegaSucc R n * (stdGammaConj R n).imSucc,
          (stdGammaConj R n).reSucc + omegaSucc R n * (stdGammaConj R n).imSucc) = (0, 1) := by
      rw [hre', him', mul_neg, mul_smul_comm, omegaSucc_mul_omegaSucc, smul_neg, neg_neg,
        sub_self, invOf_two_smul_add_self]
    rw [reSucc_add, imSucc_add, reSucc_mul, imSucc_mul, reSucc_mul, imSucc_mul,
      reSucc_stepHom, imSucc_stepHom, reSucc_stepHom, imSucc_stepHom]
    simp only [zero_mul, sub_zero, add_zero]
    have hfst : p.1 * (stdGamma R n).reSucc + p.2 * (stdGammaConj R n).reSucc -
        omegaSucc R n * (p.1 * (stdGamma R n).imSucc + p.2 * (stdGammaConj R n).imSucc) =
          p.1 * ((stdGamma R n).reSucc - omegaSucc R n * (stdGamma R n).imSucc) +
            p.2 * ((stdGammaConj R n).reSucc - omegaSucc R n * (stdGammaConj R n).imSucc) := by ring
    have hsnd : p.1 * (stdGamma R n).reSucc + p.2 * (stdGammaConj R n).reSucc +
        omegaSucc R n * (p.1 * (stdGamma R n).imSucc + p.2 * (stdGammaConj R n).imSucc) =
          p.1 * ((stdGamma R n).reSucc + omegaSucc R n * (stdGamma R n).imSucc) +
            p.2 * ((stdGammaConj R n).reSucc + omegaSucc R n * (stdGammaConj R n).imSucc) := by ring
    have hg11 := congrArg Prod.fst hg1
    have hg12 := congrArg Prod.snd hg1
    have hg21 := congrArg Prod.fst hg2
    have hg22 := congrArg Prod.snd hg2
    dsimp only at hg11 hg12 hg21 hg22
    exact Prod.ext
      (by rw [hfst, hg11, hg21, mul_one, mul_zero, add_zero])
      (by rw [hsnd, hg12, hg22, mul_zero, mul_one, zero_add])
  map_mul' x y := by
    ext <;> simp [sub_eq_add_neg] <;> ring_nf
  map_add' x y := by
    ext <;> simp [reSucc_add, imSucc_add] <;> ring
  map_smul' r x := by
    ext <;> simp [smul_sub, smul_add]

variable {R}

/-- Explicit forward evaluation of `stdEquivProd R n`. -/
theorem stdEquivProd_apply (n : ℕ) (x : Multicomplex R (n + 2)) :
    stdEquivProd R n x =
      (x.reSucc - omegaSucc R n * x.imSucc, x.reSucc + omegaSucc R n * x.imSucc) :=
  rfl

/-- Explicit inverse evaluation of `stdEquivProd R n`. -/
theorem stdEquivProd_symm_apply (n : ℕ) (p : Multicomplex R (n + 1) × Multicomplex R (n + 1)) :
    (stdEquivProd R n).symm p =
      stepHom R (n + 1) p.1 * stdGamma R n + stepHom R (n + 1) p.2 * stdGammaConj R n :=
  rfl

/-- `stdEquivProd R n` maps `stdGamma R n` to `(1, 0)`. -/
@[simp]
theorem stdEquivProd_stdGamma (n : ℕ) : stdEquivProd R n (stdGamma R n) = (1, 0) := by
  have h : (stdEquivProd R n).symm (1, 0) = stdGamma R n := by
    rw [stdEquivProd_symm_apply, map_one, one_mul, map_zero, zero_mul, add_zero]
  rw [AlgEquiv.symm_apply_eq] at h
  exact h.symm

/-- `stdEquivProd R n` maps `stdGammaConj R n` to `(0, 1)`. -/
@[simp]
theorem stdEquivProd_stdGammaConj (n : ℕ) : stdEquivProd R n (stdGammaConj R n) = (0, 1) := by
  have h := congrArg (stdEquivProd R n) (one_sub_stdGamma (R := R) n)
  rw [map_sub, map_one, stdEquivProd_stdGamma] at h
  simpa [Prod.ext_iff] using h.symm

/-- `stdEquivProd R n` maps `stepHom R (n + 1) y` to `(y, y)`. -/
@[simp]
theorem stdEquivProd_stepHom (n : ℕ) (y : Multicomplex R (n + 1)) :
    stdEquivProd R n (stepHom R (n + 1) y) = (y, y) := by
  rw [stdEquivProd_apply, reSucc_stepHom, imSucc_stepHom, mul_zero, sub_zero, add_zero]

end StandardIdempotentSplit

section CanonicalIdempotentDefs

/-- Index bijection splitting `Fin (2 ^ n) ⊕ Fin (2 ^ n)` onto `Fin (2 ^ (n + 1))`. -/
def finTwoPowEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- Canonical family of `2 ^ n` orthogonal idempotents in `Multicomplex R (n + 1)`.
For `n = 0`, the sole idempotent is `1`; at step `n + 1`, each idempotent `canonIdem R n j` splits
into `stepHom R (n + 1) (canonIdem R n j) * stdGamma R n` and
`stepHom R (n + 1) (canonIdem R n j) * stdGammaConj R n`. -/
def canonIdem : (n : ℕ) → Fin (2 ^ n) → Multicomplex R (n + 1)
  | 0, _ => 1
  | n + 1, k =>
    (finTwoPowEquiv n).symm k |>.elim
      (fun j ↦ stepHom R (n + 1) (canonIdem n j) * stdGamma R n)
      (fun j ↦ stepHom R (n + 1) (canonIdem n j) * stdGammaConj R n)

/-- The generating canonical idempotent `Γ_{n+1} = ∏_{k=2}^{n+1} γ_k` in
`Multicomplex R (n + 1)`. -/
def gammaProd (n : ℕ) : Multicomplex R (n + 1) :=
  canonIdem R n 0

end CanonicalIdempotentDefs

section CanonicalIdempotentProps

variable {R : Type u} [CommRing R] [Invertible (2 : R)]

/-- Evaluation of `finTwoPowEquiv n` on `Sum.inl 0` is `0`. -/
@[simp]
theorem finTwoPowEquiv_inl_zero (n : ℕ) :
    finTwoPowEquiv n (Sum.inl 0) = 0 := by
  ext
  simp [finTwoPowEquiv]

/-- Left branch of `canonIdem R (n + 1)`. -/
@[simp]
theorem canonIdem_succ_inl (n : ℕ) (j : Fin (2 ^ n)) :
    canonIdem R (n + 1) (finTwoPowEquiv n (Sum.inl j)) =
      stepHom R (n + 1) (canonIdem R n j) * stdGamma R n := by
  simp [canonIdem]

/-- Right branch of `canonIdem R (n + 1)`. -/
@[simp]
theorem canonIdem_succ_inr (n : ℕ) (j : Fin (2 ^ n)) :
    canonIdem R (n + 1) (finTwoPowEquiv n (Sum.inr j)) =
      stepHom R (n + 1) (canonIdem R n j) * stdGammaConj R n := by
  simp [canonIdem]

/-- Base value of `canonIdem` at `n = 0`. -/
@[simp]
theorem canonIdem_zero (k : Fin (2 ^ 0)) : canonIdem R 0 k = 1 :=
  rfl

/-- Base value of `gammaProd` at `n = 0`. -/
@[simp]
theorem gammaProd_zero : gammaProd R 0 = 1 :=
  rfl

/-- Recursive formula for `gammaProd`. -/
@[simp]
theorem gammaProd_succ (n : ℕ) :
    gammaProd R (n + 1) = stepHom R (n + 1) (gammaProd R n) * stdGamma R n := by
  rw [gammaProd, ← finTwoPowEquiv_inl_zero, canonIdem_succ_inl, gammaProd]

/-- Product formula `Γ_{n+1} = ∏_{k=0}^{n-1} embed _ (stdGamma R k)`. -/
theorem gammaProd_eq_prod (n : ℕ) :
    gammaProd R n =
      ∏ k : Fin n, embed (Nat.succ_le_succ (Nat.succ_le_of_lt k.isLt)) (stdGamma R k.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gammaProd_succ, Fin.prod_univ_castSucc, ih, map_prod]
    simp only [Fin.val_castSucc, Fin.val_last, embed_refl, AlgHom.id_apply]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← AlgHom.comp_apply, ← embed_le_succ]

/-- The canonical idempotents `canonIdem R n` form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_canonIdem (n : ℕ) :
    CompleteOrthogonalIdempotents (canonIdem R n) := by
  induction n with
  | zero =>
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    refine ⟨fun a b hab ↦ ?_, by simp⟩
    fin_cases a
    fin_cases b
    exact absurd rfl hab
  | succ n ih =>
    rw [← CompleteOrthogonalIdempotents.equiv (finTwoPowEquiv n),
      CompleteOrthogonalIdempotents.iff_ortho_complete]
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases a with j | j <;> rcases b with k | k
      · have hne : j ≠ k := fun h ↦ hab (congrArg Sum.inl h)
        simp only [Function.comp_apply, canonIdem_succ_inl]
        calc
          stepHom R (n + 1) (canonIdem R n j) * stdGamma R n *
              (stepHom R (n + 1) (canonIdem R n k) * stdGamma R n)
              = stepHom R (n + 1) (canonIdem R n j * canonIdem R n k) *
                (stdGamma R n * stdGamma R n) := by rw [map_mul]; ring
          _ = 0 := by rw [ih.ortho hne, map_zero, zero_mul]
      · simp only [Function.comp_apply, canonIdem_succ_inl, canonIdem_succ_inr]
        calc
          stepHom R (n + 1) (canonIdem R n j) * stdGamma R n *
              (stepHom R (n + 1) (canonIdem R n k) * stdGammaConj R n)
              = stepHom R (n + 1) (canonIdem R n j * canonIdem R n k) *
                (stdGamma R n * stdGammaConj R n) := by rw [map_mul]; ring
          _ = 0 := by rw [stdGamma_mul_stdGammaConj, mul_zero]
      · simp only [Function.comp_apply, canonIdem_succ_inr, canonIdem_succ_inl]
        calc
          stepHom R (n + 1) (canonIdem R n j) * stdGammaConj R n *
              (stepHom R (n + 1) (canonIdem R n k) * stdGamma R n)
              = stepHom R (n + 1) (canonIdem R n j * canonIdem R n k) *
                (stdGammaConj R n * stdGamma R n) := by rw [map_mul]; ring
          _ = 0 := by rw [stdGammaConj_mul_stdGamma, mul_zero]
      · have hne : j ≠ k := fun h ↦ hab (congrArg Sum.inr h)
        simp only [Function.comp_apply, canonIdem_succ_inr]
        calc
          stepHom R (n + 1) (canonIdem R n j) * stdGammaConj R n *
              (stepHom R (n + 1) (canonIdem R n k) * stdGammaConj R n)
              = stepHom R (n + 1) (canonIdem R n j * canonIdem R n k) *
                (stdGammaConj R n * stdGammaConj R n) := by rw [map_mul]; ring
          _ = 0 := by rw [ih.ortho hne, map_zero, zero_mul]
    · simp only [Fintype.sum_sum_type, Function.comp_apply, canonIdem_succ_inl,
        canonIdem_succ_inr, ← Finset.sum_mul, ← map_sum, ih.complete, map_one, one_mul,
        stdGamma_add_stdGammaConj]

/-- Each `canonIdem R n k` is idempotent. -/
theorem isIdempotentElem_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    IsIdempotentElem (canonIdem R n k) :=
  (completeOrthogonalIdempotents_canonIdem n).idem k

/-- Self-multiplication of `canonIdem R n k`. -/
@[simp]
theorem canonIdem_mul_self (n : ℕ) (k : Fin (2 ^ n)) :
    canonIdem R n k * canonIdem R n k = canonIdem R n k :=
  (isIdempotentElem_canonIdem n k).eq

/-- Orthogonality of distinct canonical idempotents. -/
theorem canonIdem_mul_of_ne (n : ℕ) {j k : Fin (2 ^ n)} (h : j ≠ k) :
    canonIdem R n j * canonIdem R n k = 0 :=
  (completeOrthogonalIdempotents_canonIdem n).ortho h

/-- Product formula `canonIdem R n j * canonIdem R n k = if j = k then canonIdem R n j else 0`. -/
theorem canonIdem_mul (n : ℕ) (j k : Fin (2 ^ n)) :
    canonIdem R n j * canonIdem R n k = if j = k then canonIdem R n j else 0 :=
  (completeOrthogonalIdempotents_canonIdem n).toOrthogonalIdempotents.mul_eq j k

/-- Sum of all canonical idempotents equals `1`. -/
@[simp]
theorem sum_canonIdem (n : ℕ) : ∑ k : Fin (2 ^ n), canonIdem R n k = 1 :=
  (completeOrthogonalIdempotents_canonIdem n).complete

/-- Every canonical idempotent is fixed by `totalConj`. -/
@[simp]
theorem totalConj_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    totalConj R (n + 1) (canonIdem R n k) = canonIdem R n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    rcases s with j | j <;> simp [totalConj_stepHom, ih j]

/-- Each canonical idempotent is nonzero whenever `R` is nontrivial. -/
theorem canonIdem_ne_zero [Nontrivial R] (n : ℕ) (k : Fin (2 ^ n)) :
    canonIdem R n k ≠ 0 := by
  induction n with
  | zero =>
    rw [canonIdem_zero]
    exact one_ne_zero
  | succ n ih =>
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    rcases s with j | j <;> intro h
    · apply ih j
      have hp := congrArg (fun z ↦ (stdEquivProd R n z).1) h
      simpa using hp
    · apply ih j
      have hp := congrArg (fun z ↦ (stdEquivProd R n z).2) h
      simpa using hp

/-- Canonical idempotents are pairwise distinct whenever `R` is nontrivial. -/
theorem canonIdem_injective [Nontrivial R] (n : ℕ) :
    Function.Injective (canonIdem R n) := by
  intro j k h
  by_contra hjk
  have hmul : canonIdem R n j * canonIdem R n k = 0 := canonIdem_mul_of_ne n hjk
  rw [← h, canonIdem_mul_self] at hmul
  exact canonIdem_ne_zero n j hmul

private lemma conj_stdGamma_castSucc (n : ℕ) (m : Fin (n + 1)) :
    conj R (n + 2) m.castSucc (stdGamma R n) =
      if m = Fin.last n then stdGammaConj R n else stdGamma R n := by
  rw [conj_stdGamma]
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]

private lemma conj_stdGammaConj_castSucc (n : ℕ) (m : Fin (n + 1)) :
    conj R (n + 2) m.castSucc (stdGammaConj R n) =
      if m = Fin.last n then stdGamma R n else stdGammaConj R n := by
  rw [conj_stdGammaConj]
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]

private theorem conj_mem_range_canonIdem (n : ℕ) (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    ∃ k', conj R (n + 1) i (canonIdem R n k) = canonIdem R n k' := by
  induction n with
  | zero => exact ⟨k, by simp⟩
  | succ n ih =>
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · rcases s with j | j
      · refine ⟨finTwoPowEquiv n (Sum.inr j), ?_⟩
        simp only [canonIdem_succ_inl, map_mul, conj_last, stepConj_stepHom]
        have hlast : stepConj R (n + 1) (stdGamma R n) = stdGammaConj R n := by
          simpa using conj_stdGamma (R := R) n (Fin.last (n + 1))
        rw [hlast, canonIdem_succ_inr]
      · refine ⟨finTwoPowEquiv n (Sum.inl j), ?_⟩
        simp only [canonIdem_succ_inr, map_mul, conj_last, stepConj_stepHom]
        have hlast : stepConj R (n + 1) (stdGammaConj R n) = stdGamma R n := by
          simpa using conj_stdGammaConj (R := R) n (Fin.last (n + 1))
        rw [hlast, canonIdem_succ_inl]
    · rcases s with j | j <;> obtain ⟨j', hj'⟩ := ih m j
      · have hconj : conj R (n + 2) m.castSucc (stepHom R (n + 1) (canonIdem R n j)) =
            stepHom R (n + 1) (canonIdem R n j') := by
          rw [conj_castSucc, mapSuccAlgEquiv_stepHom, hj']
        by_cases hm : m = Fin.last n
        · refine ⟨finTwoPowEquiv n (Sum.inr j'), ?_⟩
          rw [canonIdem_succ_inl, map_mul, hconj, conj_stdGamma_castSucc]
          simp [hm]
        · refine ⟨finTwoPowEquiv n (Sum.inl j'), ?_⟩
          rw [canonIdem_succ_inl, map_mul, hconj, conj_stdGamma_castSucc]
          simp [hm]
      · have hconj : conj R (n + 2) m.castSucc (stepHom R (n + 1) (canonIdem R n j)) =
            stepHom R (n + 1) (canonIdem R n j') := by
          rw [conj_castSucc, mapSuccAlgEquiv_stepHom, hj']
        by_cases hm : m = Fin.last n
        · refine ⟨finTwoPowEquiv n (Sum.inl j'), ?_⟩
          rw [canonIdem_succ_inr, map_mul, hconj, conj_stdGammaConj_castSucc]
          simp [hm]
        · refine ⟨finTwoPowEquiv n (Sum.inr j'), ?_⟩
          rw [canonIdem_succ_inr, map_mul, hconj, conj_stdGammaConj_castSucc]
          simp [hm]

private theorem conjZMod_mem_range_canonIdem (n : ℕ) (v : Fin (n + 1) → ZMod 2)
    (k : Fin (2 ^ n)) : ∃ k', conjZMod R (n + 1) v (canonIdem R n k) = canonIdem R n k' := by
  classical
  have hword :
      ∀ s : Finset (Fin (n + 1)),
        ∃ k', conjWord R (n + 1) s (canonIdem R n k) = canonIdem R n k' := by
    intro s
    induction s using Finset.induction_on generalizing k with
    | empty => exact ⟨k, by simp⟩
    | insert a s ha ihs =>
      obtain ⟨k₁, hk₁⟩ := ihs k
      obtain ⟨k₂, hk₂⟩ := conj_mem_range_canonIdem (R := R) n a k₁
      exact ⟨k₂, by rw [conjWord_insert (R := R) (n + 1) ha, AlgEquiv.mul_apply, hk₁, hk₂]⟩
  have hmem : conjZMod R (n + 1) v ∈
      (conjGroup R (n + 1) : Set (Multicomplex R (n + 1) ≃ₐ[R] Multicomplex R (n + 1))) := by
    rw [SetLike.mem_coe, mem_conjGroup_iff]
    exact ⟨v, rfl⟩
  rw [← range_conjWord_eq_conjGroup] at hmem
  obtain ⟨s, hs⟩ := hmem
  simpa [hs] using hword s

/-- Every conjugation in `conjGroup R (n + 1)` permutes the canonical idempotents. -/
theorem conjGroup_canonIdem_mem_range {n : ℕ}
    {φ : Multicomplex R (n + 1) ≃ₐ[R] Multicomplex R (n + 1)}
    (hφ : φ ∈ conjGroup R (n + 1)) (k : Fin (2 ^ n)) :
    ∃ k' : Fin (2 ^ n), φ (canonIdem R n k) = canonIdem R n k' := by
  rw [mem_conjGroup_iff] at hφ
  obtain ⟨v, rfl⟩ := hφ
  exact conjZMod_mem_range_canonIdem n v k

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Invertible (2 : R)] in
private lemma conjZMod_lastCases_stepHom (n : ℕ) (b : ZMod 2) (v : Fin (n + 1) → ZMod 2)
    (x : Multicomplex R (n + 1)) :
    conjZMod R (n + 2) (Fin.lastCases b v) (stepHom R (n + 1) x) =
      stepHom R (n + 1) (conjZMod R (n + 1) v x) := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ v k ≠ 0
  have hv : v = fun k ↦ by classical exact if k ∈ s then 1 else 0 := by
    funext k
    rcases zmod_two_cases (v k) with h | h <;> simp [s, h, h10]
  have hcast (t : Finset (Fin (n + 1))) :
      conjWord R (n + 2) (t.image Fin.castSucc) (stepHom R (n + 1) x) =
        stepHom R (n + 1) (conjWord R (n + 1) t x) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hna : a.castSucc ∉ t.image Fin.castSucc := by
        simpa [Fin.castSucc_inj] using ha
      rw [Finset.image_insert, conjWord_insert (n + 2) hna, conjWord_insert (n + 1) ha,
        AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, conj_castSucc, mapSuccAlgEquiv_stepHom]
  let t' : Finset (Fin (n + 2)) :=
    if b = 0 then s.image Fin.castSucc else insert (Fin.last (n + 1)) (s.image Fin.castSucc)
  have ht' : Fin.lastCases b v = fun i ↦ by classical exact if i ∈ t' then 1 else 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rcases zmod_two_cases b with hb | hb <;>
        simp [t', hb, h10, Fin.castSucc_ne_last]
    · by_cases hb : b = 0 <;> rcases zmod_two_cases (v j) with hvj | hvj <;>
        simp [t', s, hb, hvj, h10, Fin.castSucc_ne_last, Fin.castSucc_inj]
  rw [ht', hv, ← conjWord_def, ← conjWord_def]
  by_cases hb : b = 0
  · simp [t', hb, hcast]
  · have hnlast : Fin.last (n + 1) ∉ s.image Fin.castSucc := by
      simp [Fin.castSucc_ne_last]
    simp only [t', hb, ↓reduceIte]
    rw [conjWord_insert (n + 2) hnlast, AlgEquiv.mul_apply, hcast, conj_last, stepConj_stepHom]

private lemma conjZMod_lastCases_stdGamma (n : ℕ) (b : ZMod 2) (v : Fin (n + 1) → ZMod 2) :
    conjZMod R (n + 2) (Fin.lastCases b v) (stdGamma R n) =
      if b = v (Fin.last n) then stdGamma R n else stdGammaConj R n := by
  rw [stdGamma_def, map_smul, map_add, map_one, map_mul, conjZMod_unit, conjZMod_unit]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod_two_cases (v (Fin.last n)) with hv | hv <;>
    rcases zmod_two_cases b with hb | hb
  · simp [hv, hb]
  · simp [hv, hb, h10, stdGammaConj_def, sub_eq_add_neg]
  · simp [hv, hb, h01, h10, stdGammaConj_def, sub_eq_add_neg]
  · simp [hv, hb, h10]

private theorem exists_conjZMod_gammaProd_eq (n : ℕ) (k : Fin (2 ^ n)) :
    ∃ v : Fin (n + 1) → ZMod 2, conjZMod R (n + 1) v (gammaProd R n) = canonIdem R n k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    rcases s with j | j <;> obtain ⟨v, hv⟩ := ih j
    · refine ⟨Fin.lastCases (v (Fin.last n)) v, ?_⟩
      rw [gammaProd_succ, map_mul, conjZMod_lastCases_stepHom, conjZMod_lastCases_stdGamma, hv]
      simp only [↓reduceIte, canonIdem_succ_inl]
    · refine ⟨Fin.lastCases (v (Fin.last n) + 1) v, ?_⟩
      have hne : v (Fin.last n) + 1 ≠ v (Fin.last n) := by
        intro h
        have h1 : (1 : ZMod 2) = 0 := add_left_cancel (h.trans (add_zero _).symm)
        exact (by decide : (1 : ZMod 2) ≠ 0) h1
      rw [gammaProd_succ, map_mul, conjZMod_lastCases_stepHom, conjZMod_lastCases_stdGamma, hv]
      simp only [hne, ↓reduceIte, canonIdem_succ_inr]

/-- Every canonical idempotent `canonIdem R n k` lies in the conjugation-group orbit of
`gammaProd R n`. -/
theorem exists_conjGroup_gammaProd_eq (n : ℕ) (k : Fin (2 ^ n)) :
    ∃ φ ∈ conjGroup R (n + 1), φ (gammaProd R n) = canonIdem R n k := by
  obtain ⟨v, hv⟩ := exists_conjZMod_gammaProd_eq (R := R) n k
  exact ⟨conjZMod R (n + 1) v, (mem_conjGroup_iff (n + 1) _).mpr ⟨v, rfl⟩, hv⟩

/-- The set of canonical idempotents equals the conjugation-group orbit of `gammaProd R n`. -/
theorem range_canonIdem_eq_conjGroup_orbit (n : ℕ) :
    Set.range (canonIdem R n) =
      { x | ∃ φ ∈ conjGroup R (n + 1), φ (gammaProd R n) = x } := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact exists_conjGroup_gammaProd_eq n k
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨k', hk'⟩ := conjGroup_canonIdem_mem_range (R := R) hφ 0
    exact ⟨k', hk'.symm⟩

/-- Inductive union decomposition for `Set.range (canonIdem R (n + 1))`. -/
theorem range_canonIdem_succ (n : ℕ) :
    Set.range (canonIdem R (n + 1)) =
      (fun c ↦ stepHom R (n + 1) c * stdGamma R n) '' Set.range (canonIdem R n) ∪
        (fun c ↦ stepHom R (n + 1) c * stdGammaConj R n) '' Set.range (canonIdem R n) := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    rcases s with j | j
    · exact Or.inl ⟨canonIdem R n j, ⟨j, rfl⟩, (canonIdem_succ_inl n j).symm⟩
    · exact Or.inr ⟨canonIdem R n j, ⟨j, rfl⟩, (canonIdem_succ_inr n j).symm⟩
  · rintro (⟨c, ⟨j, rfl⟩, rfl⟩ | ⟨c, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨finTwoPowEquiv n (Sum.inl j), canonIdem_succ_inl n j⟩
    · exact ⟨finTwoPowEquiv n (Sum.inr j), canonIdem_succ_inr n j⟩

/-- The range of `canonIdem R n` has cardinality `2 ^ n` whenever `R` is nontrivial. -/
theorem card_range_canonIdem [Nontrivial R] (n : ℕ) :
    Nat.card (Set.range (canonIdem R n)) = 2 ^ n := by
  rw [Nat.card_congr (Equiv.ofInjective (canonIdem R n) (canonIdem_injective n)).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end CanonicalIdempotentProps

section CanonicalDecomposition

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- Canonical `R`-algebra isomorphism decomposing `Multicomplex R (n + 1)` into
`Fin (2 ^ n) → Multicomplex R 1`. -/
noncomputable def canonAlgEquiv :
    (n : ℕ) → Multicomplex R (n + 1) ≃ₐ[R] (Fin (2 ^ n) → Multicomplex R 1)
  | 0 =>
    { toFun x _ := x
      invFun f := f 0
      left_inv _ := rfl
      right_inv f := funext fun i ↦ by fin_cases i; rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  | n + 1 =>
    let split : (Multicomplex R (n + 1) × Multicomplex R (n + 1)) ≃ₐ[R]
        (Fin (2 ^ (n + 1)) → Multicomplex R 1) :=
      { toFun p k := ((finTwoPowEquiv n).symm k).elim
          (canonAlgEquiv n p.1) (canonAlgEquiv n p.2)
        invFun f :=
          ((canonAlgEquiv n).symm fun j ↦ f (finTwoPowEquiv n (Sum.inl j)),
           (canonAlgEquiv n).symm fun j ↦ f (finTwoPowEquiv n (Sum.inr j)))
        left_inv p := Prod.ext
          (by
            dsimp only
            conv_rhs => rw [← (canonAlgEquiv n).symm_apply_apply p.1]
            congr 1
            funext j
            simp)
          (by
            dsimp only
            conv_rhs => rw [← (canonAlgEquiv n).symm_apply_apply p.2]
            congr 1
            funext j
            simp)
        right_inv f := by
          funext k
          obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
          rcases s with j | j <;> simp
        map_mul' p q := by
          funext k
          obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
          rcases s with j | j <;> simp
        map_add' p q := by
          funext k
          obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
          rcases s with j | j <;> simp
        map_smul' r p := by
          funext k
          obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
          rcases s with j | j <;> simp }
    (stdEquivProd R n).trans split

/-- The `k`-th canonical projection `Multicomplex R (n + 1) →ₐ[R] Multicomplex R 1`. -/
noncomputable def projOne (n : ℕ) (k : Fin (2 ^ n)) :
    Multicomplex R (n + 1) →ₐ[R] Multicomplex R 1 :=
  (Pi.evalAlgHom R (fun _ ↦ Multicomplex R 1) k).comp (canonAlgEquiv R n).toAlgHom

variable {R}

/-- Evaluation of `canonAlgEquiv R 0`. -/
theorem canonAlgEquiv_zero_apply (x : Multicomplex R 1) (k : Fin (2 ^ 0)) :
    canonAlgEquiv R 0 x k = x :=
  rfl

/-- Evaluation of `canonAlgEquiv R (n + 1)` on the left summand. -/
@[simp]
theorem canonAlgEquiv_succ_inl (n : ℕ) (x : Multicomplex R (n + 2)) (j : Fin (2 ^ n)) :
    canonAlgEquiv R (n + 1) x (finTwoPowEquiv n (Sum.inl j)) =
      canonAlgEquiv R n (stdEquivProd R n x).1 j := by
  simp [canonAlgEquiv]

/-- Evaluation of `canonAlgEquiv R (n + 1)` on the right summand. -/
@[simp]
theorem canonAlgEquiv_succ_inr (n : ℕ) (x : Multicomplex R (n + 2)) (j : Fin (2 ^ n)) :
    canonAlgEquiv R (n + 1) x (finTwoPowEquiv n (Sum.inr j)) =
      canonAlgEquiv R n (stdEquivProd R n x).2 j := by
  simp [canonAlgEquiv]

/-- Evaluation of `canonAlgEquiv R n` on `canonIdem R n k`. -/
@[simp]
theorem canonAlgEquiv_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    canonAlgEquiv R n (canonIdem R n k) = Pi.single k 1 := by
  classical
  induction n with
  | zero =>
    funext i
    fin_cases i
    fin_cases k
    simp
  | succ n ih =>
    obtain ⟨s, rfl⟩ := (finTwoPowEquiv n).surjective k
    rcases s with j | j
    · funext i
      obtain ⟨t, rfl⟩ := (finTwoPowEquiv n).surjective i
      rcases t with m | m
      · simp [ih j, Pi.single_apply]
      · simp
    · funext i
      obtain ⟨t, rfl⟩ := (finTwoPowEquiv n).surjective i
      rcases t with m | m
      · simp
      · simp [ih j, Pi.single_apply]

/-- Canonical projections evaluate to Kronecker deltas on `canonIdem R n`. -/
@[simp]
theorem projOne_canonIdem (n : ℕ) (j k : Fin (2 ^ n)) :
    projOne R n j (canonIdem R n k) = if j = k then 1 else 0 := by
  classical
  change canonAlgEquiv R n (canonIdem R n k) j = _
  rw [canonAlgEquiv_canonIdem, Pi.single_apply, eq_comm]

/-- `canonAlgEquiv R n` embeds `Multicomplex R 1` diagonally. -/
@[simp]
theorem canonAlgEquiv_embed (n : ℕ) (z : Multicomplex R 1) :
    canonAlgEquiv R n (embed (Nat.succ_le_succ (Nat.zero_le n)) z) = fun _ ↦ z := by
  induction n with
  | zero =>
    rw [embed_refl, AlgHom.id_apply]
    rfl
  | succ n ih =>
    rw [embed_le_succ (Nat.succ_le_succ (Nat.zero_le n)), AlgHom.comp_apply]
    funext i
    obtain ⟨t, rfl⟩ := (finTwoPowEquiv n).surjective i
    rcases t with m | m <;> simp [ih]

/-- `projOne R n k` is the identity on elements embedded from `Multicomplex R 1`. -/
@[simp]
theorem projOne_embed (n : ℕ) (k : Fin (2 ^ n)) (z : Multicomplex R 1) :
    projOne R n k (embed (Nat.succ_le_succ (Nat.zero_le n)) z) = z := by
  change canonAlgEquiv R n (embed _ z) k = z
  rw [canonAlgEquiv_embed]

/-- Canonical idempotent reconstruction over `Multicomplex R 1`. -/
theorem canonIdem_embed_repr (n : ℕ) (x : Multicomplex R (n + 1)) :
    x = ∑ k : Fin (2 ^ n),
      embed (Nat.succ_le_succ (Nat.zero_le n)) (projOne R n k x) * canonIdem R n k := by
  apply (canonAlgEquiv R n).injective
  funext j
  classical
  simp only [map_sum, map_mul, canonAlgEquiv_embed, canonAlgEquiv_canonIdem, Finset.sum_apply,
    Pi.mul_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  change projOne R n j x = ∑ k, if j = k then projOne R n k x else 0
  rw [Finset.sum_ite_eq]
  simp

end CanonicalDecomposition

section RealComplexCanonical

/-- Canonical `ℂ`-algebra isomorphism `Multicomplex ℝ (n + 1) ≃ₐ[ℂ] (Fin (2 ^ n) → ℂ)`. -/
noncomputable def canonComplexEquiv (n : ℕ) :
    Multicomplex ℝ (n + 1) ≃ₐ[ℂ] (Fin (2 ^ n) → ℂ) :=
  let piComplex : (Fin (2 ^ n) → Multicomplex ℝ 1) ≃ₐ[ℝ] (Fin (2 ^ n) → ℂ) :=
    { toFun f k := equivComplex (f k)
      invFun g k := equivComplex.symm (g k)
      left_inv _ := funext fun _ ↦ equivComplex.symm_apply_apply _
      right_inv _ := funext fun _ ↦ equivComplex.apply_symm_apply _
      map_mul' _ _ := funext fun _ ↦ map_mul equivComplex _ _
      map_add' _ _ := funext fun _ ↦ map_add equivComplex _ _
      map_smul' r _ := funext fun _ ↦ map_smul equivComplex r _ }
  AlgEquiv.ofCommutes
    (e := (canonAlgEquiv ℝ n).toRingEquiv.trans piComplex.toRingEquiv)
    fun z ↦ by
      change piComplex (canonAlgEquiv ℝ n (complexToMulticomplex n z)) = fun _ ↦ z
      have hz : complexToMulticomplex n z =
          embed (Nat.succ_le_succ (Nat.zero_le n)) (equivComplex.symm z) := by
        rw [complexToMulticomplex_re_add_im]
        conv_rhs => rw [← Complex.re_add_im z]
        have hcoe : ∀ r : ℝ,
            embed (Nat.succ_le_succ (Nat.zero_le n)) (equivComplex.symm (r : ℂ)) =
              algebraMap ℝ (Multicomplex ℝ (n + 1)) r := fun r ↦ by
          change embed _ (equivComplex.symm (algebraMap ℝ ℂ r)) = _
          rw [AlgEquiv.commutes, AlgHom.commutes]
        simp only [map_add, map_mul, hcoe, equivComplex_symm_I, embed_unit, Algebra.smul_def]
        rfl
      rw [hz, canonAlgEquiv_embed]
      ext k
      exact equivComplex.apply_symm_apply z

/-- The `k`-th canonical `ℂ`-algebra projection `P_k : Multicomplex ℝ (n + 1) →ₐ[ℂ] ℂ`. -/
noncomputable def projℂ (n : ℕ) (k : Fin (2 ^ n)) :
    Multicomplex ℝ (n + 1) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) k).comp (canonComplexEquiv n).toAlgHom

/-- Canonical `ℂ`-basis of `Multicomplex ℝ (n + 1)` formed by `canonIdem ℝ n`. -/
noncomputable def canonBasis (n : ℕ) :
    Module.Basis (Fin (2 ^ n)) ℂ (Multicomplex ℝ (n + 1)) :=
  (Pi.basisFun ℂ (Fin (2 ^ n))).map (canonComplexEquiv n).symm.toLinearEquiv

/-- Evaluation of `canonComplexEquiv n` on `canonIdem ℝ n k`. -/
@[simp]
theorem canonComplexEquiv_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    canonComplexEquiv n (canonIdem ℝ n k) = Pi.single k 1 := by
  classical
  funext i
  change equivComplex (canonAlgEquiv ℝ n (canonIdem ℝ n k) i) =
    (Pi.single k (1 : ℂ) : Fin (2 ^ n) → ℂ) i
  rw [canonAlgEquiv_canonIdem]
  simp [Pi.single_apply]

/-- Inverse of `canonComplexEquiv n` on `Pi.single k z`. -/
@[simp]
theorem canonComplexEquiv_symm_single (n : ℕ) (k : Fin (2 ^ n)) (z : ℂ) :
    (canonComplexEquiv n).symm (Pi.single k z) = z • canonIdem ℝ n k := by
  apply (canonComplexEquiv n).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, canonComplexEquiv_canonIdem]
  ext i
  classical
  simp [Pi.single_apply]

/-- Evaluation of `projℂ n k` via `canonComplexEquiv n`. -/
theorem projℂ_apply (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projℂ n k η = canonComplexEquiv n η k :=
  rfl

/-- `canonBasis n` sends `k` to `canonIdem ℝ n k`. -/
@[simp]
theorem canonBasis_apply (n : ℕ) (k : Fin (2 ^ n)) :
    canonBasis n k = canonIdem ℝ n k := by
  simp [canonBasis, Pi.basisFun_apply]

/-- Coordinates of `η` in `canonBasis n` are given by `projℂ n`. -/
@[simp]
theorem canonBasis_repr_apply (n : ℕ) (η : Multicomplex ℝ (n + 1)) (k : Fin (2 ^ n)) :
    (canonBasis n).repr η k = projℂ n k η :=
  rfl

/-- `projℂ` evaluates to Kronecker deltas on `canonIdem ℝ n`. -/
@[simp]
theorem projℂ_canonIdem (n : ℕ) (j k : Fin (2 ^ n)) :
    projℂ n j (canonIdem ℝ n k) = if j = k then 1 else 0 := by
  classical
  rw [projℂ_apply, canonComplexEquiv_canonIdem, Pi.single_apply, eq_comm]

/-- `projℂ` acts as the identity on `complexToMulticomplex`. -/
@[simp]
theorem projℂ_complexToMulticomplex (n : ℕ) (k : Fin (2 ^ n)) (z : ℂ) :
    projℂ n k (complexToMulticomplex n z) = z :=
  (projℂ n k).commutes z

/-- Canonical idempotent representation over `ℂ`: `η = ∑ k, projℂ n k η • canonIdem ℝ n k`. -/
theorem canonIdem_repr (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    η = ∑ k : Fin (2 ^ n), projℂ n k η • canonIdem ℝ n k := by
  conv_lhs => rw [← (canonBasis n).sum_repr η]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [canonBasis_repr_apply, canonBasis_apply]

/-- Multiplication by `canonIdem ℝ n k` extracts the `k`-th projection. -/
@[simp]
theorem mul_canonIdem_eq_projℂ_smul (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    η * canonIdem ℝ n k = projℂ n k η • canonIdem ℝ n k := by
  apply (canonComplexEquiv n).injective
  funext i
  classical
  by_cases h : k = i
  · subst h
    simp [projℂ_apply]
  · simp [projℂ_apply, Ne.symm h]

/-- The canonical idempotents `canonIdem ℝ n` are linearly independent over `ℂ`. -/
theorem canonIdem_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (canonIdem ℝ n) := by
  have hfun : (canonBasis n : Fin (2 ^ n) → Multicomplex ℝ (n + 1)) = canonIdem ℝ n :=
    funext (canonBasis_apply n)
  exact hfun ▸ (canonBasis n).linearIndependent

/-- Complex dimension of `Multicomplex ℝ (n + 1)` equals `2 ^ n`. -/
theorem finrank_complex_eq_two_pow (n : ℕ) :
    Module.finrank ℂ (Multicomplex ℝ (n + 1)) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (canonBasis n), Fintype.card_fin]

/-- Under `totalConj`, projections are complex-conjugated:
`projℂ n k (totalConj η) = star (projℂ n k η)`. -/
@[simp]
theorem projℂ_totalConj (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projℂ n k (totalConj ℝ (n + 1) η) = star (projℂ n k η) := by
  conv_lhs => rw [canonIdem_repr n η]
  simp only [map_sum, totalConj_complex_smul, totalConj_canonIdem, map_smul, smul_eq_mul,
    projℂ_canonIdem, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Zero-divisor characterization: `η` is a zero divisor (or `0`) iff at least one
`projℂ n k η = 0`. -/
theorem isZeroDivisor_iff_exists_projℂ_eq_zero (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (∃ ζ : Multicomplex ℝ (n + 1), ζ ≠ 0 ∧ η * ζ = 0) ↔ ∃ k : Fin (2 ^ n), projℂ n k η = 0 := by
  constructor
  · rintro ⟨ζ, hζ0, hmul⟩
    have hproj : ∃ k : Fin (2 ^ n), projℂ n k ζ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hζ0
      rw [canonIdem_repr n ζ]
      simp [hall]
    obtain ⟨k, hk⟩ := hproj
    refine ⟨k, ?_⟩
    have hm := congrArg (projℂ n k) hmul
    rw [map_mul, map_zero, mul_eq_zero] at hm
    exact hm.resolve_right hk
  · rintro ⟨k, hk⟩
    refine ⟨canonIdem ℝ n k, canonIdem_ne_zero (R := ℝ) n k, ?_⟩
    rw [mul_canonIdem_eq_projℂ_smul, hk, zero_smul]

/-- Invertibility characterization: `η` is a unit iff all projections `projℂ n k η` are nonzero. -/
theorem isUnit_iff_forall_projℂ_ne_zero (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    IsUnit η ↔ ∀ k : Fin (2 ^ n), projℂ n k η ≠ 0 := by
  constructor
  · intro hu k
    exact (RingHom.isUnit_map (projℂ n k).toRingHom hu).ne_zero
  · intro hη
    refine ⟨⟨η, ∑ k : Fin (2 ^ n), (projℂ n k η)⁻¹ • canonIdem ℝ n k, ?_, ?_⟩, rfl⟩
    · apply (canonComplexEquiv n).injective
      funext k
      classical
      rw [← projℂ_apply, ← projℂ_apply, map_one, map_mul, map_sum]
      simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact mul_inv_cancel₀ (hη k)
    · apply (canonComplexEquiv n).injective
      funext k
      classical
      rw [← projℂ_apply, ← projℂ_apply, map_one, map_mul, map_sum]
      simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact inv_mul_cancel₀ (hη k)

/-- Explicit inverse formula `Ring.inverse η = ∑ k, (projℂ n k η)⁻¹ • canonIdem ℝ n k` when all
projections are nonzero. -/
theorem ringInverse_eq_sum_canonIdem (n : ℕ) {η : Multicomplex ℝ (n + 1)}
    (hη : ∀ k : Fin (2 ^ n), projℂ n k η ≠ 0) :
    Ring.inverse η = ∑ k : Fin (2 ^ n), (projℂ n k η)⁻¹ • canonIdem ℝ n k := by
  have hu : IsUnit η := (isUnit_iff_forall_projℂ_ne_zero n η).mpr hη
  let invη : Multicomplex ℝ (n + 1) := ∑ k : Fin (2 ^ n), (projℂ n k η)⁻¹ • canonIdem ℝ n k
  have hmul : invη * η = 1 := by
    apply (canonComplexEquiv n).injective
    funext k
    classical
    rw [← projℂ_apply, ← projℂ_apply, map_one, map_mul, map_sum]
    simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact inv_mul_cancel₀ (hη k)
  calc
    Ring.inverse η = Ring.inverse η * (invη * η) := by rw [hmul, mul_one]
    _ = (Ring.inverse η * η) * invη := by ring
    _ = 1 * invη := by rw [Ring.inverse_mul_cancel _ hu]
    _ = invη := one_mul _

end RealComplexCanonical

section Witnesses

/-- Concrete non-degenerate witness in the real tricomplex algebra `Multicomplex ℝ 3`:
4 orthogonal canonical idempotents, `ℂ`-dimension 4, distinct orbit cardinality 4,
a nontrivial zero divisor `1 + i_0 i_1`, and a nontrivial unit `1 + i_0 i_1 i_2`. -/
theorem tricomplex_canonIdem_witness :
    Module.finrank ℂ (Multicomplex ℝ 3) = 4 ∧
      Nat.card (Set.range (canonIdem ℝ 2)) = 4 ∧
      (∑ k : Fin 4, canonIdem ℝ 2 k) = 1 ∧
      canonIdem ℝ 2 0 * canonIdem ℝ 2 1 = 0 ∧
      (∃ ζ : Multicomplex ℝ 3, ζ ≠ 0 ∧ (1 + unit ℝ 3 0 * unit ℝ 3 1) * ζ = 0) ∧
      IsUnit (1 + unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2) := by
  have hdim : Module.finrank ℂ (Multicomplex ℝ 3) = 4 := by
    simpa using finrank_complex_eq_two_pow 2
  have hcard : Nat.card (Set.range (canonIdem ℝ 2)) = 4 := by
    simpa using card_range_canonIdem (R := ℝ) 2
  have hsum : (∑ k : Fin 4, canonIdem ℝ 2 k) = 1 := sum_canonIdem 2
  have hortho : canonIdem ℝ 2 0 * canonIdem ℝ 2 1 = 0 :=
    canonIdem_mul_of_ne 2 (by decide)
  have hzd : ∃ ζ : Multicomplex ℝ 3, ζ ≠ 0 ∧ (1 + unit ℝ 3 0 * unit ℝ 3 1) * ζ = 0 := by
    refine ⟨1 - unit ℝ 3 0 * unit ℝ 3 1, ?_, ?_⟩
    · intro h0
      have hu : unit ℝ 3 0 * unit ℝ 3 1 = 1 := (sub_eq_zero.mp h0).symm
      have hprod : prodUnit ℝ 3 {0, 1} = prodUnit ℝ 3 ∅ := by
        simpa [prodUnit_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)] using hu
      exact (by decide : ({0, 1} : Finset (Fin 3)) ≠ ∅) (prodUnit_injective (R := ℝ) 3 hprod)
    · calc
        (1 + unit ℝ 3 0 * unit ℝ 3 1) * (1 - unit ℝ 3 0 * unit ℝ 3 1)
            = 1 - (unit ℝ 3 0 * unit ℝ 3 0) * (unit ℝ 3 1 * unit ℝ 3 1) := by ring
        _ = 1 - (-1) * (-1) := by rw [unit_mul_unit, unit_mul_unit]
        _ = 0 := by ring
  have hunit : IsUnit (1 + unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2) := by
    let u := unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2
    have husq : u * u = -1 := by
      dsimp [u]
      calc
        (unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2) * (unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2)
            = (unit ℝ 3 0 * unit ℝ 3 0) * (unit ℝ 3 1 * unit ℝ 3 1) *
                (unit ℝ 3 2 * unit ℝ 3 2) := by ring
        _ = (-1) * (-1) * (-1) := by rw [unit_mul_unit, unit_mul_unit, unit_mul_unit]
        _ = -1 := by ring
    refine ⟨⟨1 + u, (2 : ℝ)⁻¹ • (1 - u), ?_, ?_⟩, rfl⟩
    · calc
        (1 + u) * ((2 : ℝ)⁻¹ • (1 - u))
            = (2 : ℝ)⁻¹ • ((1 + u) * (1 - u)) := by rw [mul_smul_comm]
        _ = (2 : ℝ)⁻¹ • (1 - u * u) := by congr 1; ring
        _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • (1 : Multicomplex ℝ 3)) := by
            rw [husq, sub_neg_eq_add, ← two_smul ℝ (1 : Multicomplex ℝ 3)]
        _ = 1 := by rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · calc
        ((2 : ℝ)⁻¹ • (1 - u)) * (1 + u)
            = (2 : ℝ)⁻¹ • ((1 - u) * (1 + u)) := by rw [smul_mul_assoc]
        _ = (2 : ℝ)⁻¹ • (1 - u * u) := by congr 1; ring
        _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • (1 : Multicomplex ℝ 3)) := by
            rw [husq, sub_neg_eq_add, ← two_smul ℝ (1 : Multicomplex ℝ 3)]
        _ = 1 := by rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact ⟨hdim, hcard, hsum, hortho, hzd, hunit⟩

end Witnesses

end Multicomplex
