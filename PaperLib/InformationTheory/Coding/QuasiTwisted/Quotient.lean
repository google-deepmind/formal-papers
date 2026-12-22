module

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.InformationTheory.Coding.LCD

import Mathlib.Algebra.Field.ZMod

/-!
# Constacyclic Quotient Equivalence, Interleaved Quasi-Twisted Submodules, and Dual Invariance

Algebraic quotient theory of constacyclic and quasi-twisted linear codes of length `m * ℓ` and
index `ℓ` over a commutative ring `R`, proved under standard Lean axioms and extending
`PaperLib.InformationTheory.Coding.ConstacyclicCode`,
`PaperLib.InformationTheory.Coding.CyclicIdempotent`, and
`PaperLib.InformationTheory.Coding.LCD`:

1. Constacyclic quotient isomorphism `InformationTheory.constacyclicQuotLinearEquiv` onto
   `R[X] ⧸ Ideal.span {X ^ m - C a}`, specialization `a = 1`, shift intertwining, and ideal image
   identification for generator-polynomial codes.
2. Coordinate deinterleaving `InformationTheory.qtDeinterleave`, shift iterate intertwining,
   Euclidean dot-product preservation, and `InformationTheory.qtQuotLinearEquiv`.
3. Bidirectional correspondence (`InformationTheory.qtCodeOfSubmodule`,
   `InformationTheory.qtSubmoduleOfCode`,
   `InformationTheory.isQuasiTwistedCode_iff_exists_submodule`), lattice and LCP transfer,
   dimension preservation, and Euclidean dual invariance.
4. Concrete separation example over `ZMod 5` exhibiting a `2`-dimensional
   `(fourUnitZModFive, 2)`-quasi-twisted code of length `4` that is not `(1, 2)`-quasi-cyclic.

## Main declarations

* `InformationTheory.constacyclicQuotLinearEquiv`,
  `InformationTheory.constacyclicQuotLinearEquiv_constacyclicShift`,
  `InformationTheory.qtDeinterleave`, `InformationTheory.qtQuotLinearEquiv`.
* `InformationTheory.qtCodeOfSubmodule`, `InformationTheory.qtSubmoduleOfCode`,
  `InformationTheory.isQuasiTwistedCode_iff_exists_submodule`,
  `InformationTheory.isCompl_qtCodeOfSubmodule_iff`,
  `InformationTheory.finrank_qtCodeOfSubmodule`,
  `InformationTheory.isQuasiTwistedCode_euclideanDual`,
  `InformationTheory.isQuasiCyclicCode_euclideanDual`.
* `InformationTheory.quinaryQTCode`, `InformationTheory.isQuasiTwistedCode_quinaryQTCode`,
  `InformationTheory.finrank_quinaryQTCode`,
  `InformationTheory.not_isQuasiCyclicCode_quinaryQTCode`.

## References

* Kanat Abdukhalikov, Duy Ho, San Ling, Gyanendra K. Verma, *Linear Complementary Pairs of
  Quasi-Cyclic and Quasi-Twisted Codes*, arXiv:2504.15231 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial TauCeti

namespace InformationTheory

/-! ### Constacyclic quotient linear equivalence -/

noncomputable section ConstacyclicQuotient

private lemma codewordToPoly_polyToCodeword_modByMonic_sub_C {R : Type*} [CommRing R] {m : ℕ}
    [NeZero m] (a : R) (f : R[X]) :
    codewordToPoly (polyToCodeword m (f %ₘ (X ^ m - C a))) = f %ₘ (X ^ m - C a) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact codewordToPoly_polyToCodeword_of_degree_lt
      (by simpa only [degree_X_pow_sub_C (NeZero.pos m) a] using
        degree_modByMonic_lt f (monic_X_pow_sub_C a (NeZero.ne m)))

private lemma codewordToPoly_modByMonic_sub_C_self {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (a : R) (v : Fin m → R) :
    (codewordToPoly v) %ₘ (X ^ m - C a) = codewordToPoly v := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (modByMonic_eq_self_iff (monic_X_pow_sub_C a (NeZero.ne m))).mpr
      (by rw [degree_X_pow_sub_C (NeZero.pos m) a]; exact degree_codewordToPoly_lt v)

/-- Over a commutative ring `R` with `m ≠ 0`, the canonical `R`-linear isomorphism
`(Fin m → R) ≃ₗ[R] (R[X] ⧸ Ideal.span {X ^ m - C a})` induced by
`Ideal.Quotient.mk _ ∘ codewordToPoly`, with inverse sending `Ideal.Quotient.mk _ f` to
`polyToCodeword m (f %ₘ (X ^ m - C a))`. -/
def constacyclicQuotLinearEquiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (a : R) :
    (Fin m → R) ≃ₗ[R] (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])) :=
  LinearEquiv.ofLinearMap
    ((Ideal.Quotient.mkₐ R (Ideal.span ({X ^ m - C a} : Set R[X]))).toLinearMap.comp
      codewordToPoly)
    (Submodule.liftQ ((Ideal.span ({X ^ m - C a} : Set R[X])).restrictScalars R)
      ((polyToCodeword m).comp (modByMonicHom (X ^ m - C a))) fun f hf ↦ by
        rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hf
        rw [LinearMap.mem_ker, LinearMap.comp_apply, modByMonicHom_apply,
          (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C a (NeZero.ne m))).mpr hf, map_zero])
    (LinearMap.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ (codewordToPoly (polyToCodeword m (f %ₘ (X ^ m - C a)))) =
        Ideal.Quotient.mk _ f
      rw [codewordToPoly_polyToCodeword_modByMonic_sub_C, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (dvd_modByMonic_sub f (X ^ m - C a)))
    (LinearMap.ext fun v ↦ by
      change polyToCodeword m ((codewordToPoly v) %ₘ (X ^ m - C a)) = v
      rw [codewordToPoly_modByMonic_sub_C_self, polyToCodeword_codewordToPoly])

/-- Defining equation for `constacyclicQuotLinearEquiv`. -/
theorem constacyclicQuotLinearEquiv_def (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (a : R) :
    (constacyclicQuotLinearEquiv R m a :
      (Fin m → R) → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))) =
      fun v ↦ Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) (codewordToPoly v) := (rfl)

/-- Forward evaluation of `constacyclicQuotLinearEquiv`. -/
@[simp, grind =]
theorem constacyclicQuotLinearEquiv_apply {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {a : R}
    (v : Fin m → R) :
    constacyclicQuotLinearEquiv R m a v =
      Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) (codewordToPoly v) := (rfl)

/-- Inverse evaluation of `constacyclicQuotLinearEquiv` on a quotient class `mk f`. -/
@[simp, grind =]
theorem constacyclicQuotLinearEquiv_symm_apply_mk {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {a : R} (f : R[X]) :
    (constacyclicQuotLinearEquiv R m a).symm
        (Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) f) =
      polyToCodeword m (f %ₘ (X ^ m - C a)) := (rfl)

/-- At `a = 1`, `constacyclicQuotLinearEquiv R m 1` agrees with `cyclicQuotLinearEquiv R m` via
the quotient algebra isomorphism induced by `C (1 : R) = 1`. -/
theorem constacyclicQuotLinearEquiv_one (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    (constacyclicQuotLinearEquiv R m 1).trans
      (Ideal.quotientEquivAlgOfEq R
        (I := Ideal.span ({X ^ m - C (1 : R)} : Set R[X]))
        (J := Ideal.span ({X ^ m - 1} : Set R[X])) (by rw [C_1])).toLinearEquiv =
      cyclicQuotLinearEquiv R m := by
  ext1 v
  exact Ideal.quotientEquivAlgOfEq_mk R (I := Ideal.span ({X ^ m - C (1 : R)} : Set R[X]))
    (J := Ideal.span ({X ^ m - 1} : Set R[X])) (by rw [C_1]) (codewordToPoly v)

/-- `constacyclicQuotLinearEquiv R m (c : R)` intertwines `constacyclicShift R m c` with
multiplication by `mk X`. -/
theorem constacyclicQuotLinearEquiv_constacyclicShift {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (c : Rˣ) (v : Fin m → R) :
    constacyclicQuotLinearEquiv R m (c : R) (constacyclicShift R m c v) =
      Ideal.Quotient.mk (Ideal.span ({X ^ m - C (c : R)} : Set R[X])) X *
        constacyclicQuotLinearEquiv R m (c : R) v := by
  rw [constacyclicQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply,
    codewordToPoly_constacyclicShift, ← map_mul, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr
    ⟨-C (v ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩), by ring⟩

/-- For `g ∣ X ^ m - C a`, `constacyclicQuotLinearEquiv R m a` maps `cyclicCodeOfGenPoly m g`
onto `Ideal.span {↑g}` in `R[X] ⧸ Ideal.span {X ^ m - C a}`. -/
theorem map_cyclicCodeOfGenPoly_constacyclicQuotLinearEquiv {R : Type*} [CommRing R] {m : ℕ}
    [NeZero m] {a : R} {g : R[X]} (hg : g ∣ X ^ m - C a) :
    (cyclicCodeOfGenPoly m g).map (constacyclicQuotLinearEquiv R m a).toLinearMap =
      (Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) g} :
        Set (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))).restrictScalars R := by
  ext x; rw [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ ?_, fun ⟨r, hrx⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    exact ⟨Ideal.Quotient.mk _ q, by
      rw [← hvx]; change constacyclicQuotLinearEquiv R m a v = _
      rw [constacyclicQuotLinearEquiv_apply, hq, map_mul]⟩
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨polyToCodeword m ((g * q) %ₘ (X ^ m - C a)), ?_, ?_⟩
    · rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_modByMonic_sub_C,
        modByMonic_eq_sub_mul_div]
      exact dvd_sub (dvd_mul_right g q) (dvd_mul_of_dvd_left hg _)
    · rw [hrx, ← map_mul]; change constacyclicQuotLinearEquiv R m a _ = _
      rw [← constacyclicQuotLinearEquiv_symm_apply_mk (g * q)]
      exact (constacyclicQuotLinearEquiv R m a).apply_symm_apply _

/-- Over a field `F` (`m ≠ 0`), for `g ∣ X ^ m - C a`, `Ideal.span {↑g}` in
`F[X] ⧸ Ideal.span {X ^ m - C a}` has dimension `m - g.natDegree`. -/
theorem finrank_ideal_span_mk_constacyclicQuot {F : Type*} [Field F] {m : ℕ} [NeZero m] {a : F}
    {g : F[X]} (hg : g ∣ X ^ m - C a) :
    Module.finrank F
        (Ideal.span {Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set F[X])) g}) =
      m - g.natDegree := by
  have hdim := (constacyclicQuotLinearEquiv F m a).finrank_map_eq (cyclicCodeOfGenPoly m g)
  rwa [map_cyclicCodeOfGenPoly_constacyclicQuotLinearEquiv hg,
    finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg] at hdim

end ConstacyclicQuotient

/-! ### Coordinate interleaving and quasi-twisted quotient isomorphism -/

section QuasiTwistedQuotient

/-- Over a semiring `R`, the `R`-linear deinterleaving isomorphism sending `v : Fin (m * ℓ) → R` to
the `ℓ`-tuple of length-`m` blocks `fun i j ↦ v (finProdFinEquiv (j, i))`. -/
def qtDeinterleave (R : Type*) [Semiring R] (m ℓ : ℕ) :
    (Fin (m * ℓ) → R) ≃ₗ[R] (Fin ℓ → (Fin m → R)) where
  toFun v i j := v (finProdFinEquiv (j, i))
  invFun w k := w (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun k ↦ by
    change v (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = v k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv w := funext fun _ ↦ funext fun _ ↦ by
    change w (finProdFinEquiv.symm (finProdFinEquiv _)).2
        (finProdFinEquiv.symm (finProdFinEquiv _)).1 = _
    rw [Equiv.symm_apply_apply]

/-- Defining equation for `qtDeinterleave`. -/
theorem qtDeinterleave_def (R : Type*) [Semiring R] (m ℓ : ℕ) :
    (qtDeinterleave R m ℓ : (Fin (m * ℓ) → R) → (Fin ℓ → (Fin m → R))) =
      fun v i j ↦ v (finProdFinEquiv (j, i)) := (rfl)

/-- Forward evaluation of `qtDeinterleave`. -/
@[simp, grind =]
theorem qtDeinterleave_apply {R : Type*} [Semiring R] {m ℓ : ℕ} (v : Fin (m * ℓ) → R) (i : Fin ℓ)
    (j : Fin m) : qtDeinterleave R m ℓ v i j = v (finProdFinEquiv (j, i)) := (rfl)

/-- Inverse evaluation of `qtDeinterleave`. -/
@[simp, grind =]
theorem qtDeinterleave_symm_apply {R : Type*} [Semiring R] {m ℓ : ℕ} (w : Fin ℓ → (Fin m → R))
    (k : Fin (m * ℓ)) :
    (qtDeinterleave R m ℓ).symm w k =
      w (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := (rfl)

private lemma cyclicShiftPerm_pow_val' {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (((cyclicShiftPerm n) ^ k) x : ℕ) = ((x : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Over a semiring `R` (`m, ℓ ≠ 0`), deinterleaving intertwines
`(constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ` with coordinatewise `constacyclicShiftEquiv R m c`. -/
theorem qtDeinterleave_constacyclicShiftEquiv_pow {R : Type*} [Semiring R] {m ℓ : ℕ} [NeZero m]
    [NeZero ℓ] (c : Rˣ) (v : Fin (m * ℓ) → R) (i : Fin ℓ) :
    qtDeinterleave R m ℓ (((constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ) v) i =
      constacyclicShiftEquiv R m c (qtDeinterleave R m ℓ v i) := by
  funext j; rw [qtDeinterleave_apply, constacyclicShiftEquiv_apply]
  let x : Fin (m * ℓ) := finProdFinEquiv ((cyclicShiftPerm m).symm j, i)
  have hm_pos : 0 < m := NeZero.pos m
  have hml_pos : 0 < m * ℓ := Nat.mul_pos hm_pos (NeZero.pos ℓ)
  have hji_lt : (i : ℕ) + ℓ * (j : ℕ) < m * ℓ := (finProdFinEquiv (j, i)).isLt
  by_cases hj0 : (j : ℕ) = 0
  · have hsymm : ((cyclicShiftPerm m).symm j : ℕ) = m - 1 := by
      rw [cyclicShiftPerm_symm_apply_val, hj0, zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hm_pos Nat.one_pos)]
    have hx_add : (x : ℕ) + ℓ = (i : ℕ) + m * ℓ := by
      change (i : ℕ) + ℓ * ((cyclicShiftPerm m).symm j : ℕ) + ℓ = _
      rw [hsymm]
      calc (i : ℕ) + ℓ * (m - 1) + ℓ = (i : ℕ) + ℓ * ((m - 1) + 1) := by ring
        _ = (i : ℕ) + m * ℓ := by rw [Nat.sub_add_cancel hm_pos, Nat.mul_comm]
    have hi_lt_ml : (i : ℕ) < m * ℓ := lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left ℓ hm_pos)
    have hshift : ((cyclicShiftPerm (m * ℓ)) ^ ℓ) x = finProdFinEquiv (j, i) := Fin.ext (by
      rw [cyclicShiftPerm_pow_val', hx_add, show (i : ℕ) + m * ℓ = (i : ℕ) + 1 * (m * ℓ) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt_ml]
      change _ = (i : ℕ) + ℓ * (j : ℕ); rw [hj0, mul_zero, add_zero])
    have hdiv : ((x : ℕ) + ℓ) / (m * ℓ) = 1 := by
      rw [hx_add, show (i : ℕ) + m * ℓ = (i : ℕ) + 1 * (m * ℓ) by ring,
        Nat.add_mul_div_right _ _ hml_pos, Nat.div_eq_of_lt hi_lt_ml, zero_add]
    have hres := constacyclicShiftEquiv_pow_apply_shift c ℓ v x
    rw [hshift, hdiv, pow_one] at hres
    simpa only [hj0, ↓reduceIte, qtDeinterleave_apply] using hres
  · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
    have hsymm : ((cyclicShiftPerm m).symm j : ℕ) = (j : ℕ) - 1 := by
      rw [cyclicShiftPerm_symm_apply_val,
        show (j : ℕ) + (m - 1) = ((j : ℕ) - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hx_add : (x : ℕ) + ℓ = (i : ℕ) + ℓ * (j : ℕ) := by
      change (i : ℕ) + ℓ * ((cyclicShiftPerm m).symm j : ℕ) + ℓ = _
      rw [hsymm]
      calc (i : ℕ) + ℓ * ((j : ℕ) - 1) + ℓ = (i : ℕ) + ℓ * (((j : ℕ) - 1) + 1) := by ring
        _ = (i : ℕ) + ℓ * (j : ℕ) := by rw [Nat.sub_add_cancel hj_pos]
    have hshift : ((cyclicShiftPerm (m * ℓ)) ^ ℓ) x = finProdFinEquiv (j, i) := Fin.ext (by
      rw [cyclicShiftPerm_pow_val', hx_add, Nat.mod_eq_of_lt hji_lt]; rfl)
    have hdiv : ((x : ℕ) + ℓ) / (m * ℓ) = 0 := by rw [hx_add, Nat.div_eq_of_lt hji_lt]
    have hres := constacyclicShiftEquiv_pow_apply_shift c ℓ v x
    rw [hshift, hdiv, pow_zero, Units.val_one, mul_one] at hres
    simpa only [hj0, ↓reduceIte, qtDeinterleave_apply] using hres

/-- Deinterleaving preserves the Euclidean dot product by summing blockwise dot products. -/
theorem qtDeinterleave_dotProduct {R : Type*} [Semiring R] {m ℓ : ℕ} (u v : Fin (m * ℓ) → R) :
    u ⬝ᵥ v = ∑ i : Fin ℓ, (qtDeinterleave R m ℓ u i) ⬝ᵥ (qtDeinterleave R m ℓ v i) := by
  simp only [dotProduct, qtDeinterleave_apply]
  rw [← Equiv.sum_comp finProdFinEquiv (fun k ↦ u k * v k), Fintype.sum_prod_type_right]

/-- Over a commutative ring `R` (`m ≠ 0`), the interleaved `R`-linear isomorphism
`(Fin (m * ℓ) → R) ≃ₗ[R] (Fin ℓ → (R[X] ⧸ Ideal.span {X ^ m - C a}))` obtained by composing
`qtDeinterleave` with coordinatewise `constacyclicQuotLinearEquiv`. -/
noncomputable def qtQuotLinearEquiv (R : Type*) [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R) :
    (Fin (m * ℓ) → R) ≃ₗ[R] (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))) :=
  (qtDeinterleave R m ℓ).trans (LinearEquiv.piCongrRight fun _ ↦ constacyclicQuotLinearEquiv R m a)

/-- Defining equation for `qtQuotLinearEquiv`. -/
theorem qtQuotLinearEquiv_def (R : Type*) [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R) :
    qtQuotLinearEquiv R m ℓ a =
      (qtDeinterleave R m ℓ).trans
        (LinearEquiv.piCongrRight fun _ ↦ constacyclicQuotLinearEquiv R m a) := (rfl)

/-- Forward evaluation of `qtQuotLinearEquiv` at coordinate `i : Fin ℓ`. -/
@[simp, grind =]
theorem qtQuotLinearEquiv_apply {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    (v : Fin (m * ℓ) → R) (i : Fin ℓ) :
    qtQuotLinearEquiv R m ℓ a v i =
      constacyclicQuotLinearEquiv R m a (qtDeinterleave R m ℓ v i) := (rfl)

/-- Inverse evaluation of `qtQuotLinearEquiv`. -/
@[simp, grind =]
theorem qtQuotLinearEquiv_symm_apply {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m]
    {a : R} (w : Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))) :
    (qtQuotLinearEquiv R m ℓ a).symm w =
      (qtDeinterleave R m ℓ).symm (fun i ↦ (constacyclicQuotLinearEquiv R m a).symm (w i)) := by
  ext k; rfl

/-- `qtQuotLinearEquiv R m ℓ (c : R)` intertwines `(constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ`
with coordinatewise multiplication by `mk X`. -/
theorem qtQuotLinearEquiv_constacyclicShiftEquiv_pow {R : Type*} [CommRing R] {m ℓ : ℕ}
    [NeZero m] [NeZero ℓ] (c : Rˣ) (v : Fin (m * ℓ) → R) (i : Fin ℓ) :
    qtQuotLinearEquiv R m ℓ (c : R) (((constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ) v) i =
      Ideal.Quotient.mk (Ideal.span ({X ^ m - C (c : R)} : Set R[X])) X *
        qtQuotLinearEquiv R m ℓ (c : R) v i := by
  rw [qtQuotLinearEquiv_apply, qtDeinterleave_constacyclicShiftEquiv_pow]
  exact constacyclicQuotLinearEquiv_constacyclicShift c (qtDeinterleave R m ℓ v i)

end QuasiTwistedQuotient

/-! ### Quasi-twisted submodule correspondence, LCP transfer, and Euclidean dual invariance -/

section SubmoduleCorrespondence

/-- The linear code of length `m * ℓ` associated with an `R_a`-submodule `M ≤ (Fin ℓ → R_a)` via
`(qtQuotLinearEquiv R m ℓ a).symm`. -/
noncomputable def qtCodeOfSubmodule (R : Type*) [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    LinearCode R (Fin (m * ℓ)) :=
  (M.restrictScalars R).map (qtQuotLinearEquiv R m ℓ a).symm.toLinearMap

/-- Defining equation for `qtCodeOfSubmodule`. -/
theorem qtCodeOfSubmodule_def (R : Type*) [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    qtCodeOfSubmodule R m ℓ a M =
      (M.restrictScalars R).map (qtQuotLinearEquiv R m ℓ a).symm.toLinearMap := (rfl)

/-- Membership in `qtCodeOfSubmodule R m ℓ a M` reduces to membership of
`qtQuotLinearEquiv R m ℓ a v` in `M`. -/
@[simp, grind =]
theorem mem_qtCodeOfSubmodule_iff {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    {M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))}
    {v : Fin (m * ℓ) → R} :
    v ∈ qtCodeOfSubmodule R m ℓ a M ↔ qtQuotLinearEquiv R m ℓ a v ∈ M := by
  rw [qtCodeOfSubmodule_def, Submodule.mem_map]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hv ↦ ⟨_, hv, (qtQuotLinearEquiv R m ℓ a).symm_apply_apply v⟩⟩
  subst h; change qtQuotLinearEquiv R m ℓ a ((qtQuotLinearEquiv R m ℓ a).symm w) ∈ M
  rwa [LinearEquiv.apply_symm_apply]

/-- Every code `qtCodeOfSubmodule R m ℓ (c : R) M` arising from an `R_c`-submodule is
`(c, ℓ)`-quasi-twisted. -/
theorem isQuasiTwistedCode_qtCodeOfSubmodule {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m]
    [NeZero ℓ] (c : Rˣ)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C (c : R)} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C (c : R)} : Set R[X])))) :
    IsQuasiTwistedCode c ℓ (qtCodeOfSubmodule R m ℓ (c : R) M) := fun v hv ↦ by
  rw [mem_qtCodeOfSubmodule_iff] at hv ⊢
  rw [show qtQuotLinearEquiv R m ℓ (c : R) (((constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ) v) =
      Ideal.Quotient.mk (Ideal.span ({X ^ m - C (c : R)} : Set R[X])) X •
        qtQuotLinearEquiv R m ℓ (c : R) v from
    funext (qtQuotLinearEquiv_constacyclicShiftEquiv_pow c v)]
  exact M.smul_mem _ hv

private lemma smul_mem_of_mk_X_smul_mem {R : Type*} [CommRing R] {m ℓ : ℕ} {a : R}
    (N : Submodule R (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))))
    (hX : ∀ w ∈ N, Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) X • w ∈ N)
    (r : R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])) {w : Fin ℓ → _} (hw : w ∈ N) :
    r • w ∈ N := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_smul]; exact N.add_mem hp hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hpow : ∀ k : ℕ, ∀ u ∈ N,
        (Ideal.Quotient.mk (Ideal.span ({X ^ m - C a} : Set R[X])) X) ^ k • u ∈ N := fun k u hu ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih => rw [pow_succ', mul_smul]; exact hX _ ih
    rw [mul_smul, smul_comm, show Ideal.Quotient.mk _ (C b) • w = b • w from
      algebraMap_smul _ b w]
    exact hpow n (b • w) (N.smul_mem b hw)

/-- The `R_c`-submodule of `Fin ℓ → R_c` corresponding to a `(c, ℓ)`-quasi-twisted code `C` of
length `m * ℓ`. -/
noncomputable def qtSubmoduleOfCode {R : Type*} [CommRing R] (m ℓ : ℕ) [NeZero m] [NeZero ℓ]
    {c : Rˣ} {C : LinearCode R (Fin (m * ℓ))} (hC : IsQuasiTwistedCode c ℓ C) :
    Submodule (R[X] ⧸ Ideal.span ({X ^ m - Polynomial.C (c : R)} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - Polynomial.C (c : R)} : Set R[X]))) where
  carrier := C.map (qtQuotLinearEquiv R m ℓ (c : R)).toLinearMap
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r {w} hw := smul_mem_of_mk_X_smul_mem
    (C.map (qtQuotLinearEquiv R m ℓ (c : R)).toLinearMap) (fun u hu ↦ by
      rw [Submodule.mem_map] at hu ⊢; obtain ⟨v, hv, rfl⟩ := hu
      refine ⟨((constacyclicShiftEquiv R (m * ℓ) c) ^ ℓ) v, hC v hv, funext fun i ↦ ?_⟩
      rw [LinearEquiv.coe_toLinearMap, Pi.smul_apply, smul_eq_mul]
      exact qtQuotLinearEquiv_constacyclicShiftEquiv_pow c v i) r hw

/-- Restricting scalars of `qtSubmoduleOfCode m ℓ hC` to `R` yields
`C.map (qtQuotLinearEquiv R m ℓ (c : R)).toLinearMap`. -/
theorem qtSubmoduleOfCode_def {R : Type*} [CommRing R] (m ℓ : ℕ) [NeZero m] [NeZero ℓ] {c : Rˣ}
    {C : LinearCode R (Fin (m * ℓ))} (hC : IsQuasiTwistedCode c ℓ C) :
    (qtSubmoduleOfCode m ℓ hC).restrictScalars R =
      C.map (qtQuotLinearEquiv R m ℓ (c : R)).toLinearMap := (rfl)

/-- Membership in `qtSubmoduleOfCode m ℓ hC` reduces to membership of the inverse image in `C`. -/
@[simp, grind =]
theorem mem_qtSubmoduleOfCode_iff {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    {c : Rˣ} {C : LinearCode R (Fin (m * ℓ))} (hC : IsQuasiTwistedCode c ℓ C)
    {w : Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - Polynomial.C (c : R)} : Set R[X]))} :
    w ∈ qtSubmoduleOfCode m ℓ hC ↔ (qtQuotLinearEquiv R m ℓ (c : R)).symm w ∈ C := by
  rw [← Submodule.restrictScalars_mem R, qtSubmoduleOfCode_def, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, h⟩ ↦ ?_,
    fun hw ↦ ⟨_, hw, (qtQuotLinearEquiv R m ℓ (c : R)).apply_symm_apply w⟩⟩
  subst h; simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hv

/-- Applying `qtCodeOfSubmodule` to `qtSubmoduleOfCode m ℓ hC` recovers `C`. -/
@[simp]
theorem qtCodeOfSubmodule_qtSubmoduleOfCode {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m]
    [NeZero ℓ] {c : Rˣ} {C : LinearCode R (Fin (m * ℓ))} (hC : IsQuasiTwistedCode c ℓ C) :
    qtCodeOfSubmodule R m ℓ (c : R) (qtSubmoduleOfCode m ℓ hC) = C := by
  ext v; rw [mem_qtCodeOfSubmodule_iff, mem_qtSubmoduleOfCode_iff, LinearEquiv.symm_apply_apply]

/-- Applying `qtSubmoduleOfCode` to the quasi-twisted code of `M` recovers `M`. -/
@[simp]
theorem qtSubmoduleOfCode_qtCodeOfSubmodule {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m]
    [NeZero ℓ] {c : Rˣ}
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C (c : R)} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C (c : R)} : Set R[X])))) :
    qtSubmoduleOfCode m ℓ (isQuasiTwistedCode_qtCodeOfSubmodule c M) = M := by
  ext w; rw [mem_qtSubmoduleOfCode_iff, mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply]

/-- A linear code `C ≤ Fin (m * ℓ) → R` (`m, ℓ ≠ 0`) is `(c, ℓ)`-quasi-twisted if and only if
it arises as `qtCodeOfSubmodule R m ℓ (c : R) M` for an `R_c`-submodule `M ≤ Fin ℓ → R_c`. -/
theorem isQuasiTwistedCode_iff_exists_submodule {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m]
    [NeZero ℓ] {c : Rˣ} {C : LinearCode R (Fin (m * ℓ))} :
    IsQuasiTwistedCode c ℓ C ↔
      ∃ M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - Polynomial.C (c : R)} : Set R[X]))
        (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - Polynomial.C (c : R)} : Set R[X]))),
        C = qtCodeOfSubmodule R m ℓ (c : R) M :=
  ⟨fun hC ↦ ⟨qtSubmoduleOfCode m ℓ hC, (qtCodeOfSubmodule_qtSubmoduleOfCode hC).symm⟩,
   fun ⟨M, hM⟩ ↦ hM ▸ isQuasiTwistedCode_qtCodeOfSubmodule c M⟩

@[simp]
theorem qtCodeOfSubmodule_bot {R : Type*} [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R) :
    qtCodeOfSubmodule R m ℓ a ⊥ = ⊥ := by ext v; simp

@[simp]
theorem qtCodeOfSubmodule_top {R : Type*} [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R) :
    qtCodeOfSubmodule R m ℓ a ⊤ = ⊤ := by ext v; simp

@[simp]
theorem qtCodeOfSubmodule_inf {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    (M₁ M₂ : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    qtCodeOfSubmodule R m ℓ a (M₁ ⊓ M₂) =
      qtCodeOfSubmodule R m ℓ a M₁ ⊓ qtCodeOfSubmodule R m ℓ a M₂ := by ext v; simp

@[simp]
theorem qtCodeOfSubmodule_sup {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    (M₁ M₂ : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    qtCodeOfSubmodule R m ℓ a (M₁ ⊔ M₂) =
      qtCodeOfSubmodule R m ℓ a M₁ ⊔ qtCodeOfSubmodule R m ℓ a M₂ := by
  ext v; simp only [mem_qtCodeOfSubmodule_iff, Submodule.mem_sup]
  refine ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ ⟨(qtQuotLinearEquiv R m ℓ a).symm y, ?_,
      (qtQuotLinearEquiv R m ℓ a).symm z, ?_, ?_⟩,
    fun ⟨u, hu, w, hw, h⟩ ↦ by subst h; exact ⟨_, hu, _, hw, (map_add _ u w).symm⟩⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hy
  · simpa only [LinearEquiv.apply_symm_apply] using hz
  · rw [← map_add, hyz, LinearEquiv.symm_apply_apply]

/-- `qtCodeOfSubmodule R m ℓ a` is injective on `R_a`-submodules. -/
theorem qtCodeOfSubmodule_injective {R : Type*} [CommRing R] (m ℓ : ℕ) [NeZero m] (a : R) :
    Function.Injective (qtCodeOfSubmodule R m ℓ a) := fun _ _ h ↦ by
  ext w
  simpa only [mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply] using
    SetLike.ext_iff.mp h ((qtQuotLinearEquiv R m ℓ a).symm w)

@[simp]
theorem qtCodeOfSubmodule_le_iff {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    {M₁ M₂ : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))} :
    qtCodeOfSubmodule R m ℓ a M₁ ≤ qtCodeOfSubmodule R m ℓ a M₂ ↔ M₁ ≤ M₂ := by
  refine ⟨fun h w hw ↦ ?_,
    fun h _ hv ↦ mem_qtCodeOfSubmodule_iff.mpr (h (mem_qtCodeOfSubmodule_iff.mp hv))⟩
  have hw' : (qtQuotLinearEquiv R m ℓ a).symm w ∈ qtCodeOfSubmodule R m ℓ a M₁ :=
    mem_qtCodeOfSubmodule_iff.mpr (by simpa only [LinearEquiv.apply_symm_apply] using hw)
  simpa only [mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply] using h hw'

/-- Linear complementary pairs of codes arising from `R_a`-submodules `M₁, M₂` correspond to
lattice complements in `Fin ℓ → R_a`. -/
theorem isCompl_qtCodeOfSubmodule_iff {R : Type*} [CommRing R] {m ℓ : ℕ} [NeZero m] {a : R}
    {M₁ M₂ : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))} :
    IsCompl (qtCodeOfSubmodule R m ℓ a M₁) (qtCodeOfSubmodule R m ℓ a M₂) ↔ IsCompl M₁ M₂ := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, isCompl_iff, disjoint_iff, codisjoint_iff,
    ← qtCodeOfSubmodule_inf, ← qtCodeOfSubmodule_sup, ← qtCodeOfSubmodule_bot m ℓ a,
    ← qtCodeOfSubmodule_top m ℓ a, (qtCodeOfSubmodule_injective m ℓ a).eq_iff,
    (qtCodeOfSubmodule_injective m ℓ a).eq_iff]

/-- Over a field `F` (`m ≠ 0`), `qtCodeOfSubmodule F m ℓ a M` has `F`-dimension equal to
`Module.finrank F (M.restrictScalars F)`. -/
theorem finrank_qtCodeOfSubmodule {F : Type*} [Field F] (m ℓ : ℕ) [NeZero m] (a : F)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X])))) :
    Module.finrank F (qtCodeOfSubmodule F m ℓ a M) = Module.finrank F (M.restrictScalars F) := by
  rw [qtCodeOfSubmodule_def]
  exact (qtQuotLinearEquiv F m ℓ a).symm.finrank_map_eq (M.restrictScalars F)

/-- Over a commutative semiring `R`, the `c`-constacyclic and `c⁻¹`-constacyclic shifts are
adjoints for the Euclidean dot product on `Fin n → R`. -/
theorem dotProduct_constacyclicShift {R : Type*} [CommSemiring R] {n : ℕ} (c : Rˣ)
    (u v : Fin n → R) :
    constacyclicShift R n c u ⬝ᵥ constacyclicShift R n c⁻¹ v = u ⬝ᵥ v := by
  simp only [dotProduct, constacyclicShift_apply]
  have hcoord : ∀ i : Fin n,
      (if (i : ℕ) = 0 then u ((cyclicShiftPerm n).symm i) * (c : R)
        else u ((cyclicShiftPerm n).symm i)) *
      (if (i : ℕ) = 0 then v ((cyclicShiftPerm n).symm i) * ((c⁻¹ : Rˣ) : R)
        else v ((cyclicShiftPerm n).symm i)) =
      u ((cyclicShiftPerm n).symm i) * v ((cyclicShiftPerm n).symm i) := fun i ↦ by
    split_ifs
    · calc (u ((cyclicShiftPerm n).symm i) * (c : R)) *
            (v ((cyclicShiftPerm n).symm i) * ((c⁻¹ : Rˣ) : R))
          = (u ((cyclicShiftPerm n).symm i) * v ((cyclicShiftPerm n).symm i)) *
              ((c : R) * ((c⁻¹ : Rˣ) : R)) := by ring
        _ = u ((cyclicShiftPerm n).symm i) * v ((cyclicShiftPerm n).symm i) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · rfl
  simp_rw [hcoord]
  exact Equiv.sum_comp (cyclicShiftPerm n).symm (fun i ↦ u i * v i)

/-- Over a commutative semiring `R`, iterating `(constacyclicShiftEquiv R n c) ^ k` and
`(constacyclicShiftEquiv R n c⁻¹) ^ k` preserves the Euclidean dot product on `Fin n → R`. -/
theorem dotProduct_constacyclicShiftEquiv_pow {R : Type*} [CommSemiring R] {n : ℕ} (c : Rˣ)
    (k : ℕ) (u v : Fin n → R) :
    ((constacyclicShiftEquiv R n c) ^ k) u ⬝ᵥ ((constacyclicShiftEquiv R n c⁻¹) ^ k) v =
      u ⬝ᵥ v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' _ k, pow_succ' _ k, mul_apply_eq_comp, mul_apply_eq_comp]
    exact (dotProduct_constacyclicShift c _ _).trans (ih u v)

/-- Over a commutative semiring `R`, the Euclidean dual of a `(c, p)`-quasi-twisted code is
`(c⁻¹, p)`-quasi-twisted. -/
theorem isQuasiTwistedCode_euclideanDual {R : Type*} [CommSemiring R] {n p : ℕ} {c : Rˣ}
    {C : LinearCode R (Fin n)} (hC : IsQuasiTwistedCode c p C) :
    IsQuasiTwistedCode c⁻¹ p (Submodule.euclideanDual C) := by
  intro v hv; rw [Submodule.mem_euclideanDual] at hv ⊢; intro u hu
  cases n with
  | zero => simp [Subsingleton.elim u 0]
  | succ m =>
    have hpow : ∀ k : ℕ, ((constacyclicShiftEquiv R (m + 1) c) ^ (p * k)) u ∈ C := fun k ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [Nat.mul_succ, Nat.add_comm (p * k) p, pow_add, mul_apply_eq_comp]; exact hC _ ih
    let w : Fin (m + 1) → R :=
      ((c⁻¹ ^ p : Rˣ) : R) • ((constacyclicShiftEquiv R (m + 1) c) ^ (p * m)) u
    have hw : w ∈ C := C.smul_mem _ (hpow m)
    have hshift : ((constacyclicShiftEquiv R (m + 1) c) ^ p) w = u := funext fun i ↦ by
      change ((constacyclicShiftEquiv R (m + 1) c) ^ p)
          (((c⁻¹ ^ p : Rˣ) : R) • ((constacyclicShiftEquiv R (m + 1) c) ^ (p * m)) u) i = u i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_apply_eq_comp, ← pow_add,
        Nat.add_comm p (p * m), ← Nat.mul_succ, constacyclicShiftEquiv_pow_mul]
      calc ((c⁻¹ ^ p : Rˣ) : R) * (u i * ((c ^ p : Rˣ) : R))
          = u i * (((c⁻¹ ^ p * c ^ p : Rˣ) : R)) := by rw [Units.val_mul]; ring
        _ = u i := by rw [← mul_pow, inv_mul_cancel, one_pow, Units.val_one, mul_one]
    calc u ⬝ᵥ ((constacyclicShiftEquiv R (m + 1) c⁻¹) ^ p) v
        = ((constacyclicShiftEquiv R (m + 1) c) ^ p) w ⬝ᵥ
            ((constacyclicShiftEquiv R (m + 1) c⁻¹) ^ p) v := by rw [hshift]
      _ = w ⬝ᵥ v := dotProduct_constacyclicShiftEquiv_pow c p w v
      _ = 0 := hv w hw

/-- Over a commutative semiring `R`, the Euclidean dual of an index-`p` quasi-cyclic code is
index-`p` quasi-cyclic. -/
theorem isQuasiCyclicCode_euclideanDual {R : Type*} [CommSemiring R] {n p : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsQuasiCyclicCode p C) :
    IsQuasiCyclicCode p (Submodule.euclideanDual C) := by
  rw [← isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode] at hC ⊢
  simpa only [inv_one] using isQuasiTwistedCode_euclideanDual hC

/-- Over a field `F`, when `c⁻¹ = c`, `qtCodeOfSubmodule F m ℓ (c : F) M` is LCD if and only if
`M` and the `F_c`-submodule of its Euclidean dual are lattice complements in `Fin ℓ → F_c`. -/
theorem isLCD_qtCodeOfSubmodule_iff_isCompl {F : Type*} [Field F] {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    {c : Fˣ} (hc : c⁻¹ = c)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (c : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (c : F)} : Set F[X])))) :
    Submodule.IsLCD (qtCodeOfSubmodule F m ℓ (c : F) M) ↔
      IsCompl M
        (qtSubmoduleOfCode m ℓ
          (show IsQuasiTwistedCode c ℓ
              (Submodule.euclideanDual (qtCodeOfSubmodule F m ℓ (c : F) M)) from by
            nth_rw 1 [← hc]; exact isQuasiTwistedCode_euclideanDual
              (isQuasiTwistedCode_qtCodeOfSubmodule c M))) := by
  have hdual :
      IsQuasiTwistedCode c ℓ (Submodule.euclideanDual (qtCodeOfSubmodule F m ℓ (c : F) M)) := by
    nth_rw 1 [← hc]
    exact isQuasiTwistedCode_euclideanDual (isQuasiTwistedCode_qtCodeOfSubmodule c M)
  rw [Submodule.isLCD_iff_isCompl]
  conv_lhs => rhs; rw [← qtCodeOfSubmodule_qtSubmoduleOfCode hdual]
  exact isCompl_qtCodeOfSubmodule_iff

end SubmoduleCorrespondence

/-! ### Concrete separation example over `ZMod 5` -/

section ConcreteExample

/-- Local primality fact equipping `ZMod 5` with its field structure. -/
local instance instFactPrimeFiveQT : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Generator tuple `(mk 1, mk X)` in
`Fin 2 → ((ZMod 5)[X] ⧸ Ideal.span {X ^ 2 - C (fourUnitZModFive : ZMod 5)})`. -/
noncomputable def quinaryQTGen :
    Fin 2 → ((ZMod 5)[X] ⧸
      Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) :=
  ![Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) 1,
    Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) X]

/-- Defining equation for `quinaryQTGen`. -/
theorem quinaryQTGen_def :
    quinaryQTGen =
      ![Ideal.Quotient.mk
          (Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) 1,
        Ideal.Quotient.mk
          (Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) X] := (rfl)

/-- The `R_4`-submodule over `ZMod 5` generated by `quinaryQTGen`. -/
noncomputable def quinaryQTSubmodule :
    Submodule ((ZMod 5)[X] ⧸ Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X]))
      (Fin 2 → ((ZMod 5)[X] ⧸
        Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X]))) :=
  Submodule.span _ {quinaryQTGen}

/-- Defining equation for `quinaryQTSubmodule`. -/
theorem quinaryQTSubmodule_def : quinaryQTSubmodule = Submodule.span _ {quinaryQTGen} := (rfl)

/-- Length-`4`, index-`2` `fourUnitZModFive`-quasi-twisted code over `ZMod 5` generated by
`(mk 1, mk X)`. -/
noncomputable def quinaryQTCode : LinearCode (ZMod 5) (Fin 4) :=
  qtCodeOfSubmodule (ZMod 5) 2 2 (fourUnitZModFive : ZMod 5) quinaryQTSubmodule

/-- Defining equation for `quinaryQTCode`. -/
theorem quinaryQTCode_def :
    quinaryQTCode =
      qtCodeOfSubmodule (ZMod 5) 2 2 (fourUnitZModFive : ZMod 5) quinaryQTSubmodule := (rfl)

private lemma qtQuotLinearEquiv_quinary_vec0 :
    qtQuotLinearEquiv (ZMod 5) 2 2 (fourUnitZModFive : ZMod 5) ![1, 0, 0, 1] = quinaryQTGen := by
  have hd : qtDeinterleave (ZMod 5) 2 2 ![1, 0, 0, 1] = ![![1, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  ext i; rw [qtQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply, hd, quinaryQTGen_def]
  fin_cases i
  · change Ideal.Quotient.mk _ (codewordToPoly (![1, 0] : Fin 2 → ZMod 5)) = Ideal.Quotient.mk _ 1
    congr 1; rw [codewordToPoly_def]; simp [Fin.sum_univ_two]
  · change Ideal.Quotient.mk _ (codewordToPoly (![0, 1] : Fin 2 → ZMod 5)) = Ideal.Quotient.mk _ X
    congr 1; rw [codewordToPoly_def]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.monomial_zero_left, map_zero, zero_add]
    rfl

private lemma qtQuotLinearEquiv_quinary_vec1 :
    qtQuotLinearEquiv (ZMod 5) 2 2 (fourUnitZModFive : ZMod 5) ![0, 4, 1, 0] =
      Ideal.Quotient.mk
          (Ideal.span ({X ^ 2 - C (fourUnitZModFive : ZMod 5)} : Set (ZMod 5)[X])) X •
        quinaryQTGen := by
  have hd : qtDeinterleave (ZMod 5) 2 2 ![0, 4, 1, 0] = ![![0, 1], ![4, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  ext i
  rw [qtQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply, hd, Pi.smul_apply, smul_eq_mul,
    quinaryQTGen_def]
  fin_cases i
  · change Ideal.Quotient.mk _ (codewordToPoly (![0, 1] : Fin 2 → ZMod 5)) =
      Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ 1
    rw [map_one, mul_one]; congr 1; rw [codewordToPoly_def]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.monomial_zero_left, map_zero, zero_add]
    rfl
  · change Ideal.Quotient.mk _ (codewordToPoly (![4, 0] : Fin 2 → ZMod 5)) =
      Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ X
    have h4 : codewordToPoly (![4, 0] : Fin 2 → ZMod 5) = C (fourUnitZModFive : ZMod 5) := by
      rw [codewordToPoly_def]; simp [Fin.sum_univ_two, coe_fourUnitZModFive]
    rw [h4, ← map_mul, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩

private lemma quinaryQTCode_eq_span :
    quinaryQTCode =
      Submodule.span (ZMod 5) (Set.range ![(![1, 0, 0, 1] : Fin 4 → ZMod 5), ![0, 4, 1, 0]]) := by
  have hmem0 : (![1, 0, 0, 1] : Fin 4 → ZMod 5) ∈ quinaryQTCode := by
    rw [quinaryQTCode_def, mem_qtCodeOfSubmodule_iff, qtQuotLinearEquiv_quinary_vec0,
      quinaryQTSubmodule_def]
    exact Submodule.subset_span rfl
  have hmem1 : (![0, 4, 1, 0] : Fin 4 → ZMod 5) ∈ quinaryQTCode := by
    rw [quinaryQTCode_def, mem_qtCodeOfSubmodule_iff, qtQuotLinearEquiv_quinary_vec1,
      quinaryQTSubmodule_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ by
    subst h; fin_cases i <;> assumption)
  rw [quinaryQTCode_def, mem_qtCodeOfSubmodule_iff, quinaryQTSubmodule_def,
    Submodule.mem_span_singleton] at hv
  obtain ⟨r, hr⟩ := hv; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  set P : (ZMod 5)[X] := X ^ 2 - C (fourUnitZModFive : ZMod 5)
  set q : (ZMod 5)[X] := f %ₘ P
  have hmk_eq : Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) f =
      Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) q :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨f /ₘ P, by
      dsimp only [q]; rw [modByMonic_eq_sub_mul_div]; ring⟩)
  have hdeg : q.degree < ((2 : ℕ) : WithBot ℕ) := by
    rw [← degree_X_pow_sub_C (by decide : 0 < 2) (fourUnitZModFive : ZMod 5)]
    exact degree_modByMonic_lt f (monic_X_pow_sub_C (fourUnitZModFive : ZMod 5) (NeZero.ne 2))
  have hq_expand : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    have hrec := (codewordToPoly_polyToCodeword_of_degree_lt hdeg).symm
    rw [codewordToPoly_def] at hrec
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      polyToCodeword_apply] at hrec
    conv_lhs =>
      rw [hrec, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  have hlin_q :
      Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) q • quinaryQTGen =
        q.coeff 0 • quinaryQTGen +
          q.coeff 1 • (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) X •
            quinaryQTGen) := by
    have hC0 : Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) (C (q.coeff 0)) •
        quinaryQTGen = q.coeff 0 • quinaryQTGen := algebraMap_smul _ (q.coeff 0) quinaryQTGen
    have hC1 : Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) (C (q.coeff 1)) •
        (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) X • quinaryQTGen) =
        q.coeff 1 • (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 5)[X])) X • quinaryQTGen) :=
      algebraMap_smul _ (q.coeff 1) _
    conv_lhs => rw [hq_expand, map_add, map_mul, add_smul, mul_smul, hC0, hC1]
  have hv_eq : v = q.coeff 0 • (![1, 0, 0, 1] : Fin 4 → ZMod 5) +
      q.coeff 1 • (![0, 4, 1, 0] : Fin 4 → ZMod 5) :=
    (qtQuotLinearEquiv (ZMod 5) 2 2 (fourUnitZModFive : ZMod 5)).injective (by
      rw [map_add, map_smul, map_smul, qtQuotLinearEquiv_quinary_vec0,
        qtQuotLinearEquiv_quinary_vec1, ← hlin_q, ← hmk_eq]; exact hr.symm)
  rw [hv_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨1, rfl⟩)))

/-- `quinaryQTCode` is `(fourUnitZModFive, 2)`-quasi-twisted. -/
theorem isQuasiTwistedCode_quinaryQTCode : IsQuasiTwistedCode fourUnitZModFive 2 quinaryQTCode := by
  rw [quinaryQTCode_def]
  exact isQuasiTwistedCode_qtCodeOfSubmodule fourUnitZModFive quinaryQTSubmodule

/-- `quinaryQTCode` has `ZMod 5`-dimension `2`. -/
theorem finrank_quinaryQTCode : Module.finrank (ZMod 5) quinaryQTCode = 2 := by
  let B : Fin 2 → Fin 4 → ZMod 5 := ![(![1, 0, 0, 1] : Fin 4 → ZMod 5), ![0, 4, 1, 0]]
  have hlin : LinearIndependent (ZMod 5) B := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc0 := congrFun hc 0; have hc2 := congrFun hc 2
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] at hc0 hc2
    fin_cases i <;> simp_all
  rw [quinaryQTCode_eq_span]
  change Module.finrank (ZMod 5) (Submodule.span (ZMod 5) (Set.range B)) = 2
  rw [finrank_span_eq_card hlin, Fintype.card_fin]

/-- `quinaryQTCode` is not `(1, 2)`-quasi-cyclic. -/
theorem not_isQuasiCyclicCode_quinaryQTCode : ¬ IsQuasiCyclicCode 2 quinaryQTCode := fun hqc ↦ by
  have hv0 : (![1, 0, 0, 1] : Fin 4 → ZMod 5) ∈ quinaryQTCode := by
    rw [quinaryQTCode_eq_span]; exact Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)
  have hshift := hqc _ hv0
  rw [quinaryQTCode_eq_span,
    show Set.range ![(![1, 0, 0, 1] : Fin 4 → ZMod 5), ![0, 4, 1, 0]] =
      {![1, 0, 0, 1], ![0, 4, 1, 0]} by ext x; simp [or_comm],
    Submodule.mem_span_pair] at hshift
  obtain ⟨a, b, hab⟩ := hshift
  have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h2 := congrFun hab 2
  have hs0 : ((cyclicShiftEquiv (ZMod 5) 4) ^ 2) ![1, 0, 0, 1] 0 = 0 := by
    rw [pow_two, mul_apply_eq_comp, cyclicShiftEquiv_apply, cyclicShiftEquiv_apply]; decide
  have hs1 : ((cyclicShiftEquiv (ZMod 5) 4) ^ 2) ![1, 0, 0, 1] 1 = 1 := by
    rw [pow_two, mul_apply_eq_comp, cyclicShiftEquiv_apply, cyclicShiftEquiv_apply]; decide
  have hs2 : ((cyclicShiftEquiv (ZMod 5) 4) ^ 2) ![1, 0, 0, 1] 2 = 1 := by
    rw [pow_two, mul_apply_eq_comp, cyclicShiftEquiv_apply, cyclicShiftEquiv_apply]; decide
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs0, hs1, hs2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
  have ha : a = 0 := by simpa using h0
  have hb : b = 1 := by simpa [ha] using h2
  rw [ha, hb] at h1; exact absurd h1 (by decide)

end ConcreteExample

end InformationTheory
