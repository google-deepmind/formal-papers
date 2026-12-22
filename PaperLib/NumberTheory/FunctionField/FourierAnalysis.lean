module

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import TauCeti.NumberTheory.AddCharacter.FiniteField
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Discrete Harmonic Analysis on Monic Polynomials over Finite Fields

This module develops discrete Fourier analysis on the monic degree-`n` polynomial strata
`𝕄_{F, n} = TauCeti.Polynomial.monicsOfDegree F n` over an arbitrary finite field `F`.

Built directly on the uniformizer convention `T⁻¹ = HahnSeries.single 1 1` of
`PaperLib.NumberTheory.FunctionField.LaurentInf`, `TauCeti.FiniteField.stdAddChar`, and
`TauCeti.Polynomial.monicsOfDegree`:

1. **Residue at infinity, polynomial embedding, and torus (`LaurentSeries.resInf`,
   `LaurentSeries.polyToLaurentInf`, `LaurentSeries.shiftPoly`, `LaurentSeries.InfTorus`)**:
   extracts the `T⁻¹`-coefficient `ξ.coeff 1`, embeds `k[X]` into `LaurentSeries k` agreeing with
   `RatFunc.toLaurentInf k ∘ algebraMap k[X] (RatFunc k)` over fields, evaluates the shifted
   pairing `resInf (T⁻ⁿ P Q) = ∑_{i < n} P_i Q_{n - 1 - i}`, and descends the residue to the
   canonical torus `𝕋_k = k((T⁻¹)) / k[T]`.
2. **Canonical additive character (`LaurentSeries.ffAddChar`, `LaurentSeries.ffAddCharTorus`)**:
   defines `e_F : AddChar (LaurentSeries F) ℂ` by composing `TauCeti.FiniteField.stdAddChar F`
   with `resInf` (and its descent to `InfTorus F`), establishing unit modulus, conjugation,
   `F[X]`-periodicity, specialization to `exp(2π i · val(resInf ξ) / p)` on `ZMod p`, and
   single-coordinate orthogonality.
3. **Single-field Fourier analysis on `𝕄_{F, n}` (`Polynomial.monicFourier`)**: establishes
   character orthogonality, Fourier inversion, Parseval–Plancherel, and the `L²` Plancherel norm
   identity on `TauCeti.Polynomial.monicsOfDegree F n`.
4. **Concrete witnesses**: explicit evaluations over `ZMod 3` at `n = 1`.

## Main declarations

* `LaurentSeries.resInf`, `LaurentSeries.polyToLaurentInf`,
  `LaurentSeries.polyToLaurentInf_eq_toLaurentInf`, `LaurentSeries.shiftPoly`,
  `LaurentSeries.resInf_shiftPoly_mul_eq_sum`, `LaurentSeries.InfTorus`,
  `LaurentSeries.resInfTorus`.
* `LaurentSeries.ffAddChar`, `LaurentSeries.ffAddChar_neg`, `LaurentSeries.norm_ffAddChar`,
  `LaurentSeries.ffAddChar_add_toLaurentInf_poly`, `LaurentSeries.ffAddChar_zmod`,
  `LaurentSeries.ffAddCharTorus`, `LaurentSeries.sum_ffAddChar_single_one`.
* `Polynomial.monicFourier`, `Polynomial.sum_monicsOfDegree_ffAddChar_shiftPoly`,
  `Polynomial.sum_monicsOfDegree_ffAddChar_shiftPoly_of_mem`,
  `Polynomial.sum_monicsOfDegree_ffAddChar_neg_shiftPoly_of_mem`,
  `Polynomial.monicFourier_inversion`, `Polynomial.monicFourier_parseval`,
  `Polynomial.monicFourier_plancherel_norm_sq`.

## References

* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped LaurentSeries Polynomial

/-! ### 1. Residue at Infinity, Polynomial Embedding, Shift, and Torus -/

namespace LaurentSeries

section Residue

/-- The residue at infinity `resInf ξ` of a Laurent series `ξ ∈ k((T⁻¹))`, defined as the
coefficient of `T⁻¹ = HahnSeries.single 1 1`. -/
def resInf {k : Type*} [Zero k] (ξ : LaurentSeries k) : k := ξ.coeff 1

/-- Definitional unfolding of `resInf`. -/
theorem resInf_def {k : Type*} [Zero k] (ξ : LaurentSeries k) : resInf ξ = ξ.coeff 1 := by
  unfold resInf; rfl

@[simp, grind =] theorem resInf_zero {k : Type*} [Zero k] :
    resInf (0 : LaurentSeries k) = 0 := by rw [resInf_def, HahnSeries.coeff_zero]

@[simp, grind =] theorem resInf_single {k : Type*} [Zero k] (n : ℤ) (c : k) :
    resInf (HahnSeries.single n c) = if n = 1 then c else 0 := by
  rw [resInf_def, HahnSeries.coeff_single]; by_cases h : n = 1 <;> simp [h, eq_comm]

@[grind =] theorem resInf_single_one {k : Type*} [Zero k] (c : k) :
    resInf (HahnSeries.single 1 c) = c := by simp

@[simp, grind =] theorem resInf_add {k : Type*} [AddMonoid k] (ξ η : LaurentSeries k) :
    resInf (ξ + η) = resInf ξ + resInf η := HahnSeries.coeff_add

@[simp, grind =] theorem resInf_neg {k : Type*} [AddGroup k] (ξ : LaurentSeries k) :
    resInf (-ξ) = -resInf ξ := HahnSeries.coeff_neg

@[simp, grind =] theorem resInf_sub {k : Type*} [AddGroup k] (ξ η : LaurentSeries k) :
    resInf (ξ - η) = resInf ξ - resInf η := HahnSeries.coeff_sub

@[simp, grind =] theorem resInf_smul {R k : Type*} [Zero R] [Zero k] [SMulWithZero R k]
    (c : R) (ξ : LaurentSeries k) : resInf (c • ξ) = c • resInf ξ := HahnSeries.coeff_smul

/-- `resInf` commutes with finite sums. -/
theorem resInf_sum {ι k : Type*} [AddCommMonoid k] (s : Finset ι) (f : ι → LaurentSeries k) :
    resInf (∑ i ∈ s, f i) = ∑ i ∈ s, resInf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, resInf_add, ih, Finset.sum_insert ha]

end Residue

section PolyEmbedding

/-- The canonical `k`-algebra embedding `k[X] →ₐ[k] k((T⁻¹))` sending `X ↦ T = single (-1) 1`.
Over a field `k`, this coincides with `RatFunc.toLaurentInf k ∘ algebraMap k[X] (RatFunc k)`. -/
noncomputable def polyToLaurentInf (k : Type*) [CommSemiring k] : k[X] →ₐ[k] LaurentSeries k :=
  Polynomial.aeval (HahnSeries.single (-1) (1 : k))

/-- Definitional unfolding of `polyToLaurentInf`. -/
theorem polyToLaurentInf_def (k : Type*) [CommSemiring k] :
    polyToLaurentInf k = Polynomial.aeval (HahnSeries.single (-1) (1 : k)) := by
  unfold polyToLaurentInf; rfl

@[simp, grind =] theorem polyToLaurentInf_X (k : Type*) [CommSemiring k] :
    polyToLaurentInf k Polynomial.X = HahnSeries.single (-1) 1 := by simp [polyToLaurentInf]

@[simp, grind =] theorem polyToLaurentInf_C (k : Type*) [CommSemiring k] (c : k) :
    polyToLaurentInf k (Polynomial.C c) = HahnSeries.C c := by
  simp [polyToLaurentInf, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]

@[simp, grind =] theorem polyToLaurentInf_X_pow (k : Type*) [CommSemiring k] (m : ℕ) :
    polyToLaurentInf k (Polynomial.X ^ m) = HahnSeries.single (-(m : ℤ)) 1 := by
  induction m with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, map_mul, ih, polyToLaurentInf_X, HahnSeries.single_mul_single, mul_one]
    have hexp : -(m : ℤ) + -1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]

/-- A polynomial monomial `c X^m` embeds as `HahnSeries.single (-m) c`. -/
theorem polyToLaurentInf_monomial (k : Type*) [CommSemiring k] (m : ℕ) (c : k) :
    polyToLaurentInf k (Polynomial.monomial m c) = HahnSeries.single (-(m : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polyToLaurentInf_C, polyToLaurentInf_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Coefficient formula for `polyToLaurentInf k p`: coefficients of `p` sit at exponents `≤ 0`. -/
@[simp, grind =] theorem coeff_polyToLaurentInf {k : Type*} [CommSemiring k]
    (p : k[X]) (n : ℤ) :
    (polyToLaurentInf k p).coeff n = if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial m c =>
    rw [polyToLaurentInf_monomial, HahnSeries.coeff_single]
    by_cases hn : n = -(m : ℤ)
    · subst hn
      rw [ite_eq_left rfl, ite_eq_left (by omega),
        show (-(-(m : ℤ))).toNat = m by omega, Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hn]
      split_ifs
      · exact (Polynomial.coeff_monomial_of_ne c (by omega)).symm
      · rfl

/-- Every embedded polynomial has zero residue at infinity. -/
@[simp, grind =] theorem resInf_polyToLaurentInf {k : Type*} [CommSemiring k] (p : k[X]) :
    resInf (polyToLaurentInf k p) = 0 := by
  rw [resInf_def, coeff_polyToLaurentInf, ite_eq_right (by omega)]

/-- Over a field `k`, `polyToLaurentInf k` coincides with `RatFunc.toLaurentInf k` composed with
`algebraMap k[X] (RatFunc k)`. -/
theorem polyToLaurentInf_eq_toLaurentInf {k : Type*} [Field k] (p : k[X]) :
    polyToLaurentInf k p = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) := by
  ext n; rw [coeff_polyToLaurentInf, RatFunc.coeff_toLaurentInf_poly]

/-- Every polynomial embedded via `RatFunc.toLaurentInf` has zero residue at infinity. -/
@[simp, grind =] theorem resInf_toLaurentInf_poly {k : Type*} [Field k] (p : k[X]) :
    resInf (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = 0 := by
  rw [← polyToLaurentInf_eq_toLaurentInf, resInf_polyToLaurentInf]

/-- The shifted polynomial `T⁻ⁿ P` in `LaurentSeries k`, realized as
`HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k P`. -/
noncomputable def shiftPoly {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) : LaurentSeries k :=
  HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k p

/-- Definitional unfolding of `shiftPoly`. -/
theorem shiftPoly_def {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) :
    shiftPoly n p = HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k p := by
  unfold shiftPoly; rfl

/-- Over a field `k`, `shiftPoly n p` equals `HahnSeries.single n 1 * toLaurentInf k p`. -/
theorem shiftPoly_eq_single_mul_toLaurentInf {k : Type*} [Field k] (n : ℕ) (p : k[X]) :
    shiftPoly n p =
      HahnSeries.single (n : ℤ) 1 * RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) := by
  rw [shiftPoly_def, polyToLaurentInf_eq_toLaurentInf]

@[simp, grind =] theorem shiftPoly_zero {k : Type*} [CommSemiring k] (n : ℕ) :
    shiftPoly n (0 : k[X]) = 0 := by rw [shiftPoly_def, map_zero, mul_zero]

@[simp, grind =] theorem shiftPoly_add {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n (p + q) = shiftPoly n p + shiftPoly n q := by
  rw [shiftPoly_def, shiftPoly_def, shiftPoly_def, map_add, mul_add]

@[simp, grind =] theorem shiftPoly_neg {k : Type*} [CommRing k] (n : ℕ) (p : k[X]) :
    shiftPoly n (-p) = -shiftPoly n p := by
  rw [shiftPoly_def, shiftPoly_def, map_neg, mul_neg]

@[simp, grind =] theorem shiftPoly_sub {k : Type*} [CommRing k] (n : ℕ) (p q : k[X]) :
    shiftPoly n (p - q) = shiftPoly n p - shiftPoly n q := by
  rw [shiftPoly_def, shiftPoly_def, shiftPoly_def, map_sub, mul_sub]

/-- Multiplying `shiftPoly n p` by `polyToLaurentInf k q` gives `shiftPoly n (p * q)`. -/
theorem shiftPoly_mul_polyToLaurentInf {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n p * polyToLaurentInf k q = shiftPoly n (p * q) := by
  rw [shiftPoly_def, shiftPoly_def, mul_assoc, ← map_mul]

/-- Symmetry of the bilinear pairing `(p, q) ↦ shiftPoly n p * polyToLaurentInf k q`. -/
theorem shiftPoly_mul_polyToLaurentInf_comm {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n p * polyToLaurentInf k q = shiftPoly n q * polyToLaurentInf k p := by
  rw [shiftPoly_mul_polyToLaurentInf, shiftPoly_mul_polyToLaurentInf, mul_comm]

/-- Coefficient formula for `shiftPoly n p`. -/
@[simp, grind =] theorem coeff_shiftPoly {k : Type*} [CommSemiring k]
    (n : ℕ) (p : k[X]) (m : ℤ) :
    (shiftPoly n p).coeff m = if m ≤ n then p.coeff ((n : ℤ) - m).toNat else 0 := by
  rw [shiftPoly_def, HahnSeries.coeff_single_mul, one_mul, coeff_polyToLaurentInf]
  by_cases hm : m ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left hm]; congr 2; omega
  · rw [ite_eq_right (by omega), ite_eq_right hm]

/-- The residue of `T⁻ⁿ P` is `P.coeff (n - 1)` for `1 ≤ n` and `0` for `n = 0`. -/
theorem resInf_shiftPoly {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) :
    resInf (shiftPoly n p) = if n = 0 then 0 else p.coeff (n - 1) := by
  rw [resInf_def, coeff_shiftPoly]
  rcases n with _ | n
  · simp
  · rw [ite_eq_left (by omega), ite_eq_right (Nat.succ_ne_zero n)]; congr 1; omega

/-- The residue of `T⁻ⁿ P Q` is `(P * Q).coeff (n - 1)` for `1 ≤ n` and `0` for `n = 0`. -/
theorem resInf_shiftPoly_mul {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    resInf (shiftPoly n p * polyToLaurentInf k q) =
      if n = 0 then 0 else (p * q).coeff (n - 1) := by
  rw [shiftPoly_mul_polyToLaurentInf, resInf_shiftPoly]

/-- Explicit bilinear-form formula for the residue of `T⁻ⁿ P Q`:
`resInf (shiftPoly n p * polyToLaurentInf k q)` equals
`∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i)` for all `n : ℕ` (including `n = 0`). -/
theorem resInf_shiftPoly_mul_eq_sum {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    resInf (shiftPoly n p * polyToLaurentInf k q) =
      ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i) := by
  rw [resInf_shiftPoly_mul]
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) n]

/-- Field-level formulation of `resInf_shiftPoly_mul_eq_sum` directly via `RatFunc.toLaurentInf`. -/
theorem resInf_single_mul_toLaurentInf_mul {k : Type*} [Field k] (n : ℕ) (p q : k[X]) :
    resInf (HahnSeries.single (n : ℤ) 1 *
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) *
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) q)) =
      ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i) := by
  rw [← polyToLaurentInf_eq_toLaurentInf, ← polyToLaurentInf_eq_toLaurentInf, ← shiftPoly_def,
    resInf_shiftPoly_mul_eq_sum]

end PolyEmbedding

section Torus

/-- The `k`-submodule of polynomials `k[X]` embedded in `LaurentSeries k`. -/
noncomputable def polySubmodule (k : Type*) [CommRing k] : Submodule k (LaurentSeries k) where
  carrier := Set.range (polyToLaurentInf k)
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨Polynomial.C c * p, ?_⟩
    rw [map_mul, polyToLaurentInf_C, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]

/-- Definitional carrier characterization of `polySubmodule`. -/
theorem polySubmodule_def (k : Type*) [CommRing k] :
    (polySubmodule k : Set (LaurentSeries k)) = Set.range (polyToLaurentInf k) := by
  unfold polySubmodule; rfl

/-- Membership characterization for `polySubmodule k`. -/
@[simp, grind =] theorem mem_polySubmodule {k : Type*} [CommRing k] (ξ : LaurentSeries k) :
    ξ ∈ polySubmodule k ↔ ∃ p : k[X], polyToLaurentInf k p = ξ := by
  unfold polySubmodule; rfl

/-- The canonical function-field torus `𝕋_k = k((T⁻¹)) / k[T]`. -/
abbrev InfTorus (k : Type*) [CommRing k] := LaurentSeries k ⧸ polySubmodule k

/-- The residue at infinity descended to the torus `InfTorus k = k((T⁻¹)) / k[T]`. -/
noncomputable def resInfTorus (k : Type*) [CommRing k] : InfTorus k →ₗ[k] k :=
  (polySubmodule k).liftQ (HahnSeries.coeff.linearMap (1 : ℤ)) <| by
    rintro _ ⟨p, rfl⟩; exact resInf_polyToLaurentInf p

@[simp, grind =] theorem resInfTorus_mk {k : Type*} [CommRing k] (ξ : LaurentSeries k) :
    resInfTorus k (Submodule.Quotient.mk ξ) = resInf ξ := by
  unfold resInfTorus; rfl

end Torus

/-! ### 2. Canonical Additive Character on Finite Fields -/

section FiniteFieldAddChar

/-- The canonical additive character `e_F : AddChar (LaurentSeries F) ℂ` of a finite field `F`,
defined by composing `TauCeti.FiniteField.stdAddChar F` with the residue at infinity `resInf`. -/
noncomputable def ffAddChar (F : Type*) [Field F] [Finite F] : AddChar (LaurentSeries F) ℂ :=
  (TauCeti.FiniteField.stdAddChar F).compAddMonoidHom (HahnSeries.coeff.addMonoidHom (1 : ℤ))

/-- Evaluation of `ffAddChar F` in terms of `TauCeti.FiniteField.stdAddChar F` and `resInf`. -/
theorem ffAddChar_apply {F : Type*} [Field F] [Finite F] (ξ : LaurentSeries F) :
    ffAddChar F ξ = TauCeti.FiniteField.stdAddChar F (resInf ξ) := by
  unfold ffAddChar resInf; rfl

/-- `ffAddChar F ξ` depends only on the residue `resInf ξ`. -/
theorem ffAddChar_eq_single_one {F : Type*} [Field F] [Finite F] (ξ : LaurentSeries F) :
    ffAddChar F ξ = ffAddChar F (HahnSeries.single 1 (resInf ξ)) := by
  simp only [ffAddChar_apply, resInf_single_one]

/-- Unit modulus: `‖ffAddChar F ξ‖ = 1` for every `ξ ∈ LaurentSeries F`. -/
@[simp, grind =] theorem norm_ffAddChar {F : Type*} [Field F] [Finite F] (ξ : LaurentSeries F) :
    ‖ffAddChar F ξ‖ = 1 := AddChar.norm_apply (TauCeti.FiniteField.stdAddChar F) (resInf ξ)

/-- Negation corresponds to complex conjugation: `ffAddChar F (-ξ) = conj (ffAddChar F ξ)`. -/
theorem ffAddChar_neg {F : Type*} [Field F] [Finite F] (ξ : LaurentSeries F) :
    ffAddChar F (-ξ) = starRingEnd ℂ (ffAddChar F ξ) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_ffAddChar ξ)]

/-- Subtraction law `ffAddChar F (ξ - η) = ffAddChar F ξ * conj (ffAddChar F η)`. -/
theorem ffAddChar_sub {F : Type*} [Field F] [Finite F] (ξ η : LaurentSeries F) :
    ffAddChar F (ξ - η) = ffAddChar F ξ * starRingEnd ℂ (ffAddChar F η) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ffAddChar_neg]

/-- `ffAddChar F` equals `1` on every embedded polynomial `polyToLaurentInf F P`. -/
@[simp, grind =] theorem ffAddChar_polyToLaurentInf {F : Type*} [Field F] [Finite F] (P : F[X]) :
    ffAddChar F (polyToLaurentInf F P) = 1 := by
  rw [ffAddChar_apply, resInf_polyToLaurentInf, AddChar.map_zero_eq_one]

/-- `F[X]`-periodicity of `ffAddChar F` under `polyToLaurentInf`. -/
@[simp, grind =] theorem ffAddChar_add_polyToLaurentInf {F : Type*} [Field F] [Finite F]
    (ξ : LaurentSeries F) (P : F[X]) :
    ffAddChar F (ξ + polyToLaurentInf F P) = ffAddChar F ξ := by
  rw [AddChar.map_add_eq_mul, ffAddChar_polyToLaurentInf, mul_one]

/-- `F[X]`-periodicity of `ffAddChar F` under `RatFunc.toLaurentInf`. -/
@[simp, grind =] theorem ffAddChar_add_toLaurentInf_poly {F : Type*} [Field F] [Finite F]
    (ξ : LaurentSeries F) (P : F[X]) :
    ffAddChar F (ξ + RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) P)) = ffAddChar F ξ := by
  rw [← polyToLaurentInf_eq_toLaurentInf, ffAddChar_add_polyToLaurentInf]

/-- Over a prime field `ZMod p`, `ffAddChar (ZMod p)` simplifies to
`Complex.exp (2 * Real.pi * Complex.I * ((resInf ξ).val : ℂ) / p)`. -/
theorem ffAddChar_zmod {p : ℕ} [Fact p.Prime] (ξ : LaurentSeries (ZMod p)) :
    ffAddChar (ZMod p) ξ =
      Complex.exp (2 * Real.pi * Complex.I * ((resInf ξ).val : ℂ) / (p : ℂ)) := by
  rw [ffAddChar_apply, TauCeti.FiniteField.stdAddChar_apply_eq_exp (p := p),
    Algebra.trace_self_apply]

/-- The canonical additive character `ffAddChar` descended to the torus `InfTorus F`. -/
noncomputable def ffAddCharTorus (F : Type*) [Field F] [Finite F] : AddChar (InfTorus F) ℂ :=
  (TauCeti.FiniteField.stdAddChar F).compAddMonoidHom (resInfTorus F).toAddMonoidHom

@[simp, grind =] theorem ffAddCharTorus_mk {F : Type*} [Field F] [Finite F]
    (ξ : LaurentSeries F) :
    ffAddCharTorus F (Submodule.Quotient.mk ξ) = ffAddChar F ξ := by
  change TauCeti.FiniteField.stdAddChar F (resInfTorus F (Submodule.Quotient.mk ξ)) =
    TauCeti.FiniteField.stdAddChar F (resInf ξ)
  rw [resInfTorus_mk]

/-- Unit modulus for `ffAddCharTorus` on `InfTorus F`. -/
@[simp, grind =] theorem norm_ffAddCharTorus {F : Type*} [Field F] [Finite F] (x : InfTorus F) :
    ‖ffAddCharTorus F x‖ = 1 :=
  AddChar.norm_apply (TauCeti.FiniteField.stdAddChar F) (resInfTorus F x)

/-- Conjugation law for `ffAddCharTorus` on `InfTorus F`. -/
theorem ffAddCharTorus_neg {F : Type*} [Field F] [Finite F] (x : InfTorus F) :
    ffAddCharTorus F (-x) = starRingEnd ℂ (ffAddCharTorus F x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_ffAddCharTorus x)]

/-- Single-coordinate character orthogonality on a finite field `F`:
`∑ g : F, ffAddChar F (HahnSeries.single 1 (a * g)) = if a = 0 then Nat.card F else 0`. -/
theorem sum_ffAddChar_single_one {F : Type*} [Field F] [Fintype F] (a : F) [Decidable (a = 0)] :
    ∑ g : F, ffAddChar F (HahnSeries.single 1 (a * g)) =
      if a = 0 then (Nat.card F : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [Nat.card_eq_fintype_card]
  · have hne : (TauCeti.FiniteField.stdAddChar F).mulShift a ≠ 1 :=
      mt (TauCeti.FiniteField.isPrimitive_stdAddChar F).mulShift_eq_one_iff.mp ha
    simpa [ffAddChar_apply, AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne

/-- Concrete character evaluation over `ZMod 3`:
`ffAddChar (ZMod 3) (single 1 1) = exp(2π i / 3)`. -/
theorem ffAddChar_single_one_zmod3 :
    ffAddChar (ZMod 3) (HahnSeries.single 1 (1 : ZMod 3)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [ffAddChar_zmod, resInf_single_one, ZMod.val_one]; norm_num

end FiniteFieldAddChar

end LaurentSeries

/-! ### 3. Single-Field Fourier Analysis on Monic Degree-`n` Polynomials -/

namespace Polynomial

section SingleFieldFourier

variable {F : Type*} [Field F] [Finite F]

/-- The discrete Fourier transform of `η : F[X] → ℂ` over the monic degree-`n` polynomial stratum
`TauCeti.Polynomial.monicsOfDegree F n`, evaluated at `ξ ∈ F((T⁻¹))`:
`η̂(ξ) = ∑_{G ∈ 𝕄_{F, n}} η(G) e_F(ξ G)`. -/
noncomputable def monicFourier (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) : ℂ :=
  ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
    η G * LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F G)

/-- Definitional unfolding of `monicFourier`. -/
theorem monicFourier_def (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n η ξ =
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        η G * LaurentSeries.ffAddChar F (ξ * LaurentSeries.polyToLaurentInf F G) := by
  unfold monicFourier; rfl

/-- Formulation of `monicFourier` directly in terms of `RatFunc.toLaurentInf`. -/
theorem monicFourier_eq_sum_toLaurentInf (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n η ξ =
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        η G * LaurentSeries.ffAddChar F
          (ξ * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) G)) :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf]

/-- Additivity of `monicFourier` in the weight function `η`. -/
theorem monicFourier_add (n : ℕ) (η₁ η₂ : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n (fun G ↦ η₁ G + η₂ G) ξ = monicFourier n η₁ ξ + monicFourier n η₂ ξ := by
  simp only [monicFourier, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `monicFourier` in the weight function `η`. -/
theorem monicFourier_smul (n : ℕ) (c : ℂ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n (fun G ↦ c * η G) ξ = c * monicFourier n η ξ := by
  simp only [monicFourier, mul_assoc, Finset.mul_sum]

/-- Evaluation of `monicFourier` at `ξ = 0` is the unweighted sum over `𝕄_{F, n}`. -/
@[simp, grind =] theorem monicFourier_zero_point (n : ℕ) (η : F[X] → ℂ) :
    monicFourier n η 0 = ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n, η G := by
  simp [monicFourier]

/-- `F[X]`-periodicity of `monicFourier` in the frequency argument `ξ`. -/
@[simp, grind =] theorem monicFourier_add_polyToLaurentInf (n : ℕ) (η : F[X] → ℂ)
    (ξ : LaurentSeries F) (P : F[X]) :
    monicFourier n η (ξ + LaurentSeries.polyToLaurentInf F P) = monicFourier n η ξ :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [add_mul, ← map_mul, LaurentSeries.ffAddChar_add_polyToLaurentInf]

private theorem coeff_lt_eq_zero_iff_eq_X_pow {n : ℕ} {P : F[X]}
    (hP : P ∈ TauCeti.Polynomial.monicsOfDegree F n) :
    (∀ j < n, P.coeff j = 0) ↔ P = X ^ n := by
  obtain ⟨hPm, hPdeg⟩ := TauCeti.Polynomial.mem_monicsOfDegree.mp hP
  refine ⟨fun h ↦ ?_, fun h j hj ↦ by rw [h, coeff_X_pow, ite_eq_right hj.ne]⟩
  ext m; rw [coeff_X_pow]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, h m hlt]
  · rw [ite_eq_left rfl, ← hPdeg]; exact hPm.leadingCoeff
  · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt)]

omit [Finite F] in
private theorem single_one_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    HahnSeries.single (1 : ℤ) (∑ i ∈ s, f i) = ∑ i ∈ s, HahnSeries.single (1 : ℤ) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, HahnSeries.single_add, ih, Finset.sum_insert ha]

/-- General character orthogonality on `TauCeti.Polynomial.monicsOfDegree F n`: for any polynomial
`P : F[X]`, `∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ P G)` equals `|F|^n` if all coefficients of `P` of index `< n`
vanish, and `0` otherwise. -/
theorem sum_monicsOfDegree_ffAddChar_shiftPoly (n : ℕ) (P : F[X])
    [Decidable (∀ j < n, P.coeff j = 0)] :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
      LaurentSeries.ffAddChar F
        (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if ∀ j < n, P.coeff j = 0 then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hstep1 :
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        LaurentSeries.ffAddChar F
          (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
        ∑ v : Fin n → F,
          ∏ i : Fin n,
            LaurentSeries.ffAddChar F (HahnSeries.single 1 (P.coeff (n - 1 - i.val) * v i)) := by
    rw [TauCeti.Polynomial.sum_monicsOfDegree]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LaurentSeries.ffAddChar_eq_single_one,
      LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm,
      LaurentSeries.resInf_shiftPoly_mul_eq_sum]
    have hsum :
        (∑ i ∈ Finset.range n,
          (TauCeti.Polynomial.monicOfCoeff v).coeff i * P.coeff (n - 1 - i)) =
          ∑ i : Fin n, P.coeff (n - 1 - i.val) * v i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [TauCeti.Polynomial.coeff_monicOfCoeff, mul_comm]
    rw [hsum, single_one_sum, AddChar.map_sum_eq_prod]
  have hfactor :
      (∑ v : Fin n → F,
        ∏ i : Fin n,
          LaurentSeries.ffAddChar F (HahnSeries.single 1 (P.coeff (n - 1 - i.val) * v i))) =
      ∏ i : Fin n, ∑ g : F,
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (P.coeff (n - 1 - i.val) * g)) := by
    simpa using (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset F))
      (fun (i : Fin n) (g : F) ↦
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (P.coeff (n - 1 - i.val) * g)))).symm
  rw [hstep1, hfactor]
  have hinner :
      ∏ i : Fin n, ∑ g : F,
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (P.coeff (n - 1 - i.val) * g)) =
      ∏ i : Fin n, if P.coeff (n - 1 - i.val) = 0 then (Nat.card F : ℂ) else 0 :=
    Finset.prod_congr rfl fun _ _ ↦ LaurentSeries.sum_ffAddChar_single_one _
  rw [hinner]
  split_ifs with hzero
  · have hconst :
        ∏ i : Fin n, (if P.coeff (n - 1 - i.val) = 0 then (Nat.card F : ℂ) else 0) =
          ∏ _ : Fin n, (Nat.card F : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hzero _ (by omega))
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · push Not at hzero
    obtain ⟨j, hjlt, hjne⟩ := hzero
    refine Finset.prod_eq_zero (i := ⟨n - 1 - j, by omega⟩) (Finset.mem_univ _) ?_
    have hidx : n - 1 - (n - 1 - j) = j := by omega
    rw [hidx, ite_eq_right hjne]

/-- Character orthogonality for monic polynomials `P ∈ TauCeti.Polynomial.monicsOfDegree F n`:
`∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ P G) = |F|^n` if `P = X^n`, and `0` otherwise. -/
theorem sum_monicsOfDegree_ffAddChar_shiftPoly_of_mem {n : ℕ} {P : F[X]}
    (hP : P ∈ TauCeti.Polynomial.monicsOfDegree F n) [Decidable (P = X ^ n)] :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
      LaurentSeries.ffAddChar F
        (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if P = X ^ n then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  rw [sum_monicsOfDegree_ffAddChar_shiftPoly]
  have hiff := coeff_lt_eq_zero_iff_eq_X_pow hP
  by_cases h : P = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Negated-frequency character orthogonality for `P ∈ TauCeti.Polynomial.monicsOfDegree F n`:
`∑ G ∈ 𝕄_{F, n}, e_F(-T⁻ⁿ P G) = |F|^n` if `P = X^n`, and `0` otherwise. -/
theorem sum_monicsOfDegree_ffAddChar_neg_shiftPoly_of_mem {n : ℕ} {P : F[X]}
    (hP : P ∈ TauCeti.Polynomial.monicsOfDegree F n) [Decidable (P = X ^ n)] :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
      LaurentSeries.ffAddChar F
        (-LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if P = X ^ n then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  have hrewrite :
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        LaurentSeries.ffAddChar F
          (-LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
        ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
          LaurentSeries.ffAddChar F
            (LaurentSeries.shiftPoly n (-P) * LaurentSeries.polyToLaurentInf F G) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [LaurentSeries.shiftPoly_neg]
  rw [hrewrite, sum_monicsOfDegree_ffAddChar_shiftPoly]
  have hiff : (∀ j < n, (-P).coeff j = 0) ↔ P = X ^ n := by
    simpa [Polynomial.coeff_neg] using coeff_lt_eq_zero_iff_eq_X_pow hP
  by_cases h : P = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Difference orthogonality on `𝕄_{F, n}`: for `P, Q ∈ TauCeti.Polynomial.monicsOfDegree F n`,
`∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ (P - Q) G) = |F|^n` if `P = Q`, and `0` otherwise. -/
theorem sum_monicsOfDegree_ffAddChar_shiftPoly_sub_of_mem {n : ℕ} {P Q : F[X]}
    (hP : P ∈ TauCeti.Polynomial.monicsOfDegree F n)
    (hQ : Q ∈ TauCeti.Polynomial.monicsOfDegree F n) [Decidable (P = Q)] :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
      LaurentSeries.ffAddChar F
        (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) =
      if P = Q then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  rw [sum_monicsOfDegree_ffAddChar_shiftPoly]
  obtain ⟨hPm, hPdeg⟩ := TauCeti.Polynomial.mem_monicsOfDegree.mp hP
  obtain ⟨hQm, hQdeg⟩ := TauCeti.Polynomial.mem_monicsOfDegree.mp hQ
  have hiff : (∀ j < n, (P - Q).coeff j = 0) ↔ P = Q := by
    refine ⟨fun h ↦ ?_, fun h j _ ↦ by simp [h]⟩
    ext m
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using h m hlt)
    · have hp1 : P.coeff m = 1 := hPdeg ▸ hPm.leadingCoeff
      have hq1 : Q.coeff m = 1 := hQdeg ▸ hQm.leadingCoeff
      rw [hp1, hq1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg ▸ hgt)]
  by_cases h : P = Q
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Discrete Fourier inversion on `𝕄_{F, n}`: for any `η : F[X] → ℂ` and
`P ∈ TauCeti.Polynomial.monicsOfDegree F n`,
`η P = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} monicFourier n η (T⁻ⁿ G) · e_F(-T⁻ⁿ G P)`. -/
theorem monicFourier_inversion {n : ℕ} (η : F[X] → ℂ) {P : F[X]}
    (hP : P ∈ TauCeti.Polynomial.monicsOfDegree F n) :
    η P = ((Nat.card F : ℂ) ^ n)⁻¹ *
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          LaurentSeries.ffAddChar F
            (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) := by
  classical
  have hq0 : ((Nat.card F : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum :
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          LaurentSeries.ffAddChar F
            (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
      (Nat.card F : ℂ) ^ n * η P := by
    simp only [monicFourier, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        ∀ H ∈ TauCeti.Polynomial.monicsOfDegree F n,
          ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
            η H * LaurentSeries.ffAddChar F
              (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F H) *
              LaurentSeries.ffAddChar F
                (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
          η H * (if H = P then (Nat.card F : ℂ) ^ n else 0) := by
      intro H hH
      have hterm :
          ∀ G : F[X],
            η H * LaurentSeries.ffAddChar F
              (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F H) *
              LaurentSeries.ffAddChar F
                (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
            η H * LaurentSeries.ffAddChar F
              (LaurentSeries.shiftPoly n (H - P) * LaurentSeries.polyToLaurentInf F G) := by
        intro G
        rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2
        rw [LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg,
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n H G,
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n P G]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_monicsOfDegree_ffAddChar_shiftPoly_sub_of_mem hH hP]
    rw [Finset.sum_congr rfl hinner]; simp [hP, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

/-- Parseval–Plancherel identity on `𝕄_{F, n}`: for any `η ζ : F[X] → ℂ`,
`∑_{P ∈ 𝕄_{F, n}} η(P) ζ(P) = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} η̂(T⁻ⁿ G) ζ̂(-T⁻ⁿ G)`. -/
theorem monicFourier_parseval (n : ℕ) (η ζ : F[X] → ℂ) :
    ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, η P * ζ P =
      ((Nat.card F : ℂ) ^ n)⁻¹ *
        ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
          monicFourier n η (LaurentSeries.shiftPoly n G) *
            monicFourier n ζ (-LaurentSeries.shiftPoly n G) := by
  classical
  have hq0 : ((Nat.card F : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum :
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          monicFourier n ζ (-LaurentSeries.shiftPoly n G) =
      (Nat.card F : ℂ) ^ n * ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, η P * ζ P := by
    calc ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
            monicFourier n η (LaurentSeries.shiftPoly n G) *
              monicFourier n ζ (-LaurentSeries.shiftPoly n G)
        = ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
            ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n,
              ∑ Q ∈ TauCeti.Polynomial.monicsOfDegree F n,
                η P * ζ Q * LaurentSeries.ffAddChar F
                  (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          simp only [monicFourier, Finset.sum_mul]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have harg :
              LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P +
                -LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F Q =
              LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G := by
            rw [LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg, neg_mul,
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n P G,
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n Q G]
          rw [← harg, AddChar.map_add_eq_mul]; ring
      _ = ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n,
            ∑ Q ∈ TauCeti.Polynomial.monicsOfDegree F n,
              η P * ζ Q *
                ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
                  LaurentSeries.ffAddChar F
                    (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n,
            ∑ Q ∈ TauCeti.Polynomial.monicsOfDegree F n,
              η P * ζ Q * (if P = Q then (Nat.card F : ℂ) ^ n else 0) :=
          Finset.sum_congr rfl fun _ hP ↦ Finset.sum_congr rfl fun _ hQ ↦ by
            rw [sum_monicsOfDegree_ffAddChar_shiftPoly_sub_of_mem hP hQ]
      _ = (Nat.card F : ℂ) ^ n * ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, η P * ζ P := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ hP ↦ by simp [hP, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

/-- Hermitian `L²` Plancherel norm identity on `𝕄_{F, n}`:
`∑_{P ∈ 𝕄_{F, n}} ‖η(P)‖² = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} ‖η̂(T⁻ⁿ G)‖²`. -/
theorem monicFourier_plancherel_norm_sq (n : ℕ) (η : F[X] → ℂ) :
    ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, ‖η P‖ ^ 2 =
      ((Nat.card F : ℝ) ^ n)⁻¹ *
        ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
          ‖monicFourier n η (LaurentSeries.shiftPoly n G)‖ ^ 2 := by
  have hconj : ∀ ξ : LaurentSeries F,
      monicFourier n (fun P ↦ starRingEnd ℂ (η P)) (-ξ) =
        starRingEnd ℂ (monicFourier n η ξ) := fun ξ ↦ by
    simp only [monicFourier, map_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_mul, LaurentSeries.ffAddChar_neg]
  have hparse := monicFourier_parseval (F := F) n η (fun P ↦ starRingEnd ℂ (η P))
  have hlhs :
      ∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, η P * starRingEnd ℂ (η P) =
        ((∑ P ∈ TauCeti.Polynomial.monicsOfDegree F n, ‖η P‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrhs :
      ((Nat.card F : ℂ) ^ n)⁻¹ *
        ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
          monicFourier n η (LaurentSeries.shiftPoly n G) *
            monicFourier n (fun P ↦ starRingEnd ℂ (η P)) (-LaurentSeries.shiftPoly n G) =
      ((((Nat.card F : ℝ) ^ n)⁻¹ *
        ∑ G ∈ TauCeti.Polynomial.monicsOfDegree F n,
          ‖monicFourier n η (LaurentSeries.shiftPoly n G)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hlhs, hrhs] at hparse
  exact_mod_cast hparse

end SingleFieldFourier

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem X_add_one_mem_monicsOfDegree_one_zmod3 :
    (X + 1 : (ZMod 3)[X]) ∈ TauCeti.Polynomial.monicsOfDegree (ZMod 3) 1 := by
  rw [TauCeti.Polynomial.mem_monicsOfDegree]
  have hlt : (1 : (ZMod 3)[X]).degree < (X : (ZMod 3)[X]).degree := by
    rw [degree_one, degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
  exact ⟨monic_X.add_of_left hlt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      natDegree_X]⟩

/-- Positive orthogonality witness over `ZMod 3` at `n = 1`: `P = X` yields `3`. -/
theorem sum_monicsOfDegree_one_X_zmod3 :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree (ZMod 3) 1,
      LaurentSeries.ffAddChar (ZMod 3)
        (LaurentSeries.shiftPoly 1 (X : (ZMod 3)[X]) *
          LaurentSeries.polyToLaurentInf (ZMod 3) G) = 3 := by
  have hX : (X : (ZMod 3)[X]) ∈ TauCeti.Polynomial.monicsOfDegree (ZMod 3) 1 :=
    TauCeti.Polynomial.mem_monicsOfDegree.mpr ⟨monic_X, natDegree_X⟩
  rw [sum_monicsOfDegree_ffAddChar_shiftPoly_of_mem hX]; simp

/-- Negative orthogonality witness over `ZMod 3` at `n = 1`: `P = X + 1` yields `0`. -/
theorem sum_monicsOfDegree_one_X_add_one_zmod3 :
    ∑ G ∈ TauCeti.Polynomial.monicsOfDegree (ZMod 3) 1,
      LaurentSeries.ffAddChar (ZMod 3)
        (LaurentSeries.shiftPoly 1 (X + 1 : (ZMod 3)[X]) *
          LaurentSeries.polyToLaurentInf (ZMod 3) G) = 0 := by
  have hne : (X + 1 : (ZMod 3)[X]) ≠ X ^ 1 := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) h; simp at hc
  rw [sum_monicsOfDegree_ffAddChar_shiftPoly_of_mem X_add_one_mem_monicsOfDegree_one_zmod3,
    ite_eq_right hne]

/-- Concrete Fourier inversion witness over `ZMod 3` at `n = 1` evaluated at `X + 1`. -/
theorem monicFourier_inversion_witness_zmod3 (η : (ZMod 3)[X] → ℂ) :
    η (X + 1) = (3 : ℂ)⁻¹ *
      ∑ G ∈ TauCeti.Polynomial.monicsOfDegree (ZMod 3) 1,
        monicFourier 1 η (LaurentSeries.shiftPoly 1 G) *
          LaurentSeries.ffAddChar (ZMod 3)
            (-(LaurentSeries.shiftPoly 1 G *
              LaurentSeries.polyToLaurentInf (ZMod 3) (X + 1))) := by
  simpa [Nat.card_zmod] using monicFourier_inversion η X_add_one_mem_monicsOfDegree_one_zmod3

end Witnesses

end Polynomial
