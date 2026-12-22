module

public import PaperLib.NumberTheory.ClassFieldHecke.ModularCosets

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order

/-!
# Classical Modular Polynomials and Kronecker's Congruence

For every positive integer `m`, this module constructs the classical modular polynomial
`Φ_m(X, Y) ∈ ℤ[Y][X]` (`TauCeti.ModularForm.modularPoly m`) satisfying
`Φ_m(X, j(τ)) = ∏_{t ∈ C(m)} (X - j(σ_t • τ))` where `C(m)` enumerates the upper-triangular
primitive `SL(2, ℤ)`-coset representatives of determinant `m`, proves diagonal monicity of
`-Φ_p(X, X)` for primes `p`, and establishes Kronecker's congruence modulo `p`.

## Main declarations

* `TauCeti.ModularForm.evalBivar`, `TauCeti.ModularForm.diagPoly`,
  `TauCeti.ModularForm.modularPoly`: bivariate evaluation, diagonal specialization, and the
  classical modular polynomial `Φ_m(X, Y) ∈ ℤ[X][X]`.
* `TauCeti.ModularForm.evalBivar_modularPoly_eq_prod`,
  `TauCeti.ModularForm.evalBivar_modularPoly_eq_zero_iff`: product factorization at `j(τ)` and
  isogeny vanishing criterion.
* `TauCeti.ModularForm.monic_neg_diagPoly_modularPoly_prime`,
  `TauCeti.ModularForm.isIntegral_j_of_evalBivar_modularPoly_eq_zero`: diagonal monicity of
  `-Φ_p(X, X)` and integrality of `j(τ)`.
* `TauCeti.ModularForm.kronecker_congruence_modularPoly`,
  `TauCeti.ModularForm.evalBivar_modularPoly_prime_mem_prime_ideal`: Kronecker's congruence modulo
  `p` and modulo prime ideals containing `p`.
-/

public section

open Complex Filter HahnSeries Matrix Polynomial Topology UpperHalfPlane
open scoped Manifold MatrixGroups PowerSeries

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti.ModularForm

/-! ### 4. Definition of `modularPoly m ∈ ℤ[X][X]` and the vanishing criterion -/

/-- Bivariate evaluation of `Φ ∈ ℤ[X][X]` at `(x, y)` in any commutative ring `R`:
`X` evaluates to `x` and the inner polynomial variable `Y` evaluates to `y`. -/
noncomputable def evalBivar {R : Type*} [CommRing R] (Φ : ℤ[X][X]) (x y : R) : R :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) y) x Φ

/-- Bivariate evaluation of `0` vanishes. -/
@[simp]
theorem evalBivar_zero {R : Type*} [CommRing R] (x y : R) : evalBivar 0 x y = 0 := by
  simp [evalBivar]

/-- Bivariate evaluation of `1` equals `1`. -/
@[simp]
theorem evalBivar_one {R : Type*} [CommRing R] (x y : R) : evalBivar 1 x y = 1 := by
  simp [evalBivar]

/-- Bivariate evaluation of the outer indeterminate `X` at `(x, y)` yields `x`. -/
@[simp]
theorem evalBivar_X {R : Type*} [CommRing R] (x y : R) : evalBivar Polynomial.X x y = x := by
  simp [evalBivar]

/-- Bivariate evaluation of a constant polynomial `C p` (with `p ∈ ℤ[X]`) at `(x, y)` evaluates `p`
at `y`. -/
@[simp]
theorem evalBivar_C {R : Type*} [CommRing R] (p : ℤ[X]) (x y : R) :
    evalBivar (Polynomial.C p) x y = Polynomial.eval₂ (Int.castRingHom R) y p := by
  simp [evalBivar]

/-- Bivariate evaluation preserves addition in the polynomial argument. -/
@[simp]
theorem evalBivar_add {R : Type*} [CommRing R] (Φ Ψ : ℤ[X][X]) (x y : R) :
    evalBivar (Φ + Ψ) x y = evalBivar Φ x y + evalBivar Ψ x y := by
  simp [evalBivar]

/-- Bivariate evaluation preserves subtraction in the polynomial argument. -/
@[simp]
theorem evalBivar_sub {R : Type*} [CommRing R] (Φ Ψ : ℤ[X][X]) (x y : R) :
    evalBivar (Φ - Ψ) x y = evalBivar Φ x y - evalBivar Ψ x y := by
  simp [evalBivar]

/-- Bivariate evaluation preserves multiplication in the polynomial argument. -/
@[simp]
theorem evalBivar_mul {R : Type*} [CommRing R] (Φ Ψ : ℤ[X][X]) (x y : R) :
    evalBivar (Φ * Ψ) x y = evalBivar Φ x y * evalBivar Ψ x y := by
  simp [evalBivar]

/-- Bivariate evaluation preserves natural-number powers in the polynomial argument. -/
@[simp]
theorem evalBivar_pow {R : Type*} [CommRing R] (Φ : ℤ[X][X]) (k : ℕ) (x y : R) :
    evalBivar (Φ ^ k) x y = evalBivar Φ x y ^ k := by
  simp [evalBivar, Polynomial.eval₂_pow]

/-- Ring homomorphisms commute with bivariate evaluation of integer polynomials. -/
theorem map_evalBivar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Φ : ℤ[X][X])
    (x y : R) : f (evalBivar Φ x y) = evalBivar Φ (f x) (f y) := by
  rw [evalBivar, evalBivar, Polynomial.hom_eval₂]
  congr 1
  ext n
  · simp
  · simp

/-- Diagonal specialization `Φ(X, X) ∈ ℤ[X]` of a bivariate integer polynomial `Φ ∈ ℤ[X][X]`. -/
noncomputable def diagPoly (Φ : ℤ[X][X]) : ℤ[X] :=
  Polynomial.eval₂ (RingHom.id ℤ[X]) Polynomial.X Φ

/-- Evaluating the diagonal specialization `diagPoly Φ` at `x` agrees with `evalBivar Φ x x`. -/
@[simp]
theorem eval₂_diagPoly {R : Type*} [CommRing R] (Φ : ℤ[X][X]) (x : R) :
    Polynomial.eval₂ (Int.castRingHom R) x (diagPoly Φ) = evalBivar Φ x x := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : diagPoly (p + q) = diagPoly p + diagPoly q := by
      simp only [diagPoly, Polynomial.eval₂_add]
    rw [hadd, Polynomial.eval₂_add, hp, hq, evalBivar_add]
  | monomial n a =>
    simp [diagPoly, evalBivar]

private theorem modPolyCoeff_eq_fun (m k : ℕ) :
    modPolyCoeff m k = fun τ ↦ (∏ t ∈ (cosetReps m).attach,
      (Polynomial.X - Polynomial.C (j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
        (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ)))).coeff k := by
  funext τ
  rw [modPolyCoeff_def, modPolyAt_def]

private theorem mdifferentiable_modPolyCoeff (m k : ℕ) : MDiff (modPolyCoeff m k) := by
  rw [modPolyCoeff_eq_fun]
  exact mdifferentiable_prod_X_sub_C_coeff _ _
    (fun t _ ↦ mdifferentiable_j_upperTriAct _ _ _ _ _) k

/-- The `k`-th coefficient of `modularPoly m` as an element of `ℤ[X]` (for `0 < m`). -/
private noncomputable def modPolyCoeffPoly (m : ℕ) (hm : 0 < m) (k : ℕ) : ℤ[X] :=
  (exists_aeval_j_eq (R := ℤ)
    (mdifferentiable_modPolyCoeff m k)
    (modPolyCoeff_smul_SL2Z hm k)
    (meromorphicAt_cuspFunction_modPolyCoeff hm k)
    (fun n _ ↦ laurentQExpansion_modPolyCoeff_mem_int_range hm k n)).choose

private theorem aeval_j_modPolyCoeffPoly {m : ℕ} (hm : 0 < m) (k : ℕ) (τ : ℍ) :
    Polynomial.aeval (j τ) (modPolyCoeffPoly m hm k) = modPolyCoeff m k τ :=
  (exists_aeval_j_eq (R := ℤ)
    (mdifferentiable_modPolyCoeff m k)
    (modPolyCoeff_smul_SL2Z hm k)
    (meromorphicAt_cuspFunction_modPolyCoeff hm k)
    (fun n _ ↦ laurentQExpansion_modPolyCoeff_mem_int_range hm k n)).choose_spec τ

private theorem modPolyCoeffPoly_eq_zero_of_gt {m : ℕ} (hm : 0 < m) {k : ℕ}
    (hk : (cosetReps m).card < k) : modPolyCoeffPoly m hm k = 0 := by
  apply aeval_j_injective (R := ℤ) Int.cast_injective
  funext τ
  dsimp only
  rw [aeval_j_modPolyCoeffPoly hm k τ, map_zero, modPolyCoeff_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_modPolyAt_le m τ).trans_lt hk)

/-- **The classical modular polynomial `Φ_m(X, Y) ∈ ℤ[Y][X]`**: for `m > 0`, it satisfies
`Φ_m(X, j(τ)) = ∏_{t ∈ C(m)} (X - j(σ_t • τ))`. -/
noncomputable def modularPoly (m : ℕ) : ℤ[X][X] :=
  if hm : 0 < m then
    ∑ k ∈ Finset.range ((cosetReps m).card + 1),
      Polynomial.C (modPolyCoeffPoly m hm k) * Polynomial.X ^ k
  else 1

private theorem map_modularPoly_eval_j {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    (modularPoly m).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) = modPolyAt m τ := by
  ext k
  rw [Polynomial.coeff_map]
  simp only [modularPoly, hm, ↓reduceDIte, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · have h := aeval_j_modPolyCoeffPoly hm k τ
    simpa [Polynomial.aeval_def, modPolyCoeff_def] using h
  · rw [map_zero]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg := natDegree_modPolyAt_le m τ
    omega

/-- Product factorization of the classical modular polynomial `Φ_m(x, j(τ))` over upper-triangular
primitive determinant-`m` coset representatives for `0 < m`. -/
theorem evalBivar_modularPoly_eq_prod {m : ℕ} (hm : 0 < m) (x : ℂ) (τ : ℍ) :
    evalBivar (modularPoly m) x (j τ) =
      ∏ t ∈ (cosetReps m).attach,
        (x - j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
          (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ)) := by
  rw [evalBivar, ← Polynomial.eval_map, map_modularPoly_eval_j hm τ, modPolyAt_def,
    Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun t _ ↦ by simp

private theorem sl_det_coe (γ : SL(2, ℤ)) : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.property

/-- **Vanishing criterion for `Φ_m`**: for `m > 0`, `Φ_m(j(τ₁), j(τ₂)) = 0` if and only if
`τ₁ = M • τ₂` for a primitive `2 × 2` integer matrix `M` of determinant `m`. -/
theorem evalBivar_modularPoly_eq_zero_iff {m : ℕ} (hm : 0 < m) (τ₁ τ₂ : ℍ) :
    evalBivar (modularPoly m) (j τ₁) (j τ₂) = 0 ↔
      ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = m),
        IsPrimitiveMatrix M ∧
          matToGL M (by rw [hM]; exact_mod_cast hm) • τ₂ = τ₁ := by
  rw [evalBivar_modularPoly_eq_prod hm (j τ₁) τ₂, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨t, _, ht0⟩
    rw [sub_eq_zero] at ht0
    obtain ⟨γ, hγ⟩ := ModularGroup.j_eq_j_iff.mp ht0.symm
    let M : Matrix (Fin 2) (Fin 2) ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m t.val
    have hdet : M.det = m := by
      simp only [M, Matrix.det_mul, sl_det_coe, one_mul, det_cosetMatrix t.property]
    refine ⟨M, hdet,
      (isPrimitiveMatrix_mul_left_iff γ _).mpr (isPrimitiveMatrix_cosetMatrix t.property), ?_⟩
    have hpos : 0 < (cosetMatrix m t.val).det := by
        rw [det_cosetMatrix t.property]; exact_mod_cast hm
    have hact : matToGL M (by rw [hdet]; exact_mod_cast hm) • τ₂ =
        γ • (matToGL (cosetMatrix m t.val) hpos • τ₂) :=
      matToGL_sl_mul_smul γ (cosetMatrix m t.val) hpos τ₂
    rw [hact, ← upperTriAct_eq_matToGL hm t.property τ₂, hγ]
  · rintro ⟨M, hdet, hprim, hact⟩
    obtain ⟨t, ⟨ht, γ, hγ⟩, _⟩ := existsUnique_cosetRep hm hdet hprim
    refine ⟨⟨t, ht⟩, Finset.mem_attach _ _, ?_⟩
    rw [sub_eq_zero, upperTriAct_eq_matToGL hm ht τ₂, ← hact]
    have hpos : 0 < (cosetMatrix m t).det := by rw [det_cosetMatrix ht]; exact_mod_cast hm
    have hM_eq : matToGL M (by rw [hdet]; exact_mod_cast hm) • τ₂ =
        γ • (matToGL (cosetMatrix m t) hpos • τ₂) := by
      rw [← matToGL_sl_mul_smul γ (cosetMatrix m t) hpos τ₂]
      congr 2
      ext i j
      simp [hγ]
    rw [hM_eq, j_smul_SL2Z]

/-! ### 5. Prime `p`: diagonal monicity and Kronecker's congruence -/

/-- For a prime `p`, `cosetReps p` consists of `(p, 0)` and `(1, b)` for `0 ≤ b < p`. -/
private theorem cosetReps_prime {p : ℕ} (hp : p.Prime) :
    cosetReps p = insert (p, 0) ((Finset.range p).image fun b ↦ (1, b)) := by
  ext ⟨a, b⟩
  rw [mem_cosetReps, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, _, hlt, _⟩
    rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | rfl
    · right
      rw [Nat.div_one] at hlt
      exact ⟨b, Finset.mem_range.mpr hlt, rfl⟩
    · left
      rw [Nat.div_self hp.pos] at hlt
      have hb0 : b = 0 := by omega
      exact Prod.ext rfl hb0
  · rintro (h | ⟨b', hb', h⟩)
    · rcases Prod.mk.inj h with ⟨ha, hb⟩
      rw [ha, hb]
      refine ⟨dvd_refl p, hp.ne_zero, ?_, ?_⟩
      · rw [Nat.div_self hp.pos]; omega
      · rw [Nat.div_self hp.pos]; simp
    · rcases Prod.mk.inj h with ⟨ha, hb⟩
      rw [← ha, ← hb]
      refine ⟨one_dvd p, hp.ne_zero, ?_, ?_⟩
      · rw [Nat.div_one]; exact Finset.mem_range.mp hb'
      · simp

/-- Evaluation of a nonzero integer polynomial `Q` at `j` has Laurent `q`-expansion of order
`-Q.natDegree` and leading coefficient `Q.leadingCoeff`. -/
private theorem orderTop_and_leadingCoeff_laurentQExpansion_aeval_j {Q : ℤ[X]} (hQ : Q ≠ 0) :
    (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) Q).orderTop =
        ((-(Q.natDegree : ℤ) : ℤ) : WithTop ℤ) ∧
      (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) Q).coeff
        (-(Q.natDegree : ℤ)) = (Q.leadingCoeff : ℂ) := by
  set d := Q.natDegree
  have hL : UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ Polynomial.aeval (j τ) Q) =
      ∑ k ∈ Finset.range (d + 1),
        HahnSeries.C (Q.coeff k : ℂ) * UpperHalfPlane.laurentQExpansion 1 j ^ k := by
    rw [Polynomial.laurentQExpansion_aeval_j, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [map_intCast]
  have hpow_lt : ∀ (k : ℕ) (n : ℤ), n < -(k : ℤ) →
      (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = 0 := by
    intro k n hn
    have hord : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤
        (UpperHalfPlane.laurentQExpansion 1 j ^ k).orderTop := by
      calc ((-(k : ℤ) : ℤ) : WithTop ℤ) = k • (-1 : WithTop ℤ) := by simp
        _ = k • (UpperHalfPlane.laurentQExpansion 1 j).orderTop := by
            rw [orderTop_laurentQExpansion_j]
        _ ≤ (UpperHalfPlane.laurentQExpansion 1 j ^ k).orderTop :=
            HahnSeries.orderTop_nsmul_le_orderTop_pow
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn).trans_le hord)
  have hpow_lead : ∀ k : ℕ, (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff (-(k : ℤ)) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hord1 : (UpperHalfPlane.laurentQExpansion 1 j ^ k).orderTop =
          ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
        refine HahnSeries.orderTop_eq_of_le (by simp [ih]) fun n hn ↦ ?_
        by_contra hlt
        exact hn (hpow_lt k n (lt_of_not_ge hlt))
      have hord2 : (UpperHalfPlane.laurentQExpansion 1 j).orderTop = (-1 : WithTop ℤ) :=
        orderTop_laurentQExpansion_j
      have hord1' : (UpperHalfPlane.laurentQExpansion 1 j ^ k).order = -(k : ℤ) := by
        have hne : UpperHalfPlane.laurentQExpansion 1 j ^ k ≠ 0 := fun h0 ↦ by
          rw [h0, HahnSeries.coeff_zero] at ih; exact zero_ne_one ih
        exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans hord1)
      have hord2' : (UpperHalfPlane.laurentQExpansion 1 j).order = -1 := by
        have hne : UpperHalfPlane.laurentQExpansion 1 j ≠ 0 := fun h0 ↦ by
          have := laurentQExpansion_j_coeff_neg_one; rw [h0, HahnSeries.coeff_zero] at this
          exact zero_ne_one this
        exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans hord2)
      have hsum : -((k + 1 : ℕ) : ℤ) = (UpperHalfPlane.laurentQExpansion 1 j ^ k).order +
          (UpperHalfPlane.laurentQExpansion 1 j).order := by
        rw [hord1', hord2']; push_cast; ring
      rw [hsum, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
        HahnSeries.leadingCoeff_eq, hord1', hord2', ih, laurentQExpansion_j_coeff_neg_one, mul_one]
  have hcoeff_lt : ∀ n : ℤ, n < -(d : ℤ) →
      (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) Q).coeff n = 0 := by
    intro n hn
    rw [hL, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      hpow_lt k n (by omega), mul_zero]
  have hcoeff_d :
      (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) Q).coeff (-(d : ℤ)) =
        (Q.leadingCoeff : ℂ) := by
    rw [hL, HahnSeries.coeff_sum, Finset.sum_eq_single d]
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hpow_lead d, mul_one,
        Polynomial.leadingCoeff]
    · intro k hk hkd
      have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
        hpow_lt k (-(d : ℤ)) (by omega), mul_zero]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  refine ⟨HahnSeries.orderTop_eq_of_le ?_ fun n hn ↦ ?_, hcoeff_d⟩
  · simp only [HahnSeries.mem_support, hcoeff_d, ne_eq, Int.cast_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  · by_contra hlt
    exact hn (hcoeff_lt n (lt_of_not_ge hlt))

/-- Helper: order and leading coefficient of a difference `f - g` when `f` has strictly smaller
order than `g` (or `g` has strictly smaller order than `f`). -/
private theorem orderTop_and_coeff_sub_of_lt_left {f g : LaurentSeries ℂ} {n : ℤ}
    (hf_lt : ∀ k < n, f.coeff k = 0) (hg_le : ∀ k ≤ n, g.coeff k = 0) (hf_ne : f.coeff n ≠ 0) :
    (f - g).orderTop = (n : WithTop ℤ) ∧ (f - g).coeff n = f.coeff n := by
  have hcn : (f - g).coeff n = f.coeff n := by
    rw [HahnSeries.coeff_sub, hg_le n le_rfl, sub_zero]
  refine ⟨HahnSeries.orderTop_eq_of_le (by simp [hcn, hf_ne]) fun k hk ↦ ?_, hcn⟩
  by_contra hlt
  have hkn : k < n := lt_of_not_ge hlt
  exact hk (by rw [HahnSeries.coeff_sub, hf_lt k hkn, hg_le k hkn.le, sub_self])

private theorem orderTop_and_coeff_sub_of_lt_right {f g : LaurentSeries ℂ} {n : ℤ}
    (hg_lt : ∀ k < n, g.coeff k = 0) (hf_le : ∀ k ≤ n, f.coeff k = 0) (hg_ne : g.coeff n ≠ 0) :
    (f - g).orderTop = (n : WithTop ℤ) ∧ (f - g).coeff n = -g.coeff n := by
  have hcn : (f - g).coeff n = -g.coeff n := by
    rw [HahnSeries.coeff_sub, hf_le n le_rfl, zero_sub]
  refine ⟨HahnSeries.orderTop_eq_of_le (by simp [hcn, hg_ne]) fun k hk ↦ ?_, hcn⟩
  by_contra hlt
  have hkn : k < n := lt_of_not_ge hlt
  exact hk (by rw [HahnSeries.coeff_sub, hf_le k hkn.le, hg_lt k hkn, sub_self])

/-- **Diagonal monicity for prime `p`**: the polynomial `-Φ_p(X, X) ∈ ℤ[X]` is monic (of degree
`2 p`). -/
theorem monic_neg_diagPoly_modularPoly_prime {p : ℕ} (hp : p.Prime) :
    (-diagPoly (modularPoly p)).Monic := by
  set D : ℤ[X] := diagPoly (modularPoly p)
  set pPos : ℕ+ := ⟨p, hp.pos⟩
  set p2Pos : ℕ+ := ⟨p ^ 2, pow_pos hp.pos 2⟩
  set J : LaurentSeries ℂ := UpperHalfPlane.laurentQExpansion 1 j
  set ζu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)
  -- Step 1: Express `laurentQExpansion p (aeval j D)` via `D` and via `cosetReps p`.
  have hval : ∀ τ : ℍ, Polynomial.aeval (j τ) D =
      (j τ - j (upperTriAct p 0 1 hp.pos one_pos τ)) *
      ∏ b ∈ Finset.range p, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ)) := by
    intro τ
    have h1 : Polynomial.aeval (j τ) D = evalBivar (modularPoly p) (j τ) (j τ) := by
      simp [D, Polynomial.aeval_def]
    rw [h1, evalBivar_modularPoly_eq_prod hp.pos (j τ) τ]
    have hnot : (p, 0) ∉ (Finset.range p).image (fun b ↦ (1, b)) := by
      intro h
      rcases Finset.mem_image.mp h with ⟨b, _, hb⟩
      exact hp.ne_one (Prod.mk.inj hb).1.symm
    have hattach : ∏ t ∈ (cosetReps p).attach,
        (j τ - j (upperTriAct t.val.1 t.val.2 (p / t.val.1)
          (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ)) =
        ∏ t ∈ cosetReps p,
          (if ha : 0 < t.1 then
            if hd : 0 < p / t.1 then
              j τ - j (upperTriAct t.1 t.2 (p / t.1) ha hd τ)
            else 1
          else 1) := by
      rw [← Finset.prod_attach (cosetReps p)]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [cosetReps_pos_a t.property, cosetReps_pos_d t.property, ↓reduceDIte]
    rw [hattach, cosetReps_prime hp, Finset.prod_insert hnot]
    have hd_p : 0 < p / p := by rw [Nat.div_self hp.pos]; exact one_pos
    simp only [hp.pos, hd_p, ↓reduceDIte]
    congr 1
    · congr 2
      ext
      simp [coe_upperTriAct, Nat.div_self hp.pos]
    · rw [Finset.prod_image (fun b₁ _ b₂ _ h ↦ (Prod.mk.inj h).2)]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hd_1 : 0 < p / 1 := by rw [Nat.div_one]; exact hp.pos
      simp only [one_pos, hd_1, ↓reduceDIte]
      congr 2
      ext
      simp [coe_upperTriAct]
  -- Compute the `p`-period Laurent expansion of the RHS product.
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hj_per : Function.Periodic (j ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← modular_T_smul]; exact j_smul_SL2Z ModularGroup.T τ
  have hmer_j_p : MeromorphicAt (cuspFunction (p : ℝ) j) 0 := by
    have h := meromorphicAt_of_analyticAt_qParam_pow_mul hpR p
      (by
        have hhan := analyticAt_cuspFunction_qParam_mul_j
        have hper_qj : Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 :=
          periodic_qParam_mul_j_comp_ofComplex
        have hfun : (fun τ : ℍ ↦ 𝕢 (p : ℝ) τ ^ p * j τ) = fun τ : ℍ ↦ 𝕢 1 τ * j τ := by
          funext τ
          rw [← mul_one (p : ℝ), TauCeti.Periodic.qParam_nat_mul_pow hp.ne_zero]
        rw [hfun]
        simpa [mul_one] using
          TauCeti.analyticAt_cuspFunction_nat_mul one_ne_zero hp.pos hper_qj hhan)
    exact h
  have hL_j_p : UpperHalfPlane.laurentQExpansion (p : ℝ) j = LaurentSeries.expand ℂ pPos J := by
    simpa [pPos, J, mul_one] using
      UpperHalfPlane.laurentQExpansion_pnat_mul hj_per meromorphicAt_cuspFunction_j pPos
  have hp0_mem : (p, 0) ∈ cosetReps p := by
    rw [cosetReps_prime hp]; exact Finset.mem_insert_self _ _
  have hmer_p0 := (meromorphicAt_and_laurentQExpansion_j_upperTriAct hp.pos hp0_mem)
  have hsub_p0 : (fun τ : ℍ ↦ j τ - j (upperTriAct p 0 1 hp.pos one_pos τ)) =
      j - fun τ ↦ j (upperTriAct (p, 0).1 (p, 0).2 (p / (p, 0).1)
        (cosetReps_pos_a hp0_mem) (cosetReps_pos_d hp0_mem) τ) := by
    funext τ; simp only [Pi.sub_apply]; congr 2; ext; simp [coe_upperTriAct, Nat.div_self hp.pos]
  have hmer_f0 : MeromorphicAt (cuspFunction (p : ℝ) fun τ : ℍ ↦
      j τ - j (upperTriAct p 0 1 hp.pos one_pos τ)) 0 := by
    rw [hsub_p0]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer_j_p hmer_p0.1
  have hL_f0 : UpperHalfPlane.laurentQExpansion (p : ℝ)
      (fun τ : ℍ ↦ j τ - j (upperTriAct p 0 1 hp.pos one_pos τ)) =
      LaurentSeries.expand ℂ pPos J - LaurentSeries.expand ℂ p2Pos J := by
    rw [hsub_p0, UpperHalfPlane.laurentQExpansion_sub hmer_j_p hmer_p0.1, hL_j_p, hmer_p0.2]
    congr 1
    have hp2 : (⟨(p, 0).1 ^ 2, pow_pos (cosetReps_pos_a hp0_mem) 2⟩ : ℕ+) = p2Pos :=
      PNat.eq (by simp [p2Pos])
    rw [hp2]
    change twistExpand (ζu ^ (p * 0)) p2Pos J = LaurentSeries.expand ℂ p2Pos J
    rw [mul_zero, pow_zero, twistExpand_one]
  have hmer_fb : ∀ b ∈ Finset.range p,
      MeromorphicAt (cuspFunction (p : ℝ) fun τ : ℍ ↦
        j τ - j (upperTriAct 1 b p one_pos hp.pos τ)) 0 ∧
      UpperHalfPlane.laurentQExpansion (p : ℝ)
        (fun τ : ℍ ↦ j τ - j (upperTriAct 1 b p one_pos hp.pos τ)) =
        LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J := by
    intro b hb
    have h1b : (1, b) ∈ cosetReps p := by
      rw [cosetReps_prime hp]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
    have hmer1b := meromorphicAt_and_laurentQExpansion_j_upperTriAct hp.pos h1b
    have hsub1b : (fun τ : ℍ ↦ j τ - j (upperTriAct 1 b p one_pos hp.pos τ)) =
        j - fun τ ↦ j (upperTriAct (1, b).1 (1, b).2 (p / (1, b).1)
          (cosetReps_pos_a h1b) (cosetReps_pos_d h1b) τ) := by
      funext τ; simp only [Pi.sub_apply]; congr 2; ext; simp [coe_upperTriAct]
    rw [hsub1b]
    refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer_j_p hmer1b.1, ?_⟩
    rw [UpperHalfPlane.laurentQExpansion_sub hmer_j_p hmer1b.1, hL_j_p, hmer1b.2]
    congr 1
    have h1eq : (⟨(1, b).1 ^ 2, pow_pos (cosetReps_pos_a h1b) 2⟩ : ℕ+) = 1 := PNat.eq rfl
    rw [h1eq]
    change twistExpand (ζu ^ (1 * b)) 1 J = twistLaurent (ζu ^ b) J
    simp [twistExpand_def]
  -- Helper for finset product of Laurent expansions.
  have hmer_prod : ∀ s : Finset ℕ, s ⊆ Finset.range p →
      MeromorphicAt (cuspFunction (p : ℝ) fun τ : ℍ ↦
        ∏ b ∈ s, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ))) 0 ∧
      UpperHalfPlane.laurentQExpansion (p : ℝ) (fun τ : ℍ ↦
        ∏ b ∈ s, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ))) =
        ∏ b ∈ s, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨UpperHalfPlane.meromorphicAt_cuspFunction_const 1,
        UpperHalfPlane.laurentQExpansion_one (p : ℝ)⟩
    | insert a s ha ih =>
      have has : a ∈ Finset.range p := hs (Finset.mem_insert_self a s)
      have hss : s ⊆ Finset.range p := fun x hx ↦ hs (Finset.mem_insert_of_mem hx)
      obtain ⟨hma, hla⟩ := hmer_fb a has
      obtain ⟨hms, hls⟩ := ih hss
      have hfun : (fun τ : ℍ ↦ ∏ b ∈ insert a s, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ))) =
          (fun τ ↦ j τ - j (upperTriAct 1 a p one_pos hp.pos τ)) *
          (fun τ ↦ ∏ b ∈ s, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ))) := by
        funext τ; simp [Finset.prod_insert ha]
      rw [hfun, Finset.prod_insert ha]
      exact ⟨UpperHalfPlane.meromorphicAt_cuspFunction_mul hma hms, by
        rw [UpperHalfPlane.laurentQExpansion_mul hma hms, hla, hls]⟩
  obtain ⟨hmer_P, hL_P⟩ := hmer_prod (Finset.range p) (Finset.Subset.refl _)
  have hL_D_p : UpperHalfPlane.laurentQExpansion (p : ℝ) (fun τ : ℍ ↦ Polynomial.aeval (j τ) D) =
      (LaurentSeries.expand ℂ pPos J - LaurentSeries.expand ℂ p2Pos J) *
        ∏ b ∈ Finset.range p, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J) := by
    have hfun : (fun τ : ℍ ↦ Polynomial.aeval (j τ) D) =
        (fun τ ↦ j τ - j (upperTriAct p 0 1 hp.pos one_pos τ)) *
        (fun τ ↦ ∏ b ∈ Finset.range p, (j τ - j (upperTriAct 1 b p one_pos hp.pos τ))) :=
      funext hval
    rw [hfun, UpperHalfPlane.laurentQExpansion_mul hmer_f0 hmer_P, hL_f0, hL_P]
  -- Compute exact order and leading coeff of the RHS product in `LaurentSeries ℂ`.
  have hJ_lt : ∀ k : ℤ, k < -1 → J.coeff k = 0 := fun k hk ↦
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (by rw [orderTop_laurentQExpansion_j]; exact WithTop.coe_lt_coe.mpr hk)
  have hJ_neg1 : J.coeff (-1) = 1 := laurentQExpansion_j_coeff_neg_one
  have hexp_lt : ∀ (d : ℕ+) (k : ℤ), k < -(d : ℤ) → (LaurentSeries.expand ℂ d J).coeff k = 0 := by
    intro d k hk
    by_cases h : (d : ℤ) ∣ k
    · obtain ⟨r, rfl⟩ := h
      rw [LaurentSeries.coeff_expand_mul]
      have hdpos : (0 : ℤ) < d := by exact_mod_cast d.pos
      exact hJ_lt r (by nlinarith)
    · exact LaurentSeries.coeff_expand_of_not_dvd d _ h
  have hexp_lead : ∀ d : ℕ+, (LaurentSeries.expand ℂ d J).coeff (-(d : ℤ)) = 1 := by
    intro d
    rw [show -(d : ℤ) = (d : ℤ) * (-1) by ring, LaurentSeries.coeff_expand_mul, hJ_neg1]
  have hp2 : 2 ≤ p := hp.two_le
  have hfac0 : (LaurentSeries.expand ℂ pPos J - LaurentSeries.expand ℂ p2Pos J).orderTop =
      ((-((p ^ 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
      (LaurentSeries.expand ℂ pPos J - LaurentSeries.expand ℂ p2Pos J).coeff
        (-((p ^ 2 : ℕ) : ℤ)) = -1 := by
    have h1 := orderTop_and_coeff_sub_of_lt_right
      (f := LaurentSeries.expand ℂ pPos J) (g := LaurentSeries.expand ℂ p2Pos J)
      (n := -((p ^ 2 : ℕ) : ℤ))
      (fun k hk ↦ hexp_lt p2Pos k hk)
      (fun k hk ↦ hexp_lt pPos k (by
        have : (p : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
        change k < -(p : ℤ); omega))
      (by rw [show -((p ^ 2 : ℕ) : ℤ) = -(p2Pos : ℤ) from rfl, hexp_lead p2Pos]; exact one_ne_zero)
    exact ⟨h1.1, by rw [h1.2, show -((p ^ 2 : ℕ) : ℤ) = -(p2Pos : ℤ) from rfl, hexp_lead p2Pos]⟩
  have hfacb : ∀ b : ℕ,
      (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J).orderTop =
        ((-(p : ℤ) : ℤ) : WithTop ℤ) ∧
      (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J).coeff (-(p : ℤ)) = 1 := by
    intro b
    have h1 := orderTop_and_coeff_sub_of_lt_left
      (f := LaurentSeries.expand ℂ pPos J) (g := twistLaurent (ζu ^ b) J)
      (n := -(p : ℤ))
      (fun k hk ↦ hexp_lt pPos k hk)
      (fun k hk ↦ by
        rw [coeff_twistLaurent, hJ_lt k (by omega), mul_zero])
      (by rw [show -(p : ℤ) = -(pPos : ℤ) from rfl, hexp_lead pPos]; exact one_ne_zero)
    exact ⟨h1.1, by rw [h1.2, show -(p : ℤ) = -(pPos : ℤ) from rfl, hexp_lead pPos]⟩
  -- Compute order and leading coeff of `∏ b ∈ s, (expand p J - twist (ζ^b) J)`.
  have hprod_lead : ∀ s : Finset ℕ,
      (∏ b ∈ s, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J)).orderTop =
        ((-((s.card * p : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
      (∏ b ∈ s, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J)).coeff
        (-((s.card * p : ℕ) : ℤ)) = 1 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp [HahnSeries.orderTop_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set A := LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ a) J
      set B := ∏ b ∈ s, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J)
      have hA : A.orderTop = ((-(p : ℤ) : ℤ) : WithTop ℤ) ∧ A.coeff (-(p : ℤ)) = 1 := hfacb a
      have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, HahnSeries.coeff_zero] at hA; exact zero_ne_one hA.2
      have hB_ne : B ≠ 0 := fun h0 ↦ by rw [h0, HahnSeries.coeff_zero] at ih; exact zero_ne_one ih.2
      have hAo : A.order = -(p : ℤ) :=
        WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hA_ne).trans hA.1)
      have hBo : B.order = -((s.card * p : ℕ) : ℤ) :=
        WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hB_ne).trans ih.1)
      have hsum : -(((s.card + 1) * p : ℕ) : ℤ) = A.order + B.order := by
        rw [hAo, hBo]; push_cast; ring
      have hc : (A * B).coeff (-(((s.card + 1) * p : ℕ) : ℤ)) = 1 := by
        rw [hsum, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
          HahnSeries.leadingCoeff_eq, hAo, hBo, hA.2, ih.2, mul_one]
      have hord : (A * B).orderTop = ((-(((s.card + 1) * p : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul A B, hA.1, ih.1, ← WithTop.coe_add]
        congr 1
        push_cast
        ring
      exact ⟨hord, hc⟩
  obtain ⟨hP_ord, hP_lead⟩ := hprod_lead (Finset.range p)
  rw [Finset.card_range, ← sq] at hP_ord hP_lead
  set A0 := LaurentSeries.expand ℂ pPos J - LaurentSeries.expand ℂ p2Pos J
  set B0 := ∏ b ∈ Finset.range p, (LaurentSeries.expand ℂ pPos J - twistLaurent (ζu ^ b) J)
  have hA0_ne : A0 ≠ 0 := fun h0 ↦ by
    have := hfac0.2; rw [h0, HahnSeries.coeff_zero] at this; norm_num at this
  have hB0_ne : B0 ≠ 0 := fun h0 ↦ by
    rw [h0, HahnSeries.coeff_zero] at hP_lead; exact zero_ne_one hP_lead
  have hA0o : A0.order = -((p ^ 2 : ℕ) : ℤ) :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hA0_ne).trans hfac0.1)
  have hB0o : B0.order = -((p ^ 2 : ℕ) : ℤ) :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hB0_ne).trans hP_ord)
  have hRHS_ord : (A0 * B0).orderTop = ((-((2 * p ^ 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul A0 B0, hfac0.1, hP_ord, ← WithTop.coe_add]
    congr 1
    push_cast
    ring
  have hRHS_lead : (A0 * B0).coeff (-((2 * p ^ 2 : ℕ) : ℤ)) = -1 := by
    have hsum : -((2 * p ^ 2 : ℕ) : ℤ) = A0.order + B0.order := by
      rw [hA0o, hB0o]; push_cast; ring
    rw [hsum, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
      HahnSeries.leadingCoeff_eq, hA0o, hB0o, hfac0.2, hP_lead, mul_one]
  -- Step 2: Compare with `expand p (laurentQExpansion 1 (aeval j D))`.
  have hD_per : Function.Periodic ((fun τ : ℍ ↦ Polynomial.aeval (j τ) D) ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← modular_T_smul, j_smul_SL2Z]
  have hL_D_exp : UpperHalfPlane.laurentQExpansion (p : ℝ) (fun τ : ℍ ↦ Polynomial.aeval (j τ) D) =
      LaurentSeries.expand ℂ pPos
        (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) D) := by
    simpa [pPos, mul_one] using
      UpperHalfPlane.laurentQExpansion_pnat_mul hD_per
        (Polynomial.meromorphicAt_cuspFunction_aeval_j D) pPos
  have hD_ne : D ≠ 0 := by
    intro h0
    have hzero : A0 * B0 = 0 := by
      rw [← hL_D_p, hL_D_exp, h0]
      simp
    rw [hzero, HahnSeries.coeff_zero] at hRHS_lead
    norm_num at hRHS_lead
  obtain ⟨hD_ord, hD_lead⟩ := orderTop_and_leadingCoeff_laurentQExpansion_aeval_j hD_ne
  have hEq : LaurentSeries.expand ℂ pPos
      (UpperHalfPlane.laurentQExpansion 1 fun τ : ℍ ↦ Polynomial.aeval (j τ) D) = A0 * B0 :=
    hL_D_exp.symm.trans hL_D_p
  have hord_eq := congrArg HahnSeries.orderTop hEq
  rw [LaurentSeries.orderTop_expand, hD_ord, hRHS_ord, ← WithTop.coe_nsmul] at hord_eq
  have hdeg : D.natDegree = 2 * p := by
    have hz : ((p : ℤ) * -(D.natDegree : ℤ)) = -((2 * p ^ 2 : ℕ) : ℤ) := by
      simpa [pPos] using WithTop.coe_injective hord_eq
    have : (p : ℤ) * (D.natDegree : ℤ) = (p : ℤ) * ((2 * p : ℕ) : ℤ) := by
      push_cast at hz ⊢; linarith
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) this
  have hlc_eq := congrArg (fun f : LaurentSeries ℂ ↦ f.coeff (-((2 * p ^ 2 : ℕ) : ℤ))) hEq
  have hmul_idx : -((2 * p ^ 2 : ℕ) : ℤ) = (pPos : ℤ) * -(D.natDegree : ℤ) := by
    rw [hdeg]; simp only [pPos, PNat.mk_coe]; push_cast; ring
  rw [hmul_idx, LaurentSeries.coeff_expand_mul, hD_lead, ← hmul_idx, hRHS_lead] at hlc_eq
  have hlc : D.leadingCoeff = -1 := Int.cast_injective (α := ℂ) (by simpa using hlc_eq)
  change (-D).Monic
  rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlc, neg_neg]

/-- Algebraic integrality of `j(τ)` whenever `Φ_p(j(τ), j(τ)) = 0` for a prime `p`. -/
theorem isIntegral_j_of_evalBivar_modularPoly_eq_zero {p : ℕ} (hp : p.Prime) {τ : ℍ}
    (h : evalBivar (modularPoly p) (j τ) (j τ) = 0) : IsIntegral ℤ (j τ) := by
  refine ⟨-diagPoly (modularPoly p), monic_neg_diagPoly_modularPoly_prime hp, ?_⟩
  change Polynomial.eval₂ (Int.castRingHom ℂ) (j τ) (-diagPoly (modularPoly p)) = 0
  rw [Polynomial.eval₂_neg, eval₂_diagPoly, h, neg_zero]

/-- **Kronecker's congruence in `(ZMod p)[X][X]`**: for prime `p`,
`Φ_p(X, Y) ≡ (X^p - Y)(X - Y^p) (mod p)`. -/
private theorem modularPoly_map_zmod {p : ℕ} (hp : p.Prime) :
    (modularPoly p).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (Polynomial.X ^ p - Polynomial.C Polynomial.X) *
        (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) := by
  have : Fact p.Prime := ⟨hp⟩
  set P : ℤ[X] := Polynomial.cyclotomic p ℤ
  have hP_monic : P.Monic := Polynomial.cyclotomic.monic p ℤ
  let S := AdjoinRoot P
  let ζS : S := AdjoinRoot.root P
  -- `ζS ^ p = 1` in `S`, giving a unit `ζSu : Sˣ`.
  have hζS_pow : ζS ^ p = 1 := by
    have hdvd : P ∣ (Polynomial.X ^ p - 1 : ℤ[X]) :=
      ⟨Polynomial.X - 1, (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p).symm⟩
    have h0 : Polynomial.aeval ζS (Polynomial.X ^ p - 1 : ℤ[X]) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have hP0 : Polynomial.aeval ζS P = 0 := (AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self
      rw [hq, map_mul, hP0, zero_mul]
    simpa [sub_eq_zero] using h0
  let ζSu : Sˣ := ⟨ζS, ζS ^ (p - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζS_pow],
    by rw [← pow_succ, Nat.sub_add_cancel hp.pos, hζS_pow]⟩
  -- Embedding `ι : S →+* ℂ` sending `ζS ↦ exp(2πi / p)` is injective.
  have hζC : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hP_C : Polynomial.eval₂ (Int.castRingHom ℂ)
      (Complex.exp (2 * Real.pi * Complex.I / p)) P = 0 := by
    simpa [P, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int,
      ← Polynomial.IsRoot.def] using hζC.isRoot_cyclotomic hp.pos
  let ι : S →+* ℂ := AdjoinRoot.lift (Int.castRingHom ℂ)
    (Complex.exp (2 * Real.pi * Complex.I / p)) hP_C
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    have hdiv := Polynomial.modByMonic_add_div f P
    set r := f %ₘ P
    have hr_eval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / p))
        (r.map (Int.castRingHom ℚ)) = 0 := by
      have hf_eval : Polynomial.eval₂ (Int.castRingHom ℂ)
          (Complex.exp (2 * Real.pi * Complex.I / p)) f = 0 := by
        rw [← AdjoinRoot.lift_mk hP_C f]
        exact hx
      have hr0 : Polynomial.eval₂ (Int.castRingHom ℂ)
          (Complex.exp (2 * Real.pi * Complex.I / p)) r = 0 := by
        have := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ)
          (Complex.exp (2 * Real.pi * Complex.I / p))) hdiv
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_C, zero_mul, add_zero] at this
        exact this.trans hf_eval
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext fun _ ↦ by simp
      rw [hcomp]
      exact hr0
    have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp.pos
    have hdvd_q : Polynomial.cyclotomic p ℚ ∣ r.map (Int.castRingHom ℚ) := by
      rw [hζC.minpoly_eq_cyclotomic_of_irreducible hirr]
      exact minpoly.dvd ℚ _ hr_eval
    have hr_zero : r = 0 := by
      by_contra hne
      have hrmap_ne : r.map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_q hrmap_ne
      have hdeg_lt : r.degree < P.degree := Polynomial.degree_modByMonic_lt f hP_monic
      have hnat_lt : r.natDegree < P.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff hne).mpr hdeg_lt
      have hdeg_map : (r.map (Int.castRingHom ℚ)).natDegree = r.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective r
      have hP_deg : (Polynomial.cyclotomic p ℚ).natDegree = P.natDegree := by
        rw [← Polynomial.map_cyclotomic_int p ℚ]
        exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
      omega
    have hdvd_P : P ∣ f := by
      rw [← hdiv, hr_zero, zero_add]
      exact dvd_mul_right P _
    exact (AdjoinRoot.mk_eq_zero (f := P)).mpr hdvd_P
  -- Reduction homomorphism `ψ : S →+* ZMod p` sending `ζS ↦ 1`.
  have hP_ZMod : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (1 : ZMod p) P = 0 := by
    rw [← Polynomial.eval_map,
      show P.map (Int.castRingHom (ZMod p)) = Polynomial.cyclotomic p (ZMod p) by simp [P]]
    rw [Polynomial.eval_one_cyclotomic_prime]
    simp
  let ψ : S →+* ZMod p := AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 hP_ZMod
  have hψu : Units.map ψ.toMonoidHom ζSu = 1 :=
    Units.ext (AdjoinRoot.lift_root hP_ZMod)
  -- Lift the Laurent-series identity `eval_Y Φ_p (expand p J) = formalModPoly p ζ` from `ℂ` to `S`.
  set pPos : ℕ+ := ⟨p, hp.pos⟩
  set JS : LaurentSeries S := HahnSeries.mapRingHom (Int.castRingHom S) jLaurentZ
  set JC : LaurentSeries ℂ := UpperHalfPlane.laurentQExpansion 1 j
  set ζCu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)
  have hιu : Units.map ι.toMonoidHom ζSu = ζCu :=
    Units.ext (AdjoinRoot.lift_root hP_C)
  have hEq_C : (modularPoly p).map
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom ℂ))
        (LaurentSeries.expand ℂ pPos JC)) = formalModPoly p ζCu := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    rw [Polynomial.coeff_map]
    -- Show both sides equal `laurentQExpansion p (modPolyCoeff p k)`.
    have hcoeff_k : (modularPoly p).coeff k =
        if k < (cosetReps p).card + 1 then modPolyCoeffPoly p hp.pos k else 0 := by
      simp [modularPoly, hp.pos, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h1per : Function.Periodic ((modPolyCoeff p k) ∘ ofComplex) 1 :=
      UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
        rw [← modular_T_smul]; exact modPolyCoeff_smul_SL2Z hp.pos k ModularGroup.T τ
    have hexp := UpperHalfPlane.laurentQExpansion_pnat_mul h1per
      (meromorphicAt_cuspFunction_modPolyCoeff hp.pos k) pPos
    simp only [pPos, PNat.mk_coe, mul_one] at hexp
    have hRHS : UpperHalfPlane.laurentQExpansion (p : ℝ) (modPolyCoeff p k) =
        (formalModPoly p ζCu).coeff k := by
      have hprod := laurentQExpansion_prod_X_sub_C_coeff (cosetReps p).attach
        (by exact_mod_cast hp.pos : (0 : ℝ) < p)
        (fun t τ ↦ j (upperTriAct t.val.1 t.val.2 (p / t.val.1)
          (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ))
        (fun t _ ↦ (meromorphicAt_and_laurentQExpansion_j_upperTriAct hp.pos t.property).1) k
      rw [modPolyCoeff_eq_fun p k, hprod.2]
      refine congrArg (fun F : (LaurentSeries ℂ)[X] ↦ F.coeff k) ?_
      rw [formalModPoly_def]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [(meromorphicAt_and_laurentQExpansion_j_upperTriAct hp.pos t.property).2,
          mapRingHom_jLaurentZ]
    rw [← hRHS, hexp, hcoeff_k]
    split_ifs with hk
    · have hmod := funext (aeval_j_modPolyCoeffPoly hp.pos k)
      rw [← hmod, Polynomial.laurentQExpansion_aeval_j]
      change Polynomial.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
          ((LaurentSeries.expand ℂ pPos).toRingHom JC) (modPolyCoeffPoly p hp.pos k) =
        (LaurentSeries.expand ℂ pPos).toRingHom
          (Polynomial.eval₂ (HahnSeries.C.comp (algebraMap ℤ ℂ)) JC (modPolyCoeffPoly p hp.pos k))
      rw [Polynomial.hom_eval₂]
      congr 1
      exact Subsingleton.elim _ _
    · have hzero : modPolyCoeffPoly p hp.pos k = 0 :=
        modPolyCoeffPoly_eq_zero_of_gt hp.pos (by omega)
      have hmod := funext (aeval_j_modPolyCoeffPoly hp.pos k)
      rw [← hmod, hzero]
      simp
  have hEq_S : (modularPoly p).map
      (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom S))
        (LaurentSeries.expand S pPos JS)) = formalModPoly p ζSu := by
    apply Polynomial.map_injective (HahnSeries.mapRingHom ι)
      (HahnSeries.mapRingHom_injective hι_inj)
    rw [map_formalModPoly ι p ζSu, hιu, ← hEq_C, Polynomial.map_map]
    congr 1
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro n
      simp
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, mapRingHom_expand]
      dsimp only [JS]
      rw [← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp]
      have hcomp : ι.comp (Int.castRingHom S) = Int.castRingHom ℂ := RingHom.ext fun _ ↦ by simp
      rw [hcomp, mapRingHom_jLaurentZ]
  -- Now apply `ψ : S →+* ZMod p` (sending `ζS ↦ 1`) to `hEq_S`.
  set Jp : LaurentSeries (ZMod p) := HahnSeries.mapRingHom (Int.castRingHom (ZMod p)) jLaurentZ
  set Yp : LaurentSeries (ZMod p) := LaurentSeries.expand (ZMod p) pPos Jp
  have hFrob : Yp = Jp ^ p := by
    have hcard : (pPos : ℕ) = Fintype.card (ZMod p) := by simp [pPos, ZMod.card]
    simpa [Yp, ZMod.card] using FiniteField.LaurentSeries.expand_card pPos hcard Jp
  have hEq_ZMod :
      ((modularPoly p).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))).map
        (Polynomial.eval₂RingHom HahnSeries.C Yp) =
      (Polynomial.X - Polynomial.C (Yp ^ p)) * (Polynomial.X ^ p - Polynomial.C Yp) := by
    have hmap := congrArg (Polynomial.map (HahnSeries.mapRingHom ψ)) hEq_S
    rw [Polynomial.map_map, map_formalModPoly ψ p ζSu, hψu] at hmap
    -- Rewrite the LHS of `hmap` as evaluating `modularPoly p mod p` at `Y ↦ Yp`.
    have hLHS :
        (HahnSeries.mapRingHom ψ).comp
          (Polynomial.eval₂RingHom (HahnSeries.C.comp (Int.castRingHom S))
            (LaurentSeries.expand S pPos JS)) =
        (Polynomial.eval₂RingHom HahnSeries.C Yp).comp
          (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro n
        simp
      · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.coe_mapRingHom, Polynomial.map_X,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, mapRingHom_expand]
        dsimp only [JS]
        rw [← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp]
        have hcomp : ψ.comp (Int.castRingHom S) = Int.castRingHom (ZMod p) :=
          RingHom.ext fun _ ↦ by simp
        rw [hcomp]
    rw [hLHS, ← Polynomial.map_map] at hmap
    rw [hmap]
    -- Compute `formalModPoly p (1 : (ZMod p)ˣ)`.
    rw [formalModPoly_def]
    have hnot : (p, 0) ∉ (Finset.range p).image (fun b ↦ (1, b)) := by
      intro h
      rcases Finset.mem_image.mp h with ⟨b, _, hb⟩
      exact hp.ne_one (Prod.mk.inj hb).1.symm
    let toPNat (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩
    have hattach : ∏ t ∈ (cosetReps p).attach,
        (Polynomial.X - Polynomial.C (twistExpand ((1 : (ZMod p)ˣ) ^ (t.val.1 * t.val.2))
          (toPNat (t.val.1 ^ 2) (pow_pos (cosetReps_pos_a t.property) 2)) Jp)) =
        ∏ t ∈ cosetReps p,
          (if ha : 0 < t.1 then
            Polynomial.X - Polynomial.C (twistExpand (1 : (ZMod p)ˣ)
              (toPNat (t.1 ^ 2) (pow_pos ha 2)) Jp)
          else 1) := by
      rw [← Finset.prod_attach (cosetReps p)]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [cosetReps_pos_a t.property, ↓reduceDIte, one_pow]
    change ∏ t ∈ (cosetReps p).attach,
        (Polynomial.X - Polynomial.C (twistExpand ((1 : (ZMod p)ˣ) ^ (t.val.1 * t.val.2))
          (toPNat (t.val.1 ^ 2) (pow_pos (cosetReps_pos_a t.property) 2)) Jp)) = _
    rw [hattach, cosetReps_prime hp, Finset.prod_insert hnot]
    simp only [hp.pos, ↓reduceDIte]
    rw [Finset.prod_image (fun b₁ _ b₂ _ h ↦ (Prod.mk.inj h).2)]
    have h1 : twistExpand (1 : (ZMod p)ˣ) (toPNat (p ^ 2) (pow_pos hp.pos 2)) Jp = Yp ^ p := by
      rw [twistExpand_one, show toPNat (p ^ 2) (pow_pos hp.pos 2) = pPos * pPos from
        PNat.eq (by change p ^ 2 = p * p; ring), ← LaurentSeries.expand_expand]
      have hcard : (pPos : ℕ) = Fintype.card (ZMod p) := by simp [pPos, ZMod.card]
      simpa [Yp, ZMod.card] using FiniteField.LaurentSeries.expand_card pPos hcard Yp
    have h2 : ∏ b ∈ Finset.range p,
        (if ha : 0 < (1 : ℕ) then
          Polynomial.X - Polynomial.C (twistExpand (1 : (ZMod p)ˣ)
            (toPNat (1 ^ 2) (pow_pos ha 2)) Jp)
        else 1) = (Polynomial.X - Polynomial.C Jp) ^ p := by
      have hterm : ∀ b ∈ Finset.range p,
          (if ha : 0 < (1 : ℕ) then
            Polynomial.X - Polynomial.C (twistExpand (1 : (ZMod p)ˣ)
              (toPNat (1 ^ 2) (pow_pos ha 2)) Jp)
          else 1) = Polynomial.X - Polynomial.C Jp := by
        intro b _
        simp only [one_pos, ↓reduceDIte]
        rw [twistExpand_one, show toPNat (1 ^ 2) (pow_pos one_pos 2) = 1 from PNat.eq rfl,
          LaurentSeries.expand_one, AlgHom.id_apply]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    have : CharP (LaurentSeries (ZMod p))[X] p := ⟨fun n ↦ by
      rw [← map_natCast (Polynomial.C.comp (HahnSeries.C : ZMod p →+* _)), RingHom.comp_apply,
        Polynomial.C_eq_zero, map_eq_zero_iff HahnSeries.C HahnSeries.C_injective,
        CharP.cast_eq_zero_iff (ZMod p) p n]⟩
    rw [h1, h2, sub_pow_char, ← Polynomial.C_pow, ← hFrob]
  -- `Yp` has pole order `-p < 0`, so `eval₂ C Yp : (ZMod p)[X] →+* (ZMod p)⸨T⸩` is injective.
  have hYp_inj : Function.Injective (Polynomial.eval₂RingHom (HahnSeries.C : ZMod p →+* _) Yp) := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    by_contra hne
    set d := Q.natDegree
    have hJp_lt : ∀ k < -1, Jp.coeff k = 0 := fun k hk ↦ by
      simp [Jp, jLaurentZ_coeff_of_lt hk]
    have hJp_neg1 : Jp.coeff (-1) = 1 := by
      simp [Jp, jLaurentZ_coeff_neg_one]
    have hYp_lt : ∀ k < -(p : ℤ), Yp.coeff k = 0 := by
      intro k hk
      by_cases hdvd : (pPos : ℤ) ∣ k
      · obtain ⟨r, rfl⟩ := hdvd
        rw [LaurentSeries.coeff_expand_mul]
        have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
        exact hJp_lt r (by simp only [pPos, PNat.mk_coe] at hk; nlinarith)
      · exact LaurentSeries.coeff_expand_of_not_dvd pPos _ hdvd
    have hYp_lead : Yp.coeff (-(p : ℤ)) = 1 := by
      rw [show -(p : ℤ) = (pPos : ℤ) * (-1) by simp [pPos],
        LaurentSeries.coeff_expand_mul, hJp_neg1]
    have hYp_ord : Yp.orderTop = ((-(p : ℤ) : ℤ) : WithTop ℤ) :=
      HahnSeries.orderTop_eq_of_le (by simp [hYp_lead]) fun k hk ↦ by
        by_contra hlt
        exact hk (hYp_lt k (lt_of_not_ge hlt))
    have hpow_lt : ∀ (k : ℕ) (n : ℤ), n < -(k : ℤ) * p → (Yp ^ k).coeff n = 0 := by
      intro k n hn
      have hord : ((-(k : ℤ) * p : ℤ) : WithTop ℤ) ≤ (Yp ^ k).orderTop := by
        calc ((-(k : ℤ) * p : ℤ) : WithTop ℤ) = k • ((-(p : ℤ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_nsmul]; congr 1; simp
          _ = k • Yp.orderTop := by rw [hYp_ord]
          _ ≤ (Yp ^ k).orderTop := HahnSeries.orderTop_nsmul_le_orderTop_pow
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn).trans_le hord)
    have hpow_lead : ∀ k : ℕ, (Yp ^ k).coeff (-(k : ℤ) * p) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hk_ne : Yp ^ k ≠ 0 := fun h0 ↦ by
          rw [h0, HahnSeries.coeff_zero] at ih; exact zero_ne_one ih
        have hY_ne : Yp ≠ 0 := fun h0 ↦ by
          rw [h0, HahnSeries.coeff_zero] at hYp_lead; exact zero_ne_one hYp_lead
        have hk_ord : (Yp ^ k).order = -(k : ℤ) * p :=
          WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hk_ne).trans
            (HahnSeries.orderTop_eq_of_le
              (by rw [HahnSeries.mem_support, ih]; exact one_ne_zero) fun n hn ↦ by
              by_contra hlt
              exact hn (hpow_lt k n (lt_of_not_ge hlt))))
        have hY_ord : Yp.order = -(p : ℤ) :=
          WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hY_ne).trans hYp_ord)
        have hsum : -((k + 1 : ℕ) : ℤ) * p = (Yp ^ k).order + Yp.order := by
          rw [hk_ord, hY_ord]; push_cast; ring
        rw [hsum, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
          HahnSeries.leadingCoeff_eq, hk_ord, hY_ord, ih, hYp_lead, mul_one]
    have hcoeff_d : (Polynomial.eval₂RingHom (HahnSeries.C : ZMod p →+* _) Yp Q).coeff
        (-(d : ℤ) * p) = Q.leadingCoeff := by
      change (Polynomial.eval₂ HahnSeries.C Yp Q).coeff _ = _
      rw [Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum, Finset.sum_eq_single d]
      · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hpow_lead d, mul_one,
          Polynomial.leadingCoeff]
      · intro k hk hkd
        have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
        have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
        rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
          hpow_lt k (-(d : ℤ) * p) (by nlinarith), mul_zero]
      · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
    rw [hQ, HahnSeries.coeff_zero] at hcoeff_d
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hcoeff_d.symm
  -- Apply injectivity of `Polynomial.map (eval₂RingHom C Yp)`!
  apply Polynomial.map_injective _ hYp_inj
  rw [hEq_ZMod, mul_comm]
  simp

/-- **Kronecker's congruence in `ℤ[X][X]`**: for prime `p`,
`Φ_p(X, Y) = (X^p - Y)(X - Y^p) + p * Q(X, Y)` for some `Q ∈ ℤ[X][X]`. -/
theorem kronecker_congruence_modularPoly {p : ℕ} (hp : p.Prime) :
    ∃ Q : ℤ[X][X],
      modularPoly p =
        (Polynomial.X ^ p - Polynomial.C Polynomial.X) *
          (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) +
        Polynomial.C (Polynomial.C (p : ℤ)) * Q := by
  set R : ℤ[X][X] := modularPoly p -
    (Polynomial.X ^ p - Polynomial.C Polynomial.X) *
      (Polynomial.X - Polynomial.C (Polynomial.X ^ p))
  have hR_mod : R.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) = 0 := by
    simp only [R, Polynomial.map_sub, modularPoly_map_zmod hp, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom,
      sub_self]
  have hdvd : ∀ i j : ℕ, (p : ℤ) ∣ (R.coeff i).coeff j := by
    intro i j
    have h0 := congrArg (fun F : (ZMod p)[X][X] ↦ (F.coeff i).coeff j) hR_mod
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_zero,
      eq_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  let q_inner : ℕ → ℤ[X] := fun i ↦
    ∑ j ∈ Finset.range ((R.coeff i).natDegree + 1),
      Polynomial.C ((R.coeff i).coeff j / (p : ℤ)) * Polynomial.X ^ j
  let Q : ℤ[X][X] :=
    ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (q_inner i) * Polynomial.X ^ i
  refine ⟨Q, ?_⟩
  have hRQ : R = Polynomial.C (Polynomial.C (p : ℤ)) * Q := by
    ext i j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hQi : Q.coeff i = if i < R.natDegree + 1 then q_inner i else 0 := by
      simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [hQi]
    split_ifs with hi
    · have hqj : (q_inner i).coeff j =
          if j < (R.coeff i).natDegree + 1 then (R.coeff i).coeff j / (p : ℤ) else 0 := by
        simp [q_inner, Polynomial.coeff_X_pow]
      rw [hqj]
      split_ifs with hj
      · exact (Int.mul_ediv_cancel' (hdvd i j)).symm
      · rw [mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [Polynomial.coeff_zero, mul_zero]
      have hRi : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hRi, Polynomial.coeff_zero]
  rw [← hRQ]
  ring

/-- **Kronecker's congruence modulo a prime ideal**: if `Φ_p(x, y) = 0` in a commutative ring `R`
and `𝔓` is a prime ideal of `R` containing `p`, then `x^p - y ∈ 𝔓` or `x - y^p ∈ 𝔓`. -/
theorem evalBivar_modularPoly_prime_mem_prime_ideal {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) {𝔓 : Ideal R} [𝔓.IsPrime] (hp𝔓 : (p : R) ∈ 𝔓)
    {x y : R} (h0 : evalBivar (modularPoly p) x y = 0) :
    x ^ p - y ∈ 𝔓 ∨ x - y ^ p ∈ 𝔓 := by
  obtain ⟨Q, hQ⟩ := kronecker_congruence_modularPoly hp
  have hev := congrArg (fun Φ ↦ evalBivar Φ x y) hQ
  rw [h0] at hev
  simp only [evalBivar_add, evalBivar_mul, evalBivar_sub, evalBivar_pow, evalBivar_X,
    evalBivar_C, Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_C] at hev
  simp only [eq_intCast, Int.cast_natCast] at hev
  have hprod : (x ^ p - y) * (x - y ^ p) ∈ 𝔓 := by
    have heq : (x ^ p - y) * (x - y ^ p) = -((p : R) * evalBivar Q x y) := by
      linear_combination -hev
    rw [heq]
    exact neg_mem (Ideal.mul_mem_right _ _ hp𝔓)
  exact Ideal.IsPrime.mem_or_mem inferInstance hprod

end TauCeti.ModularForm
