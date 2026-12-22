module

import PaperLib.NumberTheory.Diophantine.CyclicCubicOrder
import Mathlib.Algebra.QuadraticAlgebra.Int
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Ljunggren–Tzanakis Cubic Thue Equation $x^3 - 3 x y^2 - y^3 = 1$ and $u^2 \pm u + 1 = v^3$

This module formalizes the complete classification of integer solutions to the cyclic cubic Thue
equation $x^3 - 3 x y^2 - y^3 = 1$ (Ljunggren 1942; Tzanakis 1984) and its Nagell–Ljunggren
quadratic-cubic corollaries $x^2 + 3 = 4 y^3$ and $u^2 \pm u + 1 = v^3$:

1. **Cyclic cubic order $\mathbb{Z}[t]/(t^3 - 3 t - 1)$ (`CyclicCubicOrder`)**:
   Imports `NumberTheory.TzanakisCubicInt`, its order-$3$ Galois automorphism
   `NumberTheory.TzanakisCubic.tau`, unit group classification
   `NumberTheory.TzanakisCubic.exists_unit_repr_of_cubicNorm_eq_one`, $T$-orbit square reduction
   `NumberTheory.TzanakisCubic.exists_orbit_even_rep`, and Siegel's relation
   `NumberTheory.TzanakisCubic.t2_mul_yz_eq_one_add_t2_inv` from
   `PaperLib.NumberTheory.Diophantine.CyclicCubicOrder`.
2. **Relative norm-$1$ group in $\mathbb{Z}[t][\sqrt{-t_2^{-1}}]$ and Skolem congruences**:
   Passing to `QuadraticAlgebra TzanakisCubicInt (-t₂⁻¹) 0`, logarithmic rounding at the two
   split real places and finite exhaustion establish the relative norm-$1$ unit generators, and
   modulo $3, 9, 4, 8$ reductions with $2$-adic Skolem descent isolate $(1, 0)$ and $(2, 1)$
   as the unique orbit representatives, yielding all six solutions.
3. **Nagell–Ljunggren equations $x^2 + 3 = 4 y^3$ and $u^2 \pm u + 1 = v^3$**:
   Factoring $u^2 + u + 1 = v^3$ in the principal ideal domain
   $\mathbb{Z}[\frac{1 + \sqrt{-3}}{2}]$ (`QuadraticAlgebra ℤ (-1) 1`) reduces each solution to
   $x^3 - 3 x y^2 - y^3 = 1$, classifying all integer solutions to $u^2 \pm u + 1 = v^3$ and
   $x^2 + 3 = 4 y^3$.

## Main declarations

- `Int.cube_sub_three_mul_mul_sq_sub_cube_eq_one_iff`: complete classification of integer
  solutions to $x^3 - 3 x y^2 - y^3 = 1$.
- `Int.sq_add_three_eq_four_mul_cube_iff`: complete classification of integer solutions to
  $x^2 + 3 = 4 y^3$.
- `Int.sq_add_self_add_one_eq_cube_iff`: complete classification of integer solutions to
  $u^2 + u + 1 = v^3$.
- `Int.sq_sub_self_add_one_eq_cube_iff`: complete classification of integer solutions to
  $u^2 - u + 1 = v^3$.

## References

* Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square
  Factors*, arXiv:2507.16828 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Int

open NumberTheory NumberTheory.TzanakisCubic

section TzanakisProof

/-! ### Step 3: Relative norm-$1$ group in `ℤ[t][√(-t₂⁻¹)]` -/

private def mu : TzanakisCubicInt := ⟨-1, -1, 1⟩

private abbrev RelQuadRing := QuadraticAlgebra TzanakisCubicInt mu 0

private lemma mu_eq_neg_t2_inv : mu = -(t2Unit⁻¹ : TzanakisCubicIntˣ).val := by ext <;> decide

private def eta1 : RelQuadRing := ⟨⟨1, 0, -1⟩, ⟨1, 1, 0⟩⟩

private def eta2 : RelQuadRing := ⟨⟨1, 2, -1⟩, ⟨1, -1, 0⟩⟩

private lemma norm_eta1 : eta1.norm = 1 := by ext <;> decide

private lemma norm_eta2 : eta2.norm = 1 := by ext <;> decide

private def unitOfRelNormOne {ξ : RelQuadRing} (h : ξ.norm = 1) : RelQuadRingˣ where
  val := ξ
  inv := star ξ
  val_inv := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]
  inv_val := by rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]

private def eta1Unit : RelQuadRingˣ := unitOfRelNormOne norm_eta1

private def eta2Unit : RelQuadRingˣ := unitOfRelNormOne norm_eta2

private def f1Unit : RelQuadRingˣ := -eta1Unit

private def f2Unit : RelQuadRingˣ := -(eta1Unit * eta2Unit)

private noncomputable def omega1 : ℝ := Real.sqrt (-t2Real⁻¹)

private noncomputable def omega2 : ℝ := Real.sqrt (-t3Real⁻¹)

private lemma omega1_sq : omega1 ^ 2 = -t2Real⁻¹ := by
  have ht2 := t2Real_bounds.2
  exact Real.sq_sqrt (by rw [neg_nonneg, inv_nonpos]; linarith)

private lemma omega2_sq : omega2 ^ 2 = -t3Real⁻¹ := by
  have ht3 := t3Real_bounds.2
  exact Real.sq_sqrt (by rw [neg_nonneg, inv_nonpos]; linarith)

private lemma sqrt_inv_neg_bounds {t a b : ℝ} (ht : t < 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 * (-t) ≤ 1) (hhi : 1 ≤ b ^ 2 * (-t)) :
    a ≤ Real.sqrt (-t⁻¹) ∧ Real.sqrt (-t⁻¹) ≤ b := by
  have hneg : 0 < -t := neg_pos.mpr ht
  have h1 : a ^ 2 ≤ -t⁻¹ := by rw [neg_inv, ← one_div, le_div_iff₀ hneg]; exact hlo
  have h2 : -t⁻¹ ≤ b ^ 2 := by rw [neg_inv, ← one_div, div_le_iff₀ hneg]; exact hhi
  exact ⟨(Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt h1),
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hb)⟩

private lemma omega1_bounds : (806 : ℝ) / 1000 ≤ omega1 ∧ omega1 ≤ 809 / 1000 := by
  have ht2 := t2Real_bounds
  exact sqrt_inv_neg_bounds (by linarith) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)

private lemma omega2_bounds : (1695 : ℝ) / 1000 ≤ omega2 ∧ omega2 ≤ 1698 / 1000 := by
  have ht3 := t3Real_bounds
  exact sqrt_inv_neg_bounds (by linarith) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)

private lemma sigma_mu_eq (σ : TzanakisCubicInt →+* ℝ) (r : ℝ) (hr : σ t2Elem = r) :
    σ mu = -r⁻¹ := by
  have hinv := congrArg σ (show (t2Unit⁻¹ : TzanakisCubicIntˣ).val * t2Elem = 1 from
    by rw [← t2Unit_val, ← Units.val_mul, inv_mul_cancel, Units.val_one])
  rw [map_mul, map_one, hr] at hinv
  rw [mu_eq_neg_t2_inv, map_neg, eq_inv_of_mul_eq_one_left hinv]

private noncomputable def evalRelQuad (σ : TzanakisCubicInt →+* ℝ) (r : ℝ)
    (hr : r ^ 2 = σ mu) : RelQuadRing →+* ℝ where
  toFun z := σ z.re + σ z.im * r
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul]
    linear_combination -(σ z.im * σ w.im) * hr
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

private noncomputable def psi1 : RelQuadRing →+* ℝ :=
  evalRelQuad sigma1 omega1 (by rw [omega1_sq, sigma_mu_eq sigma1 t2Real sigma1_t2Elem])

private noncomputable def psi2 : RelQuadRing →+* ℝ :=
  evalRelQuad sigma2 omega2 (by rw [omega2_sq, sigma_mu_eq sigma2 t3Real sigma2_t2Elem])

private lemma evalRelQuad_star (σ : TzanakisCubicInt →+* ℝ) (r : ℝ) (hr : r ^ 2 = σ mu)
    (z : RelQuadRing) : evalRelQuad σ r hr (star z) = σ z.re - σ z.im * r := by
  simp only [evalRelQuad, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, map_neg]; ring

private lemma evalRelQuad_mul_star_of_norm_one (σ : TzanakisCubicInt →+* ℝ) (r : ℝ)
    (hr : r ^ 2 = σ mu) {z : RelQuadRing} (hz : z.norm = 1) :
    evalRelQuad σ r hr z * evalRelQuad σ r hr (star z) = 1 := by
  have hm := congrArg (evalRelQuad σ r hr)
    (show z * star z = 1 by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one])
  rwa [map_mul, map_one] at hm

private lemma psi1_eta1_bounds : (-213 : ℝ) / 1000 ≤ psi1 eta1 ∧ psi1 eta1 ≤ -201 / 1000 := by
  have h1l := t1Real_lo; have h1h := t1Real_hi; have hw := omega1_bounds
  have he : psi1 eta1 = 1 - t1Real ^ 2 + (1 + t1Real) * omega1 := by
    simp [psi1, evalRelQuad, eta1, sigma1_apply]; ring
  rw [he]; constructor <;> nlinarith

private lemma psi1_eta2_bounds : (514 : ℝ) / 1000 ≤ psi1 eta2 ∧ psi1 eta2 ≤ 520 / 1000 := by
  have h1l := t1Real_lo; have h1h := t1Real_hi; have hw := omega1_bounds
  have he : psi1 eta2 = 1 + 2 * t1Real - t1Real ^ 2 + (1 - t1Real) * omega1 := by
    simp [psi1, evalRelQuad, eta2, sigma1_apply]; ring
  rw [he]; constructor <;> nlinarith

private lemma psi2_eta1_bounds : (-2256 : ℝ) / 1000 ≤ psi2 eta1 ∧ psi2 eta1 ≤ -2244 / 1000 := by
  have h2 := t2Real_bounds; have hw := omega2_bounds
  have he : psi2 eta1 = 1 - t2Real ^ 2 + (1 + t2Real) * omega2 := by
    simp [psi2, evalRelQuad, eta1, sigma2_apply]; ring
  rw [he]; constructor <;> nlinarith

private lemma psi2_eta2_bounds : (-124 : ℝ) / 1000 ≤ psi2 eta2 ∧ psi2 eta2 ≤ -107 / 1000 := by
  have h2 := t2Real_bounds; have hw := omega2_bounds
  have he : psi2 eta2 = 1 + 2 * t2Real - t2Real ^ 2 + (1 - t2Real) * omega2 := by
    simp [psi2, evalRelQuad, eta2, sigma2_apply]; ring
  rw [he]; constructor <;> nlinarith

private def relCandA : List TzanakisCubicInt :=
  [⟨-3, -1, 1⟩, ⟨-3, 0, 1⟩, ⟨-2, -1, 1⟩, ⟨-2, 0, 1⟩, ⟨-1, -1, 0⟩, ⟨-1, -1, 1⟩, ⟨-1, 0, 0⟩,
   ⟨-1, 0, 1⟩, ⟨-1, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, -1, 0⟩, ⟨1, 0, -1⟩,
   ⟨1, 0, 0⟩, ⟨1, 1, -1⟩, ⟨1, 1, 0⟩, ⟨2, 0, -1⟩, ⟨2, 1, -1⟩, ⟨3, 0, -1⟩, ⟨3, 1, -1⟩]

private def relCandB : List TzanakisCubicInt :=
  [⟨-2, -1, 1⟩, ⟨-2, 0, 1⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩,
   ⟨2, 0, -1⟩, ⟨2, 1, -1⟩]

private def toInt3 (i : Fin 3) : ℤ := (i : ℤ) - 1

private def toTriple {R : Type*} (x : TzanakisCubic R) : R × R × R := (x.a₀, x.a₁, x.a₂)

private lemma toTriple_inj {R : Type*} {x y : TzanakisCubic R} :
    toTriple x = toTriple y → x = y :=
  fun h ↦ TzanakisCubic.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h)
    (congrArg (fun p ↦ p.2.2) h)

private lemma mem_of_mem_map_toTriple {L : List TzanakisCubicInt} {a₀ a₁ a₂ : ℤ}
    (h : (a₀, a₁, a₂) ∈ L.map toTriple) : (⟨a₀, a₁, a₂⟩ : TzanakisCubicInt) ∈ L := by
  obtain ⟨y, hy1, hy2⟩ := List.mem_map.mp h
  change toTriple y = toTriple ⟨a₀, a₁, a₂⟩ at hy2
  rwa [← toTriple_inj hy2]

private lemma ringHom_units_zpow {A B : Type*} [Semiring A] [DivisionRing B]
    (φ : A →+* B) (u : Aˣ) (k : ℤ) : φ ((u ^ k : Aˣ).val) = (φ u.val) ^ k := by
  have hu : (Units.map φ.toMonoidHom u : Bˣ).val = φ u.val := rfl
  rw [← hu, ← Units.val_zpow_eq_zpow_val, ← map_zpow (Units.map φ.toMonoidHom) u k]; rfl

private lemma solve_two_by_two_round {A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ : ℝ}
    (hdet : A₁₁ * A₂₂ - A₁₂ * A₂₁ ≠ 0) :
    ∃ m n : ℤ, ∃ r₁ r₂ : ℝ, |r₁| ≤ 1 / 2 ∧ |r₂| ≤ 1 / 2 ∧
      b₁ + (m : ℝ) * A₁₁ + (n : ℝ) * A₁₂ = r₁ * A₁₁ + r₂ * A₁₂ ∧
      b₂ + (m : ℝ) * A₂₁ + (n : ℝ) * A₂₂ = r₁ * A₂₁ + r₂ * A₂₂ := by
  let D : ℝ := A₁₁ * A₂₂ - A₁₂ * A₂₁
  let α : ℝ := ((-b₁) * A₂₂ - (-b₂) * A₁₂) / D
  let β : ℝ := (A₁₁ * (-b₂) - A₂₁ * (-b₁)) / D
  let m : ℤ := ⌊α + 1 / 2⌋; let n : ℤ := ⌊β + 1 / 2⌋
  have hD : D ≠ 0 := hdet
  have hα : α * D = (-b₁) * A₂₂ - (-b₂) * A₁₂ := div_mul_cancel₀ _ hD
  have hβ : β * D = A₁₁ * (-b₂) - A₂₁ * (-b₁) := div_mul_cancel₀ _ hD
  refine ⟨m, n, (m : ℝ) - α, (n : ℝ) - β, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (α + 1 / 2)], by linarith [Int.floor_le (α + 1 / 2)]⟩
  · rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (β + 1 / 2)], by linarith [Int.floor_le (β + 1 / 2)]⟩
  · apply sub_eq_zero.mp (mul_right_cancel₀ hD _)
    have hlhs : (b₁ + (m : ℝ) * A₁₁ + (n : ℝ) * A₁₂ -
        (((m : ℝ) - α) * A₁₁ + ((n : ℝ) - β) * A₁₂)) * D =
        b₁ * D + (α * D) * A₁₁ + (β * D) * A₁₂ := by ring
    rw [hlhs, hα, hβ, zero_mul]; dsimp [D]; ring
  · apply sub_eq_zero.mp (mul_right_cancel₀ hD _)
    have hlhs : (b₂ + (m : ℝ) * A₂₁ + (n : ℝ) * A₂₂ -
        (((m : ℝ) - α) * A₂₁ + ((n : ℝ) - β) * A₂₂)) * D =
        b₂ * D + (α * D) * A₂₁ + (β * D) * A₂₂ := by ring
    rw [hlhs, hα, hβ, zero_mul]; dsimp [D]; ring

private lemma sq_le_of_two_mul_log_abs_le {x M : ℝ} (hx : x ≠ 0) (hM : 0 < M)
    (hlog : 2 * Real.log |x| ≤ Real.log M) : x ^ 2 ≤ M := by
  have hlog2 : Real.log (x ^ 2) ≤ Real.log M := by
    rwa [← sq_abs x, Real.log_pow, Nat.cast_ofNat]
  exact (Real.log_le_log_iff (sq_pos_of_ne_zero hx) hM).mp hlog2

private def sumSq4 (b₀ b₁ b₂ : ℤ) : ℤ := b₀ ^ 2 + (b₁ + b₂) ^ 2 + b₁ ^ 2 + b₂ ^ 2

private lemma sumSq4_def (b₀ b₁ b₂ : ℤ) :
    sumSq4 b₀ b₁ b₂ = b₀ ^ 2 + (b₁ + b₂) ^ 2 + b₁ ^ 2 + b₂ ^ 2 := rfl

private lemma mem_relCand_of_sumSq_le {x : TzanakisCubicInt} {N : ℤ}
    {k : ℕ} {toInt : Fin k → ℤ} {cands : List TzanakisCubicInt}
    (hs : sumSq4 (x.a₀ + 2 * x.a₂) x.a₁ x.a₂ ≤ N)
    (he : ∀ i j l : Fin k, sumSq4 (toInt i) (toInt j) (toInt l) ≤ N →
      (⟨toInt i - 2 * toInt l, toInt j, toInt l⟩ : TzanakisCubicInt) ∈ cands)
    (hsurj : ∀ z : ℤ, z ^ 2 ≤ N → ∃ i : Fin k, toInt i = z) :
    x ∈ cands := by
  dsimp [sumSq4] at hs
  obtain ⟨i, hi⟩ := hsurj (x.a₀ + 2 * x.a₂)
    (by nlinarith [sq_nonneg (x.a₁ + x.a₂), sq_nonneg x.a₁, sq_nonneg x.a₂])
  obtain ⟨j, hj⟩ := hsurj x.a₁
    (by nlinarith [sq_nonneg (x.a₀ + 2 * x.a₂), sq_nonneg (x.a₁ + x.a₂), sq_nonneg x.a₂])
  obtain ⟨l, hl⟩ := hsurj x.a₂
    (by nlinarith [sq_nonneg (x.a₀ + 2 * x.a₂), sq_nonneg (x.a₁ + x.a₂), sq_nonneg x.a₁])
  have hx : x = ⟨toInt i - 2 * toInt l, toInt j, toInt l⟩ := by
    rw [hi, hj, hl]; ext <;> simp
  rw [hx]; exact he i j l (by rw [hi, hj, hl]; exact hs)

private lemma relCandA_exhaustive :
    ∀ i j k : Fin 3, let b₀ := toInt3 i; let b₁ := toInt3 j; let b₂ := toInt3 k
      sumSq4 b₀ b₁ b₂ ≤ 3 → (⟨b₀ - 2 * b₂, b₁, b₂⟩ : TzanakisCubicInt) ∈ relCandA := by
  have hdec : ∀ i j k : Fin 3, let b₀ := toInt3 i; let b₁ := toInt3 j; let b₂ := toInt3 k
      sumSq4 b₀ b₁ b₂ ≤ 3 → (b₀ - 2 * b₂, b₁, b₂) ∈ relCandA.map toTriple := by decide
  intro i j k; dsimp only; intro hs; exact mem_of_mem_map_toTriple (hdec i j k hs)

private lemma relCandB_exhaustive :
    ∀ i j k : Fin 3, let b₀ := toInt3 i; let b₁ := toInt3 j; let b₂ := toInt3 k
      sumSq4 b₀ b₁ b₂ ≤ 2 → (⟨b₀ - 2 * b₂, b₁, b₂⟩ : TzanakisCubicInt) ∈ relCandB := by
  have hdec : ∀ i j k : Fin 3, let b₀ := toInt3 i; let b₁ := toInt3 j; let b₂ := toInt3 k
      sumSq4 b₀ b₁ b₂ ≤ 2 → (b₀ - 2 * b₂, b₁, b₂) ∈ relCandB.map toTriple := by decide
  intro i j k; dsimp only; intro hs; exact mem_of_mem_map_toTriple (hdec i j k hs)

private lemma rel_unit_basis_change {G : Type*} [CommGroup G]
    {e₁ e₂ m1 f₁ f₂ : G} (h1 : e₁ = m1 * f₁) (h2 : e₂ = f₁⁻¹ * f₂) (a b : ℤ) :
    e₁ ^ (-a) * e₂ ^ (-b) = m1 ^ (-a) * (f₁ ^ (-a + b) * f₂ ^ (-b)) := by
  rw [h1, h2, mul_zpow, mul_zpow, inv_zpow, ← zpow_neg, neg_neg, zpow_add]; ac_rfl

private lemma commGroup_zpow_mul_neg {G : Type*} [CommGroup G] (x y : G) (a b : ℤ) :
    (x ^ a * y ^ b) * (x ^ (-a) * y ^ (-b)) = 1 := by
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_neg_cancel, add_neg_cancel, zpow_zero,
    zpow_zero, mul_one]

private lemma relQuad_small_norm_one :
    ∀ A ∈ relCandA, ∀ B ∈ relCandB,
      A * A - mu * (B * B) = 1 → (A = 1 ∨ A = -1) ∧ B = 0 := by
  have hdec : ∀ A ∈ relCandA, ∀ B ∈ relCandB,
      toTriple (A * A - mu * (B * B)) = (1, 0, 0) →
        (toTriple A = (1, 0, 0) ∨ toTriple A = (-1, 0, 0)) ∧ toTriple B = (0, 0, 0) := by
    decide
  intro A hA B hB h1
  obtain ⟨hA', hB'⟩ := hdec A hA B hB (congrArg toTriple h1)
  exact ⟨hA'.imp toTriple_inj toTriple_inj, toTriple_inj hB'⟩

private lemma evalRelQuad_re_im_sq_bounds (σ : TzanakisCubicInt →+* ℝ) (r : ℝ)
    (hr : r ^ 2 = σ mu) (ξ' : RelQuadRing) (M : ℝ)
    (hξ' : ξ'.norm = 1)
    (h1 : evalRelQuad σ r hr ξ' ^ 2 ≤ M)
    (h2 : evalRelQuad σ r hr (star ξ') ^ 2 ≤ M) :
    σ ξ'.re ^ 2 ≤ (M + 3) / 4 ∧ (σ ξ'.im * r) ^ 2 ≤ (M - 1) / 4 := by
  have hp := evalRelQuad_mul_star_of_norm_one σ r hr hξ'
  have hsum : evalRelQuad σ r hr ξ' ^ 2 + evalRelQuad σ r hr (star ξ') ^ 2 ≤ M + 1 := by
    have hnn : 0 ≤ (M - evalRelQuad σ r hr ξ' ^ 2) * (M - evalRelQuad σ r hr (star ξ') ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hmul : evalRelQuad σ r hr ξ' ^ 2 * evalRelQuad σ r hr (star ξ') ^ 2 = 1 := by
      linear_combination (evalRelQuad σ r hr ξ' * evalRelQuad σ r hr (star ξ') + 1) * hp
    nlinarith
  have hs := evalRelQuad_star σ r hr ξ'
  have hv : evalRelQuad σ r hr ξ' = σ ξ'.re + σ ξ'.im * r := rfl
  constructor
  · have hid : σ ξ'.re = (evalRelQuad σ r hr ξ' + evalRelQuad σ r hr (star ξ')) / 2 := by linarith
    rw [hid]; linear_combination (hsum + 2 * hp) / 4
  · have hid : σ ξ'.im * r = (evalRelQuad σ r hr ξ' - evalRelQuad σ r hr (star ξ')) / 2 := by
      linarith
    rw [hid]; linear_combination (hsum - 2 * hp) / 4

private lemma rel_eta_M_bounds :
    let M₁ := (|psi1 eta1| * |psi1 eta2|)⁻¹
    let M₂ := |psi2 eta1| / |psi2 eta2|
    0 < M₁ ∧ 0 < M₂ ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ M₁ ≤ 968 / 100 ∧ M₂ ≤ 2109 / 100 := by
  have he1_ne : psi1 eta1 ≠ 0 := by linarith [psi1_eta1_bounds.2]
  have he2_ne : psi1 eta2 ≠ 0 := by linarith [psi1_eta2_bounds.1]
  have hf1_ne : psi2 eta1 ≠ 0 := by linarith [psi2_eta1_bounds.2]
  have hf2_ne : psi2 eta2 ≠ 0 := by linarith [psi2_eta2_bounds.2]
  have h11 := psi1_eta1_bounds; have h12 := psi1_eta2_bounds
  have h21 := psi2_eta1_bounds; have h22 := psi2_eta2_bounds
  refine ⟨inv_pos.mpr (mul_pos (abs_pos.mpr he1_ne) (abs_pos.mpr he2_ne)),
    div_pos (abs_pos.mpr hf1_ne) (abs_pos.mpr hf2_ne), ?_, ?_, ?_, ?_⟩
  · have hm : |psi1 eta1| * |psi1 eta2| ≤ 1 := by
      have ha1 : |psi1 eta1| ≤ 213 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha2 : |psi1 eta2| ≤ 520 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (psi1 eta1), abs_nonneg (psi1 eta2)]
    exact one_le_inv_iff₀.mpr ⟨mul_pos (abs_pos.mpr he1_ne) (abs_pos.mpr he2_ne), hm⟩
  · have ha1 : 2244 / 1000 ≤ |psi2 eta1| := le_abs.mpr (Or.inr (by linarith))
    have ha2 : |psi2 eta2| ≤ 124 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [one_le_div (abs_pos.mpr hf2_ne)]; linarith
  · have hm : (201 / 1000 : ℝ) * (514 / 1000) ≤ |psi1 eta1| * |psi1 eta2| := by
      have ha1 : (201 : ℝ) / 1000 ≤ |psi1 eta1| := le_abs.mpr (Or.inr (by linarith))
      have ha2 : (514 : ℝ) / 1000 ≤ |psi1 eta2| := le_abs.mpr (Or.inl (by linarith))
      nlinarith [abs_nonneg (psi1 eta1), abs_nonneg (psi1 eta2)]
    exact (inv_anti₀ (by norm_num) hm).trans (by norm_num)
  · have ha1 : |psi2 eta1| ≤ 2256 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2 : (107 : ℝ) / 1000 ≤ |psi2 eta2| := le_abs.mpr (Or.inr (by linarith))
    rw [div_le_iff₀ (abs_pos.mpr hf2_ne)]; nlinarith

private lemma exists_pm1_mul_etaPow_of_relNorm_eq_one {ξ : RelQuadRing} (hξ : ξ.norm = 1) :
    ∃ (s₀ a b : ℤ), (s₀ = 1 ∨ s₀ = -1) ∧
      ξ = s₀ • (eta1Unit ^ a * eta2Unit ^ b : RelQuadRingˣ).val := by
  have h11 : Real.log |psi1 eta1| < 0 := by
    have hb := psi1_eta1_bounds
    exact Real.log_neg (abs_pos.mpr (by linarith)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h12 : Real.log |psi1 eta2| < 0 := by
    have hb := psi1_eta2_bounds
    exact Real.log_neg (abs_pos.mpr (by linarith)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h21 : 0 < Real.log |psi2 eta1| :=
    Real.log_pos (lt_abs.mpr (Or.inr (by linarith [psi2_eta1_bounds.2])))
  have h22 : Real.log |psi2 eta2| < 0 := by
    have hb := psi2_eta2_bounds
    exact Real.log_neg (abs_pos.mpr (by linarith)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hdet : Real.log |psi1 eta1| * Real.log |psi2 eta2| -
      Real.log |psi1 eta2| * Real.log |psi2 eta1| ≠ 0 := by
    nlinarith [mul_pos_of_neg_of_neg h11 h22, mul_neg_of_neg_of_pos h12 h21]
  have hξ_unit : ∀ (σ : TzanakisCubicInt →+* ℝ) (r : ℝ) (hr : r ^ 2 = σ mu)
      {z : RelQuadRing}, z.norm = 1 → evalRelQuad σ r hr z ≠ 0 := by
    intro σ r hr z hz h0
    have hm := evalRelQuad_mul_star_of_norm_one σ r hr hz
    rw [h0, zero_mul] at hm; norm_num at hm
  have hp1_ne : psi1 ξ ≠ 0 := hξ_unit sigma1 omega1 _ hξ
  have hp2_ne : psi2 ξ ≠ 0 := hξ_unit sigma2 omega2 _ hξ
  obtain ⟨a, b, r₁, r₂, hr₁, hr₂, heq1, heq2⟩ :=
    solve_two_by_two_round (b₁ := Real.log |psi1 ξ|) (b₂ := Real.log |psi2 ξ|) hdet
  let ξ' : RelQuadRing := ξ * (eta1Unit ^ a * eta2Unit ^ b : RelQuadRingˣ).val
  have hξ'_norm : ξ'.norm = 1 := by
    have hhom : ∀ u : RelQuadRingˣ, u.val.norm = 1 → ∀ k : ℤ,
        (u ^ k : RelQuadRingˣ).val.norm = 1 := by
      intro u hu k
      have hmap : Units.map (QuadraticAlgebra.norm : RelQuadRing →* TzanakisCubicInt) u = 1 :=
        Units.ext hu
      exact congrArg (fun w : TzanakisCubicIntˣ ↦ w.val)
        (show Units.map (QuadraticAlgebra.norm : RelQuadRing →* TzanakisCubicInt) (u ^ k) = 1 from
          by rw [map_zpow, hmap, one_zpow])
    have hhom_mul : ((eta1Unit ^ a : RelQuadRingˣ).val * (eta2Unit ^ b : RelQuadRingˣ).val).norm =
        1 := by
      rw [map_mul, hhom eta1Unit norm_eta1 a, hhom eta2Unit norm_eta2 b, mul_one]
    dsimp [ξ']; rw [map_mul, hξ, hhom_mul, mul_one]
  have he1_ne : psi1 eta1 ≠ 0 := by linarith [psi1_eta1_bounds.2]
  have he2_ne : psi1 eta2 ≠ 0 := by linarith [psi1_eta2_bounds.1]
  have hf1_ne : psi2 eta1 ≠ 0 := by linarith [psi2_eta1_bounds.2]
  have hf2_ne : psi2 eta2 ≠ 0 := by linarith [psi2_eta2_bounds.2]
  have hlog_sq_bound : ∀ (σ : TzanakisCubicInt →+* ℝ) (r : ℝ) (hr : r ^ 2 = σ mu)
      (M L₁ L₂ : ℝ), 0 < M → Real.log M = L₁ + L₂ →
      evalRelQuad σ r hr eta1 ≠ 0 → evalRelQuad σ r hr eta2 ≠ 0 →
      evalRelQuad σ r hr ξ ≠ 0 →
      (Real.log |evalRelQuad σ r hr ξ| + (a : ℝ) * Real.log |evalRelQuad σ r hr eta1| +
          (b : ℝ) * Real.log |evalRelQuad σ r hr eta2| =
        r₁ * Real.log |evalRelQuad σ r hr eta1| + r₂ * Real.log |evalRelQuad σ r hr eta2|) →
      2 * abs (r₁ * Real.log |evalRelQuad σ r hr eta1| + r₂ * Real.log |evalRelQuad σ r hr eta2|) ≤
        Real.log M →
      evalRelQuad σ r hr ξ' ^ 2 ≤ M ∧ evalRelQuad σ r hr (star ξ') ^ 2 ≤ M := by
    intro σ r hr M _ _ hM _ h1_ne h2_ne hx_ne heq hlog_le
    let ψ := evalRelQuad σ r hr
    have hψ_ne : ψ ξ' ≠ 0 := hξ_unit σ r hr hξ'_norm
    have hprod := evalRelQuad_mul_star_of_norm_one σ r hr hξ'_norm
    have hψs_ne : ψ (star ξ') ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; norm_num at hprod
    have hlog_p : Real.log |ψ ξ'| = r₁ * Real.log |ψ eta1| + r₂ * Real.log |ψ eta2| := by
      have habs : |ψ ξ'| = |ψ ξ| * |ψ eta1| ^ a * |ψ eta2| ^ b := by
        simp only [ξ', ψ, map_mul, Units.val_mul, ringHom_units_zpow]
        have h1 : eta1Unit.val = eta1 := rfl; have h2 : eta2Unit.val = eta2 := rfl
        rw [h1, h2, abs_mul, abs_mul, abs_zpow, abs_zpow]; ring
      rw [habs, Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hx_ne)
        (zpow_ne_zero _ (abs_ne_zero.mpr h1_ne))) (zpow_ne_zero _ (abs_ne_zero.mpr h2_ne)),
        Real.log_mul (abs_ne_zero.mpr hx_ne) (zpow_ne_zero _ (abs_ne_zero.mpr h1_ne)),
        Real.log_zpow, Real.log_zpow]
      exact heq
    have hlog_s : Real.log |ψ (star ξ')| = -Real.log |ψ ξ'| := by
      have ha : |ψ ξ'| * |ψ (star ξ')| = 1 := by rw [← abs_mul, hprod, abs_one]
      have hlog := congrArg Real.log ha
      rw [Real.log_mul (abs_ne_zero.mpr hψ_ne) (abs_ne_zero.mpr hψs_ne), Real.log_one] at hlog
      linarith
    have h2p : 2 * Real.log |ψ ξ'| ≤ Real.log M := by
      rw [hlog_p]
      exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hlog_le
    have h2s : 2 * Real.log |ψ (star ξ')| ≤ Real.log M := by
      rw [hlog_s, hlog_p]
      exact le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)) hlog_le
    exact ⟨sq_le_of_two_mul_log_abs_le hψ_ne hM h2p, sq_le_of_two_mul_log_abs_le hψs_ne hM h2s⟩
  obtain ⟨hM1_pos, hM2_pos, hM1_ge1, hM2_ge1, hM1_ub, hM2_ub⟩ := rel_eta_M_bounds
  let M₁ : ℝ := (|psi1 eta1| * |psi1 eta2|)⁻¹
  let M₂ : ℝ := |psi2 eta1| / |psi2 eta2|
  have hlog_M1 : Real.log M₁ = -Real.log |psi1 eta1| + (-Real.log |psi1 eta2|) := by
    rw [Real.log_inv, Real.log_mul (abs_ne_zero.mpr he1_ne) (abs_ne_zero.mpr he2_ne)]; ring
  have hlog_M2 : Real.log M₂ = Real.log |psi2 eta1| + (-Real.log |psi2 eta2|) := by
    rw [Real.log_div (abs_ne_zero.mpr hf1_ne) (abs_ne_zero.mpr hf2_ne)]; ring
  have habs1 : 2 * abs (r₁ * Real.log |psi1 eta1| + r₂ * Real.log |psi1 eta2|) ≤ Real.log M₁ := by
    have htri : abs (r₁ * Real.log |psi1 eta1| + r₂ * Real.log |psi1 eta2|) ≤
        abs r₁ * abs (Real.log |psi1 eta1|) + abs r₂ * abs (Real.log |psi1 eta2|) := by
      simpa only [abs_mul] using
        abs_add_le (r₁ * Real.log |psi1 eta1|) (r₂ * Real.log |psi1 eta2|)
    rw [abs_of_neg h11, abs_of_neg h12] at htri; rw [hlog_M1]; nlinarith
  have habs2 : 2 * abs (r₁ * Real.log |psi2 eta1| + r₂ * Real.log |psi2 eta2|) ≤ Real.log M₂ := by
    have htri : abs (r₁ * Real.log |psi2 eta1| + r₂ * Real.log |psi2 eta2|) ≤
        abs r₁ * abs (Real.log |psi2 eta1|) + abs r₂ * abs (Real.log |psi2 eta2|) := by
      simpa only [abs_mul] using
        abs_add_le (r₁ * Real.log |psi2 eta1|) (r₂ * Real.log |psi2 eta2|)
    rw [abs_of_pos h21, abs_of_neg h22] at htri; rw [hlog_M2]; nlinarith
  have hsq1 := hlog_sq_bound sigma1 omega1 _ M₁ _ _ hM1_pos hlog_M1 he1_ne he2_ne hp1_ne heq1 habs1
  have hsq2 := hlog_sq_bound sigma2 omega2 _ M₂ _ _ hM2_pos hlog_M2 hf1_ne hf2_ne hp2_ne heq2 habs2
  obtain ⟨hsig1_re, hsig1_om⟩ := evalRelQuad_re_im_sq_bounds sigma1 omega1 _ ξ' M₁ hξ'_norm
    hsq1.1 hsq1.2
  obtain ⟨hsig2_re, hsig2_om⟩ := evalRelQuad_re_im_sq_bounds sigma2 omega2 _ ξ' M₂ hξ'_norm
    hsq2.1 hsq2.2
  have hsig1_im : sigma1 ξ'.im ^ 2 ≤ (-t2Real) * ((M₁ - 1) / 4) := by
    have ht2_neg : 0 ≤ -t2Real := by linarith [t2Real_bounds.2]
    have ht2_nz : t2Real ≠ 0 := by linarith [t2Real_bounds.2]
    rw [show sigma1 ξ'.im ^ 2 = (-t2Real) * (sigma1 ξ'.im * omega1) ^ 2 by
      rw [mul_pow, omega1_sq]; field_simp]
    exact mul_le_mul_of_nonneg_left hsig1_om ht2_neg
  have hsig2_im : sigma2 ξ'.im ^ 2 ≤ (-t3Real) * ((M₂ - 1) / 4) := by
    have ht3_neg : 0 ≤ -t3Real := by linarith [t3Real_bounds.2]
    have ht3_nz : t3Real ≠ 0 := by linarith [t3Real_bounds.2]
    rw [show sigma2 ξ'.im ^ 2 = (-t3Real) * (sigma2 ξ'.im * omega2) ^ 2 by
      rw [mul_pow, omega2_sq]; field_simp]
    exact mul_le_mul_of_nonneg_left hsig2_om ht3_neg
  have hsig3_norm : sigma3 ξ'.re ^ 2 + t1Real⁻¹ * sigma3 ξ'.im ^ 2 = 1 := by
    have hnorm3 := congrArg sigma3 hξ'_norm
    rw [QuadraticAlgebra.norm_def] at hnorm3
    simp only [zero_mul, add_zero, map_sub, map_mul, map_one,
      sigma_mu_eq sigma3 t1Real sigma3_t2Elem] at hnorm3
    linear_combination hnorm3
  have ht1_pos : 0 < t1Real := by linarith [t1Real_lo]
  have hsig3_re : sigma3 ξ'.re ^ 2 ≤ 1 := by
    have : 0 ≤ t1Real⁻¹ * sigma3 ξ'.im ^ 2 := by positivity
    linarith
  have hsig3_im : sigma3 ξ'.im ^ 2 ≤ t1Real := by
    have hle : t1Real⁻¹ * sigma3 ξ'.im ^ 2 ≤ 1 := by linarith [sq_nonneg (sigma3 ξ'.re)]
    calc sigma3 ξ'.im ^ 2 = t1Real * (t1Real⁻¹ * sigma3 ξ'.im ^ 2) := by field_simp
      _ ≤ t1Real * 1 := mul_le_mul_of_nonneg_left hle ht1_pos.le
      _ = t1Real := mul_one _
  have htrA : (cubicTrace (ξ'.re ^ 2) : ℝ) < 12 := by rw [← sigma_sq_sum_eq_trace_sq]; linarith
  have htrB : (cubicTrace (ξ'.im ^ 2) : ℝ) < 9 := by
    rw [← sigma_sq_sum_eq_trace_sq]
    have h2 := t2Real_bounds; have h3 := t3Real_bounds; have h1 := t1Real_hi
    have hb1 : sigma1 ξ'.im ^ 2 ≤ (1533 / 1000 : ℝ) * ((968 / 100 - 1) / 4) :=
      hsig1_im.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
    have hb2 : sigma2 ξ'.im ^ 2 ≤ (348 / 1000 : ℝ) * ((2109 / 100 - 1) / 4) :=
      hsig2_im.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
    linarith
  have htrA_int : cubicTrace (ξ'.re ^ 2) < 12 := by exact_mod_cast htrA
  have htrB_int : cubicTrace (ξ'.im ^ 2) < 9 := by exact_mod_cast htrB
  rw [cubicTrace_sq] at htrA_int htrB_int
  have hAmem : ξ'.re ∈ relCandA :=
    mem_relCand_of_sumSq_le (by rw [sumSq4_def]; omega)
      (fun i j k h ↦ relCandA_exhaustive i j k h)
      (fun z hz ↦ have : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        ⟨⟨(z + 1).toNat, by omega⟩, by simp only [toInt3]; omega⟩)
  have hBmem : ξ'.im ∈ relCandB :=
    mem_relCand_of_sumSq_le (by rw [sumSq4_def]; omega)
      (fun i j k h ↦ relCandB_exhaustive i j k h)
      (fun z hz ↦ have : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        ⟨⟨(z + 1).toNat, by omega⟩, by simp only [toInt3]; omega⟩)
  have hAB : (ξ'.re = 1 ∨ ξ'.re = -1) ∧ ξ'.im = 0 := by
    apply relQuad_small_norm_one ξ'.re hAmem ξ'.im hBmem
    simpa [QuadraticAlgebra.norm_def, sq, mul_assoc] using hξ'_norm
  have hξ'_eq_pm1 : ξ' = 1 ∨ ξ' = -1 := by
    rcases hAB with ⟨hre | hre, him⟩
    · left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · right; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hinv : ξ = ξ' * (eta1Unit ^ (-a) * eta2Unit ^ (-b) : RelQuadRingˣ).val := by
    dsimp [ξ']
    have hid := commGroup_zpow_mul_neg eta1Unit eta2Unit a b
    rw [← Units.val_mul (eta1Unit ^ a), ← Units.val_mul (eta1Unit ^ (-a)), mul_assoc,
      ← Units.val_mul (eta1Unit ^ a * eta2Unit ^ b), hid, Units.val_one, mul_one]
  rcases hξ'_eq_pm1 with h1 | h1
  · exact ⟨1, -a, -b, Or.inl rfl, by rw [hinv, h1, one_mul, one_smul]⟩
  · exact ⟨-1, -a, -b, Or.inr rfl, by rw [hinv, h1, neg_one_mul]; ext <;> simp⟩

private lemma exists_fPow_repr_of_relNorm_eq_one {ξ : RelQuadRing} (hξ : ξ.norm = 1) :
    ∃ (s a b : ℤ), (s = 1 ∨ s = -1) ∧
      ξ = s • (f1Unit ^ a * f2Unit ^ b : RelQuadRingˣ).val := by
  obtain ⟨s₀, a, b, hs₀, hξ_eq⟩ := exists_pm1_mul_etaPow_of_relNorm_eq_one hξ
  have heta1 : eta1Unit = (-1 : RelQuadRingˣ) * f1Unit := by ext <;> decide
  have heta2 : eta2Unit = f1Unit⁻¹ * f2Unit := by ext <;> decide
  have hneg1 : ∀ k : ℤ, ((-1 : RelQuadRingˣ) ^ k : RelQuadRingˣ).val = 1 ∨
      ((-1 : RelQuadRingˣ) ^ k : RelQuadRingˣ).val = -1 := by
    intro k
    have hsq : ((-1 : RelQuadRingˣ) ^ (2 : ℤ)) = 1 := by ext <;> decide
    rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow, Units.val_one]
    · right; rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul]; ext <;> decide
  have hprod_f : (eta1Unit ^ a * eta2Unit ^ b : RelQuadRingˣ) =
      (-1 : RelQuadRingˣ) ^ a * (f1Unit ^ (a - b) * f2Unit ^ b) := by
    have h := rel_unit_basis_change heta1 heta2 (-a) (-b)
    simpa only [neg_neg, sub_eq_add_neg] using h
  rw [hprod_f, Units.val_mul ((-1 : RelQuadRingˣ) ^ a)] at hξ_eq
  rcases hneg1 a with hn1 | hn1
  · exact ⟨s₀, a - b, b, hs₀, by rw [hξ_eq, hn1, one_mul]⟩
  · refine ⟨-s₀, a - b, b, by rcases hs₀ with rfl | rfl <;> omega, ?_⟩
    rw [hξ_eq, hn1, neg_one_mul]
    ext <;> simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul] <;> ring

private lemma yz_relQuad_repr {X₁ : TzanakisCubicIntˣ}
    (h1 : (tauUnit (tauUnit X₁) * X₁⁻¹).val ^ 2 +
      (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (tauUnit X₁ * X₁⁻¹).val ^ 2 =
        1 + (t2Unit⁻¹ : TzanakisCubicIntˣ).val) :
    let Y := tauUnit (tauUnit X₁) * X₁⁻¹
    let Z := tauUnit X₁ * X₁⁻¹
    ∃ (s a b : ℤ), (s = 1 ∨ s = -1) ∧
      (⟨Y.val, Z.val⟩ : RelQuadRing) =
          s • (⟨1, 1⟩ * (f1Unit ^ a * f2Unit ^ b : RelQuadRingˣ).val) := by
  intro Y Z
  let inv1w : RelQuadRing := (-(t3Unit⁻¹ : TzanakisCubicIntˣ).val) • ⟨1, -1⟩
  have hinv_mul : inv1w * ⟨1, 1⟩ = 1 := by
    have h : -(t3Unit⁻¹ : TzanakisCubicIntˣ).val * (1 - mu) = 1 := by
      have hm : (1 : TzanakisCubicInt) - mu = -(t3Unit : TzanakisCubicIntˣ).val := by ext <;> decide
      have hmul : (t3Unit⁻¹ : TzanakisCubicIntˣ).val * (t3Unit : TzanakisCubicIntˣ).val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hm]; linear_combination hmul
    have heq : inv1w * ⟨1, 1⟩ = ⟨-(t3Unit⁻¹ : TzanakisCubicIntˣ).val * (1 - mu), 0⟩ := by
      dsimp [inv1w]
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
    rw [heq, h]; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  let ξ : RelQuadRing := ⟨Y.val, Z.val⟩ * inv1w
  have hξ_norm : ξ.norm = 1 := by
    have hadd : (1 : TzanakisCubicInt) + (t2Unit⁻¹ : TzanakisCubicIntˣ).val =
        -(t3Unit : TzanakisCubicIntˣ).val := by ext <;> decide
    have hn1 : (⟨Y.val, Z.val⟩ : RelQuadRing).norm = -(t3Unit : TzanakisCubicIntˣ).val := by
      rw [QuadraticAlgebra.norm_def, mu_eq_neg_t2_inv]; simp only [zero_mul, add_zero]
      linear_combination h1 + hadd
    have hn2 : inv1w.norm = -(t3Unit⁻¹ : TzanakisCubicIntˣ).val := by
      dsimp [inv1w]
      rw [QuadraticAlgebra.norm_def, mu_eq_neg_t2_inv]
      simp only [mul_one, mul_neg, zero_mul]
      have hmul : (t3Unit⁻¹ : TzanakisCubicIntˣ).val * (t3Unit : TzanakisCubicIntˣ).val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      linear_combination (t3Unit⁻¹ : TzanakisCubicIntˣ).val ^ 2 * hadd -
        (t3Unit⁻¹ : TzanakisCubicIntˣ).val * hmul
    have hmul : (t3Unit : TzanakisCubicIntˣ).val * (t3Unit⁻¹ : TzanakisCubicIntˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    dsimp [ξ]; rw [map_mul, hn1, hn2]; linear_combination hmul
  obtain ⟨s, a, b, hs, hξ_eq⟩ := exists_fPow_repr_of_relNorm_eq_one hξ_norm
  refine ⟨s, a, b, hs, ?_⟩
  calc (⟨Y.val, Z.val⟩ : RelQuadRing) = (⟨Y.val, Z.val⟩ : RelQuadRing) * (inv1w * ⟨1, 1⟩) := by
        rw [hinv_mul, mul_one]
    _ = ξ * ⟨1, 1⟩ := by dsimp [ξ]; ring
    _ = (s • (f1Unit ^ a * f2Unit ^ b : RelQuadRingˣ).val) * ⟨1, 1⟩ := by rw [hξ_eq]
    _ = s • (⟨1, 1⟩ * (f1Unit ^ a * f2Unit ^ b : RelQuadRingˣ).val) := by ext <;> simp <;> ring

/-! ### Step 4: Modular reductions (`mod 3, 4, 8`) and `2`-adic Skolem descent -/

private def muZMod (n : ℕ) : TzanakisCubicZMod n := ⟨-1, -1, 1⟩

private lemma toZMod_mu (n : ℕ) : toZMod n mu = muZMod n := by ext <;> simp [mu, muZMod]

private abbrev RelQuadMod (n : ℕ) := QuadraticAlgebra (TzanakisCubicZMod n) (muZMod n) 0

private def modRelHom (n : ℕ) : RelQuadRing →+* RelQuadMod n where
  toFun z := ⟨toZMod n z.re, toZMod n z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by ext <;> simp [toZMod_mu]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

private def modRelUnit (n : ℕ) (u : RelQuadRingˣ) : (RelQuadMod n)ˣ :=
  Units.map (modRelHom n).toMonoidHom u

private lemma modRelHom_zpow (n : ℕ) (u : RelQuadRingˣ) (k : ℤ) :
    modRelHom n (u ^ k : RelQuadRingˣ).val = ((modRelUnit n u ^ k : (RelQuadMod n)ˣ).val) :=
  congrArg (fun z : (RelQuadMod n)ˣ ↦ z.val) (map_zpow (Units.map (modRelHom n).toMonoidHom) u k)

private def f1ZMod (n : ℕ) : RelQuadMod n := ⟨⟨-1, 0, 1⟩, ⟨-1, -1, 0⟩⟩

private def f2ZMod (n : ℕ) : RelQuadMod n := ⟨⟨1, 2, 0⟩, ⟨-2, -2, 0⟩⟩

private def f1Mod (n : ℕ) : RelQuadMod n := modRelHom n f1Unit.val

private def f2Mod (n : ℕ) : RelQuadMod n := modRelHom n f2Unit.val

private lemma f1Unit_val_eq : f1Unit.val = (⟨⟨-1, 0, 1⟩, ⟨-1, -1, 0⟩⟩ : RelQuadRing) := by
  ext <;> decide

private lemma f2Unit_val_eq : f2Unit.val = (⟨⟨1, 2, 0⟩, ⟨-2, -2, 0⟩⟩ : RelQuadRing) := by
  ext <;> decide

private lemma f1Mod_eq (n : ℕ) : f1Mod n = f1ZMod n := by
  dsimp [f1Mod]; rw [f1Unit_val_eq]; ext <;> simp [modRelHom, f1ZMod]

private lemma f2Mod_eq (n : ℕ) : f2Mod n = f2ZMod n := by
  dsimp [f2Mod]; rw [f2Unit_val_eq]; ext <;> simp [modRelHom, f2ZMod]

private lemma relQuadUnit_pow_eq_one {n d : ℕ} (u : RelQuadRingˣ) (v : RelQuadMod n)
    (huv : modRelHom n u.val = v) (hv : v ^ d = 1) : modRelUnit n u ^ d = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have h1 : (modRelUnit n u).val = v := huv
  rw [h1, hv, Units.val_one]

private lemma f1ZMod3_pow6 : f1ZMod 3 ^ 6 = ⟨⟨2, 0, 0⟩, ⟨0, 0, 0⟩⟩ := by ext <;> decide

private lemma f2ZMod3_pow6 : f2ZMod 3 ^ 6 = ⟨⟨2, 0, 0⟩, ⟨0, 0, 0⟩⟩ := by ext <;> decide

private lemma f1Mod3_pow12 : modRelUnit 3 f1Unit ^ 12 = 1 :=
  relQuadUnit_pow_eq_one f1Unit (f1ZMod 3) (f1Mod_eq 3)
    (by rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, f1ZMod3_pow6]; ext <;> decide)

private lemma f2Mod3_pow12 : modRelUnit 3 f2Unit ^ 12 = 1 :=
  relQuadUnit_pow_eq_one f2Unit (f2ZMod 3) (f2Mod_eq 3)
    (by rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, f2ZMod3_pow6]; ext <;> decide)

private lemma f1Mod4_pow4 : modRelUnit 4 f1Unit ^ 4 = 1 :=
  relQuadUnit_pow_eq_one f1Unit (f1ZMod 4) (f1Mod_eq 4) (by ext <;> decide)

private lemma f2Mod4_pow2 : modRelUnit 4 f2Unit ^ 2 = 1 :=
  relQuadUnit_pow_eq_one f2Unit (f2ZMod 4) (f2Mod_eq 4) (by ext <;> decide)

private lemma f1Mod8_pow8 : modRelUnit 8 f1Unit ^ 8 = 1 :=
  relQuadUnit_pow_eq_one f1Unit (f1ZMod 8) (f1Mod_eq 8) (by ext <;> decide)

private lemma f2Mod8_pow4 : modRelUnit 8 f2Unit ^ 4 = 1 :=
  relQuadUnit_pow_eq_one f2Unit (f2ZMod 8) (f2Mod_eq 8) (by ext <;> decide)

private lemma mod3_pos_check : ∀ a b : Fin 12,
    let r : RelQuadMod 3 := ⟨1, 1⟩ * f1Mod 3 ^ a.val * f2Mod 3 ^ b.val
    r.re = r.im * tau r.im → r.re * r.im = 1 → b = a := by
  rw [f1Mod_eq 3, f2Mod_eq 3]
  have hdec : ∀ a b : Fin 12, let r : RelQuadMod 3 := ⟨1, 1⟩ * f1ZMod 3 ^ a.val * f2ZMod 3 ^ b.val
      toTriple r.re = toTriple (r.im * tau r.im) →
        toTriple (r.re * r.im) = (1, 0, 0) → b = a := by decide
  intro a b; dsimp only; intro hr h1; exact hdec a b (congrArg toTriple hr) (congrArg toTriple h1)

private lemma mod3_neg_check : ∀ a b : Fin 12,
    let r : RelQuadMod 3 := -(⟨1, 1⟩ * f1Mod 3 ^ a.val * f2Mod 3 ^ b.val)
    r.re = r.im * tau r.im → r.re * r.im = 1 → b.val = (a.val + 6) % 12 := by
  rw [f1Mod_eq 3, f2Mod_eq 3]
  have hdec : ∀ a b : Fin 12,
      let r : RelQuadMod 3 := -(⟨1, 1⟩ * f1ZMod 3 ^ a.val * f2ZMod 3 ^ b.val)
      toTriple r.re = toTriple (r.im * tau r.im) →
        toTriple (r.re * r.im) = (1, 0, 0) → b.val = (a.val + 6) % 12 := by decide
  intro a b; dsimp only; intro hr h1; exact hdec a b (congrArg toTriple hr) (congrArg toTriple h1)

private lemma mod4_pos_check : ∀ (a : Fin 4) (b : Fin 2),
    let r : RelQuadMod 4 := ⟨1, 1⟩ * f1Mod 4 ^ a.val * f2Mod 4 ^ b.val
    a.val % 2 = b.val % 2 → r.re = r.im * tau r.im →
      (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 1) := by
  rw [f1Mod_eq 4, f2Mod_eq 4]
  have hdec : ∀ (a : Fin 4) (b : Fin 2),
      let r : RelQuadMod 4 := ⟨1, 1⟩ * f1ZMod 4 ^ a.val * f2ZMod 4 ^ b.val
      a.val % 2 = b.val % 2 → toTriple r.re = toTriple (r.im * tau r.im) →
        (a.val = 0 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 1) := by decide
  intro a b; dsimp only; intro hpar hr; exact hdec a b hpar (congrArg toTriple hr)

private lemma mod8_neg_check : ∀ (a : Fin 8) (b : Fin 4),
    let r : RelQuadMod 8 := -(⟨1, 1⟩ * f1Mod 8 ^ a.val * f2Mod 8 ^ b.val)
    (b.val + 4 - a.val % 4) % 4 = 2 → r.re = r.im * tau r.im → a.val = 7 ∧ b.val = 1 := by
  rw [f1Mod_eq 8, f2Mod_eq 8]
  have hdec : ∀ (a : Fin 8) (b : Fin 4),
      let r : RelQuadMod 8 := -(⟨1, 1⟩ * f1ZMod 8 ^ a.val * f2ZMod 8 ^ b.val)
      (b.val + 4 - a.val % 4) % 4 = 2 → toTriple r.re = toTriple (r.im * tau r.im) →
        a.val = 7 ∧ b.val = 1 := by decide
  intro a b; dsimp only; intro hd hr; exact hdec a b hd (congrArg toTriple hr)

private lemma cubicNorm_eq_one_mod3_sum {W : TzanakisCubicInt} (hW : cubicNorm W = 1) :
    ((W.a₀ + W.a₁ + W.a₂ : ℤ) : ZMod 3) = 1 := by
  have hmod3 : ((cubicNorm W - (W.a₀ + W.a₁ + W.a₂) ^ 3 : ℤ) : ZMod 3) = 0 := by
    rw [cubicNorm_def]
    simp only [tau_a₀, tau_a₁, tau_a₂, tc_a₀_mul, tc_a₁_mul, tc_a₂_mul]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow,
      Int.cast_ofNat]
    generalize (W.a₀ : ZMod 3) = u₀, (W.a₁ : ZMod 3) = u₁, (W.a₂ : ZMod 3) = u₂
    revert u₀ u₁ u₂; decide
  have hpow : ((W.a₀ + W.a₁ + W.a₂ : ℤ) : ZMod 3) ^ 3 = 1 := by
    have hW3 : ((cubicNorm W : ℤ) : ZMod 3) = 1 := by rw [hW]; rfl
    rw [Int.cast_sub, Int.cast_pow] at hmod3
    linear_combination -hmod3 + hW3
  generalize ((W.a₀ + W.a₁ + W.a₂ : ℤ) : ZMod 3) = u at hpow
  revert u; decide

private lemma mod3_cube_eq_sum (a₀ a₁ a₂ : ZMod 3) :
    (⟨a₀, a₁, a₂⟩ : TzanakisCubicZMod 3) ^ 3 = ⟨a₀ + a₁ + a₂, 0, 0⟩ := by
  apply toTriple_inj; revert a₀ a₁ a₂; decide

private lemma toNat_emod_of_dvd (x m n : ℤ) {m' : ℕ} (hm' : m = m') (hm : 0 < m)
    (hn : 0 < n) (hd : m ∣ n) : (x % m).toNat = (x % n).toNat % m' := by
  subst hm'; zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact (Int.emod_emod_of_dvd x hd).symm

private lemma emod_eq_of_toNat_eq (x : ℤ) {m : ℤ} (hm : 0 < m) {k : ℕ}
    (h : (x % m).toNat = k) : x % m = k := by
  have hk : ((x % m).toNat : ℤ) = k := congrArg Nat.cast h
  rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')] at hk

private lemma mod_reduction_base_cases {X₁ : TzanakisCubicIntˣ} {s a b : ℤ}
    (hXnorm : cubicNorm X₁.val = 1) (hs : s = 1 ∨ s = -1)
    (hYZ_mul : (tauUnit (tauUnit X₁) * X₁⁻¹) * (tauUnit X₁ * X₁⁻¹) = X₁⁻¹ ^ 3)
    (hYZ_tau : (tauUnit (tauUnit X₁) * X₁⁻¹) = (tauUnit X₁ * X₁⁻¹) *
      tauUnit (tauUnit X₁ * X₁⁻¹))
    (hrep : (⟨(tauUnit (tauUnit X₁) * X₁⁻¹).val, (tauUnit X₁ * X₁⁻¹).val⟩ : RelQuadRing) =
      s • (⟨1, 1⟩ * (f1Unit ^ a * f2Unit ^ b : RelQuadRingˣ).val)) :
    ∃ a₀ b₀ M N : ℤ,
      ((s = 1 ∧ a₀ = 0 ∧ b₀ = 0) ∨ (s = 1 ∧ a₀ = 1 ∧ b₀ = 1) ∨
        (s = -1 ∧ a₀ = -1 ∧ b₀ = 1)) ∧ a = a₀ + 4 * M ∧ b = b₀ + 2 * N := by
  let Y := tauUnit (tauUnit X₁) * X₁⁻¹
  let Z := tauUnit X₁ * X₁⁻¹
  have hY_eq : Y.val = Z.val * tau Z.val := congrArg Units.val hYZ_tau
  have hYZ_eq : Y.val * Z.val = (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 3 := by
    calc Y.val * Z.val = (Y * Z).val := rfl
      _ = (X₁⁻¹ ^ 3 : TzanakisCubicIntˣ).val := congrArg Units.val hYZ_mul
      _ = (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 3 := Units.val_pow_eq_pow_val _ 3
  have hXinv_norm : cubicNorm (X₁⁻¹ : TzanakisCubicIntˣ).val = 1 := by
    have hm : X₁.val * (X₁⁻¹ : TzanakisCubicIntˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc := congrArg cubicNorm hm
    rw [cubicNorm_mul, hXnorm, one_mul] at hc
    exact hc.trans (by decide : cubicNorm 1 = 1)
  have hmod_rel : ∀ n da db : ℕ, 0 < da → 0 < db →
      modRelUnit n f1Unit ^ da = 1 → modRelUnit n f2Unit ^ db = 1 →
      let r : RelQuadMod n := (s : TzanakisCubicZMod n) •
        (⟨1, 1⟩ * f1Mod n ^ (a % da).toNat * f2Mod n ^ (b % db).toNat)
      r.re = toZMod n Y.val ∧ r.im = toZMod n Z.val ∧ r.re = r.im * tau r.im := by
    intro n da db hda hdb hf1d hf2d
    have hunit_pow : ∀ u : RelQuadRingˣ, ∀ d : ℕ, 0 < d → modRelUnit n u ^ d = 1 → ∀ k : ℤ,
        ((modRelUnit n u ^ k : (RelQuadMod n)ˣ).val) = (modRelHom n u.val) ^ (k % d).toNat := by
      intro u d hd hud k
      have hdiv : k = (d : ℤ) * (k / d) + k % d := (Int.mul_ediv_add_emod k d).symm
      have hnn : 0 ≤ k % d := Int.emod_nonneg k (by omega)
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hud, one_zpow, one_mul,
        ← Int.toNat_of_nonneg hnn, zpow_natCast]
      rfl
    have h1 : modRelHom n (⟨Y.val, Z.val⟩ : RelQuadRing) = (s : TzanakisCubicZMod n) •
        (⟨1, 1⟩ * f1Mod n ^ (a % da).toNat * f2Mod n ^ (b % db).toNat) := by
      rw [hrep]
      have hsm : ∀ (c : ℤ) (w : RelQuadRing),
          modRelHom n (c • w) = (c : TzanakisCubicZMod n) • modRelHom n w := by
        intro c w
        have hcw : c • w = (c : RelQuadRing) * w := by ext <;> simp
        have hcwm : (c : TzanakisCubicZMod n) • modRelHom n w =
            (c : RelQuadMod n) * modRelHom n w := by ext <;> simp
        rw [hcw, hcwm, map_mul, map_intCast]
      have h11 : modRelHom n ⟨1, 1⟩ = (⟨1, 1⟩ : RelQuadMod n) := by
        dsimp [modRelHom]; ext <;> simp
      rw [hsm, map_mul, h11, Units.val_mul, map_mul, modRelHom_zpow, modRelHom_zpow,
        hunit_pow f1Unit da hda hf1d a, hunit_pow f2Unit db hdb hf2d b, mul_assoc]
      rfl
    have hre : (modRelHom n (⟨Y.val, Z.val⟩ : RelQuadRing)).re = toZMod n Y.val := rfl
    have him : (modRelHom n (⟨Y.val, Z.val⟩ : RelQuadRing)).im = toZMod n Z.val := rfl
    have htau : toZMod n Y.val = toZMod n Z.val * tau (toZMod n Z.val) := by
      rw [hY_eq, map_mul, toZMod_tau]
    exact ⟨by rw [← h1, hre], by rw [← h1, him], by rw [← h1, hre, him]; exact htau⟩
  have hYZ_mod3 : toZMod 3 Y.val * toZMod 3 Z.val = 1 := by
    rw [← map_mul, hYZ_eq, map_pow]
    have h3 := mod3_cube_eq_sum ((toZMod 3 (X₁⁻¹ : TzanakisCubicIntˣ).val).a₀)
      ((toZMod 3 (X₁⁻¹ : TzanakisCubicIntˣ).val).a₁) ((toZMod 3 (X₁⁻¹ : TzanakisCubicIntˣ).val).a₂)
    rw [h3]
    have hsum3 := cubicNorm_eq_one_mod3_sum hXinv_norm
    ext
    · simp only [toZMod_a₀, toZMod_a₁, toZMod_a₂, tc_a₀_one]
      rw [← Int.cast_add, ← Int.cast_add]; exact hsum3
    · rfl
    · rfl
  rcases hs with rfl | rfl
  · obtain ⟨hre3, him3, htau3⟩ := hmod_rel 3 12 12 (by decide) (by decide) f1Mod3_pow12 f2Mod3_pow12
    have h12 : (b % 12).toNat = (a % 12).toNat := by
      have hm := mod3_pos_check ⟨(a % 12).toNat, by omega⟩ ⟨(b % 12).toNat, by omega⟩
      have hre' : ((⟨1, 1⟩ * f1Mod 3 ^ (a % 12).toNat * f2Mod 3 ^ (b % 12).toNat :
          RelQuadMod 3).re) = toZMod 3 Y.val := by simpa using hre3
      have him' : ((⟨1, 1⟩ * f1Mod 3 ^ (a % 12).toNat * f2Mod 3 ^ (b % 12).toNat :
          RelQuadMod 3).im) = toZMod 3 Z.val := by simpa using him3
      exact congrArg Fin.val (hm (by simpa using htau3) (by rw [hre', him']; exact hYZ_mod3))
    have ha4 :=
      toNat_emod_of_dvd a 4 12 (rfl : (4 : ℤ) = (4 : ℕ)) (by omega) (by omega) (by decide)
    have hb2 :=
      toNat_emod_of_dvd b 2 12 (rfl : (2 : ℤ) = (2 : ℕ)) (by omega) (by omega) (by decide)
    have hpar : (a % 4).toNat % 2 = (b % 2).toNat % 2 := by
      rw [ha4, hb2, h12, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]
    obtain ⟨_, _, htau4⟩ := hmod_rel 4 4 2 (by decide) (by decide) f1Mod4_pow4 f2Mod4_pow2
    rcases mod4_pos_check ⟨(a % 4).toNat, by omega⟩ ⟨(b % 2).toNat, by omega⟩
        hpar (by simpa using htau4) with ⟨ha0, hb0⟩ | ⟨ha1, hb1⟩
    · have ha4z := emod_eq_of_toNat_eq a (by omega : (0 : ℤ) < 4) ha0
      have hb2z := emod_eq_of_toNat_eq b (by omega : (0 : ℤ) < 2) hb0
      exact ⟨0, 0, a / 4, b / 2, Or.inl ⟨rfl, rfl, rfl⟩, by omega, by omega⟩
    · have ha4z := emod_eq_of_toNat_eq a (by omega : (0 : ℤ) < 4) ha1
      have hb2z := emod_eq_of_toNat_eq b (by omega : (0 : ℤ) < 2) hb1
      exact ⟨1, 1, (a - 1) / 4, (b - 1) / 2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by omega, by omega⟩
  · obtain ⟨hre3, him3, htau3⟩ := hmod_rel 3 12 12 (by decide) (by decide) f1Mod3_pow12 f2Mod3_pow12
    have h12 : (b % 12).toNat = ((a % 12).toNat + 6) % 12 := by
      have hm := mod3_neg_check ⟨(a % 12).toNat, by omega⟩ ⟨(b % 12).toNat, by omega⟩
      have hre' : (-(⟨1, 1⟩ * f1Mod 3 ^ (a % 12).toNat * f2Mod 3 ^ (b % 12).toNat :
          RelQuadMod 3)).re = toZMod 3 Y.val := by simpa [neg_one_smul] using hre3
      have him' : (-(⟨1, 1⟩ * f1Mod 3 ^ (a % 12).toNat * f2Mod 3 ^ (b % 12).toNat :
          RelQuadMod 3)).im = toZMod 3 Z.val := by simpa [neg_one_smul] using him3
      exact hm (by simpa [neg_one_smul] using htau3) (by rw [hre', him']; exact hYZ_mod3)
    have ha4_12 : (a % 8).toNat % 4 = (a % 12).toNat % 4 := by
      rw [← toNat_emod_of_dvd a 4 8 (rfl : (4 : ℤ) = (4 : ℕ)) (by omega) (by omega) (by decide),
        ← toNat_emod_of_dvd a 4 12 (rfl : (4 : ℤ) = (4 : ℕ)) (by omega) (by omega) (by decide)]
    have hb4_12 : (b % 4).toNat = ((a % 12).toNat + 6) % 4 := by
      rw [toNat_emod_of_dvd b 4 12 (rfl : (4 : ℤ) = (4 : ℕ)) (by omega) (by omega) (by decide),
        h12, Nat.mod_mod_of_dvd _ (by decide)]
    have hdiff4 : ((b % 4).toNat + 4 - (a % 8).toNat % 4) % 4 = 2 := by
      rw [ha4_12, hb4_12]; omega
    have hneg_smul : ∀ (w : RelQuadMod 8),
        ((-1 : ℤ) : TzanakisCubicZMod 8) • w = -w := fun w ↦ by
      rw [Int.cast_neg, Int.cast_one]; ext <;> simp
    have h8_cast : ((8 : ℕ) : ℤ) = 8 := rfl
    have h4_cast : ((4 : ℕ) : ℤ) = 4 := rfl
    obtain ⟨_, _, htau8⟩ := hmod_rel 8 8 4 (by decide) (by decide) f1Mod8_pow8 f2Mod8_pow4
    rw [hneg_smul, h8_cast, h4_cast] at htau8
    have h8 := mod8_neg_check ⟨(a % 8).toNat, by omega⟩ ⟨(b % 4).toNat, by omega⟩
      hdiff4 htau8
    have ha8 := emod_eq_of_toNat_eq a (by omega : (0 : ℤ) < 8) h8.1
    have hb4 := emod_eq_of_toNat_eq b (by omega : (0 : ℤ) < 4) h8.2
    have ha4' : a % 4 = 3 := by
      rw [← Int.emod_emod_of_dvd a (by decide : (4 : ℤ) ∣ 8), ha8]; norm_num
    have hb2' : b % 2 = 1 := by
      rw [← Int.emod_emod_of_dvd b (by decide : (2 : ℤ) ∣ 4), hb4]; norm_num
    exact ⟨-1, 1, (a + 1) / 4, (b - 1) / 2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by omega, by omega⟩

private def u1Elem : RelQuadRing := ⟨⟨4, 16, 10⟩, ⟨-6, -22, -11⟩⟩

private def u2Elem : RelQuadRing := ⟨⟨0, 2, 2⟩, ⟨-1, -3, -2⟩⟩

private lemma f1_pow_four_eq : (f1Unit ^ 4 : RelQuadRingˣ).val = 1 + (4 : ℤ) • u1Elem := by
  ext <;> decide

private lemma f2_pow_two_eq : (f2Unit ^ 2 : RelQuadRingˣ).val = 1 + (4 : ℤ) • u2Elem := by
  ext <;> decide

private lemma two_adic_prod_expand {R : Type*} [CommRing R] (A₀ A₁ A₂ B₀ B₁ B₂ : R) (k : ℕ) :
    (A₀ + ((2 : ℤ) ^ (k + 2)) • A₁ + ((2 : ℤ) ^ (k + 3)) • A₂) *
      (B₀ + ((2 : ℤ) ^ (k + 2)) • B₁ + ((2 : ℤ) ^ (k + 3)) • B₂) =
    A₀ * B₀ + ((2 : ℤ) ^ (k + 2)) • (A₀ * B₁ + A₁ * B₀) +
      ((2 : ℤ) ^ (k + 3)) • (A₀ * B₂ + A₂ * B₀ + ((2 : ℤ) ^ (k + 1)) • (A₁ * B₁) +
        ((2 : ℤ) ^ (k + 2)) • (A₁ * B₂ + A₂ * B₁) + ((2 : ℤ) ^ (k + 3)) • (A₂ * B₂)) := by
  simp only [zsmul_eq_mul]
  have h2k : (((2 : ℤ) ^ (k + 2) : ℤ) : R) * (((2 : ℤ) ^ (k + 2) : ℤ) : R) =
      (((2 : ℤ) ^ (k + 3) : ℤ) : R) * (((2 : ℤ) ^ (k + 1) : ℤ) : R) := by
    rw [← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add,
      show (k + 2) + (k + 2) = (k + 3) + (k + 1) by omega]
  linear_combination (A₁ * B₁) * h2k

private lemma relQuad_one_add_four_pow_nat (V : RelQuadRing) (n : ℕ) :
    ∃ W : RelQuadRing, (1 + (4 : ℤ) • V) ^ n = 1 + (4 * (n : ℤ)) • V + (16 : ℤ) • W := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨W, hW⟩
    refine ⟨(k : ℤ) • (V * V) + W + (4 : ℤ) • (W * V), ?_⟩
    rw [pow_succ, hW]; simp only [zsmul_eq_mul]; push_cast; ring

private lemma one_add_four_star_pow_aux {R : Type*} [CommRing R] (uinv U U0 W : R) (n : ℕ)
    (hinv : uinv = 1 + (4 : ℤ) • (2 • U0 - U))
    (h : (1 + (4 : ℤ) • (2 • U0 - U)) ^ n = 1 + (4 * (n : ℤ)) • (2 • U0 - U) + (16 : ℤ) • W) :
    uinv ^ n = 1 + ((2 : ℤ) ^ (0 + 2)) • ((-(n : ℤ)) • U) +
      ((2 : ℤ) ^ (0 + 3)) • ((n : ℤ) • U0 + (2 : ℤ) • W) := by
  rw [hinv, h]; simp only [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring

private lemma relQuad_unit_two_pow_mul_mod {u : RelQuadRingˣ} {U : RelQuadRing}
    (hnorm : u.val.norm = 1) (hu : u.val = 1 + (4 : ℤ) • U) (k : ℕ) (m' : ℤ) :
    ∃ W : RelQuadRing, (u ^ ((2 : ℤ) ^ k * m') : RelQuadRingˣ).val =
      1 + ((2 : ℤ) ^ (k + 2)) • (m' • U) + ((2 : ℤ) ^ (k + 3)) • W := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    rcases le_or_gt 0 m' with hm | hm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨W, hW⟩ := relQuad_one_add_four_pow_nat U n
      refine ⟨(2 : ℤ) • W, ?_⟩
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hu, hW]
      simp only [zsmul_eq_mul]; push_cast; ring
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m')
      have hinv : (u⁻¹ : RelQuadRingˣ).val = 1 + (4 : ℤ) • star U := by
        have hst : u.val * star u.val = 1 := by
          rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
        have hmul : (u⁻¹ : RelQuadRingˣ).val * u.val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have h1 : (u⁻¹ : RelQuadRingˣ).val = star u.val := by
          linear_combination star u.val * hmul - (u⁻¹ : RelQuadRingˣ).val * hst
        rw [h1, hu]
        ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
      obtain ⟨W, hW⟩ := relQuad_one_add_four_pow_nat (star U) n
      have hstar : star U = 2 • (⟨U.re, 0⟩ : RelQuadRing) - U := by
        ext <;> simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring
      have hinv' : (u⁻¹ : RelQuadRingˣ).val =
          1 + (4 : ℤ) • (2 • (⟨U.re, 0⟩ : RelQuadRing) - U) := by
        rw [hinv, hstar]
      have hW' : (1 + (4 : ℤ) • (2 • (⟨U.re, 0⟩ : RelQuadRing) - U)) ^ n =
          1 + (4 * (n : ℤ)) • (2 • (⟨U.re, 0⟩ : RelQuadRing) - U) + (16 : ℤ) • W := by
        rw [← hstar]; exact hW
      refine ⟨(n : ℤ) • ⟨U.re, 0⟩ + (2 : ℤ) • W, ?_⟩
      rw [show m' = -(n : ℤ) by omega, zpow_neg, zpow_natCast, Units.inv_pow_eq_pow_inv]
      exact one_add_four_star_pow_aux (u⁻¹ : RelQuadRingˣ).val U ⟨U.re, 0⟩ W n hinv' hW'
  | succ r ih =>
    rcases ih with ⟨W, hW⟩
    refine ⟨W + ((2 : ℤ) ^ r) • ((m' • U) * (m' • U)) +
      ((2 : ℤ) ^ (r + 2)) • ((m' • U) * W) + ((2 : ℤ) ^ (r + 2)) • (W * W), ?_⟩
    rw [pow_succ, show (2 : ℤ) ^ r * 2 * m' = ((2 : ℤ) ^ r * m') * 2 by ring,
      zpow_mul, zpow_two, Units.val_mul, hW, two_adic_prod_expand]
    simp only [one_mul, mul_one, zsmul_eq_mul]; push_cast; ring

private lemma commGroup_zpow_split {G : Type*} [CommGroup G] (f₁ f₂ : G) (a₀ b₀ m₁ n₁ : ℤ) :
    f₁ ^ (a₀ + m₁) * f₂ ^ (b₀ + n₁) = (f₁ ^ a₀ * f₂ ^ b₀) * (f₁ ^ m₁ * f₂ ^ n₁) := by
  rw [zpow_add, zpow_add]; ac_rfl

private lemma skolem_expand_rhs {R : Type*} [CommRing R] (b u₁ u₂ W₁ W₂ : R) (k : ℕ) (m' n' : ℤ) :
    b * ((1 + ((2 : ℤ) ^ (k + 2)) • (m' • u₁) + ((2 : ℤ) ^ (k + 3)) • W₁) *
      (1 + ((2 : ℤ) ^ (k + 2)) • (n' • u₂) + ((2 : ℤ) ^ (k + 3)) • W₂)) =
    b + ((2 : ℤ) ^ (k + 2)) • (m' • (b * u₁) + n' • (b * u₂)) +
      ((2 : ℤ) ^ (k + 3)) • (b * (W₁ + W₂ + ((2 : ℤ) ^ (k + 1)) • ((m' • u₁) * (n' • u₂)) +
        ((2 : ℤ) ^ (k + 2)) • ((m' • u₁) * W₂ + W₁ * (n' • u₂)) +
        ((2 : ℤ) ^ (k + 3)) • (W₁ * W₂))) := by
  rw [two_adic_prod_expand, one_mul, mul_one]; simp only [zsmul_eq_mul]; ring

private lemma exists_odd_of_pair_ne_zero {M N : ℤ} (hMN : M ≠ 0 ∨ N ≠ 0) :
    ∃ (k : ℕ) (m' n' : ℤ), M = (2 : ℤ) ^ k * m' ∧ N = (2 : ℤ) ^ k * n' ∧ (Odd m' ∨ Odd n') := by
  suffices ∀ n : ℕ, ∀ M N : ℤ, M.natAbs + N.natAbs = n → (M ≠ 0 ∨ N ≠ 0) →
      ∃ (k : ℕ) (m' n' : ℤ), M = (2 : ℤ) ^ k * m' ∧ N = (2 : ℤ) ^ k * n' ∧
        (Odd m' ∨ Odd n') from
    this (M.natAbs + N.natAbs) M N rfl hMN
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M N hn hne
    rcases Int.even_or_odd M with ⟨M₁, rfl⟩ | hM
    · rcases Int.even_or_odd N with ⟨N₁, rfl⟩ | hN
      · obtain ⟨k, m', n', h1, h2, hodd⟩ :=
          ih (M₁.natAbs + N₁.natAbs) (by omega) M₁ N₁ rfl (by omega)
        exact ⟨k + 1, m', n', by rw [pow_succ]; linarith, by rw [pow_succ]; linarith, hodd⟩
      · exact ⟨0, M₁ + M₁, N, by simp, by simp, Or.inr hN⟩
    · exact ⟨0, M, N, by simp, by simp, Or.inl hM⟩

private lemma skolem_two_adic_descent {s a₀ b₀ M N : ℤ}
    (hbase : (s = 1 ∧ a₀ = 0 ∧ b₀ = 0) ∨ (s = 1 ∧ a₀ = 1 ∧ b₀ = 1) ∨
      (s = -1 ∧ a₀ = -1 ∧ b₀ = 1))
    {Y Z : TzanakisCubicInt} (hYZ : Y = Z * tau Z)
    (hrep : (⟨Y, Z⟩ : RelQuadRing) =
      s • (⟨1, 1⟩ * (f1Unit ^ (a₀ + 4 * M) * f2Unit ^ (b₀ + 2 * N) : RelQuadRingˣ).val)) :
    M = 0 ∧ N = 0 := by
  by_contra hMN
  obtain ⟨k, m', n', rfl, rfl, hodd⟩ := exists_odd_of_pair_ne_zero (by tauto)
  have hf1_norm : (f1Unit ^ 4 : RelQuadRingˣ).val.norm = 1 := by
    have : f1Unit.val.norm = 1 := by simp [f1Unit, eta1Unit, unitOfRelNormOne, norm_eta1]
    rw [Units.val_pow_eq_pow_val, map_pow, this, one_pow]
  have hf2_norm : (f2Unit ^ 2 : RelQuadRingˣ).val.norm = 1 := by
    have : f2Unit.val.norm = 1 := by
      simp [f2Unit, Units.val_mul, eta1Unit, unitOfRelNormOne, norm_eta1, eta2Unit, norm_eta2]
    rw [Units.val_pow_eq_pow_val, map_pow, this, one_pow]
  obtain ⟨W₁, hW₁⟩ := relQuad_unit_two_pow_mul_mod hf1_norm f1_pow_four_eq k m'
  obtain ⟨W₂, hW₂⟩ := relQuad_unit_two_pow_mul_mod hf2_norm f2_pow_two_eq k n'
  let base : RelQuadRing := s • (⟨1, 1⟩ * (f1Unit ^ a₀ * f2Unit ^ b₀ : RelQuadRingˣ).val)
  have hm1 : f1Unit ^ (4 * ((2 : ℤ) ^ k * m')) = (f1Unit ^ 4) ^ ((2 : ℤ) ^ k * m') := by
    have h4 : ((4 : ℕ) : ℤ) = 4 := rfl
    rw [← h4, ← zpow_natCast, ← zpow_mul]
  have hm2 : f2Unit ^ (2 * ((2 : ℤ) ^ k * n')) = (f2Unit ^ 2) ^ ((2 : ℤ) ^ k * n') := by
    have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [← h2, ← zpow_natCast, ← zpow_mul]
  let W₃ : RelQuadRing := W₁ + W₂ + ((2 : ℤ) ^ (k + 1)) • ((m' • u1Elem) * (n' • u2Elem)) +
    ((2 : ℤ) ^ (k + 2)) • ((m' • u1Elem) * W₂ + W₁ * (n' • u2Elem)) +
    ((2 : ℤ) ^ (k + 3)) • (W₁ * W₂)
  have hrep2 : (⟨Y, Z⟩ : RelQuadRing) = base +
      ((2 : ℤ) ^ (k + 2)) • (m' • (base * u1Elem) + n' • (base * u2Elem)) +
      ((2 : ℤ) ^ (k + 3)) • (base * W₃) := by
    rw [hrep, commGroup_zpow_split, hm1, hm2, Units.val_mul (f1Unit ^ a₀ * f2Unit ^ b₀),
      Units.val_mul ((f1Unit ^ 4) ^ ((2 : ℤ) ^ k * m')), hW₁, hW₂]
    have hsm : s • (⟨1, 1⟩ * ((f1Unit ^ a₀ * f2Unit ^ b₀ : RelQuadRingˣ).val *
        ((1 + ((2 : ℤ) ^ (k + 2)) • (m' • u1Elem) + ((2 : ℤ) ^ (k + 3)) • W₁) *
          (1 + ((2 : ℤ) ^ (k + 2)) • (n' • u2Elem) + ((2 : ℤ) ^ (k + 3)) • W₂)))) =
        base * ((1 + ((2 : ℤ) ^ (k + 2)) • (m' • u1Elem) + ((2 : ℤ) ^ (k + 3)) • W₁) *
          (1 + ((2 : ℤ) ^ (k + 2)) • (n' • u2Elem) + ((2 : ℤ) ^ (k + 3)) • W₂)) := by
      dsimp [base]; rw [← mul_assoc (⟨1, 1⟩ : RelQuadRing), smul_mul_assoc]
    rw [hsm]
    exact skolem_expand_rhs base u1Elem u2Elem W₁ W₂ k m' n'
  let d₁ := base * u1Elem; let d₂ := base * u2Elem; let dW := base * W₃
  have hY_eq : Y = base.re + ((2 : ℤ) ^ (k + 2)) • (m' • d₁.re + n' • d₂.re) +
      ((2 : ℤ) ^ (k + 3)) • dW.re := by
    have := congrArg QuadraticAlgebra.re hrep2
    simpa only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul] using this
  have hZ_eq : Z = base.im + ((2 : ℤ) ^ (k + 2)) • (m' • d₁.im + n' • d₂.im) +
      ((2 : ℤ) ^ (k + 3)) • dW.im := by
    have := congrArg QuadraticAlgebra.im hrep2
    simpa only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul] using this
  let L₁ : TzanakisCubicInt := d₁.re - (base.im * tau d₁.im + d₁.im * tau base.im)
  let L₂ : TzanakisCubicInt := d₂.re - (base.im * tau d₂.im + d₂.im * tau base.im)
  have hbase_tau : base.re = base.im * tau base.im := by
    rcases hbase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext <;> decide
  let dZ₁ := m' • d₁.im + n' • d₂.im
  have hZ_mul : Z * tau Z = base.im * tau base.im +
      ((2 : ℤ) ^ (k + 2)) • (base.im * tau dZ₁ + dZ₁ * tau base.im) +
      ((2 : ℤ) ^ (k + 3)) • (base.im * tau dW.im + dW.im * tau base.im +
        ((2 : ℤ) ^ (k + 1)) • (dZ₁ * tau dZ₁) +
        ((2 : ℤ) ^ (k + 2)) • (dZ₁ * tau dW.im + dW.im * tau dZ₁) +
        ((2 : ℤ) ^ (k + 3)) • (dW.im * tau dW.im)) := by
    have hts : ∀ (c : ℤ) (w : TzanakisCubicInt), tau (c • w) = c • tau w := by
      intro c w; ext <;> simp
    conv_lhs => rw [hZ_eq, map_add, map_add, hts, hts]
    exact two_adic_prod_expand base.im dZ₁ dW.im (tau base.im) (tau dZ₁) (tau dW.im) k
  set E := base.im * tau dW.im + dW.im * tau base.im + ((2 : ℤ) ^ (k + 1)) • (dZ₁ * tau dZ₁) +
    ((2 : ℤ) ^ (k + 2)) • (dZ₁ * tau dW.im + dW.im * tau dZ₁) +
    ((2 : ℤ) ^ (k + 3)) • (dW.im * tau dW.im) - dW.re
  have hlin_zero : ((2 : ℤ) ^ (k + 2)) • (m' • L₁ + n' • L₂) = ((2 : ℤ) ^ (k + 3)) • E := by
    have hsub := sub_eq_zero.mpr hYZ
    rw [hY_eq, hZ_mul] at hsub
    have hlin : m' • L₁ + n' • L₂ = (m' • d₁.re + n' • d₂.re) -
        (base.im * tau dZ₁ + dZ₁ * tau base.im) := by
      dsimp [L₁, L₂, dZ₁]; rw [map_add]; ext <;> simp <;> ring
    rw [hlin]
    have hE : (2 : ℤ) ^ (k + 2) • ((m' • d₁.re + n' • d₂.re) -
        (base.im * tau dZ₁ + dZ₁ * tau base.im)) - ((2 : ℤ) ^ (k + 3)) • E =
        (base.re + (2 : ℤ) ^ (k + 2) • (m' • d₁.re + n' • d₂.re) + (2 : ℤ) ^ (k + 3) • dW.re) -
          (base.im * tau base.im + (2 : ℤ) ^ (k + 2) • (base.im * tau dZ₁ + dZ₁ * tau base.im) +
            (2 : ℤ) ^ (k + 3) • (E + dW.re)) := by
      rw [hbase_tau]; ext <;> simp <;> ring
    have heq0 : (base.re + (2 : ℤ) ^ (k + 2) • (m' • d₁.re + n' • d₂.re) +
        (2 : ℤ) ^ (k + 3) • dW.re) - (base.im * tau base.im +
        (2 : ℤ) ^ (k + 2) • (base.im * tau dZ₁ + dZ₁ * tau base.im) +
        (2 : ℤ) ^ (k + 3) • (E + dW.re)) = 0 := by
      simpa [E, sub_add_cancel] using hsub
    exact sub_eq_zero.mp (hE.trans heq0)
  have hdvd2 : ∀ i : Fin 3, (2 : ℤ) ∣ match i with
      | 0 => (m' • L₁ + n' • L₂).a₀ | 1 => (m' • L₁ + n' • L₂).a₁
      | 2 => (m' • L₁ + n' • L₂).a₂ := by
    have h2k_ne : ((2 : ℤ) ^ (k + 2)) ≠ 0 := by positivity
    have h2pow : (2 : ℤ) ^ (k + 3) = (2 : ℤ) ^ (k + 2) * 2 := by rw [pow_succ]
    intro i; fin_cases i
    · dsimp only
      have h0 := congrArg TzanakisCubic.a₀ hlin_zero
      simp only [tc_a₀_zsmul, h2pow] at h0
      have h0' : (2 : ℤ) ^ (k + 2) * (m' • L₁ + n' • L₂).a₀ =
          (2 : ℤ) ^ (k + 2) * (2 * E.a₀) := by
        push_cast at h0; linear_combination h0
      exact ⟨E.a₀, mul_left_cancel₀ h2k_ne h0'⟩
    · dsimp only
      have h1 := congrArg TzanakisCubic.a₁ hlin_zero
      simp only [tc_a₁_zsmul, h2pow] at h1
      have h1' : (2 : ℤ) ^ (k + 2) * (m' • L₁ + n' • L₂).a₁ =
          (2 : ℤ) ^ (k + 2) * (2 * E.a₁) := by
        push_cast at h1; linear_combination h1
      exact ⟨E.a₁, mul_left_cancel₀ h2k_ne h1'⟩
    · dsimp only
      have h2 := congrArg TzanakisCubic.a₂ hlin_zero
      simp only [tc_a₂_zsmul, h2pow] at h2
      have h2' : (2 : ℤ) ^ (k + 2) * (m' • L₁ + n' • L₂).a₂ =
          (2 : ℤ) ^ (k + 2) * (2 * E.a₂) := by
        push_cast at h2; linear_combination h2
      exact ⟨E.a₂, mul_left_cancel₀ h2k_ne h2'⟩
  have hz0 : ((m' • L₁ + n' • L₂).a₀ : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hdvd2 0)
  have hz1 : ((m' • L₁ + n' • L₂).a₁ : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hdvd2 1)
  have hz2 : ((m' • L₁ + n' • L₂).a₂ : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hdvd2 2)
  have hLmod : (toZMod 2 L₁ = ⟨1, 1, 0⟩ ∧ toZMod 2 L₂ = ⟨0, 0, 1⟩) ∨
      (toZMod 2 L₁ = ⟨0, 1, 0⟩ ∧ toZMod 2 L₂ = ⟨0, 1, 1⟩) := by
    rcases hbase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; constructor <;> ext <;> decide
    · right; constructor <;> ext <;> decide
    · right; constructor <;> ext <;> decide
  have hm_even : Even m' ∧ Even n' := by
    rcases hLmod with ⟨hL1, hL2⟩ | ⟨hL1, hL2⟩
    · have h10 : (L₁.a₀ : ZMod 2) = 1 := congrArg TzanakisCubic.a₀ hL1
      have h20 : (L₂.a₀ : ZMod 2) = 0 := congrArg TzanakisCubic.a₀ hL2
      have h12 : (L₁.a₂ : ZMod 2) = 0 := congrArg TzanakisCubic.a₂ hL1
      have h22 : (L₂.a₂ : ZMod 2) = 1 := congrArg TzanakisCubic.a₂ hL2
      simp only [tc_a₀_add, tc_a₀_zsmul, Int.cast_add, Int.cast_mul, h10, h20,
        mul_one, mul_zero, add_zero] at hz0
      simp only [tc_a₂_add, tc_a₂_zsmul, Int.cast_add, Int.cast_mul, h12, h22,
        mul_zero, mul_one, zero_add] at hz2
      exact ⟨even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz0),
        even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz2)⟩
    · have h12 : (L₁.a₂ : ZMod 2) = 0 := congrArg TzanakisCubic.a₂ hL1
      have h22 : (L₂.a₂ : ZMod 2) = 1 := congrArg TzanakisCubic.a₂ hL2
      have h11 : (L₁.a₁ : ZMod 2) = 1 := congrArg TzanakisCubic.a₁ hL1
      have h21 : (L₂.a₁ : ZMod 2) = 1 := congrArg TzanakisCubic.a₁ hL2
      simp only [tc_a₂_add, tc_a₂_zsmul, Int.cast_add, Int.cast_mul, h12, h22,
        mul_zero, mul_one, zero_add] at hz2
      simp only [tc_a₁_add, tc_a₁_zsmul, Int.cast_add, Int.cast_mul, h11, h21,
        mul_one, hz2, add_zero] at hz1
      exact ⟨even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz1),
        even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz2)⟩
  rcases hodd with hm | hn
  · exact Int.not_odd_iff_even.mpr hm_even.1 hm
  · exact Int.not_odd_iff_even.mpr hm_even.2 hn

end TzanakisProof

/-- **Ljunggren–Tzanakis cyclic cubic Thue equation**: an integer pair $(x, y) \in \mathbb{Z}^2$
satisfies $x^3 - 3 x y^2 - y^3 = 1$ if and only if
$(x, y) \in \{(1, 0), (0, -1), (-1, 1), (2, 1), (-3, 2), (1, -3)\}$. -/
theorem cube_sub_three_mul_mul_sq_sub_cube_eq_one_iff {x y : ℤ} :
    x ^ 3 - 3 * x * y ^ 2 - y ^ 3 = 1 ↔
      (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨
        (x = 2 ∧ y = 1) ∨ (x = -3 ∧ y = 2) ∨ (x = 1 ∧ y = -3) := by
  refine ⟨fun h ↦ ?_, by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num⟩
  obtain ⟨x₀, y₀, c, d, horbit, hu₀⟩ := exists_orbit_even_rep h
  let X₁ : TzanakisCubicIntˣ := t1Unit ^ c * t2Unit ^ d
  have hX₁_sq : (X₁.val) ^ 2 = ⟨x₀, -y₀, 0⟩ := by
    rw [← Units.val_pow_eq_pow_val, hu₀]
  have hXnorm : cubicNorm X₁.val = 1 := cubicNorm_tPow c d
  obtain ⟨hrel1, hYZ_tau, hYZ_mul⟩ := t2_mul_yz_eq_one_add_t2_inv X₁ hX₁_sq hXnorm
  obtain ⟨s, a, b, hs, hrep⟩ := yz_relQuad_repr hrel1
  obtain ⟨a₀, b₀, M, N, hbase, ha, hb⟩ :=
    mod_reduction_base_cases hXnorm hs hYZ_mul hYZ_tau hrep
  have hYZ_re : (tauUnit (tauUnit X₁) * X₁⁻¹).val =
      (tauUnit X₁ * X₁⁻¹).val * tau (tauUnit X₁ * X₁⁻¹).val := congrArg Units.val hYZ_tau
  rw [ha, hb] at hrep
  obtain ⟨rfl, rfl⟩ := skolem_two_adic_descent hbase hYZ_re hrep
  rw [mul_zero, add_zero, mul_zero, add_zero] at hrep
  have hx0y0 : (x₀ = 1 ∧ y₀ = 0) ∨ (x₀ = 2 ∧ y₀ = 1) := by
    have hXinv3 : (X₁⁻¹ ^ 3 : TzanakisCubicIntˣ) =
        t1Unit ^ (-3 * c) * t2Unit ^ (-3 * d) := by
      dsimp [X₁]; rw [mul_inv, mul_pow, ← zpow_neg, ← zpow_neg,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 1 <;> ring
    rcases hbase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hYZ1 : (tauUnit (tauUnit X₁) * X₁⁻¹) * (tauUnit X₁ * X₁⁻¹) = 1 := by
        apply Units.ext
        rw [Units.val_mul]
        have hre : (tauUnit (tauUnit X₁) * X₁⁻¹).val = 1 := by
          simpa using congrArg QuadraticAlgebra.re hrep
        have him : (tauUnit X₁ * X₁⁻¹).val = 1 := by
          simpa using congrArg QuadraticAlgebra.im hrep
        rw [hre, him, mul_one, Units.val_one]
      rw [hYZ1, eq_comm, hXinv3] at hYZ_mul
      obtain ⟨hc0, hd0⟩ := t_zpow_eq_one_iff.mp hYZ_mul
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      subst hc hd
      have h1 : (⟨x₀, -y₀, 0⟩ : TzanakisCubicInt) = 1 := by simpa [X₁] using hX₁_sq.symm
      exact Or.inl ⟨congrArg TzanakisCubic.a₀ h1,
        by have := congrArg TzanakisCubic.a₁ h1; simp at this; omega⟩
    · have hYZ_prod : (tauUnit (tauUnit X₁) * X₁⁻¹).val * (tauUnit X₁ * X₁⁻¹).val =
          ((t1Unit * t2Unit) ^ 3 : TzanakisCubicIntˣ).val := by
        have hval : ((1 : ℤ) • (⟨1, 1⟩ * (f1Unit ^ (1 : ℤ) * f2Unit ^ (1 : ℤ) : RelQuadRingˣ).val) :
            RelQuadRing) = ⟨⟨-1, 1, 1⟩, ⟨0, -1, -1⟩⟩ := by
          ext <;> decide
        rw [hval] at hrep
        have hre : (tauUnit (tauUnit X₁) * X₁⁻¹).val = ⟨-1, 1, 1⟩ :=
          congrArg QuadraticAlgebra.re hrep
        have him : (tauUnit X₁ * X₁⁻¹).val = ⟨0, -1, -1⟩ :=
          congrArg QuadraticAlgebra.im hrep
        rw [hre, him]; ext <;> decide
      have hprod_unit : X₁⁻¹ ^ 3 = (t1Unit * t2Unit) ^ 3 := by
        rw [← hYZ_mul]; exact Units.ext (by rw [Units.val_mul]; exact hYZ_prod)
      rw [hXinv3] at hprod_unit
      have heq1 : t1Unit ^ (-3 * c - 3) * t2Unit ^ (-3 * d - 3) = 1 := by
        calc t1Unit ^ (-3 * c - 3) * t2Unit ^ (-3 * d - 3)
            = (t1Unit ^ (-3 * c) * t2Unit ^ (-3 * d)) * ((t1Unit * t2Unit) ^ 3)⁻¹ := by
              rw [mul_pow, mul_inv, ← zpow_natCast, ← zpow_natCast, zpow_sub, zpow_sub]; ac_rfl
          _ = ((t1Unit * t2Unit) ^ 3) * ((t1Unit * t2Unit) ^ 3)⁻¹ := by rw [hprod_unit]
          _ = 1 := mul_inv_cancel _
      obtain ⟨hc3, hd3⟩ := t_zpow_eq_one_iff.mp heq1
      have hc : c = -1 := by omega
      have hd : d = -1 := by omega
      subst hc hd
      have hval2 : (⟨x₀, -y₀, 0⟩ : TzanakisCubicInt) = ⟨2, -1, 0⟩ := by
        rw [← hX₁_sq]; dsimp [X₁]; ext <;> decide
      exact Or.inr ⟨congrArg TzanakisCubic.a₀ hval2,
        by have := congrArg TzanakisCubic.a₁ hval2; simp at this; omega⟩
    · have hYZ_prod : (tauUnit (tauUnit X₁) * X₁⁻¹).val * (tauUnit X₁ * X₁⁻¹).val =
          (t1Unit⁻¹ * t2Unit⁻¹ ^ 2 : TzanakisCubicIntˣ).val := by
        have hval : ((-1 : ℤ) • (⟨1, 1⟩ *
            (f1Unit ^ (-1 : ℤ) * f2Unit ^ (1 : ℤ) : RelQuadRingˣ).val) : RelQuadRing) =
            ⟨⟨1, 1, -1⟩, ⟨-2, -1, 1⟩⟩ := by
          ext <;> decide
        rw [hval] at hrep
        have hre : (tauUnit (tauUnit X₁) * X₁⁻¹).val = ⟨1, 1, -1⟩ :=
          congrArg QuadraticAlgebra.re hrep
        have him : (tauUnit X₁ * X₁⁻¹).val = ⟨-2, -1, 1⟩ :=
          congrArg QuadraticAlgebra.im hrep
        rw [hre, him]; ext <;> decide
      have hprod_unit : X₁⁻¹ ^ 3 = t1Unit⁻¹ * t2Unit⁻¹ ^ 2 := by
        rw [← hYZ_mul]; exact Units.ext (by rw [Units.val_mul]; exact hYZ_prod)
      rw [hXinv3] at hprod_unit
      have heq1 : t1Unit ^ (-3 * c + 1) * t2Unit ^ (-3 * d + 2) = 1 := by
        calc t1Unit ^ (-3 * c + 1) * t2Unit ^ (-3 * d + 2)
            = (t1Unit ^ (-3 * c) * t2Unit ^ (-3 * d)) * (t1Unit⁻¹ * t2Unit⁻¹ ^ 2)⁻¹ := by
              rw [zpow_add, zpow_add, zpow_one, zpow_two, mul_inv, inv_inv, ← inv_pow, inv_inv,
                sq]
              ac_rfl
          _ = (t1Unit⁻¹ * t2Unit⁻¹ ^ 2) * (t1Unit⁻¹ * t2Unit⁻¹ ^ 2)⁻¹ := by rw [hprod_unit]
          _ = 1 := mul_inv_cancel _
      obtain ⟨hc1, _⟩ := t_zpow_eq_one_iff.mp heq1
      omega
  rcases hx0y0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases horbit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma eisenstein_cube_eq (a b : ℤ) :
    (⟨a, b⟩ : QuadraticAlgebra ℤ (-1) 1) ^ 3 =
      ⟨a ^ 3 - 3 * a * b ^ 2 - b ^ 3, 3 * a * b * (a + b)⟩ := by
  simp only [pow_succ, pow_zero, one_mul]
  ext <;> simp <;> ring

/-- Complete classification of integer solutions to $u^2 + u + 1 = v^3$:
$(u, v) \in \{(-19, 7), (-1, 1), (0, 1), (18, 7)\}$. -/
theorem sq_add_self_add_one_eq_cube_iff {u v : ℤ} :
    u ^ 2 + u + 1 = v ^ 3 ↔
      (u = -19 ∧ v = 7) ∨ (u = -1 ∧ v = 1) ∨ (u = 0 ∧ v = 1) ∨ (u = 18 ∧ v = 7) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  have hu_ne1 : u % 3 ≠ 1 := by
    intro hu1
    have hmod9 : ((v : ZMod 9) ^ 3) = 3 := by
      set m := u / 3
      have h3 : u ^ 2 + u + 1 = 9 * (m ^ 2 + m) + 3 := by rw [show u = 3 * m + 1 by omega]; ring
      have h9 : ((u ^ 2 + u + 1 : ℤ) : ZMod 9) = ((v ^ 3 : ℤ) : ZMod 9) := congrArg Int.cast h
      rw [h3] at h9; push_cast at h9
      calc ((v : ZMod 9) ^ 3) = 9 * (((m : ZMod 9) ^ 2) + (m : ZMod 9)) + 3 := h9.symm
        _ = 3 := by
          have h9z : (9 : ZMod 9) = 0 := by decide
          rw [h9z, zero_mul, zero_add]
    have hno3 : ∀ z : ZMod 9, z ^ 3 ≠ 3 := by decide
    exact hno3 v hmod9
  have h3dvd : (3 : ℤ) ∣ u ^ 2 + u := by
    set m := u / 3
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 2) with h0 | h2
    · exact ⟨3 * m ^ 2 + m, by rw [show u = 3 * m by omega]; ring⟩
    · exact ⟨3 * m ^ 2 + 5 * m + 2, by rw [show u = 3 * m + 2 by omega]; ring⟩
  let q : ℤ := (u ^ 2 + u) / 3
  have hq : 3 * q = u ^ 2 + u := Int.mul_ediv_cancel' h3dvd
  let α : QuadraticAlgebra ℤ (-1) 1 := ⟨u, 1⟩
  have hprod : α * star α = (v : QuadraticAlgebra ℤ (-1) 1) ^ 3 := by
    have hvc : (v : QuadraticAlgebra ℤ (-1) 1) ^ 3 = ⟨v ^ 3, 0⟩ := by rw [← Int.cast_pow]; rfl
    rw [hvc]; ext <;> simp [α, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; linarith
  have hcop : IsCoprime α (star α) := by
    refine ⟨⟨q, 0⟩ * α + ⟨1 - 2 * q, 0⟩ * star α, ⟨q, 0⟩ * star α, ?_⟩
    ext <;> simp only [α, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> linarith
  have hsf : Squarefree (-3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.squarefree
  have : Fact (¬ IsSquare (-3 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (-1 : ℤ) 1)) :=
    ⟨fun ⟨r, hr⟩ ↦ by rw [QuadraticAlgebra.discr_def] at hr; nlinarith [mul_self_nonneg r]⟩
  have : IsPrincipalIdealRing (QuadraticAlgebra ℤ (-1) 1) :=
    (QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_eq_one hsf
      (by decide)).mp (QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
        (by decide) (by decide))
  obtain ⟨δ, uUnit, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hunorm : uUnit.val.norm = 1 := by
    have h1 := Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp uUnit.isUnit)
    have hnn : 0 ≤ uUnit.val.norm := by
      rw [QuadraticAlgebra.norm_def]
      nlinarith [sq_nonneg (2 * uUnit.val.re + uUnit.val.im), sq_nonneg uUnit.val.im]
    omega
  have hu_cases : uUnit.val = ⟨1, 0⟩ ∨ uUnit.val = ⟨-1, 0⟩ ∨ uUnit.val = ⟨0, 1⟩ ∨
      uUnit.val = ⟨0, -1⟩ ∨ uUnit.val = ⟨-1, 1⟩ ∨ uUnit.val = ⟨1, -1⟩ := by
    rw [QuadraticAlgebra.norm_def] at hunorm
    have h4 : (2 * uUnit.val.re + uUnit.val.im) ^ 2 + 3 * uUnit.val.im ^ 2 = 4 := by linarith
    have him1 : -1 ≤ uUnit.val.im := by
      nlinarith [sq_nonneg (2 * uUnit.val.re + uUnit.val.im), sq_nonneg uUnit.val.im]
    have him2 : uUnit.val.im ≤ 1 := by
      nlinarith [sq_nonneg (2 * uUnit.val.re + uUnit.val.im), sq_nonneg uUnit.val.im]
    interval_cases hm : uUnit.val.im
    · have hre : uUnit.val.re = 0 ∨ uUnit.val.re = 1 := by
        rcases sq_eq_one_iff.mp (by linarith : (2 * uUnit.val.re - 1) ^ 2 =
            1) with h' | h' <;> omega
      rcases hre with hr | hr
      · exact Or.inr (Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext hr hm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (QuadraticAlgebra.ext hr hm)))))
    · rcases sq_eq_one_iff.mp (by linarith : uUnit.val.re ^ 2 = 1) with hr | hr
      · exact Or.inl (QuadraticAlgebra.ext hr hm)
      · exact Or.inr (Or.inl (QuadraticAlgebra.ext hr hm))
    · have hre : uUnit.val.re = 0 ∨ uUnit.val.re = -1 := by
        rcases sq_eq_one_iff.mp (by linarith : (2 * uUnit.val.re + 1) ^ 2 =
            1) with h' | h' <;> omega
      rcases hre with hr | hr
      · exact Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext hr hm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext hr hm)))))
  have hε_cube : ∃ (ε : QuadraticAlgebra ℤ (-1) 1) (a b : ℤ),
      (ε = ⟨1, 0⟩ ∨ ε = ⟨0, 1⟩ ∨ ε = ⟨-1, 1⟩) ∧
        α = ε * (⟨a, b⟩ : QuadraticAlgebra ℤ (-1) 1) ^ 3 := by
    have hneg : (⟨-δ.re, -δ.im⟩ : QuadraticAlgebra ℤ (-1) 1) = -δ := rfl
    rcases hu_cases with h1 | h1 | h1 | h1 | h1 | h1
    · exact ⟨⟨1, 0⟩, δ.re, δ.im, Or.inl rfl, by rw [← hu, h1, mul_comm]⟩
    · refine ⟨⟨1, 0⟩, -δ.re, -δ.im, Or.inl rfl, ?_⟩
      have h1' : (⟨-1, 0⟩ : QuadraticAlgebra ℤ (-1) 1) = -⟨1, 0⟩ := rfl
      rw [hneg, ← hu, h1, h1']; ring
    · exact ⟨⟨0, 1⟩, δ.re, δ.im, Or.inr (Or.inl rfl), by rw [← hu, h1, mul_comm]⟩
    · refine ⟨⟨0, 1⟩, -δ.re, -δ.im, Or.inr (Or.inl rfl), ?_⟩
      have h1' : (⟨0, -1⟩ : QuadraticAlgebra ℤ (-1) 1) = -⟨0, 1⟩ := rfl
      rw [hneg, ← hu, h1, h1']; ring
    · exact ⟨⟨-1, 1⟩, δ.re, δ.im, Or.inr (Or.inr rfl), by rw [← hu, h1, mul_comm]⟩
    · refine ⟨⟨-1, 1⟩, -δ.re, -δ.im, Or.inr (Or.inr rfl), ?_⟩
      have h1' : (⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) 1) = -⟨-1, 1⟩ := rfl
      rw [hneg, ← hu, h1, h1']; ring
  obtain ⟨ε, a, b, hε, hα_eq⟩ := hε_cube
  have hv_one : ∀ w : ℤ, w ^ 3 = 1 → w = 1 := fun w hw ↦ by nlinarith [sq_nonneg (2 * w + 1)]
  have hv_seven : ∀ w : ℤ, w ^ 3 = 343 → w = 7 := fun w hw ↦ by
    have hfac : (w - 7) * (w ^ 2 + 7 * w + 49) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h7 | hquad
    · omega
    · nlinarith [sq_nonneg (2 * w + 7)]
  have hthue_val : ∀ p q : ℤ, p ^ 3 - 3 * p * q ^ 2 - q ^ 3 = 1 →
      3 * p * q * (p + q) = 0 ∨ 3 * p * q * (p + q) = 18 := by
    intro p q hpq
    rcases cube_sub_three_mul_mul_sq_sub_cube_eq_one_iff.mp hpq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rcases hε with rfl | rfl | rfl
  · have him := congrArg QuadraticAlgebra.im hα_eq
    rw [eisenstein_cube_eq] at him
    simp only [α, QuadraticAlgebra.im_mul] at him
    have him' : (1 : ℤ) = 3 * (a * b * (a + b)) := by linarith
    set k : ℤ := a * b * (a + b)
    change (1 : ℤ) = 3 * k at him'; omega
  · rw [eisenstein_cube_eq] at hα_eq
    have hre := congrArg QuadraticAlgebra.re hα_eq
    have him := congrArg QuadraticAlgebra.im hα_eq
    simp only [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
    have hthue : (-b) ^ 3 - 3 * (-b) * (-a) ^ 2 - (-a) ^ 3 = 1 := by linear_combination -him
    have hu_eq : u = 3 * (-b) * (-a) * (-b + -a) := by linear_combination hre
    rcases hthue_val (-b) (-a) hthue with hu0 | hu18
    · have hu' : u = 0 := by omega
      rw [hu'] at h; norm_num at h; exact Or.inr (Or.inr (Or.inl ⟨hu', hv_one v h.symm⟩))
    · have hu' : u = 18 := by omega
      rw [hu'] at h; norm_num at h; exact Or.inr (Or.inr (Or.inr ⟨hu', hv_seven v h.symm⟩))
  · rw [eisenstein_cube_eq] at hα_eq
    have hre := congrArg QuadraticAlgebra.re hα_eq
    have him := congrArg QuadraticAlgebra.im hα_eq
    simp only [α, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
    have hthue : a ^ 3 - 3 * a * b ^ 2 - b ^ 3 = 1 := by linear_combination -him
    have hu_eq : u = -1 - 3 * a * b * (a + b) := by linear_combination hre + him
    rcases hthue_val a b hthue with hu0 | hu18
    · have hu' : u = -1 := by omega
      rw [hu'] at h; norm_num at h; exact Or.inr (Or.inl ⟨hu', hv_one v h.symm⟩)
    · have hu' : u = -19 := by omega
      rw [hu'] at h; norm_num at h; exact Or.inl ⟨hu', hv_seven v h.symm⟩

/-- Complete classification of integer solutions to $u^2 - u + 1 = v^3$:
$(u, v) \in \{(-18, 7), (0, 1), (1, 1), (19, 7)\}$. -/
theorem sq_sub_self_add_one_eq_cube_iff {u v : ℤ} :
    u ^ 2 - u + 1 = v ^ 3 ↔
      (u = -18 ∧ v = 7) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 19 ∧ v = 7) := by
  have hsub : u ^ 2 - u + 1 = (-u) ^ 2 + (-u) + 1 := by ring
  rw [hsub, sq_add_self_add_one_eq_cube_iff]
  constructor <;>
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩) <;>
    first
    | exact Or.inr (Or.inr (Or.inr ⟨by omega, hv⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, hv⟩))
    | exact Or.inr (Or.inl ⟨by omega, hv⟩)
    | exact Or.inl ⟨by omega, hv⟩

/-- Complete classification of integer solutions to $x^2 + 3 = 4 y^3$:
$(x, y) \in \{(1, 1), (-1, 1), (37, 7), (-37, 7)\}$. -/
theorem sq_add_three_eq_four_mul_cube_iff {x y : ℤ} :
    x ^ 2 + 3 = 4 * y ^ 3 ↔
      (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = 1) ∨ (x = 37 ∧ y = 7) ∨ (x = -37 ∧ y = 7) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  have hx_odd : Odd x := by
    by_contra hnot
    rw [Int.not_odd_iff_even] at hnot
    rcases hnot with ⟨k, rfl⟩
    have h4 : 4 * k ^ 2 + 3 = 4 * y ^ 3 := by linear_combination h
    omega
  rcases hx_odd with ⟨u, rfl⟩
  have hu : u ^ 2 + u + 1 = y ^ 3 := by linarith
  rcases sq_add_self_add_one_eq_cube_iff.mp hu with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

end Int
