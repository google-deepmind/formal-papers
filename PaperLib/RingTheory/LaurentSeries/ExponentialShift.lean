/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import PaperLib.RingTheory.PowerSeries.BernoulliSecondDiff
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Coefficient Transposition and Exponential Euler Shifts on Formal Laurent-Power Series

Over a commutative ring `R` (and commutative `ℚ`-algebra `A`), this module develops:

1. The partial Euler logarithmic derivation `MvPowerSeries.mvEulerTheta R α` (`X_α ∂_α`) and
   single-coordinate rescaling endomorphism `MvPowerSeries.mvRescaleCoord α u` (`X_α ↦ u X_α`) on
   multivariate formal power series `MvPowerSeries σ R`.
2. Injective coefficient transposition ring homomorphisms
   `LaurentSeries.laurentPowerTranspose A : A⟦X⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X⟧` and
   `LaurentSeries.laurentMvPowerTranspose σ A : A⟦X_σ⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X_σ⟧`.
3. Unit-rescaling `LaurentSeries.rescaleUnit u` (`λ ↦ u λ`) on `LaurentSeries A`, natural-number
   units `LaurentSeries.natUnit A hn`, and the exponential Laurent series `LaurentSeries.expLaurent`
   (`e^(c λ) ∈ A⸨λ⸩`) with its relation to `PowerSeries.sinSqSeries` and
   `LaurentSeries.sinSqInvLaurent`.
4. Univariate and multivariate exponential Euler-derivative shift operators
   `LaurentSeries.laurentPowerShift A c` (`F(λ, X) ↦ F(λ, X e^(c λ))`) and
   `LaurentSeries.laurentMvPowerShift A α c` (`X_α ↦ X_α e^(c λ)`), together with exact symmetric
   second-difference expansion formulas.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MvPowerSeries.mvEulerTheta`: partial Euler derivation `X_α ∂_α` on `MvPowerSeries σ R`.
* `MvPowerSeries.mvRescaleCoord`: single-coordinate rescaling `X_α ↦ u X_α`.
* `LaurentSeries.laurentPowerTranspose`, `LaurentSeries.laurentMvPowerTranspose`:
  coefficient transposition ring homomorphisms.
* `LaurentSeries.rescaleUnit`, `LaurentSeries.natUnit`, `LaurentSeries.expLaurent`:
  unit rescaling on `LaurentSeries A`, positive integer units, and `e^(c λ)`.
* `LaurentSeries.laurentPowerShift`, `LaurentSeries.laurentMvPowerShift`:
  univariate and multivariate exponential shift operators.

## Main results

* `MvPowerSeries.coeff_mvEulerTheta`, `MvPowerSeries.coeff_pow_mvEulerTheta`,
  `MvPowerSeries.coeff_mvRescaleCoord`, `MvPowerSeries.mvRescaleCoord_eq_self_of_coeff_eq_zero`:
  coefficient formulas and invariance properties for `mvEulerTheta` and `mvRescaleCoord`.
* `LaurentSeries.laurentPowerTranspose_injective`, `LaurentSeries.laurentPowerTranspose_C`,
  `LaurentSeries.laurentMvPowerTranspose_injective`, `LaurentSeries.laurentMvPowerTranspose_C`:
  injectivity and constant-series compatibility of coefficient transposition.
* `LaurentSeries.expLaurent_add_neg_sub_two`, `LaurentSeries.expLaurent_nsmul_add_neg_sub_two`,
  `LaurentSeries.rescaleUnit_sinSqSeries_mul_sinSqInvLaurent`:
  unit-rescaling and exponential second-difference identities.
* `LaurentSeries.coeff_symmSecondDiff_laurentPowerShift`,
  `LaurentSeries.coeff_symmSecondDiff_laurentMvPowerShift`,
  `LaurentSeries.laurentMvPowerShift_eq_transpose_of_coeff_eq_zero`,
  `LaurentSeries.laurentPowerShift_symmSecondDiff_X_ne_zero`:
  symmetric second-difference Euler expansions and nontriviality witness.

## References

* N. Bourbaki, *Algebra II: Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin (1990),
  ISBN 3-540-19375-8.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge Studies in Advanced Mathematics
  62, Cambridge University Press (1999), doi:10.1017/cbo9780511609589, ISBN 978-0-521-56069-6.
* A. Milas, *Formal differential operators, vertex operator algebras and zeta-values, I*,
  J. Pure Appl. Algebra 183 (2003), no. 1–3, 129–190, doi:10.1016/s0022-4049(03)00035-5.
* A. Aparicio Monforte and M. Kauers, *Formal Laurent series in several variables*,
  Expo. Math. 31 (2013), no. 4, 350–367, doi:10.1016/j.exmath.2013.01.004.
* Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold*,
  arXiv:2011.12759 (2020) (source licensed under CC BY 4.0).

## Tags

laurent series, power series, euler operator, coefficient transposition, exponential shift
-/

public section

open scoped Nat PowerSeries

namespace MvPowerSeries

section PartialEulerThetaAndRescale

/-- The formal partial Euler logarithmic derivation `θ_α(f) = X_α ∂_α(f)` on multivariate formal
power series `MvPowerSeries σ R` over a commutative ring `R`. -/
noncomputable def mvEulerTheta {σ : Type*} (R : Type*) [CommRing R] (α : σ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.mulLeft R (X α : MvPowerSeries σ R) ∘ₗ (pderiv α (R := R)).toLinearMap

variable {σ R : Type*} [CommRing R]

/-- Definitional expansion of `MvPowerSeries.mvEulerTheta`. -/
theorem mvEulerTheta_def (α : σ) (f : MvPowerSeries σ R) :
    mvEulerTheta R α f = X α * pderiv α f := by
  rfl

/-- Coefficient formula for `mvEulerTheta`: `[X^d](θ_α f) = (d α) • [X^d] f`. -/
@[simp, grind =]
theorem coeff_mvEulerTheta (α : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (mvEulerTheta R α f) = d α • coeff d f := by
  classical
  rw [mvEulerTheta_def, coeff_mul]
  rcases eq_or_ne (d α) 0 with hd0 | hd0
  · rw [hd0, zero_smul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [coeff_X]
    split_ifs with h
    · exfalso
      have : ab.1 α + ab.2 α = 0 := by rw [← add_apply, hab, hd0]
      have : ab.1 α = 1 := by rw [h, Finsupp.single_eq_same]
      omega
    · rw [zero_mul]
  · have hle : Finsupp.single α 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd0)
    have hmem : (Finsupp.single α 1, d - Finsupp.single α 1) ∈
        Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)
    rw [Finset.sum_eq_single (Finsupp.single α 1, d - Finsupp.single α 1)]
    · have hd1 : ((d α - 1 : ℕ) : R) + 1 = (d α : R) := by
        rw [← Nat.cast_one (R := R), ← Nat.cast_add,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd0)]
      rw [coeff_X, ite_eq_left rfl, one_mul, coeff_pderiv, tsub_add_cancel_of_le hle,
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
        show ((d α - (1 : ℕ) : ℕ) : R) + 1 = (d α : R) from hd1, mul_comm, ← nsmul_eq_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [coeff_X, ite_eq_right]
      · rw [zero_mul]
      · rintro rfl
        exact hne (Prod.ext rfl (by rw [← hab, add_tsub_cancel_left]))
    · exact fun hnot ↦ absurd hmem hnot

/-- Iterating `mvEulerTheta` `k` times multiplies `[X^d] f` by `(d α) ^ k`. -/
@[simp, grind =]
theorem coeff_pow_mvEulerTheta (α : σ) (k : ℕ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d ((mvEulerTheta R α ^ k) f) = (d α ^ k) • coeff d f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coeff_mvEulerTheta, ih, ← mul_nsmul, ← pow_succ]

end PartialEulerThetaAndRescale

section CoordinateRescale

/-- Rescaling coordinate `X_α ↦ u • X_α` while keeping `X_β` (`β ≠ α`) fixed defines a ring
endomorphism of `MvPowerSeries σ R` over any commutative semiring `R`. -/
noncomputable def mvRescaleCoord {σ R : Type*} [CommSemiring R] (α : σ) (u : R) :
    MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun f d := u ^ (d α) * coeff d f
  map_one' := by
    classical
    refine MvPowerSeries.ext fun d ↦ ?_
    change u ^ (d α) * coeff d 1 = coeff d 1
    rw [coeff_one]
    split_ifs with h <;> simp [h]
  map_mul' f g := by
    classical
    refine MvPowerSeries.ext fun d ↦ ?_
    change u ^ (d α) * coeff d (f * g) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
        (u ^ (ab.1 α) * coeff ab.1 f) * (u ^ (ab.2 α) * coeff ab.2 g)
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hα : d α = ab.1 α + ab.2 α := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, add_apply]
    rw [hα, pow_add]
    ring
  map_zero' := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change u ^ (d α) * coeff d (0 : MvPowerSeries σ R) = coeff d (0 : MvPowerSeries σ R)
    simp
  map_add' f g := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change u ^ (d α) * coeff d (f + g) = u ^ (d α) * coeff d f + u ^ (d α) * coeff d g
    rw [map_add, mul_add]

/-- Coefficient formula for coordinate rescaling `X_α ↦ u X_α`. -/
@[simp, grind =]
theorem coeff_mvRescaleCoord {σ R : Type*} [CommSemiring R] (α : σ) (u : R) (d : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    coeff d (mvRescaleCoord α u f) = u ^ (d α) * coeff d f := by
  rfl

/-- Rescaling coordinate `α` by `1` is the identity endomorphism. -/
@[simp]
theorem mvRescaleCoord_one {σ R : Type*} [CommSemiring R] (α : σ) :
    mvRescaleCoord α (1 : R) = RingHom.id (MvPowerSeries σ R) :=
  RingHom.ext fun _ ↦ MvPowerSeries.ext fun _ ↦ by simp

/-- Rescaling coordinate `α` composes multiplicatively. -/
theorem mvRescaleCoord_comp {σ R : Type*} [CommSemiring R] (α : σ) (u v : R) :
    (mvRescaleCoord α u).comp (mvRescaleCoord α v) = mvRescaleCoord α (u * v) :=
  RingHom.ext fun _ ↦ MvPowerSeries.ext fun _ ↦ by simp [mul_pow, mul_assoc]

/-- Action of `mvRescaleCoord α u` on `X α`. -/
@[simp]
theorem mvRescaleCoord_X_self {σ R : Type*} [CommSemiring R] (α : σ) (u : R) :
    mvRescaleCoord α u (X α) = C u * X α := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_mvRescaleCoord, coeff_X, coeff_C_mul, coeff_X]
  split_ifs with h <;> simp [h]

/-- Action of `mvRescaleCoord α u` on `X β` for `β ≠ α`. -/
@[simp]
theorem mvRescaleCoord_X_of_ne {σ R : Type*} [CommSemiring R] {α β : σ} (h : β ≠ α) (u : R) :
    mvRescaleCoord α u (X β) = X β := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_mvRescaleCoord, coeff_X]
  split_ifs with hd <;> simp [hd, h.symm]

/-- Any multivariate power series independent of `X α` is fixed pointwise by
`mvRescaleCoord α u`. -/
theorem mvRescaleCoord_eq_self_of_coeff_eq_zero {σ R : Type*} [CommSemiring R] (α : σ) (u : R)
    {f : MvPowerSeries σ R} (hf : ∀ d : σ →₀ ℕ, d α ≠ 0 → coeff d f = 0) :
    mvRescaleCoord α u f = f := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_mvRescaleCoord]
  by_cases hd : d α = 0
  · rw [hd, pow_zero, one_mul]
  · rw [hf d hd, mul_zero]

end CoordinateRescale

end MvPowerSeries

namespace LaurentSeries

section TransposeAndShift

section TransposeHelpers

variable {A : Type*} [CommRing A]

private lemma coeff_ofPowerSeries_of_lt_zero (f : A⟦X⟧) {k : ℤ} (hk : k < 0) :
    (HahnSeries.ofPowerSeries ℤ A f).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range
    (by rintro ⟨j, hj⟩; rw [Nat.castOrderEmbedding_apply] at hj; omega)

private lemma bddBelow_support_comp {B : Type*} [Zero B] (F : LaurentSeries B)
    (fn : ℤ → B → A) (hfn : ∀ r, fn r 0 = 0) :
    BddBelow (Function.support fun r : ℤ ↦ fn r (F.coeff r)) :=
  ⟨F.order, fun r hr ↦ by
    by_contra! hlt
    exact hr (by simp [HahnSeries.coeff_eq_zero_of_lt_order hlt, hfn])⟩

private lemma support_ofSuppBddBelow_coeff_subset {B : Type*} [Zero B] (F : LaurentSeries B)
    (fn : ℤ → B → A) (hfn : ∀ r, fn r 0 = 0)
    (hb : BddBelow (Function.support fun r : ℤ ↦ fn r (F.coeff r))) :
    (HahnSeries.ofSuppBddBelow (fun r : ℤ ↦ fn r (F.coeff r)) hb).support ⊆ F.support :=
  fun r hr ↦ by
    have hne : fn r (F.coeff r) ≠ 0 := by
      simpa only [HahnSeries.mem_support, HahnSeries.coeff_ofSuppBddBelow] using hr
    exact (HahnSeries.mem_support F r).mpr fun h0 ↦ hne (by simp [h0, hfn])

private lemma sum_antidiagonal_subset_eq {R₁ : Type*} [CommSemiring R₁]
    {x y : LaurentSeries R₁} {s₁ s₂ : Set ℤ} (hs₁ : s₁.IsPWO) (hs₂ : s₂.IsPWO)
    (hx : x.support ⊆ s₁) (hy : y.support ⊆ s₂) (r : ℤ) :
    (x * y).coeff r = ∑ pq ∈ Finset.antidiagonal hs₁ hs₂ r, x.coeff pq.1 * y.coeff pq.2 := by
  classical
  rw [HahnSeries.coeff_mul]
  have hsub : Finset.antidiagonal x.isPWO_support y.isPWO_support r ⊆
      Finset.antidiagonal hs₁ hs₂ r := fun pq hpq ↦ by
    rw [Finset.mem_antidiagonal] at hpq ⊢
    exact ⟨hx hpq.1, hy hpq.2.1, hpq.2.2⟩
  refine Finset.sum_subset hsub fun pq hpq hnot ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq hnot
  by_cases hx1 : pq.1 ∈ x.support
  · have hy2 : pq.2 ∉ y.support := fun hmem ↦ hnot ⟨hx1, hmem, hpq.2.2⟩
    have hcy : y.coeff pq.2 = 0 := by simpa [HahnSeries.mem_support] using hy2
    rw [hcy, mul_zero]
  · have hcx : x.coeff pq.1 = 0 := by simpa [HahnSeries.mem_support] using hx1
    rw [hcx, zero_mul]

end TransposeHelpers

/-- Coefficient transposition `A⟦X⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X⟧`, rewriting a Laurent series in `λ` with
power-series coefficients in `X` as a power series in `X` with Laurent-series coefficients in
`λ`. -/
noncomputable def laurentPowerTranspose (A : Type*) [CommRing A] :
    LaurentSeries (A⟦X⟧) →+* (LaurentSeries A)⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦
    HahnSeries.ofSuppBddBelow (fun r : ℤ ↦ PowerSeries.coeff n (F.coeff r))
      (bddBelow_support_comp F (fun _ ↦ PowerSeries.coeff n) (fun _ ↦ map_zero _))
  map_one' := by
    ext n r
    simp only [PowerSeries.coeff_mk, HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_one,
      PowerSeries.coeff_one]
    split_ifs <;> simp_all
  map_mul' F G := by
    ext n r
    have hcoeff : ∀ (H : LaurentSeries (A⟦X⟧)) (k : ℕ),
        BddBelow (Function.support fun s : ℤ ↦ PowerSeries.coeff k (H.coeff s)) :=
      fun H k ↦ bddBelow_support_comp H (fun _ ↦ PowerSeries.coeff k) (fun _ ↦ map_zero _)
    let xF : ℕ → LaurentSeries A := fun k ↦
      HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ PowerSeries.coeff k (F.coeff s)) (hcoeff F k)
    let xG : ℕ → LaurentSeries A := fun k ↦
      HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ PowerSeries.coeff k (G.coeff s)) (hcoeff G k)
    rw [PowerSeries.coeff_mk]
    change PowerSeries.coeff n ((F * G).coeff r) =
      (PowerSeries.coeff n (PowerSeries.mk xF * PowerSeries.mk xG)).coeff r
    rw [HahnSeries.coeff_mul, map_sum, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    simp_rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    exact (sum_antidiagonal_subset_eq F.isPWO_support G.isPWO_support
      (support_ofSuppBddBelow_coeff_subset F _ (fun _ ↦ map_zero _) (hcoeff F a))
      (support_ofSuppBddBelow_coeff_subset G _ (fun _ ↦ map_zero _) (hcoeff G b)) r).symm
  map_zero' := by ext n r; rfl
  map_add' F G := by ext n r; rfl

section UnivariateTransposeProps

variable {A : Type*} [CommRing A]

/-- Coefficient formula for `laurentPowerTranspose`: extracting `[λ^r] ([X^n] F^T)` equals
`[X^n] ([λ^r] F)`. -/
@[simp, grind =]
theorem coeff_coeff_laurentPowerTranspose (F : LaurentSeries (A⟦X⟧)) (n : ℕ) (r : ℤ) :
    (PowerSeries.coeff n (laurentPowerTranspose A F)).coeff r =
      PowerSeries.coeff n (F.coeff r) := by
  dsimp [laurentPowerTranspose]
  rw [PowerSeries.coeff_mk]
  rfl

/-- Coefficient transposition `laurentPowerTranspose A` is injective. -/
theorem laurentPowerTranspose_injective :
    Function.Injective (laurentPowerTranspose A) := fun F G h ↦ by
  ext r n
  have := congrArg (fun p : (LaurentSeries A)⟦X⟧ ↦ (PowerSeries.coeff n p).coeff r) h
  simpa using this

/-- Transposing a `λ`-constant power series `HahnSeries.C f` maps coefficients via
`HahnSeries.C`. -/
theorem laurentPowerTranspose_C (f : A⟦X⟧) :
    laurentPowerTranspose A (HahnSeries.C f) = PowerSeries.map HahnSeries.C f := by
  ext n r
  rw [coeff_coeff_laurentPowerTranspose, PowerSeries.coeff_map, HahnSeries.C_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

end UnivariateTransposeProps

/-- Multivariate coefficient transposition `A⟦X_σ⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X_σ⟧`. -/
noncomputable def laurentMvPowerTranspose (σ A : Type*) [CommRing A] :
    LaurentSeries (MvPowerSeries σ A) →+* MvPowerSeries σ (LaurentSeries A) where
  toFun F d := HahnSeries.ofSuppBddBelow (fun r : ℤ ↦ MvPowerSeries.coeff d (F.coeff r))
    (bddBelow_support_comp F (fun _ ↦ MvPowerSeries.coeff d) (fun _ ↦ map_zero _))
  map_one' := by
    classical
    refine MvPowerSeries.ext fun d ↦ HahnSeries.ext (funext fun r ↦ ?_)
    change MvPowerSeries.coeff d ((1 : LaurentSeries (MvPowerSeries σ A)).coeff r) =
      (MvPowerSeries.coeff d (1 : MvPowerSeries σ (LaurentSeries A))).coeff r
    rw [HahnSeries.coeff_one, MvPowerSeries.coeff_one]
    split_ifs with hr hd hd <;> simp [hr, hd, MvPowerSeries.coeff_one]
  map_mul' F G := by
    classical
    refine MvPowerSeries.ext fun d ↦ HahnSeries.ext (funext fun r ↦ ?_)
    have hcoeff : ∀ (H : LaurentSeries (MvPowerSeries σ A)) (e : σ →₀ ℕ),
        BddBelow (Function.support fun s : ℤ ↦ MvPowerSeries.coeff e (H.coeff s)) :=
      fun H e ↦ bddBelow_support_comp H (fun _ ↦ MvPowerSeries.coeff e) (fun _ ↦ map_zero _)
    let xF : MvPowerSeries σ (LaurentSeries A) := fun e ↦
      HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ MvPowerSeries.coeff e (F.coeff s)) (hcoeff F e)
    let xG : MvPowerSeries σ (LaurentSeries A) := fun e ↦
      HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ MvPowerSeries.coeff e (G.coeff s)) (hcoeff G e)
    change MvPowerSeries.coeff d ((F * G).coeff r) = (MvPowerSeries.coeff d (xF * xG)).coeff r
    rw [HahnSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul, HahnSeries.coeff_sum]
    simp_rw [MvPowerSeries.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    exact (sum_antidiagonal_subset_eq F.isPWO_support G.isPWO_support
      (support_ofSuppBddBelow_coeff_subset F _ (fun _ ↦ map_zero _) (hcoeff F a))
      (support_ofSuppBddBelow_coeff_subset G _ (fun _ ↦ map_zero _) (hcoeff G b)) r).symm
  map_zero' := by refine MvPowerSeries.ext fun d ↦ HahnSeries.ext (funext fun r ↦ ?_); rfl
  map_add' F G := by refine MvPowerSeries.ext fun d ↦ HahnSeries.ext (funext fun r ↦ ?_); rfl

section MvTransposeAndRescale

variable {A : Type*} [CommRing A]

/-- Coefficient formula for `laurentMvPowerTranspose`: `[λ^r] ([X^d] F^T) = [X^d] ([λ^r] F)`. -/
@[simp, grind =]
theorem coeff_coeff_laurentMvPowerTranspose {σ : Type*}
    (F : LaurentSeries (MvPowerSeries σ A)) (d : σ →₀ ℕ) (r : ℤ) :
    (MvPowerSeries.coeff d (laurentMvPowerTranspose σ A F)).coeff r =
      MvPowerSeries.coeff d (F.coeff r) := by
  rfl

/-- Multivariate coefficient transposition `laurentMvPowerTranspose σ A` is injective. -/
theorem laurentMvPowerTranspose_injective {σ : Type*} :
    Function.Injective (laurentMvPowerTranspose σ A) := fun F G h ↦ by
  ext r d
  have := congrArg (fun p : MvPowerSeries σ (LaurentSeries A) ↦
    (MvPowerSeries.coeff d p).coeff r) h
  simpa using this

/-- Transposing a `λ`-constant multivariate power series maps coefficients via `HahnSeries.C`. -/
theorem laurentMvPowerTranspose_C {σ : Type*} (f : MvPowerSeries σ A) :
    laurentMvPowerTranspose σ A (HahnSeries.C f) = MvPowerSeries.map HahnSeries.C f := by
  refine MvPowerSeries.ext fun d ↦ HahnSeries.ext (funext fun r ↦ ?_)
  rw [coeff_coeff_laurentMvPowerTranspose, MvPowerSeries.coeff_map, HahnSeries.C_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Scaling the formal Laurent parameter `λ ↦ u λ` by a unit `u : Aˣ` as a ring endomorphism of
`LaurentSeries A`. -/
noncomputable def rescaleUnit (u : Aˣ) : LaurentSeries A →+* LaurentSeries A where
  toFun f := HahnSeries.ofSuppBddBelow (fun r : ℤ ↦ ((u ^ r : Aˣ) : A) * f.coeff r)
    (bddBelow_support_comp f (fun r a ↦ ((u ^ r : Aˣ) : A) * a) (fun _ ↦ mul_zero _))
  map_one' := by
    ext r
    simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_mul' f g := by
    ext r
    have hbd : ∀ h : LaurentSeries A,
        BddBelow (Function.support fun s : ℤ ↦ ((u ^ s : Aˣ) : A) * h.coeff s) :=
      fun h ↦ bddBelow_support_comp h (fun s a ↦ ((u ^ s : Aˣ) : A) * a) (fun _ ↦ mul_zero _)
    let x := HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ ((u ^ s : Aˣ) : A) * f.coeff s) (hbd f)
    let y := HahnSeries.ofSuppBddBelow (fun s : ℤ ↦ ((u ^ s : Aˣ) : A) * g.coeff s) (hbd g)
    have hsum := sum_antidiagonal_subset_eq f.isPWO_support g.isPWO_support
      (support_ofSuppBddBelow_coeff_subset f _ (fun _ ↦ mul_zero _) (hbd f))
      (support_ofSuppBddBelow_coeff_subset g _ (fun _ ↦ mul_zero _) (hbd g)) r
    change ((u ^ r : Aˣ) : A) * (f * g).coeff r = (x * y).coeff r
    rw [hsum, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    change ((u ^ r : Aˣ) : A) * (f.coeff pq.1 * g.coeff pq.2) =
      (((u ^ pq.1 : Aˣ) : A) * f.coeff pq.1) * (((u ^ pq.2 : Aˣ) : A) * g.coeff pq.2)
    rw [← hpq.2.2, zpow_add, Units.val_mul]
    ring
  map_zero' := by
    ext r; change ((u ^ r : Aˣ) : A) * (0 : LaurentSeries A).coeff r = (0 : LaurentSeries A).coeff r
    simp
  map_add' f g := by
    ext r; change ((u ^ r : Aˣ) : A) * (f + g).coeff r =
      ((u ^ r : Aˣ) : A) * f.coeff r + ((u ^ r : Aˣ) : A) * g.coeff r
    simp [mul_add]

/-- Coefficient formula for unit rescaling: `[λ^r] (rescaleUnit u f) = u^r [λ^r] f`. -/
@[simp, grind =]
theorem coeff_rescaleUnit (u : Aˣ) (f : LaurentSeries A) (r : ℤ) :
    (rescaleUnit u f).coeff r = ((u ^ r : Aˣ) : A) * f.coeff r := by
  rfl

/-- Unit-rescaling a power series embedded in `LaurentSeries A` agrees with
`PowerSeries.rescale`. -/
theorem rescaleUnit_ofPowerSeries (u : Aˣ) (f : A⟦X⟧) :
    rescaleUnit u (HahnSeries.ofPowerSeries ℤ A f) =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.rescale (u : A) f) := by
  ext r
  rw [coeff_rescaleUnit]
  by_cases h0 : (0 : ℤ) ≤ r
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale]
  · rw [coeff_ofPowerSeries_of_lt_zero f (not_le.mp h0),
      coeff_ofPowerSeries_of_lt_zero (PowerSeries.rescale (u : A) f) (not_le.mp h0), mul_zero]

end MvTransposeAndRescale

section ExpAndShift

/-- Positive natural numbers embed as units in any `ℚ`-algebra `A`. -/
noncomputable def natUnit (A : Type*) [CommRing A] [Algebra ℚ A] {n : ℕ} (hn : 0 < n) : Aˣ :=
  Units.map (algebraMap ℚ A : ℚ →* A) (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn.ne'))

section NatUnitProps

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Coercion of `natUnit A hn` back to `A` is `(n : A)`. -/
@[simp, grind =]
theorem coe_natUnit {n : ℕ} (hn : 0 < n) :
    ((natUnit A hn : Aˣ) : A) = (n : A) := by
  simp [natUnit]

/-- Unit-rescaling `natUnit A hn` on `ofPowerSeries ℤ A f` equals
`ofPowerSeries ℤ A (rescale n f)`. -/
theorem rescaleUnit_ofPowerSeries_natUnit {n : ℕ} (hn : 0 < n) (f : A⟦X⟧) :
    rescaleUnit (natUnit A hn) (HahnSeries.ofPowerSeries ℤ A f) =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.rescale (n : A) f) := by
  rw [rescaleUnit_ofPowerSeries, coe_natUnit]

/-- Rescaled trigonometric Laurent reciprocal identity
`(2 sin(n λ / 2))^2 · ℐ_sin(n λ) = 1` for every `n > 0`. -/
theorem rescaleUnit_sinSqSeries_mul_sinSqInvLaurent {n : ℕ} (hn : 0 < n) :
    rescaleUnit (natUnit A hn) (HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A)) *
      rescaleUnit (natUnit A hn) (sinSqInvLaurent A) = 1 := by
  rw [← map_mul, sinSqSeries_mul_sinSqInvLaurent, map_one]

end NatUnitProps

/-- Exponential Laurent series `e^(c λ) ∈ A⸨λ⸩`. -/
noncomputable def expLaurent (A : Type*) [CommRing A] [Algebra ℚ A] (c : A) : LaurentSeries A :=
  HahnSeries.ofPowerSeries ℤ A (PowerSeries.rescale c (PowerSeries.exp A))

section ExpLaurentProps

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Definitional expansion of `LaurentSeries.expLaurent`. -/
theorem expLaurent_def (c : A) :
    expLaurent A c = HahnSeries.ofPowerSeries ℤ A (PowerSeries.rescale c (PowerSeries.exp A)) := by
  rfl

/-- Coefficient formula for `expLaurent`: `c^m / m!` for `m ≥ 0` and `0` for `m < 0`. -/
@[simp, grind =]
theorem coeff_expLaurent (c : A) (r : ℤ) :
    (expLaurent A c).coeff r =
      if 0 ≤ r then algebraMap ℚ A ((r.toNat ! : ℚ)⁻¹) * c ^ r.toNat else 0 := by
  rw [expLaurent_def]
  by_cases h0 : (0 : ℤ) ≤ r
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      one_div]
    ring
  · rw [ite_eq_right h0]
    exact coeff_ofPowerSeries_of_lt_zero _ (not_le.mp h0)

/-- `expLaurent A 0 = 1`. -/
@[simp]
theorem expLaurent_zero : expLaurent A 0 = 1 := by
  simp [expLaurent_def]

/-- Multiplicative homomorphism `expLaurent A (c₁ + c₂) = expLaurent A c₁ * expLaurent A c₂`. -/
theorem expLaurent_add (c₁ c₂ : A) :
    expLaurent A (c₁ + c₂) = expLaurent A c₁ * expLaurent A c₂ := by
  rw [expLaurent_def, expLaurent_def, expLaurent_def, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]

/-- Natural-number scalar multiple identity `expLaurent A (n • c) = expLaurent A c ^ n`. -/
theorem expLaurent_nsmul (c : A) (n : ℕ) :
    expLaurent A (n • c) = expLaurent A c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, expLaurent_add, pow_succ, ih]

/-- Relation `e^(i λ) - 2 + e^(-i λ) = -S_sq(λ)` in `A⸨λ⸩` when `i^2 = -1`. -/
theorem expLaurent_add_neg_sub_two {i : A} (hi : i ^ 2 = -1) :
    expLaurent A i - 2 + expLaurent A (-i) =
      -HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) := by
  rw [PowerSeries.sinSqSeries_eq_neg_exp_of_sq_eq_neg_one hi, map_neg, neg_neg,
    expLaurent_def, expLaurent_def, map_add, map_sub, map_ofNat]

/-- Rescaling the exponential second difference by `n ≥ 1`:
`e^(i n λ) - 2 + e^(-i n λ) = -rescaleUnit (natUnit A hn) S_sq(λ)`. -/
theorem expLaurent_nsmul_add_neg_sub_two {i : A} (hi : i ^ 2 = -1) {n : ℕ} (hn : 0 < n) :
    expLaurent A (n • i) - 2 + expLaurent A (n • (-i)) =
      -rescaleUnit (natUnit A hn) (HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A)) := by
  have hmap := congrArg (rescaleUnit (natUnit A hn)) (expLaurent_add_neg_sub_two (A := A) hi)
  have h1 : rescaleUnit (natUnit A hn) (expLaurent A i) = expLaurent A (n • i) := by
    rw [expLaurent_def, expLaurent_def, rescaleUnit_ofPowerSeries_natUnit,
      PowerSeries.rescale_rescale, mul_comm, nsmul_eq_mul]
  have h2 : rescaleUnit (natUnit A hn) (expLaurent A (-i)) = expLaurent A (n • (-i)) := by
    rw [expLaurent_def, expLaurent_def, rescaleUnit_ofPowerSeries_natUnit,
      PowerSeries.rescale_rescale, mul_comm, nsmul_eq_mul]
  rw [map_add, map_sub, map_ofNat, map_neg, h1, h2] at hmap
  exact hmap

end ExpLaurentProps

/-- Univariate exponential shift operator `F(λ, X) ↦ F(λ, X e^(c λ))` as a ring homomorphism
`A⟦X⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X⟧`. -/
noncomputable def laurentPowerShift (A : Type*) [CommRing A] [Algebra ℚ A] (c : A) :
    LaurentSeries (A⟦X⟧) →+* (LaurentSeries A)⟦X⟧ :=
  (PowerSeries.rescale (expLaurent A c)).comp (laurentPowerTranspose A)

section PowerShiftProps

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Definitional expansion of `LaurentSeries.laurentPowerShift`. -/
theorem laurentPowerShift_def (c : A) :
    laurentPowerShift A c =
      (PowerSeries.rescale (expLaurent A c)).comp (laurentPowerTranspose A) := by
  rfl

/-- Action of `laurentPowerShift c` on `[X^n]`. -/
@[simp, grind =]
theorem coeff_laurentPowerShift (c : A) (F : LaurentSeries (A⟦X⟧)) (n : ℕ) :
    PowerSeries.coeff n (laurentPowerShift A c F) =
      expLaurent A (n • c) * PowerSeries.coeff n (laurentPowerTranspose A F) := by
  rw [laurentPowerShift_def, RingHom.comp_apply, PowerSeries.coeff_rescale, expLaurent_nsmul]

/-- Expanding `[λ^m X^n](f(X e^(c λ))) = (c^m / m!) • [X^n](θ^m f)` for `f ∈ A⟦X⟧`. -/
theorem coeff_coeff_laurentPowerShift_of_nonneg (c : A) (f : A⟦X⟧) (n m : ℕ) :
    (PowerSeries.coeff n (laurentPowerShift A c (HahnSeries.C f))).coeff (m : ℤ) =
      algebraMap ℚ A ((m ! : ℚ)⁻¹) * c ^ m *
        PowerSeries.coeff n ((PowerSeries.eulerTheta A ^ m) f) := by
  have hy : PowerSeries.coeff n (laurentPowerTranspose A (HahnSeries.C f)) =
      HahnSeries.single 0 (PowerSeries.coeff n f) := by
    ext r
    rw [coeff_coeff_laurentPowerTranspose, HahnSeries.C_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [coeff_laurentPowerShift, hy, HahnSeries.coeff_mul_single_zero, coeff_expLaurent,
    ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast, nsmul_eq_mul, mul_pow,
    PowerSeries.coeff_pow_eulerTheta, nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma coeff_symmSecondDiff_laurent_mul (c : A) (k : ℕ) (y : LaurentSeries A) (r₀ r : ℤ)
    (hy : ∀ t < r₀, y.coeff t = 0) :
    ((expLaurent A (k • c) - 2 + expLaurent A (-(k • c))) * y).coeff r =
      2 * ∑ m ∈ Finset.Icc 1 ((r - r₀).toNat / 2),
        algebraMap ℚ A (((2 * m)! : ℚ)⁻¹) * c ^ (2 * m) *
          ((k : A) ^ (2 * m) * y.coeff (r - 2 * (m : ℤ))) := by
  let g := expLaurent A (k • c) - 2 + expLaurent A (-(k • c))
  -- Step 1: Evaluate the coefficients of `g = e^(k c λ) - 2 + e^(-k c λ)`.
  have hg_coeff : ∀ s : ℤ, g.coeff s =
      if 0 < s ∧ Even s.toNat then
        2 * algebraMap ℚ A ((s.toNat ! : ℚ)⁻¹) * (k : A) ^ s.toNat * c ^ s.toNat
      else 0 := fun s ↦ by
    change (expLaurent A (k • c) - HahnSeries.C 2 + expLaurent A (-(k • c))).coeff s = _
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.C_apply,
      HahnSeries.coeff_single, coeff_expLaurent]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [↓reduceIte, le_refl, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        map_one, pow_zero, mul_one, lt_self_iff_false, false_and]
      norm_num
    · rw [ite_eq_right hs0, sub_zero]
      by_cases hpos : (0 : ℤ) < s
      · rw [ite_eq_left hpos.le, ite_eq_left hpos.le, neg_eq_neg_one_mul (k • c), mul_pow,
          nsmul_eq_mul, mul_pow]
        rcases Nat.even_or_odd s.toNat with heven | hodd
        · rw [heven.neg_one_pow, one_mul, ite_eq_left ⟨hpos, heven⟩]
          ring
        · rw [hodd.neg_one_pow, ite_eq_right (fun ⟨_, hev⟩ ↦ (Nat.not_even_iff_odd.mpr hodd) hev)]
          ring
      · have hle : ¬ (0 : ℤ) ≤ s := by omega
        rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right (fun ⟨hlt, _⟩ ↦ hpos hlt), add_zero]
  -- Step 2: Re-index the Cauchy product antidiagonal onto even positive shifts `m`.
  rw [HahnSeries.coeff_mul]
  let S := Finset.antidiagonal g.isPWO_support y.isPWO_support r
  let T := Finset.image (fun m : ℕ ↦ (2 * (m : ℤ), r - 2 * (m : ℤ)))
    (Finset.Icc 1 ((r - r₀).toNat / 2))
  have hinj : ∀ m₁ m₂ : ℕ, (2 * (m₁ : ℤ), r - 2 * (m₁ : ℤ)) =
      (2 * (m₂ : ℤ), r - 2 * (m₂ : ℤ)) → m₁ = m₂ := fun m₁ m₂ h ↦ by
    have := congrArg Prod.fst h
    omega
  have hdiff : ∀ pq ∈ S ∪ T, pq ∉ S → g.coeff pq.1 * y.coeff pq.2 = 0 := by
    intro ⟨s, t⟩ hst hnot
    rcases Finset.mem_image.mp ((Finset.mem_union.mp hst).resolve_left hnot) with ⟨m, _, hpair⟩
    have h1 : s = 2 * (m : ℤ) := (congrArg Prod.fst hpair).symm
    have h2 : t = r - 2 * (m : ℤ) := (congrArg Prod.snd hpair).symm
    rw [Finset.mem_antidiagonal] at hnot
    by_cases hgs : s ∈ g.support
    · by_cases hyt : t ∈ y.support
      · exact absurd ⟨hgs, hyt, by omega⟩ hnot
      · have hcy : y.coeff t = 0 := by simpa [HahnSeries.mem_support] using hyt
        rw [hcy, mul_zero]
    · have hcg : g.coeff s = 0 := by simpa [HahnSeries.mem_support] using hgs
      rw [hcg, zero_mul]
  have hdiff2 : ∀ pq ∈ S ∪ T, pq ∉ T → g.coeff pq.1 * y.coeff pq.2 = 0 := by
    intro ⟨s, t⟩ hst hnot
    have hstS : (s, t) ∈ S := (Finset.mem_union.mp hst).resolve_right hnot
    rw [Finset.mem_antidiagonal] at hstS
    by_cases hgs : g.coeff s = 0
    · rw [hgs, zero_mul]
    · have hs_pos : 0 < s := by
        by_contra hs0
        exact hgs (by rw [hg_coeff, ite_eq_right (fun ⟨h, _⟩ ↦ hs0 h)])
      have hs_even : Even s.toNat := by
        by_contra hsodd
        exact hgs (by rw [hg_coeff, ite_eq_right (fun ⟨_, h⟩ ↦ hsodd h)])
      have hyt : y.coeff t ≠ 0 := (HahnSeries.mem_support y t).mp hstS.2.1
      have ht_ge : r₀ ≤ t := by
        by_contra hlt
        exact hyt (hy t (not_le.mp hlt))
      obtain ⟨m, hm⟩ := hs_even
      have hm1 : 1 ≤ m := by omega
      have hm_le : m ≤ (r - r₀).toNat / 2 := by omega
      exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩,
        Prod.ext (by omega) (by omega)⟩) hnot
  -- Step 3: Collapse the sum over `T` and simplify each term.
  have hsum : (∑ pq ∈ S, g.coeff pq.1 * y.coeff pq.2) =
      ∑ m ∈ Finset.Icc 1 ((r - r₀).toNat / 2),
        g.coeff (2 * (m : ℤ)) * y.coeff (r - 2 * (m : ℤ)) :=
    calc
      ∑ pq ∈ S, g.coeff pq.1 * y.coeff pq.2
          = ∑ pq ∈ S ∪ T, g.coeff pq.1 * y.coeff pq.2 :=
            Finset.sum_subset Finset.subset_union_left hdiff
      _ = ∑ pq ∈ T, g.coeff pq.1 * y.coeff pq.2 :=
            (Finset.sum_subset Finset.subset_union_right hdiff2).symm
      _ = ∑ m ∈ Finset.Icc 1 ((r - r₀).toNat / 2),
            g.coeff (2 * (m : ℤ)) * y.coeff (r - 2 * (m : ℤ)) :=
            Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj m₁ m₂ h)
  change (∑ pq ∈ S, g.coeff pq.1 * y.coeff pq.2) = _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hs0 : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hto : (2 * (m : ℤ)).toNat = 2 * m := by omega
  rw [hg_coeff, ite_eq_left ⟨hs0, hto ▸ ⟨m, by ring⟩⟩, hto]
  ring

/-- Symmetric second-difference formula on `LaurentSeries (A⟦X⟧)` with lower support bound `r₀`:
`[λ^r X^n](F(λ, X e^(c λ)) - 2 F(λ, X) + F(λ, X e^(-c λ))) =
  2 ∑_{1 ≤ m, r₀ ≤ r - 2m} (c^(2m) / (2m)!) [X^n](θ_X^(2m) F_{r - 2m})`. -/
theorem coeff_symmSecondDiff_laurentPowerShift (c : A) (F : LaurentSeries (A⟦X⟧)) (r₀ r : ℤ)
    (hF : ∀ k < r₀, F.coeff k = 0) (n : ℕ) :
    (PowerSeries.coeff n (laurentPowerShift A c F - 2 * laurentPowerShift A 0 F +
        laurentPowerShift A (-c) F)).coeff r =
      2 * ∑ m ∈ Finset.Icc 1 ((r - r₀).toNat / 2),
        algebraMap ℚ A (((2 * m)! : ℚ)⁻¹) * c ^ (2 * m) *
          PowerSeries.coeff n
            ((PowerSeries.eulerTheta A ^ (2 * m)) (F.coeff (r - 2 * (m : ℤ)))) := by
  have hshift :
      PowerSeries.coeff n (laurentPowerShift A c F - 2 * laurentPowerShift A 0 F +
        laurentPowerShift A (-c) F) =
      (expLaurent A (n • c) - 2 + expLaurent A (-(n • c))) *
        PowerSeries.coeff n (laurentPowerTranspose A F) := by
    rw [map_add, map_sub,
      show (2 : (LaurentSeries A)⟦X⟧) * laurentPowerShift A 0 F =
        PowerSeries.C (2 : LaurentSeries A) * laurentPowerShift A 0 F from rfl,
      PowerSeries.coeff_C_mul, coeff_laurentPowerShift, coeff_laurentPowerShift,
      coeff_laurentPowerShift, nsmul_zero, expLaurent_zero, one_mul, smul_neg]
    ring
  have hy : ∀ t < r₀, (PowerSeries.coeff n (laurentPowerTranspose A F)).coeff t = 0 := by
    intro t ht
    rw [coeff_coeff_laurentPowerTranspose, hF t ht, map_zero]
  rw [hshift, coeff_symmSecondDiff_laurent_mul c n _ r₀ r hy]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [coeff_coeff_laurentPowerTranspose, PowerSeries.coeff_pow_eulerTheta, nsmul_eq_mul,
    Nat.cast_pow]

end PowerShiftProps

/-- Multivariate exponential shift operator `F(λ, X_σ) ↦ F(λ, X_σ | X_α ↦ X_α e^(c λ))` as a
ring homomorphism `A⟦X_σ⟧⸨λ⸩ →+* (A⸨λ⸩)⟦X_σ⟧`. -/
noncomputable def laurentMvPowerShift {σ : Type*} (A : Type*) [CommRing A] [Algebra ℚ A]
    (α : σ) (c : A) :
    LaurentSeries (MvPowerSeries σ A) →+* MvPowerSeries σ (LaurentSeries A) :=
  (MvPowerSeries.mvRescaleCoord α (expLaurent A c)).comp (laurentMvPowerTranspose σ A)

section MvPowerShiftProps

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Definitional expansion of `LaurentSeries.laurentMvPowerShift`. -/
theorem laurentMvPowerShift_def {σ : Type*} (α : σ) (c : A) :
    laurentMvPowerShift A α c =
      (MvPowerSeries.mvRescaleCoord α (expLaurent A c)).comp (laurentMvPowerTranspose σ A) := by
  rfl

/-- Action of `laurentMvPowerShift α c` on multi-index coefficients `[X^d]`. -/
@[simp, grind =]
theorem coeff_laurentMvPowerShift {σ : Type*} (α : σ) (c : A)
    (F : LaurentSeries (MvPowerSeries σ A)) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (laurentMvPowerShift A α c F) =
      expLaurent A (d α • c) * MvPowerSeries.coeff d (laurentMvPowerTranspose σ A F) := by
  rw [laurentMvPowerShift_def, RingHom.comp_apply, MvPowerSeries.coeff_mvRescaleCoord,
    expLaurent_nsmul]

/-- Symmetric second-difference formula in coordinate `α` on `LaurentSeries (MvPowerSeries σ A)`. -/
theorem coeff_symmSecondDiff_laurentMvPowerShift {σ : Type*} (α : σ) (c : A)
    (F : LaurentSeries (MvPowerSeries σ A)) (r₀ r : ℤ) (hF : ∀ k < r₀, F.coeff k = 0)
    (d : σ →₀ ℕ) :
    (MvPowerSeries.coeff d (laurentMvPowerShift A α c F - 2 * laurentMvPowerShift A α 0 F +
        laurentMvPowerShift A α (-c) F)).coeff r =
      2 * ∑ m ∈ Finset.Icc 1 ((r - r₀).toNat / 2),
        algebraMap ℚ A (((2 * m)! : ℚ)⁻¹) * c ^ (2 * m) *
          MvPowerSeries.coeff d ((MvPowerSeries.mvEulerTheta A α ^ (2 * m))
            (F.coeff (r - 2 * (m : ℤ)))) := by
  have hshift :
      MvPowerSeries.coeff d (laurentMvPowerShift A α c F - 2 * laurentMvPowerShift A α 0 F +
        laurentMvPowerShift A α (-c) F) =
      (expLaurent A (d α • c) - 2 + expLaurent A (-(d α • c))) *
        MvPowerSeries.coeff d (laurentMvPowerTranspose σ A F) := by
    rw [map_add, map_sub,
      show (2 : MvPowerSeries σ (LaurentSeries A)) * laurentMvPowerShift A α 0 F =
        MvPowerSeries.C (2 : LaurentSeries A) * laurentMvPowerShift A α 0 F from rfl,
      MvPowerSeries.coeff_C_mul, coeff_laurentMvPowerShift, coeff_laurentMvPowerShift,
      coeff_laurentMvPowerShift, nsmul_zero, expLaurent_zero, one_mul, smul_neg]
    ring
  have hy : ∀ t < r₀, (MvPowerSeries.coeff d (laurentMvPowerTranspose σ A F)).coeff t = 0 := by
    intro t ht
    rw [coeff_coeff_laurentMvPowerTranspose, hF t ht, map_zero]
  rw [hshift, coeff_symmSecondDiff_laurent_mul c (d α) _ r₀ r hy]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [coeff_coeff_laurentMvPowerTranspose, MvPowerSeries.coeff_pow_mvEulerTheta, nsmul_eq_mul,
    Nat.cast_pow]

/-- If every `λ`-coefficient of `F` is independent of `X_α`, then `laurentMvPowerShift A α c F`
is independent of `c` and equals `laurentMvPowerTranspose σ A F`. -/
theorem laurentMvPowerShift_eq_transpose_of_coeff_eq_zero {σ : Type*} (α : σ) (c : A)
    {F : LaurentSeries (MvPowerSeries σ A)}
    (hF : ∀ (r : ℤ) (d : σ →₀ ℕ), d α ≠ 0 → MvPowerSeries.coeff d (F.coeff r) = 0) :
    laurentMvPowerShift A α c F = laurentMvPowerTranspose σ A F := by
  refine MvPowerSeries.mvRescaleCoord_eq_self_of_coeff_eq_zero α (expLaurent A c) fun d hd ↦ ?_
  ext r
  simpa using hF r d hd

end MvPowerShiftProps

end ExpAndShift

section Witnesses

/-- Non-triviality witness: the symmetric second difference of `λ⁻² X` under `X ↦ X e^λ` is
nonzero (its `λ^0 X^1` coefficient is `1`). -/
theorem laurentPowerShift_symmSecondDiff_X_ne_zero :
    laurentPowerShift ℚ (1 : ℚ) (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) -
        2 * laurentPowerShift ℚ 0 (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) +
        laurentPowerShift ℚ (-1 : ℚ) (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) ≠
      0 := fun h ↦ by
  have h10 := congrArg (fun p : (LaurentSeries ℚ)⟦X⟧ ↦ (PowerSeries.coeff 1 p).coeff 0) h
  have hval :
      (PowerSeries.coeff 1 (laurentPowerShift ℚ (1 : ℚ)
          (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) -
        2 * laurentPowerShift ℚ 0 (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) +
        laurentPowerShift ℚ (-1 : ℚ)
          (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)))).coeff 0 = 1 := by
    rw [coeff_symmSecondDiff_laurentPowerShift (1 : ℚ)
      (HahnSeries.single (-2 : ℤ) (PowerSeries.X : ℚ⟦X⟧)) (-2) 0
      (fun k hk ↦ HahnSeries.coeff_single_of_ne hk.ne) 1]
    have hidx : ((0 - (-2 : ℤ)).toNat / 2) = 1 := by decide
    rw [hidx, Finset.Icc_self, Finset.sum_singleton]
    simp only [mul_one, one_pow, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
  rw [hval, map_zero, HahnSeries.coeff_zero] at h10
  exact one_ne_zero h10

end Witnesses

end TransposeAndShift

end LaurentSeries
