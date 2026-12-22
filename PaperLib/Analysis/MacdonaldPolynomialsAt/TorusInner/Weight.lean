module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Torus Evaluation, Parseval Identity, and Analytic Macdonald Torus Weight

This module develops the torus evaluation `ℂ`-algebra homomorphism `TauCeti.torusEval` on
`MvPolynomial σ ℂ`, character orthonormality, the $L^2$ Parseval identity, and injectivity of torus
evaluation on `UnitAddTorus σ`, together with the analytic Macdonald torus weight
$\Delta_{q, t}(z) = \prod_{i \ne j} (z_i z_j^{-1}; q)_\infty / (t z_i z_j^{-1}; q)_\infty$, its
continuity and Haar integrability for $\lVert q \rVert, \lVert t \rVert < 1$, classical parameter
specializations ($t = 0$, $q = 0$, $t = q^{k+1}$, $t = q$, $t \to 1$), and pointwise squared-modulus
reality and nonnegativity for real parameters $q \in (-1, 1)$, $t \in \mathbb{R}$.

## Main declarations

- `TauCeti.torusEval`, `TauCeti.torusEval_monomial`, `TauCeti.integral_mFourier_mul_star`,
  `TauCeti.integral_torusEval_mul_star`, `TauCeti.integral_norm_sq_torusEval`,
  `TauCeti.torusEval_injective`: torus evaluation homomorphism, multivariate Fourier character
  orthonormality, $L^2$ Parseval identity, and injectivity on `MvPolynomial σ ℂ`.
- `TauCeti.macdonaldTorusWeight`, `TauCeti.macdonaldTorusWeight_comp_equiv`,
  `TauCeti.continuous_macdonaldTorusWeight`, `TauCeti.integrable_macdonaldTorusWeight`: analytic
  Macdonald torus weight, permutation invariance, continuity, and Haar integrability.
- `TauCeti.macdonaldTorusWeight_zero_mid`, `TauCeti.macdonaldTorusWeight_zero_left`,
  `TauCeti.macdonaldTorusWeight_pow_succ`, `TauCeti.macdonaldTorusWeight_self`,
  `TauCeti.macdonaldTorusWeight_self_eq_norm_sq_alternant`,
  `TauCeti.tendsto_macdonaldTorusWeight_one`: $q$-Whittaker, Hall--Littlewood, finite
  $q$-Pochhammer, Weyl--Vandermonde squared alternant, and $t \to 1$ regular-torus specializations.
- `TauCeti.macdonaldTorusWeight_ofReal_eq_prod_norm_sq`, `TauCeti.star_macdonaldTorusWeight_ofReal`,
  `TauCeti.im_macdonaldTorusWeight_ofReal_eq_zero`,
  `TauCeti.re_macdonaldTorusWeight_ofReal_nonneg`: squared-modulus factorization, reality, and
  pointwise nonnegativity for real parameters $q \in (-1, 1)$ and $t \in \mathbb{R}$.

## Source correspondence

- `TauCeti.torusEval`, `TauCeti.torusEval_def`,
  `TauCeti.torusEval_X`, `TauCeti.torusEval_C`, `TauCeti.torusEval_apply`,
  `TauCeti.torusEval_monomial`, `TauCeti.torusEval_rename`, `TauCeti.integral_mFourier_mul_star`,
  `TauCeti.integral_torusEval_mul_star`, `TauCeti.integral_norm_sq_torusEval`,
  `TauCeti.torusEval_injective`, `TauCeti.macdonaldTorusWeight`,
  `TauCeti.macdonaldTorusWeight_def`.
-
  `TauCeti.macdonaldTorusWeight_comp_equiv`, `TauCeti.continuous_macdonaldTorusWeight`,
  `TauCeti.integrable_macdonaldTorusWeight`, `TauCeti.macdonaldTorusWeight_zero_mid`,
  `TauCeti.macdonaldTorusWeight_zero_left`, `TauCeti.macdonaldTorusWeight_pow_succ`,
  `TauCeti.macdonaldTorusWeight_self`, `TauCeti.macdonaldTorusWeight_self_eq_norm_sq_alternant`,
  `TauCeti.tendsto_macdonaldTorusWeight_one`,
  `TauCeti.macdonaldTorusWeight_ofReal_eq_prod_norm_sq`,
  `TauCeti.star_macdonaldTorusWeight_ofReal`, `TauCeti.im_macdonaldTorusWeight_ofReal_eq_zero`,
  `TauCeti.re_macdonaldTorusWeight_ofReal_nonneg`.
-/

@[expose] public section

namespace TauCeti

open MeasureTheory

/-! ### Private circle and combinatorics helpers -/

private theorem fourier_natCast_eq_pow {T : ℝ} (n : ℕ) (x : AddCircle T) :
    AddCircle.fourier (n : ℤ) x = (AddCircle.fourier 1 x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [AddCircle.fourier_add, ih, pow_succ]

private theorem norm_fourier_one_eq_one {T : ℝ} (x : AddCircle T) :
    ‖(AddCircle.fourier 1 x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_one, Circle.norm_coe]

private theorem fourier_one_ne_zero {T : ℝ} (x : AddCircle T) :
    (AddCircle.fourier 1 x : ℂ) ≠ 0 := by
  have h := norm_fourier_one_eq_one x
  exact norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)

private theorem star_fourier_one_eq_inv {T : ℝ} (x : AddCircle T) :
    star (AddCircle.fourier 1 x : ℂ) = (AddCircle.fourier 1 x : ℂ)⁻¹ := by
  have h : (AddCircle.fourier 1 x : ℂ) * star (AddCircle.fourier 1 x : ℂ) = 1 := by
    change (AddCircle.fourier 1 x : ℂ) * (starRingEnd ℂ) (AddCircle.fourier 1 x : ℂ) = 1
    rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]
  exact (mul_eq_one_iff_inv_eq₀ (fourier_one_ne_zero x)).mp h |>.symm

private theorem norm_fourier_one_mul_inv_eq_one (x y : UnitAddCircle) :
    ‖(AddCircle.fourier 1 x : ℂ) * (AddCircle.fourier 1 y : ℂ)⁻¹‖ = 1 := by
  rw [norm_mul, norm_inv, norm_fourier_one_eq_one, norm_fourier_one_eq_one, inv_one, mul_one]

private theorem norm_fourier_one_mul_inv_le_one (x y : UnitAddCircle) :
    ‖(AddCircle.fourier 1 x : ℂ) * (AddCircle.fourier 1 y : ℂ)⁻¹‖ ≤ 1 :=
  (norm_fourier_one_mul_inv_eq_one x y).le

private theorem continuous_fourier_ratio {σ : Type*} (i j : σ) :
    Continuous fun z : UnitAddTorus σ ↦ (AddCircle.fourier 1 (z i) : ℂ) * (AddCircle.fourier 1
        (z j) : ℂ)⁻¹ :=
  Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun z ↦ fourier_one_ne_zero (z j))

private theorem prod_fin_offDiag_eq_prod_Ioi {M : Type*} [CommMonoid M] {N : ℕ}
    (f : Fin N → Fin N → M) :
    ∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, f p.1 p.2 =
      ∏ k : Fin N, ∏ l ∈ Finset.Ioi k, (f k l * f l k) := by
  have hpart : (Finset.univ : Finset (Fin N)).offDiag =
      ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 < p.2) ∪
      ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product]
    exact ⟨lt_or_gt_of_ne, fun h ↦ h.elim ne_of_lt (ne_of_gt ·)⟩
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 < p.2))
      (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  rw [hpart, Finset.prod_union hdisj]
  have hswap : ∏ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.2 < p.1), f p.1 p.2 =
      ∏ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 < p.2), f p.2 p.1 := by
    refine Finset.prod_nbij' Prod.swap Prod.swap (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
  rw [hswap, ← Finset.prod_mul_distrib, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_filter]
  congr 1
  ext l
  simp

private theorem alternant_staircase_eq_prod (N : ℕ) :
    alternant (Fin N) ℂ (fun j ↦ N - 1 - (j : ℕ)) =
      ∏ k : Fin N, ∏ l ∈ Finset.Ioi k, (MvPolynomial.X k - MvPolynomial.X l) := by
  have hbot : ∀ i, (⊥ : _root_.YoungDiagram).rowLen i = 0 := fun i ↦
    Nat.eq_zero_of_not_pos fun h ↦
      _root_.YoungDiagram.notMem_bot _ (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hbotc : (⊥ : _root_.YoungDiagram).colLen 0 = 0 :=
    Nat.eq_zero_of_not_pos fun h ↦
      _root_.YoungDiagram.notMem_bot _ (_root_.YoungDiagram.mem_iff_lt_colLen.mpr h)
  induction N with
  | zero => simp [alternant_def]
  | succ n ih =>
    have hshapes : YoungDiagram.interlacingShapes n ⊥ = {⊥} := by
      ext ν
      simp only [YoungDiagram.mem_interlacingShapes, Finset.mem_singleton]
      refine ⟨fun h ↦ le_bot_iff.mp h.1.le, ?_⟩
      rintro rfl
      exact ⟨YoungDiagram.interlacedBy_iff.mpr fun i ↦ by simp [hbot], by simp [hbotc]⟩
    have hvan : alternant (Fin (n + 1)) ℂ (fun j ↦ n - (j : ℕ)) =
        (∏ i : Fin n, (MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last n))) *
          MvPolynomial.rename Fin.castSucc (alternant (Fin n) ℂ fun j ↦ n - 1 - (j : ℕ)) := by
      simpa [hshapes, hbot, YoungDiagram.betaNumber_def] using
        alternant_eq_prod_mul_sum_interlacingShapes (R := ℂ) n ⊥ (by simp [hbotc])
    simp only [Nat.add_sub_cancel]
    rw [hvan, ih, map_prod]
    simp only [map_prod, map_sub, MvPolynomial.rename_X]
    rw [Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last n) = ∅ := by
      ext x
      simp [not_lt_of_ge (Fin.le_last x)]
    rw [hlast, Finset.prod_empty, mul_one, mul_comm (∏ i : Fin n, _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hIoi : Finset.Ioi i.castSucc =
        insert (Fin.last n) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext x
      refine Fin.lastCases ?_ (fun j ↦ ?_) x
      · simp [Fin.castSucc_lt_last]
      · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j).ne]
    rw [hIoi, Finset.prod_insert (by simp [(Fin.castSucc_lt_last _).ne]), Finset.prod_map]
    simp [mul_comm]

private theorem norm_sq_sub_unit_circle {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsu : star u = u⁻¹) (hsv : star v = v⁻¹) :
    ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (1 - u * v⁻¹) * (1 - v * u⁻¹) := by
  have h1 : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (u - v) * star (u - v) := by
    change ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (u - v) * (starRingEnd ℂ) (u - v)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  rw [h1, star_sub, hsu, hsv]
  calc (u - v) * (u⁻¹ - v⁻¹)
      = u * u⁻¹ - u * v⁻¹ - v * u⁻¹ + v * v⁻¹ := by ring
    _ = 1 - u * v⁻¹ - v * u⁻¹ + 1 := by rw [mul_inv_cancel₀ hu0, mul_inv_cancel₀ hv0]
    _ = 1 - u * v⁻¹ - v * u⁻¹ + (u * v⁻¹) * (v * u⁻¹) := by
      have hp : (u * v⁻¹) * (v * u⁻¹) = 1 := by
        calc (u * v⁻¹) * (v * u⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hu0, mul_inv_cancel₀ hv0, mul_one]
      rw [hp]
    _ = (1 - u * v⁻¹) * (1 - v * u⁻¹) := by ring

/-! ### Torus evaluation algebra homomorphism and Parseval identity -/

section TorusEval

/-- The `ℂ`-algebra homomorphism evaluating multivariate polynomials `MvPolynomial σ ℂ` on the
unit torus `UnitAddTorus σ` by sending each variable `X i` to the character
`z ↦ fourier 1 (z i)`. -/
noncomputable def torusEval (σ : Type*) :
    MvPolynomial σ ℂ →ₐ[ℂ] C(UnitAddTorus σ, ℂ) :=
  MvPolynomial.aeval fun i ↦ ⟨fun z ↦ AddCircle.fourier 1 (z i), by fun_prop⟩

/-- Defining `MvPolynomial.aeval` expression for `torusEval σ`. -/
theorem torusEval_def (σ : Type*) :
    torusEval σ = MvPolynomial.aeval fun i ↦ ⟨fun z ↦ AddCircle.fourier 1 (z i), by fun_prop⟩ :=
  rfl

/-- Evaluating `torusEval σ` on the coordinate variable `MvPolynomial.X i` yields the `i`-th
fundamental character `fourier 1 (z i)`. -/
@[simp, grind =]
theorem torusEval_X {σ : Type*} (i : σ) (z : UnitAddTorus σ) :
    torusEval σ (MvPolynomial.X i) z = AddCircle.fourier 1 (z i) := by
  simp [torusEval_def]

/-- Evaluating `torusEval σ` on a constant polynomial `MvPolynomial.C c` yields `c`. -/
@[grind =]
theorem torusEval_C {σ : Type*} (c : ℂ) (z : UnitAddTorus σ) :
    torusEval σ (MvPolynomial.C c) z = c := by
  simp [torusEval_def]

/-- Pointwise evaluation formula for `torusEval σ p` at `z : UnitAddTorus σ` via
`MvPolynomial.eval`. -/
theorem torusEval_apply {σ : Type*} (p : MvPolynomial σ ℂ) (z : UnitAddTorus σ) :
    torusEval σ p z = MvPolynomial.eval (fun i ↦ (AddCircle.fourier 1 (z i) : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- Evaluating `torusEval σ` on a monomial `MvPolynomial.monomial d c` produces `c` times the
multivariate Fourier character `UnitAddTorus.mFourier (fun i ↦ (d i : ℤ))`. -/
theorem torusEval_monomial {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (c : ℂ) (z : UnitAddTorus σ) :
    torusEval σ (MvPolynomial.monomial d c) z =
      c * _root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z := by
  rw [torusEval_apply, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), _root_.UnitAddTorus.mFourier,
    ContinuousMap.coe_mk]
  exact Finset.prod_congr rfl fun i _ ↦ (fourier_natCast_eq_pow (d i) (z i)).symm

/-- Variable renaming along an equivalence `e : σ ≃ τ` intertwines `torusEval` with precomposition
on the unit torus. -/
theorem torusEval_rename {σ τ : Type*} (e : σ ≃ τ)
    (p : MvPolynomial σ ℂ) (z : UnitAddTorus τ) :
    torusEval τ (MvPolynomial.rename e p) z = torusEval σ p (z ∘ e) := by
  rw [torusEval_apply, torusEval_apply, MvPolynomial.eval_rename]
  rfl

/-- Orthonormality of multivariate Fourier characters `UnitAddTorus.mFourier` on `UnitAddTorus σ`
with respect to Haar probability `volume`. -/
theorem integral_mFourier_mul_star {σ : Type*} [Fintype σ] (m n : σ → ℤ) :
    ∫ z : UnitAddTorus σ,
      _root_.UnitAddTorus.mFourier m z * star (_root_.UnitAddTorus.mFourier n z) =
        if m = n then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp (_root_.UnitAddTorus.orthonormal_mFourier (d := σ))) n m
  simp only [ContinuousMap.inner_toLp, starRingEnd_apply, eq_comm (a := n)] at horth
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← horth]
  rfl

/-- $L^2$ inner-product identity for `torusEval σ` on `UnitAddTorus σ`: integrating
`torusEval σ p z * star (torusEval σ q z)` against Haar `volume` computes the Hermitian dot product
of monomial coefficients. -/
theorem integral_torusEval_mul_star {σ : Type*} [Fintype σ] (p q : MvPolynomial σ ℂ) :
    ∫ z : UnitAddTorus σ, torusEval σ p z * star (torusEval σ q z) =
      ∑ d ∈ p.support, p.coeff d * star (q.coeff d) := by
  classical
  have hp : ∀ z, torusEval σ p z =
      ∑ d ∈ p.support, p.coeff d * _root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z := by
    intro z
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, sum_apply, torusEval_monomial]
  have hq : ∀ z, torusEval σ q z =
      ∑ d ∈ q.support, q.coeff d * _root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z := by
    intro z
    conv_lhs => rw [q.as_sum]
    simp only [map_sum, sum_apply, torusEval_monomial]
  simp_rw [hp, hq, star_sum, star_mul', Finset.sum_mul]
  rw [integral_finsetSum _ fun d _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun d' _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop]
  have hterm : ∀ d' : σ →₀ ℕ,
      ∫ z : UnitAddTorus σ,
        p.coeff d * _root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z *
          (star (q.coeff d') * star (_root_.UnitAddTorus.mFourier (fun i ↦ (d' i : ℤ)) z)) =
        if d = d' then p.coeff d * star (q.coeff d') else 0 := by
    intro d'
    have heq : (fun z : UnitAddTorus σ ↦
        p.coeff d * _root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z *
          (star (q.coeff d') * star (_root_.UnitAddTorus.mFourier (fun i ↦ (d' i : ℤ)) z))) =
        fun z ↦ (p.coeff d * star (q.coeff d')) *
          (_root_.UnitAddTorus.mFourier (fun i ↦ (d i : ℤ)) z *
            star (_root_.UnitAddTorus.mFourier (fun i ↦ (d' i : ℤ)) z)) := by
      ext z; ring
    have hiff : ((fun i : σ ↦ (d i : ℤ)) = fun i : σ ↦ (d' i : ℤ)) ↔ d = d' :=
      ⟨fun h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i), fun h ↦ h ▸ rfl⟩
    rw [heq, integral_const_mul, integral_mFourier_mul_star, if_congr hiff rfl rfl]
    by_cases hdd : d = d'
    · rw [ite_eq_left hdd, ite_eq_left hdd, mul_one]
    · rw [ite_eq_right hdd, ite_eq_right hdd, mul_zero]
  simp_rw [hterm]
  by_cases hdq : d ∈ q.support
  · rw [Finset.sum_ite_eq, ite_eq_left hdq]
  · rw [Finset.sum_ite_eq, ite_eq_right hdq, MvPolynomial.notMem_support_iff.mp hdq,
      star_zero, mul_zero]

/-- Parseval $L^2$ norm identity for multivariate polynomials on `UnitAddTorus σ`. -/
theorem integral_norm_sq_torusEval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    ∫ z : UnitAddTorus σ, ‖torusEval σ p z‖ ^ 2 = ∑ d ∈ p.support, ‖p.coeff d‖ ^ 2 := by
  have hnorm : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = RCLike.re (w * star w) := by
    intro w
    change ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hnorm]
  have hint : Integrable (fun z : UnitAddTorus σ ↦
      torusEval σ p z * star (torusEval σ p z)) :=
    ((torusEval σ p).continuous.mul
      (continuous_star.comp (torusEval σ p).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_re hint, integral_torusEval_mul_star, map_sum]

private theorem torusEval_injective_of_finite (σ : Type*) [Finite σ] :
    Function.Injective (torusEval σ) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  intro p q hpq
  rw [← sub_eq_zero]
  have hsub : torusEval σ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hint : ∫ z : UnitAddTorus σ, ‖torusEval σ (p - q) z‖ ^ 2 = 0 := by simp [hsub]
  rw [integral_norm_sq_torusEval] at hint
  by_contra hne
  obtain ⟨d, hd⟩ : (p - q).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  have hpos : 0 < ‖(p - q).coeff d‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hd)) 2
  have hle : ‖(p - q).coeff d‖ ^ 2 ≤ ∑ d' ∈ (p - q).support, ‖(p - q).coeff d'‖ ^ 2 :=
    Finset.single_le_sum (f := fun d' ↦ ‖(p - q).coeff d'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hd
  linarith

/-- Torus evaluation `torusEval σ` is injective: for any alphabet `σ`, a polynomial in
`MvPolynomial σ ℂ` vanishing on `UnitAddTorus σ` is identically zero. -/
theorem torusEval_injective (σ : Type*) : Function.Injective (torusEval σ) := by
  classical
  intro p q hpq
  rw [← sub_eq_zero]
  obtain ⟨s, r, hr⟩ := MvPolynomial.exists_finset_rename (p - q)
  have hr0 : torusEval s r = 0 := by
    ext w
    let z : UnitAddTorus σ := fun i ↦ if hi : i ∈ s then w ⟨i, hi⟩ else 0
    have hfun : (fun x : s ↦ (AddCircle.fourier 1 (w x) : ℂ)) =
        (fun i : σ ↦ (AddCircle.fourier 1 (z i) : ℂ)) ∘ Subtype.val := by
      funext x
      simp only [Function.comp_apply, z, dite_eq_left x.property]
    have heq : MvPolynomial.eval (fun x : s ↦ (AddCircle.fourier 1 (w x) : ℂ)) r =
        MvPolynomial.eval (fun i : σ ↦ (AddCircle.fourier 1 (z i) : ℂ))
          (MvPolynomial.rename (Subtype.val : s → σ) r) := by
      rw [MvPolynomial.eval_rename, hfun]
    rw [torusEval_apply, heq, ← hr, ← torusEval_apply, map_sub, hpq, sub_self]
    rfl
  have hr_eq : r = 0 := torusEval_injective_of_finite s (hr0.trans (map_zero _).symm)
  rw [hr, hr_eq, map_zero]

end TorusEval

/-! ### Analytic Macdonald torus weight -/

section TorusWeight

/-- The analytic Macdonald torus weight
$\Delta_{q, t}(z) = \prod_{i \ne j} \Delta_{q, t}(z_i z_j^{-1})$ on `UnitAddTorus σ`. -/
noncomputable def macdonaldTorusWeight (σ : Type*) [Fintype σ] (q t : ℂ)
    (z : UnitAddTorus σ) : ℂ :=
  ∏ p ∈ (Finset.univ : Finset σ).offDiag,
    macdonaldFactor q t (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹)

/-- Explicit off-diagonal product formula for `macdonaldTorusWeight σ q t z`. -/
theorem macdonaldTorusWeight_def (σ : Type*) [Fintype σ] (q t : ℂ)
    (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ q t z =
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        macdonaldFactor q t (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) :=
  rfl

/-- Reindexing the alphabet along an equivalence `e : σ ≃ τ` leaves `macdonaldTorusWeight`
invariant. -/
theorem macdonaldTorusWeight_comp_equiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (q t : ℂ) (z : UnitAddTorus τ) :
    macdonaldTorusWeight σ q t (z ∘ e) = macdonaldTorusWeight τ q t z := by
  classical
  rw [macdonaldTorusWeight_def, macdonaldTorusWeight_def]
  refine Finset.prod_nbij' (fun p ↦ (e p.1, e p.2)) (fun p ↦ (e.symm p.1, e.symm p.2))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ by simp) (fun p _ ↦ by simp) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    exact e.injective.ne hp
  · simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    exact e.symm.injective.ne hp

/-- For `‖q‖ < 1` and `‖t‖ < 1`, `macdonaldTorusWeight σ q t` is continuous on `UnitAddTorus σ`. -/
theorem continuous_macdonaldTorusWeight {σ : Type*} [Fintype σ] {q t : ℂ}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Continuous (macdonaldTorusWeight σ q t) := by
  classical
  have heq : macdonaldTorusWeight σ q t = fun z ↦
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        macdonaldFactor q t (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) :=
    funext (macdonaldTorusWeight_def σ q t)
  rw [heq]
  refine continuous_finsetProd _ fun p _ ↦ ?_
  refine (continuousOn_macdonaldFactor hq ht).comp_continuous
    (continuous_fourier_ratio p.1 p.2) fun z ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_fourier_one_mul_inv_le_one (z p.1) (z p.2)

/-- For `‖q‖ < 1` and `‖t‖ < 1`, `macdonaldTorusWeight σ q t` is Bochner integrable with respect
to Haar `volume` on `UnitAddTorus σ`. -/
theorem integrable_macdonaldTorusWeight {σ : Type*} [Fintype σ] {q t : ℂ}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Integrable (macdonaldTorusWeight σ q t) :=
  (continuous_macdonaldTorusWeight hq ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Specialization of `macdonaldTorusWeight` at $t = 0$ ($q$-Whittaker kernel). -/
theorem macdonaldTorusWeight_zero_mid {σ : Type*} [Fintype σ] (q : ℂ)
    (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ q 0 z =
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        qPochhammerInf (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) q := by
  simp [macdonaldTorusWeight_def]

/-- Specialization of `macdonaldTorusWeight` at $q = 0$ (Hall--Littlewood kernel). -/
theorem macdonaldTorusWeight_zero_left {σ : Type*} [Fintype σ] (t : ℂ)
    (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ 0 t z =
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        ((1 - AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) /
          (1 - t * (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹))) := by
  simp [macdonaldTorusWeight_def]

/-- For `‖q‖ < 1` and $t = q^{k+1}$, `macdonaldTorusWeight` collapses to a finite product of
length-$(k+1)$ $q$-Pochhammer symbols. -/
theorem macdonaldTorusWeight_pow_succ {σ : Type*} [Fintype σ] {q : ℂ}
    (hq : ‖q‖ < 1) (k : ℕ) (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ q (q ^ (k + 1)) z =
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        qPochhammer (AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) q (k + 1) := by
  rw [macdonaldTorusWeight_def]
  exact Finset.prod_congr rfl fun p _ ↦
    macdonaldFactor_pow_succ_of_norm_le_one hq (norm_fourier_one_mul_inv_le_one (z p.1) (z p.2)) k

/-- Schur specialization ($t = q$): for `‖q‖ < 1`, `macdonaldTorusWeight σ q q z` collapses to the
Weyl root product $\prod_{i \ne j} (1 - z_i z_j^{-1})$. -/
theorem macdonaldTorusWeight_self {σ : Type*} [Fintype σ] {q : ℂ}
    (hq : ‖q‖ < 1) (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ q q z =
      ∏ p ∈ (Finset.univ : Finset σ).offDiag,
        (1 - AddCircle.fourier 1 (z p.1) * (AddCircle.fourier 1 (z p.2))⁻¹) := by
  simpa using macdonaldTorusWeight_pow_succ hq 0 z

/-- At $t = q$ (`‖q‖ < 1`), the Macdonald torus weight equals the squared modulus of the renamed
Vandermonde staircase alternant evaluated on `UnitAddTorus σ`. -/
theorem macdonaldTorusWeight_self_eq_norm_sq_alternant {σ : Type*} [Fintype σ] {q : ℂ}
    (hq : ‖q‖ < 1) (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ q q z =
      ((‖torusEval σ
          (MvPolynomial.rename (Fintype.equivFin σ).symm
            (alternant (Fin (Fintype.card σ)) ℂ
              (fun j ↦ Fintype.card σ - 1 - (j : ℕ)))) z‖ ^ 2 : ℝ) : ℂ) := by
  let e := Fintype.equivFin σ
  have hcomp : z = (z ∘ e.symm) ∘ e := funext fun i ↦ by simp [e]
  conv_lhs => rw [hcomp, macdonaldTorusWeight_comp_equiv e]
  rw [torusEval_rename e.symm, macdonaldTorusWeight_self hq, alternant_staircase_eq_prod]
  rw [prod_fin_offDiag_eq_prod_Ioi (M := ℂ) (fun k l ↦
    1 - (AddCircle.fourier 1 ((z ∘ e.symm) k) : ℂ) * (AddCircle.fourier 1 ((z ∘ e.symm) l) : ℂ)⁻¹)]
  simp only [map_prod, prod_apply, norm_prod]
  rw [← Finset.prod_pow, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_pow, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [map_sub, sub_apply, torusEval_X, torusEval_X]
  exact (norm_sq_sub_unit_circle
    (norm_fourier_one_eq_one ((z ∘ e.symm) k))
    (norm_fourier_one_eq_one ((z ∘ e.symm) l))
    (star_fourier_one_eq_inv ((z ∘ e.symm) k))
    (star_fourier_one_eq_inv ((z ∘ e.symm) l))).symm

/-- On the regular torus where `fourier 1 (z i) ≠ fourier 1 (z j)` for all `i ≠ j`, the Macdonald
torus weight converges pointwise to `1` as $t \to 1$ when `‖q‖ < 1`. -/
theorem tendsto_macdonaldTorusWeight_one {σ : Type*} [Fintype σ] {q : ℂ} (hq : ‖q‖ < 1)
    {z : UnitAddTorus σ} (hz : ∀ i j : σ, i ≠ j →
        AddCircle.fourier 1 (z i) ≠ AddCircle.fourier 1 (z j)) :
    Filter.Tendsto (fun t : ℂ ↦ macdonaldTorusWeight σ q t z) (nhds 1) (nhds 1) := by
  classical
  simp_rw [macdonaldTorusWeight_def]
  have hprod : (1 : ℂ) = ∏ _p ∈ (Finset.univ : Finset σ).offDiag, (1 : ℂ) := by simp
  conv_rhs => rw [hprod]
  refine tendsto_finsetProd _ fun p hp ↦ ?_
  have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  refine tendsto_macdonaldFactor_one hq (norm_fourier_one_mul_inv_le_one (z p.1) (z p.2)) ?_
  intro h1
  have heq : (AddCircle.fourier 1 (z p.1) : ℂ) = AddCircle.fourier 1 (z p.2) :=
    (mul_inv_eq_one₀ (fourier_one_ne_zero (z p.2))).mp h1
  exact hz p.1 p.2 hpne heq

/-- Pairing opposite root pairs `(k, l)` and `(l, k)` for real $q \in (-1, 1)$ and
$t \in \mathbb{R}$ expresses `macdonaldTorusWeight` as a real product of squared moduli over
ordered pairs `k < l`. -/
theorem macdonaldTorusWeight_ofReal_eq_prod_norm_sq {σ : Type*} [Fintype σ] {q t : ℝ}
    (hq : |q| < 1) (z : UnitAddTorus σ) :
    macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z =
      ((∏ k : Fin (Fintype.card σ), ∏ l ∈ Finset.Ioi k,
          ‖macdonaldFactor (q : ℂ) (t : ℂ)
            (AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm k)) *
              (AddCircle.fourier 1 (z ((Fintype.equivFin σ).symm l)))⁻¹)‖ ^ 2 : ℝ) : ℂ) := by
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  let e := Fintype.equivFin σ
  have hcomp : z = (z ∘ e.symm) ∘ e := funext fun i ↦ by simp [e]
  conv_lhs => rw [hcomp, macdonaldTorusWeight_comp_equiv e]
  rw [macdonaldTorusWeight_def, prod_fin_offDiag_eq_prod_Ioi (M := ℂ) (fun k l ↦
    macdonaldFactor (q : ℂ) (t : ℂ)
      (AddCircle.fourier 1 ((z ∘ e.symm) k) * (AddCircle.fourier 1 ((z ∘ e.symm) l))⁻¹))]
  simp only [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
  set w : ℂ := AddCircle.fourier 1 (z (e.symm k)) * (AddCircle.fourier 1 (z (e.symm l)))⁻¹
  have hw_star : star w =
      AddCircle.fourier 1 (z (e.symm l)) * (AddCircle.fourier 1 (z (e.symm k)))⁻¹ := by
    rw [star_mul, star_inv₀, star_fourier_one_eq_inv, star_fourier_one_eq_inv, inv_inv, mul_comm]
  have hstar_fac : star (macdonaldFactor (q : ℂ) (t : ℂ) w) =
      macdonaldFactor (q : ℂ) (t : ℂ)
        (AddCircle.fourier 1 (z (e.symm l)) * (AddCircle.fourier 1 (z (e.symm k)))⁻¹) := by
    rw [star_macdonaldFactor hq', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, hw_star]
  change macdonaldFactor (q : ℂ) (t : ℂ) w *
    macdonaldFactor (q : ℂ) (t : ℂ) (AddCircle.fourier 1 (z (e.symm l)) * (AddCircle.fourier 1 (z
        (e.symm k)))⁻¹) = _
  rw [← hstar_fac]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For real $q \in (-1, 1)$ and $t \in \mathbb{R}$, the Macdonald torus weight is invariant under
complex conjugation. -/
theorem star_macdonaldTorusWeight_ofReal {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (z : UnitAddTorus σ) :
    star (macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z) =
      macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z := by
  rw [macdonaldTorusWeight_ofReal_eq_prod_norm_sq hq z, Complex.star_def, Complex.conj_ofReal]

/-- For real $q \in (-1, 1)$ and $t \in \mathbb{R}$, the Macdonald torus weight has zero imaginary
part everywhere on `UnitAddTorus σ`. -/
theorem im_macdonaldTorusWeight_ofReal_eq_zero {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (z : UnitAddTorus σ) :
    (macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z).im = 0 := by
  rw [macdonaldTorusWeight_ofReal_eq_prod_norm_sq hq z, Complex.ofReal_im]

/-- For real $q \in (-1, 1)$ and $t \in \mathbb{R}$, the real part of the Macdonald torus weight is
nonnegative everywhere on `UnitAddTorus σ`. -/
theorem re_macdonaldTorusWeight_ofReal_nonneg {σ : Type*} [Fintype σ] {q : ℝ} (hq : |q| < 1)
    (t : ℝ) (z : UnitAddTorus σ) :
    0 ≤ (macdonaldTorusWeight σ (q : ℂ) (t : ℂ) z).re := by
  rw [macdonaldTorusWeight_ofReal_eq_prod_norm_sq hq z, Complex.ofReal_re]
  exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

end TorusWeight

end TauCeti
