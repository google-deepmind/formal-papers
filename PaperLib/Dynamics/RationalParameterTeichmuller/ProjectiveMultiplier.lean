module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import PaperLib.Dynamics.RationalParameterTeichmuller.ParameterSpace.Moduli

import PaperLib.Dynamics.Polynomial.HomogeneousResultant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Projective Multipliers and the Rational Holomorphic Fixed-Point Index

Affine fixed-point polynomials (`Polynomial.fixedPtPoly`), Bruhat generation and transitivity
helpers on $\mathrm{GL}_2(K)$ and $\mathbb{P}^1(K)$, projective fixed-point multipliers
(`Dynamics.RatMap.projMultiplier`), simple fixed points (`Dynamics.RatMap.IsSimpleFixedPt`), and
holomorphic fixed-point indices (`Dynamics.RatMap.holomorphicIndex`) for degree-$d$ rational maps on
$\mathbb{P}^1(K)$, together with $\mathrm{GL}_2(K)$/$\mathrm{PGL}_2(K)$ conjugacy invariance,
agreement with `Dynamics.fixedPtMultiplier`, the characteristic-free rational holomorphic
fixed-point index theorem, and $\mathbb{Q}$-witnesses.

## Main declarations
- `Matrix.GeneralLinearGroup.diag2`, `Matrix.GeneralLinearGroup.trans2`,
  `Matrix.GeneralLinearGroup.fin_two_induction`, `Polynomial.pairMobiusConj_swapGL`,
  `P1.exists_gl_smul_eq_infty`, `P1.exists_gl_smul_pair_zero_infty`.
- `Polynomial.fixedPtPoly`, `Polynomial.IsRationalMapPair.fixedPtPoly_ne_zero`,
  `Dynamics.RatMap.projMultiplier`, `Dynamics.RatMap.IsSimpleFixedPt`,
  `Dynamics.RatMap.holomorphicIndex`.
- `Dynamics.RatMap.projMultiplier_gl_smul`, `Dynamics.RatMap.projMultiplier_smul`,
  `Dynamics.RatMap.hasDerivAt_div_projMultiplier`, `Dynamics.RatMap.sum_holomorphicIndex_eq_one`,
  `Dynamics.RatMap.forall_projMultiplier_ne_one_iff_ncard_fixedPoints`.

## References

* Mohd Vaseem, *Real non-attractive fixed point conjecture for complex harmonic functions*,
  arXiv:2507.18414 (2025) (source licensed under CC BY 4.0).
-/
@[expose] public section
open scoped Matrix MatrixGroups Polynomial

namespace Dynamics
section SwapGL
variable (R : Type*) [CommRing R]
/-- The `(0, 0)` entry of `Dynamics.swapGL R` is `0`. -/
@[simp, grind =] lemma swapGL_apply_00 : (swapGL R : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := rfl

/-- The `(0, 1)` entry of `Dynamics.swapGL R` is `1`. -/
@[simp, grind =] lemma swapGL_apply_01 : (swapGL R : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := rfl

/-- The `(1, 0)` entry of `Dynamics.swapGL R` is `1`. -/
@[simp, grind =] lemma swapGL_apply_10 : (swapGL R : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := rfl

/-- The `(1, 1)` entry of `Dynamics.swapGL R` is `0`. -/
@[simp, grind =] lemma swapGL_apply_11 : (swapGL R : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := rfl

/-- The coordinate-inversion matrix `Dynamics.swapGL R` squares to the identity. -/
@[simp] lemma swapGL_mul_self : swapGL R * swapGL R = 1 := by
  calc swapGL R * swapGL R = swapGL R * (swapGL R)⁻¹ := congrArg (swapGL R * ·) (swapGL_inv R).symm
    _ = 1 := mul_inv_cancel (swapGL R)

/-- The determinant of `Dynamics.swapGL R` is `-1`. -/
@[simp] lemma det_swapGL : (swapGL R).det = -1 := by
  ext; simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
end SwapGL
end Dynamics

namespace Matrix.GeneralLinearGroup
section BruhatGenerators
variable {R : Type*} [CommRing R]
/-- Diagonal matrix $\mathrm{diag}(u, v) = \begin{pmatrix} u & 0 \\ 0 & v \end{pmatrix} \in
\mathrm{GL}_2(R)$. -/
def diag2 (u v : Rˣ) : GL (Fin 2) R where
  val := Matrix.of ![![(u : R), 0], ![0, (v : R)]]
  inv := Matrix.of ![![(↑u⁻¹ : R), 0], ![0, (↑v⁻¹ : R)]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `Matrix.GeneralLinearGroup.diag2 u v`. -/
lemma diag2_def (u v : Rˣ) : ↑(diag2 u v) = Matrix.of ![![(u : R), 0], ![0, (v : R)]] := rfl

/-- The `(0, 0)` entry of `diag2 u v` is `u`. -/
@[simp, grind =] lemma diag2_apply_00 (u v : Rˣ) : (diag2 u v) 0 0 = (u : R) := rfl

/-- The `(0, 1)` entry of `diag2 u v` is `0`. -/
@[simp, grind =] lemma diag2_apply_01 (u v : Rˣ) : (diag2 u v) 0 1 = (0 : R) := rfl

/-- The `(1, 0)` entry of `diag2 u v` is `0`. -/
@[simp, grind =] lemma diag2_apply_10 (u v : Rˣ) : (diag2 u v) 1 0 = (0 : R) := rfl

/-- The `(1, 1)` entry of `diag2 u v` is `v`. -/
@[simp, grind =] lemma diag2_apply_11 (u v : Rˣ) : (diag2 u v) 1 1 = (v : R) := rfl

/-- The inverse of `diag2 u v` is `diag2 u⁻¹ v⁻¹`. -/
@[simp, grind =] lemma diag2_inv (u v : Rˣ) : (diag2 u v)⁻¹ = diag2 u⁻¹ v⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `diag2 u v` is `u * v`. -/
@[simp, grind =] lemma det_diag2 (u v : Rˣ) : (diag2 u v).det = u * v := by
  ext; simp [val_det_apply, Matrix.det_fin_two]

/-- Upper-triangular unipotent shear $\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(R)$. -/
def trans2 (t : R) : GL (Fin 2) R where
  val := Matrix.of ![![1, t], ![0, 1]]
  inv := Matrix.of ![![1, -t], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `Matrix.GeneralLinearGroup.trans2 t`. -/
lemma trans2_def (t : R) : ↑(trans2 t) = Matrix.of ![![(1 : R), t], ![0, 1]] := rfl

/-- The `(0, 0)` entry of `trans2 t` is `1`. -/
@[simp, grind =] lemma trans2_apply_00 (t : R) : (trans2 t) 0 0 = (1 : R) := rfl

/-- The `(0, 1)` entry of `trans2 t` is `t`. -/
@[simp, grind =] lemma trans2_apply_01 (t : R) : (trans2 t) 0 1 = t := rfl

/-- The `(1, 0)` entry of `trans2 t` is `0`. -/
@[simp, grind =] lemma trans2_apply_10 (t : R) : (trans2 t) 1 0 = (0 : R) := rfl

/-- The `(1, 1)` entry of `trans2 t` is `1`. -/
@[simp, grind =] lemma trans2_apply_11 (t : R) : (trans2 t) 1 1 = (1 : R) := rfl

/-- The inverse of `trans2 t` is `trans2 (-t)`. -/
@[simp, grind =] lemma trans2_inv (t : R) : (trans2 t)⁻¹ = trans2 (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `trans2 t` is `1`. -/
@[simp, grind =] lemma det_trans2 (t : R) : (trans2 t).det = 1 := by
  ext; simp [val_det_apply, Matrix.det_fin_two]
end BruhatGenerators
/-- Bruhat generation induction principle for $\mathrm{GL}_2(K)$ over a field $K$: any predicate
closed under multiplication that holds on all `diag2 u v`, `trans2 t`, and `Dynamics.swapGL K`
holds on every $g \in \mathrm{GL}_2(K)$. -/
theorem fin_two_induction {K : Type*} [Field K] {P : GL (Fin 2) K → Prop}
    (hmul : ∀ g₁ g₂, P g₁ → P g₂ → P (g₁ * g₂)) (hdiag : ∀ u v : Kˣ, P (diag2 u v))
    (htrans : ∀ t : K, P (trans2 t)) (hswap : P (Dynamics.swapGL K)) (g : GL (Fin 2) K) : P g := by
  have hd : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := val_det_apply g ▸ g.det.ne_zero
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    have ha0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul hd
    let u := Units.mk0 (g 0 0) ha0; let v := Units.mk0 (g 1 1) (right_ne_zero_of_mul hd)
    have h_eq : g = diag2 u v * trans2 ((g 0 0)⁻¹ * g 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, u, v, hc, ← mul_assoc, ha0]
    rw [h_eq]; exact hmul _ _ (hdiag u v) (htrans _)
  · let u := Units.mk0 (g 1 0) hc
    let w := Units.mk0 (g 0 1 - g 0 0 * (g 1 0)⁻¹ * g 1 1) fun h0 ↦ hd (by
      rw [Matrix.det_fin_two]; field_simp [hc] at h0 ⊢; linear_combination -h0)
    have h_eq : g = trans2 (g 0 0 * (g 1 0)⁻¹) *
        (diag2 w u * (Dynamics.swapGL K * trans2 ((g 1 0)⁻¹ * g 1 1))) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, trans2_apply_00, trans2_apply_01, trans2_apply_10, trans2_apply_11,
          diag2_apply_00, diag2_apply_01, diag2_apply_10, diag2_apply_11,
          Dynamics.swapGL_apply_00, Dynamics.swapGL_apply_01,
          Dynamics.swapGL_apply_10, Dynamics.swapGL_apply_11, Units.val_mk0, u, w]
         field_simp [hc]; ring)
    rw [h_eq]; exact hmul _ _ (htrans _) (hmul _ _ (hdiag w u) (hmul _ _ hswap (htrans _)))
end Matrix.GeneralLinearGroup

namespace Polynomial
section BruhatMobius
variable {R : Type*} [CommRing R]
/-- The fractional linear numerator polynomial of `diag2 u v` is $u X$. -/
@[simp, grind =] lemma mobiusNum_diag2 (u v : Rˣ) :
    mobiusNum ↑(Matrix.GeneralLinearGroup.diag2 u v) = C (u : R) * X := by simp [mobiusNum_def]

/-- The fractional linear denominator polynomial of `diag2 u v` is the constant $v$. -/
@[simp, grind =] lemma mobiusDen_diag2 (u v : Rˣ) :
    mobiusDen ↑(Matrix.GeneralLinearGroup.diag2 u v) = C (v : R) := by simp [mobiusDen_def]

/-- The fractional linear numerator polynomial of `trans2 t` is $X + t$. -/
@[simp, grind =] lemma mobiusNum_trans2 (t : R) :
    mobiusNum ↑(Matrix.GeneralLinearGroup.trans2 t) = X + C t := by simp [mobiusNum_def]

/-- The fractional linear denominator polynomial of `trans2 t` is $1$. -/
@[simp, grind =] lemma mobiusDen_trans2 (t : R) :
    mobiusDen ↑(Matrix.GeneralLinearGroup.trans2 t) = (1 : R[X]) := by simp [mobiusDen_def]

/-- Degree-$d$ Möbius conjugation by `Dynamics.swapGL R` swaps and reflects $(p, q)$ when
$\deg p, \deg q \le d$: $\mathcal{C}_d(J, (p, q)) = (\mathcal{R}_d(q), \mathcal{R}_d(p))$. -/
theorem pairMobiusConj_swapGL {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    pairMobiusConj d (Dynamics.swapGL R) (p, q) = (reflect d q, reflect d p) := by
  have href (r : R[X]) (hr : r.natDegree ≤ d) : homComp d r 1 X = reflect d r := by
    ext j; rw [homComp_def, finsetSum_coeff, coeff_reflect]
    by_cases hjd : j ≤ d
    · rw [Finset.sum_eq_single (d - j)]
      · simp [revAt_le hjd, Nat.sub_sub_self hjd, coeff_X_pow]
      · intro i hi _; have := Finset.mem_range.mp hi; simp [coeff_X_pow, show j ≠ d - i by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega))]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [coeff_X_pow, show j ≠ d - i by omega]
  exact Prod.ext
    (by rw [pairMobiusConj_fst, Dynamics.swapGL_inv, Dynamics.mobiusNum_swapGL,
          Dynamics.mobiusDen_swapGL, Dynamics.swapGL_apply_00, Dynamics.swapGL_apply_01,
          href p hp, href q hq]; simp)
    (by rw [pairMobiusConj_snd, Dynamics.swapGL_inv, Dynamics.mobiusNum_swapGL,
          Dynamics.mobiusDen_swapGL, Dynamics.swapGL_apply_10, Dynamics.swapGL_apply_11,
          href p hp, href q hq]; simp)
end BruhatMobius
section FixedPtPoly
variable {R : Type*} [CommRing R]
/-- Affine fixed-point polynomial $H_{p, q}(X) := X q(X) - p(X) \in R[X]$ of $(p, q)$. -/
noncomputable def fixedPtPoly (p q : R[X]) : R[X] := X * q - p

/-- Definitional unfolding of `Polynomial.fixedPtPoly`. -/
lemma fixedPtPoly_def (p q : R[X]) : fixedPtPoly p q = X * q - p := rfl

/-- Evaluation of `Polynomial.fixedPtPoly p q` at $x \in R$. -/
@[simp, grind =] lemma eval_fixedPtPoly (p q : R[X]) (x : R) :
    (fixedPtPoly p q).eval x = x * q.eval x - p.eval x := by simp [fixedPtPoly_def]

/-- Formal derivative of `Polynomial.fixedPtPoly p q`. -/
@[simp, grind =] lemma derivative_fixedPtPoly (p q : R[X]) :
    (fixedPtPoly p q).derivative = q + X * q.derivative - p.derivative := by
  rw [fixedPtPoly_def, derivative_sub, derivative_mul, derivative_X, one_mul]

/-- If $\deg p \le d + 1$ and $\deg q \le d$, then $\deg H_{p, q} \le d + 1$. -/
lemma natDegree_fixedPtPoly_le {d : ℕ} {p q : R[X]} (hp : p.natDegree ≤ d + 1)
    (hq : q.natDegree ≤ d) : (fixedPtPoly p q).natDegree ≤ d + 1 := by
  rw [fixedPtPoly_def]; refine (natDegree_sub_le _ _).trans (max_le ?_ hp)
  exact natDegree_mul_le.trans (by have := natDegree_X_le (R := R); omega)

/-- Scaling $(p, q)$ by $c \in R$ scales `Polynomial.fixedPtPoly p q` by $c$. -/
@[simp, grind =] lemma fixedPtPoly_C_mul (c : R) (p q : R[X]) :
    fixedPtPoly (C c * p) (C c * q) = C c * fixedPtPoly p q := by
  simp only [fixedPtPoly_def]; ring
end FixedPtPoly
/-- For any rational map pair $(p, q)$ of formal degree $d \ge 2$ over a field $K$, $H_{p, q} \neq
0$. -/
theorem IsRationalMapPair.fixedPtPoly_ne_zero {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    {p q : K[X]} (h : IsRationalMapPair d p q) : fixedPtPoly p q ≠ 0 := by
  intro hH; have hp_eq : p = X * q := (sub_eq_zero.mp hH).symm
  obtain ⟨a, b, hab⟩ := hp_eq ▸ h.isCoprime
  have hunit : IsUnit q := .of_mul_eq_one (a * X + b) (by linear_combination hab)
  have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hp1 : p.natDegree = 1 := by
    rw [hp_eq, natDegree_mul X_ne_zero hunit.ne_zero, natDegree_X, hq0]
  have hmax := h.max_natDegree; rw [hp1, hq0] at hmax; omega
end Polynomial

namespace P1
section BruhatTransitivity
variable {K : Type*} [Field K]
/-- The coordinate inversion `Dynamics.swapGL K` maps $\infty$ to `P1.finite 0`. -/
@[simp, grind =] lemma swapGL_smul_infty :
    Dynamics.swapGL K • (P1.infty : P1 K) = P1.finite 0 := by
  rw [smul_infty_of_ne_zero (by simp)]; simp

/-- The coordinate inversion `Dynamics.swapGL K` maps `P1.finite 0` to $\infty$. -/
@[simp, grind =] lemma swapGL_smul_finite_zero :
    Dynamics.swapGL K • P1.finite (0 : K) = P1.infty := smul_finite_of_eq_zero (by simp)

/-- Every translation `trans2 t` fixes $\infty \in \mathbb{P}^1(K)$. -/
@[simp, grind =] lemma trans2_smul_infty (t : K) :
    Matrix.GeneralLinearGroup.trans2 t • (P1.infty : P1 K) = P1.infty :=
  smul_infty_of_eq_zero (by simp)

/-- On affine points, `trans2 t` acts by translation $x \mapsto x + t$. -/
@[simp, grind =] lemma trans2_smul_finite (t x : K) :
    Matrix.GeneralLinearGroup.trans2 t • P1.finite x = P1.finite (x + t) := by
  rw [smul_finite_of_ne_zero (by simp)]; simp

/-- Every diagonal matrix `diag2 u v` fixes $\infty \in \mathbb{P}^1(K)$. -/
@[simp, grind =] lemma diag2_smul_infty (u v : Kˣ) :
    Matrix.GeneralLinearGroup.diag2 u v • (P1.infty : P1 K) = P1.infty :=
  smul_infty_of_eq_zero (by simp)

/-- On affine points, `diag2 u v` acts by scaling $x \mapsto u x / v$. -/
@[simp, grind =] lemma diag2_smul_finite (u v : Kˣ) (x : K) :
    Matrix.GeneralLinearGroup.diag2 u v • P1.finite x = P1.finite ((u : K) * x / (v : K)) := by
  rw [smul_finite_of_ne_zero (by simp [v.ne_zero])]; simp

/-- Transitivity of $\mathrm{GL}_2(K)$ to $\infty \in \mathbb{P}^1(K)$: every $z \in
\mathbb{P}^1(K)$ can be mapped to $\infty$ by some $g \in \mathrm{GL}_2(K)$. -/
theorem exists_gl_smul_eq_infty (z : P1 K) : ∃ g : GL (Fin 2) K, g • z = P1.infty := by
  cases z with
  | infty => exact ⟨1, one_smul _ _⟩
  | finite x => exact ⟨Dynamics.swapGL K * .trans2 (-x), by simp [mul_smul]⟩

/-- Double transitivity of $\mathrm{GL}_2(K)$ on $\mathbb{P}^1(K)$: any two distinct points
$z_1 \neq z_2$ in $\mathbb{P}^1(K)$ can be simultaneously sent to $0$ and $\infty$. -/
theorem exists_gl_smul_pair_zero_infty {z₁ z₂ : P1 K} (hne : z₁ ≠ z₂) :
    ∃ g : GL (Fin 2) K, g • z₁ = P1.finite 0 ∧ g • z₂ = P1.infty := by
  obtain ⟨g₁, hg₁⟩ := exists_gl_smul_eq_infty z₂
  have hz₁' : g₁ • z₁ ≠ P1.infty := fun h ↦ hne (MulAction.injective g₁ (h.trans hg₁.symm))
  cases h1 : g₁ • z₁ with
  | infty => exact absurd h1 hz₁'
  | finite x₁ =>
    exact ⟨Matrix.GeneralLinearGroup.trans2 (-x₁) * g₁,
      by rw [mul_smul, h1, trans2_smul_finite, add_neg_cancel],
      by rw [mul_smul, hg₁, trans2_smul_infty]⟩
end BruhatTransitivity
end P1

namespace Dynamics
namespace RatMap
section ProjectiveMultipliers
open Polynomial
variable {K : Type*} [Field K] {d : ℕ}
/-- Projective fixed-point multiplier $\lambda(f, z) \in K$ of $f = [p : q]_d \in \mathrm{Rat}_d(K)$
at $z \in \mathbb{P}^1(K)$, equal to $(p'(x) q(x) - p(x) q'(x)) / q(x)^2$ at affine $x \in
\mathrm{Fix}(f)$, to $q_{d - 1} / p_d$ at $\infty \in \mathrm{Fix}(f)$, and $0$ outside
$\mathrm{Fix}(f)$. -/
noncomputable def projMultiplier (f : RatMap d K) (z : P1 K) : K :=
  Quotient.liftOn f
    (fun pq ↦ by
      classical
      exact if Polynomial.evalP1 K d pq.val.1 pq.val.2 z = z then match z with
        | P1.finite x => (pq.val.1.derivative.eval x * pq.val.2.eval x -
            pq.val.1.eval x * pq.val.2.derivative.eval x) / (pq.val.2.eval x) ^ 2
        | P1.infty => pq.val.2.coeff (d - 1) / pq.val.1.coeff d
      else 0)
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ by
      classical have hu : (u : K) ≠ 0 := u.ne_zero
      rw [hp, hq, Polynomial.evalP1_C_mul d pq₁.val.1 pq₁.val.2 hu z]; split_ifs with hfix
      · cases z with
        | finite x =>
          simp only [derivative_C_mul, eval_mul, eval_C]
          rw [show (u : K) * pq₁.val.1.derivative.eval x * ((u : K) * pq₁.val.2.eval x) -
              (u : K) * pq₁.val.1.eval x * ((u : K) * pq₁.val.2.derivative.eval x) =
              (u : K) ^ 2 * (pq₁.val.1.derivative.eval x * pq₁.val.2.eval x -
                pq₁.val.1.eval x * pq₁.val.2.derivative.eval x) by ring,
            show ((u : K) * pq₁.val.2.eval x) ^ 2 = (u : K) ^ 2 * (pq₁.val.2.eval x) ^ 2 by ring,
            mul_div_mul_left _ _ (pow_ne_zero 2 hu)]
        | infty => simp only [coeff_C_mul]; exact (mul_div_mul_left _ _ hu).symm
      · rfl

/-- Definitional unfolding of `RatMap.projMultiplier` on a representative pair `[p : q]_d`. -/
lemma projMultiplier_def (p q : K[X]) (h : IsRationalMapPair d p q) (z : P1 K) :
    (mkPair p q h).projMultiplier z = by
      classical
      exact if z ∈ (mkPair p q h).fixedPoints then match z with
        | P1.finite x =>
          (p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / (q.eval x) ^ 2
        | P1.infty => q.coeff (d - 1) / p.coeff d
      else 0 := by
  classical change (if Polynomial.evalP1 K d p q z = z then _ else 0) = _; congr 1

/-- Outside `f.fixedPoints`, `RatMap.projMultiplier` takes the totalized default value `0`. -/
lemma projMultiplier_of_notMem_fixedPoints {f : RatMap d K} {z : P1 K} (hz : z ∉ f.fixedPoints) :
    f.projMultiplier z = 0 := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [projMultiplier_def]; classical exact ite_eq_right hz

/-- Formula for `RatMap.projMultiplier` of `[p : q]_d` at an affine fixed point `P1.finite x`. -/
@[simp, grind =] lemma projMultiplier_mkPair_finite_of_mem {p q : K[X]}
    {h : IsRationalMapPair d p q} {x : K} (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).projMultiplier (P1.finite x) =
      (p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / (q.eval x) ^ 2 := by
  rw [projMultiplier_def]; classical exact ite_eq_left hx

/-- Formula for `RatMap.projMultiplier` of `[p : q]_d` at the fixed point `P1.infty`. -/
@[simp, grind =] lemma projMultiplier_mkPair_infty_of_mem {p q : K[X]}
    {h : IsRationalMapPair d p q} (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).projMultiplier P1.infty = q.coeff (d - 1) / p.coeff d := by
  rw [projMultiplier_def]; classical exact ite_eq_left hinf

/-- A point $z \in \mathbb{P}^1(K)$ is a simple fixed point of $f \in \mathrm{Rat}_d(K)$ if
$z \in \mathrm{Fix}(f)$ and $\lambda(f, z) \neq 1$. -/
def IsSimpleFixedPt (f : RatMap d K) (z : P1 K) : Prop := z ∈ f.fixedPoints ∧ f.projMultiplier z ≠ 1

/-- Definitional unfolding of `Dynamics.RatMap.IsSimpleFixedPt`. -/
lemma isSimpleFixedPt_def (f : RatMap d K) (z : P1 K) :
    f.IsSimpleFixedPt z = (z ∈ f.fixedPoints ∧ f.projMultiplier z ≠ 1) := rfl

/-- Unfolding characterization of `Dynamics.RatMap.IsSimpleFixedPt`. -/
@[simp, grind =] lemma isSimpleFixedPt_iff {f : RatMap d K} {z : P1 K} :
    f.IsSimpleFixedPt z ↔ z ∈ f.fixedPoints ∧ f.projMultiplier z ≠ 1 := Iff.rfl

/-- Every simple fixed point of $f$ belongs to `f.fixedPoints`. -/
lemma IsSimpleFixedPt.mem_fixedPoints {f : RatMap d K} {z : P1 K} (h : f.IsSimpleFixedPt z) :
    z ∈ f.fixedPoints := h.1

/-- Every simple fixed point of $f$ has multiplier $\lambda(f, z) \neq 1$. -/
lemma IsSimpleFixedPt.projMultiplier_ne_one {f : RatMap d K} {z : P1 K} (h : f.IsSimpleFixedPt z) :
    f.projMultiplier z ≠ 1 := h.2

/-- Holomorphic fixed-point index $\iota(f, z) := (1 - \lambda(f, z))^{-1} \in K$. -/
noncomputable def holomorphicIndex (f : RatMap d K) (z : P1 K) : K := (1 - f.projMultiplier z)⁻¹

/-- Evaluation of `Dynamics.RatMap.holomorphicIndex` as $(1 - \lambda(f, z))^{-1}$. -/
@[simp, grind =] lemma holomorphicIndex_apply (f : RatMap d K) (z : P1 K) :
    f.holomorphicIndex z = (1 - f.projMultiplier z)⁻¹ := rfl

/-- At a simple fixed point $z$ of $f$, the denominator $1 - \lambda(f, z)$ is nonzero. -/
lemma IsSimpleFixedPt.one_sub_projMultiplier_ne_zero {f : RatMap d K} {z : P1 K}
    (h : f.IsSimpleFixedPt z) : 1 - f.projMultiplier z ≠ 0 := sub_ne_zero.mpr h.2.symm

/-- At any affine fixed point `P1.finite x ∈ (mkPair p q h).fixedPoints`, $q(x) \neq 0$. -/
lemma eval_right_ne_zero_of_finite_mem_fixedPoints {p q : K[X]} {h : IsRationalMapPair d p q}
    {x : K} (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) : q.eval x ≠ 0 := fun hqx ↦ by
  rw [mem_fixedPoints_iff, evalP1_mkPair, evalP1_finite h.natDegree_left_le h.natDegree_right_le,
    aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, Algebra.algebraMap_self,
    Polynomial.map_id, Polynomial.map_id, hqx, P1.mkHom_zero_right] at hx
  exact P1.infty_ne_finite x hx

/-- An affine point `P1.finite x` lies in `(mkPair p q h).fixedPoints` iff $H_{p, q}(x) = 0$. -/
theorem finite_mem_fixedPoints_mkPair_iff (p q : K[X]) (h : IsRationalMapPair d p q) (x : K) :
    P1.finite x ∈ (mkPair p q h).fixedPoints ↔ (fixedPtPoly p q).eval x = 0 := by
  rw [mem_fixedPoints_iff, evalP1_mkPair, evalP1_finite h.natDegree_left_le h.natDegree_right_le,
    aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, Algebra.algebraMap_self,
    Polynomial.map_id, Polynomial.map_id, eval_fixedPtPoly]
  by_cases hqx : q.eval x = 0
  · rw [hqx, P1.mkHom_zero_right, mul_zero, zero_sub, neg_eq_zero]
    refine ⟨fun hx ↦ absurd hx (P1.infty_ne_finite x), fun hpx ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := h.isCoprime; have h1 := congrArg (eval x) hab; simp [hpx, hqx] at h1
  · rw [P1.mkHom_of_ne_zero _ hqx, P1.finite_inj, div_eq_iff hqx, eq_comm, sub_eq_zero]

/-- At an affine fixed point $x$, $\lambda([p : q]_d, x) = (p'(x) - x q'(x)) / q(x)$. -/
lemma projMultiplier_mkPair_finite_eq_sub_div {p q : K[X]} {h : IsRationalMapPair d p q} {x : K}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).projMultiplier (P1.finite x) =
      (p.derivative.eval x - x * q.derivative.eval x) / q.eval x := by
  have hqx := eval_right_ne_zero_of_finite_mem_fixedPoints hx
  have hev := (finite_mem_fixedPoints_mkPair_iff p q h x).mp hx; rw [eval_fixedPtPoly] at hev
  rw [projMultiplier_mkPair_finite_of_mem hx, (sub_eq_zero.mp hev).symm]; field_simp [hqx]

/-- At an affine fixed point, $H'_{p, q}(x) = q(x)(1 - \lambda([p : q]_d, x))$. -/
theorem eval_derivative_fixedPtPoly_eq {p q : K[X]} {h : IsRationalMapPair d p q} {x : K}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    (fixedPtPoly p q).derivative.eval x =
      q.eval x * (1 - (mkPair p q h).projMultiplier (P1.finite x)) := by
  rw [projMultiplier_mkPair_finite_eq_sub_div hx, derivative_fixedPtPoly]
  simp only [eval_sub, eval_add, eval_mul, eval_X]
  field_simp [eval_right_ne_zero_of_finite_mem_fixedPoints hx]; ring

/-- `P1.finite x` is a simple fixed point of `[p : q]_d` iff $H_{p, q}(x) = 0$ and
$H'_{p, q}(x) \neq 0$. -/
theorem isSimpleFixedPt_mkPair_finite_iff (p q : K[X]) (h : IsRationalMapPair d p q) (x : K) :
    (mkPair p q h).IsSimpleFixedPt (P1.finite x) ↔
      (fixedPtPoly p q).eval x = 0 ∧ (fixedPtPoly p q).derivative.eval x ≠ 0 := by
  rw [isSimpleFixedPt_iff, finite_mem_fixedPoints_mkPair_iff]
  refine ⟨fun ⟨heval, hne⟩ ↦ ⟨heval, ?_⟩, fun ⟨heval, hderiv⟩ ↦ ⟨heval, ?_⟩⟩
  · have hx := (finite_mem_fixedPoints_mkPair_iff p q h x).mpr heval
    rw [eval_derivative_fixedPtPoly_eq hx]
    exact mul_ne_zero (eval_right_ne_zero_of_finite_mem_fixedPoints hx) (sub_ne_zero.mpr hne.symm)
  · have hx := (finite_mem_fixedPoints_mkPair_iff p q h x).mpr heval
    rw [eval_derivative_fixedPtPoly_eq hx] at hderiv; exact fun h1 ↦ hderiv (by simp [h1])

private lemma dvd_sq_iff_eval_and_derivative {H : K[X]} {x : K} :
    (X - C x) ^ 2 ∣ H ↔ H.eval x = 0 ∧ H.derivative.eval x = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by rw [hg, sq, mul_assoc]; simp [derivative_mul], fun ⟨he0, hd0⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr he0)
  have hd : H.derivative.eval x = g.eval x := by
    rw [hg, derivative_mul, derivative_sub, derivative_X, derivative_C]; simp
  obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (hd.symm.trans hd0))
  exact ⟨w, by rw [hg, hw, sq, mul_assoc]⟩

/-- When $H_{p, q} \neq 0$, $x \in K$ has root multiplicity $1$ in $H_{p, q}$ iff `P1.finite x` is
a simple fixed point of `[p : q]_d`. -/
theorem rootMultiplicity_fixedPtPoly_eq_one_iff {p q : K[X]} (h : IsRationalMapPair d p q)
    (hH : fixedPtPoly p q ≠ 0) (x : K) :
    (fixedPtPoly p q).rootMultiplicity x = 1 ↔ (mkPair p q h).IsSimpleFixedPt (P1.finite x) := by
  rw [isSimpleFixedPt_mkPair_finite_iff, Nat.eq_iff_le_and_ge, rootMultiplicity_le_iff hH,
    le_rootMultiplicity_iff hH, pow_one, dvd_iff_isRoot, IsRoot.def, dvd_sq_iff_eval_and_derivative]
  tauto

/-- $\infty \in \mathrm{Fix}([p : q]_d)$ iff $q_d = 0$. -/
theorem infty_mem_fixedPoints_mkPair_iff (p q : K[X]) (h : IsRationalMapPair d p q) :
    P1.infty ∈ (mkPair p q h).fixedPoints ↔ q.coeff d = 0 := by
  rw [mem_fixedPoints_iff, evalP1_mkPair, evalP1_infty, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply]; by_cases hqd : q.coeff d = 0 <;> simp [hqd]

/-- If $\infty \in \mathrm{Fix}([p : q]_d)$, then $p_d \neq 0$. -/
lemma coeff_left_ne_zero_of_infty_mem_fixedPoints {p q : K[X]} {h : IsRationalMapPair d p q}
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) : p.coeff d ≠ 0 :=
  h.coeff_ne_zero.resolve_right (not_not.mpr ((infty_mem_fixedPoints_mkPair_iff p q h).mp hinf))

/-- When $d \ge 1$ and $\infty \in \mathrm{Fix}([p : q]_d)$, $[X^d] H_{p, q} = p_d (\lambda([p :
q]_d, \infty) - 1)$. -/
theorem coeff_fixedPtPoly_eq_of_infty_mem_fixedPoints {p q : K[X]} (hd : 1 ≤ d)
    {h : IsRationalMapPair d p q} (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    (fixedPtPoly p q).coeff d = p.coeff d * ((mkPair p q h).projMultiplier P1.infty - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [projMultiplier_mkPair_infty_of_mem hinf, fixedPtPoly_def, coeff_sub, coeff_X_mul,
    Nat.add_sub_cancel]; field_simp [coeff_left_ne_zero_of_infty_mem_fixedPoints hinf]

private lemma natDegree_fixedPtPoly_le_of_coeff_right_eq_zero {p q : K[X]}
    (h : IsRationalMapPair d p q) (hqd : q.coeff d = 0) : (fixedPtPoly p q).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [fixedPtPoly_def, coeff_sub, coeff_X_mul]
  have hpm := coeff_eq_zero_of_natDegree_lt (h.natDegree_left_le.trans_lt hn)
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
  · simp [hqd, hpm]
  · simp [coeff_eq_zero_of_natDegree_lt (h.natDegree_right_le.trans_lt hlt), hpm]

/-- When $d \ge 1$ and $\infty \in \mathrm{Fix}([p : q]_d)$, $\deg H_{p, q} = d$ iff $\lambda([p :
q]_d, \infty) \neq 1$. -/
theorem natDegree_fixedPtPoly_eq_iff_projMultiplier_infty_ne_one {p q : K[X]} (hd : 1 ≤ d)
    {h : IsRationalMapPair d p q} (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    (fixedPtPoly p q).natDegree = d ↔ (mkPair p q h).projMultiplier P1.infty ≠ 1 := by
  have hdeg_le := natDegree_fixedPtPoly_le_of_coeff_right_eq_zero h
    ((infty_mem_fixedPoints_mkPair_iff p q h).mp hinf)
  have hcoeff := coeff_fixedPtPoly_eq_of_infty_mem_fixedPoints hd hinf
  refine ⟨fun hdeg hmul ↦ ?_, fun hmul ↦ le_antisymm hdeg_le (le_natDegree_of_ne_zero ?_)⟩
  · have hc0 : (fixedPtPoly p q).coeff d = 0 := by rw [hcoeff, hmul, sub_self, mul_zero]
    have hH0 : fixedPtPoly p q = 0 := by
      by_contra hH0; exact leadingCoeff_ne_zero.mpr hH0 (by rw [leadingCoeff, hdeg, hc0])
    rw [hH0, natDegree_zero] at hdeg; omega
  · rw [hcoeff]
    exact mul_ne_zero (coeff_left_ne_zero_of_infty_mem_fixedPoints hinf) (sub_ne_zero.mpr hmul)

private lemma wronskian_pairMobiusConj (hd : 1 ≤ d) (g : GL (Fin 2) K) {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (pairMobiusConj d g (p, q)).1.wronskian (pairMobiusConj d g (p, q)).2 =
      homComp (2 * d - 2) (p.wronskian q)
        (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K))
        (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)) := by
  have hl (M : Matrix (Fin 2) (Fin 2) K) (a b : K[X]) :
      (pairLeftAct M (a, b)).1.wronskian (pairLeftAct M (a, b)).2 = C M.det * a.wronskian b := by
    rw [pairLeftAct_fst, pairLeftAct_snd, Matrix.det_fin_two, wronskian, wronskian]
    simp only [derivative_add, derivative_C_mul, C_sub, C_mul]; ring
  have hm (M : Matrix (Fin 2) (Fin 2) K) : (mobiusDen M).wronskian (mobiusNum M) = C M.det := by
    rw [mobiusNum_def, mobiusDen_def, Matrix.det_fin_two, wronskian]
    simp only [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero,
      C_sub, C_mul]; ring
  have hdet : (g : Matrix (Fin 2) (Fin 2) K).det * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [pairMobiusConj_def, hl, pairRightComp_fst, pairRightComp_snd, wronskian_homComp hd hp hq, hm,
    mul_comm (homComp _ _ _ _), ← mul_assoc, ← C_mul, hdet, C_1, one_mul]

private lemma eval_homComp_div {m : ℕ} {r A B : K[X]} (hr : r.natDegree ≤ m) {y : K}
    (hB : B.eval y ≠ 0) :
    (homComp m r A B).eval y = (B.eval y) ^ m * r.eval (A.eval y / B.eval y) := by
  conv_rhs => rw [r.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr)]
  rw [homComp_def, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_pow]
  rw [show B.eval y ^ m = B.eval y ^ i * B.eval y ^ (m - i) by
    rw [← pow_add, Nat.add_sub_of_le hi_le], ← mul_assoc]; field_simp [pow_ne_zero i hB]

private lemma projMultiplier_gl_smul_finite_finite (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    {x y : K} (hgy : g • P1.finite x = P1.finite y) :
    (g • f).projMultiplier (P1.finite y) = f.projMultiplier (P1.finite x) := by
  induction f using RatMap.induction_on with | mk p q h =>
  by_cases hz : P1.finite x ∈ (mkPair p q h).fixedPoints
  · have hgz : P1.finite y ∈ (g • mkPair p q h).fixedPoints := by
      rw [← hgy, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hz
    rw [gl_smul_mkPair] at hgz ⊢
    rw [projMultiplier_mkPair_finite_of_mem hgz, projMultiplier_mkPair_finite_of_mem hz]
    have hgy' : g⁻¹ • P1.finite y = P1.finite x := by rw [← hgy, inv_smul_smul]
    let A := mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)
    let B := mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)
    have hB_eval : B.eval y = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 0 * y +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 1 := by simp [B, mobiusDen_def]
    have hA_eval : A.eval y = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 0 * y +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 1 := by simp [A, mobiusNum_def]
    have hBy0 : B.eval y ≠ 0 := fun h0 ↦ P1.infty_ne_finite x
      ((P1.smul_finite_of_eq_zero (hB_eval ▸ h0)).symm.trans hgy')
    have hAB : A.eval y / B.eval y = x := P1.finite_inj.mp
      (by rw [← hgy', P1.smul_finite_of_ne_zero (hB_eval ▸ hBy0), hA_eval, hB_eval])
    have hAg : g 1 0 * x + g 1 1 ≠ 0 := fun h0 ↦ P1.infty_ne_finite y
      ((P1.smul_finite_of_eq_zero h0).symm.trans hgy)
    have hprod_one : (g 1 0 * x + g 1 1) * B.eval y = 1 := by
      have hmul : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) * (g : Matrix (Fin 2) (Fin 2) K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne'
        (by decide : (0 : Fin 2) ≠ 1)] at h10 h11
      rw [hB_eval, P1.finite_inj.mp (hgy.symm.trans (P1.smul_finite_of_ne_zero hAg))]
      field_simp [hAg]; linear_combination x * h10 + h11
    have hpqx := (sub_eq_zero.mp (eval_fixedPtPoly p q x ▸
      (finite_mem_fixedPoints_mkPair_iff p q h x).mp hz)).symm
    have hq_conj : (pairMobiusConj d g (p, q)).2.eval y = (B.eval y) ^ (d - 1) * q.eval x := by
      rw [pairMobiusConj_snd, eval_add, eval_mul, eval_mul, eval_C, eval_C,
        eval_homComp_div h.natDegree_left_le hBy0, eval_homComp_div h.natDegree_right_le hBy0,
        hAB, hpqx]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_sub_cancel, pow_succ (B.eval y)]
      linear_combination (B.eval y) ^ k * q.eval x * hprod_one
    have hwr (a b : K[X]) (w : K) : a.derivative.eval w * b.eval w -
        a.eval w * b.derivative.eval w = -(wronskian a b).eval w := by
      rw [wronskian]; simp only [eval_sub, eval_mul]; ring
    rw [hwr, hwr, wronskian_pairMobiusConj hd g h.natDegree_left_le h.natDegree_right_le,
      eval_homComp_div (natDegree_wronskian_le hd h.natDegree_left_le h.natDegree_right_le) hBy0,
      hAB, hq_conj]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [Nat.add_sub_cancel, show 2 * (k + 1) - 2 = k * 2 by omega, mul_pow, ← pow_mul, neg_div,
      neg_div, mul_div_mul_left _ _ (pow_ne_zero _ hBy0)]
  · rw [projMultiplier_of_notMem_fixedPoints
      (by rw [← hgy, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]; exact hz),
      projMultiplier_of_notMem_fixedPoints hz]

private lemma projMultiplier_swapGL_infty (hd : 1 ≤ d) (f : RatMap d K) :
    (swapGL K • f).projMultiplier (P1.finite 0) = f.projMultiplier P1.infty := by
  induction f using RatMap.induction_on with | mk p q h =>
  by_cases hz : P1.infty ∈ (mkPair p q h).fixedPoints
  · have hgz : P1.finite 0 ∈ (swapGL K • mkPair p q h).fixedPoints := by
      rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hz
    have hpq := pairMobiusConj_swapGL h.natDegree_left_le h.natDegree_right_le
    rw [gl_smul_mkPair] at hgz ⊢
    rw [projMultiplier_mkPair_finite_eq_sub_div hgz, projMultiplier_mkPair_infty_of_mem hz,
      congrArg Prod.fst hpq, congrArg Prod.snd hpq, zero_mul, sub_zero, eval_zero_reflect,
      ← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one,
      coeff_reflect, revAt_le hd]
  · rw [projMultiplier_of_notMem_fixedPoints
      (by rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]; exact hz),
      projMultiplier_of_notMem_fixedPoints hz]

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.projMultiplier` for $d \ge 1$. -/
@[simp] theorem projMultiplier_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    (z : P1 K) : (g • f).projMultiplier (g • z) = f.projMultiplier z := by
  have heq0 (w : P1 K) : ∃ h : GL (Fin 2) K, h • w = P1.finite 0 := by
    cases w with
    | infty => exact ⟨swapGL K, P1.swapGL_smul_infty⟩
    | finite x => exact ⟨Matrix.GeneralLinearGroup.trans2 (-x), by simp⟩
  have h0 (h : GL (Fin 2) K) (f₀ : RatMap d K) (w : P1 K) (hw : h • w = P1.finite 0) :
      (h • f₀).projMultiplier (P1.finite 0) = f₀.projMultiplier w := by
    cases w with
    | finite x => exact projMultiplier_gl_smul_finite_finite hd h f₀ hw
    | infty =>
      have hj : (h * swapGL K) • P1.finite (0 : K) = P1.finite 0 := by
        rw [mul_smul, P1.swapGL_smul_finite_zero, hw]
      have h1 := projMultiplier_gl_smul_finite_finite hd (h * swapGL K) (swapGL K • f₀) hj
      rw [← mul_smul, mul_assoc, swapGL_mul_self, mul_one, projMultiplier_swapGL_infty hd f₀] at h1
      exact h1
  obtain ⟨h₁, hh₁⟩ := heq0 z; obtain ⟨h₂, hh₂⟩ := heq0 (g • z)
  rw [← h0 h₂ (g • f) (g • z) hh₂, ← h0 h₁ f z hh₁]
  have hact : (h₂ * g * h₁⁻¹) • (h₁ • f) = h₂ • (g • f) := by
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
  have hpt : (h₂ * g * h₁⁻¹) • P1.finite (0 : K) = P1.finite 0 := by
    calc (h₂ * g * h₁⁻¹) • P1.finite (0 : K)
        = (h₂ * g) • (h₁⁻¹ • (h₁ • z)) := by rw [← mul_smul, hh₁]
      _ = P1.finite 0 := by rw [inv_smul_smul, mul_smul, hh₂]
  rw [← hact]; exact projMultiplier_gl_smul_finite_finite hd (h₂ * g * h₁⁻¹) (h₁ • f) hpt

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.projMultiplier` for $d \ge 1$. -/
@[simp] theorem projMultiplier_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).projMultiplier (γ • z) = f.projMultiplier z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ projMultiplier_gl_smul hd g f z

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.IsSimpleFixedPt` for $d \ge 1$. -/
theorem isSimpleFixedPt_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    (z : P1 K) : (g • f).IsSimpleFixedPt (g • z) ↔ f.IsSimpleFixedPt z := by
  rw [isSimpleFixedPt_iff, isSimpleFixedPt_iff, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff,
    projMultiplier_gl_smul hd]

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.IsSimpleFixedPt` for $d \ge 1$. -/
theorem isSimpleFixedPt_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).IsSimpleFixedPt (γ • z) ↔ f.IsSimpleFixedPt z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ isSimpleFixedPt_gl_smul hd g f z

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.holomorphicIndex` for $d \ge 1$. -/
theorem holomorphicIndex_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    (z : P1 K) : (g • f).holomorphicIndex (g • z) = f.holomorphicIndex z := by
  simp [projMultiplier_gl_smul hd]

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.holomorphicIndex` for $d \ge 1$. -/
theorem holomorphicIndex_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).holomorphicIndex (γ • z) = f.holomorphicIndex z := by simp [projMultiplier_smul hd]
end ProjectiveMultipliers
section NormedFieldBridge
open Polynomial
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}
/-- Over a nontrivially normed field $\mathbb{K}$, at any affine fixed point
`P1.finite x ∈ (mkPair p q h).fixedPoints`, $w \mapsto p(w) / q(w)$ has derivative
`(mkPair p q h).projMultiplier (P1.finite x)` at $x$. -/
theorem hasDerivAt_div_projMultiplier {p q : 𝕜[X]} {h : IsRationalMapPair d p q} {x : 𝕜}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    HasDerivAt (fun w : 𝕜 ↦ p.eval w / q.eval w)
      ((mkPair p q h).projMultiplier (P1.finite x)) x := by
  rw [projMultiplier_mkPair_finite_of_mem hx]
  exact (p.hasDerivAt x).div (q.hasDerivAt x) (eval_right_ne_zero_of_finite_mem_fixedPoints hx)

/-- Over a nontrivially normed field $\mathbb{K}$, `Dynamics.fixedPtMultiplier` of
$w \mapsto p(w) / q(w)$ at an affine fixed point equals `RatMap.projMultiplier`. -/
theorem fixedPtMultiplier_div_eq_projMultiplier {p q : 𝕜[X]} {h : IsRationalMapPair d p q}
    {x : 𝕜} (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    Dynamics.fixedPtMultiplier (fun w : 𝕜 ↦ p.eval w / q.eval w) x =
      (mkPair p q h).projMultiplier (P1.finite x) := by
  rw [Dynamics.fixedPtMultiplier_apply, (hasDerivAt_div_projMultiplier hx).deriv]
end NormedFieldBridge
section HolomorphicIndexTheorem
open Polynomial
variable {K : Type*} [Field K] {d : ℕ}
private lemma eq_C_leadingCoeff_mul_prod_of_card_roots {H : K[X]} (hH0 : H ≠ 0) {S : Finset K}
    (hdeg : H.natDegree ≤ S.card) (hroots : ∀ x ∈ S, H.eval x = 0) :
    H.natDegree = S.card ∧ H = C H.leadingCoeff * ∏ x ∈ S, (X - C x) ∧
      ∀ x ∈ S, H.derivative.eval x ≠ 0 := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x)) ∣ H := Finset.prod_dvd_of_coprime
    (fun x _ y _ hne ↦ pairwise_coprime_X_sub_C Function.injective_id hne)
    fun x hx ↦ dvd_iff_isRoot.mpr (IsRoot.def.mpr (hroots x hx))
  have hfac : H = C H.leadingCoeff * ∏ x ∈ S, (X - C x) :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (monic_prod_of_monic S _ fun x _ ↦ monic_X_sub_C x) hdvd (by simpa using hdeg)
  have hdeg_eq : H.natDegree = S.card := by
    conv_lhs => rw [hfac]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hH0)]; simp
  refine ⟨hdeg_eq, hfac, fun x hx ↦ ?_⟩
  have hnod : Lagrange.nodal S id = ∏ y ∈ S, (X - C y) := rfl
  have hd : H.derivative = C H.leadingCoeff * (Lagrange.nodal S id).derivative := by
    conv_lhs => rw [hfac, ← hnod]; rw [derivative_C_mul]
  have hev := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : K → K)) hx
  rw [Lagrange.eval_nodal] at hev
  change (Lagrange.nodal S id).derivative.eval x = ∏ y ∈ S.erase x, (x - y) at hev
  rw [hd, eval_mul, eval_C, hev]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hH0) (Finset.prod_ne_zero_iff.mpr fun y hy ↦
    sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)

private lemma lagrange_sum_inv_derivative {S : Finset K} {H q : K[X]} (hH0 : H ≠ 0)
    (hq : q.natDegree < S.card) (hH : H = C H.leadingCoeff * ∏ x ∈ S, (X - C x)) :
    H.leadingCoeff * (∑ x ∈ S, q.eval x / H.derivative.eval x) = q.coeff (S.card - 1) := by
  classical
  have hlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH0
  have hnod : Lagrange.nodal S id = ∏ x ∈ S, (X - C x) := rfl
  have hdeg : q.degree < S.card := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  rw [Lagrange.coeff_eq_sum Function.injective_id.injOn hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hd : H.derivative = C H.leadingCoeff * (Lagrange.nodal S id).derivative := by
    conv_lhs => rw [hH, ← hnod]; rw [derivative_C_mul]
  have hev := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : K → K)) hx
  rw [Lagrange.eval_nodal] at hev
  have hderiv : H.derivative.eval x = H.leadingCoeff * ∏ y ∈ S.erase x, (x - y) := by
    rw [hd, eval_mul, eval_C]; exact congrArg (H.leadingCoeff * ·) hev
  rw [hderiv, ← mul_div_assoc, mul_div_mul_left _ _ hlc]; rfl

private lemma fixedPoints_eq_univ_of_fixedPtPoly_eq_zero {p q : K[X]} (h : IsRationalMapPair d p q)
    (hH0 : fixedPtPoly p q = 0) : d = 1 ∧ (mkPair p q h).fixedPoints = Set.univ := by
  have hp_eq : p = X * q := (sub_eq_zero.mp hH0).symm
  obtain ⟨a, b, hab⟩ := hp_eq ▸ h.isCoprime
  have hunit : IsUnit q := .of_mul_eq_one (a * X + b) (by linear_combination hab)
  have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hp1 : p.natDegree = 1 := by
    rw [hp_eq, natDegree_mul X_ne_zero hunit.ne_zero, natDegree_X, hq0]
  have hd1 : d = 1 := by have hmax := h.max_natDegree; rw [hp1, hq0] at hmax; omega
  subst hd1; refine ⟨rfl, Set.eq_univ_of_forall fun z ↦ ?_⟩; cases z with
  | finite x => rw [finite_mem_fixedPoints_mkPair_iff, hH0, eval_zero]
  | infty => rw [infty_mem_fixedPoints_mkPair_iff]; exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma finite_and_ncard_le_of_fixedPtPoly_ne_zero {p q : K[X]} (h : IsRationalMapPair d p q)
    (hH0 : fixedPtPoly p q ≠ 0) :
    (mkPair p q h).fixedPoints.Finite ∧ (mkPair p q h).fixedPoints.ncard ≤ d + 1 := by
  classical
  let Rfin : Finset K := (fixedPtPoly p q).roots.toFinset
  have hcard_R : Rfin.card ≤ (fixedPtPoly p q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  by_cases hinf : P1.infty ∈ (mkPair p q h).fixedPoints
  · have hdeg_le := natDegree_fixedPtPoly_le_of_coeff_right_eq_zero h
      ((infty_mem_fixedPoints_mkPair_iff p q h).mp hinf)
    let T : Finset (P1 K) := insert P1.infty (Rfin.image P1.finite)
    have hsub : (mkPair p q h).fixedPoints ⊆ (T : Set (P1 K)) := fun z hz ↦ by
      cases z with
      | infty => exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      | finite x => exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Multiset.mem_toFinset.mpr ((mem_roots hH0).mpr
            ((finite_mem_fixedPoints_mkPair_iff p q h x).mp hz)))))
    exact ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans (by
      simpa using (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (hcard_R.trans hdeg_le)) 1))⟩
  · have hdeg_le :=
      natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le
    let T : Finset (P1 K) := Rfin.image P1.finite
    have hsub : (mkPair p q h).fixedPoints ⊆ (T : Set (P1 K)) := fun z hz ↦ by
      cases z with
      | infty => exact absurd hz hinf
      | finite x => exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Multiset.mem_toFinset.mpr ((mem_roots hH0).mpr
            ((finite_mem_fixedPoints_mkPair_iff p q h x).mp hz))))
    exact ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans (by
      simpa using Finset.card_image_le.trans (hcard_R.trans hdeg_le))⟩

private lemma fixedPtPoly_ne_zero_of_finite_ncard_eq {p q : K[X]} (h : IsRationalMapPair d p q)
    (hfin : (mkPair p q h).fixedPoints.Finite)
    (hcard : (mkPair p q h).fixedPoints.ncard = d + 1) : fixedPtPoly p q ≠ 0 := fun hH0 ↦ by
  obtain ⟨rfl, huniv⟩ := fixedPoints_eq_univ_of_fixedPtPoly_eq_zero h hH0
  rw [huniv] at hfin hcard; classical
  let T : Finset (P1 K) := {P1.finite 0, P1.finite 1, P1.infty}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hle : 3 ≤ (Set.univ : Set (P1 K)).ncard := by
    simpa [hT_card] using Set.ncard_le_ncard (Set.subset_univ (T : Set (P1 K))) hfin
  omega

/-- For $f = [p : q]_d \in \mathrm{Rat}_d(K)$, $\mathrm{Fix}(f)$ is finite of cardinality $d + 1$
iff $H_{p, q} \neq 0$ and $\mathrm{Fix}(f)$ is finite of cardinality $\ge d + 1$. -/
theorem finite_and_ncard_fixedPoints_eq_iff {p q : K[X]} (h : IsRationalMapPair d p q) :
    ((mkPair p q h).fixedPoints.Finite ∧ (mkPair p q h).fixedPoints.ncard = d + 1) ↔
      (fixedPtPoly p q ≠ 0 ∧ (mkPair p q h).fixedPoints.Finite ∧
        d + 1 ≤ (mkPair p q h).fixedPoints.ncard) :=
  ⟨fun ⟨hfin, hcard⟩ ↦
      ⟨fixedPtPoly_ne_zero_of_finite_ncard_eq h hfin hcard, hfin, hcard.symm.le⟩,
    fun ⟨hH0, hfin, hge⟩ ↦
      ⟨hfin, le_antisymm (finite_and_ncard_le_of_fixedPtPoly_ne_zero h hH0).2 hge⟩⟩

/-- When $d \ge 2$, `f.fixedPoints` is unconditionally finite with $|\mathrm{Fix}(f)| \le d + 1$. -/
theorem finite_fixedPoints_of_two_le (hd : 2 ≤ d) (f : RatMap d K) :
    f.fixedPoints.Finite ∧ f.fixedPoints.ncard ≤ d + 1 :=
  RatMap.induction_on f fun _ _ h ↦
    finite_and_ncard_le_of_fixedPtPoly_ne_zero h (h.fixedPtPoly_ne_zero hd)

private theorem isSimpleFixedPt_and_sum_holomorphicIndex_eq_one (hd : 1 ≤ d) {f : RatMap d K}
    {S : Finset (P1 K)} (hS : (S : Set (P1 K)) = f.fixedPoints) (hcard : S.card = d + 1) :
    (∀ z ∈ S, f.IsSimpleFixedPt z) ∧ ∑ z ∈ S, f.holomorphicIndex z = 1 := by
  classical
  induction f using RatMap.induction_on with | mk p q h =>
  have hH0 := fixedPtPoly_ne_zero_of_finite_ncard_eq h (hS ▸ S.finite_toSet)
    (by rw [← hS, Set.ncard_coe_finset, hcard])
  let Sfin : Finset K := S.biUnion fun | P1.finite x => {x} | P1.infty => ∅
  have hmem_Sfin (x : K) : x ∈ Sfin ↔ P1.finite x ∈ S := by
    simp only [Sfin, Finset.mem_biUnion]
    refine ⟨fun ⟨z, hzS, hxz⟩ ↦ ?_, fun hx ↦ ⟨P1.finite x, hx, Finset.mem_singleton_self x⟩⟩
    cases z with
    | finite y => rw [Finset.mem_singleton.mp hxz]; exact hzS
    | infty => simp at hxz
  have hroots : ∀ x ∈ Sfin, (fixedPtPoly p q).eval x = 0 := fun x hx ↦
    (finite_mem_fixedPoints_mkPair_iff p q h x).mp (hS ▸ Finset.mem_coe.mpr ((hmem_Sfin x).mp hx))
  have hterm : ∀ x ∈ Sfin, (mkPair p q h).holomorphicIndex (P1.finite x) =
      q.eval x / (fixedPtPoly p q).derivative.eval x := fun x hx ↦ by
    have hxf := (finite_mem_fixedPoints_mkPair_iff p q h x).mpr (hroots x hx)
    rw [holomorphicIndex_apply, eval_derivative_fixedPtPoly_eq hxf, div_mul_eq_div_div,
      div_self (eval_right_ne_zero_of_finite_mem_fixedPoints hxf), one_div]
  by_cases hinf : P1.infty ∈ S
  · have hinf_fix : P1.infty ∈ (mkPair p q h).fixedPoints := hS ▸ Finset.mem_coe.mpr hinf
    have hqd := (infty_mem_fixedPoints_mkPair_iff p q h).mp hinf_fix
    have hpd := coeff_left_ne_zero_of_infty_mem_fixedPoints hinf_fix
    have hS_eq : S = insert P1.infty (Sfin.image P1.finite) := by
      ext z; cases z <;> simp [hinf, hmem_Sfin]
    have hcard_Sfin : Sfin.card = d := by
      have hc := congrArg Finset.card hS_eq
      rw [hcard, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ P1.finite_injective] at hc; omega
    obtain ⟨hdeg_H, hfac_H, hderiv_ne⟩ := eq_C_leadingCoeff_mul_prod_of_card_roots hH0
      (hcard_Sfin.symm ▸ natDegree_fixedPtPoly_le_of_coeff_right_eq_zero h hqd) hroots
    have hdeg_H_d : (fixedPtPoly p q).natDegree = d := hdeg_H.trans hcard_Sfin
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · cases z with
      | infty => exact ⟨hinf_fix,
          (natDegree_fixedPtPoly_eq_iff_projMultiplier_infty_ne_one hd hinf_fix).mp hdeg_H_d⟩
      | finite x =>
        exact (isSimpleFixedPt_mkPair_finite_iff p q h x).mpr
          ⟨hroots x ((hmem_Sfin x).mpr hz), hderiv_ne x ((hmem_Sfin x).mpr hz)⟩
    · have hq_lt : q.natDegree < Sfin.card := by
        rw [hcard_Sfin]; refine lt_of_le_of_ne h.natDegree_right_le fun hqd_eq ↦ ?_
        have hq0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, natDegree_zero] at hqd_eq; omega
        exact leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, hqd_eq, hqd])
      have hlag := lagrange_sum_inv_derivative hH0 hq_lt hfac_H
      have hlc_H : (fixedPtPoly p q).leadingCoeff = q.coeff (d - 1) - p.coeff d := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
        rw [leadingCoeff, hdeg_H_d, fixedPtPoly_def, coeff_sub, coeff_X_mul, Nat.add_sub_cancel]
      have hlc_ne : q.coeff (d - 1) - p.coeff d ≠ 0 := hlc_H ▸ leadingCoeff_ne_zero.mpr hH0
      rw [hS_eq, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ heq ↦ P1.finite_injective heq),
        show (mkPair p q h).holomorphicIndex P1.infty =
          -p.coeff d / (q.coeff (d - 1) - p.coeff d) by
            rw [holomorphicIndex_apply, projMultiplier_mkPair_infty_of_mem hinf_fix,
              inv_eq_iff_eq_inv, inv_div]; field_simp [hpd, hlc_ne]; ring,
        show ∑ x ∈ Sfin, (mkPair p q h).holomorphicIndex (P1.finite x) =
          q.coeff (d - 1) / (q.coeff (d - 1) - p.coeff d) by
            rw [Finset.sum_congr rfl hterm, eq_div_iff hlc_ne, mul_comm, ← hlc_H, hlag, hcard_Sfin],
        ← add_div, div_eq_one_iff_eq hlc_ne]; ring
  · have hqd : q.coeff d ≠ 0 := mt (infty_mem_fixedPoints_mkPair_iff p q h).mpr
      (fun hfix ↦ hinf (Finset.mem_coe.mp (hS.symm ▸ hfix)))
    have hS_eq : S = Sfin.image P1.finite := by ext z; cases z <;> simp [hinf, hmem_Sfin]
    have hcard_Sfin : Sfin.card = d + 1 := by
      have hc := congrArg Finset.card hS_eq
      rw [hcard, Finset.card_image_of_injective _ P1.finite_injective] at hc; exact hc.symm
    obtain ⟨hdeg_H, hfac_H, hderiv_ne⟩ := eq_C_leadingCoeff_mul_prod_of_card_roots hH0
      (hcard_Sfin.symm ▸ natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d))
        h.natDegree_right_le) hroots
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · cases z with
      | infty => exact absurd hz hinf
      | finite x =>
        exact (isSimpleFixedPt_mkPair_finite_iff p q h x).mpr
          ⟨hroots x ((hmem_Sfin x).mpr hz), hderiv_ne x ((hmem_Sfin x).mpr hz)⟩
    · have hq_lt : q.natDegree < Sfin.card := by
        rw [hcard_Sfin]; exact Nat.lt_succ_of_le h.natDegree_right_le
      have hlag := lagrange_sum_inv_derivative hH0 hq_lt hfac_H
      have hlc_H : (fixedPtPoly p q).leadingCoeff = q.coeff d := by
        rw [leadingCoeff, hdeg_H, hcard_Sfin, fixedPtPoly_def, coeff_sub, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.natDegree_left_le), sub_zero]
      rw [hS_eq, Finset.sum_image (fun _ _ _ _ heq ↦ P1.finite_injective heq),
        Finset.sum_congr rfl hterm]; apply mul_left_cancel₀ hqd
      rw [mul_one, ← hlc_H, hlag, hcard_Sfin, Nat.add_sub_cancel, hlc_H]

/-- Whenever $1 \le d$ and $S$ equals `f.fixedPoints` with $|S| = d + 1$, every $z \in S$ is a
simple fixed point of $f$. -/
theorem isSimpleFixedPt_of_card_fixedPoints (hd : 1 ≤ d) {f : RatMap d K} {S : Finset (P1 K)}
    (hS : (S : Set (P1 K)) = f.fixedPoints) (hcard : S.card = d + 1) {z : P1 K} (hz : z ∈ S) :
    f.IsSimpleFixedPt z := (isSimpleFixedPt_and_sum_holomorphicIndex_eq_one hd hS hcard).1 z hz

/-- Non-parabolic guard: when `(S : Set (P1 K)) = f.fixedPoints` and $|S| = d + 1$ ($d \ge 1$),
every $z \in S$ has $\lambda(f, z) \neq 1$. -/
theorem projMultiplier_ne_one_of_card_fixedPoints (hd : 1 ≤ d) {f : RatMap d K} {S : Finset (P1 K)}
    (hS : (S : Set (P1 K)) = f.fixedPoints) (hcard : S.card = d + 1) {z : P1 K} (hz : z ∈ S) :
    f.projMultiplier z ≠ 1 :=
  (isSimpleFixedPt_of_card_fixedPoints hd hS hcard hz).projMultiplier_ne_one

/-- Rational holomorphic fixed-point index formula (`Finset` form): if $1 \le d$ and
`f.fixedPoints` equals $S$ with $|S| = d + 1$, then $\sum_{z \in S} \iota(f, z) = 1$. -/
theorem sum_holomorphicIndex_eq_one (hd : 1 ≤ d) {f : RatMap d K} {S : Finset (P1 K)}
    (hS : (S : Set (P1 K)) = f.fixedPoints) (hcard : S.card = d + 1) :
    ∑ z ∈ S, f.holomorphicIndex z = 1 :=
  (isSimpleFixedPt_and_sum_holomorphicIndex_eq_one hd hS hcard).2

/-- Whenever $1 \le d$ and `f.fixedPoints` is finite of `ncard` equal to $d + 1$, every
$z \in f.fixedPoints$ satisfies `f.IsSimpleFixedPt z`. -/
theorem isSimpleFixedPt_of_ncard_fixedPoints (hd : 1 ≤ d) {f : RatMap d K}
    (hf : f.fixedPoints.Finite) (hcard : f.fixedPoints.ncard = d + 1) {z : P1 K}
    (hz : z ∈ f.fixedPoints) : f.IsSimpleFixedPt z :=
  isSimpleFixedPt_of_card_fixedPoints hd hf.coe_toFinset
    ((Set.ncard_eq_toFinset_card _ hf).symm.trans hcard) (hf.mem_toFinset.mpr hz)

/-- Rational holomorphic fixed-point index formula (`Set.Finite.toFinset` form): if $1 \le d$ and
`f.fixedPoints` is finite of cardinality $d + 1$, then $\sum_{z \in \mathrm{Fix}(f)} \iota(f, z) =
1$. -/
theorem sum_toFinset_holomorphicIndex_eq_one (hd : 1 ≤ d) {f : RatMap d K}
    (hf : f.fixedPoints.Finite) (hcard : f.fixedPoints.ncard = d + 1) :
    ∑ z ∈ hf.toFinset, f.holomorphicIndex z = 1 :=
  sum_holomorphicIndex_eq_one hd hf.coe_toFinset
    ((Set.ncard_eq_toFinset_card _ hf).symm.trans hcard)

/-- Over an algebraically closed field $K$ for $d \ge 2$, every fixed point of
$f \in \mathrm{Rat}_d(K)$ is simple ($\lambda(f, z) \neq 1$) iff $|\mathrm{Fix}(f)| = d + 1$. -/
theorem forall_projMultiplier_ne_one_iff_ncard_fixedPoints [IsAlgClosed K] (hd : 2 ≤ d)
    (f : RatMap d K) :
    (∀ z ∈ f.fixedPoints, f.projMultiplier z ≠ 1) ↔ f.fixedPoints.ncard = d + 1 := by
  have hfin := (finite_fixedPoints_of_two_le hd f).1
  refine ⟨fun hsimp ↦ ?_, fun hcard z hz ↦
    (isSimpleFixedPt_of_ncard_fixedPoints (by omega) hfin hcard hz).projMultiplier_ne_one⟩
  classical
  induction f using RatMap.induction_on with | mk p q h =>
  have hH0 := h.fixedPtPoly_ne_zero hd; have hsplits := IsAlgClosed.splits (fixedPtPoly p q)
  have hnodup : (fixedPtPoly p q).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro x; rw [count_roots]
    by_cases hx0 : (fixedPtPoly p q).eval x = 0
    · have hxf := (finite_mem_fixedPoints_mkPair_iff p q h x).mpr hx0
      exact ((rootMultiplicity_fixedPtPoly_eq_one_iff h hH0 x).mpr ⟨hxf, hsimp _ hxf⟩).le
    · rw [rootMultiplicity_eq_zero (mt IsRoot.def.mp hx0)]; exact Nat.zero_le 1
  let Rfin : Finset K := (fixedPtPoly p q).roots.toFinset
  have hcard_R : Rfin.card = (fixedPtPoly p q).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots]
  by_cases hinf : P1.infty ∈ (mkPair p q h).fixedPoints
  · have hdeg_d :=
      (natDegree_fixedPtPoly_eq_iff_projMultiplier_infty_ne_one (by omega) hinf).mpr (hsimp _ hinf)
    let S : Finset (P1 K) := insert P1.infty (Rfin.image P1.finite)
    have hS_eq : (S : Set (P1 K)) = (mkPair p q h).fixedPoints := by
      ext z; cases z with
      | infty => simp [S, hinf]
      | finite x =>
        rw [Finset.mem_coe, finite_mem_fixedPoints_mkPair_iff]
        simp [S, Rfin, mem_roots hH0, IsRoot.def]
    rw [← hS_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ P1.finite_injective, hcard_R, hdeg_d]
  · have hdeg_d1 : (fixedPtPoly p q).natDegree = d + 1 := le_antisymm
        (natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le)
        (le_natDegree_of_ne_zero (by
          rw [fixedPtPoly_def, coeff_sub, coeff_X_mul,
            coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.natDegree_left_le), sub_zero]
          exact mt (infty_mem_fixedPoints_mkPair_iff p q h).mpr hinf))
    let S : Finset (P1 K) := Rfin.image P1.finite
    have hS_eq : (S : Set (P1 K)) = (mkPair p q h).fixedPoints := by
      ext z; cases z with
      | infty => simp [S, hinf]
      | finite x =>
        rw [Finset.mem_coe, finite_mem_fixedPoints_mkPair_iff]
        simp [S, Rfin, mem_roots hH0, IsRoot.def]
    rw [← hS_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ P1.finite_injective,
      hcard_R, hdeg_d1]
end HolomorphicIndexTheorem
end RatMap
section SimpleFixedPtWitnesses
open Polynomial
/-- Positive witness: `0` is a simple fixed point of `[X^2 : 1]_2` over $\mathbb{Q}$. -/
theorem isSimpleFixedPt_ratMapSq_zero : ratMapSq.IsSimpleFixedPt (P1.finite 0) := by
  have hsq : ratMapSq = RatMap.mkPair (X ^ 2) 1 isRationalMapPair_X_sq_one := rfl
  rw [hsq, RatMap.isSimpleFixedPt_mkPair_finite_iff, eval_fixedPtPoly, derivative_fixedPtPoly]; simp

/-- Non-vacuity witness that `[X^2 : 1]_2` over $\mathbb{Q}$ admits a simple fixed point. -/
lemma exists_isSimpleFixedPt_ratMapSq : ∃ z : P1 ℚ, ratMapSq.IsSimpleFixedPt z :=
  ⟨P1.finite 0, isSimpleFixedPt_ratMapSq_zero⟩

/-- Negative witness: `0` is a parabolic fixed point ($\lambda = 1$) of `[X^2 + X : 1]_2` over
$\mathbb{Q}$, hence not a simple fixed point. -/
theorem not_isSimpleFixedPt_ratMapSqAddX_zero : ¬ ratMapSqAddX.IsSimpleFixedPt (P1.finite 0) := by
  have hsqx : ratMapSqAddX = RatMap.mkPair (X ^ 2 + X) 1 isRationalMapPair_X_sq_add_X_one := rfl
  rw [hsqx, RatMap.isSimpleFixedPt_mkPair_finite_iff, derivative_fixedPtPoly]; simp

/-- Non-tautology witness: `[X^2 + X : 1]_2` over $\mathbb{Q}$ has a non-simple fixed point. -/
lemma exists_not_isSimpleFixedPt_ratMapSqAddX :
    ∃ z ∈ ratMapSqAddX.fixedPoints, ¬ ratMapSqAddX.IsSimpleFixedPt z := by
  have hsqx : ratMapSqAddX = RatMap.mkPair (X ^ 2 + X) 1 isRationalMapPair_X_sq_add_X_one := rfl
  refine ⟨P1.finite 0, ?_, not_isSimpleFixedPt_ratMapSqAddX_zero⟩
  rw [hsqx, RatMap.finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; simp
end SimpleFixedPtWitnesses
end Dynamics
