module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.Contour.ResidueAtInfty
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Generalized Rational Hermite Contour Integral Formulas

This module develops the complex-analytic theory of rational Hermite contour integral error
formulas (Walsh, Gonchar, Stahl) for rational interpolants $p / q$ of a holomorphic function
$f : U \to \mathbb{C}$ on an open set $U \subseteq \mathbb{C}$:

1. **Nodal polynomials and generalized Hermite weights**:
   `Complex.nodalPolyComplex ζ` ($\prod_k (X - \zeta_k)$) and
   `Complex.hermiteWeight ζ q q₂ z` ($\omega_\zeta(z) / (q(z) q_2(z))$), with degree, root, and
   specialization identities.
2. **Vanishing exterior integrals and removable-singularity factorization**:
   `Complex.contourIntegral_rational_eq_zero_of_natDegree_add_two_le` (vanishing of
   $\int_\gamma P / Q$ when $\deg P + 2 \le \deg Q$ and $\gamma$ winds once around all roots of
   $Q$, proved via cycle comparison with a large circle and `TauCeti.Contour.residueAtInfty`) and
   `Complex.exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq` (iterative `dslope`
   factorization of holomorphic functions vanishing at distinct nodes).
3. **Master Hermite formula and specializations**:
   `Complex.sub_rational_eq_contourIntegral_hermiteWeight` (the general $(M+1)$-point companion
   polynomial formula for $\deg p + \deg q_2 \le M$), its simple-node form
   `Complex.sub_rational_eq_contourIntegral_hermite_simple`, the classical $(n+1)$-point formula
   `Complex.sub_rational_eq_contourIntegral_hermite_n_plus_one` ($q_2 = 1$), Stahl's $(2n+1)$-point
   formula with squared denominator `Complex.sub_rational_eq_contourIntegral_hermite_two_n_plus_one`
   ($q_2 = q$), circular contour specializations, and a concrete nontrivial Stahl witness.

## Main declarations

* `Complex.nodalPolyComplex`, `Complex.hermiteWeight`, `Complex.natDegree_nodalPolyComplex`,
  `Complex.nodalPolyComplex_eval`, `Complex.nodalPolyComplex_eval_ne_zero`,
  `Complex.hermiteWeight_eq_div_sq`: nodal polynomial and rational Hermite weight API.
* `Complex.contourIntegral_rational_eq_zero_of_natDegree_add_two_le`: vanishing contour integral of
  strictly proper rational functions enclosing all poles.
* `Complex.exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq`: holomorphic factorization by
  the nodal polynomial at distinct zeros.
* `Complex.sub_rational_eq_contourIntegral_hermiteWeight`: master $(M+1)$-point rational Hermite
  contour integral error formula.
* `Complex.sub_rational_eq_contourIntegral_hermite_simple`,
  `Complex.sub_rational_eq_contourIntegral_hermite_n_plus_one`,
  `Complex.sub_rational_eq_contourIntegral_hermite_two_n_plus_one`: simple-node, classical
  $(n+1)$-point, and Stahl's $(2n+1)$-point formulas.
* `Complex.sub_rational_eq_circleIntegral_hermiteWeight`,
  `Complex.sub_rational_eq_circleIntegral_hermite_two_n_plus_one`,
  `Complex.stahl_two_n_plus_one_witness`: circular specializations and nontrivial concrete witness.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Real

namespace Complex

/-! ### 1. Nodal Polynomial and Generalized Hermite Weight -/

section NodalAndWeight

/-- The monic **nodal polynomial** $\omega_\zeta(X) = \prod_k (X - \zeta_k)$ associated with a
finite tuple of complex interpolation nodes `ζ : Fin m → ℂ`. -/
noncomputable def nodalPolyComplex {m : ℕ} (ζ : Fin m → ℂ) : ℂ[X] :=
  ∏ k : Fin m, (X - C (ζ k))

/-- Definitional formula for `Complex.nodalPolyComplex`. -/
theorem nodalPolyComplex_def {m : ℕ} (ζ : Fin m → ℂ) :
    nodalPolyComplex ζ = ∏ k : Fin m, (X - C (ζ k)) :=
  rfl

/-- The nodal polynomial `nodalPolyComplex ζ` is monic. -/
theorem nodalPolyComplex_monic {m : ℕ} (ζ : Fin m → ℂ) : (nodalPolyComplex ζ).Monic := by
  rw [nodalPolyComplex_def]
  exact monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζ k)

/-- The nodal polynomial `nodalPolyComplex ζ` is nonzero for every node tuple `ζ`. -/
@[simp] theorem nodalPolyComplex_ne_zero {m : ℕ} (ζ : Fin m → ℂ) :
    nodalPolyComplex ζ ≠ 0 :=
  (nodalPolyComplex_monic ζ).ne_zero

/-- The degree `natDegree` of `nodalPolyComplex ζ` equals the number of nodes `m`. -/
@[simp] theorem natDegree_nodalPolyComplex {m : ℕ} (ζ : Fin m → ℂ) :
    (nodalPolyComplex ζ).natDegree = m := by
  rw [nodalPolyComplex_def, natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζ k)]
  simp

/-- Evaluation of `nodalPolyComplex ζ` at `z : ℂ` as the product `∏ k, (z - ζ k)`. -/
@[simp] theorem nodalPolyComplex_eval {m : ℕ} (ζ : Fin m → ℂ) (z : ℂ) :
    (nodalPolyComplex ζ).eval z = ∏ k : Fin m, (z - ζ k) := by
  rw [nodalPolyComplex_def, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- A complex number `z` is a root of `nodalPolyComplex ζ` if and only if `z = ζ k` for some
index `k`. -/
theorem nodalPolyComplex_eval_eq_zero_iff {m : ℕ} (ζ : Fin m → ℂ) (z : ℂ) :
    (nodalPolyComplex ζ).eval z = 0 ↔ ∃ k : Fin m, z = ζ k := by
  rw [nodalPolyComplex_eval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- If `z` avoids every node `ζ k`, then `(nodalPolyComplex ζ).eval z ≠ 0`. -/
theorem nodalPolyComplex_eval_ne_zero {m : ℕ} {ζ : Fin m → ℂ} {z : ℂ} (hz : ∀ k, z ≠ ζ k) :
    (nodalPolyComplex ζ).eval z ≠ 0 := by
  intro h
  rw [nodalPolyComplex_eval_eq_zero_iff] at h
  obtain ⟨k, rfl⟩ := h
  exact hz k rfl

/-- The **generalized rational Hermite weight**
$W_{\zeta, q, q_2}(z) = \omega_\zeta(z) / (q(z) q_2(z))$. -/
noncomputable def hermiteWeight {m : ℕ} (ζ : Fin m → ℂ) (q q₂ : ℂ[X]) (z : ℂ) : ℂ :=
  (nodalPolyComplex ζ).eval z / (q.eval z * q₂.eval z)

/-- Definitional formula for `Complex.hermiteWeight`. -/
theorem hermiteWeight_def {m : ℕ} (ζ : Fin m → ℂ) (q q₂ : ℂ[X]) (z : ℂ) :
    hermiteWeight ζ q q₂ z = (nodalPolyComplex ζ).eval z / (q.eval z * q₂.eval z) :=
  rfl

/-- Specialization of `hermiteWeight` when the companion polynomial is `q₂ = 1`. -/
@[simp] theorem hermiteWeight_one_right {m : ℕ} (ζ : Fin m → ℂ) (q : ℂ[X]) (z : ℂ) :
    hermiteWeight ζ q 1 z = (nodalPolyComplex ζ).eval z / q.eval z := by
  rw [hermiteWeight_def, eval_one, mul_one]

/-- Specialization of `hermiteWeight` when the companion polynomial equals `q`, giving the
squared-denominator weight $\omega_\zeta(z) / q(z)^2$. -/
@[simp] theorem hermiteWeight_eq_div_sq {m : ℕ} (ζ : Fin m → ℂ) (q : ℂ[X]) (z : ℂ) :
    hermiteWeight ζ q q z = (nodalPolyComplex ζ).eval z / (q.eval z) ^ 2 := by
  rw [hermiteWeight_def, sq]

end NodalAndWeight

/-! ### 2. Vanishing Contour Integral of Strictly Proper Rational Functions -/

section ProperRationalVanishing

/-- **Vanishing contour integral of strictly proper rational functions.** If `P, Q : ℂ[X]` satisfy
`Q ≠ 0` and `P.natDegree + 2 ≤ Q.natDegree`, and `γ` is a closed piecewise-`C¹` curve avoiding all
roots of `Q` and having generalized winding number `1` about every root of `Q`, then
`∫ t in a..b, deriv γ t • (P.eval (γ t) / Q.eval (γ t)) = 0`. -/
theorem contourIntegral_rational_eq_zero_of_natDegree_add_two_le {P Q : ℂ[X]}
    (hdeg : P.natDegree + 2 ≤ Q.natDegree) (hQ : Q ≠ 0) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hQ_off : ∀ t ∈ uIcc a b, Q.eval (γ t) ≠ 0)
    (hwind : ∀ w : ℂ, Q.eval w = 0 → TauCeti.Contour.windingNumber γ a b w = 1) :
    ∫ t in a..b, deriv γ t • (P.eval (γ t) / Q.eval (γ t)) = 0 := by
  classical
  let g : ℂ → ℂ := fun z ↦ P.eval z / Q.eval z
  let K : Set ℂ := {w : ℂ | Q.eval w = 0}
  have hK_closed : IsClosed K := isClosed_eq Q.continuous continuous_const
  have hK_eq : K = (Q.roots.toFinset : Set ℂ) := by
    ext w
    simp [K, Polynomial.mem_roots hQ]
  have hK_bdd : IsBounded K := hK_eq ▸ Q.roots.toFinset.finite_toSet.isBounded
  obtain ⟨r, hr0, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ w ∈ K, ‖w‖ ≤ r := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK_bdd
    exact ⟨max M 0, le_max_right _ _, fun w hw ↦ (hM w hw).trans (le_max_left _ _)⟩
  let R : ℝ := r + 1
  have hrR : r < R := by linarith
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hg_diff : DifferentiableOn ℂ g (univ \ K) := by
    intro w hw
    have hwQ : Q.eval w ≠ 0 := fun h ↦ hw.2 h
    exact ((P.differentiableAt).div (Q.differentiableAt) hwQ).differentiableWithinAt
  have hγ_ac := hγ.absolutelyContinuousOnInterval
  let C := FreeAddCommGroup.of
    (TauCeti.Contour.AbsolutelyContinuousClosedCurve.of γ hγ_ac hclosed)
  let D := TauCeti.Contour.circleCycle 0 R
  have hC_in : TauCeti.Contour.Cycle.IsIn C (univ \ K) :=
    (TauCeti.Contour.Cycle.isIn_of_raw_iff γ hγ_ac hclosed (univ \ K)).2
      fun t ht ↦ ⟨trivial, hQ_off t ht⟩
  have hD_in : TauCeti.Contour.Cycle.IsIn D (univ \ K) := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
    intro w hw
    have hnorm : ‖w‖ = R := by simpa [abs_of_pos hR_pos] using hw
    refine ⟨trivial, fun hwK ↦ ?_⟩
    have hle := hrK w hwK
    linarith
  have hCD : ∀ w ∈ K,
      TauCeti.Contour.Cycle.windingNumber w C = TauCeti.Contour.Cycle.windingNumber w D := by
    intro w hw
    have hdist : dist w 0 < R := by
      rw [dist_zero_right]
      exact (hrK w hw).trans_lt hrR
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdist,
      hwind w hw]
  have hint_eq := TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ hK_closed
    hg_diff hC_in hD_in (TauCeti.Contour.Cycle.isNullHomologous_univ C)
    (TauCeti.Contour.Cycle.isNullHomologous_univ D) hCD
  rw [TauCeti.Contour.Cycle.integral_of_raw, TauCeti.Contour.Cycle.integral_circleCycle] at hint_eq
  have hg_ext : DifferentiableOn ℂ g {z : ℂ | r < ‖z‖} :=
    hg_diff.mono fun z (hz : r < ‖z‖) ↦ ⟨trivial, fun hzK ↦ not_le_of_gt hz (hrK z hzK)⟩
  have hbdd : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖z ^ 2 * g z‖ ≤ M := by
    by_cases hP : P = 0
    · refine ⟨0, Eventually.of_forall fun z ↦ ?_⟩
      simp [g, hP]
    · have hXP_deg : (X ^ 2 * P).degree ≤ Q.degree := by
        have hXP_ne : X ^ 2 * P ≠ 0 := mul_ne_zero (pow_ne_zero 2 X_ne_zero) hP
        rw [degree_eq_natDegree hXP_ne, degree_eq_natDegree hQ]
        norm_cast
        rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hP, natDegree_X_pow]
        omega
      obtain ⟨M, hM⟩ := (isBigO_cobounded_of_degree_le hXP_deg).bound
      refine ⟨max M 0, ?_⟩
      filter_upwards [hM] with z hz
      by_cases hzQ : Q.eval z = 0
      · simp [g, hzQ]
      · have heq : z ^ 2 * g z = (X ^ 2 * P).eval z / Q.eval z := by
          simp [g, eval_mul, eval_pow, eval_X, mul_div_assoc']
        rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hzQ)]
        have h1 : ‖(X ^ 2 * P).eval z‖ ≤ M * ‖Q.eval z‖ := by
          simpa [Real.norm_eq_abs] using hz
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))
  obtain ⟨hg_infty, hres⟩ :=
    TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le
      hr0 hg_ext hbdd
  have hcirc :=
    TauCeti.Contour.circleIntegral_eq_neg_two_pi_I_mul_residueAtInfty hr0 hrR hg_ext hg_infty
  rw [hres, mul_zero] at hcirc
  exact hint_eq.trans hcirc

end ProperRationalVanishing

/-! ### 3. Removable-Singularity Factorization at Distinct Nodes -/

section NodalFactorization

/-- **Nodal factorization of holomorphic functions.** If `g : ℂ → ℂ` is holomorphic on an open set
`U` and vanishes at pairwise distinct nodes `ζ : Fin m → ℂ` lying in `U`, then `g` factors
holomorphically across `U` as `g w = (nodalPolyComplex ζ).eval w * h w`. -/
theorem exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {m : ℕ} {ζ : Fin m → ℂ}
    (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U) (hzero : ∀ k, g (ζ k) = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ w ∈ U, g w = (nodalPolyComplex ζ).eval w * h w := by
  induction m with
  | zero =>
    refine ⟨g, hg, fun w _ ↦ by simp⟩
  | succ m ih =>
    let ζ' : Fin m → ℂ := fun k ↦ ζ k.castSucc
    let a : ℂ := ζ (Fin.last m)
    have hζ'_inj : Function.Injective ζ' := hζ_inj.comp (Fin.castSucc_injective m)
    obtain ⟨h₀, hh₀_diff, hh₀_eq⟩ :=
      ih hζ'_inj (fun k ↦ hζU k.castSucc) (fun k ↦ hzero k.castSucc)
    have ha_ne : ∀ k : Fin m, a ≠ ζ' k := fun k h ↦
      (Fin.castSucc_lt_last k).ne' (hζ_inj h)
    have hωa : (nodalPolyComplex ζ').eval a ≠ 0 := nodalPolyComplex_eval_ne_zero ha_ne
    have hh₀_zero : h₀ a = 0 := by
      have hg_a := hh₀_eq a (hζU (Fin.last m))
      rw [hzero (Fin.last m), eq_comm, mul_eq_zero] at hg_a
      exact hg_a.resolve_left hωa
    refine ⟨dslope h₀ a, (differentiableOn_dslope (hU.mem_nhds (hζU (Fin.last m)))).mpr hh₀_diff,
      fun w hw ↦ ?_⟩
    have hd : h₀ w = (w - a) * dslope h₀ a w := by
      simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hh₀_zero w).symm
    rw [hh₀_eq w hw, hd]
    simp only [nodalPolyComplex_eval, Fin.prod_univ_castSucc, ζ', a]
    ring

end NodalFactorization

/-! ### 4. Master Generalized Rational Hermite Integral Formula -/

section MasterFormula

/-- **Master generalized `(M + 1)`-point rational Hermite contour integral formula.** Let
`U : Set ℂ` be open, let `γ` be a closed piecewise-`C¹` curve in `U` that is null-homologous in `U`,
and let `f : ℂ → ℂ`, `p, q, q₂ : ℂ[X]`, and `ζ : Fin (M + 1) → ℂ` satisfy
`p.natDegree + q₂.natDegree ≤ M`, winding number `1` about every node `ζ k` (with `γ` avoiding
every `ζ k`), and the nodal factorization
`f w * q.eval w - p.eval w = (nodalPolyComplex ζ).eval w * h w` for a function `h`
holomorphic on `U`. Then at every point `z ∈ U` off `γ` with winding number `1` and
`q.eval z ≠ 0`, `q₂.eval z ≠ 0`, `f z - p.eval z / q.eval z` equals the `(2πi)⁻¹`-normalized
contour integral of
`(hermiteWeight ζ q q₂ z / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z))`. -/
theorem sub_rational_eq_contourIntegral_hermiteWeight {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {M : ℕ} {ζ : Fin (M + 1) → ℂ} {p q q₂ : ℂ[X]}
    (hdeg : p.natDegree + q₂.natDegree ≤ M)
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    (hfactor : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w ∈ U, f w * q.eval w - p.eval w = (nodalPolyComplex ζ).eval w * h w)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) (hq₂z : q₂.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          ((hermiteWeight ζ q q₂ z / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z))) := by
  obtain ⟨h, hh_diff, hh_eq⟩ := hfactor
  let Wz : ℂ := hermiteWeight ζ q q₂ z
  let P : ℂ[X] := p * q₂
  let Q : ℂ[X] := nodalPolyComplex ζ * (X - C z)
  have hQ_ne : Q ≠ 0 := mul_ne_zero (nodalPolyComplex_ne_zero ζ) (X_sub_C_ne_zero z)
  have hQ_deg : Q.natDegree = M + 2 := by
    rw [natDegree_mul (nodalPolyComplex_ne_zero ζ) (X_sub_C_ne_zero z),
      natDegree_nodalPolyComplex, natDegree_X_sub_C]
  have hPQ_deg : P.natDegree + 2 ≤ Q.natDegree := by
    rw [hQ_deg]
    exact Nat.add_le_add_right (natDegree_mul_le.trans hdeg) 2
  have hQ_off : ∀ t ∈ uIcc a b, Q.eval (γ t) ≠ 0 := by
    intro t ht
    rw [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (nodalPolyComplex_eval_ne_zero fun k ↦ hoff_ζ k t ht)
      (sub_ne_zero.mpr (hz_off t ht))
  have hQ_wind : ∀ w : ℂ, Q.eval w = 0 → TauCeti.Contour.windingNumber γ a b w = 1 := by
    intro w hw
    rw [eval_mul, mul_eq_zero, nodalPolyComplex_eval_eq_zero_iff, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hw
    rcases hw with ⟨k, rfl⟩ | rfl
    · exact hwind_ζ k
    · exact hwind_z
  have hvanish :
      ∫ t in a..b, deriv γ t • (P.eval (γ t) / Q.eval (γ t)) = 0 :=
    contourIntegral_rational_eq_zero_of_natDegree_add_two_le hPQ_deg hQ_ne hγ hclosed hQ_off hQ_wind
  let g : ℂ → ℂ := fun w ↦ h w * q₂.eval w
  have hg_diff : DifferentiableOn ℂ g U :=
    hh_diff.mul q₂.differentiable.differentiableOn
  have hγ_ac := hγ.absolutelyContinuousOnInterval
  have hcauchy :
      ∫ t in a..b, deriv γ t • (g (γ t) / (γ t - z)) =
        2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber γ a b z * g z :=
    TauCeti.Contour.cauchyIntegralFormula_nullHomologous hU hg_diff hγ_ac hγU hclosed hnull hz_off
  rw [hwind_z, mul_one] at hcauchy
  have hsplit : ∀ t ∈ uIcc a b,
      deriv γ t • ((Wz / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z))) =
        Wz • (deriv γ t • (P.eval (γ t) / Q.eval (γ t))) +
        Wz • (deriv γ t • (g (γ t) / (γ t - z))) := by
    intro t ht
    have hω : (nodalPolyComplex ζ).eval (γ t) ≠ 0 :=
      nodalPolyComplex_eval_ne_zero fun k ↦ hoff_ζ k t ht
    have htz : γ t - z ≠ 0 := sub_ne_zero.mpr (hz_off t ht)
    have hfq := hh_eq (γ t) (hγU t ht)
    have hfq' : f (γ t) * q.eval (γ t) = p.eval (γ t) + (nodalPolyComplex ζ).eval (γ t) * h (γ t) :=
      eq_add_of_sub_eq' hfq
    have hterm : (Wz / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z)) =
        Wz * (P.eval (γ t) / Q.eval (γ t) + g (γ t) / (γ t - z)) := by
      rw [hermiteWeight_def, div_div_eq_mul_div, mul_div_assoc]
      calc
        Wz * ((q.eval (γ t) * q₂.eval (γ t)) / (nodalPolyComplex ζ).eval (γ t)) *
            (f (γ t) / (γ t - z))
            = Wz * ((f (γ t) * q.eval (γ t)) * q₂.eval (γ t) /
                ((nodalPolyComplex ζ).eval (γ t) * (γ t - z))) := by
              field_simp [hω, htz]
        _ = Wz * ((p.eval (γ t) + (nodalPolyComplex ζ).eval (γ t) * h (γ t)) * q₂.eval (γ t) /
                ((nodalPolyComplex ζ).eval (γ t) * (γ t - z))) := by rw [hfq']
        _ = Wz * (P.eval (γ t) / Q.eval (γ t) + g (γ t) / (γ t - z)) := by
          congr 1
          simp only [P, Q, g, eval_mul, eval_sub, eval_X, eval_C]
          field_simp [hω, htz]
    rw [hterm]
    simp only [smul_eq_mul]
    ring
  have hint_P :
      IntervalIntegrable (fun t ↦ deriv γ t • (P.eval (γ t) / Q.eval (γ t))) volume a b := by
    refine hγ_ac.intervalIntegrable_deriv_smul_comp_of_mapsTo
      (f := fun w ↦ P.eval w / Q.eval w) (s := {w : ℂ | Q.eval w ≠ 0}) ?_ hQ_off
    exact P.continuous.continuousOn.div Q.continuous.continuousOn fun _ hw ↦ hw
  have hint_g : IntervalIntegrable (fun t ↦ deriv γ t • (g (γ t) / (γ t - z))) volume a b := by
    refine hγ_ac.intervalIntegrable_deriv_smul_comp_of_mapsTo
      (f := fun w ↦ g w / (w - z)) (s := U \ {z}) ?_ (fun t ht ↦ ⟨hγU t ht, hz_off t ht⟩)
    exact (hg_diff.continuousOn.mono sdiff_subset).div
      (continuous_id.sub continuous_const).continuousOn fun _ hw ↦ sub_ne_zero.mpr hw.2
  have hint_eq :
      (∫ t in a..b, deriv γ t • ((Wz / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z)))) =
        Wz • (∫ t in a..b, deriv γ t • (P.eval (γ t) / Q.eval (γ t))) +
        Wz • (∫ t in a..b, deriv γ t • (g (γ t) / (γ t - z))) := by
    calc
      ∫ t in a..b, deriv γ t • ((Wz / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z)))
          = ∫ t in a..b, (Wz • (deriv γ t • (P.eval (γ t) / Q.eval (γ t))) +
              Wz • (deriv γ t • (g (γ t) / (γ t - z)))) :=
            intervalIntegral.integral_congr hsplit
      _ = (∫ t in a..b, Wz • (deriv γ t • (P.eval (γ t) / Q.eval (γ t)))) +
            (∫ t in a..b, Wz • (deriv γ t • (g (γ t) / (γ t - z)))) :=
          intervalIntegral.integral_add (hint_P.smul Wz) (hint_g.smul Wz)
      _ = Wz • (∫ t in a..b, deriv γ t • (P.eval (γ t) / Q.eval (γ t))) +
            Wz • (∫ t in a..b, deriv γ t • (g (γ t) / (γ t - z))) := by
          rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  change f z - p.eval z / q.eval z =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t in a..b, deriv γ t • ((Wz / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z)))
  rw [hint_eq, hvanish, smul_zero, zero_add, hcauchy, smul_eq_mul]
  have hfz : f z - p.eval z / q.eval z =
      (nodalPolyComplex ζ).eval z * h z / q.eval z := by
    rw [← hh_eq z hzU]
    field_simp [hqz]
  rw [hfz]
  dsimp only [Wz, g]
  rw [hermiteWeight_def]
  field_simp [hpi, hqz, hq₂z]

end MasterFormula

/-! ### 5. Simple-Node, `(n+1)`-Point, Stahl `(2n+1)`-Point, and Circle Specializations -/

section Specializations

/-- **Simple-node rational Hermite contour integral formula.** When the interpolation nodes
`ζ : Fin (M + 1) → ℂ` are pairwise distinct inside `U` and satisfy the pointwise Hermite
interpolation condition `f (ζ k) * q.eval (ζ k) = p.eval (ζ k)`, the nodal factorization holds
automatically by `exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq`, yielding the
`(M + 1)`-point error formula. -/
theorem sub_rational_eq_contourIntegral_hermite_simple {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {M : ℕ} {ζ : Fin (M + 1) → ℂ} (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U)
    {p q q₂ : ℂ[X]} (hdeg : p.natDegree + q₂.natDegree ≤ M)
    (hinterp : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k))
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) (hq₂z : q₂.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          ((hermiteWeight ζ q q₂ z / hermiteWeight ζ q q₂ (γ t)) * (f (γ t) / (γ t - z))) := by
  have hg_diff : DifferentiableOn ℂ (fun w ↦ f w * q.eval w - p.eval w) U :=
    (hf.mul q.differentiable.differentiableOn).sub p.differentiable.differentiableOn
  have hg_zero : ∀ k, f (ζ k) * q.eval (ζ k) - p.eval (ζ k) = 0 :=
    fun k ↦ sub_eq_zero.mpr (hinterp k)
  have hfactor := exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq hU hg_diff
    hζ_inj hζU hg_zero
  exact sub_rational_eq_contourIntegral_hermiteWeight hU hγ hγU hclosed hnull hdeg
    hwind_ζ hoff_ζ hfactor hzU hz_off hwind_z hqz hq₂z

/-- **Classical `(n + 1)`-point rational Hermite integral formula** (Walsh–Gonchar), obtained by
setting `M = n` and `q₂ = 1` in `sub_rational_eq_contourIntegral_hermite_simple`. -/
theorem sub_rational_eq_contourIntegral_hermite_n_plus_one {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (n + 1) → ℂ} (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hinterp : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k))
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          (((nodalPolyComplex ζ).eval z / q.eval z) /
            ((nodalPolyComplex ζ).eval (γ t) / q.eval (γ t)) * (f (γ t) / (γ t - z))) := by
  simpa only [hermiteWeight_one_right] using
    sub_rational_eq_contourIntegral_hermite_simple hU hf hγ hγU hclosed hnull hζ_inj hζU
      (q₂ := 1) (by simpa using hp) hinterp hwind_ζ hoff_ζ hzU hz_off hwind_z hqz
      (by simp)

/-- **Stahl's `(2n + 1)`-point rational Hermite integral formula** with squared denominator,
obtained by setting `M = 2 * n` and `q₂ = q` in `sub_rational_eq_contourIntegral_hermite_simple`. -/
theorem sub_rational_eq_contourIntegral_hermite_two_n_plus_one {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ} (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hinterp : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k))
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          (((nodalPolyComplex ζ).eval z / (q.eval z) ^ 2) /
            ((nodalPolyComplex ζ).eval (γ t) / (q.eval (γ t)) ^ 2) * (f (γ t) / (γ t - z))) := by
  simpa only [hermiteWeight_eq_div_sq] using
    sub_rational_eq_contourIntegral_hermite_simple hU hf hγ hγU hclosed hnull hζ_inj hζU
      (q₂ := q) (by omega) hinterp hwind_ζ hoff_ζ hzU hz_off hwind_z hqz hqz

private lemma isPiecewiseC1On_circleMap (c : ℂ) (R : ℝ) :
    TauCeti.IsPiecewiseC1On (circleMap c R) 0 (2 * Real.pi) :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap c R).contDiffOn

private lemma isNullHomologous_circleMap_of_closedBall_subset {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hsub : closedBall c R ⊆ U) :
    TauCeti.Contour.IsNullHomologous (circleMap c R) 0 (2 * Real.pi) U := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro w hwU
  have hlt : R < dist w c := by
    by_contra hle
    exact hwU (hsub (mem_closedBall.mpr (not_lt.mp hle)))
  exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hR hlt

/-- **Circle specialization of the generalized `(M + 1)`-point Hermite formula.** For an open
neighborhood `U` of `closedBall c R` (`0 < R`), nodes `ζ` inside `ball c R`, a factorization
`f w * q.eval w - p.eval w = (nodalPolyComplex ζ).eval w * h w` with `h` holomorphic on `U`, and
`z ∈ ball c R` with `q.eval z ≠ 0`, `q₂.eval z ≠ 0`, the error `f z - p.eval z / q.eval z` is
given by the counterclockwise circle integral over `C(c, R)`. -/
theorem sub_rational_eq_circleIntegral_hermiteWeight {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ U) {M : ℕ} {ζ : Fin (M + 1) → ℂ} (hζ_ball : ∀ k, ζ k ∈ ball c R)
    {p q q₂ : ℂ[X]} (hdeg : p.natDegree + q₂.natDegree ≤ M)
    (hfactor : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w ∈ U, f w * q.eval w - p.eval w = (nodalPolyComplex ζ).eval w * h w)
    {z : ℂ} (hz_ball : z ∈ ball c R) (hqz : q.eval z ≠ 0) (hq₂z : q₂.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(c, R), (hermiteWeight ζ q q₂ z / hermiteWeight ζ q q₂ w) * (f w / (w - z)) := by
  have hγU : ∀ t ∈ uIcc 0 (2 * Real.pi), circleMap c R t ∈ U :=
    fun t _ ↦ hsub (circleMap_mem_closedBall c hR.le t)
  have hclosed : circleMap c R 0 = circleMap c R (2 * Real.pi) := by
    simpa using (periodic_circleMap c R 0).symm
  have hwind_ζ : ∀ k,
      TauCeti.Contour.windingNumber (circleMap c R) 0 (2 * Real.pi) (ζ k) = 1 :=
    fun k ↦ TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp (hζ_ball k))
  have hoff_ζ : ∀ k, ∀ t ∈ uIcc 0 (2 * Real.pi), circleMap c R t ≠ ζ k :=
    fun k t _ ↦ circleMap_ne_mem_ball (hζ_ball k) t
  have hz_off : ∀ t ∈ uIcc 0 (2 * Real.pi), circleMap c R t ≠ z :=
    fun t _ ↦ circleMap_ne_mem_ball hz_ball t
  have hwind_z : TauCeti.Contour.windingNumber (circleMap c R) 0 (2 * Real.pi) z = 1 :=
    TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp hz_ball)
  exact sub_rational_eq_contourIntegral_hermiteWeight hU (isPiecewiseC1On_circleMap c R)
    hγU hclosed (isNullHomologous_circleMap_of_closedBall_subset hR.le hsub) hdeg hwind_ζ hoff_ζ
    hfactor (hsub (ball_subset_closedBall hz_ball)) hz_off hwind_z hqz hq₂z

/-- **Circle specialization of Stahl's `(2n + 1)`-point Hermite integral formula.** For `f`
holomorphic on an open neighborhood `U` of `closedBall c R` (`0 < R`), pairwise distinct nodes
`ζ : Fin (2 * n + 1) → ℂ` inside `ball c R`, polynomials `p, q` of degree `≤ n` satisfying
`f (ζ k) * q.eval (ζ k) = p.eval (ζ k)`, and `z ∈ ball c R` with `q.eval z ≠ 0`,
`f z - p.eval z / q.eval z` equals the squared-denominator circle integral over `C(c, R)`. -/
theorem sub_rational_eq_circleIntegral_hermite_two_n_plus_one {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ U) {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ}
    (hζ_inj : Function.Injective ζ) (hζ_ball : ∀ k, ζ k ∈ ball c R)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hinterp : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k))
    {z : ℂ} (hz_ball : z ∈ ball c R) (hqz : q.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(c, R), (((nodalPolyComplex ζ).eval z / (q.eval z) ^ 2) /
          ((nodalPolyComplex ζ).eval w / (q.eval w) ^ 2)) * (f w / (w - z)) := by
  have hg_diff : DifferentiableOn ℂ (fun w ↦ f w * q.eval w - p.eval w) U :=
    (hf.mul q.differentiable.differentiableOn).sub p.differentiable.differentiableOn
  have hfactor := exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq hU hg_diff
    hζ_inj (fun k ↦ hsub (ball_subset_closedBall (hζ_ball k)))
    fun k ↦ sub_eq_zero.mpr (hinterp k)
  simpa only [hermiteWeight_eq_div_sq] using
    sub_rational_eq_circleIntegral_hermiteWeight hU hR hsub hζ_ball (q₂ := q) (by omega)
      hfactor hz_ball hqz hqz

/-! ### 6. Concrete Nontrivial Witness for Stahl's `(2n + 1)`-Point Formula -/

/-- **Nontrivial concrete witness for Stahl's `(2n + 1)`-point formula (`n = 1`).** For
`f z = (z - 2)⁻²` on `ball 0 (7 / 4)`, nodes `ζ = ![0, 1, -1]` inside `ball 0 (3 / 2)`, and the
`[1 / 1]` rational interpolant `p(z) = z + 4`, `q(z) = -11 * z + 16`, the hypotheses of Stahl's
`(2n + 1)`-point circle formula are jointly satisfied at `z = 1 / 2`, where the approximation error
is nonzero (`1 / 63 ≠ 0`) and equals the squared-denominator Stahl circle integral over
`C(0, 3 / 2)`. -/
theorem stahl_two_n_plus_one_witness :
    let f : ℂ → ℂ := fun z ↦ ((z - 2) ^ 2)⁻¹
    let ζ : Fin 3 → ℂ := ![0, 1, -1]
    let p : ℂ[X] := X + C 4
    let q : ℂ[X] := C (-11) * X + C 16
    let z : ℂ := 1 / 2
    f z - p.eval z / q.eval z = 1 / 63 ∧
      (1 / 63 : ℂ) ≠ 0 ∧
      f z - p.eval z / q.eval z =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, (3 / 2 : ℝ)),
            (((nodalPolyComplex ζ).eval z / (q.eval z) ^ 2) /
              ((nodalPolyComplex ζ).eval w / (q.eval w) ^ 2)) * (f w / (w - z)) := by
  intro f ζ p q z
  have hsub : closedBall (0 : ℂ) (3 / 2) ⊆ ball (0 : ℂ) (7 / 4) :=
    closedBall_subset_ball (by norm_num)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (7 / 4)) := by
    intro w hw
    have hne : (w - 2) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ ?_)
      have hnorm : ‖w‖ < 7 / 4 := by simpa using hw
      rw [h] at hnorm
      norm_num at hnorm
    exact (((differentiableAt_id.sub_const (2 : ℂ)).pow 2).inv hne).differentiableWithinAt
  have hζ_inj : Function.Injective ζ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ζ] at hij ⊢ <;> norm_num at hij
  have hζ_ball : ∀ k : Fin 3, ζ k ∈ ball (0 : ℂ) (3 / 2) := by
    intro k
    fin_cases k <;> simp [ζ] <;> norm_num
  have hp_deg : p.natDegree ≤ 1 := by
    dsimp only [p]
    exact (natDegree_add_le _ _).trans (by simp)
  have hq_deg : q.natDegree ≤ 1 := by
    dsimp only [q]
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
  have hinterp : ∀ k : Fin 3, f (ζ k) * q.eval (ζ k) = p.eval (ζ k) := by
    intro k
    fin_cases k <;> simp [f, ζ, p, q] <;> norm_num
  have hz_ball : z ∈ ball (0 : ℂ) (3 / 2) := by
    simp only [mem_ball, dist_zero_right, z]
    norm_num
  have hqz : q.eval z ≠ 0 := by
    simp only [q, z, eval_add, eval_mul, eval_C, eval_X]
    norm_num
  have herr : f z - p.eval z / q.eval z = 1 / 63 := by
    simp only [f, p, q, z, eval_add, eval_mul, eval_C, eval_X]
    norm_num
  refine ⟨herr, by norm_num, ?_⟩
  exact sub_rational_eq_circleIntegral_hermite_two_n_plus_one isOpen_ball hf_diff
    (by norm_num : (0 : ℝ) < 3 / 2) hsub (n := 1) hζ_inj hζ_ball hp_deg hq_deg hinterp hz_ball hqz

end Specializations

end Complex

end
