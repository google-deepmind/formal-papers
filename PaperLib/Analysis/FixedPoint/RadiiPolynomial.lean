module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Radii-Polynomial Contraction Method and Isolated-Zero Symmetry Preservation

This module develops the quadratic radii-polynomial contraction framework for rigorous
computer-assisted fixed-point and zero validation in real Banach spaces, together with
Neumann-series surjectivity, finite-plus-tail block injectivity, and a posteriori symmetry
preservation for isolated zeros.

## Main declarations

- `radiiPoly`, `radiiPoly_def`, `radiiPoly_zero`, `radiiPoly_le_zero_iff`,
  `radiiPoly_lt_zero_iff`, `radiiPoly_mono`: the quadratic radii polynomial
  $p(r) = Y + (Z_1 - 1) r + \frac{1}{2} Z_2 r^2$ and its basic order characterizations.
- `norm_sub_sub_fderivWithin_le_of_norm_sub_le`, `norm_apply_sub_le_of_hasFDerivWithinAt`,
  `norm_sub_le_of_hasFDerivWithinAt_closedBall`, `norm_fderiv_sub_le_of_secondDeriv_bound`,
  `mapsTo_closedBall_of_radiiPoly_le_zero`, `contractingWith_restrict_closedBall_of_radiiPoly`,
  `radiiPolynomial_existsUnique_fixedPoint`,
  `radiiPolynomial_existsUnique_fixedPoint_of_secondDeriv`:
  sharp quadratic Taylor remainder with exact factor $\frac{1}{2}$ under `HasFDerivWithinAt`,
  closed-ball self-mapping and Lipschitz contraction estimates, and the Banach radii-polynomial
  unique fixed-point theorem.
- `newtonOp`, `newtonOp_def`, `newtonOp_apply`, `newtonOp_eq_self_iff_map_eq_zero`,
  `newtonOp_eq_self_iff`, `hasFDerivWithinAt_newtonOp`, `isUnit_comp_of_norm_id_sub_lt_one`,
  `surjective_of_norm_id_sub_comp_lt_one`, `injective_of_norm_id_sub_comp_lt_one`,
  `injective_of_surjective_of_block_proj`, `radiiPolynomial_existsUnique_zero`,
  `radiiPolynomial_existsUnique_zero_of_block_proj`,
  `radiiPolynomial_existsUnique_zero_of_secondDeriv`: Newton-like operators $T(x) = x - A F(x)$,
  Neumann-series invertibility, finite-dimensional-plus-tail block injectivity, and the
  radii-polynomial unique zero theorem.
- `symm_eq_self_of_unique_zero`, `symm_eq_self_of_unique_zero_univ`,
  `symm_eq_self_of_unique_zero_clm`, `symm_eq_self_of_unique_zero_clm_univ`: a posteriori symmetry
  preservation for isolated zeros under nonexpansive and contractive-linear symmetries fixing the
  validation center.
- `radiiPoly_sqrtTwo_le_zero`, `radiiPoly_sqrtTwo_kappa_lt_one`,
  `existsUnique_zero_sq_sub_two_closedBall`, `radiiPoly_sq_add_one_pos`,
  `not_exists_zero_sq_add_one_closedBall`,
  `exists_equivariant_unique_zero_not_fixed_of_center_not_fixed`: concrete positive, negative, and
  center-invariance sharpness witnesses on $\mathbb{R}$.

## References

* Renato Calleja, Carlos García-Azpeitia, Olivier Hénot, Jean-Philippe Lessard, Jason D. Mireles
  James, *From the Lagrange Triangle to the Figure Eight Choreography: Proof of Marchal's
  Conjecture*, arXiv:2406.17564 (2024) (source licensed under CC BY 4.0).
-/

section RadiiPolynomialDef

/-- The quadratic radii polynomial $p(r) = Y + (Z_1 - 1) r + \frac{1}{2} Z_2 r^2$ governing
self-mapping of a closed ball $\overline{B}(\bar{x}, r)$ under a $C^{1,1}$ operator with
residual bound $Y$, center derivative bound $Z_1$, and derivative-Lipschitz bound $Z_2$. -/
@[expose] public noncomputable def radiiPoly (Y Z₁ Z₂ r : ℝ) : ℝ :=
  Y + (Z₁ - 1) * r + (Z₂ / 2) * r ^ 2

/-- Defining formula unfolding `radiiPoly`. -/
public lemma radiiPoly_def (Y Z₁ Z₂ r : ℝ) :
    radiiPoly Y Z₁ Z₂ r = Y + (Z₁ - 1) * r + (Z₂ / 2) * r ^ 2 :=
  rfl

/-- Evaluating `radiiPoly` at radius $r = 0$ yields the residual bound $Y$. -/
@[simp, grind =]
public lemma radiiPoly_zero (Y Z₁ Z₂ : ℝ) : radiiPoly Y Z₁ Z₂ 0 = Y := by
  simp [radiiPoly]

/-- Nonpositivity of `radiiPoly` is equivalent to the closed-ball self-map inequality
$Y + Z_1 r + \frac{1}{2} Z_2 r^2 \le r$. -/
public lemma radiiPoly_le_zero_iff (Y Z₁ Z₂ r : ℝ) :
    radiiPoly Y Z₁ Z₂ r ≤ 0 ↔ Y + Z₁ * r + (Z₂ / 2) * r ^ 2 ≤ r := by
  rw [radiiPoly_def]
  constructor <;> intro h <;> linarith

/-- Strict negativity of `radiiPoly` is equivalent to the strict closed-ball inequality
$Y + Z_1 r + \frac{1}{2} Z_2 r^2 < r$. -/
public lemma radiiPoly_lt_zero_iff (Y Z₁ Z₂ r : ℝ) :
    radiiPoly Y Z₁ Z₂ r < 0 ↔ Y + Z₁ * r + (Z₂ / 2) * r ^ 2 < r := by
  rw [radiiPoly_def]
  constructor <;> intro h <;> linarith

/-- `radiiPoly` is monotone in its bound parameters $(Y, Z_1, Z_2)$ whenever $r \ge 0$. -/
public lemma radiiPoly_mono {Y Y' Z₁ Z₁' Z₂ Z₂' r : ℝ} (hY : Y ≤ Y') (hZ1 : Z₁ ≤ Z₁')
    (hZ2 : Z₂ ≤ Z₂') (hr : 0 ≤ r) :
    radiiPoly Y Z₁ Z₂ r ≤ radiiPoly Y' Z₁' Z₂' r := by
  simp only [radiiPoly_def]
  have h1 : (Z₁ - 1) * r ≤ (Z₁' - 1) * r :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hZ1 1) hr
  have h2 : (Z₂ / 2) * r ^ 2 ≤ (Z₂' / 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ2 (by norm_num)) (sq_nonneg r)
  linarith

end RadiiPolynomialDef

section RadiiPolynomialContraction

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sharp quadratic Taylor remainder bound relative to an anchor $\bar{x}$ on a convex set $s$:
if $T : E \to E$ has within-set Fréchet derivative $DT(z)$ at every $z \in s$ satisfying
$\|DT(z) - DT(\bar{x})\| \le Z_2 \|z - \bar{x}\|$ for all $z \in s$, then
$\|T(x) - T(\bar{x}) - DT(\bar{x})(x - \bar{x})\| \le \frac{Z_2}{2} \|x - \bar{x}\|^2$ for all
$x \in s$, without requiring continuity of $DT$ or completeness of $E$. -/
public theorem norm_sub_sub_fderivWithin_le_of_norm_sub_le {T : E → E} {DT : E → (E →L[ℝ] E)}
    {s : Set E} (hs : Convex ℝ s) {xBar x : E} (hxBar : xBar ∈ s) (hx : x ∈ s) {Z₂ : ℝ}
    (hDeriv : ∀ z ∈ s, HasFDerivWithinAt T (DT z) s z)
    (hZ2 : ∀ z ∈ s, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖) :
    ‖T x - T xBar - DT xBar (x - xBar)‖ ≤ (Z₂ / 2) * ‖x - xBar‖ ^ 2 := by
  let v : E := x - xBar
  let γ : ℝ → E := fun t ↦ xBar + t • v
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) s := fun t ht ↦ by
    have hEq : γ t = (1 - t) • xBar + t • x := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]
      abel
    rw [hEq]
    exact hs hxBar hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add xBar
  let φ : ℝ → E := fun t ↦ T (γ t) - T xBar - t • DT xBar v
  let φ' : ℝ → E := fun t ↦ (DT (γ t) - DT xBar) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc 0 1) t :=
    fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ T (γ s)) (DT (γ t) v) (Set.Icc 0 1) t :=
      (hDeriv (γ t) (hγ_maps ht)).comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt hγ_maps
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ s • DT xBar v) (DT xBar v) (Set.Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (DT xBar v)).hasDerivWithinAt
    exact (h1.sub_const (T xBar)).sub h2
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_right : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Ici t) t := fun t ht ↦ by
    refine (hφ_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.le⟩
  let Bnd : ℝ → ℝ := fun t ↦ (Z₂ / 2) * ‖v‖ ^ 2 * t ^ 2
  let Bnd' : ℝ → ℝ := fun t ↦ Z₂ * ‖v‖ ^ 2 * t
  have hBnd : ∀ t : ℝ, HasDerivAt Bnd (Bnd' t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert ht2.const_mul ((Z₂ / 2) * ‖v‖ ^ 2) using 1
    dsimp only [Bnd']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ Bnd' t := fun t ht ↦ by
    have hγ_sub : ‖γ t - xBar‖ = t * ‖v‖ := by
      simp [γ, norm_smul, abs_of_nonneg ht.1]
    have hlip := hZ2 (γ t) (hγ_maps (Set.Ico_subset_Icc_self ht))
    rw [hγ_sub] at hlip
    calc
      ‖φ' t‖ = ‖(DT (γ t) - DT xBar) v‖ := rfl
      _ ≤ ‖DT (γ t) - DT xBar‖ * ‖v‖ := (DT (γ t) - DT xBar).le_opNorm v
      _ ≤ (Z₂ * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ = Bnd' t := by dsimp only [Bnd']; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hφ_cont hφ_right (by simp [φ, γ, Bnd]) hBnd hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa [φ, γ, v, Bnd] using h1

/-- Self-map norm estimate on $\overline{B}(\bar{x}, r)$ with exact quadratic coefficient
$\frac{1}{2}$: if $\|T(\bar{x}) - \bar{x}\| \le Y$, $\|DT(\bar{x})\| \le Z_1$, and
$\|DT(z) - DT(\bar{x})\| \le Z_2 \|z - \bar{x}\|$ on $\overline{B}(\bar{x}, r)$ with
$Z_2 \ge 0$, then $\|T(x) - \bar{x}\| \le Y + Z_1 r + \frac{Z_2}{2} r^2$ for all
$x \in \overline{B}(\bar{x}, r)$. -/
public theorem norm_apply_sub_le_of_hasFDerivWithinAt {T : E → E} {DT : E → (E →L[ℝ] E)}
    {xBar x : E} {r Y Z₁ Z₂ : ℝ} (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖T xBar - xBar‖ ≤ Y) (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hx : x ∈ Metric.closedBall xBar r) :
    ‖T x - xBar‖ ≤ Y + Z₁ * r + (Z₂ / 2) * r ^ 2 := by
  have hx_norm : ‖x - xBar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hr : 0 ≤ r := (norm_nonneg _).trans hx_norm
  have hZ1_nonneg : 0 ≤ Z₁ := (norm_nonneg _).trans hZ1
  have hRem := norm_sub_sub_fderivWithin_le_of_norm_sub_le (convex_closedBall xBar r)
    (Metric.mem_closedBall_self hr) hx hDeriv hZ2
  have hSplit : T x - xBar =
      (T xBar - xBar) + DT xBar (x - xBar) + (T x - T xBar - DT xBar (x - xBar)) := by
    abel
  have hLin : ‖DT xBar (x - xBar)‖ ≤ Z₁ * r :=
    ((DT xBar).le_opNorm _).trans (mul_le_mul hZ1 hx_norm (norm_nonneg _) hZ1_nonneg)
  have hQuad : (Z₂ / 2) * ‖x - xBar‖ ^ 2 ≤ (Z₂ / 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2) (by positivity)
  rw [hSplit]
  calc
    ‖(T xBar - xBar) + DT xBar (x - xBar) + (T x - T xBar - DT xBar (x - xBar))‖
        ≤ ‖(T xBar - xBar) + DT xBar (x - xBar)‖ + ‖T x - T xBar - DT xBar (x - xBar)‖ :=
          norm_add_le _ _
    _ ≤ (‖T xBar - xBar‖ + ‖DT xBar (x - xBar)‖) + (Z₂ / 2) * ‖x - xBar‖ ^ 2 :=
          add_le_add (norm_add_le _ _) hRem
    _ ≤ (Y + Z₁ * r) + (Z₂ / 2) * r ^ 2 := add_le_add (add_le_add hY hLin) hQuad
    _ = Y + Z₁ * r + (Z₂ / 2) * r ^ 2 := rfl

/-- Lipschitz estimate on $\overline{B}(\bar{x}, r)$: if $\|DT(\bar{x})\| \le Z_1$ and
$\|DT(z) - DT(\bar{x})\| \le Z_2 \|z - \bar{x}\|$ on $\overline{B}(\bar{x}, r)$ with
$Z_2 \ge 0$, then $\|T(x) - T(y)\| \le (Z_1 + Z_2 r) \|x - y\|$ for all
$x, y \in \overline{B}(\bar{x}, r)$. -/
public theorem norm_sub_le_of_hasFDerivWithinAt_closedBall {T : E → E} {DT : E → (E →L[ℝ] E)}
    {xBar x y : E} {r Z₁ Z₂ : ℝ} (hZ2_nonneg : 0 ≤ Z₂) (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hx : x ∈ Metric.closedBall xBar r) (hy : y ∈ Metric.closedBall xBar r) :
    ‖T x - T y‖ ≤ (Z₁ + Z₂ * r) * ‖x - y‖ := by
  have hBound : ∀ z ∈ Metric.closedBall xBar r, ‖DT z‖ ≤ Z₁ + Z₂ * r := fun z hz ↦ by
    have hz_norm : ‖z - xBar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hEq : DT z = DT xBar + (DT z - DT xBar) := by abel
    rw [hEq]
    calc
      ‖DT xBar + (DT z - DT xBar)‖ ≤ ‖DT xBar‖ + ‖DT z - DT xBar‖ := norm_add_le _ _
      _ ≤ Z₁ + Z₂ * ‖z - xBar‖ := add_le_add hZ1 (hZ2 z hz)
      _ ≤ Z₁ + Z₂ * r := add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_norm hZ2_nonneg)
  exact (convex_closedBall xBar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hDeriv hBound hy hx

/-- Deriving the derivative-Lipschitz condition $\|DT(x) - DT(\bar{x})\| \le Z_2 \|x - \bar{x}\|$
on $\overline{B}(\bar{x}, r)$ from a uniform bound $\|D^2 T(z)\| \le Z_2$ on the second
within-set Fréchet derivative. -/
public theorem norm_fderiv_sub_le_of_secondDeriv_bound {DT : E → (E →L[ℝ] E)}
    {D2T : E → (E →L[ℝ] E →L[ℝ] E)} {xBar : E} {r Z₂ : ℝ} (hr : 0 ≤ r)
    (hD2T : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt DT (D2T z) (Metric.closedBall xBar r) z)
    (hBound : ∀ z ∈ Metric.closedBall xBar r, ‖D2T z‖ ≤ Z₂) :
    ∀ x ∈ Metric.closedBall xBar r, ‖DT x - DT xBar‖ ≤ Z₂ * ‖x - xBar‖ :=
  fun _ hx ↦ (convex_closedBall xBar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hD2T hBound (Metric.mem_closedBall_self hr) hx

/-- Closed-ball self-mapping from nonpositivity of the radii polynomial: when
`radiiPoly Y Z₁ Z₂ r ≤ 0`, $T$ maps $\overline{B}(\bar{x}, r)$ into itself. -/
public theorem mapsTo_closedBall_of_radiiPoly_le_zero {T : E → E} {DT : E → (E →L[ℝ] E)}
    {xBar : E} {r Y Z₁ Z₂ : ℝ} (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖T xBar - xBar‖ ≤ Y) (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) :
    Set.MapsTo T (Metric.closedBall xBar r) (Metric.closedBall xBar r) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_apply_sub_le_of_hasFDerivWithinAt hZ2_nonneg hY hZ1 hDeriv hZ2 hx).trans
    ((radiiPoly_le_zero_iff Y Z₁ Z₂ r).mp hPoly)

/-- The restriction of $T$ to $\overline{B}(\bar{x}, r)$ is `ContractingWith` constant
$Z_1 + Z_2 r < 1$ whenever $T$ maps $\overline{B}(\bar{x}, r)$ into itself and satisfies the
radii-polynomial derivative bounds. -/
public theorem contractingWith_restrict_closedBall_of_radiiPoly {T : E → E}
    {DT : E → (E →L[ℝ] E)} {xBar : E} {r Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hKappa : Z₁ + Z₂ * r < 1)
    (hMaps : Set.MapsTo T (Metric.closedBall xBar r) (Metric.closedBall xBar r)) :
    ContractingWith
      ⟨Z₁ + Z₂ * r, add_nonneg ((norm_nonneg _).trans hZ1) (mul_nonneg hZ2_nonneg hr)⟩
      (hMaps.restrict T _ _) := by
  refine ⟨by exact_mod_cast hKappa, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (T x.val) (T y.val) ≤ (Z₁ + Z₂ * r) * dist x.val y.val
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_of_hasFDerivWithinAt_closedBall hZ2_nonneg hZ1 hDeriv hZ2 x.property y.property

/-- **Radii-Polynomial Contraction Theorem**: in a real Banach space $E$, if $T$ is Fréchet
differentiable within $\overline{B}(\bar{x}, r)$ ($r \ge 0$) with $\|T(\bar{x}) - \bar{x}\| \le Y$,
$\|DT(\bar{x})\| \le Z_1$, $\|DT(x) - DT(\bar{x})\| \le Z_2 \|x - \bar{x}\|$ ($Z_2 \ge 0$),
`radiiPoly Y Z₁ Z₂ r ≤ 0`, and $Z_1 + Z_2 r < 1$, then $T$ has a unique fixed point in
$\overline{B}(\bar{x}, r)$. -/
public theorem radiiPolynomial_existsUnique_fixedPoint [CompleteSpace E] {T : E → E}
    {DT : E → (E →L[ℝ] E)} {xBar : E} {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖T xBar - xBar‖ ≤ Y) (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖DT z - DT xBar‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1) :
    ∃! x ∈ Metric.closedBall xBar r, T x = x := by
  have hMaps := mapsTo_closedBall_of_radiiPoly_le_zero hZ2_nonneg hY hZ1 hDeriv hZ2 hPoly
  have hContr := contractingWith_restrict_closedBall_of_radiiPoly hr hZ2_nonneg hZ1 hDeriv hZ2
    hKappa hMaps
  rcases hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps
      (Metric.mem_closedBall_self hr) (edist_ne_top _ _) with ⟨x, hxMem, hxFix, _, _⟩
  refine ⟨x, ⟨hxMem, hxFix⟩, fun y ⟨hyMem, hyFix⟩ ↦ ?_⟩
  have hDist : ‖y - x‖ ≤ (Z₁ + Z₂ * r) * ‖y - x‖ := by
    simpa [hyFix, hxFix.eq] using
      norm_sub_le_of_hasFDerivWithinAt_closedBall hZ2_nonneg hZ1 hDeriv hZ2 hyMem hxMem
  have hZero : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

/-- Second-derivative specialization of `radiiPolynomial_existsUnique_fixedPoint`: obtains the
unique fixed point in $\overline{B}(\bar{x}, r)$ from a uniform bound $\|D^2 T(z)\| \le Z_2$
on the second within-set Fréchet derivative. -/
public theorem radiiPolynomial_existsUnique_fixedPoint_of_secondDeriv [CompleteSpace E]
    {T : E → E} {DT : E → (E →L[ℝ] E)} {D2T : E → (E →L[ℝ] E →L[ℝ] E)} {xBar : E}
    {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂) (hY : ‖T xBar - xBar‖ ≤ Y)
    (hZ1 : ‖DT xBar‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt T (DT z) (Metric.closedBall xBar r) z)
    (hD2T : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt DT (D2T z) (Metric.closedBall xBar r) z)
    (hBound : ∀ z ∈ Metric.closedBall xBar r, ‖D2T z‖ ≤ Z₂)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1) :
    ∃! x ∈ Metric.closedBall xBar r, T x = x :=
  radiiPolynomial_existsUnique_fixedPoint hr hZ2_nonneg hY hZ1 hDeriv
    (norm_fderiv_sub_le_of_secondDeriv_bound hr hD2T hBound) hPoly hKappa

end RadiiPolynomialContraction

section NewtonOperatorAndZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Newton-like fixed-point operator $T(x) = x - A F(x)$ associated to an approximate inverse
$A : E \to_L E$ and nonlinear map $F : E \to E$. -/
@[expose] public def newtonOp (A : E →L[ℝ] E) (F : E → E) (x : E) : E :=
  x - A (F x)

/-- Function-level formula unfolding `newtonOp`. -/
public lemma newtonOp_def (A : E →L[ℝ] E) (F : E → E) :
    newtonOp A F = fun x ↦ x - A (F x) :=
  rfl

/-- Pointwise evaluation formula for `newtonOp`. -/
@[simp, grind =]
public lemma newtonOp_apply (A : E →L[ℝ] E) (F : E → E) (x : E) :
    newtonOp A F x = x - A (F x) :=
  rfl

/-- A point $x$ is a fixed point of `newtonOp A F` if and only if $A(F(x)) = 0$. -/
public lemma newtonOp_eq_self_iff_map_eq_zero (A : E →L[ℝ] E) (F : E → E) (x : E) :
    newtonOp A F x = x ↔ A (F x) = 0 := by
  simp only [newtonOp_apply, sub_eq_self]

/-- When $A$ is injective, fixed points of `newtonOp A F` coincide with zeros of $F$. -/
public lemma newtonOp_eq_self_iff {A : E →L[ℝ] E} (hA : Function.Injective A) (F : E → E)
    (x : E) :
    newtonOp A F x = x ↔ F x = 0 := by
  rw [newtonOp_eq_self_iff_map_eq_zero]
  exact ⟨fun h ↦ hA (by simpa using h), fun h ↦ by simp [h]⟩

/-- Within-set Fréchet derivative of `newtonOp A F`: if $F$ has within-set Fréchet derivative $L$
at $x$, then `newtonOp A F` has derivative $\mathrm{id} - A \circ L$. -/
public lemma hasFDerivWithinAt_newtonOp {A L : E →L[ℝ] E} {F : E → E} {s : Set E} {x : E}
    (hF : HasFDerivWithinAt F L s x) :
    HasFDerivWithinAt (newtonOp A F) (ContinuousLinearMap.id ℝ E - A.comp L) s x :=
  (hasFDerivWithinAt_id x s).sub (A.hasFDerivAt.comp_hasFDerivWithinAt x hF)

/-- Neumann-series invertibility in a real Banach space: if $\|\mathrm{id} - A \circ B\| < 1$,
then $A \circ B$ is a unit in $E \to_L E$. -/
public theorem isUnit_comp_of_norm_id_sub_lt_one [CompleteSpace E] {A B : E →L[ℝ] E}
    (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ < 1) : IsUnit (A.comp B) := by
  have h' : ‖(1 : E →L[ℝ] E) - A * B‖ < 1 := h
  let u := Units.oneSub ((1 : E →L[ℝ] E) - A * B) h'
  have hu : u.val = A.comp B := by
    change (1 : E →L[ℝ] E) - ((1 : E →L[ℝ] E) - A * B) = A * B
    exact sub_sub_cancel _ _
  exact ⟨⟨u.val, u.inv, u.val_inv, u.inv_val⟩, hu⟩

/-- Surjectivity from Neumann-series closeness to identity: in a real Banach space, if
$\|\mathrm{id} - A \circ B\| < 1$, then $A$ is surjective. -/
public theorem surjective_of_norm_id_sub_comp_lt_one [CompleteSpace E] {A B : E →L[ℝ] E}
    (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ < 1) : Function.Surjective A := by
  rcases isUnit_comp_of_norm_id_sub_lt_one h with ⟨u, hu⟩
  intro y
  refine ⟨B ((u⁻¹ : (E →L[ℝ] E)ˣ).val y), ?_⟩
  have hcomp : ((u : E →L[ℝ] E) * (u⁻¹ : (E →L[ℝ] E)ˣ).val) y = y := by
    simp
  rw [hu] at hcomp
  exact hcomp

/-- Injectivity from Neumann-series closeness to identity: in a real Banach space, if
$\|\mathrm{id} - B \circ A\| < 1$, then $A$ is injective. -/
public theorem injective_of_norm_id_sub_comp_lt_one [CompleteSpace E] {A B : E →L[ℝ] E}
    (h : ‖ContinuousLinearMap.id ℝ E - B.comp A‖ < 1) : Function.Injective A := by
  rcases isUnit_comp_of_norm_id_sub_lt_one h with ⟨u, hu⟩
  intro x y hxy
  have hx : ((u⁻¹ : (E →L[ℝ] E)ˣ).val * (u : E →L[ℝ] E)) x = x := by simp
  have hy : ((u⁻¹ : (E →L[ℝ] E)ˣ).val * (u : E →L[ℝ] E)) y = y := by simp
  rw [hu] at hx hy
  have hBA : (B.comp A) x = (B.comp A) y := congrArg B hxy
  rw [← hx, ← hy]
  exact congrArg (u⁻¹ : (E →L[ℝ] E)ˣ).val hBA

/-- Finite-plus-tail block injectivity: suppose $P : E \to_L E$ is an idempotent projection with
finite-dimensional range, $Q = \mathrm{id} - P$ is the complementary projection, $A : E \to_L E$ is
surjective and leaves both $\mathrm{range}(P)$ and $\mathrm{range}(Q)$ invariant, and $A$ is
injective on $\mathrm{range}(Q)$. Then $A$ is injective on all of $E$. -/
public theorem injective_of_surjective_of_block_proj {P Q A : E →L[ℝ] E}
    (hP : P.comp P = P) (hQ : Q = ContinuousLinearMap.id ℝ E - P)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    (hSurj : Function.Surjective A)
    (hInvP : ∀ x, P (A (P x)) = A (P x))
    (hInvQ : ∀ x, Q (A (Q x)) = A (Q x))
    (hInjQ : ∀ x, Q x = x → A x = 0 → x = 0) :
    Function.Injective A := by
  have hPP : ∀ x, P (P x) = P x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hP x
  have hQ_apply : ∀ x, Q x = x - P x := fun x ↦ by simp [hQ]
  have hPQ : ∀ x, P (Q x) = 0 := fun x ↦ by
    rw [hQ_apply, map_sub, hPP, sub_self]
  have hQP : ∀ x, Q (P x) = 0 := fun x ↦ by
    rw [hQ_apply, hPP, sub_self]
  have hQQ : ∀ x, Q (Q x) = Q x := fun x ↦ by
    rw [hQ_apply, hPQ, sub_zero]
  have hDecomp : ∀ x, P x + Q x = x := fun x ↦ by
    rw [hQ_apply]
    abel
  have hCommP : ∀ x, P (A x) = A (P x) := fun x ↦ by
    have hx : A x = A (P x) + A (Q x) := by rw [← map_add, hDecomp]
    calc
      P (A x) = P (A (P x)) + P (A (Q x)) := by rw [hx, map_add]
      _ = A (P x) + P (Q (A (Q x))) := by rw [hInvP, hInvQ]
      _ = A (P x) := by rw [hPQ, add_zero]
  have hCommQ : ∀ x, Q (A x) = A (Q x) := fun x ↦ by
    have hx : A x = A (P x) + A (Q x) := by rw [← map_add, hDecomp]
    calc
      Q (A x) = Q (A (P x)) + Q (A (Q x)) := by rw [hx, map_add]
      _ = Q (P (A (P x))) + A (Q x) := by rw [hInvP, hInvQ]
      _ = A (Q x) := by rw [hQP, zero_add]
  let AP : LinearMap.range P.toLinearMap →ₗ[ℝ] LinearMap.range P.toLinearMap :=
    { toFun := fun v ↦ ⟨A v.val, ⟨A v.val, by
        rcases v.property with ⟨u, hu⟩
        change P (A v.val) = A v.val
        rw [← hu]
        exact hInvP u⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul A c v.val) }
  have hAP_surj : Function.Surjective AP := fun ⟨y, u, hu⟩ ↦ by
    rcases hSurj y with ⟨x, hx⟩
    refine ⟨⟨P x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    change A (P x) = y
    rw [← hCommP x, hx, ← hu]
    exact hPP u
  have hAP_inj : Function.Injective AP :=
    LinearMap.injective_iff_surjective.mpr hAP_surj
  refine (injective_iff_map_eq_zero A).mpr fun x hx ↦ ?_
  have hPx_zero : P x = 0 := by
    have hEq : AP ⟨P x, ⟨x, rfl⟩⟩ = AP 0 := by
      apply Subtype.ext
      change A (P x) = A 0
      rw [← hCommP x, hx, map_zero, map_zero]
    exact congrArg Subtype.val (hAP_inj hEq)
  have hQx_zero : Q x = 0 := by
    apply hInjQ (Q x) (hQQ x)
    rw [← hCommQ x, hx, map_zero]
  rw [← hDecomp x, hPx_zero, hQx_zero, add_zero]

/-- **Radii-Polynomial Unique Zero Theorem**: in a real Banach space $E$, let $A : E \to_L E$ be
injective and $F : E \to E$ be Fréchet differentiable within $\overline{B}(\bar{x}, r)$ ($r \ge 0$)
with $\|A(F(\bar{x}))\| \le Y$, $\|\mathrm{id} - A \circ DF(\bar{x})\| \le Z_1$, and
$\|A \circ (DF(x) - DF(\bar{x}))\| \le Z_2 \|x - \bar{x}\|$ ($Z_2 \ge 0$) on
$\overline{B}(\bar{x}, r)$. If `radiiPoly Y Z₁ Z₂ r ≤ 0` and $Z_1 + Z_2 r < 1$, then $F$ has a
unique zero in $\overline{B}(\bar{x}, r)$. -/
public theorem radiiPolynomial_existsUnique_zero [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {A : E →L[ℝ] E} {xBar : E} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r,
      ‖A.comp (DF z - DF xBar)‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0 := by
  have hY' : ‖newtonOp A F xBar - xBar‖ ≤ Y := by
    simpa [newtonOp_apply] using hY
  have hDeriv' : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt (newtonOp A F) (ContinuousLinearMap.id ℝ E - A.comp (DF z))
        (Metric.closedBall xBar r) z :=
    fun z hz ↦ hasFDerivWithinAt_newtonOp (hDeriv z hz)
  have hZ2' : ∀ z ∈ Metric.closedBall xBar r,
      ‖(ContinuousLinearMap.id ℝ E - A.comp (DF z)) -
        (ContinuousLinearMap.id ℝ E - A.comp (DF xBar))‖ ≤ Z₂ * ‖z - xBar‖ := fun z hz ↦ by
    have hSub : (ContinuousLinearMap.id ℝ E - A.comp (DF z)) -
        (ContinuousLinearMap.id ℝ E - A.comp (DF xBar)) = -(A.comp (DF z - DF xBar)) := by
      ext v
      simp
    rw [hSub, norm_neg]
    exact hZ2 z hz
  have hFix := radiiPolynomial_existsUnique_fixedPoint hr hZ2_nonneg hY' hZ1 hDeriv' hZ2'
    hPoly hKappa
  simpa only [newtonOp_eq_self_iff hA] using hFix

/-- Radii-polynomial unique zero theorem discharging injectivity of $A$ automatically from
Neumann-series surjectivity and finite-plus-tail block structure: since $Z_1 + Z_2 r < 1$ with
$Z_2, r \ge 0$ implies $\|\mathrm{id} - A \circ DF(\bar{x})\| \le Z_1 < 1$, the operator $A$ is
surjective, hence injective under a finite-dimensional projection splitting $(P, Q)$. -/
public theorem radiiPolynomial_existsUnique_zero_of_block_proj [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {A P Q : E →L[ℝ] E} {xBar : E} {r Y Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hZ2 : ∀ z ∈ Metric.closedBall xBar r,
      ‖A.comp (DF z - DF xBar)‖ ≤ Z₂ * ‖z - xBar‖)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hP : P.comp P = P) (hQ : Q = ContinuousLinearMap.id ℝ E - P)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    (hInvP : ∀ x, P (A (P x)) = A (P x))
    (hInvQ : ∀ x, Q (A (Q x)) = A (Q x))
    (hInjQ : ∀ x, Q x = x → A x = 0 → x = 0) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0 := by
  have hZ1_lt : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ < 1 :=
    lt_of_le_of_lt hZ1 (by nlinarith)
  have hSurj : Function.Surjective A := surjective_of_norm_id_sub_comp_lt_one hZ1_lt
  have hInj : Function.Injective A :=
    injective_of_surjective_of_block_proj hP hQ hSurj hInvP hInvQ hInjQ
  exact radiiPolynomial_existsUnique_zero hr hZ2_nonneg hY hZ1 hDeriv hZ2 hPoly hKappa hInj

/-- Second-derivative specialization of `radiiPolynomial_existsUnique_zero`: derives the
$Z_2$-bound $\|A \circ (DF(z) - DF(\bar{x}))\| \le Z_2 \|z - \bar{x}\|$ from a uniform bound
$\|A\| \cdot \|D^2 F(z)\| \le Z_2$ on the second within-set Fréchet derivative of $F$. -/
public theorem radiiPolynomial_existsUnique_zero_of_secondDeriv [CompleteSpace E] {F : E → E}
    {DF : E → (E →L[ℝ] E)} {D2F : E → (E →L[ℝ] E →L[ℝ] E)} {A : E →L[ℝ] E} {xBar : E}
    {r Y Z₁ Z₂ : ℝ} (hr : 0 ≤ r) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ‖A (F xBar)‖ ≤ Y) (hZ1 : ‖ContinuousLinearMap.id ℝ E - A.comp (DF xBar)‖ ≤ Z₁)
    (hDeriv : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt F (DF z) (Metric.closedBall xBar r) z)
    (hD2F : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt DF (D2F z) (Metric.closedBall xBar r) z)
    (hBound : ∀ z ∈ Metric.closedBall xBar r, ‖A‖ * ‖D2F z‖ ≤ Z₂)
    (hPoly : radiiPoly Y Z₁ Z₂ r ≤ 0) (hKappa : Z₁ + Z₂ * r < 1)
    (hA : Function.Injective A) :
    ∃! x ∈ Metric.closedBall xBar r, F x = 0 := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.compL ℝ E E E A
  have hL_norm : ‖L‖ ≤ ‖A‖ :=
    ContinuousLinearMap.opNorm_le_bound L (norm_nonneg A) fun B ↦
      ContinuousLinearMap.opNorm_comp_le A B
  have hD2AF : ∀ z ∈ Metric.closedBall xBar r,
      HasFDerivWithinAt (fun w ↦ A.comp (DF w)) (L.comp (D2F z))
        (Metric.closedBall xBar r) z :=
    fun z hz ↦ L.hasFDerivAt.comp_hasFDerivWithinAt z (hD2F z hz)
  have hD2AF_bound : ∀ z ∈ Metric.closedBall xBar r, ‖L.comp (D2F z)‖ ≤ Z₂ := fun z hz ↦
    (ContinuousLinearMap.opNorm_comp_le L (D2F z)).trans
      ((mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)).trans (hBound z hz))
  have hZ2 : ∀ z ∈ Metric.closedBall xBar r, ‖A.comp (DF z - DF xBar)‖ ≤ Z₂ * ‖z - xBar‖ :=
    fun z hz ↦ by
      have hEq : A.comp (DF z - DF xBar) = A.comp (DF z) - A.comp (DF xBar) := by
        ext v
        simp
      rw [hEq]
      exact (convex_closedBall xBar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hD2AF hD2AF_bound (Metric.mem_closedBall_self hr) hz
  exact radiiPolynomial_existsUnique_zero hr hZ2_nonneg hY hZ1 hDeriv hZ2 hPoly hKappa hA

end NewtonOperatorAndZero

section IsolatedZeroSymmetry

/-- **Isolated-Zero Symmetry Preservation** (general nonexpansive metric version): if a
nonexpansive map $S : E \to E$ preserves a domain $D$, preserves zeros of $F$ on $D$, and fixes
the validation center $\bar{x}$, then the unique zero $\tilde{x}$ of $F$ in
$\overline{B}(\bar{x}, r) \cap D$ is automatically fixed by $S$. -/
public theorem symm_eq_self_of_unique_zero {E G : Type*} [PseudoMetricSpace E] [Zero G]
    {F : E → G} {D : Set E} {S : E → E} {xBar xTilde : E} {r : ℝ}
    (hDom : Set.MapsTo S D D)
    (hZero : ∀ x ∈ D, F x = 0 → F (S x) = 0)
    (hLip : ∀ x y, dist (S x) (S y) ≤ dist x y)
    (hFix : S xBar = xBar)
    (hxMem : xTilde ∈ Metric.closedBall xBar r ∩ D)
    (hxZero : F xTilde = 0)
    (hUniq : ∀ y ∈ Metric.closedBall xBar r ∩ D, F y = 0 → y = xTilde) :
    S xTilde = xTilde := by
  have hBall : S xTilde ∈ Metric.closedBall xBar r := by
    rw [Metric.mem_closedBall, ← hFix]
    exact (hLip xTilde xBar).trans (Metric.mem_closedBall.mp hxMem.1)
  exact hUniq (S xTilde) ⟨hBall, hDom hxMem.2⟩ (hZero xTilde hxMem.2 hxZero)

/-- Full-space (`D = Set.univ`) specialization of `symm_eq_self_of_unique_zero`: if a nonexpansive
map $S : E \to E$ preserves zeros of $F$ and fixes $\bar{x}$, then the unique zero $\tilde{x}$ of
$F$ in $\overline{B}(\bar{x}, r)$ satisfies $S(\tilde{x}) = \tilde{x}$. -/
public theorem symm_eq_self_of_unique_zero_univ {E G : Type*} [PseudoMetricSpace E] [Zero G]
    {F : E → G} {S : E → E} {xBar xTilde : E} {r : ℝ}
    (hZero : ∀ x, F x = 0 → F (S x) = 0)
    (hLip : ∀ x y, dist (S x) (S y) ≤ dist x y)
    (hFix : S xBar = xBar)
    (hxMem : xTilde ∈ Metric.closedBall xBar r)
    (hxZero : F xTilde = 0)
    (hUniq : ∀ y ∈ Metric.closedBall xBar r, F y = 0 → y = xTilde) :
    S xTilde = xTilde :=
  symm_eq_self_of_unique_zero (D := Set.univ) (Set.mapsTo_univ S Set.univ)
    (fun x _ hx ↦ hZero x hx) hLip hFix ⟨hxMem, trivial⟩ hxZero
    (fun y hy hy0 ↦ hUniq y hy.1 hy0)

/-- Contractive-linear equivariant specialization of `symm_eq_self_of_unique_zero`: if a bounded
linear operator $S : E \to_L E$ satisfies $\|S\| \le 1$, maps $D$ into $D$, commutes with $F$ on
$D$, and fixes $\bar{x}$, then the unique zero $\tilde{x}$ of $F$ in
$\overline{B}(\bar{x}, r) \cap D$ satisfies $S(\tilde{x}) = \tilde{x}$. -/
public theorem symm_eq_self_of_unique_zero_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {D : Set E} {S : E →L[ℝ] E} {xBar xTilde : E} {r : ℝ}
    (hDom : Set.MapsTo S D D)
    (hComm : ∀ x ∈ D, F (S x) = S (F x))
    (hNorm : ‖S‖ ≤ 1)
    (hFix : S xBar = xBar)
    (hxMem : xTilde ∈ Metric.closedBall xBar r ∩ D)
    (hxZero : F xTilde = 0)
    (hUniq : ∀ y ∈ Metric.closedBall xBar r ∩ D, F y = 0 → y = xTilde) :
    S xTilde = xTilde :=
  symm_eq_self_of_unique_zero hDom
    (fun x hx hx0 ↦ by rw [hComm x hx, hx0, map_zero])
    (fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (S.le_opNorm (x - y)).trans
        ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_eq (one_mul _)))
    hFix hxMem hxZero hUniq

/-- Full-space (`D = Set.univ`) specialization of `symm_eq_self_of_unique_zero_clm` for an
equivariant bounded linear operator $S : E \to_L E$ with $\|S\| \le 1$ fixing $\bar{x}$. -/
public theorem symm_eq_self_of_unique_zero_clm_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {S : E →L[ℝ] E} {xBar xTilde : E} {r : ℝ}
    (hComm : ∀ x, F (S x) = S (F x))
    (hNorm : ‖S‖ ≤ 1)
    (hFix : S xBar = xBar)
    (hxMem : xTilde ∈ Metric.closedBall xBar r)
    (hxZero : F xTilde = 0)
    (hUniq : ∀ y ∈ Metric.closedBall xBar r, F y = 0 → y = xTilde) :
    S xTilde = xTilde :=
  symm_eq_self_of_unique_zero_clm (D := Set.univ) (Set.mapsTo_univ S Set.univ)
    (fun x _ ↦ hComm x) hNorm hFix ⟨hxMem, trivial⟩ hxZero
    (fun y hy hy0 ↦ hUniq y hy.1 hy0)

end IsolatedZeroSymmetry

section RadiiPolynomialWitnesses

/-- Positive radii-polynomial witness for $F(x) = x^2 - 2$ at $\bar{x} = \frac{3}{2}$ with
$r = \frac{1}{4}$, $Y = \frac{1}{12}$, $Z_1 = 0$, $Z_2 = \frac{2}{3}$:
$p(\frac{1}{4}) = -\frac{7}{48} \le 0$. -/
public lemma radiiPoly_sqrtTwo_le_zero : radiiPoly (1 / 12) 0 (2 / 3) (1 / 4) ≤ 0 := by
  rw [radiiPoly_def]
  norm_num

/-- Contraction bound $Z_1 + Z_2 r = \frac{1}{6} < 1$ for the $\sqrt{2}$ radii-polynomial
witness. -/
public lemma radiiPoly_sqrtTwo_kappa_lt_one : (0 : ℝ) + (2 / 3) * (1 / 4) < 1 := by
  norm_num

/-- Concrete positive validation witness on $\mathbb{R}$: `radiiPolynomial_existsUnique_zero`
certifies a unique root of $x^2 - 2 = 0$ in $\overline{B}(\frac{3}{2}, \frac{1}{4})$. -/
public theorem existsUnique_zero_sq_sub_two_closedBall :
    ∃! x ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4), x ^ 2 - 2 = 0 := by
  let A : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let DF : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  have hY : ‖A ((3 / 2 : ℝ) ^ 2 - 2)‖ ≤ 1 / 12 := by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
    norm_num
  have hZ1 : ‖ContinuousLinearMap.id ℝ ℝ - A.comp (DF (3 / 2 : ℝ))‖ ≤ 0 := by
    have hEq : ContinuousLinearMap.id ℝ ℝ - A.comp (DF (3 / 2 : ℝ)) = 0 := by
      ext
      simp only [A, DF, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_eq_mul, zero_apply]
      ring
    rw [hEq, norm_zero]
  have hDeriv : ∀ z ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4),
      HasFDerivWithinAt (fun x : ℝ ↦ x ^ 2 - 2) (DF z) (Metric.closedBall (3 / 2 : ℝ) (1 / 4)) z :=
    fun z _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).sub_const (2 : ℝ)
      have hfd : HasFDerivAt (fun x : ℝ ↦ x ^ 2 - 2) (DF z) z := by
        convert hd.hasFDerivAt using 1
        ext
        simp [DF]
      exact hfd.hasFDerivWithinAt
  have hZ2 : ∀ z ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4),
      ‖A.comp (DF z - DF (3 / 2 : ℝ))‖ ≤ (2 / 3) * ‖z - 3 / 2‖ := fun z _ ↦ by
    have hEq : A.comp (DF z - DF (3 / 2 : ℝ)) =
        ((2 / 3 : ℝ) * (z - 3 / 2)) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp only [A, DF, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hEq, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.norm_eq_abs]
  have hInj : Function.Injective A := fun x y hxy ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hxy
    linarith
  exact radiiPolynomial_existsUnique_zero (by norm_num) (by norm_num) hY hZ1 hDeriv hZ2
    radiiPoly_sqrtTwo_le_zero radiiPoly_sqrtTwo_kappa_lt_one hInj

/-- Negative radii-polynomial witness for $F(x) = x^2 + 1$ at $\bar{x} = 0$, $r = \frac{1}{2}$,
$Y = 1$, $Z_1 = 0$, $Z_2 = 2$: $p(\frac{1}{2}) = \frac{3}{4} > 0$. -/
public lemma radiiPoly_sq_add_one_pos : 0 < radiiPoly 1 0 2 (1 / 2) := by
  rw [radiiPoly_def]
  norm_num

/-- Nonexistence companion witness on $\mathbb{R}$: $x^2 + 1$ has no zero in
$\overline{B}(0, \frac{1}{2})$. -/
public theorem not_exists_zero_sq_add_one_closedBall :
    ¬ ∃ x ∈ Metric.closedBall (0 : ℝ) (1 / 2), x ^ 2 + 1 = 0 := by
  rintro ⟨x, _, hx⟩
  nlinarith [sq_nonneg x]

/-- Sharpness witness for `symm_eq_self_of_unique_zero_clm`: dropping center invariance
$S(\bar{x}) = \bar{x}$ breaks $S(\tilde{x}) = \tilde{x}$. On $\mathbb{R}$ with $F(x) = x^3 - x$,
$S = -\mathrm{id}$, $\bar{x} = \tilde{x} = 1$, and $r = \frac{1}{2}$, all other hypotheses hold
while $S(\bar{x}) \ne \bar{x}$ and $S(\tilde{x}) \ne \tilde{x}$. -/
public theorem exists_equivariant_unique_zero_not_fixed_of_center_not_fixed :
    ∃ (F : ℝ → ℝ) (S : ℝ →L[ℝ] ℝ) (xBar xTilde r : ℝ),
      ‖S‖ ≤ 1 ∧ (∀ x, F (S x) = S (F x)) ∧
        xTilde ∈ Metric.closedBall xBar r ∧ F xTilde = 0 ∧
        (∀ y ∈ Metric.closedBall xBar r, F y = 0 → y = xTilde) ∧
        S xBar ≠ xBar ∧ S xTilde ≠ xTilde := by
  refine ⟨fun x ↦ x ^ 3 - x, -ContinuousLinearMap.id ℝ ℝ, 1, 1, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_neg, ContinuousLinearMap.norm_id]
  · intro x
    simp only [neg_apply, ContinuousLinearMap.id_apply]
    ring
  · exact Metric.mem_closedBall_self (by norm_num)
  · norm_num
  · intro y hy hy0
    have hy_pos : (1 / 2 : ℝ) ≤ y := by
      have hdist : |y - 1| ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hy
      linarith [(abs_le.mp hdist).1]
    have hfac : y * (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · rcases mul_eq_zero.mp h0 with hyz | hym
      · linarith
      · linarith
    · linarith
  · simp only [neg_apply, ContinuousLinearMap.id_apply]
    norm_num
  · simp only [neg_apply, ContinuousLinearMap.id_apply]
    norm_num

end RadiiPolynomialWitnesses
