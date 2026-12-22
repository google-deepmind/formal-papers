module

public import PaperLib.Geometry.Hyperbolic.Quaternionic.Action

/-!
# Unit-Speed Geodesics, Quaternionic Lines, and Orthogonal Projections

This module develops unit-speed geodesic lines, quaternionic lines ($\mathbb{H}$-lines), the
invariant $\eta$, and closest-point orthogonal projections $\Pi$ (onto $\mathbb{H}$-lines) and
$\Theta$ (onto unit-speed geodesics) in $\mathbf{H}_{\mathbb{H}}^n$.

## Main declarations

- `QuaternionicHyperbolic.exists_normalized_lifts_boundary`,
  `QuaternionicHyperbolic.geodesicLift`, `QuaternionicHyperbolic.geodesicOfLifts`,
  `QuaternionicHyperbolic.bergmanDist_geodesicOfLifts`,
  `QuaternionicHyperbolic.tendsto_geodesicOfLifts_atTop`,
  `QuaternionicHyperbolic.tendsto_geodesicOfLifts_atBot`, `QuaternionicHyperbolic.geodesicRange`:
  normalized boundary lifts, unit-speed geodesics, ideal boundary limits, and geodesic images.
- `QuaternionicHyperbolic.quatLine`, `QuaternionicHyperbolic.quatLineInterior`,
  `QuaternionicHyperbolic.quatLine_eq_of_mem`,
  `QuaternionicHyperbolic.exists_boundary_pair_quatLine_eq`,
  `QuaternionicHyperbolic.mem_quatLine_origin_infty_iff`: quaternionic lines ($\mathbb{H}$-lines).
- `QuaternionicHyperbolic.etaLift`, `QuaternionicHyperbolic.lineProjLift`,
  `QuaternionicHyperbolic.lineProj`, `QuaternionicHyperbolic.geodesicProj`,
  `QuaternionicHyperbolic.geodesicProj_lineProj`: invariant $\eta$ and projections $\Pi, \Theta$.
- `QuaternionicHyperbolic.cosh_half_bergmanDist_quatLineInterior`,
  `QuaternionicHyperbolic.bergmanDist_lineProj_le`,
  `QuaternionicHyperbolic.bergmanDist_eq_lineProj_iff`,
  `QuaternionicHyperbolic.bergmanDist_geodesicProj_le`,
  `QuaternionicHyperbolic.bergmanDist_eq_geodesicProj_iff`,
  `QuaternionicHyperbolic.cosh_half_bergmanInfDist_geodesicRange`,
  `QuaternionicHyperbolic.cosh_half_bergmanInfDist_quatLineInterior_sq`,
  `QuaternionicHyperbolic.cosh_half_bergmanInfDist_geodesicRange_sq`: Pythagorean identities,
  unique closest-point optimality, and $\eta$-distance formulas.

## References

* Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*,
  arXiv:1505.01240 (2015) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Matrix Set Topology
open scoped Quaternion RightActions

namespace QuaternionicHyperbolic
private lemma q_coe_ne_zero {r : ℝ} (hr : r ≠ 0) : (r : ℍ[ℝ]) ≠ 0 :=
  fun h ↦ hr (by simpa using congrArg QuaternionAlgebra.re h)
private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
private lemma q_re_star_mul_self (q : ℍ[ℝ]) : (star q * q).re = ‖q‖ ^ 2 := by
  rw [q_star_mul_self, Quaternion.re_coe]
private lemma q_re_coe_mul (r : ℝ) (q : ℍ[ℝ]) : ((r : ℍ[ℝ]) * q).re = r * q.re := by simp
private lemma q_norm_add_sq (x y : ℍ[ℝ]) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (star y * x).re := by
  rw [← q_re_star_mul_self, star_add, add_mul, mul_add, mul_add]
  simp only [Quaternion.re_add, q_re_star_mul_self]
  rw [show (star x * y).re = (star y * x).re by
    rw [← Quaternion.re_star (star y * x), star_mul, star_star]]; ring
private lemma q_re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]; ring
private lemma q_re_conj {p q : ℍ[ℝ]} (hq : q ≠ 0) : (q * p * q⁻¹).re = p.re := by
  rw [q_re_mul_comm (q * p) q⁻¹, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
private lemma fin_zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
private lemma fin_last_ne_zero {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) :=
  (fin_zero_ne_last hn).symm
private lemma hermQuad_lt_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z) :
    hermQuad z < 0 := isNegative_iff.mp hz
private lemma hermQuad_ne_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z) :
    hermQuad z ≠ 0 := (isNegative_iff.mp hz).ne
private lemma hermForm_swap_neg_one {n : ℕ} {u v : Fin (n + 1) → ℍ[ℝ]} (h : hermForm u v = -1) :
    hermForm v u = -1 := by rw [hermForm_conj_symm, h, star_neg, star_one]
private lemma hermForm_self_of_isNull {n : ℕ} {u : Fin (n + 1) → ℍ[ℝ]} (hu : IsNull u) :
    hermForm u u = 0 := by rw [hermForm_self_eq_coe, hu.hermQuad_eq_zero, Quaternion.coe_zero]
private lemma isLift_mkSpace {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNegative z) :
    IsLift (coeInterior (mkSpace z hz)) z :=
  isLift_iff.mpr ⟨hz.ne_zero, by rw [val_coeInterior, val_mkSpace]⟩
private lemma isLift_mkBoundary {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNull z) :
    IsLift (coeBoundary (mkBoundary z hz)) z :=
  isLift_iff.mpr ⟨hz.ne_zero, by rw [val_coeBoundary, val_mkBoundary]⟩
private lemma isLift_smul_boundary {n : ℕ} {u : Boundary n} {uVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (g : Sp n) : IsLift (coeBoundary (g • u)) (g.val *ᵥ uVec) :=
  coeBoundary_smul g u ▸ hu.smul g
private lemma isLift_smul_interior {n : ℕ} {z : Space n} {zVec : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift (coeInterior z) zVec) (g : Sp n) : IsLift (coeInterior (g • z)) (g.val *ᵥ zVec) :=
  coeInterior_smul g z ▸ hz.smul g
private lemma isLift_origin {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (originPoint hn)) (originLift n) :=
  stdLift_origin hn ▸ isLift_stdLift hn (coeBoundary (originPoint hn))
private lemma isLift_infty {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (inftyPoint hn)) (inftyLift n) :=
  stdLift_infty hn ▸ isLift_stdLift hn (coeBoundary (inftyPoint hn))
private lemma cosh_le_cosh_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : Real.cosh x ≤ Real.cosh y) :
    x ≤ y := by
  by_contra hlt; push Not at hlt
  have hexp_neg : Real.exp (-(x + y)) < 1 :=
    Real.exp_zero ▸ Real.exp_lt_exp.mpr (by linarith [hy])
  have hdiff : Real.cosh x - Real.cosh y =
      (Real.exp x - Real.exp y) * (1 - Real.exp (-(x + y))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, show -(x + y) = -x + -y by ring, Real.exp_add,
      Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos x).ne', (Real.exp_pos y).ne']; ring
  linarith [div_pos (mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)) (sub_pos.mpr hexp_neg))
    zero_lt_two]
private lemma exp_norm_diff_sq (t a b : ℝ) :
    (Real.exp (-t / 2) * a - Real.exp (t / 2) * b) ^ 2 =
      Real.exp (-t) * a ^ 2 + Real.exp t * b ^ 2 - 2 * a * b := by
  have h1 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * (-t / 2) = -t by ring]
  have h2 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * (t / 2) = t by ring]
  have h3 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  calc (Real.exp (-t / 2) * a - Real.exp (t / 2) * b) ^ 2
    _ = Real.exp (-t / 2) ^ 2 * a ^ 2 + Real.exp (t / 2) ^ 2 * b ^ 2 -
        2 * (Real.exp (-t / 2) * Real.exp (t / 2)) * a * b := by ring
    _ = _ := by rw [h1, h2, h3]; ring
section Geodesics
/-- Distinct boundary points $u, v \in \partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$) admit lifts
normalized by $\langle \mathbf{u}, \mathbf{v} \rangle = -1$. -/
theorem exists_normalized_lifts_boundary {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v) :
    ∃ uVec vVec : Fin (n + 1) → ℍ[ℝ],
      IsLift (coeBoundary u) uVec ∧ IsLift (coeBoundary v) vVec ∧ hermForm uVec vVec = -1 := by
  have hu := isLift_stdLift hn (coeBoundary u); have hv := isLift_stdLift hn (coeBoundary v)
  have hc : coeBoundary u ≠ coeBoundary v := fun h ↦ huv (coeBoundary_injective n h)
  have hne := hermForm_ne_zero_of_ne hn hc hu hv
  have hne_vu := hermForm_ne_zero_of_ne hn hc.symm hv hu
  refine ⟨stdLift hn (coeBoundary u), vecScale (stdLift hn (coeBoundary v))
    (-(hermForm (stdLift hn (coeBoundary v)) (stdLift hn (coeBoundary u)))⁻¹),
    hu, hv.vecScale (neg_ne_zero.mpr (inv_ne_zero hne_vu)), ?_⟩
  rw [hermForm_vecScale_right, star_neg, star_inv₀, ← hermForm_conj_symm, neg_mul,
    inv_mul_cancel₀ hne]

/-- Normalized boundary lifts are unique up to
$(\mathbf{u}, \mathbf{v}) \mapsto (\mathbf{u}\lambda, \mathbf{v}\bar{\lambda}^{-1})$. -/
theorem eq_vecScale_of_normalized_lifts_boundary {n : ℕ} {u v : Boundary n}
    {uVec vVec uVec' vVec' : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1)
    (hu' : IsLift (coeBoundary u) uVec') (hv' : IsLift (coeBoundary v) vVec')
    (hnorm' : hermForm uVec' vVec' = -1) :
    ∃ lam : ℍ[ℝ], lam ≠ 0 ∧ uVec' = vecScale uVec lam ∧
      vVec' = vecScale vVec (star lam)⁻¹ := by
  obtain ⟨lam, hlam, rfl⟩ := hu.eq_vecScale hu'; obtain ⟨mu, _, rfl⟩ := hv.eq_vecScale hv'
  rw [hermForm_vecScale_left, hermForm_vecScale_right, hnorm, mul_neg_one, neg_mul,
    neg_inj] at hnorm'
  have h2 : star lam * mu = 1 := by simpa [star_mul, star_star] using congrArg star hnorm'
  refine ⟨lam, hlam, rfl, congrArg (vecScale vVec) ?_⟩
  calc mu = (star lam)⁻¹ * (star lam * mu) := by
        rw [← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hlam), one_mul]
    _ = (star lam)⁻¹ := by rw [h2, mul_one]

/-- Canonical lift $e^{t/2}\mathbf{u} + e^{-t/2}\mathbf{v}$ of a unit-speed geodesic. -/
noncomputable def geodesicLift {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (t : ℝ) :
    Fin (n + 1) → ℍ[ℝ] :=
  vecScale uVec (Real.exp (t / 2)) + vecScale vVec (Real.exp (-t / 2))
theorem geodesicLift_def {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (t : ℝ) :
    geodesicLift uVec vVec t =
      vecScale uVec (Real.exp (t / 2)) + vecScale vVec (Real.exp (-t / 2)) := (rfl)
@[simp, grind =] theorem geodesicLift_apply {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (t : ℝ)
    (i : Fin (n + 1)) :
    geodesicLift uVec vVec t i =
      uVec i * (Real.exp (t / 2) : ℍ[ℝ]) + vVec i * (Real.exp (-t / 2) : ℍ[ℝ]) := by
  rw [geodesicLift_def, Pi.add_apply, vecScale_apply, vecScale_apply]

/-- For null vectors with $\langle \mathbf{u}, \mathbf{v} \rangle = -1$, `geodesicLift` has
constant quadratic value $-2$. -/
theorem hermQuad_geodesicLift {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    hermQuad (geodesicLift uVec vVec t) = -2 := by
  have hexp : (Real.exp (-t / 2) : ℍ[ℝ]) * (Real.exp (t / 2) : ℍ[ℝ]) = 1 := by
    rw [← Quaternion.coe_mul, ← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero,
      Quaternion.coe_one]
  rw [geodesicLift_def, hermQuad_add, hermQuad_vecScale, hu.hermQuad_eq_zero, mul_zero,
    hermQuad_vecScale, hv.hermQuad_eq_zero, mul_zero, hermForm_vecScale_left,
    hermForm_vecScale_right, hnorm, Quaternion.star_coe, mul_neg_one, neg_mul, hexp,
    Quaternion.re_neg, Quaternion.re_one]; ring

/-- For null vectors with $\langle \mathbf{u}, \mathbf{v} \rangle = -1$, `geodesicLift` lies in
the negative cone $V_-$. -/
theorem isNegative_geodesicLift {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    IsNegative (geodesicLift uVec vVec t) := by
  rw [isNegative_iff, hermQuad_geodesicLift hu hv hnorm t]; norm_num

/-- Hermitian pairing between two points on `geodesicLift uVec vVec` for normalized null lifts. -/
theorem hermForm_geodesicLift {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (s t : ℝ) :
    hermForm (geodesicLift uVec vVec s) (geodesicLift uVec vVec t) =
      -((2 * Real.cosh ((s - t) / 2) : ℝ) : ℍ[ℝ]) := by
  have ht1 : hermForm (vecScale uVec (Real.exp (s / 2))) (vecScale vVec (Real.exp (-t / 2))) =
      -(Real.exp ((s - t) / 2) : ℍ[ℝ]) := by
    rw [hermForm_vecScale_left, hermForm_vecScale_right, hnorm, Quaternion.star_coe, mul_neg_one,
      neg_mul, ← Quaternion.coe_mul, ← Real.exp_add, show -t / 2 + s / 2 = (s - t) / 2 by ring]
  have ht2 : hermForm (vecScale vVec (Real.exp (-s / 2))) (vecScale uVec (Real.exp (t / 2))) =
      -(Real.exp (-((s - t) / 2)) : ℍ[ℝ]) := by
    rw [hermForm_vecScale_left, hermForm_vecScale_right, hermForm_swap_neg_one hnorm,
      Quaternion.star_coe, mul_neg_one, neg_mul, ← Quaternion.coe_mul, ← Real.exp_add,
      show t / 2 + -s / 2 = -((s - t) / 2) by ring]
  rw [geodesicLift_def, geodesicLift_def, hermForm_add_left, hermForm_add_right,
    hermForm_add_right, ht1, ht2]
  simp only [hermForm_vecScale_left, hermForm_vecScale_right, hermForm_self_of_isNull hu,
    hermForm_self_of_isNull hv, mul_zero, zero_mul, zero_add, add_zero]
  rw [← neg_add, ← Quaternion.coe_add, Real.cosh_eq]; congr 1; congr 1; ring

/-- Unit-speed geodesic $\gamma_{uv} : \mathbb{R} \to \mathbf{H}_{\mathbb{H}}^n$ associated with
normalized null lifts $\langle \mathbf{u}, \mathbf{v} \rangle = -1$. -/
noncomputable def geodesicOfLifts {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) : Space n :=
  mkSpace (geodesicLift uVec vVec t) (isNegative_geodesicLift hu hv hnorm t)
theorem geodesicOfLifts_def {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    geodesicOfLifts uVec vVec hu hv hnorm t =
      mkSpace (geodesicLift uVec vVec t) (isNegative_geodesicLift hu hv hnorm t) := (rfl)

/-- `geodesicLift uVec vVec t` lifts `geodesicOfLifts uVec vVec hu hv hnorm t`. -/
theorem isLift_geodesicOfLifts {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    IsLift (coeInterior (geodesicOfLifts uVec vVec hu hv hnorm t)) (geodesicLift uVec vVec t) := by
  rw [geodesicOfLifts_def]
  exact isLift_mkSpace (geodesicLift uVec vVec t) (isNegative_geodesicLift hu hv hnorm t)

/-- Unit-speed isometric property: $\rho(\gamma_{uv}(s), \gamma_{uv}(t)) = |s - t|$. -/
@[simp] theorem bergmanDist_geodesicOfLifts {n : ℕ} (hn : 1 ≤ n)
    (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (hu : IsNull uVec) (hv : IsNull vVec)
    (hnorm : hermForm uVec vVec = -1) (s t : ℝ) :
    bergmanDist hn (geodesicOfLifts uVec vVec hu hv hnorm s)
      (geodesicOfLifts uVec vVec hu hv hnorm t) = |s - t| := by
  have hc : Real.cosh (bergmanDist hn (geodesicOfLifts uVec vVec hu hv hnorm s)
      (geodesicOfLifts uVec vVec hu hv hnorm t) / 2) = Real.cosh (|s - t| / 2) := by
    rw [cosh_half_bergmanDist hn (isLift_geodesicOfLifts uVec vVec hu hv hnorm s)
      (isLift_geodesicOfLifts uVec vVec hu hv hnorm t), hermForm_geodesicLift hu hv hnorm s t,
      hermQuad_geodesicLift hu hv hnorm s, hermQuad_geodesicLift hu hv hnorm t, norm_neg,
      Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (mul_pos zero_lt_two (Real.cosh_pos _)),
      show (-2 : ℝ) * -2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
      mul_div_cancel_left₀ _ two_ne_zero, show |s - t| / 2 = |(s - t) / 2| by rw [abs_div, abs_two],
      Real.cosh_abs]
  linarith [Real.cosh_injOn (div_nonneg (bergmanDist_nonneg hn _ _) zero_le_two)
    (div_nonneg (abs_nonneg (s - t)) zero_le_two) hc]

/-- Rescaling normalized lifts $(\mathbf{u}, \mathbf{v}) \mapsto
(\mathbf{u}\lambda, \mathbf{v}\bar{\lambda}^{-1})$ shifts $t$ by $2 \log \|\lambda\|$. -/
theorem geodesicOfLifts_vecScale {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1)
    {lam : ℍ[ℝ]} (hlam : lam ≠ 0) (t : ℝ) :
    geodesicOfLifts (vecScale uVec lam) (vecScale vVec (star lam)⁻¹)
      (hu.vecScale hlam) (hv.vecScale (inv_ne_zero (star_ne_zero.mpr hlam)))
      (by
        rw [hermForm_vecScale_left, hermForm_vecScale_right, star_inv₀, star_star, hnorm,
          mul_neg_one, neg_mul, inv_mul_cancel₀ hlam]) t =
      geodesicOfLifts uVec vVec hu hv hnorm (t + 2 * Real.log ‖lam‖) := by
  apply coeInterior_injective n
  set ω : ℍ[ℝ] := ((‖lam‖⁻¹ : ℝ) : ℍ[ℝ]) * lam
  have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hω_ne : ω ≠ 0 := mul_ne_zero (q_coe_ne_zero (inv_ne_zero hnorm_pos.ne')) hlam
  have hlam_eq : lam = (‖lam‖ : ℍ[ℝ]) * ω := by
    dsimp only [ω]
    rw [← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hnorm_pos.ne', Quaternion.coe_one,
      one_mul]
  have hstar_inv : (star lam)⁻¹ = ((‖lam‖⁻¹ : ℝ) : ℍ[ℝ]) * ω := by
    refine inv_eq_of_mul_eq_one_right ?_; dsimp only [ω]
    rw [← mul_assoc (star lam), ← Quaternion.coe_commutes ‖lam‖⁻¹ (star lam), mul_assoc,
      ← mul_assoc (star lam), ← Quaternion.coe_commutes ‖lam‖⁻¹ (star lam), mul_assoc,
      q_star_mul_self, ← Quaternion.coe_mul, ← Quaternion.coe_mul,
      show ‖lam‖⁻¹ * (‖lam‖⁻¹ * ‖lam‖ ^ 2) = 1 by field_simp [hnorm_pos.ne'], Quaternion.coe_one]
  have hexp1 : (Real.exp ((t + 2 * Real.log ‖lam‖) / 2) : ℍ[ℝ]) =
      (‖lam‖ : ℍ[ℝ]) * (Real.exp (t / 2) : ℍ[ℝ]) := by
    rw [← Quaternion.coe_mul, show (t + 2 * Real.log ‖lam‖) / 2 = Real.log ‖lam‖ + t / 2 by ring,
      Real.exp_add, Real.exp_log hnorm_pos]
  have hexp2 : (Real.exp (-(t + 2 * Real.log ‖lam‖) / 2) : ℍ[ℝ]) =
      ((‖lam‖⁻¹ : ℝ) : ℍ[ℝ]) * (Real.exp (-t / 2) : ℍ[ℝ]) := by
    rw [← Quaternion.coe_mul,
      show -(t + 2 * Real.log ‖lam‖) / 2 = -Real.log ‖lam‖ + -t / 2 by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hnorm_pos]
  have hvec : geodesicLift (vecScale uVec lam) (vecScale vVec (star lam)⁻¹) t =
      vecScale (geodesicLift uVec vVec (t + 2 * Real.log ‖lam‖)) ω := funext fun i ↦ by
    rw [geodesicLift_apply, vecScale_apply, vecScale_apply, vecScale_apply, geodesicLift_apply,
      add_mul, hexp1, hexp2, hstar_inv]; nth_rw 1 [hlam_eq]; congr 1
    · rw [mul_assoc (uVec i), mul_assoc (uVec i), mul_assoc (‖lam‖ : ℍ[ℝ]),
        ← Quaternion.coe_commutes (Real.exp (t / 2)) ω, ← mul_assoc (‖lam‖ : ℍ[ℝ])]
    · rw [mul_assoc (vVec i), mul_assoc (vVec i), mul_assoc ((‖lam‖⁻¹ : ℝ) : ℍ[ℝ]),
        ← Quaternion.coe_commutes (Real.exp (-t / 2)) ω, ← mul_assoc ((‖lam‖⁻¹ : ℝ) : ℍ[ℝ])]
  have hl1 := isLift_geodesicOfLifts (vecScale uVec lam) (vecScale vVec (star lam)⁻¹)
    (hu.vecScale hlam) (hv.vecScale (inv_ne_zero (star_ne_zero.mpr hlam)))
    (by
      rw [hermForm_vecScale_left, hermForm_vecScale_right, star_inv₀, star_star, hnorm,
        mul_neg_one, neg_mul, inv_mul_cancel₀ hlam]) t
  have hl2 := (isLift_geodesicOfLifts uVec vVec hu hv hnorm (t + 2 * Real.log ‖lam‖)).vecScale hω_ne
  rw [← hvec] at hl2; exact hl1.eq_point hl2

/-- Swapping normalized lifts reverses the geodesic: $\gamma_{vu}(t) = \gamma_{uv}(-t)$. -/
theorem geodesicOfLifts_swap {n : ℕ} (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    geodesicOfLifts vVec uVec hv hu
      (by rw [hermForm_conj_symm, hnorm, star_neg, star_one]) t =
      geodesicOfLifts uVec vVec hu hv hnorm (-t) := by
  apply coeInterior_injective n
  have hvec : geodesicLift vVec uVec t = geodesicLift uVec vVec (-t) :=
    funext fun i ↦ by simp only [geodesicLift_apply, neg_neg]; exact add_comm _ _
  have hl1 := isLift_geodesicOfLifts vVec uVec hv hu
    (by rw [hermForm_conj_symm, hnorm, star_neg, star_one]) t
  rw [hvec] at hl1; exact hl1.eq_point (isLift_geodesicOfLifts uVec vVec hu hv hnorm (-t))

/-- $\mathrm{Sp}(n, 1)$-equivariance: $g \cdot \gamma_{\mathbf{u},\mathbf{v}}(t) =
\gamma_{g\mathbf{u}, g\mathbf{v}}(t)$. -/
@[simp] theorem smul_geodesicOfLifts {n : ℕ} (g : Sp n) (uVec vVec : Fin (n + 1) → ℍ[ℝ])
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (t : ℝ) :
    g • geodesicOfLifts uVec vVec hu hv hnorm t =
      geodesicOfLifts (g.val *ᵥ uVec) (g.val *ᵥ vVec) (hu.mulVec g) (hv.mulVec g)
        (by rw [hermForm_mulVec, hnorm]) t := by
  apply coeInterior_injective n
  have hvec : g.val *ᵥ geodesicLift uVec vVec t =
      geodesicLift (g.val *ᵥ uVec) (g.val *ᵥ vVec) t := by
    rw [geodesicLift_def, geodesicLift_def, Matrix.mulVec_add, mulVec_vecScale, mulVec_vecScale]
  have hl := isLift_smul_interior (isLift_geodesicOfLifts uVec vVec hu hv hnorm t) g
  rw [hvec] at hl
  exact hl.eq_point (isLift_geodesicOfLifts (g.val *ᵥ uVec) (g.val *ᵥ vVec)
    (hu.mulVec g) (hv.mulVec g) (by rw [hermForm_mulVec, hnorm]) t)

/-- Vertical geodesic specialization: $\gamma_{o\infty}(t) = \mathrm{verticalGeodesic}\;(-t)$. -/
theorem geodesicOfLifts_origin_infty {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    geodesicOfLifts (originLift n) (inftyLift n) (isNull_originLift hn) (isNull_inftyLift hn)
      (hermForm_originLift_inftyLift hn) t = verticalGeodesic hn (-t) := by
  apply coeInterior_injective n
  have hvec : vecScale (geodesicLift (originLift n) (inftyLift n) t) (Real.exp (-t / 2)) =
      verticalGeodesicLift n (-t) := funext fun i ↦ by
    rw [vecScale_apply, geodesicLift_apply, verticalGeodesicLift_def, Pi.add_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [originLift_of_ne_last (fin_zero_ne_last hn), zero_mul, zero_add, inftyLift_zero,
        neg_one_mul, neg_mul, Pi.single_eq_same, ← Quaternion.coe_mul, ← Real.exp_add,
        show -t / 2 + -t / 2 = -t by ring, add_zero]
    · by_cases hil : i = Fin.last n
      · subst hil
        rw [originLift_last, one_mul, inftyLift_of_ne_zero (fin_last_ne_zero hn), zero_mul,
          add_zero, Pi.single_eq_of_ne (fin_last_ne_zero hn), zero_add, ← Quaternion.coe_mul,
          ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one]
      · simp [originLift_of_ne_last hil, inftyLift_of_ne_zero hi0, Pi.single_eq_of_ne hi0]
  have hl := (isLift_geodesicOfLifts (originLift n) (inftyLift n) (isNull_originLift hn)
    (isNull_inftyLift hn) (hermForm_originLift_inftyLift hn) t).vecScale
    (q_coe_ne_zero (Real.exp_pos (-t / 2)).ne')
  rw [hvec] at hl; exact hl.eq_point (isLift_verticalGeodesic hn (-t))

/-- Reversed vertical geodesic: $\gamma_{\infty o}(t) = \mathrm{verticalGeodesic}\;t$. -/
theorem geodesicOfLifts_infty_origin {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    geodesicOfLifts (inftyLift n) (originLift n) (isNull_inftyLift hn) (isNull_originLift hn)
      (hermForm_inftyLift_originLift hn) t = verticalGeodesic hn t := by
  rw [geodesicOfLifts_swap (originLift n) (inftyLift n) (isNull_originLift hn)
    (isNull_inftyLift hn) (hermForm_originLift_inftyLift hn) t,
    geodesicOfLifts_origin_infty hn (-t), neg_neg]

/-- Forward ideal boundary convergence: $\gamma_{uv}(t) \to u$ as $t \to +\infty$. -/
theorem tendsto_geodesicOfLifts_atTop {n : ℕ} {u : Boundary n}
    (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (hu : IsLift (coeBoundary u) uVec) (hv : IsNull vVec)
    (hnorm : hermForm uVec vVec = -1) :
    Tendsto (fun t ↦ coeInterior (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv hnorm t))
      atTop (𝓝 (coeBoundary u)) := by
  rw [nhds_induced, tendsto_comap_iff]
  set f : ℝ → Fin (n + 1) → ℍ[ℝ] := fun t ↦ uVec + vecScale vVec (Real.exp (-t))
  have hf_lim : Tendsto f atTop (𝓝 uVec) := by
    have hexp : Tendsto (fun t : ℝ ↦ (Real.exp (-t) : ℍ[ℝ])) atTop (𝓝 0) := by
      rw [← Quaternion.coe_zero]
      exact Quaternion.continuous_coe.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hscale : Tendsto (fun t : ℝ ↦ vecScale vVec (Real.exp (-t))) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ by simpa [vecScale_apply] using tendsto_const_nhds.mul hexp
    simpa [f] using tendsto_const_nhds.add hscale
  have hscale_eq : ∀ t : ℝ, f t = vecScale (geodesicLift uVec vVec t) (Real.exp (-t / 2)) :=
    fun t ↦ funext fun i ↦ by
      dsimp only [f]
      rw [Pi.add_apply, vecScale_apply, vecScale_apply, geodesicLift_apply, add_mul, mul_assoc,
        mul_assoc, ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Real.exp_add, ← Real.exp_add,
        show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one,
        show -t / 2 + -t / 2 = -t by ring]
  have hne : ∀ t : ℝ, f t ≠ 0 := fun t ↦ by
    rw [hscale_eq t]
    exact vecScale_eq_zero_iff.not.mpr (by
      push Not; exact ⟨(isNegative_geodesicLift hu.isNull_of_boundary hv hnorm t).ne_zero,
        q_coe_ne_zero (Real.exp_pos (-t / 2)).ne'⟩)
  have hproj_eq : ∀ t : ℝ,
      (ClosedSpace.val ∘ fun s ↦
        coeInterior (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv hnorm s)) t =
        project (f t) (hne t) := fun t ↦ by
    dsimp only [Function.comp_apply]; rw [val_coeInterior, geodesicOfLifts_def, val_mkSpace]
    exact (project_eq_iff _ (hne t)).mpr
      ⟨(Real.exp (-t / 2) : ℍ[ℝ]), q_coe_ne_zero (Real.exp_pos (-t / 2)).ne', hscale_eq t⟩
  have hproj_lim := (continuous_project n).continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr hf_lim :
      Tendsto (fun t : ℝ ↦ (⟨f t, hne t⟩ : {z : Fin (n + 1) → ℍ[ℝ] // z ≠ 0}))
        atTop (𝓝 ⟨uVec, hu.ne_zero⟩))
  rw [Function.comp_def] at hproj_lim
  have hu_proj : project uVec hu.ne_zero = (coeBoundary u).val := hu.project_eq
  rw [← hu_proj]; exact hproj_lim.congr fun t ↦ (hproj_eq t).symm

/-- Backward ideal boundary convergence: $\gamma_{uv}(t) \to v$ as $t \to -\infty$. -/
theorem tendsto_geodesicOfLifts_atBot {n : ℕ} {v : Boundary n}
    (uVec vVec : Fin (n + 1) → ℍ[ℝ]) (hu : IsNull uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) :
    Tendsto (fun t ↦ coeInterior (geodesicOfLifts uVec vVec hu hv.isNull_of_boundary hnorm t))
      atBot (𝓝 (coeBoundary v)) := by
  refine ((tendsto_geodesicOfLifts_atTop vVec uVec hv hu (hermForm_swap_neg_one hnorm)).comp
    tendsto_neg_atBot_atTop).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [geodesicOfLifts_swap uVec vVec hu hv.isNull_of_boundary hnorm (-t), neg_neg]

/-- Lift-independent image $\gamma_{uv}(\mathbb{R}) \subseteq \mathbf{H}_{\mathbb{H}}^n$. -/
noncomputable def geodesicRange {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v) :
    Set (Space n) :=
  let h := exists_normalized_lifts_boundary hn huv
  Set.range (geodesicOfLifts h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.1.isNull_of_boundary
    h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2)
theorem geodesicRange_def {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v) :
    geodesicRange hn u v huv =
      let h := exists_normalized_lifts_boundary hn huv
      Set.range (geodesicOfLifts h.choose h.choose_spec.choose
        h.choose_spec.choose_spec.1.isNull_of_boundary
        h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2) := (rfl)

/-- Membership in `geodesicRange` relative to any fixed normalized lifts of $(u, v)$. -/
theorem mem_geodesicRange_iff {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {uVec vVec : Fin (n + 1) → ℍ[ℝ]} (hu : IsLift (coeBoundary u) uVec)
    (hv : IsLift (coeBoundary v) vVec) (hnorm : hermForm uVec vVec = -1) {w : Space n} :
    w ∈ geodesicRange hn u v huv ↔
      ∃ t : ℝ,
        w = geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t := by
  rw [geodesicRange_def, Set.mem_range]
  set h := exists_normalized_lifts_boundary hn huv
  obtain ⟨lam, hlam, hu_eq, hv_eq⟩ := eq_vecScale_of_normalized_lifts_boundary
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2
    hu hv hnorm
  refine ⟨fun ⟨t, hw⟩ ↦ ⟨t - 2 * Real.log ‖lam‖, ?_⟩, fun ⟨t, hw⟩ ↦ ⟨t + 2 * Real.log ‖lam‖, ?_⟩⟩
  · subst hw hu_eq hv_eq; rw [geodesicOfLifts_vecScale _ _ _ _ _ hlam, sub_add_cancel]
  · subst hw hu_eq hv_eq; exact (geodesicOfLifts_vecScale _ _ _ _ _ hlam t).symm

/-- `geodesicRange` equals `Set.range (geodesicOfLifts ...)` for any normalized boundary lifts. -/
theorem geodesicRange_eq_range {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {uVec vVec : Fin (n + 1) → ℍ[ℝ]} (hu : IsLift (coeBoundary u) uVec)
    (hv : IsLift (coeBoundary v) vVec) (hnorm : hermForm uVec vVec = -1) :
    geodesicRange hn u v huv =
      Set.range (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm) := by
  ext w; rw [mem_geodesicRange_iff hn huv hu hv hnorm, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Symmetry of the unoriented geodesic image. -/
theorem geodesicRange_comm {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v) :
    geodesicRange hn u v huv = geodesicRange hn v u huv.symm := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv; ext w
  rw [mem_geodesicRange_iff hn huv hu hv hnorm,
    mem_geodesicRange_iff hn huv.symm hv hu (hermForm_swap_neg_one hnorm)]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩⟩
  · rw [ht, geodesicOfLifts_swap uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm (-t),
      neg_neg]
  · rw [ht, geodesicOfLifts_swap uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t]

/-- $\mathrm{Sp}(n, 1)$-equivariance of `geodesicRange`. -/
theorem smul_geodesicRange {n : ℕ} (hn : 1 ≤ n) (g : Sp n) {u v : Boundary n} (huv : u ≠ v) :
    (g • ·) '' geodesicRange hn u v huv =
      geodesicRange hn (g • u) (g • v) (fun h ↦ huv (MulAction.injective g h)) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hgnorm : hermForm (g.val *ᵥ uVec) (g.val *ᵥ vVec) = -1 := by rw [hermForm_mulVec, hnorm]
  ext w; rw [Set.mem_image, mem_geodesicRange_iff hn _ (isLift_smul_boundary hu g)
    (isLift_smul_boundary hv g) hgnorm]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun ⟨t, hw⟩ ↦ ?_⟩
  · subst hw; obtain ⟨t, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hx
    exact ⟨t, smul_geodesicOfLifts g uVec vVec _ _ hnorm t⟩
  · subst hw; exact ⟨geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t,
      (mem_geodesicRange_iff hn huv hu hv hnorm).mpr ⟨t, rfl⟩,
      smul_geodesicOfLifts g uVec vVec _ _ hnorm t⟩

/-- The geodesic image connecting $o$ and $\infty$ is `Set.range (verticalGeodesic hn)`. -/
theorem geodesicRange_origin_infty {n : ℕ} (hn : 1 ≤ n) :
    geodesicRange hn (originPoint hn) (inftyPoint hn) (inftyPoint_ne_originPoint hn).symm =
      Set.range (verticalGeodesic hn) := by
  rw [geodesicRange_eq_range hn (inftyPoint_ne_originPoint hn).symm
    (isLift_origin hn) (isLift_infty hn) (hermForm_originLift_inftyLift hn)]
  ext w; simp only [Set.mem_range, geodesicOfLifts_origin_infty hn]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
end Geodesics
section QuaternionicLines
/-- The quaternionic line $L_{uv} \subseteq \overline{\mathbf{H}_{\mathbb{H}}^n}$ spanned by $u, v$.
-/
def quatLine {n : ℕ} (u v : ClosedSpace n) : Set (ClosedSpace n) :=
  {w | ∃ (uVec vVec : Fin (n + 1) → ℍ[ℝ]), IsLift u uVec ∧ IsLift v vVec ∧
    ∃ a b : ℍ[ℝ], IsLift w (vecScale uVec a + vecScale vVec b)}
theorem quatLine_def {n : ℕ} (u v : ClosedSpace n) :
    quatLine u v = {w | ∃ (uVec vVec : Fin (n + 1) → ℍ[ℝ]), IsLift u uVec ∧ IsLift v vVec ∧
      ∃ a b : ℍ[ℝ], IsLift w (vecScale uVec a + vecScale vVec b)} := (rfl)

/-- The interior trace $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$ of $L_{uv}$. -/
def quatLineInterior {n : ℕ} (u v : ClosedSpace n) : Set (Space n) :=
  coeInterior ⁻¹' quatLine u v
theorem quatLineInterior_def {n : ℕ} (u v : ClosedSpace n) :
    quatLineInterior u v = coeInterior ⁻¹' quatLine u v := (rfl)
@[simp, grind =] theorem mem_quatLineInterior_iff {n : ℕ} {u v : ClosedSpace n} {z : Space n} :
    z ∈ quatLineInterior u v ↔ coeInterior z ∈ quatLine u v := Iff.rfl

/-- Lift-independent membership characterization of `quatLine u v` for any fixed lifts of $u, v$. -/
theorem mem_quatLine_iff {n : ℕ} {u v w : ClosedSpace n} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift u uVec) (hv : IsLift v vVec) :
    w ∈ quatLine u v ↔ ∃ a b : ℍ[ℝ], IsLift w (vecScale uVec a + vecScale vVec b) := by
  refine ⟨fun ⟨uVec', vVec', hu', hv', a, b, hw⟩ ↦ ?_,
    fun ⟨a, b, hw⟩ ↦ ⟨uVec, vVec, hu, hv, a, b, hw⟩⟩
  obtain ⟨p, _, rfl⟩ := hu.eq_vecScale hu'; obtain ⟨q, _, rfl⟩ := hv.eq_vecScale hv'
  exact ⟨p * a, q * b, by simpa only [vecScale_mul] using hw⟩

/-- The first generator $u$ belongs to `quatLine u v`. -/
@[simp] theorem left_mem_quatLine {n : ℕ} (u v : ClosedSpace n) : u ∈ quatLine u v := by
  obtain ⟨uVec, hu⟩ := exists_isLift u; obtain ⟨vVec, hv⟩ := exists_isLift v
  exact (mem_quatLine_iff hu hv).mpr ⟨1, 0, by simpa using hu⟩
/-- The second generator $v$ belongs to `quatLine u v`. -/
@[simp] theorem right_mem_quatLine {n : ℕ} (u v : ClosedSpace n) : v ∈ quatLine u v := by
  obtain ⟨uVec, hu⟩ := exists_isLift u; obtain ⟨vVec, hv⟩ := exists_isLift v
  exact (mem_quatLine_iff hu hv).mpr ⟨0, 1, by simpa using hv⟩

/-- Symmetry of quaternionic lines: $L_{uv} = L_{vu}$. -/
theorem quatLine_comm {n : ℕ} (u v : ClosedSpace n) : quatLine u v = quatLine v u := by
  obtain ⟨uVec, hu⟩ := exists_isLift u; obtain ⟨vVec, hv⟩ := exists_isLift v
  ext w; rw [mem_quatLine_iff hu hv, mem_quatLine_iff hv hu]
  exact ⟨fun ⟨a, b, hw⟩ ↦ ⟨b, a, by rwa [add_comm]⟩, fun ⟨b, a, hw⟩ ↦ ⟨a, b, by rwa [add_comm]⟩⟩
/-- Symmetry of interior traces of quaternionic lines. -/
theorem quatLineInterior_comm {n : ℕ} (u v : ClosedSpace n) :
    quatLineInterior u v = quatLineInterior v u := by
  rw [quatLineInterior_def, quatLineInterior_def, quatLine_comm]

/-- $\mathrm{Sp}(n, 1)$-equivariance of `quatLine`: $g(L_{uv}) = L_{g(u)g(v)}$. -/
theorem smul_quatLine {n : ℕ} (g : Sp n) (u v : ClosedSpace n) :
    (g • ·) '' quatLine u v = quatLine (g • u) (g • v) := by
  obtain ⟨uVec, hu⟩ := exists_isLift u; obtain ⟨vVec, hv⟩ := exists_isLift v
  ext w; rw [Set.mem_image, mem_quatLine_iff (hu.smul g) (hv.smul g)]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun ⟨a, b, hlift⟩ ↦ ?_⟩
  · subst hw; obtain ⟨a, b, hlift⟩ := (mem_quatLine_iff hu hv).mp hx; have hs := hlift.smul g
    exact ⟨a, b, by rwa [Matrix.mulVec_add, mulVec_vecScale, mulVec_vecScale] at hs⟩
  · have hs := hlift.smul g⁻¹; rw [Matrix.mulVec_add, mulVec_vecScale, mulVec_vecScale] at hs
    have hinv : ∀ x, (g⁻¹).val *ᵥ (g.val *ᵥ x) = x := fun x ↦ by
      rw [Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val, Matrix.one_mulVec]
    rw [hinv uVec, hinv vVec] at hs
    exact ⟨g⁻¹ • w, (mem_quatLine_iff hu hv).mpr ⟨a, b, hs⟩, smul_inv_smul g w⟩

/-- $\mathrm{Sp}(n, 1)$-equivariance of `quatLineInterior`. -/
theorem smul_quatLineInterior {n : ℕ} (g : Sp n) (u v : ClosedSpace n) :
    (g • ·) '' quatLineInterior u v = quatLineInterior (g • u) (g • v) := by
  ext z; simp only [Set.mem_image, mem_quatLineInterior_iff, ← smul_quatLine g u v]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ⟨coeInterior x, hx, hz ▸ (coeInterior_smul g x).symm⟩,
    fun ⟨w, hw, heq⟩ ↦ ?_⟩
  have hz : coeInterior (g⁻¹ • z) = w := by rw [coeInterior_smul, ← heq, inv_smul_smul]
  exact ⟨g⁻¹ • z, hz.symm ▸ hw, smul_inv_smul g z⟩
private lemma det2_quat_invertible {a₁ b₁ a₂ b₂ : ℍ[ℝ]}
    (hdep : ¬ ∃ q : ℍ[ℝ], a₂ = a₁ * q ∧ b₂ = b₁ * q) (ha : a₁ ≠ 0 ∨ b₁ ≠ 0) :
    ∃ c₁ d₁ c₂ d₂ : ℍ[ℝ],
      a₁ * c₁ + a₂ * d₁ = 1 ∧ b₁ * c₁ + b₂ * d₁ = 0 ∧
      a₁ * c₂ + a₂ * d₂ = 0 ∧ b₁ * c₂ + b₂ * d₂ = 1 := by
  rcases ne_or_eq a₁ 0 with ha₁ | rfl
  · have hb : b₂ - b₁ * a₁⁻¹ * a₂ ≠ 0 := fun h ↦ hdep ⟨a₁⁻¹ * a₂,
      by rw [← mul_assoc, mul_inv_cancel₀ ha₁, one_mul], by rw [sub_eq_zero.mp h, mul_assoc]⟩
    set δ := (b₂ - b₁ * a₁⁻¹ * a₂)⁻¹
    refine ⟨a₁⁻¹ + a₁⁻¹ * a₂ * δ * b₁ * a₁⁻¹, -(δ * b₁ * a₁⁻¹), -(a₁⁻¹ * a₂ * δ), δ,
      by simp only [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha₁, one_mul]; abel, ?_,
      by simp only [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha₁, one_mul, neg_add_cancel], ?_⟩
    · calc b₁ * (a₁⁻¹ + a₁⁻¹ * a₂ * δ * b₁ * a₁⁻¹) + b₂ * -(δ * b₁ * a₁⁻¹)
        _ = (b₁ - (b₂ - b₁ * a₁⁻¹ * a₂) * δ * b₁) * a₁⁻¹ := by
            simp only [mul_add, sub_mul, mul_neg, mul_assoc]; abel
        _ = 0 := by rw [mul_inv_cancel₀ hb, one_mul, sub_self, zero_mul]
    · calc b₁ * -(a₁⁻¹ * a₂ * δ) + b₂ * δ
        _ = (b₂ - b₁ * a₁⁻¹ * a₂) * δ := by simp only [mul_neg, sub_mul, mul_assoc]; abel
        _ = 1 := mul_inv_cancel₀ hb
  · have hb₁ : b₁ ≠ 0 := ha.resolve_left (not_not.mpr rfl)
    have ha₂ : a₂ ≠ 0 := fun h ↦ hdep ⟨b₁⁻¹ * b₂, by rw [h, zero_mul],
      by rw [← mul_assoc, mul_inv_cancel₀ hb₁, one_mul]⟩
    exact ⟨-(b₁⁻¹ * b₂ * a₂⁻¹), a₂⁻¹, b₁⁻¹, 0, by simp [mul_inv_cancel₀ ha₂],
      by simp only [mul_neg, ← mul_assoc, mul_inv_cancel₀ hb₁, one_mul, neg_add_cancel],
      by simp, by simp [mul_inv_cancel₀ hb₁]⟩

/-- Distinct points $u', v' \in L_{uv}$ span the same $\mathbb{H}$-line: $L_{u'v'} = L_{uv}$. -/
theorem quatLine_eq_of_mem {n : ℕ} {u v u' v' : ClosedSpace n}
    (hu' : u' ∈ quatLine u v) (hv' : v' ∈ quatLine u v) (hu'v' : u' ≠ v') :
    quatLine u' v' = quatLine u v := by
  obtain ⟨uVec, hu⟩ := exists_isLift u; obtain ⟨vVec, hv⟩ := exists_isLift v
  obtain ⟨a₁, b₁, hu'Lift⟩ := (mem_quatLine_iff hu hv).mp hu'
  obtain ⟨a₂, b₂, hv'Lift⟩ := (mem_quatLine_iff hu hv).mp hv'
  set uVec' := vecScale uVec a₁ + vecScale vVec b₁; set vVec' := vecScale uVec a₂ + vecScale vVec b₂
  have hsub : quatLine u' v' ⊆ quatLine u v := fun w hw ↦ by
    obtain ⟨c, d, hwLift⟩ := (mem_quatLine_iff hu'Lift hv'Lift).mp hw
    refine (mem_quatLine_iff hu hv).mpr ⟨a₁ * c + a₂ * d, b₁ * c + b₂ * d, ?_⟩
    rwa [← show vecScale uVec' c + vecScale vVec' d =
      vecScale uVec (a₁ * c + a₂ * d) + vecScale vVec (b₁ * c + b₂ * d) by
      dsimp only [uVec', vVec']; simp only [vecScale_add_left, vecScale_mul, vecScale_add_right]
      abel]
  have ha1b1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hu'Lift.ne_zero (by simp [uVec'])
  have hdep : ¬ ∃ q : ℍ[ℝ], a₂ = a₁ * q ∧ b₂ = b₁ * q := by
    rintro ⟨q, rfl, rfl⟩
    have hveq : vVec' = vecScale uVec' q := by
      dsimp only [uVec', vVec']; simp only [vecScale_add_left, vecScale_mul]
    exact hu'v' ((hveq ▸ hu'Lift.vecScale fun h0 ↦ hv'Lift.ne_zero
      (by rw [hveq, h0, vecScale_zero])).eq_point hv'Lift)
  obtain ⟨c₁, d₁, c₂, d₂, hc1, hc2, hd1, hd2⟩ := det2_quat_invertible hdep ha1b1
  have hu_in : uVec = vecScale uVec' c₁ + vecScale vVec' d₁ := by
    dsimp only [uVec', vVec']
    calc uVec = vecScale uVec (a₁ * c₁ + a₂ * d₁) + vecScale vVec (b₁ * c₁ + b₂ * d₁) := by
          rw [hc1, hc2, vecScale_one, vecScale_zero, add_zero]
      _ = _ := by simp only [vecScale_add_left, vecScale_mul, vecScale_add_right]; abel
  have hv_in : vVec = vecScale uVec' c₂ + vecScale vVec' d₂ := by
    dsimp only [uVec', vVec']
    calc vVec = vecScale uVec (a₁ * c₂ + a₂ * d₂) + vecScale vVec (b₁ * c₂ + b₂ * d₂) := by
          rw [hd1, hd2, vecScale_zero, vecScale_one, zero_add]
      _ = _ := by simp only [vecScale_add_left, vecScale_mul, vecScale_add_right]; abel
  refine Set.Subset.antisymm hsub fun w hw ↦ ?_
  obtain ⟨p, q, hwLift⟩ := (mem_quatLine_iff hu hv).mp hw
  refine (mem_quatLine_iff hu'Lift hv'Lift).mpr ⟨c₁ * p + c₂ * q, d₁ * p + d₂ * q, ?_⟩
  rwa [← show vecScale uVec p + vecScale vVec q =
    vecScale uVec' (c₁ * p + c₂ * q) + vecScale vVec' (d₁ * p + d₂ * q) by
    conv_lhs => rw [hu_in, hv_in]
    simp only [vecScale_add_left, vecScale_mul, vecScale_add_right]; abel]
private lemma exists_boundary_pair_of_interior_left {n : ℕ} (hn : 1 ≤ n)
    {u : Space n} {v : ClosedSpace n} (huv : coeInterior u ≠ v) :
    ∃ u₀ v₀ : Boundary n, u₀ ≠ v₀ ∧
      quatLine (coeBoundary u₀) (coeBoundary v₀) = quatLine (coeInterior u) v := by
  set uVec := stdLift hn (coeInterior u)
  have huLift : IsLift (coeInterior u) uVec := isLift_stdLift hn (coeInterior u)
  have hvLift₀ := isLift_stdLift hn v
  set vVec := vecScale (stdLift hn v) (-(hermForm (stdLift hn v) uVec)⁻¹)
  have hvLift : IsLift v vVec := hvLift₀.vecScale
    (neg_ne_zero.mpr (inv_ne_zero (hermForm_ne_zero_of_ne hn huv.symm hvLift₀ huLift)))
  have hnorm : hermForm uVec vVec = -1 := by
    dsimp only [vVec]
    rw [hermForm_vecScale_right, star_neg, star_inv₀, ← hermForm_conj_symm, neg_mul,
      inv_mul_cancel₀ (hermForm_ne_zero_of_ne hn huv huLift hvLift₀)]
  have huNeg := huLift.isNegative_of_interior; have hqu_neg := hermQuad_lt_zero huNeg
  have hnot_scale : ¬ ∃ q : ℍ[ℝ], vVec = vecScale uVec q := fun ⟨q, hq⟩ ↦
    huv ((hq ▸ huLift.vecScale fun h0 ↦ hvLift.ne_zero (by rw [hq, h0, vecScale_zero])).eq_point
      hvLift)
  have hdisc_pos : 0 < 1 - hermQuad uVec * hermQuad vVec := by
    rcases isNonPos_iff_isNegative_or_isNull.mp hvLift.isNonPos with hvNeg | hvNull
    · obtain ⟨hle, heq_iff⟩ := reversed_cauchy_schwarz hn huNeg hvNeg
      have hlt := lt_of_le_of_ne hle fun heq ↦ hnot_scale (heq_iff.mp heq)
      rw [hnorm, norm_neg, norm_one, one_pow] at hlt; linarith
    · rw [hvNull.hermQuad_eq_zero, mul_zero, sub_zero]; exact zero_lt_one
  set d := Real.sqrt (1 - hermQuad uVec * hermQuad vVec)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = 1 - hermQuad uVec * hermQuad vVec := Real.sq_sqrt hdisc_pos.le
  set s₁ : ℝ := (1 + d) / hermQuad uVec; set s₂ : ℝ := (1 - d) / hermQuad uVec
  have hs_ne : s₁ ≠ s₂ := fun h ↦ by linarith [(div_left_inj₀ hqu_neg.ne).mp h]
  have hnull : ∀ s : ℝ, hermQuad uVec * s ^ 2 - 2 * s + hermQuad vVec = 0 →
      IsNull (vecScale uVec (s : ℍ[ℝ]) + vVec) := fun s _ ↦ isNull_iff.mpr
    ⟨fun h0 ↦ hnot_scale ⟨-(s : ℍ[ℝ]), by
      rw [vecScale_neg_right]; exact eq_neg_of_add_eq_zero_right h0⟩, by
      rw [hermQuad_add, hermQuad_vecScale, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs,
        hermForm_vecScale_left, hnorm, neg_one_mul, Quaternion.re_neg, Quaternion.re_coe]; linarith⟩
  have hn₁ := hnull s₁ (by dsimp only [s₁]; field_simp [hqu_neg.ne]; nlinarith [hd_sq])
  have hn₂ := hnull s₂ (by dsimp only [s₂]; field_simp [hqu_neg.ne]; nlinarith [hd_sq])
  set u₀ : Boundary n := mkBoundary (vecScale uVec (s₁ : ℍ[ℝ]) + vVec) hn₁
  set v₀ : Boundary n := mkBoundary (vecScale uVec (s₂ : ℍ[ℝ]) + vVec) hn₂
  have hl₁ : IsLift (coeBoundary u₀) _ := isLift_mkBoundary _ hn₁
  have hl₂ : IsLift (coeBoundary v₀) _ := isLift_mkBoundary _ hn₂
  have hu₀_mem := (mem_quatLine_iff huLift hvLift).mpr ⟨(s₁ : ℍ[ℝ]), 1, by simpa using hl₁⟩
  have hv₀_mem := (mem_quatLine_iff huLift hvLift).mpr ⟨(s₂ : ℍ[ℝ]), 1, by simpa using hl₂⟩
  have hu₀v₀ : u₀ ≠ v₀ := fun heq ↦ by
    obtain ⟨q, _, hq⟩ := hl₁.eq_vecScale (heq ▸ hl₂)
    have hdiff : vecScale uVec ((s₂ : ℍ[ℝ]) - (s₁ : ℍ[ℝ]) * q) + vecScale vVec (1 - q) = 0 :=
      funext fun i ↦ by
        have hi := congrFun hq i; simp only [Pi.add_apply, Pi.zero_apply, vecScale_apply] at hi ⊢
        rw [add_mul, mul_assoc] at hi; rw [mul_sub, mul_sub, mul_one]
        calc uVec i * ↑s₂ - uVec i * (↑s₁ * q) + (vVec i - vVec i * q)
          _ = (uVec i * ↑s₂ + vVec i) - (uVec i * (↑s₁ * q) + vVec i * q) := by abel
          _ = 0 := sub_eq_zero.mpr hi
    have hq1 : q = 1 := by
      by_contra hne1; have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
      have h2 : vecScale vVec (1 - q) = vecScale uVec (-((s₂ : ℍ[ℝ]) - (s₁ : ℍ[ℝ]) * q)) := by
        rw [vecScale_neg_right]; exact eq_neg_of_add_eq_zero_right hdiff
      have h3 := congrArg (fun w ↦ vecScale w (1 - q)⁻¹) h2
      simp only [vecScale_mul, mul_inv_cancel₀ h1q, vecScale_one] at h3; exact hnot_scale ⟨_, h3⟩
    rw [hq1, mul_one, sub_self, vecScale_zero, add_zero, vecScale_eq_zero_iff] at hdiff
    have hs_re :=
      congrArg QuaternionAlgebra.re (sub_eq_zero.mp (hdiff.resolve_left huLift.ne_zero))
    simp only [Quaternion.re_coe] at hs_re; exact hs_ne hs_re.symm
  exact ⟨u₀, v₀, hu₀v₀,
    quatLine_eq_of_mem hu₀_mem hv₀_mem (fun h ↦ hu₀v₀ (coeBoundary_injective n h))⟩

/-- Every $\mathbb{H}$-line $L_{uv}$ ($u \ne v$, $n \ge 1$) is spanned by two distinct ideal
boundary points $u_0, v_0 \in \partial\mathbf{H}_{\mathbb{H}}^n$. -/
theorem exists_boundary_pair_quatLine_eq {n : ℕ} (hn : 1 ≤ n) {u v : ClosedSpace n}
    (huv : u ≠ v) :
    ∃ u₀ v₀ : Boundary n, u₀ ≠ v₀ ∧ quatLine (coeBoundary u₀) (coeBoundary v₀) = quatLine u v := by
  rcases eq_coeInterior_or_coeBoundary u with ⟨u', rfl⟩ | ⟨u₀, rfl⟩
  · exact exists_boundary_pair_of_interior_left hn huv
  · rcases eq_coeInterior_or_coeBoundary v with ⟨v', rfl⟩ | ⟨v₀, rfl⟩
    · rw [quatLine_comm]; exact exists_boundary_pair_of_interior_left hn huv.symm
    · exact ⟨u₀, v₀, fun h ↦ huv (congrArg coeBoundary h), rfl⟩

/-- The geodesic connecting $u \ne v$ lies in `quatLineInterior (coeBoundary u) (coeBoundary v)`. -/
theorem geodesicRange_subset_quatLineInterior {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n)
    (huv : u ≠ v) :
    geodesicRange hn u v huv ⊆ quatLineInterior (coeBoundary u) (coeBoundary v) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  intro w hw; obtain ⟨t, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hw
  rw [mem_quatLineInterior_iff, mem_quatLine_iff hu hv]
  exact ⟨(Real.exp (t / 2) : ℍ[ℝ]), (Real.exp (-t / 2) : ℍ[ℝ]),
    isLift_geodesicOfLifts uVec vVec _ _ hnorm t⟩

/-- Siegel coordinate characterization of $L_{o\infty}$: $w \in L_{o\infty}$ iff $w = \infty$ or
$w \ne \infty$ has Siegel coordinates $(x, 0, \dots, 0)^T$ with $\mathrm{Re}(x) \le 0$. -/
theorem mem_quatLine_origin_infty_iff {n : ℕ} (hn : 1 ≤ n) {w : ClosedSpace n} :
    w ∈ quatLine (coeBoundary (originPoint hn)) (coeBoundary (inftyPoint hn)) ↔
      w = coeBoundary (inftyPoint hn) ∨
        (w ≠ coeBoundary (inftyPoint hn) ∧
          ∃ x : ℍ[ℝ], x.re ≤ 0 ∧ siegelCoord hn w = Pi.single ⟨0, hn⟩ x) := by
  rw [mem_quatLine_iff (isLift_origin hn) (isLift_infty hn)]
  constructor
  · rintro ⟨a, b, hwLift⟩
    by_cases ha : a = 0
    · subst ha; left
      exact hwLift.eq_point ((isLift_iff_last_eq_zero hn hwLift.isNonPos).mpr
        (by simp [fin_last_ne_zero hn]))
    · right
      have hw_ne : w ≠ coeBoundary (inftyPoint hn) := fun h ↦
        (by simpa [fin_last_ne_zero hn] using ha :
          (vecScale (originLift n) a + vecScale (inftyLift n) b) (Fin.last n) ≠ 0)
          ((isLift_iff_last_eq_zero hn hwLift.isNonPos).mp (h ▸ hwLift))
      have hstd : stdLift hn w =
          vecScale (vecScale (originLift n) a + vecScale (inftyLift n) b) a⁻¹ :=
        (eq_stdLift_of_isLift_of_last_eq_one hn (hwLift.vecScale (inv_ne_zero ha))
          (by simp [fin_last_ne_zero hn, mul_inv_cancel₀ ha])).symm
      have hmid : ∀ k : Fin (n - 1), stdLift hn w (midIdx k) = 0 := fun k ↦ by
        rw [hstd]
        simp [originLift_of_ne_last (midIdx_ne_last k), inftyLift_of_ne_zero (midIdx_ne_zero k)]
      have hq_le := (isLift_stdLift hn w).isNonPos.hermQuad_nonpos
      rw [hermQuad_stdLift_eq hn hw_ne,
        Finset.sum_eq_zero (fun k _ ↦ by rw [hmid k, norm_zero, zero_pow two_ne_zero]),
        add_zero] at hq_le
      refine ⟨hw_ne, stdLift hn w 0, by linarith, funext fun i ↦ ?_⟩
      rw [siegelCoord_apply]
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0; simp
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        have hidx : i.castSucc = midIdx ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by simp [val_midIdx]; omega)
        rw [hidx, hmid, Pi.single_eq_of_ne hi0]
  · rintro (rfl | ⟨hw_ne, x, _, hsc⟩)
    · exact ⟨0, 1, by simpa using isLift_infty hn⟩
    · refine ⟨1, -x, ?_⟩
      have hw0 : stdLift hn w 0 = x := by simpa [siegelCoord_apply] using congrFun hsc ⟨0, hn⟩
      have heq : vecScale (originLift n) 1 + vecScale (inftyLift n) (-x) =
          stdLift hn w := funext fun i ↦ by
        by_cases hi0 : i = 0
        · subst hi0; simp [originLift_of_ne_last (fin_zero_ne_last hn), hw0]
        · by_cases hil : i = Fin.last n
          · subst hil; simp [fin_last_ne_zero hn, stdLift_last_eq_one_of_ne_infty hn hw_ne]
          · let j : Fin n :=
              ⟨i.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hil (Fin.ext h)⟩
            have hj0 : j ≠ ⟨0, hn⟩ := fun h ↦ hi0 (Fin.ext (by simpa [j] using congrArg Fin.val h))
            have hwi : stdLift hn w i = 0 := by
              rw [show i = j.castSucc from Fin.ext rfl, ← siegelCoord_apply, hsc,
                Pi.single_eq_of_ne hj0]
            simp [originLift_of_ne_last hil, inftyLift_of_ne_zero hi0, hwi]
      rw [heq]; exact isLift_stdLift hn w
end QuaternionicLines
section ProjectionsAndEta
/-- The quaternionic invariant $\eta(\mathbf{u}, \mathbf{v}, \mathbf{z}) =
\langle \mathbf{u}, \mathbf{z} \rangle \langle \mathbf{u}, \mathbf{v} \rangle^{-1}
\langle \mathbf{z}, \mathbf{v} \rangle \langle \mathbf{z}, \mathbf{z} \rangle^{-1}$. -/
noncomputable def etaLift {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) : ℍ[ℝ] :=
  hermForm uVec zVec * (hermForm uVec vVec)⁻¹ * hermForm zVec vVec * (hermForm zVec zVec)⁻¹
theorem etaLift_def {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) :
    etaLift uVec vVec zVec =
      hermForm uVec zVec * (hermForm uVec vVec)⁻¹ * hermForm zVec vVec *
        (hermForm zVec zVec)⁻¹ := (rfl)

/-- Right-scaling conjugates `etaLift` by $\bar{c}$ for $a, b, c \in \mathbb{H}^\times$. -/
theorem etaLift_vecScale {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ])
    {a b c : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    etaLift (vecScale uVec a) (vecScale vVec b) (vecScale zVec c) =
      star c * etaLift uVec vVec zVec * (star c)⁻¹ := by
  have hp1 : hermForm (vecScale uVec a) (vecScale zVec c) *
        (hermForm (vecScale uVec a) (vecScale vVec b))⁻¹ =
      star c * (hermForm uVec zVec * (hermForm uVec vVec)⁻¹) * (star b)⁻¹ := by
    rw [hermForm_vecScale_left, hermForm_vecScale_right, hermForm_vecScale_left,
      hermForm_vecScale_right, _root_.mul_inv_rev, _root_.mul_inv_rev]
    calc star c * hermForm uVec zVec * a * (a⁻¹ * ((hermForm uVec vVec)⁻¹ * (star b)⁻¹))
      _ = star c * (hermForm uVec zVec * (a * a⁻¹) * (hermForm uVec vVec)⁻¹) * (star b)⁻¹ := by
          simp only [mul_assoc]
      _ = _ := by rw [mul_inv_cancel₀ ha, mul_one]
  have hp2 : hermForm (vecScale zVec c) (vecScale vVec b) *
        (hermForm (vecScale zVec c) (vecScale zVec c))⁻¹ =
      star b * (hermForm zVec vVec * (hermForm zVec zVec)⁻¹) * (star c)⁻¹ := by
    rw [hermForm_vecScale_left, hermForm_vecScale_right, hermForm_vecScale_left,
      hermForm_vecScale_right, _root_.mul_inv_rev, _root_.mul_inv_rev]
    calc star b * hermForm zVec vVec * c * (c⁻¹ * ((hermForm zVec zVec)⁻¹ * (star c)⁻¹))
      _ = star b * (hermForm zVec vVec * (c * c⁻¹) * (hermForm zVec zVec)⁻¹) * (star c)⁻¹ := by
          simp only [mul_assoc]
      _ = _ := by rw [mul_inv_cancel₀ hc, mul_one]
  rw [etaLift_def, etaLift_def, mul_assoc (_ * _), hp1, hp2]
  calc star c * (hermForm uVec zVec * (hermForm uVec vVec)⁻¹) * (star b)⁻¹ *
        (star b * (hermForm zVec vVec * (hermForm zVec zVec)⁻¹) * (star c)⁻¹)
    _ = star c * (hermForm uVec zVec * (hermForm uVec vVec)⁻¹ * ((star b)⁻¹ * star b) *
          (hermForm zVec vVec * (hermForm zVec zVec)⁻¹)) * (star c)⁻¹ := by simp only [mul_assoc]
    _ = _ := by
        rw [inv_mul_cancel₀ (star_ne_zero.mpr hb), mul_one]
        simp only [mul_assoc]

/-- Lift-independence of $\mathrm{Re}\,\eta(\mathbf{u}, \mathbf{v}, \mathbf{z})$. -/
theorem re_etaLift_eq_of_isLift {n : ℕ} {u v z : ClosedSpace n}
    {uVec₁ uVec₂ vVec₁ vVec₂ zVec₁ zVec₂ : Fin (n + 1) → ℍ[ℝ]}
    (hu₁ : IsLift u uVec₁) (hu₂ : IsLift u uVec₂)
    (hv₁ : IsLift v vVec₁) (hv₂ : IsLift v vVec₂)
    (hz₁ : IsLift z zVec₁) (hz₂ : IsLift z zVec₂) :
    (etaLift uVec₁ vVec₁ zVec₁).re = (etaLift uVec₂ vVec₂ zVec₂).re := by
  obtain ⟨a, ha, rfl⟩ := hu₁.eq_vecScale hu₂; obtain ⟨b, hb, rfl⟩ := hv₁.eq_vecScale hv₂
  obtain ⟨c, hc, rfl⟩ := hz₁.eq_vecScale hz₂
  rw [etaLift_vecScale uVec₁ vVec₁ zVec₁ ha hb hc, q_re_conj (star_ne_zero.mpr hc)]

/-- Lift-independence of $\|\eta(\mathbf{u}, \mathbf{v}, \mathbf{z})\|$. -/
theorem norm_etaLift_eq_of_isLift {n : ℕ} {u v z : ClosedSpace n}
    {uVec₁ uVec₂ vVec₁ vVec₂ zVec₁ zVec₂ : Fin (n + 1) → ℍ[ℝ]}
    (hu₁ : IsLift u uVec₁) (hu₂ : IsLift u uVec₂)
    (hv₁ : IsLift v vVec₁) (hv₂ : IsLift v vVec₂)
    (hz₁ : IsLift z zVec₁) (hz₂ : IsLift z zVec₂) :
    ‖etaLift uVec₁ vVec₁ zVec₁‖ = ‖etaLift uVec₂ vVec₂ zVec₂‖ := by
  obtain ⟨a, ha, rfl⟩ := hu₁.eq_vecScale hu₂; obtain ⟨b, hb, rfl⟩ := hv₁.eq_vecScale hv₂
  obtain ⟨c, hc, rfl⟩ := hz₁.eq_vecScale hz₂
  have hsc : ‖star c‖ ≠ 0 := norm_ne_zero_iff.mpr (star_ne_zero.mpr hc)
  rw [etaLift_vecScale uVec₁ vVec₁ zVec₁ ha hb hc, norm_mul, norm_mul, norm_inv,
    mul_comm ‖star c‖, mul_inv_cancel_right₀ hsc]

/-- $\mathrm{Sp}(n, 1)$-invariance of `etaLift`. -/
@[simp] theorem etaLift_mulVec {n : ℕ} (g : Sp n) (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) :
    etaLift (g.val *ᵥ uVec) (g.val *ᵥ vVec) (g.val *ᵥ zVec) = etaLift uVec vVec zVec := by
  simp only [etaLift_def, hermForm_mulVec]

/-- Homogeneous lift $-\mathbf{u}\langle \mathbf{z}, \mathbf{v} \rangle -
\mathbf{v}\langle \mathbf{z}, \mathbf{u} \rangle$ of the $\mathbb{H}$-line projection $\Pi$. -/
noncomputable def lineProjLift {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) :
    Fin (n + 1) → ℍ[ℝ] :=
  -vecScale uVec (hermForm zVec vVec) - vecScale vVec (hermForm zVec uVec)
theorem lineProjLift_def {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) :
    lineProjLift uVec vVec zVec =
      -vecScale uVec (hermForm zVec vVec) - vecScale vVec (hermForm zVec uVec) := (rfl)
@[simp, grind =] theorem lineProjLift_apply {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ])
    (i : Fin (n + 1)) :
    lineProjLift uVec vVec zVec i =
      -(uVec i * hermForm zVec vVec) - vVec i * hermForm zVec uVec := by
  rw [lineProjLift_def, Pi.sub_apply, Pi.neg_apply, vecScale_apply, vecScale_apply]
private lemma lineProjLift_eq_add {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]) :
    lineProjLift uVec vVec zVec =
      vecScale uVec (-hermForm zVec vVec) + vecScale vVec (-hermForm zVec uVec) := by
  rw [lineProjLift_def, vecScale_neg_right, vecScale_neg_right, sub_eq_add_neg]
private lemma hermForm_lineProjLift_left_u {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hnorm : hermForm uVec vVec = -1) (zVec : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (lineProjLift uVec vVec zVec) uVec = hermForm zVec uVec := by
  rw [lineProjLift_eq_add, hermForm_add_left, hermForm_vecScale_left, hermForm_vecScale_left,
    hermForm_self_of_isNull hu, zero_mul, zero_add, hermForm_swap_neg_one hnorm, neg_one_mul,
    neg_neg]
private lemma hermForm_lineProjLift_left_v {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) (zVec : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (lineProjLift uVec vVec zVec) vVec = hermForm zVec vVec := by
  rw [lineProjLift_eq_add, hermForm_add_left, hermForm_vecScale_left, hermForm_vecScale_left,
    hermForm_self_of_isNull hv, zero_mul, add_zero, hnorm, neg_one_mul, neg_neg]
private lemma hermForm_sub_lineProjLift_span {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1)
    (zVec : Fin (n + 1) → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    hermForm (zVec - lineProjLift uVec vVec zVec) (vecScale uVec a + vecScale vVec b) = 0 := by
  rw [hermForm_add_right, hermForm_vecScale_right, hermForm_vecScale_right,
    hermForm_sub_left, hermForm_sub_left, hermForm_lineProjLift_left_u hu hnorm,
    hermForm_lineProjLift_left_v hv hnorm, sub_self, sub_self, mul_zero, mul_zero, add_zero]
private lemma hermForm_eq_lineProjLift_of_span {n : ℕ} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1)
    (zVec : Fin (n + 1) → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    hermForm zVec (vecScale uVec a + vecScale vVec b) =
      hermForm (lineProjLift uVec vVec zVec) (vecScale uVec a + vecScale vVec b) :=
  sub_eq_zero.mp (by rw [← hermForm_sub_left]; exact hermForm_sub_lineProjLift_span hu hv hnorm ..)

/-- For normalized null lifts $\langle \mathbf{u}, \mathbf{v} \rangle = -1$ and $\mathbf{z} \in V_-$
($n \ge 1$), `lineProjLift uVec vVec zVec` lies in $V_-$. -/
theorem isNegative_lineProjLift {n : ℕ} (hn : 1 ≤ n)
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]} (hu : IsNull uVec) (hv : IsNull vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsNegative zVec) :
    IsNegative (lineProjLift uVec vVec zVec) := by
  rw [isNegative_iff]
  set pVec := lineProjLift uVec vVec zVec; set zPerp := zVec - pVec
  have hnn : 0 ≤ hermQuad zPerp := by
    by_cases hz0 : zPerp = 0
    · rw [hz0, hermQuad_zero]
    · exact (hermQuad_pos_of_hermForm_eq_zero hn (isNegative_geodesicLift hu hv hnorm 0) hz0
        (by rw [hermForm_conj_symm, geodesicLift_def, hermForm_sub_lineProjLift_span hu hv hnorm,
          star_zero])).le
  have horth_p : hermForm pVec zPerp = 0 := by
    dsimp only [pVec]; rw [hermForm_conj_symm, lineProjLift_eq_add,
      hermForm_sub_lineProjLift_span hu hv hnorm, star_zero]
  have hsum : hermQuad zVec = hermQuad pVec + hermQuad zPerp := by
    conv_lhs => rw [show zVec = pVec + zPerp by simp [zPerp]]
    rw [hermQuad_add, horth_p, Quaternion.re_zero, mul_zero, add_zero]
  linarith [hermQuad_lt_zero hz]
private lemma hermQuad_lineProjLift {n : ℕ} {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsNull uVec) (hv : IsNull vVec) (hnorm : hermForm uVec vVec = -1) :
    hermQuad (lineProjLift uVec vVec zVec) =
      -2 * (hermForm uVec zVec * hermForm zVec vVec).re := by
  rw [lineProjLift_eq_add, hermQuad_add, hermQuad_vecScale, hu.hermQuad_eq_zero, mul_zero,
    hermQuad_vecScale, hv.hermQuad_eq_zero, mul_zero, zero_add, add_zero,
    hermForm_vecScale_left, hermForm_vecScale_right, hnorm, star_neg, mul_neg, mul_neg,
    mul_one, neg_neg, neg_mul, ← hermForm_conj_symm, Quaternion.re_neg]; ring
private lemma hermForm_ne_zero_of_isNull_isNegative {n : ℕ} (hn : 1 ≤ n)
    {u z : Fin (n + 1) → ℍ[ℝ]} (hu : IsNull u) (hz : IsNegative z) :
    hermForm u z ≠ 0 := by
  rw [hermForm_conj_symm]
  exact star_ne_zero.mpr fun h ↦
    (hermQuad_pos_of_hermForm_eq_zero hn hz hu.ne_zero h).ne' hu.hermQuad_eq_zero
private lemma lineProjLift_vecScale {n : ℕ} (uVec vVec zVec : Fin (n + 1) → ℍ[ℝ])
    {lam q : ℍ[ℝ]} (hlam : lam ≠ 0) :
    lineProjLift (vecScale uVec lam) (vecScale vVec (star lam)⁻¹) (vecScale zVec q) =
      vecScale (lineProjLift uVec vVec zVec) q := by
  rw [lineProjLift_eq_add, lineProjLift_eq_add, vecScale_add_left]
  simp only [vecScale_mul, hermForm_vecScale_left, hermForm_vecScale_right, star_inv₀, star_star,
    neg_mul, mul_neg, ← mul_assoc]
  rw [mul_inv_cancel₀ hlam, inv_mul_cancel₀ (star_ne_zero.mpr hlam), one_mul, one_mul]

/-- Orthogonal projection $\Pi_{uv} : \mathbf{H}_{\mathbb{H}}^n \to L_{uv} \cap
\mathbf{H}_{\mathbb{H}}^n$ ($u \ne v$, $n \ge 1$). -/
noncomputable def lineProj {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v)
    (z : Space n) : Space n :=
  let h := exists_normalized_lifts_boundary hn huv
  mkSpace (lineProjLift h.choose h.choose_spec.choose (stdLift hn (coeInterior z)))
    (isNegative_lineProjLift hn h.choose_spec.choose_spec.1.isNull_of_boundary
      h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2
      (isLift_stdLift hn (coeInterior z)).isNegative_of_interior)
theorem lineProj_def {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v) (z : Space n) :
    lineProj hn u v huv z =
      let h := exists_normalized_lifts_boundary hn huv
      mkSpace (lineProjLift h.choose h.choose_spec.choose (stdLift hn (coeInterior z)))
        (isNegative_lineProjLift hn h.choose_spec.choose_spec.1.isNull_of_boundary
          h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2
          (isLift_stdLift hn (coeInterior z)).isNegative_of_interior) := (rfl)

/-- Orthogonal projection $\Theta_{uv} : \mathbf{H}_{\mathbb{H}}^n \to \gamma_{uv}(\mathbb{R})$
($u \ne v$, $n \ge 1$). -/
noncomputable def geodesicProj {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v)
    (z : Space n) : Space n :=
  let h := exists_normalized_lifts_boundary hn huv
  let z₀ := stdLift hn (coeInterior z)
  geodesicOfLifts h.choose h.choose_spec.choose h.choose_spec.choose_spec.1.isNull_of_boundary
    h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2
    (Real.log (‖hermForm h.choose_spec.choose z₀‖ / ‖hermForm h.choose z₀‖))
theorem geodesicProj_def {n : ℕ} (hn : 1 ≤ n) (u v : Boundary n) (huv : u ≠ v) (z : Space n) :
    geodesicProj hn u v huv z =
      let h := exists_normalized_lifts_boundary hn huv
      let z₀ := stdLift hn (coeInterior z)
      geodesicOfLifts h.choose h.choose_spec.choose h.choose_spec.choose_spec.1.isNull_of_boundary
        h.choose_spec.choose_spec.2.1.isNull_of_boundary h.choose_spec.choose_spec.2.2
        (Real.log (‖hermForm h.choose_spec.choose z₀‖ / ‖hermForm h.choose z₀‖)) := (rfl)
private lemma isLift_lineProjLift {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {z : Space n} {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    IsLift (coeInterior (lineProj hn u v huv z)) (lineProjLift uVec vVec zVec) := by
  rw [lineProj_def]
  set h := exists_normalized_lifts_boundary hn huv
  obtain ⟨lam, hlam, rfl, rfl⟩ := eq_vecScale_of_normalized_lifts_boundary
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2
    hu hv hnorm
  obtain ⟨q, hq, rfl⟩ := (isLift_stdLift hn (coeInterior z)).eq_vecScale hz
  rw [lineProjLift_vecScale _ _ _ hlam]; exact (isLift_mkSpace _ _).vecScale hq

/-- Lift characterization of `lineProj`: for any normalized lifts $(\mathbf{u}, \mathbf{v})$ of
$(u, v)$ and lift $\mathbf{z}$ of $z$, $-\mathbf{u}\langle \mathbf{z}, \mathbf{v} \rangle -
\mathbf{v}\langle \mathbf{z}, \mathbf{u} \rangle$ lifts $\Pi_{uv}(z)$. -/
theorem isLift_lineProj {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v) {z : Space n}
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    IsLift (coeInterior (lineProj hn u v huv z))
      (-vecScale uVec (hermForm zVec vVec) - vecScale vVec (hermForm zVec uVec)) :=
  isLift_lineProjLift hn huv hu hv hnorm hz

/-- Lift-independent formula for `geodesicProj` on any normalized boundary lifts of $(u, v)$. -/
theorem geodesicProj_eq_geodesicOfLifts {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {z : Space n} {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    geodesicProj hn u v huv z =
      geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm
        (Real.log (‖hermForm vVec zVec‖ / ‖hermForm uVec zVec‖)) := by
  rw [geodesicProj_def]
  set h := exists_normalized_lifts_boundary hn huv
  set u₀ := h.choose; set v₀ := h.choose_spec.choose; set z₀ := stdLift hn (coeInterior z)
  have hu₀ : IsLift (coeBoundary u) u₀ := h.choose_spec.choose_spec.1
  have hv₀ : IsLift (coeBoundary v) v₀ := h.choose_spec.choose_spec.2.1
  have hnorm₀ : hermForm u₀ v₀ = -1 := h.choose_spec.choose_spec.2.2
  have hz₀_neg := (isLift_stdLift hn (coeInterior z)).isNegative_of_interior
  obtain ⟨lam, hlam, hu_eq, hv_eq⟩ :=
    eq_vecScale_of_normalized_lifts_boundary hu₀ hv₀ hnorm₀ hu hv hnorm
  obtain ⟨q, hq, hz_eq⟩ := (isLift_stdLift hn (coeInterior z)).eq_vecScale hz
  subst hu_eq hv_eq hz_eq
  have hvz_pos := norm_pos_iff.mpr
    (hermForm_ne_zero_of_isNull_isNegative hn hv₀.isNull_of_boundary hz₀_neg)
  have huz_pos := norm_pos_iff.mpr
    (hermForm_ne_zero_of_isNull_isNegative hn hu₀.isNull_of_boundary hz₀_neg)
  have hlam_pos := norm_pos_iff.mpr hlam; have hq_pos := norm_pos_iff.mpr hq
  have hratio : ‖hermForm (vecScale v₀ (star lam)⁻¹) (vecScale z₀ q)‖ /
        ‖hermForm (vecScale u₀ lam) (vecScale z₀ q)‖ =
      (‖hermForm v₀ z₀‖ / ‖hermForm u₀ z₀‖) / (‖lam‖ ^ 2) := by
    simp only [hermForm_vecScale_left, hermForm_vecScale_right, norm_mul, norm_inv, norm_star]
    field_simp [hvz_pos.ne', huz_pos.ne', hlam_pos.ne', hq_pos.ne']
  have hlog : Real.log (‖hermForm (vecScale v₀ (star lam)⁻¹) (vecScale z₀ q)‖ /
        ‖hermForm (vecScale u₀ lam) (vecScale z₀ q)‖) =
      Real.log (‖hermForm v₀ z₀‖ / ‖hermForm u₀ z₀‖) - 2 * Real.log ‖lam‖ := by
    rw [hratio, Real.log_div (div_pos hvz_pos huz_pos).ne' (sq_pos_of_pos hlam_pos).ne',
      Real.log_pow]; ring
  rw [hlog, geodesicOfLifts_vecScale u₀ v₀ hu₀.isNull_of_boundary hv₀.isNull_of_boundary
    hnorm₀ hlam, sub_add_cancel]

/-- `lineProj` lands in `quatLineInterior (coeBoundary u) (coeBoundary v)`. -/
theorem lineProj_mem_quatLineInterior {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) :
    lineProj hn u v huv z ∈ quatLineInterior (coeBoundary u) (coeBoundary v) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hl := isLift_lineProjLift hn huv hu hv hnorm (isLift_stdLift hn (coeInterior z))
  rw [mem_quatLineInterior_iff, mem_quatLine_iff hu hv]; rw [lineProjLift_eq_add] at hl
  exact ⟨_, _, hl⟩

/-- `geodesicProj` lands in `geodesicRange hn u v huv`. -/
theorem geodesicProj_mem_geodesicRange {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) :
    geodesicProj hn u v huv z ∈ geodesicRange hn u v huv := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  rw [mem_geodesicRange_iff hn huv hu hv hnorm]
  exact ⟨_, geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm (isLift_stdLift hn (coeInterior z))⟩

/-- Composition identity $\Theta_{uv}(\Pi_{uv}(z)) = \Theta_{uv}(z)$. -/
@[simp] theorem geodesicProj_lineProj {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) :
    geodesicProj hn u v huv (lineProj hn u v huv z) = geodesicProj hn u v huv z := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  have hpLift := isLift_lineProjLift hn huv hu hv hnorm hz
  have hpu : hermForm uVec (lineProjLift uVec vVec (stdLift hn (coeInterior z))) =
      hermForm uVec (stdLift hn (coeInterior z)) := by
    rw [hermForm_conj_symm _ uVec, hermForm_lineProjLift_left_u hu.isNull_of_boundary hnorm,
      ← hermForm_conj_symm]
  have hpv : hermForm vVec (lineProjLift uVec vVec (stdLift hn (coeInterior z))) =
      hermForm vVec (stdLift hn (coeInterior z)) := by
    rw [hermForm_conj_symm _ vVec, hermForm_lineProjLift_left_v hv.isNull_of_boundary hnorm,
      ← hermForm_conj_symm]
  rw [geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hpLift,
    geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hz, hpu, hpv]

/-- Symmetry of `lineProj`: $\Pi_{uv}(z) = \Pi_{vu}(z)$. -/
theorem lineProj_comm {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v) (z : Space n) :
    lineProj hn u v huv z = lineProj hn v u huv.symm z := by
  apply coeInterior_injective n
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  have hl1 := isLift_lineProj hn huv hu hv hnorm hz
  have hl2 := isLift_lineProj hn huv.symm hv hu (hermForm_swap_neg_one hnorm) hz
  rw [show -vecScale vVec _ - vecScale uVec _ = -vecScale uVec _ - vecScale vVec _ by abel] at hl2
  exact hl1.eq_point hl2

/-- Symmetry of `geodesicProj`: $\Theta_{uv}(z) = \Theta_{vu}(z)$. -/
theorem geodesicProj_comm {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v) (z : Space n) :
    geodesicProj hn u v huv z = geodesicProj hn v u huv.symm z := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  rw [geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hz,
    geodesicProj_eq_geodesicOfLifts hn huv.symm hv hu (hermForm_swap_neg_one hnorm) hz,
    geodesicOfLifts_swap uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm]
  congr 1; rw [← Real.log_inv, inv_div]

/-- $\mathrm{Sp}(n, 1)$-equivariance of `lineProj`. -/
@[simp] theorem smul_lineProj {n : ℕ} (hn : 1 ≤ n) (g : Sp n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) :
    g • lineProj hn u v huv z =
      lineProj hn (g • u) (g • v) (fun h ↦ huv (MulAction.injective g h)) (g • z) := by
  apply coeInterior_injective n
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  have hgnorm : hermForm (g.val *ᵥ uVec) (g.val *ᵥ vVec) = -1 := by rw [hermForm_mulVec, hnorm]
  have hl1 := isLift_smul_interior (isLift_lineProj hn huv hu hv hnorm hz) g
  have hl2 := isLift_lineProj hn (fun h ↦ huv (MulAction.injective g h))
    (isLift_smul_boundary hu g) (isLift_smul_boundary hv g) hgnorm (isLift_smul_interior hz g)
  rw [Matrix.mulVec_sub, Matrix.mulVec_neg, mulVec_vecScale, mulVec_vecScale] at hl1
  simp only [hermForm_mulVec] at hl2
  exact hl1.eq_point hl2

/-- $\mathrm{Sp}(n, 1)$-equivariance of `geodesicProj`. -/
@[simp] theorem smul_geodesicProj {n : ℕ} (hn : 1 ≤ n) (g : Sp n) {u v : Boundary n}
    (huv : u ≠ v) (z : Space n) :
    g • geodesicProj hn u v huv z =
      geodesicProj hn (g • u) (g • v) (fun h ↦ huv (MulAction.injective g h)) (g • z) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  have hgnorm : hermForm (g.val *ᵥ uVec) (g.val *ᵥ vVec) = -1 := by rw [hermForm_mulVec, hnorm]
  rw [geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hz, smul_geodesicOfLifts,
    geodesicProj_eq_geodesicOfLifts hn _ (isLift_smul_boundary hu g)
      (isLift_smul_boundary hv g) hgnorm (isLift_smul_interior hz g)]
  simp only [hermForm_mulVec]
private lemma cosh_half_bergmanDist_lineProj_sq {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z : Space n}
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    Real.cosh (bergmanDist hn z (lineProj hn u v huv z) / 2) ^ 2 =
      hermQuad (lineProjLift uVec vVec zVec) / hermQuad zVec := by
  have hpLift := isLift_lineProjLift hn huv hu hv hnorm hz
  have hzp : hermForm zVec (lineProjLift uVec vVec zVec) =
      (hermQuad (lineProjLift uVec vVec zVec) : ℍ[ℝ]) := by
    conv_lhs => rw [lineProjLift_eq_add]
    rw [hermForm_eq_lineProjLift_of_span hu.isNull_of_boundary hv.isNull_of_boundary hnorm,
      ← lineProjLift_eq_add, hermForm_self_eq_coe]
  rw [cosh_half_bergmanDist_sq hn hz hpLift, hzp, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  field_simp [hermQuad_ne_zero hpLift.isNegative_of_interior,
    hermQuad_ne_zero hz.isNegative_of_interior]

/-- Hyperbolic Pythagorean identity on $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$:
$\cosh(\rho(z, w) / 2) = \cosh(\rho(z, \Pi_{uv}(z)) / 2) \cosh(\rho(\Pi_{uv}(z), w) / 2)$. -/
theorem cosh_half_bergmanDist_quatLineInterior {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) (z : Space n) {w : Space n}
    (hw : w ∈ quatLineInterior (coeBoundary u) (coeBoundary v)) :
    Real.cosh (bergmanDist hn z w / 2) =
      Real.cosh (bergmanDist hn z (lineProj hn u v huv z) / 2) *
        Real.cosh (bergmanDist hn (lineProj hn u v huv z) w / 2) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  have hz := isLift_stdLift hn (coeInterior z)
  obtain ⟨a, b, hwLift⟩ := (mem_quatLine_iff hu hv).mp hw
  have hpLift := isLift_lineProjLift hn huv hu hv hnorm hz
  refine (sq_eq_sq₀ (Real.cosh_pos _).le
    (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)).mp ?_
  rw [mul_pow, cosh_half_bergmanDist_sq hn hz hwLift,
    cosh_half_bergmanDist_lineProj_sq hn huv hu hv hnorm hz,
    cosh_half_bergmanDist_sq hn hpLift hwLift,
    hermForm_eq_lineProjLift_of_span hu.isNull_of_boundary hv.isNull_of_boundary hnorm _ a b]
  field_simp [hermQuad_ne_zero hpLift.isNegative_of_interior,
    hermQuad_ne_zero hz.isNegative_of_interior, hermQuad_ne_zero hwLift.isNegative_of_interior]

/-- Closest-point inequality for `lineProj` on $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$. -/
theorem bergmanDist_lineProj_le {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) {w : Space n} (hw : w ∈ quatLineInterior (coeBoundary u) (coeBoundary v)) :
    bergmanDist hn z (lineProj hn u v huv z) ≤ bergmanDist hn z w := by
  have hle : Real.cosh (bergmanDist hn z (lineProj hn u v huv z) / 2) ≤
      Real.cosh (bergmanDist hn z w / 2) := by
    rw [cosh_half_bergmanDist_quatLineInterior hn huv z hw]
    exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
  linarith [cosh_le_cosh_of_nonneg (div_nonneg (bergmanDist_nonneg hn _ _) zero_le_two) hle]

/-- Unique closest-point optimality of `lineProj` on $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$. -/
theorem bergmanDist_eq_lineProj_iff {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) {w : Space n} (hw : w ∈ quatLineInterior (coeBoundary u) (coeBoundary v)) :
    bergmanDist hn z w = bergmanDist hn z (lineProj hn u v huv z) ↔
      w = lineProj hn u v huv z := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := cosh_half_bergmanDist_quatLineInterior hn huv z hw; rw [heq] at hpyth
  have hc1 : Real.cosh (bergmanDist hn (lineProj hn u v huv z) w / 2) = Real.cosh 0 :=
    Real.cosh_zero.symm ▸ mul_left_cancel₀
      (Real.cosh_pos (bergmanDist hn z (lineProj hn u v huv z) / 2)).ne'
      (hpyth.symm.trans (mul_one _).symm)
  exact ((bergmanDist_eq_zero_iff hn).mp (by
    linarith [Real.cosh_injOn (div_nonneg (bergmanDist_nonneg hn _ _) zero_le_two) le_rfl
      hc1])).symm

/-- Idempotence of `lineProj` on $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$. -/
theorem lineProj_eq_self_of_mem {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {z : Space n} (hz : z ∈ quatLineInterior (coeBoundary u) (coeBoundary v)) :
    lineProj hn u v huv z = z := by
  have hle := bergmanDist_lineProj_le hn huv z hz; rw [bergmanDist_self] at hle
  exact ((bergmanDist_eq_zero_iff hn).mp (le_antisymm hle (bergmanDist_nonneg hn _ _))).symm

/-- Subset distance to $L_{uv} \cap \mathbf{H}_{\mathbb{H}}^n$ is attained at `lineProj`. -/
theorem bergmanInfDist_quatLineInterior_eq {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n}
    (huv : u ≠ v) (z : Space n) :
    bergmanInfDist hn (quatLineInterior (coeBoundary u) (coeBoundary v)) z =
      bergmanDist hn z (lineProj hn u v huv z) :=
  bergmanInfDist_eq_of_isLeast hn (lineProj_mem_quatLineInterior hn huv z)
    fun _ hw ↦ bergmanDist_lineProj_le hn huv z hw
private lemma cosh_half_bergmanDist_lineProj_geodesicOfLifts_sq {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z : Space n} {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) (t : ℝ) :
    Real.cosh (bergmanDist hn (lineProj hn u v huv z)
        (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t) / 2) ^ 2 =
      (Real.exp (-t) * ‖hermForm vVec zVec‖ ^ 2 + Real.exp t * ‖hermForm uVec zVec‖ ^ 2 +
        2 * (hermForm uVec zVec * hermForm zVec vVec).re) /
        (4 * (hermForm uVec zVec * hermForm zVec vVec).re) := by
  have hpLift := isLift_lineProjLift hn huv hu hv hnorm hz
  have hgLift := isLift_geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary
    hnorm t
  have hpg : hermForm (lineProjLift uVec vVec zVec) (geodesicLift uVec vVec t) =
      (Real.exp (-t / 2) : ℍ[ℝ]) * hermForm zVec vVec +
        (Real.exp (t / 2) : ℍ[ℝ]) * hermForm zVec uVec := by
    rw [lineProjLift_eq_add, geodesicLift_def, hermForm_add_left, hermForm_add_right,
      hermForm_add_right]
    simp only [hermForm_vecScale_left, hermForm_vecScale_right,
      hermForm_self_of_isNull hu.isNull_of_boundary, hermForm_self_of_isNull hv.isNull_of_boundary,
      hnorm, hermForm_swap_neg_one hnorm, Quaternion.star_coe, mul_zero, zero_mul, neg_zero,
      zero_add, add_zero, neg_mul, mul_neg, neg_neg, one_mul]
  have hexp_nm : ∀ (r : ℝ) (x y : Fin (n + 1) → ℍ[ℝ]),
      ‖(Real.exp (r / 2) : ℍ[ℝ]) * hermForm x y‖ ^ 2 = Real.exp r * ‖hermForm y x‖ ^ 2 :=
    fun r x y ↦ by
      rw [norm_mul, norm_hermForm_comm x y, Quaternion.norm_coe, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_natCast_mul,
        show (2 : ℕ) * (r / 2) = r by ring]
  have hnorm_pg : ‖hermForm (lineProjLift uVec vVec zVec) (geodesicLift uVec vVec t)‖ ^ 2 =
      Real.exp (-t) * ‖hermForm vVec zVec‖ ^ 2 + Real.exp t * ‖hermForm uVec zVec‖ ^ 2 +
        2 * (hermForm uVec zVec * hermForm zVec vVec).re := by
    rw [hpg, q_norm_add_sq, hexp_nm (-t), hexp_nm t, star_mul, Quaternion.star_coe,
      ← hermForm_conj_symm zVec uVec, mul_assoc (hermForm uVec zVec),
      ← mul_assoc (Real.exp (t / 2) : ℍ[ℝ]), ← Quaternion.coe_mul, ← Real.exp_add,
      show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, one_mul]
  rw [cosh_half_bergmanDist_sq hn hpLift hgLift, hnorm_pg,
    hermQuad_lineProjLift hu.isNull_of_boundary hv.isNull_of_boundary hnorm,
    hermQuad_geodesicLift hu.isNull_of_boundary hv.isNull_of_boundary hnorm t]
  ring_nf
private lemma re_hermForm_mul_pos {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {z : Space n} {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    0 < (hermForm uVec zVec * hermForm zVec vVec).re := by
  have hneg := hermQuad_lt_zero (isLift_lineProjLift hn huv hu hv hnorm hz).isNegative_of_interior
  linarith [hermQuad_lineProjLift (zVec := zVec) hu.isNull_of_boundary hv.isNull_of_boundary hnorm]
private lemma cosh_half_bergmanDist_lineProj_geodesicProj_sq {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z : Space n}
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) (hz : IsLift (coeInterior z) zVec) :
    Real.cosh (bergmanDist hn (lineProj hn u v huv z) (geodesicProj hn u v huv z) / 2) ^ 2 =
      (‖hermForm vVec zVec‖ * ‖hermForm uVec zVec‖ +
        (hermForm uVec zVec * hermForm zVec vVec).re) /
        (2 * (hermForm uVec zVec * hermForm zVec vVec).re) := by
  have hv_pos := norm_pos_iff.mpr
    (hermForm_ne_zero_of_isNull_isNegative hn hv.isNull_of_boundary hz.isNegative_of_interior)
  have hu_pos := norm_pos_iff.mpr
    (hermForm_ne_zero_of_isNull_isNegative hn hu.isNull_of_boundary hz.isNegative_of_interior)
  set t₀ := Real.log (‖hermForm vVec zVec‖ / ‖hermForm uVec zVec‖)
  rw [geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hz,
    cosh_half_bergmanDist_lineProj_geodesicOfLifts_sq hn huv hu hv hnorm hz t₀]
  have hexp_pos : Real.exp t₀ = ‖hermForm vVec zVec‖ / ‖hermForm uVec zVec‖ :=
    Real.exp_log (div_pos hv_pos hu_pos)
  have hsum : Real.exp (-t₀) * ‖hermForm vVec zVec‖ ^ 2 + Real.exp t₀ * ‖hermForm uVec zVec‖ ^ 2 =
      2 * ‖hermForm vVec zVec‖ * ‖hermForm uVec zVec‖ := by
    rw [Real.exp_neg, hexp_pos, inv_div]; field_simp [hv_pos.ne', hu_pos.ne']; ring
  rw [hsum]; field_simp [(re_hermForm_mul_pos hn huv hu hv hnorm hz).ne']; ring
private lemma cosh_geodesicProj_le_and_eq {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) {w : Space n} (hw : w ∈ geodesicRange hn u v huv) :
    Real.cosh (bergmanDist hn z (geodesicProj hn u v huv z) / 2) ≤
        Real.cosh (bergmanDist hn z w / 2) ∧
      (Real.cosh (bergmanDist hn z w / 2) =
        Real.cosh (bergmanDist hn z (geodesicProj hn u v huv z) / 2) →
        w = geodesicProj hn u v huv z) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm⟩ := exists_normalized_lifts_boundary hn huv
  obtain ⟨t, rfl⟩ := (mem_geodesicRange_iff hn huv hu hv hnorm).mp hw
  let zVec := stdLift hn (coeInterior z)
  have hz : IsLift (coeInterior z) zVec := isLift_stdLift hn (coeInterior z)
  have hu_pos := norm_pos_iff.mpr (hermForm_ne_zero_of_isNull_isNegative hn hu.isNull_of_boundary
    hz.isNegative_of_interior)
  have hre_pos := re_hermForm_mul_pos hn huv hu hv hnorm hz
  have hw_line := geodesicRange_subset_quatLineInterior hn u v huv
    ((mem_geodesicRange_iff hn huv hu hv hnorm).mpr ⟨t, rfl⟩)
  have hθ_line := geodesicRange_subset_quatLineInterior hn u v huv
    (geodesicProj_mem_geodesicRange hn huv z)
  rw [cosh_half_bergmanDist_quatLineInterior hn huv z hθ_line,
    cosh_half_bergmanDist_quatLineInterior hn huv z hw_line]
  have hsq_le :
      Real.cosh (bergmanDist hn (lineProj hn u v huv z) (geodesicProj hn u v huv z) / 2) ^ 2 ≤
        Real.cosh (bergmanDist hn (lineProj hn u v huv z)
          (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t) / 2) ^
          2 := by
    rw [cosh_half_bergmanDist_lineProj_geodesicProj_sq hn huv hu hv hnorm hz,
      cosh_half_bergmanDist_lineProj_geodesicOfLifts_sq hn huv hu hv hnorm hz t,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnn := sq_nonneg (Real.exp (-t / 2) * ‖hermForm vVec zVec‖ -
      Real.exp (t / 2) * ‖hermForm uVec zVec‖)
    rw [exp_norm_diff_sq] at hnn; nlinarith
  have hcosh_le :
      Real.cosh (bergmanDist hn (lineProj hn u v huv z) (geodesicProj hn u v huv z) / 2) ≤
        Real.cosh (bergmanDist hn (lineProj hn u v huv z)
          (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t) / 2) := by
    nlinarith [Real.cosh_pos (bergmanDist hn (lineProj hn u v huv z)
      (geodesicProj hn u v huv z) / 2), Real.cosh_pos (bergmanDist hn (lineProj hn u v huv z)
      (geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t) / 2)]
  refine ⟨mul_le_mul_of_nonneg_left hcosh_le (Real.cosh_pos _).le, fun heq ↦ ?_⟩
  have hsq_eq := congrArg (· ^ 2) (mul_left_cancel₀ (Real.cosh_pos _).ne' heq)
  rw [cosh_half_bergmanDist_lineProj_geodesicOfLifts_sq hn huv hu hv hnorm hz t,
    cosh_half_bergmanDist_lineProj_geodesicProj_sq hn huv hu hv hnorm hz,
    div_eq_div_iff (by positivity) (by positivity)] at hsq_eq
  have hdiff_sq : (Real.exp (-t / 2) * ‖hermForm vVec zVec‖ -
      Real.exp (t / 2) * ‖hermForm uVec zVec‖) ^ 2 = 0 := by rw [exp_norm_diff_sq]; nlinarith
  have hmul := congrArg (fun x ↦ Real.exp (t / 2) * x) (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  rw [← mul_assoc, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, add_halves] at hmul
  have ht_eq : t = Real.log (‖hermForm vVec zVec‖ / ‖hermForm uVec zVec‖) := by
    rw [← (eq_div_iff hu_pos.ne').mpr hmul.symm, Real.log_exp]
  rw [ht_eq, ← geodesicProj_eq_geodesicOfLifts hn huv hu hv hnorm hz]

/-- Closest-point inequality for `geodesicProj` on $\gamma_{uv}(\mathbb{R})$. -/
theorem bergmanDist_geodesicProj_le {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) {w : Space n} (hw : w ∈ geodesicRange hn u v huv) :
    bergmanDist hn z (geodesicProj hn u v huv z) ≤ bergmanDist hn z w := by
  have hc := cosh_le_cosh_of_nonneg (div_nonneg (bergmanDist_nonneg hn z w) zero_le_two)
    (cosh_geodesicProj_le_and_eq hn huv z hw).1
  linarith

/-- Unique closest-point optimality of `geodesicProj` on $\gamma_{uv}(\mathbb{R})$. -/
theorem bergmanDist_eq_geodesicProj_iff {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    (z : Space n) {w : Space n} (hw : w ∈ geodesicRange hn u v huv) :
    bergmanDist hn z w = bergmanDist hn z (geodesicProj hn u v huv z) ↔
      w = geodesicProj hn u v huv z :=
  ⟨fun heq ↦ (cosh_geodesicProj_le_and_eq hn huv z hw).2 (by rw [heq]), fun h ↦ by rw [h]⟩

/-- Idempotence of `geodesicProj` on $\gamma_{uv}(\mathbb{R})$. -/
theorem geodesicProj_eq_self_of_mem {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n} (huv : u ≠ v)
    {z : Space n} (hz : z ∈ geodesicRange hn u v huv) :
    geodesicProj hn u v huv z = z := by
  have hle := bergmanDist_geodesicProj_le hn huv z hz; rw [bergmanDist_self] at hle
  exact ((bergmanDist_eq_zero_iff hn).mp (le_antisymm hle (bergmanDist_nonneg hn _ _))).symm

/-- Subset distance to `geodesicRange hn u v huv` is attained at `geodesicProj`. -/
theorem bergmanInfDist_geodesicRange_eq {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n}
    (huv : u ≠ v) (z : Space n) :
    bergmanInfDist hn (geodesicRange hn u v huv) z =
      bergmanDist hn z (geodesicProj hn u v huv z) :=
  bergmanInfDist_eq_of_isLeast hn (geodesicProj_mem_geodesicRange hn huv z)
    fun _ hw ↦ bergmanDist_geodesicProj_le hn huv z hw

/-- Two-stage hyperbolic Pythagorean decomposition of distance to a geodesic:
$\cosh(\rho(\gamma_{uv}, z) / 2) = \cosh(\rho(L_{uv}, z) / 2)
\cosh(\rho(\gamma_{uv}, \Pi_{uv}(z)) / 2)$. -/
theorem cosh_half_bergmanInfDist_geodesicRange {n : ℕ} (hn : 1 ≤ n) {u v : Boundary n}
    (huv : u ≠ v) (z : Space n) :
    Real.cosh (bergmanInfDist hn (geodesicRange hn u v huv) z / 2) =
      Real.cosh (bergmanInfDist hn (quatLineInterior (coeBoundary u) (coeBoundary v)) z / 2) *
        Real.cosh (bergmanInfDist hn (geodesicRange hn u v huv) (lineProj hn u v huv z) / 2) := by
  rw [bergmanInfDist_geodesicRange_eq, bergmanInfDist_quatLineInterior_eq hn huv,
    bergmanInfDist_geodesicRange_eq, geodesicProj_lineProj]
  exact cosh_half_bergmanDist_quatLineInterior hn huv z
    (geodesicRange_subset_quatLineInterior hn u v huv (geodesicProj_mem_geodesicRange hn huv z))
private lemma etaLift_normalized_re_norm {n : ℕ} {u₀ v₀ zVec : Fin (n + 1) → ℍ[ℝ]}
    (hnorm₀ : hermForm u₀ v₀ = -1) (hz : IsNegative zVec) :
    (etaLift u₀ v₀ zVec).re = -(hermForm u₀ zVec * hermForm zVec v₀).re / hermQuad zVec ∧
      ‖etaLift u₀ v₀ zVec‖ = -(‖hermForm v₀ zVec‖ * ‖hermForm u₀ zVec‖) / hermQuad zVec := by
  have hz_lt := hermQuad_lt_zero hz
  have hinv : ((hermQuad zVec : ℍ[ℝ]))⁻¹ = (((hermQuad zVec)⁻¹ : ℝ) : ℍ[ℝ]) :=
    inv_eq_of_mul_eq_one_right
      (by rw [← Quaternion.coe_mul, mul_inv_cancel₀ hz_lt.ne, Quaternion.coe_one])
  have heta : etaLift u₀ v₀ zVec =
      -(hermForm u₀ zVec * hermForm zVec v₀) * (((hermQuad zVec)⁻¹ : ℝ) : ℍ[ℝ]) := by
    rw [etaLift_def, hnorm₀, inv_neg, inv_one, mul_neg_one, neg_mul, hermForm_self_eq_coe, hinv]
  refine ⟨?_, ?_⟩
  · rw [heta, ← Quaternion.coe_commutes (hermQuad zVec)⁻¹, q_re_coe_mul, Quaternion.re_neg]
    field_simp [hz_lt.ne]
  · rw [heta, norm_mul, norm_neg, norm_mul, norm_hermForm_comm zVec v₀, Quaternion.norm_coe,
      Real.norm_eq_abs, abs_inv, abs_of_neg hz_lt]
    field_simp [hz_lt.ne]

/-- Lift-independent $\eta$-formula for distance to an $\mathbb{H}$-line:
$\cosh^2(\rho(L_{uv}, z) / 2) = 2\,\mathrm{Re}\,\eta(\mathbf{u}, \mathbf{v}, \mathbf{z})$. -/
theorem cosh_half_bergmanInfDist_quatLineInterior_sq {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z : Space n}
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hz : IsLift (coeInterior z) zVec) :
    Real.cosh (bergmanInfDist hn (quatLineInterior (coeBoundary u) (coeBoundary v)) z / 2) ^ 2 =
      2 * (etaLift uVec vVec zVec).re := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hnorm₀⟩ := exists_normalized_lifts_boundary hn huv
  rw [re_etaLift_eq_of_isLift hu hu₀ hv hv₀ hz hz, bergmanInfDist_quatLineInterior_eq hn huv,
    cosh_half_bergmanDist_lineProj_sq hn huv hu₀ hv₀ hnorm₀ hz,
    hermQuad_lineProjLift hu₀.isNull_of_boundary hv₀.isNull_of_boundary hnorm₀,
    (etaLift_normalized_re_norm hnorm₀ hz.isNegative_of_interior).1]
  ring

/-- Lift-independent $\eta$-formula for distance to a geodesic:
$\cosh^2(\rho(\gamma_{uv}, z) / 2) = \|\eta(\mathbf{u}, \mathbf{v}, \mathbf{z})\| +
\mathrm{Re}\,\eta(\mathbf{u}, \mathbf{v}, \mathbf{z})$. -/
theorem cosh_half_bergmanInfDist_geodesicRange_sq {n : ℕ} (hn : 1 ≤ n)
    {u v : Boundary n} (huv : u ≠ v) {z : Space n}
    {uVec vVec zVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hz : IsLift (coeInterior z) zVec) :
    Real.cosh (bergmanInfDist hn (geodesicRange hn u v huv) z / 2) ^ 2 =
      ‖etaLift uVec vVec zVec‖ + (etaLift uVec vVec zVec).re := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hnorm₀⟩ := exists_normalized_lifts_boundary hn huv
  rw [re_etaLift_eq_of_isLift hu hu₀ hv hv₀ hz hz,
    norm_etaLift_eq_of_isLift hu hu₀ hv hv₀ hz hz,
    cosh_half_bergmanInfDist_geodesicRange hn huv z, mul_pow,
    cosh_half_bergmanInfDist_quatLineInterior_sq hn huv hu₀ hv₀ hz,
    bergmanInfDist_geodesicRange_eq, geodesicProj_lineProj,
    cosh_half_bergmanDist_lineProj_geodesicProj_sq hn huv hu₀ hv₀ hnorm₀ hz]
  obtain ⟨hre, hnm⟩ := etaLift_normalized_re_norm hnorm₀ hz.isNegative_of_interior
  have hz_ne := hermQuad_ne_zero hz.isNegative_of_interior
  have hre_ne := (re_hermForm_mul_pos hn huv hu₀ hv₀ hnorm₀ hz).ne'
  rw [hre, hnm]; field_simp [hz_ne, hre_ne]; ring
private lemma hermForm_stdLift_inftyLift {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    hermForm (stdLift hn (coeInterior z)) (inftyLift n) = -1 := by
  rw [hermForm_eq hn, inftyLift_zero, star_neg, star_one, neg_one_mul,
    stdLift_last_of_interior hn z, Finset.sum_eq_zero fun i hi ↦ by
      rw [inftyLift_of_ne_zero (mem_midFinset_iff.mp hi).1, star_zero, zero_mul],
    inftyLift_of_ne_zero (fin_last_ne_zero hn), star_zero, zero_mul, add_zero, add_zero]
private lemma hermForm_stdLift_originLift {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    hermForm (stdLift hn (coeInterior z)) (originLift n) = stdLift hn (coeInterior z) 0 := by
  rw [hermForm_eq hn, originLift_of_ne_last (fin_zero_ne_last hn), star_zero, zero_mul, zero_add,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [originLift_of_ne_last (mem_midFinset_iff.mp hi).2, star_zero, zero_mul],
    zero_add, originLift_last, star_one, one_mul]
private lemma castSucc_single_zero_add_originLift {n : ℕ} (hn : 1 ≤ n) (q : ℍ[ℝ]) :
    (fun i : Fin n ↦ ((Pi.single 0 q : Fin (n + 1) → ℍ[ℝ]) + originLift n) i.castSucc) =
      Pi.single ⟨0, hn⟩ q := funext fun i ↦ by
  rw [Pi.add_apply, originLift_of_ne_last (Fin.castSucc_ne_last i), add_zero]
  by_cases hi0 : i = ⟨0, hn⟩
  · subst hi0; simp
  · have hc : i.castSucc ≠ 0 := fun h ↦ hi0 (Fin.ext (by simpa using congrArg Fin.val h))
    rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hi0]

/-- Standard lift of $\Pi_{o\infty}(z)$: $(z_1, 0, \dots, 0, 1)^T$. -/
theorem stdLift_lineProj_origin_infty {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    stdLift hn (coeInterior (lineProj hn (originPoint hn) (inftyPoint hn)
      (inftyPoint_ne_originPoint hn).symm z)) =
      Pi.single 0 (stdLift hn (coeInterior z) 0) + originLift n := by
  have hl := isLift_lineProj hn (inftyPoint_ne_originPoint hn).symm (isLift_origin hn)
    (isLift_infty hn) (hermForm_originLift_inftyLift hn) (isLift_stdLift hn (coeInterior z))
  rw [hermForm_stdLift_inftyLift hn z, hermForm_stdLift_originLift hn z,
    show -vecScale (originLift n) (-1) - vecScale (inftyLift n) (stdLift hn (coeInterior z) 0) =
      Pi.single 0 (stdLift hn (coeInterior z) 0) + originLift n from funext fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp [originLift_of_ne_last (fin_zero_ne_last hn)]
      · simp [Pi.single_eq_of_ne hi0, inftyLift_of_ne_zero hi0]] at hl
  exact (eq_stdLift_of_isLift_of_last_eq_one hn hl (by simp [fin_last_ne_zero hn])).symm

/-- Siegel coordinates of $\Pi_{o\infty}(z)$: $(z_1, 0, \dots, 0)^T$. -/
theorem siegelCoord_lineProj_origin_infty {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    siegelCoord hn (coeInterior (lineProj hn (originPoint hn) (inftyPoint hn)
      (inftyPoint_ne_originPoint hn).symm z)) =
      Pi.single ⟨0, hn⟩ (siegelCoord hn (coeInterior z) ⟨0, hn⟩) := by
  rw [siegelCoord_def, stdLift_lineProj_origin_infty hn z, castSucc_single_zero_add_originLift hn,
    siegelCoord_apply]; rfl

/-- Vertical geodesic formula: $\Theta_{o\infty}(z) = \mathrm{verticalGeodesic}\;(\log\|z_1\|)$. -/
theorem geodesicProj_origin_infty {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    geodesicProj hn (originPoint hn) (inftyPoint hn) (inftyPoint_ne_originPoint hn).symm z =
      verticalGeodesic hn (Real.log ‖stdLift hn (coeInterior z) 0‖) := by
  rw [geodesicProj_eq_geodesicOfLifts hn (inftyPoint_ne_originPoint hn).symm (isLift_origin hn)
    (isLift_infty hn) (hermForm_originLift_inftyLift hn) (isLift_stdLift hn (coeInterior z)),
    geodesicOfLifts_origin_infty hn, hermForm_conj_symm _ (inftyLift n),
    hermForm_stdLift_inftyLift hn z, hermForm_conj_symm _ (originLift n),
    hermForm_stdLift_originLift hn z, star_neg, star_one, norm_neg, norm_one, norm_star, one_div,
    Real.log_inv, neg_neg]

/-- Standard lift of $\Theta_{o\infty}(z)$: $(-\|z_1\|, 0, \dots, 0, 1)^T$. -/
theorem stdLift_geodesicProj_origin_infty {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    stdLift hn (coeInterior (geodesicProj hn (originPoint hn) (inftyPoint hn)
      (inftyPoint_ne_originPoint hn).symm z)) =
      Pi.single 0 (-(‖stdLift hn (coeInterior z) 0‖ : ℍ[ℝ])) + originLift n := by
  have hz0_pos : 0 < ‖stdLift hn (coeInterior z) 0‖ := norm_pos_iff.mpr
    (zero_ne_zero_of_isNegative hn (isLift_stdLift hn (coeInterior z)).isNegative_of_interior)
  rw [geodesicProj_origin_infty hn z]
  have hl := isLift_verticalGeodesic hn (Real.log ‖stdLift hn (coeInterior z) 0‖)
  rw [verticalGeodesicLift_def, Real.exp_log hz0_pos] at hl
  exact (eq_stdLift_of_isLift_of_last_eq_one hn hl (by simp [fin_last_ne_zero hn])).symm

/-- Siegel coordinates of $\Theta_{o\infty}(z)$: $(-\|z_1\|, 0, \dots, 0)^T$. -/
theorem siegelCoord_geodesicProj_origin_infty {n : ℕ} (hn : 1 ≤ n) (z : Space n) :
    siegelCoord hn (coeInterior (geodesicProj hn (originPoint hn) (inftyPoint hn)
      (inftyPoint_ne_originPoint hn).symm z)) =
      Pi.single ⟨0, hn⟩ (-(‖siegelCoord hn (coeInterior z) ⟨0, hn⟩‖ : ℍ[ℝ])) := by
  rw [siegelCoord_def, stdLift_geodesicProj_origin_infty hn z,
    castSucc_single_zero_add_originLift hn, siegelCoord_apply]; rfl
end ProjectionsAndEta
end QuaternionicHyperbolic
