module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.QuaternionicProjectiveSpace.Charts

/-!
# Projective Line Models and Explicit Hopf Homeomorphisms onto $S^2$ and $S^4$

This module identifies the complex and quaternionic projective lines with the Alexandroff
one-point compactifications of $\mathbb{C}$ and $\mathbb{H}$ via inhomogeneous coordinate ratios,
defines the explicit quadratic complex and quaternionic Hopf maps
$S(\mathbb{C}^2) \to S^2 \subseteq \mathbb{R}^3$ and
$S(\mathbb{H}^2) \to S^4 \subseteq \mathbb{R}^5$, and descends them along the canonical projective
quotient projections to explicit stereographic homeomorphisms $\mathbb{CP}^1 \simeq_t S^2$ and
$\mathbb{HP}^1 \simeq_t S^4$.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.homeomorphOnePoint`: homeomorphism
  `ComplexProjectiveSpace 1 ≃ₜ OnePoint ℂ` sending $[z_0 : z_1]$ to $z_1 / z_0$ ($z_0 \neq 0$) and
  $[0 : 1]$ to $\infty$.
- `TauCeti.classicalHopfMap` and `TauCeti.complexHopfSection`: the explicit Hopf map
  $S(\mathbb{C}^2) \to S^2$ and its explicit stereographic unit-vector section.
- `TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2`: explicit homeomorphism
  `ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
- `TauCeti.QuaternionicProjectiveSpace.homeomorphOnePoint`: homeomorphism
  `QuaternionicProjectiveSpace 1 ≃ₜ OnePoint ℍ` sending $[q_0 : q_1]$ to $q_1 q_0^{-1}$
  ($q_0 \neq 0$) and $[0 : 1]$ to $\infty$.
- `TauCeti.quaternionicHopfMap` and `TauCeti.quaternionicHopfSection`: the explicit quaternionic
  Hopf map $S(\mathbb{H}^2) \to S^4$ sending $(q_0, q_1)$ to
  $(\lvert q_0 \rvert^2 - \lvert q_1 \rvert^2, 2 q_1 \overline{q_0})$ and its explicit
  stereographic unit-vector section.
- `TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4`: explicit homeomorphism
  `QuaternionicProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`.
-/

public section

noncomputable section

open Metric Set Topology
open scoped OnePoint Quaternion RightActions

/-! ### 1. Complex projective line, one-point compactification, and classical Hopf map -/

namespace TauCeti.ComplexProjectiveSpace

private lemma eq_affineParam_one_zero_of_notMem_affineOpen_zero {p : ComplexProjectiveSpace 1}
    (hp : p ∉ affineOpen (0 : Fin 2)) : p = affineParam 1 0 := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    have hv0 : v.val 0 = 0 := by simpa [mk_mem_affineOpen_iff] using hp
    have hvnorm : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) v.val).symm
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
    have hv1 : ‖v.val 1‖ = 1 := by rw [hv0, norm_zero] at hvnorm; nlinarith [norm_nonneg (v.val 1)]
    have hmem : mk 1 v ∈ affineOpen 1 :=
      (mk_mem_affineOpen_iff 1 v).2 (norm_ne_zero_iff.1 (hv1.trans_ne one_ne_zero))
    have hrec := affineParam_ratio 1 hmem
    have hfun : (fun j : Fin 1 ↦ ratio 1 ((1 : Fin 2).succAbove j) (mk 1 v)) = 0 :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; simp [hv0]
    rw [hfun] at hrec; exact hrec.symm

private lemma affineParam_zero_const_ratio {p : ComplexProjectiveSpace 1}
    (hp : p ∈ affineOpen (0 : Fin 2)) :
    affineParam 0 (fun _ : Fin 1 ↦ ratio 0 1 p) = p := by
  have hfun : (fun _ : Fin 1 ↦ ratio 0 1 p) =
      fun j : Fin 1 ↦ ratio 0 ((0 : Fin 2).succAbove j) p :=
    funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; rfl
  rw [hfun]; exact affineParam_ratio 0 hp

/-- The standard affine parametrization $z \mapsto [1 : z]$ is an open embedding of $\mathbb{C}$
into $\mathbb{CP}^1$. -/
theorem isOpenEmbedding_affineParam_zero_const :
    IsOpenEmbedding (fun z : ℂ ↦ affineParam (0 : Fin 2) (fun _ ↦ z)) := by
  convert ((affineChart (n := 1) 0).symm.isOpenEmbedding (affineChart_target 0)).comp
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenEmbedding using 1
  funext z
  simp [funext (uniqueElim_const z)]

/-- The image of the affine chart $z \mapsto [1 : z]$ in $\mathbb{CP}^1$ is the complement of the
point at infinity $[0 : 1]$. -/
theorem range_affineParam_zero_const :
    range (fun z : ℂ ↦ affineParam (0 : Fin 2) (fun _ ↦ z)) = {affineParam 1 0}ᶜ := by
  ext p; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨z, rfl⟩ h
    have hm : affineParam 0 (fun _ : Fin 1 ↦ z) ∈ affineOpen 0 := by simp
    rw [h] at hm; simp at hm
  · have hmem : p ∈ affineOpen 0 := by
      by_contra hnot; exact hp (eq_affineParam_one_zero_of_notMem_affineOpen_zero hnot)
    exact ⟨ratio 0 1 p, affineParam_zero_const_ratio hmem⟩

/-- Explicit homeomorphism identifying the complex projective line $\mathbb{CP}^1$ with the
one-point compactification $\mathbb{C} \cup \{\infty\}$, sending $[1 : z]$ to $z$ and $[0 : 1]$ to
$\infty$. -/
def homeomorphOnePoint : ComplexProjectiveSpace 1 ≃ₜ OnePoint ℂ :=
  (OnePoint.equivOfIsEmbeddingOfRangeEq (affineParam 1 0)
    (fun z : ℂ ↦ affineParam (0 : Fin 2) (fun _ ↦ z))
    isOpenEmbedding_affineParam_zero_const.isEmbedding
    range_affineParam_zero_const).symm

/-- Definitional formula for `ComplexProjectiveSpace.homeomorphOnePoint`. -/
theorem homeomorphOnePoint_def :
    homeomorphOnePoint =
      (OnePoint.equivOfIsEmbeddingOfRangeEq (affineParam 1 0)
        (fun z : ℂ ↦ affineParam (0 : Fin 2) (fun _ ↦ z))
        isOpenEmbedding_affineParam_zero_const.isEmbedding
        range_affineParam_zero_const).symm := by rfl

/-- The inverse of `ComplexProjectiveSpace.homeomorphOnePoint` sends `z : ℂ` to `[1 : z]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_symm_coe (z : ℂ) :
    homeomorphOnePoint.symm z = affineParam 0 (fun _ ↦ z) := by rfl

/-- The inverse of `ComplexProjectiveSpace.homeomorphOnePoint` sends `∞` to `[0 : 1]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_symm_infty :
    homeomorphOnePoint.symm ∞ = affineParam 1 0 := by rfl

/-- On the affine chart `affineOpen 0`, `homeomorphOnePoint` evaluates to `ratio 0 1 p`. -/
theorem homeomorphOnePoint_apply_of_mem_affineOpen {p : ComplexProjectiveSpace 1}
    (hp : p ∈ affineOpen 0) :
    homeomorphOnePoint p = (ratio 0 1 p : OnePoint ℂ) :=
  homeomorphOnePoint.toEquiv.eq_symm_apply.1 (affineParam_zero_const_ratio hp).symm

/-- Outside `affineOpen 0`, `homeomorphOnePoint` evaluates to `∞`. -/
theorem homeomorphOnePoint_apply_of_notMem_affineOpen {p : ComplexProjectiveSpace 1}
    (hp : p ∉ affineOpen 0) :
    homeomorphOnePoint p = ∞ :=
  homeomorphOnePoint.toEquiv.eq_symm_apply.1
    (eq_affineParam_one_zero_of_notMem_affineOpen_zero hp)

/-- Evaluation of `ComplexProjectiveSpace.homeomorphOnePoint` on `affineParam 0 z`. -/
@[simp, grind =]
theorem homeomorphOnePoint_affineParam_zero (z : Fin 1 → ℂ) :
    homeomorphOnePoint (affineParam 0 z) = (z 0 : OnePoint ℂ) := by
  rw [homeomorphOnePoint_apply_of_mem_affineOpen (by simp)]; simp

/-- Evaluation of `ComplexProjectiveSpace.homeomorphOnePoint` at the point at infinity `[0 : 1]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_affineParam_one_zero :
    homeomorphOnePoint (affineParam 1 0) = ∞ :=
  homeomorphOnePoint_apply_of_notMem_affineOpen (by simp)

/-- On homogeneous representatives with $v_0 \neq 0$, `homeomorphOnePoint` evaluates to
$v_1 / v_0$. -/
@[simp, grind =]
theorem homeomorphOnePoint_mk_of_ne_zero {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : v.val 0 ≠ 0) :
    homeomorphOnePoint (mk 1 v) = ((v.val 1 / v.val 0 : ℂ) : OnePoint ℂ) := by
  rw [homeomorphOnePoint_apply_of_mem_affineOpen ((mk_mem_affineOpen_iff 0 v).2 hv), ratio_mk]

/-- On homogeneous representatives with $v_0 = 0$, `homeomorphOnePoint` evaluates to $\infty$. -/
@[simp, grind =]
theorem homeomorphOnePoint_mk_of_eq_zero {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : v.val 0 = 0) :
    homeomorphOnePoint (mk 1 v) = ∞ :=
  homeomorphOnePoint_apply_of_notMem_affineOpen (by simp [hv])

end TauCeti.ComplexProjectiveSpace

namespace TauCeti

private def classicalHopfVec (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2, 2 * (star (v.ofLp 0) * v.ofLp 1).re,
    2 * (star (v.ofLp 0) * v.ofLp 1).im]

private lemma norm_classicalHopfVec_sq (v : EuclideanSpace ℂ (Fin 2)) :
    ‖classicalHopfVec v‖ ^ 2 = (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [classicalHopfVec, Real.norm_eq_abs, sq_abs]
  change (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2) ^ 2 + (2 * (star (v.ofLp 0) * v.ofLp 1).re) ^ 2 +
      (2 * (star (v.ofLp 0) * v.ofLp 1).im) ^ 2 = _
  have hre_im : (star (v.ofLp 0) * v.ofLp 1).re ^ 2 + (star (v.ofLp 0) * v.ofLp 1).im ^ 2 =
      ‖v.ofLp 0‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, norm_mul, norm_star, mul_pow]
  linarith

private lemma continuous_classicalHopfVec : Continuous classicalHopfVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have c0 : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0
  have c1 : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1
  fin_cases i
  · exact (c0.norm.pow 2).sub (c1.norm.pow 2)
  · exact continuous_const.mul (Complex.continuous_re.comp ((continuous_star.comp c0).mul c1))
  · exact continuous_const.mul (Complex.continuous_im.comp ((continuous_star.comp c0).mul c1))

private lemma classicalHopfVec_mem_sphere (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    classicalHopfVec v.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hv : ‖v.val.ofLp 0‖ ^ 2 + ‖v.val.ofLp 1‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) v.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
  have hsq : ‖classicalHopfVec v.val‖ ^ 2 = 1 := by rw [norm_classicalHopfVec_sq, hv, one_pow]
  nlinarith [norm_nonneg (classicalHopfVec v.val)]

/-- The explicit classical quadratic Hopf map
$S(\mathbb{C}^2) \to S^2 \subseteq \mathbb{R}^3$ sending $(z_0, z_1)$ to
$(\lvert z_0 \rvert^2 - \lvert z_1 \rvert^2, 2\,\mathrm{Re}(\overline{z_0} z_1),
2\,\mathrm{Im}(\overline{z_0} z_1))$. -/
def classicalHopfMap :
    C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun v := ⟨classicalHopfVec v.val, classicalHopfVec_mem_sphere v⟩
  continuous_toFun := (continuous_classicalHopfVec.comp continuous_subtypeVal).subtype_mk _

/-- Coordinate vector formula for `TauCeti.classicalHopfMap`. -/
theorem classicalHopfMap_def (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (classicalHopfMap v : EuclideanSpace ℝ (Fin 3)) =
      !₂[‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2, 2 * (star (v.val 0) * v.val 1).re,
        2 * (star (v.val 0) * v.val 1).im] := by rfl

/-- Zeroth coordinate of `TauCeti.classicalHopfMap v`. -/
@[simp, grind =]
theorem classicalHopfMap_apply_zero (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (classicalHopfMap v : EuclideanSpace ℝ (Fin 3)) 0 = ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 := by rfl

/-- First coordinate of `TauCeti.classicalHopfMap v`. -/
@[simp, grind =]
theorem classicalHopfMap_apply_one (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (classicalHopfMap v : EuclideanSpace ℝ (Fin 3)) 1 = 2 * (star (v.val 0) * v.val 1).re := by rfl

/-- Second coordinate of `TauCeti.classicalHopfMap v`. -/
@[simp, grind =]
theorem classicalHopfMap_apply_two (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (classicalHopfMap v : EuclideanSpace ℝ (Fin 3)) 2 = 2 * (star (v.val 0) * v.val 1).im := by rfl

/-- `TauCeti.classicalHopfMap` is invariant under the unit-circle scalar action on `S(ℂ²)`. -/
@[simp, grind =]
theorem classicalHopfMap_smul (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    classicalHopfMap (c • v) = classicalHopfMap v := by
  have hc : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 c.property
  have hc_star : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hc]; simp
  apply Subtype.ext; rw [classicalHopfMap_def, classicalHopfMap_def]
  have h0 : ‖(c • v).val 0‖ ^ 2 - ‖(c • v).val 1‖ ^ 2 = ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 := by
    simp [hc]
  have hmul : star ((c • v).val 0) * (c • v).val 1 = star (v.val 0) * v.val 1 := by
    simp only [Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, star_mul]
    calc star (v.val 0) * star (c : ℂ) * ((c : ℂ) * v.val 1)
        = star (v.val 0) * (star (c : ℂ) * (c : ℂ)) * v.val 1 := by ring
      _ = star (v.val 0) * v.val 1 := by rw [hc_star, mul_one]
  rw [h0, hmul]

private def complexSouthUnit : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; change ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1; simp
    nlinarith [norm_nonneg (!₂[(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))]⟩

private def complexChartUnit (z : ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  let w : EuclideanSpace ℂ (Fin 2) := !₂[1, z]
  have hw : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0)
  ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩

/-- Explicit set-theoretic unit-vector section $S^2 \to S(\mathbb{C}^2)$ of `classicalHopfMap`,
sending $(-1, 0, 0)$ to $(0, 1)$ and every $x = (x_0, x_1, x_2)$ with $x_0 \neq -1$ to the unit
normalization of $(1, (x_1 + i x_2) / (1 + x_0))$. -/
def complexHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  classical
  exact if x.val 0 = -1 then complexSouthUnit
    else complexChartUnit (((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) / (1 + (x.val 0 : ℂ)))

/-- At the south pole `x₀ = -1`, `TauCeti.complexHopfSection` evaluates to `(0, 1)`. -/
theorem complexHopfSection_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 = -1) :
    (complexHopfSection x : EuclideanSpace ℂ (Fin 2)) = !₂[0, 1] := by
  simp [complexHopfSection, complexSouthUnit, hx]

/-- Away from `x₀ = -1`, `TauCeti.complexHopfSection` evaluates to the unit normalization of
`(1, (x₁ + i x₂) / (1 + x₀))`. -/
theorem complexHopfSection_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 ≠ -1) :
    (complexHopfSection x : EuclideanSpace ℂ (Fin 2)) =
      NormedSpace.normalize !₂[1, ((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) /
        (1 + (x.val 0 : ℂ))] := by
  simp [complexHopfSection, complexChartUnit, hx]

namespace ComplexProjectiveSpace

private lemma affineParam_zero_eq_mk_chart (z : ℂ) :
    affineParam 0 (fun _ ↦ z) = mk 1 (complexChartUnit z) ∧
      (classicalHopfMap (complexChartUnit z) : EuclideanSpace ℝ (Fin 3)) =
        !₂[(1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), 2 * z.re / (1 + ‖z‖ ^ 2),
          2 * z.im / (1 + ‖z‖ ^ 2)] := by
  let w : EuclideanSpace ℂ (Fin 2) := !₂[1, z]
  have hnorm_sq : ‖w‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; change ‖(1 : ℂ)‖ ^ 2 + ‖z‖ ^ 2 = 1 + ‖z‖ ^ 2; simp
  have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0)
  have hn_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw_ne
  have hu0 : (complexChartUnit z).val 0 = (‖w‖⁻¹ : ℝ) := by
    simp [complexChartUnit, NormedSpace.normalize, w]
  have hu1 : (complexChartUnit z).val 1 = (‖w‖⁻¹ : ℝ) * z := by
    simp [complexChartUnit, NormedSpace.normalize, w, Complex.real_smul]
  have hmem : mk 1 (complexChartUnit z) ∈ affineOpen 0 := by
    rw [mk_mem_affineOpen_iff, hu0]; exact Complex.ofReal_ne_zero.2 (inv_ne_zero hn_ne)
  have hrat : ratio 0 1 (mk 1 (complexChartUnit z)) = z := by
    rw [ratio_mk, hu0, hu1, mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.2 (inv_ne_zero hn_ne))]
  have hmk : affineParam 0 (fun _ ↦ z) = mk 1 (complexChartUnit z) := by
    have hfun : (fun _ : Fin 1 ↦ z) = fun _ : Fin 1 ↦ ratio 0 1 (mk 1 (complexChartUnit z)) :=
      funext fun _ ↦ hrat.symm
    rw [hfun]; exact affineParam_zero_const_ratio hmem
  refine ⟨hmk, ?_⟩
  rw [classicalHopfMap_def]
  have hstar : star ((complexChartUnit z).val 0) * (complexChartUnit z).val 1 =
      ((‖w‖ ^ 2)⁻¹ : ℝ) * z := by
    rw [hu0, hu1, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hre : 2 * (star ((complexChartUnit z).val 0) * (complexChartUnit z).val 1).re =
      2 * z.re / (1 + ‖z‖ ^ 2) := by rw [hstar, hnorm_sq, Complex.re_ofReal_mul]; ring
  have him : 2 * (star ((complexChartUnit z).val 0) * (complexChartUnit z).val 1).im =
      2 * z.im / (1 + ‖z‖ ^ 2) := by rw [hstar, hnorm_sq, Complex.im_ofReal_mul]; ring
  have hdiff : ‖(complexChartUnit z).val 0‖ ^ 2 - ‖(complexChartUnit z).val 1‖ ^ 2 =
      (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
    rw [hu0, hu1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w))]
    calc (‖w‖⁻¹) ^ 2 - (‖w‖⁻¹ * ‖z‖) ^ 2 = (1 - ‖z‖ ^ 2) * (‖w‖ ^ 2)⁻¹ := by ring
      _ = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by rw [hnorm_sq, div_eq_mul_inv]
  rw [hdiff, hre, him]

private lemma affineParam_one_zero_eq_mk_south :
    affineParam 1 0 = mk 1 complexSouthUnit ∧
      (classicalHopfMap complexSouthUnit : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0] := by
  have hmem : mk 1 complexSouthUnit ∈ affineOpen 1 :=
    (mk_mem_affineOpen_iff 1 complexSouthUnit).2 (show (1 : ℂ) ≠ 0 from one_ne_zero)
  have hmk : affineParam 1 0 = mk 1 complexSouthUnit := by
    have hrec := affineParam_ratio 1 hmem
    have hfun : (fun j : Fin 1 ↦
        ratio 1 ((1 : Fin 2).succAbove j) (mk 1 complexSouthUnit)) = 0 :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; simp [complexSouthUnit]
    rw [hfun] at hrec; exact hrec
  refine ⟨hmk, ?_⟩
  rw [classicalHopfMap_def]
  change !₂[‖(0 : ℂ)‖ ^ 2 - ‖(1 : ℂ)‖ ^ 2, 2 * (star (0 : ℂ) * 1).re,
    2 * (star (0 : ℂ) * 1).im] = !₂[-1, 0, 0]
  simp

private def hopfToSphere2 :
    ComplexProjectiveSpace 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ComplexProjectiveSpace.lift 1 classicalHopfMap classicalHopfMap_smul

private lemma hopfToSphere2_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfToSphere2 (mk 1 v) = classicalHopfMap v :=
  ComplexProjectiveSpace.lift_mk 1 classicalHopfMap classicalHopfMap_smul v

private def hopfFromSphere2 (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ComplexProjectiveSpace 1 :=
  mk 1 (complexHopfSection x)

private lemma hopfFromSphere2_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 = -1) : hopfFromSphere2 x = affineParam 1 0 := by
  simp [hopfFromSphere2, complexHopfSection, hx, affineParam_one_zero_eq_mk_south.1.symm]

private lemma hopfFromSphere2_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 ≠ -1) :
    hopfFromSphere2 x =
      affineParam 0 (fun _ ↦ ((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) / (1 +
        (x.val 0 : ℂ))) := by
  simp [hopfFromSphere2, complexHopfSection, hx, (affineParam_zero_eq_mk_chart _).1.symm]

private lemma hopfSphere2Equiv_left_inv (p : ComplexProjectiveSpace 1) :
    hopfFromSphere2 (hopfToSphere2 p) = p := by
  by_cases hp : p ∈ affineOpen 0
  · set z := ratio 0 1 p
    obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart z
    rw [← affineParam_zero_const_ratio hp, hmk, hopfToSphere2_mk]
    have hx0 : (classicalHopfMap (complexChartUnit z)).val 0 = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
      rw [hu]; rfl
    have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h1x0 : 1 + (classicalHopfMap (complexChartUnit z)).val 0 = 2 / (1 + ‖z‖ ^ 2) := by
      rw [hx0]; field_simp; ring
    have hne : (classicalHopfMap (complexChartUnit z)).val 0 ≠ -1 := fun hneg ↦ by
      rw [hneg] at h1x0; linarith [show (0 : ℝ) < 2 / (1 + ‖z‖ ^ 2) by positivity]
    rw [hopfFromSphere2_of_ne_neg_one hne]
    have hcoord : (((classicalHopfMap (complexChartUnit z)).val 1 : ℂ) +
        ((classicalHopfMap (complexChartUnit z)).val 2 : ℂ) * Complex.I) /
        (1 + ((classicalHopfMap (complexChartUnit z)).val 0 : ℂ)) = z := by
      have hx1 : (classicalHopfMap (complexChartUnit z)).val 1 = 2 * z.re / (1 + ‖z‖ ^ 2) := by
        rw [hu]; rfl
      have hx2 : (classicalHopfMap (complexChartUnit z)).val 2 = 2 * z.im / (1 + ‖z‖ ^ 2) := by
        rw [hu]; rfl
      have hden : (1 : ℂ) + ((classicalHopfMap (complexChartUnit z)).val 0 : ℂ) =
          (2 : ℂ) / (1 + ‖z‖ ^ 2 : ℝ) := by exact_mod_cast h1x0
      have hd0' : (1 : ℂ) + (‖z‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hx1, hx2, hden]; push_cast; field_simp [hd0']; rw [Complex.re_add_im]
    rw [hcoord, hmk]
  · rw [eq_affineParam_one_zero_of_notMem_affineOpen_zero hp]
    obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
    rw [hmk, hopfToSphere2_mk]
    have hx0 : (classicalHopfMap complexSouthUnit).val 0 = -1 := by rw [hu]; rfl
    rw [hopfFromSphere2_of_eq_neg_one hx0, hmk]

private lemma hopfSphere2Equiv_right_inv (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    hopfToSphere2 (hopfFromSphere2 x) = x := by
  have hxnorm : (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) x.val).symm
    rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.1 x.property, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  by_cases hx0 : x.val 0 = -1
  · rw [hopfFromSphere2_of_eq_neg_one hx0]
    obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
    rw [hmk, hopfToSphere2_mk]; apply Subtype.ext; rw [hu]; ext i; fin_cases i
    · exact hx0.symm
    · exact (by nlinarith : x.val 1 = 0).symm
    · exact (by nlinarith : x.val 2 = 0).symm
  · rw [hopfFromSphere2_of_ne_neg_one hx0]
    have h1x0_pos : 0 < 1 + x.val 0 := lt_of_le_of_ne (by nlinarith) (fun h ↦ hx0 (by linarith))
    set z : ℂ := ((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) / (1 + (x.val 0 : ℂ))
    obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart z
    rw [hmk, hopfToSphere2_mk]
    have hz_eq : z = (((1 + x.val 0)⁻¹ : ℝ) : ℂ) * ((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) := by
      rw [Complex.ofReal_inv, ← div_eq_inv_mul]; push_cast; rfl
    have hz_re : z.re = x.val 1 / (1 + x.val 0) := by
      rw [hz_eq, Complex.re_ofReal_mul]; simp [div_eq_inv_mul]
    have hz_im : z.im = x.val 2 / (1 + x.val 0) := by
      rw [hz_eq, Complex.im_ofReal_mul]; simp [div_eq_inv_mul]
    have hz_sq : ‖z‖ ^ 2 = (1 - x.val 0) / (1 + x.val 0) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
      field_simp [h1x0_pos.ne']; linarith
    have hden : 1 + ‖z‖ ^ 2 = 2 / (1 + x.val 0) := by rw [hz_sq]; field_simp [h1x0_pos.ne']; ring
    apply Subtype.ext; rw [hu]; ext i; fin_cases i
    · change (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = x.val 0; rw [hz_sq]; field_simp [h1x0_pos.ne']; ring
    · change 2 * z.re / (1 + ‖z‖ ^ 2) = x.val 1; rw [hz_re, hden]; field_simp [h1x0_pos.ne']
    · change 2 * z.im / (1 + ‖z‖ ^ 2) = x.val 2; rw [hz_im, hden]; field_simp [h1x0_pos.ne']

/-- Explicit homeomorphism $\mathbb{CP}^1 \simeq_t S^2$ obtained by descending `classicalHopfMap`
along the complex Hopf projection `mk 1`, with explicit stereographic inverse away from
$(-1, 0, 0)$. -/
def hopfHomeomorphSphere2 :
    ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have hcont : Continuous hopfToSphere2 :=
    continuous_iff_continuousAt.2 fun p ↦ by
      obtain ⟨v, rfl⟩ := mk_surjective 1 p
      exact continuousAt_lift 1 classicalHopfMap_smul classicalHopfMap.continuous.continuousAt
  hcont.homeoOfEquivCompactToT2 (f :=
    { toFun := hopfToSphere2
      invFun := hopfFromSphere2
      left_inv := hopfSphere2Equiv_left_inv
      right_inv := hopfSphere2Equiv_right_inv })

/-- Definitional quotient-lift formula for `ComplexProjectiveSpace.hopfHomeomorphSphere2`. -/
theorem hopfHomeomorphSphere2_def (p : ComplexProjectiveSpace 1) :
    hopfHomeomorphSphere2 p =
      ComplexProjectiveSpace.lift 1 classicalHopfMap classicalHopfMap_smul p := by rfl

/-- Evaluating `hopfHomeomorphSphere2` on a projective class `mk 1 v` yields
`classicalHopfMap v`. -/
@[simp, grind =]
theorem hopfHomeomorphSphere2_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfHomeomorphSphere2 (mk 1 v) = classicalHopfMap v :=
  hopfToSphere2_mk v

/-- Projecting `complexHopfSection x` to `ℂP¹` yields `hopfHomeomorphSphere2.symm x`. -/
@[simp, grind =]
theorem mk_complexHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mk 1 (complexHopfSection x) = hopfHomeomorphSphere2.symm x := by rfl

/-- At the south pole $(-1, 0, 0)$, `hopfHomeomorphSphere2.symm` evaluates to $[0 : 1]$. -/
theorem hopfHomeomorphSphere2_symm_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 = -1) : hopfHomeomorphSphere2.symm x = affineParam 1 0 :=
  hopfFromSphere2_of_eq_neg_one hx

/-- Away from $(-1, 0, 0)$, `hopfHomeomorphSphere2.symm` sends $(x_0, x_1, x_2)$ to
$[1 : (x_1 + i x_2) / (1 + x_0)]$. -/
theorem hopfHomeomorphSphere2_symm_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x.val 0 ≠ -1) :
    hopfHomeomorphSphere2.symm x =
      affineParam 0 (fun _ ↦ ((x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I) / (1 + (x.val 0 : ℂ))) :=
  hopfFromSphere2_of_ne_neg_one hx

/-- Explicit inverse-stereographic coordinates of `hopfHomeomorphSphere2 (affineParam 0 z)`. -/
theorem hopfHomeomorphSphere2_affineParam_zero_coe (z : Fin 1 → ℂ) :
    (hopfHomeomorphSphere2 (affineParam 0 z) : EuclideanSpace ℝ (Fin 3)) =
      !₂[(1 - ‖z 0‖ ^ 2) / (1 + ‖z 0‖ ^ 2), 2 * (z 0).re / (1 + ‖z 0‖ ^ 2),
        2 * (z 0).im / (1 + ‖z 0‖ ^ 2)] := by
  have hz : z = fun _ ↦ z 0 := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
  obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart (z 0)
  rw [hz, hmk, hopfHomeomorphSphere2_mk, hu]

/-- `hopfHomeomorphSphere2` sends the point at infinity `[0 : 1]` to `(-1, 0, 0)`. -/
@[simp, grind =]
theorem hopfHomeomorphSphere2_affineParam_one_zero_coe :
    (hopfHomeomorphSphere2 (affineParam 1 0) : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0] := by
  obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
  rw [hmk, hopfHomeomorphSphere2_mk, hu]

end ComplexProjectiveSpace

/-- `TauCeti.complexHopfSection` is a right inverse to `TauCeti.classicalHopfMap`. -/
@[simp, grind =]
theorem classicalHopfMap_complexHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    classicalHopfMap (complexHopfSection x) = x := by
  rw [← ComplexProjectiveSpace.hopfHomeomorphSphere2_mk,
    ComplexProjectiveSpace.mk_complexHopfSection, Homeomorph.apply_symm_apply]

end TauCeti

/-! ### 2. Quaternionic projective line, one-point compactification, and quaternionic Hopf map -/

namespace TauCeti.QuaternionicProjectiveSpace

private lemma eq_affineParam_one_zero_of_notMem_affineOpen_zero {p : QuaternionicProjectiveSpace 1}
    (hp : p ∉ affineOpen (0 : Fin 2)) : p = affineParam 1 0 := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    have hv0 : v.val 0 = 0 := by simpa [mk_mem_affineOpen_iff] using hp
    have hvnorm : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ) v.val).symm
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
    have hv1 : ‖v.val 1‖ = 1 := by rw [hv0, norm_zero] at hvnorm; nlinarith [norm_nonneg (v.val 1)]
    have hmem : mk 1 v ∈ affineOpen 1 :=
      (mk_mem_affineOpen_iff 1 v).2 (norm_ne_zero_iff.1 (hv1.trans_ne one_ne_zero))
    have hrec := affineParam_ratio 1 hmem
    have hfun : (fun j : Fin 1 ↦ ratio 1 ((1 : Fin 2).succAbove j) (mk 1 v)) = 0 :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; simp [hv0]
    rw [hfun] at hrec; exact hrec.symm

private lemma affineParam_zero_const_ratio {p : QuaternionicProjectiveSpace 1}
    (hp : p ∈ affineOpen (0 : Fin 2)) :
    affineParam 0 (fun _ : Fin 1 ↦ ratio 0 1 p) = p := by
  have hfun : (fun _ : Fin 1 ↦ ratio 0 1 p) =
      fun j : Fin 1 ↦ ratio 0 ((0 : Fin 2).succAbove j) p :=
    funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; rfl
  rw [hfun]; exact affineParam_ratio 0 hp

/-- The standard affine parametrization $q \mapsto [1 : q]$ is an open embedding of $\mathbb{H}$
into $\mathbb{HP}^1$. -/
theorem isOpenEmbedding_affineParam_zero_const :
    IsOpenEmbedding (fun q : ℍ ↦ affineParam (0 : Fin 2) (fun _ ↦ q)) := by
  convert ((affineChart (n := 1) 0).symm.isOpenEmbedding (affineChart_target 0)).comp
    (Homeomorph.funUnique (Fin 1) ℍ).symm.isOpenEmbedding using 1
  funext q
  simp [funext (uniqueElim_const q)]

/-- The image of the affine chart $q \mapsto [1 : q]$ in $\mathbb{HP}^1$ is the complement of the
point at infinity $[0 : 1]$. -/
theorem range_affineParam_zero_const :
    range (fun q : ℍ ↦ affineParam (0 : Fin 2) (fun _ ↦ q)) = {affineParam 1 0}ᶜ := by
  ext p; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, rfl⟩ h
    have hm : affineParam 0 (fun _ : Fin 1 ↦ q) ∈ affineOpen 0 := by simp
    rw [h] at hm; simp at hm
  · have hmem : p ∈ affineOpen 0 := by
      by_contra hnot; exact hp (eq_affineParam_one_zero_of_notMem_affineOpen_zero hnot)
    exact ⟨ratio 0 1 p, affineParam_zero_const_ratio hmem⟩

/-- Explicit homeomorphism identifying the quaternionic projective line $\mathbb{HP}^1$ with the
one-point compactification $\mathbb{H} \cup \{\infty\}$, sending $[1 : q]$ to $q$ and $[0 : 1]$ to
$\infty$. -/
def homeomorphOnePoint : QuaternionicProjectiveSpace 1 ≃ₜ OnePoint ℍ :=
  (OnePoint.equivOfIsEmbeddingOfRangeEq (affineParam 1 0)
    (fun q : ℍ ↦ affineParam (0 : Fin 2) (fun _ ↦ q))
    isOpenEmbedding_affineParam_zero_const.isEmbedding
    range_affineParam_zero_const).symm

/-- Definitional formula for `QuaternionicProjectiveSpace.homeomorphOnePoint`. -/
theorem homeomorphOnePoint_def :
    homeomorphOnePoint =
      (OnePoint.equivOfIsEmbeddingOfRangeEq (affineParam 1 0)
        (fun q : ℍ ↦ affineParam (0 : Fin 2) (fun _ ↦ q))
        isOpenEmbedding_affineParam_zero_const.isEmbedding
        range_affineParam_zero_const).symm := by rfl

/-- The inverse of `QuaternionicProjectiveSpace.homeomorphOnePoint` sends `q : ℍ` to `[1 : q]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_symm_coe (q : ℍ) :
    homeomorphOnePoint.symm q = affineParam 0 (fun _ ↦ q) := by rfl

/-- The inverse of `QuaternionicProjectiveSpace.homeomorphOnePoint` sends `∞` to `[0 : 1]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_symm_infty :
    homeomorphOnePoint.symm ∞ = affineParam 1 0 := by rfl

/-- On the affine chart `affineOpen 0`, `homeomorphOnePoint` evaluates to `ratio 0 1 p`. -/
theorem homeomorphOnePoint_apply_of_mem_affineOpen {p : QuaternionicProjectiveSpace 1}
    (hp : p ∈ affineOpen 0) :
    homeomorphOnePoint p = (ratio 0 1 p : OnePoint ℍ) :=
  homeomorphOnePoint.toEquiv.eq_symm_apply.1 (affineParam_zero_const_ratio hp).symm

/-- Outside `affineOpen 0`, `homeomorphOnePoint` evaluates to `∞`. -/
theorem homeomorphOnePoint_apply_of_notMem_affineOpen {p : QuaternionicProjectiveSpace 1}
    (hp : p ∉ affineOpen 0) :
    homeomorphOnePoint p = ∞ :=
  homeomorphOnePoint.toEquiv.eq_symm_apply.1
    (eq_affineParam_one_zero_of_notMem_affineOpen_zero hp)

/-- Evaluation of `QuaternionicProjectiveSpace.homeomorphOnePoint` on `affineParam 0 q`. -/
@[simp, grind =]
theorem homeomorphOnePoint_affineParam_zero (q : Fin 1 → ℍ) :
    homeomorphOnePoint (affineParam 0 q) = (q 0 : OnePoint ℍ) := by
  rw [homeomorphOnePoint_apply_of_mem_affineOpen (by simp)]; simp

/-- Evaluation of `QuaternionicProjectiveSpace.homeomorphOnePoint` at `[0 : 1]`. -/
@[simp, grind =]
theorem homeomorphOnePoint_affineParam_one_zero :
    homeomorphOnePoint (affineParam 1 0) = ∞ :=
  homeomorphOnePoint_apply_of_notMem_affineOpen (by simp)

/-- On homogeneous representatives with $v_0 \neq 0$, `homeomorphOnePoint` evaluates to
$v_1 v_0^{-1}$. -/
@[simp, grind =]
theorem homeomorphOnePoint_mk_of_ne_zero {v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1}
    (hv : v.val 0 ≠ 0) :
    homeomorphOnePoint (mk 1 v) = ((v.val 1 * (v.val 0)⁻¹ : ℍ) : OnePoint ℍ) := by
  rw [homeomorphOnePoint_apply_of_mem_affineOpen ((mk_mem_affineOpen_iff 0 v).2 hv), ratio_mk]

/-- On homogeneous representatives with $v_0 = 0$, `homeomorphOnePoint` evaluates to $\infty$. -/
@[simp, grind =]
theorem homeomorphOnePoint_mk_of_eq_zero {v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1}
    (hv : v.val 0 = 0) :
    homeomorphOnePoint (mk 1 v) = ∞ :=
  homeomorphOnePoint_apply_of_notMem_affineOpen (by simp [hv])

end TauCeti.QuaternionicProjectiveSpace

namespace TauCeti

private def quaternionicHopfVec (v : PiLp 2 fun _ : Fin 2 ↦ ℍ) : EuclideanSpace ℝ (Fin 5) :=
  !₂[‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2, 2 * (v.ofLp 1 * star (v.ofLp 0)).re,
    2 * (v.ofLp 1 * star (v.ofLp 0)).imI, 2 * (v.ofLp 1 * star (v.ofLp 0)).imJ,
    2 * (v.ofLp 1 * star (v.ofLp 0)).imK]

private lemma norm_quaternionicHopfVec_sq (v : PiLp 2 fun _ : Fin 2 ↦ ℍ) :
    ‖quaternionicHopfVec v‖ ^ 2 = (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, quaternionicHopfVec,
    Real.norm_eq_abs, sq_abs]
  set p : ℍ := v.ofLp 1 * star (v.ofLp 0)
  change (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2) ^ 2 +
      ((2 * p.re) ^ 2 + ((2 * p.imI) ^ 2 + ((2 * p.imJ) ^ 2 + (2 * p.imK) ^ 2))) = _
  have hp_sq : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 =
      ‖v.ofLp 1‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, ← sq, norm_mul,
      Quaternion.norm_star, mul_pow]
  linarith

private lemma continuous_quaternionicHopfVec : Continuous quaternionicHopfVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have c0 : Continuous (fun v : PiLp 2 fun _ : Fin 2 ↦ ℍ ↦ v.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℍ) 0
  have c1 : Continuous (fun v : PiLp 2 fun _ : Fin 2 ↦ ℍ ↦ v.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℍ) 1
  have cp : Continuous (fun v : PiLp 2 fun _ : Fin 2 ↦ ℍ ↦ v.ofLp 1 * star (v.ofLp 0)) :=
    c1.mul (continuous_star.comp c0)
  fin_cases i
  · exact (c0.norm.pow 2).sub (c1.norm.pow 2)
  · exact continuous_const.mul (Quaternion.continuous_re.comp cp)
  · exact continuous_const.mul (Quaternion.continuous_imI.comp cp)
  · exact continuous_const.mul (Quaternion.continuous_imJ.comp cp)
  · exact continuous_const.mul (Quaternion.continuous_imK.comp cp)

private lemma quaternionicHopfVec_mem_sphere (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    quaternionicHopfVec v.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hv : ‖v.val.ofLp 0‖ ^ 2 + ‖v.val.ofLp 1‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ) v.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
  have hsq : ‖quaternionicHopfVec v.val‖ ^ 2 = 1 := by
    rw [norm_quaternionicHopfVec_sq, hv, one_pow]
  nlinarith [norm_nonneg (quaternionicHopfVec v.val)]

/-- The explicit quadratic quaternionic Hopf map
$S(\mathbb{H}^2) \to S^4 \subseteq \mathbb{R}^5$ sending a unit pair $(q_0, q_1)$ to
$(\lvert q_0 \rvert^2 - \lvert q_1 \rvert^2, 2(q_1 \overline{q_0})_{\mathrm{re}},
2(q_1 \overline{q_0})_{\mathbf{i}}, 2(q_1 \overline{q_0})_{\mathbf{j}},
2(q_1 \overline{q_0})_{\mathbf{k}})$. -/
def quaternionicHopfMap :
    C(sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1, sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) where
  toFun v := ⟨quaternionicHopfVec v.val, quaternionicHopfVec_mem_sphere v⟩
  continuous_toFun := (continuous_quaternionicHopfVec.comp continuous_subtypeVal).subtype_mk _

/-- Coordinate vector formula for `TauCeti.quaternionicHopfMap`. -/
theorem quaternionicHopfMap_def (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) =
      !₂[‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2, 2 * (v.val 1 * star (v.val 0)).re,
        2 * (v.val 1 * star (v.val 0)).imI, 2 * (v.val 1 * star (v.val 0)).imJ,
        2 * (v.val 1 * star (v.val 0)).imK] := by rfl

/-- Zeroth coordinate of `TauCeti.quaternionicHopfMap v`. -/
@[simp, grind =]
theorem quaternionicHopfMap_apply_zero (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) 0 = ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 := by rfl

/-- First coordinate of `TauCeti.quaternionicHopfMap v`. -/
@[simp, grind =]
theorem quaternionicHopfMap_apply_one (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) 1 = 2 * (v.val 1 * star (v.val 0)).re := by
      rfl

/-- Second coordinate of `TauCeti.quaternionicHopfMap v`. -/
@[simp, grind =]
theorem quaternionicHopfMap_apply_two (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) 2 = 2 * (v.val 1 * star (v.val 0)).imI := by
      rfl

/-- Third coordinate of `TauCeti.quaternionicHopfMap v`. -/
@[simp, grind =]
theorem quaternionicHopfMap_apply_three (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) 3 = 2 * (v.val 1 * star (v.val 0)).imJ := by
      rfl

/-- Fourth coordinate of `TauCeti.quaternionicHopfMap v`. -/
@[simp, grind =]
theorem quaternionicHopfMap_apply_four (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    (quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) 4 = 2 * (v.val 1 * star (v.val 0)).imK := by
      rfl

/-- `TauCeti.quaternionicHopfMap` is invariant under the right unit-quaternion action on `S(ℍ²)`. -/
@[simp, grind =]
theorem quaternionicHopfMap_op_smul (u : sphere (0 : ℍ) 1)
    (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    quaternionicHopfMap (v <• u) = quaternionicHopfMap v := by
  have hu : ‖(u : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.property
  have hu_star : (u : ℍ) * star (u : ℍ) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, mul_one,
      Quaternion.coe_one]
  apply Subtype.ext; rw [quaternionicHopfMap_def, quaternionicHopfMap_def]
  have h0 : ‖(v <• u).val 0‖ ^ 2 - ‖(v <• u).val 1‖ ^ 2 = ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 := by
    simp [Sphere.coe_op_sphere_smul, hu]
  have hmul : (v <• u).val 1 * star ((v <• u).val 0) = v.val 1 * star (v.val 0) := by
    simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul,
      MulOpposite.unop_op, star_mul]
    calc v.val 1 * (u : ℍ) * (star (u : ℍ) * star (v.val 0))
        = v.val 1 * ((u : ℍ) * star (u : ℍ)) * star (v.val 0) := by noncomm_ring
      _ = v.val 1 * star (v.val 0) := by rw [hu_star, mul_one]
  rw [h0, hmul]

private def quatSouthUnit : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1 :=
  ⟨!₂[0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[(0 : ℍ), 1] : PiLp 2 fun _ : Fin 2 ↦ ℍ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; change ‖(0 : ℍ)‖ ^ 2 + ‖(1 : ℍ)‖ ^ 2 = 1; simp
    nlinarith [norm_nonneg (!₂[(0 : ℍ), 1] : PiLp 2 fun _ : Fin 2 ↦ ℍ)]⟩

private def quatChartUnit (q : ℍ) : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1 :=
  let w : PiLp 2 fun _ : Fin 2 ↦ ℍ := !₂[1, q]
  have hw : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : PiLp 2 fun _ : Fin 2 ↦ ℍ ↦ u 0) h0)
  ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩

/-- Explicit set-theoretic unit-vector section $S^4 \to S(\mathbb{H}^2)$ of `quaternionicHopfMap`,
sending $(-1, 0, 0, 0, 0)$ to $(0, 1)$ and every $x = (x_0, x_1, x_2, x_3, x_4)$ with
$x_0 \neq -1$ to the unit normalization of
$(1, (1 + x_0)^{-1}(x_1 + x_2 \mathbf{i} + x_3 \mathbf{j} + x_4 \mathbf{k}))$. -/
def quaternionicHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1 := by
  classical
  exact if x.val 0 = -1 then quatSouthUnit
    else quatChartUnit ((1 + x.val 0)⁻¹ • (⟨x.val 1, x.val 2, x.val 3, x.val 4⟩ : ℍ))

/-- At the south pole `x₀ = -1`, `TauCeti.quaternionicHopfSection` evaluates to `(0, 1)`. -/
theorem quaternionicHopfSection_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 = -1) :
    (quaternionicHopfSection x : PiLp 2 fun _ : Fin 2 ↦ ℍ) = !₂[0, 1] := by
  simp [quaternionicHopfSection, quatSouthUnit, hx]

/-- Away from `x₀ = -1`, `TauCeti.quaternionicHopfSection` evaluates to the unit normalization of
`(1, (1 + x₀)⁻¹ • ⟨x₁, x₂, x₃, x₄⟩)`. -/
theorem quaternionicHopfSection_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 ≠ -1) :
    (quaternionicHopfSection x : PiLp 2 fun _ : Fin 2 ↦ ℍ) =
      NormedSpace.normalize !₂[1, (1 +
        x.val 0)⁻¹ • (⟨x.val 1, x.val 2, x.val 3, x.val 4⟩ : ℍ)] := by
  simp [quaternionicHopfSection, quatChartUnit, hx]

namespace QuaternionicProjectiveSpace

private lemma affineParam_zero_eq_mk_chart (q : ℍ) :
    affineParam 0 (fun _ ↦ q) = mk 1 (quatChartUnit q) ∧
      (quaternionicHopfMap (quatChartUnit q) : EuclideanSpace ℝ (Fin 5)) =
        !₂[(1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2), 2 * q.re / (1 + ‖q‖ ^ 2),
          2 * q.imI / (1 + ‖q‖ ^ 2), 2 * q.imJ / (1 + ‖q‖ ^ 2),
          2 * q.imK / (1 + ‖q‖ ^ 2)] := by
  let w : PiLp 2 fun _ : Fin 2 ↦ ℍ := !₂[1, q]
  have hnorm_sq : ‖w‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; change ‖(1 : ℍ)‖ ^ 2 + ‖q‖ ^ 2 = 1 + ‖q‖ ^ 2; simp
  have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : PiLp 2 fun _ : Fin 2 ↦ ℍ ↦ u 0) h0)
  have hn_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw_ne
  have hu0 : (quatChartUnit q).val 0 = (‖w‖⁻¹ : ℝ) • (1 : ℍ) := by
    simp [quatChartUnit, NormedSpace.normalize, w]
  have hu1 : (quatChartUnit q).val 1 = (‖w‖⁻¹ : ℝ) • q := by
    simp [quatChartUnit, NormedSpace.normalize, w]
  have hmem : mk 1 (quatChartUnit q) ∈ affineOpen 0 :=
    (mk_mem_affineOpen_iff 0 _).2 (hu0 ▸ smul_ne_zero (inv_ne_zero hn_ne) one_ne_zero)
  have hrat : ratio 0 1 (mk 1 (quatChartUnit q)) = q := by
    rw [ratio_mk, hu0, hu1, smul_inv₀, inv_one, inv_inv, mul_smul_comm, mul_one, smul_smul,
      mul_inv_cancel₀ hn_ne, one_smul]
  have hmk : affineParam 0 (fun _ ↦ q) = mk 1 (quatChartUnit q) := by
    have hfun : (fun _ : Fin 1 ↦ q) = fun _ : Fin 1 ↦ ratio 0 1 (mk 1 (quatChartUnit q)) :=
      funext fun _ ↦ hrat.symm
    rw [hfun]; exact affineParam_zero_const_ratio hmem
  refine ⟨hmk, ?_⟩
  rw [quaternionicHopfMap_def]
  have hprod : (quatChartUnit q).val 1 * star ((quatChartUnit q).val 0) =
      (1 + ‖q‖ ^ 2)⁻¹ • q := by
    rw [hu0, hu1, Quaternion.star_smul, star_one, smul_mul_smul_comm, mul_one, ← sq, inv_pow,
      hnorm_sq]
  have hdiff : ‖(quatChartUnit q).val 0‖ ^ 2 - ‖(quatChartUnit q).val 1‖ ^ 2 =
      (1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2) := by
    rw [hu0, hu1, norm_smul, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w))]
    calc (‖w‖⁻¹) ^ 2 - (‖w‖⁻¹ * ‖q‖) ^ 2 = (1 - ‖q‖ ^ 2) * (‖w‖ ^ 2)⁻¹ := by ring
      _ = (1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2) := by rw [hnorm_sq, div_eq_mul_inv]
  rw [hdiff, hprod]
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    smul_eq_mul]
  congr 1; ext i
  fin_cases i <;> dsimp <;> simp only [div_eq_mul_inv] <;> ring

private lemma affineParam_one_zero_eq_mk_south :
    affineParam 1 0 = mk 1 quatSouthUnit ∧
      (quaternionicHopfMap quatSouthUnit : EuclideanSpace ℝ (Fin 5)) = !₂[-1, 0, 0, 0, 0] := by
  have hmem : mk 1 quatSouthUnit ∈ affineOpen 1 :=
    (mk_mem_affineOpen_iff 1 quatSouthUnit).2 (show (1 : ℍ) ≠ 0 from one_ne_zero)
  have hmk : affineParam 1 0 = mk 1 quatSouthUnit := by
    have hrec := affineParam_ratio 1 hmem
    have hfun : (fun j : Fin 1 ↦
        ratio 1 ((1 : Fin 2).succAbove j) (mk 1 quatSouthUnit)) = 0 :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; simp [quatSouthUnit]
    rw [hfun] at hrec; exact hrec
  refine ⟨hmk, ?_⟩
  rw [quaternionicHopfMap_def]
  change !₂[‖(0 : ℍ)‖ ^ 2 - ‖(1 : ℍ)‖ ^ 2, 2 * ((1 : ℍ) * star (0 : ℍ)).re,
    2 * ((1 : ℍ) * star (0 : ℍ)).imI, 2 * ((1 : ℍ) * star (0 : ℍ)).imJ,
    2 * ((1 : ℍ) * star (0 : ℍ)).imK] = !₂[-1, 0, 0, 0, 0]
  simp

private def hopfToSphere4 :
    QuaternionicProjectiveSpace 1 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  QuaternionicProjectiveSpace.lift 1 quaternionicHopfMap quaternionicHopfMap_op_smul

private lemma hopfToSphere4_mk (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    hopfToSphere4 (mk 1 v) = quaternionicHopfMap v :=
  QuaternionicProjectiveSpace.lift_mk 1 quaternionicHopfMap quaternionicHopfMap_op_smul v

private def hopfFromSphere4 (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    QuaternionicProjectiveSpace 1 :=
  mk 1 (quaternionicHopfSection x)

private lemma hopfFromSphere4_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 = -1) : hopfFromSphere4 x = affineParam 1 0 := by
  simp [hopfFromSphere4, quaternionicHopfSection, hx, affineParam_one_zero_eq_mk_south.1.symm]

private lemma hopfFromSphere4_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 ≠ -1) :
    hopfFromSphere4 x =
      affineParam 0 (fun _ ↦ (1 + x.val 0)⁻¹ • (⟨x.val 1, x.val 2, x.val 3, x.val 4⟩ : ℍ)) := by
  simp [hopfFromSphere4, quaternionicHopfSection, hx, (affineParam_zero_eq_mk_chart _).1.symm]

private lemma hopfSphere4Equiv_left_inv (p : QuaternionicProjectiveSpace 1) :
    hopfFromSphere4 (hopfToSphere4 p) = p := by
  by_cases hp : p ∈ affineOpen 0
  · set q := ratio 0 1 p
    obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart q
    rw [← affineParam_zero_const_ratio hp, hmk, hopfToSphere4_mk]
    set y := quaternionicHopfMap (quatChartUnit q)
    have hy0 : y.val 0 = (1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2) := by rw [hu]; rfl
    have hpos : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
    have h1y0 : 1 + y.val 0 = 2 / (1 + ‖q‖ ^ 2) := by rw [hy0]; field_simp; ring
    have hne : y.val 0 ≠ -1 := fun hneg ↦ by
      rw [hneg] at h1y0; linarith [show (0 : ℝ) < 2 / (1 + ‖q‖ ^ 2) by positivity]
    rw [hopfFromSphere4_of_ne_neg_one hne]
    have hcoord : (1 + y.val 0)⁻¹ • (⟨y.val 1, y.val 2, y.val 3, y.val 4⟩ : ℍ) = q := by
      have hy1 : y.val 1 = 2 * q.re / (1 + ‖q‖ ^ 2) := by rw [hu]; rfl
      have hy2 : y.val 2 = 2 * q.imI / (1 + ‖q‖ ^ 2) := by rw [hu]; rfl
      have hy3 : y.val 3 = 2 * q.imJ / (1 + ‖q‖ ^ 2) := by rw [hu]; rfl
      have hy4 : y.val 4 = 2 * q.imK / (1 + ‖q‖ ^ 2) := by rw [hu]; rfl
      rw [h1y0, hy1, hy2, hy3, hy4]
      ext <;>
        simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
          Quaternion.imK_smul, smul_eq_mul] <;>
        field_simp [hpos.ne']
    rw [hcoord, hmk]
  · rw [eq_affineParam_one_zero_of_notMem_affineOpen_zero hp]
    obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
    rw [hmk, hopfToSphere4_mk]
    have hx0 : (quaternionicHopfMap quatSouthUnit).val 0 = -1 := by rw [hu]; rfl
    rw [hopfFromSphere4_of_eq_neg_one hx0, hmk]

private lemma hopfSphere4Equiv_right_inv (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    hopfToSphere4 (hopfFromSphere4 x) = x := by
  have hxnorm : (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 + (x.val 3) ^ 2 + (x.val 4) ^ 2 =
    1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 ↦ ℝ) x.val).symm
    rw [Fin.sum_univ_five, mem_sphere_zero_iff_norm.1 x.property, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h
  by_cases hx0 : x.val 0 = -1
  · rw [hopfFromSphere4_of_eq_neg_one hx0]
    obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
    rw [hmk, hopfToSphere4_mk]; apply Subtype.ext; rw [hu]; ext i; fin_cases i
    · exact hx0.symm
    · exact (by nlinarith : x.val 1 = 0).symm
    · exact (by nlinarith : x.val 2 = 0).symm
    · exact (by nlinarith : x.val 3 = 0).symm
    · exact (by nlinarith : x.val 4 = 0).symm
  · rw [hopfFromSphere4_of_ne_neg_one hx0]
    have h1x0_pos : 0 < 1 + x.val 0 := lt_of_le_of_ne (by nlinarith) (fun h ↦ hx0 (by linarith))
    set q : ℍ := (1 + x.val 0)⁻¹ • ⟨x.val 1, x.val 2, x.val 3, x.val 4⟩
    obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart q
    rw [hmk, hopfToSphere4_mk]
    have hq_sq : ‖q‖ ^ 2 = (1 - x.val 0) / (1 + x.val 0) := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp only [q, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, smul_eq_mul]
      field_simp [h1x0_pos.ne']; linarith
    have hden : 1 + ‖q‖ ^ 2 = 2 / (1 + x.val 0) := by rw [hq_sq]; field_simp [h1x0_pos.ne']; ring
    apply Subtype.ext; rw [hu]; ext i; fin_cases i
    · change (1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2) = x.val 0; rw [hq_sq]; field_simp [h1x0_pos.ne']; ring
    · change 2 * q.re / (1 + ‖q‖ ^ 2) = x.val 1
      simp only [q, Quaternion.re_smul, smul_eq_mul, hden]; field_simp [h1x0_pos.ne']
    · change 2 * q.imI / (1 + ‖q‖ ^ 2) = x.val 2
      simp only [q, Quaternion.imI_smul, smul_eq_mul, hden]; field_simp [h1x0_pos.ne']
    · change 2 * q.imJ / (1 + ‖q‖ ^ 2) = x.val 3
      simp only [q, Quaternion.imJ_smul, smul_eq_mul, hden]; field_simp [h1x0_pos.ne']
    · change 2 * q.imK / (1 + ‖q‖ ^ 2) = x.val 4
      simp only [q, Quaternion.imK_smul, smul_eq_mul, hden]; field_simp [h1x0_pos.ne']

/-- Explicit homeomorphism $\mathbb{HP}^1 \simeq_t S^4$ obtained by descending
`quaternionicHopfMap` along the quaternionic Hopf projection `mk 1`, with explicit stereographic
inverse away from $(-1, 0, 0, 0, 0)$. -/
def hopfHomeomorphSphere4 :
    QuaternionicProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  have hcont : Continuous hopfToSphere4 :=
    continuous_iff_continuousAt.2 fun p ↦ by
      obtain ⟨v, rfl⟩ := mk_surjective 1 p
      exact continuousAt_lift 1 quaternionicHopfMap_op_smul
        quaternionicHopfMap.continuous.continuousAt
  hcont.homeoOfEquivCompactToT2 (f :=
    { toFun := hopfToSphere4
      invFun := hopfFromSphere4
      left_inv := hopfSphere4Equiv_left_inv
      right_inv := hopfSphere4Equiv_right_inv })

/-- Definitional quotient-lift formula for `QuaternionicProjectiveSpace.hopfHomeomorphSphere4`. -/
theorem hopfHomeomorphSphere4_def (p : QuaternionicProjectiveSpace 1) :
    hopfHomeomorphSphere4 p =
      QuaternionicProjectiveSpace.lift 1 quaternionicHopfMap quaternionicHopfMap_op_smul p := by rfl

/-- Evaluating `hopfHomeomorphSphere4` on a projective class `mk 1 v` yields
`quaternionicHopfMap v`. -/
@[simp, grind =]
theorem hopfHomeomorphSphere4_mk (v : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1) :
    hopfHomeomorphSphere4 (mk 1 v) = quaternionicHopfMap v :=
  hopfToSphere4_mk v

/-- Projecting `quaternionicHopfSection x` to `ℍP¹` yields `hopfHomeomorphSphere4.symm x`. -/
@[simp, grind =]
theorem mk_quaternionicHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    mk 1 (quaternionicHopfSection x) = hopfHomeomorphSphere4.symm x := by rfl

/-- At the south pole $(-1, 0, 0, 0, 0)$, `hopfHomeomorphSphere4.symm` evaluates to $[0 : 1]$. -/
theorem hopfHomeomorphSphere4_symm_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 = -1) : hopfHomeomorphSphere4.symm x = affineParam 1 0 :=
  hopfFromSphere4_of_eq_neg_one hx

/-- Away from $(-1, 0, 0, 0, 0)$, `hopfHomeomorphSphere4.symm` sends
$(x_0, x_1, x_2, x_3, x_4)$ to
$[1 : (1 + x_0)^{-1}(x_1 + x_2 \mathbf{i} + x_3 \mathbf{j} + x_4 \mathbf{k})]$. -/
theorem hopfHomeomorphSphere4_symm_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x.val 0 ≠ -1) :
    hopfHomeomorphSphere4.symm x =
      affineParam 0 (fun _ ↦ (1 + x.val 0)⁻¹ • (⟨x.val 1, x.val 2, x.val 3, x.val 4⟩ : ℍ)) :=
  hopfFromSphere4_of_ne_neg_one hx

/-- Explicit inverse-stereographic coordinates of `hopfHomeomorphSphere4 (affineParam 0 q)`. -/
theorem hopfHomeomorphSphere4_affineParam_zero_coe (q : Fin 1 → ℍ) :
    (hopfHomeomorphSphere4 (affineParam 0 q) : EuclideanSpace ℝ (Fin 5)) =
      !₂[(1 - ‖q 0‖ ^ 2) / (1 + ‖q 0‖ ^ 2), 2 * (q 0).re / (1 + ‖q 0‖ ^ 2),
        2 * (q 0).imI / (1 + ‖q 0‖ ^ 2), 2 * (q 0).imJ / (1 + ‖q 0‖ ^ 2),
        2 * (q 0).imK / (1 + ‖q 0‖ ^ 2)] := by
  have hq : q = fun _ ↦ q 0 := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
  obtain ⟨hmk, hu⟩ := affineParam_zero_eq_mk_chart (q 0)
  rw [hq, hmk, hopfHomeomorphSphere4_mk, hu]

/-- `hopfHomeomorphSphere4` sends the point at infinity `[0 : 1]` to `(-1, 0, 0, 0, 0)`. -/
@[simp, grind =]
theorem hopfHomeomorphSphere4_affineParam_one_zero_coe :
    (hopfHomeomorphSphere4 (affineParam 1 0) : EuclideanSpace ℝ (Fin 5)) =
      !₂[-1, 0, 0, 0, 0] := by
  obtain ⟨hmk, hu⟩ := affineParam_one_zero_eq_mk_south
  rw [hmk, hopfHomeomorphSphere4_mk, hu]

end QuaternionicProjectiveSpace

/-- `TauCeti.quaternionicHopfSection` is a right inverse to `TauCeti.quaternionicHopfMap`. -/
@[simp, grind =]
theorem quaternionicHopfMap_quaternionicHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    quaternionicHopfMap (quaternionicHopfSection x) = x := by
  rw [← QuaternionicProjectiveSpace.hopfHomeomorphSphere4_mk,
    QuaternionicProjectiveSpace.mk_quaternionicHopfSection, Homeomorph.apply_symm_apply]

end TauCeti

end
