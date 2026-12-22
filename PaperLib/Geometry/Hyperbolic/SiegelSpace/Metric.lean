module

public import PaperLib.Geometry.Hyperbolic.SiegelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Reversed Hermitian Cauchy–Schwarz Inequality and Complex Hyperbolic Metric on Siegel Space

This module proves the reversed Hermitian Cauchy–Schwarz inequality for
`ComplexHyperbolic.siegelForm` on the open Siegel domain, defines Siegel complex hyperbolic space
`ComplexHyperbolic.SiegelSpace`, constructs its intrinsic complex hyperbolic metric
(`ComplexHyperbolic.SiegelSpace.instMetricSpace`), and shows that the Siegel Heisenberg group acts
by complex hyperbolic isometries (`ComplexHyperbolic.SiegelSpace.instIsIsometricSMul`).

## Main declarations

- `ComplexHyperbolic.horosphereHeight_mul_le_norm_siegelForm_sq`,
  `ComplexHyperbolic.horosphereHeight_mul_eq_norm_siegelForm_sq_iff`
- `ComplexHyperbolic.SiegelSpace`, `ComplexHyperbolic.SiegelSpace.origin`,
  `ComplexHyperbolic.SiegelSpace.height`, `ComplexHyperbolic.SiegelSpace.height_pos`,
  `ComplexHyperbolic.SiegelSpace.instNontrivial`
- `ComplexHyperbolic.SiegelSpace.instDist`, `ComplexHyperbolic.SiegelSpace.cosh_dist`,
  `ComplexHyperbolic.SiegelSpace.instMetricSpace`, `ComplexHyperbolic.SiegelSpace.instMulAction`,
  `ComplexHyperbolic.SiegelSpace.instIsIsometricSMul`

## References

* Waldemar Barrera, Rene Garcia, Juan Pablo Navarrete, *Smooth Knot Limit Sets of the Complex
  Hyperbolic Plane*, arXiv:2203.10572 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace ComplexHyperbolic

private lemma ofReal_sq_im (r : ℝ) : ((r : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

section ReversedCauchySchwarz

private lemma cayleyFirst_origin {E : Type*} [Zero E] :
    cayleyFirst ((1 / 2 : ℂ), (0 : E)) = 0 := by simp [cayleyFirst_def]

private lemma horosphereHeight_origin_pair {E : Type*} [SeminormedAddCommGroup E] :
    horosphereHeight ((1 / 2 : ℂ), (0 : E)) = 1 := by norm_num [horosphereHeight_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma cayleyHoriz_origin : cayleyHoriz ((1 / 2 : ℂ), (0 : E)) = 0 := by
  simp [cayleyHoriz_def]

private noncomputable def pureScale (s : ℝ) (p : ℂ × E) : ℂ × E :=
  ((s : ℂ)⁻¹ * p.1, (Real.sqrt s : ℂ)⁻¹ • p.2)

private lemma horosphereHeight_pureScale {s : ℝ} (hs : 0 < s) (p : ℂ × E) :
    horosphereHeight (pureScale s p) = s⁻¹ * horosphereHeight p := by
  rw [pureScale, horosphereHeight_mk, ← Complex.ofReal_inv, Complex.re_ofReal_mul, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow, inv_pow,
    Real.sq_sqrt hs.le, horosphereHeight_def]; ring

private lemma siegelForm_siegelLift_pureScale {s : ℝ} (hs : 0 < s) (p r : ℂ × E) :
    siegelForm (siegelLift (pureScale s p)) (siegelLift (pureScale s r)) =
      (s : ℂ)⁻¹ * siegelForm (siegelLift p) (siegelLift r) := by
  rw [siegelForm_siegelLift, siegelForm_siegelLift, pureScale, pureScale]
  simp only [inner_smul_left, inner_smul_right, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal]
  rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]; ring

private lemma pureScale_eq_origin_iff {s : ℝ} (hs : 0 < s) {p : ℂ × E} :
    pureScale s p = ((1 / 2 : ℂ), (0 : E)) ↔ p = (((s / 2 : ℝ) : ℂ), 0) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsqC : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  refine ⟨fun h ↦ Prod.ext ?_ ((smul_eq_zero.mp (congrArg Prod.snd h)).resolve_left
    (inv_ne_zero hsqC)), fun h ↦ ?_⟩
  · have h1 : (s : ℂ)⁻¹ * p.1 = 1 / 2 := congrArg Prod.fst h
    calc p.1 = (s : ℂ) * ((s : ℂ)⁻¹ * p.1) := by rw [← mul_assoc, mul_inv_cancel₀ hsC, one_mul]
      _ = ((s / 2 : ℝ) : ℂ) := by rw [h1]; push_cast; ring
  · rw [h, pureScale]; exact Prod.ext (by push_cast; field_simp [hsC]) (smul_zero _)

private noncomputable def affineNormToOrigin (q p : ℂ × E) : ℂ × E :=
  pureScale (horosphereHeight q)
    ((⟨-q.2, -q.1.im - (⟪-q.2, q.2⟫_ℂ).im⟩ : SiegelHeisenberg E) • p)

private lemma shift_q_eq (q : ℂ × E) :
    (⟨-q.2, -q.1.im - (⟪-q.2, q.2⟫_ℂ).im⟩ : SiegelHeisenberg E) • q =
      (((horosphereHeight q / 2 : ℝ) : ℂ), 0) := by
  set ζ : SiegelHeisenberg E := ⟨-q.2, -q.1.im - (⟪-q.2, q.2⟫_ℂ).im⟩
  have hsnd : (ζ • q).2 = 0 := by rw [snd_smul_ambient]; exact add_neg_cancel q.2
  have hhh := horosphereHeight_smul ζ q; rw [horosphereHeight_def, hsnd, norm_zero] at hhh
  refine Prod.ext (Complex.ext (by simp only [Complex.ofReal_re]; linarith) ?_) hsnd
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  simp only [fst_smul_ambient, ζ, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, ofReal_sq_im, hhalf_im]; linarith

private lemma affineNormToOrigin_self {q : ℂ × E} (hq : q ∈ siegelDomain E) :
    affineNormToOrigin q q = ((1 / 2 : ℂ), (0 : E)) :=
  (pureScale_eq_origin_iff (mem_siegelDomain_iff_horosphereHeight_pos.mp hq)).mpr (shift_q_eq q)

private lemma horosphereHeight_affineNormToOrigin {q : ℂ × E} (hq : q ∈ siegelDomain E)
    (p : ℂ × E) :
    horosphereHeight (affineNormToOrigin q p) = (horosphereHeight q)⁻¹ * horosphereHeight p := by
  rw [affineNormToOrigin,
    horosphereHeight_pureScale (mem_siegelDomain_iff_horosphereHeight_pos.mp hq),
    horosphereHeight_smul]

private lemma affineNormToOrigin_mem_siegelDomain {q p : ℂ × E}
    (hq : q ∈ siegelDomain E) (hp : p ∈ siegelDomain E) :
    affineNormToOrigin q p ∈ siegelDomain E := by
  rw [mem_siegelDomain_iff_horosphereHeight_pos, horosphereHeight_affineNormToOrigin hq]
  exact mul_pos (inv_pos.mpr (mem_siegelDomain_iff_horosphereHeight_pos.mp hq))
    (mem_siegelDomain_iff_horosphereHeight_pos.mp hp)

private lemma siegelForm_siegelLift_affineNormToOrigin {q : ℂ × E} (hq : q ∈ siegelDomain E)
    (p r : ℂ × E) :
    siegelForm (siegelLift (affineNormToOrigin q p)) (siegelLift (affineNormToOrigin q r)) =
      (horosphereHeight q : ℂ)⁻¹ * siegelForm (siegelLift p) (siegelLift r) := by
  rw [affineNormToOrigin, affineNormToOrigin,
    siegelForm_siegelLift_pureScale (mem_siegelDomain_iff_horosphereHeight_pos.mp hq),
    siegelForm_siegelLift_smul]

private lemma norm_siegelForm_origin_right {p : ℂ × E} (hp : p ∈ siegelDomain E) :
    ‖siegelForm (siegelLift p) (siegelLift ((1 / 2 : ℂ), (0 : E)))‖ = ‖p.1 + 1 / 2‖ := by
  have h := neg_siegelForm_siegelLift_eq_cayley hp origin_mem_siegelDomain
  rw [cayleyFirst_origin (E := E), cayleyHoriz_origin (E := E)] at h
  simp only [mul_zero, sub_zero, inner_zero_right, mul_one] at h
  rw [show ((1 / 2 : ℂ) + 1 / 2) = 1 by norm_num, mul_one] at h
  rw [← norm_neg, h, show star p.1 + 1 / 2 = star (p.1 + 1 / 2) by simp, norm_star]

private lemma reversed_cauchy_schwarz_origin_right {p : ℂ × E} (hp : p ∈ siegelDomain E) :
    horosphereHeight p ≤ ‖siegelForm (siegelLift p) (siegelLift ((1 / 2 : ℂ), (0 : E)))‖ ^ 2 := by
  rw [norm_siegelForm_origin_right hp, ← div_le_one (sq_pos_of_pos
    (norm_pos_iff.mpr (fst_add_half_ne_zero_of_mem_siegelDomain hp))), ← one_sub_norm_cayley_sq hp]
  linarith [sq_nonneg ‖cayleyFirst p‖, sq_nonneg ‖cayleyHoriz p‖]

private lemma reversed_cauchy_schwarz_origin_eq_iff {p : ℂ × E} (hp : p ∈ siegelDomain E) :
    horosphereHeight p = ‖siegelForm (siegelLift p) (siegelLift ((1 / 2 : ℂ), (0 : E)))‖ ^ 2 ↔
      p = ((1 / 2 : ℂ), (0 : E)) := by
  have hp0 := fst_add_half_ne_zero_of_mem_siegelDomain hp
  rw [norm_siegelForm_origin_right hp]; refine ⟨fun heq ↦ ?_, ?_⟩
  · have hdiv : 1 - ‖cayleyFirst p‖ ^ 2 - ‖cayleyHoriz p‖ ^ 2 = 1 := by
      rw [one_sub_norm_cayley_sq hp, heq, div_self (sq_pos_of_pos (norm_pos_iff.mpr hp0)).ne']
    have hu0 : cayleyFirst p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖cayleyFirst p‖, sq_nonneg ‖cayleyHoriz p‖]))
    have huh : cayleyHoriz p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖cayleyFirst p‖, sq_nonneg ‖cayleyHoriz p‖]))
    rw [cayleyFirst_def, div_eq_zero_iff] at hu0; rw [cayleyHoriz_def, smul_eq_zero] at huh
    exact Prod.ext (sub_eq_zero.mp (hu0.resolve_right hp0)) (huh.resolve_left (inv_ne_zero hp0))
  · rintro rfl; rw [horosphereHeight_origin_pair]; norm_num

/-- Reversed Hermitian Cauchy–Schwarz inequality $h(p)\,h(q) \le |\Phi(\iota(p), \iota(q))|^2$. -/
theorem horosphereHeight_mul_le_norm_siegelForm_sq {p q : ℂ × E}
    (hp : p ∈ siegelDomain E) (hq : q ∈ siegelDomain E) :
    horosphereHeight p * horosphereHeight q ≤ ‖siegelForm (siegelLift p) (siegelLift q)‖ ^ 2 := by
  have hs : 0 < horosphereHeight q := mem_siegelDomain_iff_horosphereHeight_pos.mp hq
  have hs2 : 0 < horosphereHeight q ^ 2 := sq_pos_of_pos hs
  have hbase := reversed_cauchy_schwarz_origin_right (affineNormToOrigin_mem_siegelDomain hq hp)
  rw [← affineNormToOrigin_self hq, siegelForm_siegelLift_affineNormToOrigin hq,
    horosphereHeight_affineNormToOrigin hq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hs.le, mul_pow, inv_pow] at hbase
  exact (by field_simp [hs.ne'] : horosphereHeight p * horosphereHeight q =
    horosphereHeight q ^ 2 * ((horosphereHeight q)⁻¹ * horosphereHeight p)).trans_le
    ((mul_le_mul_of_nonneg_left hbase hs2.le).trans_eq (mul_inv_cancel_left₀ hs2.ne' _))

/-- Equality in the reversed Hermitian Cauchy–Schwarz inequality holds iff $p = q$. -/
theorem horosphereHeight_mul_eq_norm_siegelForm_sq_iff {p q : ℂ × E}
    (hp : p ∈ siegelDomain E) (hq : q ∈ siegelDomain E) :
    horosphereHeight p * horosphereHeight q =
      ‖siegelForm (siegelLift p) (siegelLift q)‖ ^ 2 ↔ p = q := by
  have hs : 0 < horosphereHeight q := mem_siegelDomain_iff_horosphereHeight_pos.mp hq
  have hs2 : 0 < horosphereHeight q ^ 2 := sq_pos_of_pos hs
  have horg : affineNormToOrigin q p = ((1 / 2 : ℂ), (0 : E)) ↔ p = q := by
    rw [affineNormToOrigin, pureScale_eq_origin_iff hs, ← shift_q_eq q]
    exact (MulAction.injective _).eq_iff
  rw [← horg, ← reversed_cauchy_schwarz_origin_eq_iff (affineNormToOrigin_mem_siegelDomain hq hp),
    ← affineNormToOrigin_self hq, siegelForm_siegelLift_affineNormToOrigin hq,
    horosphereHeight_affineNormToOrigin hq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hs.le, mul_pow, inv_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show (horosphereHeight q)⁻¹ * horosphereHeight p =
      (horosphereHeight q ^ 2)⁻¹ * (horosphereHeight p * horosphereHeight q) by
        field_simp [hs.ne'], h]
  · rw [show horosphereHeight p * horosphereHeight q =
      horosphereHeight q ^ 2 * ((horosphereHeight q)⁻¹ * horosphereHeight p) by
        field_simp [hs.ne'], h, mul_inv_cancel_left₀ hs2.ne']

end ReversedCauchySchwarz

/-- Siegel complex hyperbolic space $\mathcal{S}(E)$ on the open Siegel domain. -/
structure SiegelSpace (E : Type*) [SeminormedAddCommGroup E] where
  /-- Construct a point of `SiegelSpace E` from a subtype element of `siegelDomain E`. -/
  ofDomain ::
  /-- Underlying point in `↥(siegelDomain E)`. -/
  toDomain : ↥(siegelDomain E)

namespace SiegelSpace

section Basic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extensionality for `SiegelSpace E` via equality of underlying points. -/
@[ext] theorem ext {p q : SiegelSpace E} (h : p.toDomain.val = q.toDomain.val) : p = q := by
  cases p; cases q; congr 1; exact Subtype.ext h

/-- Canonical basepoint $o = (1/2, 0) \in \mathcal{S}(E)$ of horospherical height $1$. -/
noncomputable def origin : SiegelSpace E := ofDomain ⟨((1 / 2 : ℂ), 0), origin_mem_siegelDomain⟩

theorem origin_def :
    (origin : SiegelSpace E) = ofDomain ⟨((1 / 2 : ℂ), 0), origin_mem_siegelDomain⟩ := (rfl)

@[simp, grind =] theorem toDomain_val_origin :
    (origin : SiegelSpace E).toDomain.val = ((1 / 2 : ℂ), 0) := (rfl)

/-- Horospherical height $h(p) = 2\,\mathrm{Re}(p_1) - \|p_2\|^2$ of $p \in \mathcal{S}(E)$. -/
noncomputable def height (p : SiegelSpace E) : ℝ := horosphereHeight p.toDomain.val

theorem height_def (p : SiegelSpace E) : p.height = horosphereHeight p.toDomain.val := (rfl)

@[simp, grind =] theorem height_ofDomain (p : ↥(siegelDomain E)) :
    (ofDomain p).height = horosphereHeight p.val := (rfl)

/-- Every point of `SiegelSpace E` has strictly positive horospherical height. -/
theorem height_pos (p : SiegelSpace E) : 0 < p.height :=
  mem_siegelDomain_iff_horosphereHeight_pos.mp p.toDomain.property

@[simp, grind =] theorem height_origin : (origin : SiegelSpace E).height = 1 :=
  horosphereHeight_origin_pair

/-- `SiegelSpace E` is nontrivial, witnessed by $(1/2, 0)$ and $(1, 0)$. -/
instance instNontrivial : Nontrivial (SiegelSpace E) := by
  refine ⟨origin, ofDomain ⟨((1 : ℂ), 0), by simp [mem_siegelDomain_iff]⟩, fun h ↦ ?_⟩
  have h1 : (1 / 2 : ℂ) = 1 := congrArg (fun x : SiegelSpace E ↦ x.toDomain.val.1) h
  norm_num at h1

end Basic

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Intrinsic complex hyperbolic distance on `SiegelSpace E`. -/
noncomputable instance instDist : Dist (SiegelSpace E) :=
  ⟨fun p q ↦ Real.arcosh (‖siegelForm (siegelLift p.toDomain.val) (siegelLift q.toDomain.val)‖ /
    Real.sqrt (p.height * q.height))⟩

theorem dist_def (p q : SiegelSpace E) :
    dist p q = Real.arcosh (‖siegelForm (siegelLift p.toDomain.val) (siegelLift q.toDomain.val)‖ /
      Real.sqrt (p.height * q.height)) := (rfl)

private lemma one_le_distRatio (p q : SiegelSpace E) :
    1 ≤ ‖siegelForm (siegelLift p.toDomain.val) (siegelLift q.toDomain.val)‖ /
      Real.sqrt (p.height * q.height) := by
  rw [one_le_div (Real.sqrt_pos.mpr (mul_pos p.height_pos q.height_pos))]
  exact (Real.sqrt_le_sqrt
    (horosphereHeight_mul_le_norm_siegelForm_sq p.toDomain.property q.toDomain.property)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

/-- Hyperbolic cosine formula $\cosh d(p, q) = |\Phi(\iota(p), \iota(q))| / \sqrt{h(p)\,h(q)}$. -/
theorem cosh_dist (p q : SiegelSpace E) :
    Real.cosh (dist p q) = ‖siegelForm (siegelLift p.toDomain.val) (siegelLift q.toDomain.val)‖ /
      Real.sqrt (p.height * q.height) := Real.cosh_arcosh (one_le_distRatio p q)

private noncomputable def cayleyRadius (p : ℂ × E) : ℝ :=
  Real.sqrt (‖cayleyFirst p‖ ^ 2 + ‖cayleyHoriz p‖ ^ 2)

private lemma cayleyRadius_nonneg (p : ℂ × E) : 0 ≤ cayleyRadius p := Real.sqrt_nonneg _

private lemma sq_cayleyRadius (p : ℂ × E) :
    cayleyRadius p ^ 2 = ‖cayleyFirst p‖ ^ 2 + ‖cayleyHoriz p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma sinh_dist_origin (q : SiegelSpace E) :
    Real.sinh (dist q origin) =
      ‖q.toDomain.val.1 + 1 / 2‖ / Real.sqrt q.height * cayleyRadius q.toDomain.val := by
  have hq := q.toDomain.property; set A := ‖q.toDomain.val.1 + 1 / 2‖
  have hA2 : A ^ 2 ≠ 0 := (sq_pos_of_pos
    (norm_pos_iff.mpr (fst_add_half_ne_zero_of_mem_siegelDomain hq))).ne'
  have hsq_q := q.height_pos; have hid := one_sub_norm_cayley_sq hq; rw [← height_def] at hid
  rw [dist_def, Real.sinh_arcosh (one_le_distRatio q origin), toDomain_val_origin,
    norm_siegelForm_origin_right hq, height_origin, mul_one,
    show (A / Real.sqrt q.height) ^ 2 - 1 =
      (A / Real.sqrt q.height * cayleyRadius q.toDomain.val) ^ 2 by
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hsq_q.le, sq_cayleyRadius]
      have h1 : A ^ 2 * (1 - ‖cayleyFirst q.toDomain.val‖ ^ 2 - ‖cayleyHoriz q.toDomain.val‖ ^ 2) =
          q.height := by rw [hid, mul_div_cancel₀ _ hA2]
      field_simp [hsq_q.ne']; linarith [h1],
    Real.sqrt_sq (mul_nonneg (by positivity) (cayleyRadius_nonneg _))]

private noncomputable def normPt (q p : SiegelSpace E) : SiegelSpace E :=
  ofDomain ⟨affineNormToOrigin q.toDomain.val p.toDomain.val,
    affineNormToOrigin_mem_siegelDomain q.toDomain.property p.toDomain.property⟩

private lemma dist_normPt (q p r : SiegelSpace E) :
    dist (normPt q p) (normPt q r) = dist p r := by
  have hs : 0 < horosphereHeight q.toDomain.val := q.height_pos
  rw [dist_def, dist_def]; congr 1
  change ‖siegelForm (siegelLift (affineNormToOrigin q.toDomain.val p.toDomain.val))
      (siegelLift (affineNormToOrigin q.toDomain.val r.toDomain.val))‖ /
      Real.sqrt (horosphereHeight (affineNormToOrigin q.toDomain.val p.toDomain.val) *
        horosphereHeight (affineNormToOrigin q.toDomain.val r.toDomain.val)) = _
  rw [siegelForm_siegelLift_affineNormToOrigin q.toDomain.property, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hs.le,
    horosphereHeight_affineNormToOrigin q.toDomain.property,
    horosphereHeight_affineNormToOrigin q.toDomain.property,
    show (horosphereHeight q.toDomain.val)⁻¹ * horosphereHeight p.toDomain.val *
        ((horosphereHeight q.toDomain.val)⁻¹ * horosphereHeight r.toDomain.val) =
      ((horosphereHeight q.toDomain.val)⁻¹) ^ 2 * (p.height * r.height) by
      rw [height_def, height_def]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le),
    mul_div_mul_left _ _ (inv_ne_zero hs.ne')]

private lemma cosh_dist_le_cosh_add (p q r : SiegelSpace E) :
    Real.cosh (dist p r) ≤ Real.cosh (dist p q + dist q r) := by
  have hcomm_fn : ∀ a b : SiegelSpace E, dist a b = dist b a := fun a b ↦ by
    rw [dist_def, dist_def, norm_siegelForm_comm, mul_comm a.height b.height]
  have horig : ∀ x z : SiegelSpace E,
      Real.cosh (dist x z) ≤ Real.cosh (dist x origin + dist origin z) := fun x z ↦ by
    have hx := x.toDomain.property; have hz := z.toDomain.property
    set Ax := ‖x.toDomain.val.1 + 1 / 2‖; set Az := ‖z.toDomain.val.1 + 1 / 2‖
    set ρx := cayleyRadius x.toDomain.val; set ρz := cayleyRadius z.toDomain.val
    have hbound : ‖siegelForm (siegelLift x.toDomain.val) (siegelLift z.toDomain.val)‖ ≤
        Ax * Az * (1 + ρx * ρz) := by
      rw [← norm_neg, neg_siegelForm_siegelLift_eq_cayley hx hz, norm_mul, norm_mul,
        show star x.toDomain.val.1 + 1 / 2 = star (x.toDomain.val.1 + 1 / 2) by simp, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := (norm_sub_le _ _).trans (add_le_add
        (by simpa only [norm_one, norm_mul, norm_star] using
          norm_sub_le (1 : ℂ) (star (cayleyFirst x.toDomain.val) * cayleyFirst z.toDomain.val))
        (norm_inner_le_norm (cayleyHoriz x.toDomain.val) (cayleyHoriz z.toDomain.val)))
      have hcs : ‖cayleyFirst x.toDomain.val‖ * ‖cayleyFirst z.toDomain.val‖ +
          ‖cayleyHoriz x.toDomain.val‖ * ‖cayleyHoriz z.toDomain.val‖ ≤ ρx * ρz := by
        dsimp only [ρx, ρz]
        refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (cayleyRadius_nonneg _)
          (cayleyRadius_nonneg _)) ?_
        rw [mul_pow, sq_cayleyRadius, sq_cayleyRadius]
        nlinarith [sq_nonneg (‖cayleyFirst x.toDomain.val‖ * ‖cayleyHoriz z.toDomain.val‖ -
          ‖cayleyHoriz x.toDomain.val‖ * ‖cayleyFirst z.toDomain.val‖)]
      linarith
    have hden_pos := mul_pos (Real.sqrt_pos.mpr x.height_pos) (Real.sqrt_pos.mpr z.height_pos)
    rw [cosh_dist, Real.cosh_add, cosh_dist x origin, hcomm_fn origin z, cosh_dist z origin,
      sinh_dist_origin x, sinh_dist_origin z, toDomain_val_origin,
      norm_siegelForm_origin_right hx, norm_siegelForm_origin_right hz, height_origin, mul_one,
      mul_one, Real.sqrt_mul x.height_pos.le z.height]
    refine (div_le_div_of_nonneg_right hbound hden_pos.le).trans_eq ?_
    dsimp only [Ax, Az, ρx, ρz]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [← dist_normPt q p r, ← dist_normPt q p q, ← dist_normPt q q r,
    show normPt q q = origin from ext (affineNormToOrigin_self q.toDomain.property)]
  exact horig (normPt q p) (normPt q r)

/-- `SiegelSpace E` is a metric space under the complex hyperbolic distance. -/
noncomputable instance instMetricSpace : MetricSpace (SiegelSpace E) where
  toDist := instDist
  dist_self p := by
    have hp := p.height_pos
    rw [dist_def, siegelForm_self_eq_ofReal_siegelQuad, siegelQuad_siegelLift, ← height_def,
      Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.le,
      Real.sqrt_mul_self hp.le, div_self hp.ne', Real.arcosh_zero]
  dist_comm p q := by rw [dist_def, dist_def, norm_siegelForm_comm, mul_comm p.height q.height]
  dist_triangle p q r := by
    have hnn : ∀ a b : SiegelSpace E, 0 ≤ dist a b := fun a b ↦
      Real.arcosh_nonneg (one_le_distRatio a b)
    have har := (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr
      (cosh_dist_le_cosh_add p q r)
    rwa [Real.arcosh_cosh (hnn p r), Real.arcosh_cosh (add_nonneg (hnn p q) (hnn q r))] at har
  eq_of_dist_eq_zero {p q} h := by
    have hprod := mul_pos p.height_pos q.height_pos
    have hcosh := congrArg Real.cosh h
    rw [cosh_dist, Real.cosh_zero, div_eq_one_iff_eq (Real.sqrt_pos.mpr hprod).ne'] at hcosh
    exact ext ((horosphereHeight_mul_eq_norm_siegelForm_sq_iff p.toDomain.property
        q.toDomain.property).mp
      (by rw [← height_def, ← height_def, hcosh, Real.sq_sqrt hprod.le]))

/-- Induced horospherical translation action of `SiegelHeisenberg E` on `SiegelSpace E`. -/
noncomputable instance instMulAction : MulAction (SiegelHeisenberg E) (SiegelSpace E) where
  smul ζ p := ofDomain ⟨ζ • p.toDomain.val, (smul_mem_siegelDomain_iff ζ).mpr p.toDomain.property⟩
  one_smul p := ext (one_smul _ p.toDomain.val)
  mul_smul ζ₁ ζ₂ p := ext (mul_smul ζ₁ ζ₂ p.toDomain.val)

@[simp, grind =] theorem toDomain_val_smul (ζ : SiegelHeisenberg E) (p : SiegelSpace E) :
    (ζ • p).toDomain.val = ζ • p.toDomain.val := (rfl)

@[simp, grind =] theorem height_smul (ζ : SiegelHeisenberg E) (p : SiegelSpace E) :
    (ζ • p).height = p.height := horosphereHeight_smul ζ p.toDomain.val

/-- `SiegelHeisenberg E` acts by complex hyperbolic isometries on `SiegelSpace E`. -/
instance instIsIsometricSMul : IsIsometricSMul (SiegelHeisenberg E) (SiegelSpace E) where
  isometry_smul ζ := Isometry.of_dist_eq fun p q ↦ by
    change dist (ζ • p) (ζ • q) = dist p q
    rw [dist_def, dist_def, toDomain_val_smul, toDomain_val_smul, siegelForm_siegelLift_smul,
      height_smul, height_smul]

end Metric

end SiegelSpace

end ComplexHyperbolic
