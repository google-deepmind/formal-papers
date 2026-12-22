module

public import PaperLib.Geometry.Convex.Busemann.CentralSection

import PaperLib.Geometry.Convex.StarBody
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Busemann's Intersection Body Theorem

Formalization under standard Lean axioms of **Busemann's Intersection Body Theorem** for any
centered symmetric convex body $K$ in a finite-dimensional real inner product space $E$ (building
on `PaperLib.Geometry.Convex.Busemann.CentralSection`):

- **Busemann section norm (`Convex.busemannSectionNorm`, `Convex.busemannSeminorm`)**:
  $\|x\|_{I K} = \|x\| / V_K(x)$ (with $\|0\|_{I K} = 0$), satisfying nonnegativity, strict
  positivity off $0$, evenness, absolute homogeneity, linear-isometry equivariance, equivalence
  with the ambient Euclidean norm, **Busemann's triangle inequality**
  (`Convex.busemannSectionNorm_add_le`) in all dimensions $n \ge 0$, global Lipschitz continuity,
  convexity, and bundling as a `Seminorm ℝ E` (`Convex.busemannSeminorm`).
- **Intersection body (`Convex.intersectionBody`)**:
  $I K = \{x \in E \mid \|x\|_{I K} \le 1\}$, proved to be a centered symmetric convex body
  (`Convex.isCenteredSymmetricConvexBody_intersectionBody`) with Minkowski gauge
  `Convex.gauge_intersectionBody` equal to `busemannSectionNorm K` and linear-isometry
  equivariance `Convex.intersectionBody_image_linearIsometryEquiv`.

## Main declarations

- `Convex.busemannSectionNorm`, `Convex.busemannSectionNorm_def`,
  `Convex.busemannSectionNorm_zero`, `Convex.busemannSectionNorm_nonneg`,
  `Convex.busemannSectionNorm_pos`, `Convex.busemannSectionNorm_eq_zero_iff`,
  `Convex.busemannSectionNorm_neg`, `Convex.busemannSectionNorm_smul`,
  `Convex.busemannSectionNorm_image_linearIsometryEquiv`,
  `Convex.exists_busemannSectionNorm_equiv_norm`, `Convex.busemannSectionNorm_add_le`,
  `Convex.lipschitzWith_busemannSectionNorm`, `Convex.continuous_busemannSectionNorm`,
  `Convex.convexOn_busemannSectionNorm`, `Convex.busemannSeminorm`,
  `Convex.busemannSeminorm_apply`.
- `Convex.intersectionBody`, `Convex.intersectionBody_def`, `Convex.mem_intersectionBody_iff`,
  `Convex.isCenteredSymmetricConvexBody_intersectionBody`, `Convex.gauge_intersectionBody`,
  `Convex.intersectionBody_image_linearIsometryEquiv`.

## References

* Joseph Kalarickal, David Rotunno, Salil Singh, Tomasz Tkocz, *Convexity properties of sections
  of 1-symmetric bodies and Rademacher sums*, arXiv:2312.13922 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace Convex

/-! ### Private analytic, geometric, and Hölder helpers -/

private lemma two_point_holder_ineq {A B α β θ m : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m) :
    1 ≤ (α * A ^ (1 / m) + β * B ^ (1 / m)) ^ m *
      (α ^ 2 / (θ * A) + β ^ 2 / ((1 - θ) * B)) := by
  let U : ℝ := α * A ^ (1 / m) + β * B ^ (1 / m)
  let V : ℝ := α ^ 2 / (θ * A) + β ^ 2 / ((1 - θ) * B)
  have hU : 0 < U := add_pos (mul_pos hα (Real.rpow_pos_of_pos hA _))
    (mul_pos hβ (Real.rpow_pos_of_pos hB _))
  have hV : 0 < V := add_pos (div_pos (sq_pos_of_pos hα) (mul_pos hθ0 hA))
    (div_pos (sq_pos_of_pos hβ) (mul_pos (sub_pos.mpr hθ1) hB))
  have hUV : 0 < U ^ m * V := mul_pos (Real.rpow_pos_of_pos hU m) hV
  have hm2 : 0 < m + 2 := by linarith
  have hw_sum : m / (m + 2) + 1 / (m + 2) + 1 / (m + 2) = 1 := by
    rw [← add_div, ← add_div, add_assoc, one_add_one_eq_two, div_self hm2.ne']
  have hbranch (X u t : ℝ) (hX : 0 < X) (hu : 0 < u) (ht : 0 < t) :
      u * (U ^ m * V) ^ (-(1 / (m + 2))) ≤
        m / (m + 2) * (u * X ^ (1 / m) / U) +
          1 / (m + 2) * (u ^ 2 / (t * X) / V) + 1 / (m + 2) * t := by
    have hgm := Real.geom_mean_le_arith_mean3_weighted (div_nonneg hm.le hm2.le)
      (div_nonneg zero_le_one hm2.le) (div_nonneg zero_le_one hm2.le)
      (div_nonneg (Real.rpow_nonneg hX.le (1 / m)) hU.le)
      (div_nonneg (div_nonneg hu.le (mul_pos ht hX).le) hV.le) (div_nonneg ht.le hu.le) hw_sum
    have hid : (X ^ (1 / m) / U) ^ (m / (m + 2)) *
        (u / (t * X) / V) ^ (1 / (m + 2)) * (t / u) ^ (1 / (m + 2)) =
        (U ^ m * V) ^ (-(1 / (m + 2))) := by
      rw [Real.div_rpow (Real.rpow_nonneg hX.le _) hU.le,
        Real.div_rpow (div_nonneg hu.le (mul_pos ht hX).le) hV.le,
        Real.div_rpow hu.le (mul_pos ht hX).le, Real.div_rpow ht.le hu.le,
        Real.mul_rpow ht.le hX.le, ← Real.rpow_mul hX.le,
        show 1 / m * (m / (m + 2)) = 1 / (m + 2) by field_simp [hm.ne', hm2.ne'],
        Real.rpow_neg hUV.le, Real.mul_rpow (Real.rpow_nonneg hU.le m) hV.le,
        ← Real.rpow_mul hU.le, mul_one_div]
      field_simp [(Real.rpow_pos_of_pos hX _).ne', (Real.rpow_pos_of_pos hu _).ne',
        (Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos hU _).ne',
        (Real.rpow_pos_of_pos hV _).ne']
    refine (mul_le_mul_of_nonneg_left (hid ▸ hgm) hu.le).trans_eq ?_
    field_simp [hU.ne', hV.ne', hm2.ne', ht.ne', hX.ne', hu.ne']
  have hsum := add_le_add (hbranch A α θ hA hα hθ0) (hbranch B β (1 - θ) hB hβ (sub_pos.mpr hθ1))
  have hlhs : α * (U ^ m * V) ^ (-(1 / (m + 2))) + β * (U ^ m * V) ^ (-(1 / (m + 2))) =
      (U ^ m * V) ^ (-(1 / (m + 2))) := by rw [← add_mul, hαβ, one_mul]
  have h1 : α * A ^ (1 / m) / U + β * B ^ (1 / m) / U = 1 := by rw [← add_div, div_self hU.ne']
  have h2 : α ^ 2 / (θ * A) / V + β ^ 2 / ((1 - θ) * B) / V = 1 := by
    rw [← add_div, div_self hV.ne']
  have hrhs : (m / (m + 2) * (α * A ^ (1 / m) / U) +
      1 / (m + 2) * (α ^ 2 / (θ * A) / V) + 1 / (m + 2) * θ) +
      (m / (m + 2) * (β * B ^ (1 / m) / U) +
        1 / (m + 2) * (β ^ 2 / ((1 - θ) * B) / V) + 1 / (m + 2) * (1 - θ)) = 1 := by
    calc _ = m / (m + 2) * (α * A ^ (1 / m) / U + β * B ^ (1 / m) / U) +
          1 / (m + 2) * (α ^ 2 / (θ * A) / V + β ^ 2 / ((1 - θ) * B) / V) +
          1 / (m + 2) * (θ + (1 - θ)) := by ring
      _ = 1 := by rw [h1, h2, add_sub_cancel]; simpa only [mul_one] using hw_sum
  rw [hlhs, hrhs, Real.rpow_neg hUV.le] at hsum
  have hle1 : 1 ≤ (U ^ m * V) ^ (1 / (m + 2)) :=
    (inv_le_one_iff₀.mp hsum).resolve_left (not_le.mpr (Real.rpow_pos_of_pos hUV _))
  have hpow := Real.rpow_le_rpow zero_le_one hle1 hm2.le
  rwa [Real.one_rpow, ← Real.rpow_mul hUV.le, one_div_mul_cancel hm2.ne', Real.rpow_one] at hpow

private lemma monotone_inverse_hasDerivAt {R : ℝ} (hR : 0 < R) {f F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 R)) (hF_mono : StrictMonoOn F (Icc 0 R))
    (hF0 : F 0 = 0) (hFR : F R = 1)
    (hF_deriv : ∀ t ∈ Ioo 0 R, HasDerivAt F (f t) t) (hf_pos : ∀ t ∈ Ioo 0 R, 0 < f t) :
    let invF : ℝ → ℝ := fun u ↦ sInf {t ∈ Icc 0 R | u ≤ F t}
    (∀ u ∈ Ioo 0 1, invF u ∈ Ioo 0 R ∧ F (invF u) = u ∧ ContinuousAt invF u ∧
      HasDerivAt invF (f (invF u))⁻¹ u) ∧ StrictMonoOn invF (Ioo 0 1) := by
  intro invF
  have h_inv_mem : ∀ u ∈ Ioo 0 1, invF u ∈ Ioo 0 R ∧ F (invF u) = u := fun u hu ↦ by
    obtain ⟨t₀, ht₀, hFt₀⟩ := intermediate_value_Ioo hR.le hF_cont (by rwa [hF0, hFR])
    have hset : {t ∈ Icc 0 R | u ≤ F t} = Icc t₀ R := by
      ext t; simp only [mem_ofPred_eq]
      refine ⟨fun ⟨ht, hle⟩ ↦ ⟨?_, ht.2⟩, fun ⟨ht0, htR⟩ ↦ ⟨⟨ht₀.1.le.trans ht0, htR⟩,
        hFt₀ ▸ (hF_mono.le_iff_le (Ioo_subset_Icc_self ht₀)
          ⟨ht₀.1.le.trans ht0, htR⟩).mpr ht0⟩⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (hFt₀ ▸ hF_mono ht (Ioo_subset_Icc_self ht₀) hlt)
    exact ⟨by dsimp only [invF]; rwa [hset, csInf_Icc ht₀.2.le],
      by dsimp only [invF]; rwa [hset, csInf_Icc ht₀.2.le]⟩
  have h_inv_mono : StrictMonoOn invF (Ioo 0 1) := fun u hu v hv _ ↦ by
    have hru := h_inv_mem u hu; have hrv := h_inv_mem v hv
    by_contra hle; push Not at hle
    have hF_le := (hF_mono.le_iff_le (Ioo_subset_Icc_self hrv.1)
      (Ioo_subset_Icc_self hru.1)).mpr hle
    rw [hru.2, hrv.2] at hF_le; linarith
  have h_image : invF '' Ioo 0 1 = Ioo 0 R := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact (h_inv_mem u hu).1
    · intro ht
      have hu : F t ∈ Ioo 0 1 :=
        ⟨hF0 ▸ hF_mono (left_mem_Icc.mpr hR.le) (Ioo_subset_Icc_self ht) ht.1,
          hFR ▸ hF_mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hR.le) ht.2⟩
      exact ⟨F t, hu, hF_mono.injOn (Ioo_subset_Icc_self (h_inv_mem _ hu).1)
        (Ioo_subset_Icc_self ht) (h_inv_mem _ hu).2⟩
  refine ⟨fun u hu ↦ ?_, h_inv_mono⟩
  obtain ⟨hmem, hFeq⟩ := h_inv_mem u hu
  have hcont := h_inv_mono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hu)
    (h_image ▸ isOpen_Ioo.mem_nhds hmem)
  exact ⟨hmem, hFeq, hcont, (hF_deriv (invF u) hmem).of_local_left_inverse hcont
    (hf_pos (invF u) hmem).ne' (by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy using (h_inv_mem y hy).2)⟩

private noncomputable def rot90Fin2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

private lemma rot90Fin2_inner_self (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90Fin2 u⟫_ℝ = 0 := by
  change ⟪u, WithLp.toLp 2 ![-u 1, u 0]⟫_ℝ = 0
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma orthogonal_eq_smul_rot90Fin2 {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    b = ⟪rot90Fin2 a, b⟫_ℝ • rot90Fin2 a := by
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hab' : a 0 * b 0 + a 1 * b 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      mul_comm] using hab
  have hinner : ⟪rot90Fin2 a, b⟫_ℝ = -a 1 * b 0 + a 0 * b 1 := by
    change ⟪WithLp.toLp 2 ![-a 1, a 0], b⟫_ℝ = -a 1 * b 0 + a 0 * b 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  rw [hinner]; change b = (-a 1 * b 0 + a 0 * b 1) • WithLp.toLp 2 ![-a 1, a 0]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination -b 0 * ha_sq + a 0 * hab'
  · linear_combination -b 1 * ha_sq + a 1 * hab'

/-! ### Busemann Section Norm, Busemann's Theorem, and Intersection Body -/

section BusemannIntersectionTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Busemann intersection-body radial norm** of `K` at `x : E`, defined by
$\|x\|_{I K} = \|x\| / \mathrm{vol}_{n-1}(K \cap x^\perp)$ (evaluating to `0` at `x = 0`). -/
noncomputable def busemannSectionNorm (K : Set E) (x : E) : ℝ :=
  ‖x‖ / centralSectionVolume K x

/-- Definitional unfolding of `Convex.busemannSectionNorm`. -/
theorem busemannSectionNorm_def (K : Set E) (x : E) :
    busemannSectionNorm K x = ‖x‖ / centralSectionVolume K x := rfl

/-- `busemannSectionNorm` vanishes at `0`. -/
@[simp, grind =]
theorem busemannSectionNorm_zero (K : Set E) : busemannSectionNorm K 0 = 0 := by
  simp [busemannSectionNorm_def]

/-- `busemannSectionNorm` is everywhere nonnegative. -/
theorem busemannSectionNorm_nonneg (K : Set E) (x : E) : 0 ≤ busemannSectionNorm K x :=
  div_nonneg (norm_nonneg x) (centralSectionVolume_nonneg K x)

/-- For a centered symmetric convex body `K`, `busemannSectionNorm K x > 0` for all `x ≠ 0`. -/
theorem busemannSectionNorm_pos {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    {x : E} (hx : x ≠ 0) : 0 < busemannSectionNorm K x :=
  div_pos (norm_pos_iff.mpr hx) (centralSectionVolume_pos hK x)

/-- For a centered symmetric convex body `K`, `busemannSectionNorm K x = 0` iff `x = 0`. -/
theorem busemannSectionNorm_eq_zero_iff {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    {x : E} : busemannSectionNorm K x = 0 ↔ x = 0 := by
  rw [busemannSectionNorm_def, div_eq_zero_iff, norm_eq_zero,
    or_iff_left (centralSectionVolume_pos hK x).ne']

/-- `busemannSectionNorm` is invariant under negation. -/
@[simp, grind =]
theorem busemannSectionNorm_neg (K : Set E) (x : E) :
    busemannSectionNorm K (-x) = busemannSectionNorm K x := by
  simp [busemannSectionNorm_def]

/-- `busemannSectionNorm` is absolutely homogeneous of degree `1`. -/
@[simp, grind =]
theorem busemannSectionNorm_smul (K : Set E) (c : ℝ) (x : E) :
    busemannSectionNorm K (c • x) = |c| * busemannSectionNorm K x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [busemannSectionNorm_def, busemannSectionNorm_def, norm_smul, Real.norm_eq_abs,
      centralSectionVolume_smul K hc x, mul_div_assoc]

/-- Linear isometric equivalences preserve `busemannSectionNorm`. -/
@[simp, grind =]
theorem busemannSectionNorm_image_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (Φ : E ≃ₗᵢ[ℝ] F) (K : Set E) (x : E) :
    busemannSectionNorm (Φ '' K) (Φ x) = busemannSectionNorm K x := by
  rw [busemannSectionNorm_def, busemannSectionNorm_def, Φ.norm_map,
    centralSectionVolume_image_linearIsometryEquiv]

/-- For a centered symmetric convex body `K`, `busemannSectionNorm K` is equivalent to the
ambient Euclidean norm `‖·‖`. -/
theorem exists_busemannSectionNorm_equiv_norm {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : E, c * ‖x‖ ≤ busemannSectionNorm K x ∧ busemannSectionNorm K x ≤ C * ‖x‖ := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbounds⟩ := centralSectionVolume_bounds hK
  refine ⟨C₀⁻¹, c₀⁻¹, inv_pos.mpr hC₀, inv_pos.mpr hc₀, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨hl, hu⟩ := hbounds x hx
    rw [busemannSectionNorm_def, div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_right ((inv_le_inv₀ hC₀ (centralSectionVolume_pos hK x)).mpr hu)
        (norm_nonneg x),
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ (centralSectionVolume_pos hK x) hc₀).mpr hl)
        (norm_nonneg x)⟩

private noncomputable def planeSliceIso (P : Submodule ℝ E) (bP : OrthonormalBasis (Fin 2) ℝ P)
    (v : P) (hv : v ≠ 0) : WithLp 2 (ℝ × Pᗮ) ≃ₗᵢ[ℝ] (ℝ ∙ (v : E))ᗮ :=
  let J : P ≃ₗᵢ[ℝ] P := bP.repr.trans (rot90Fin2.trans bP.repr.symm)
  let u : P := ‖v‖⁻¹ • v; let w : P := J u
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hw_norm : ‖w‖ = 1 := by change ‖J u‖ = 1; rw [J.norm_map, hu_norm]
  have huw : ⟪u, w⟫_ℝ = 0 := by
    change ⟪u, bP.repr.symm (rot90Fin2 (bP.repr u))⟫_ℝ = 0
    rw [← bP.repr.inner_map_map u, bP.repr.apply_symm_apply]; exact rot90Fin2_inner_self _
  have hvw : ⟪(v : E), (w : E)⟫_ℝ = 0 := by
    have hv_eq : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
    change ⟪v, w⟫_ℝ = 0; rw [hv_eq, inner_smul_left, huw, mul_zero]
  { toLinearEquiv :=
      { toFun := fun p ↦ ⟨(WithLp.ofLp p).1 • (w : E) + ((WithLp.ofLp p).2 : E), by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
            inner_smul_right, hvw, mul_zero, zero_add]
          exact Submodule.inner_right_of_mem_orthogonal v.property (WithLp.ofLp p).2.property⟩
        invFun := fun y ↦ WithLp.toLp 2 (⟪(w : E), (y : E)⟫_ℝ, Pᗮ.orthogonalProjectionOnto (y : E))
        left_inv := fun p ↦ by
          rcases p with ⟨r, z⟩; apply (WithLp.equiv 2 (ℝ × Pᗮ)).injective; ext
          · change ⟪(w : E), r • (w : E) + (z : E)⟫_ℝ = r
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
              show ‖(w : E)‖ = 1 from hw_norm, one_pow, mul_one,
              Submodule.inner_right_of_mem_orthogonal w.property z.property, add_zero]
          · simp only [WithLp.equiv_apply, map_add, map_smul,
              P.orthogonalProjectionOnto_orthogonal_apply_eq_zero w.property, smul_zero, zero_add,
              Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        right_inv := fun y ↦ by
          apply Subtype.ext; let p : P := P.orthogonalProjectionOnto (y : E)
          have hup : ⟪u, p⟫_ℝ = 0 := by
            change ⟪(u : E), P.starProjection (y : E)⟫_ℝ = 0
            rw [real_inner_comm, P.inner_starProjection_left_eq_right,
              P.starProjection_eq_self_iff.mpr u.property, real_inner_comm]
            change ⟪‖v‖⁻¹ • (v : E), (y : E)⟫_ℝ = 0
            rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
              mul_zero]
          have hwp : ⟪w, p⟫_ℝ = ⟪(w : E), (y : E)⟫_ℝ := by
            change ⟪(w : E), P.starProjection (y : E)⟫_ℝ = ⟪(w : E), (y : E)⟫_ℝ
            rw [real_inner_comm, P.inner_starProjection_left_eq_right,
              P.starProjection_eq_self_iff.mpr w.property, real_inner_comm]
          have hb := orthogonal_eq_smul_rot90Fin2
            (a := bP.repr u) (b := bP.repr p) (by simpa using hu_norm) (by simpa using hup)
          have hrepr_w : bP.repr w = rot90Fin2 (bP.repr u) := by dsimp [w, J]; simp
          rw [show ⟪rot90Fin2 (bP.repr u), bP.repr p⟫_ℝ = ⟪w, p⟫_ℝ by
              rw [← hrepr_w, bP.repr.inner_map_map], ← hrepr_w, ← map_smul] at hb
          have hcoe : ⟪(w : E), (y : E)⟫_ℝ • (w : E) = (p : E) := by
            rw [← hwp]; exact (congrArg Subtype.val (bP.repr.injective hb)).symm
          change ⟪(w : E), (y : E)⟫_ℝ • (w : E) + (Pᗮ.orthogonalProjectionOnto (y : E) : E) =
            (y : E)
          rw [hcoe]; exact P.starProjection_add_starProjection_orthogonal (y : E)
        map_add' := fun _ _ ↦ Subtype.ext (by
          simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul,
            Submodule.coe_add]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [WithLp.ofLp_smul, smul_add, smul_smul]) }
    norm_map' := fun p ↦ by
      rcases p with ⟨r, z⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖r • (w : E) + (z : E)‖ ^ 2 = ‖r‖ ^ 2 + ‖z‖ ^ 2
      rw [norm_add_sq_real, norm_smul, show ‖(w : E)‖ = 1 from hw_norm, mul_one,
        inner_smul_left, Submodule.inner_right_of_mem_orthogonal w.property z.property, mul_zero,
            mul_zero,
        add_zero, Real.norm_eq_abs, sq_abs]
      rfl }

private lemma centralSectionVolume_plane_eq {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (P : Submodule ℝ E) (bP : OrthonormalBasis (Fin 2) ℝ P) (v : P) (hv : v ≠ 0)
    (hg_fin : ∀ p : P, volume {z : Pᗮ | (p : E) + (z : E) ∈ K} ≠ ⊤) :
    let w : P := (bP.repr.trans (rot90Fin2.trans bP.repr.symm)) (‖v‖⁻¹ • v)
    let g : P → ℝ := fun p ↦ volume.real {z : Pᗮ | (p : E) + (z : E) ∈ K}
    Integrable (fun r : ℝ ↦ g (r • w)) ∧
      centralSectionVolume K (v : E) = 2 * ∫ r in Ioi (0 : ℝ), g (r • w) := by
  intro w g
  have hg_neg : ∀ p : P, g (-p) = g p := fun p ↦ by
    let negW := LinearIsometryEquiv.neg ℝ (E := Pᗮ)
    have hpre : negW.toMeasurableEquiv ⁻¹' {z : Pᗮ | (p : E) + (z : E) ∈ K} =
        {z : Pᗮ | (-p : E) + (z : E) ∈ K} := by
      ext z; simp only [mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.coe_toMeasurableEquiv]
      change (p : E) + -(z : E) ∈ K ↔ -(p : E) + (z : E) ∈ K
      rw [show -(p : E) + (z : E) = -((p : E) + -(z : E)) by abel, hK.neg_mem_iff]
    rw [show g (-p) = volume.real {z : Pᗮ | (-p : E) + (z : E) ∈ K} from rfl,
      ← hpre, measureReal_def, negW.measurePreserving.measure_preimage_equiv, ← measureReal_def]
  let Ψ₀ := planeSliceIso P bP v hv
  let Φ_v : ℝ × Pᗮ ≃ᵐ (ℝ ∙ (v : E))ᗮ :=
    (MeasurableEquiv.toLp 2 (ℝ × Pᗮ)).trans Ψ₀.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ_v volume volume :=
    Ψ₀.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Pᗮ)
  let A : Set (ℝ ∙ (v : E))ᗮ := {y : (ℝ ∙ (v : E))ᗮ | (y : E) ∈ K}
  have hA_meas : MeasurableSet A :=
    (hK.isClosed.preimage (ℝ ∙ (v : E))ᗮ.subtypeL.continuous).measurableSet
  have hpre_A : Φ_v ⁻¹' A = {rz : ℝ × Pᗮ | (rz.1 • w : E) + (rz.2 : E) ∈ K} := by ext ⟨r, z⟩; rfl
  have h_lin : volume A = ∫⁻ r : ℝ, volume {z : Pᗮ | (r • w : E) + (z : E) ∈ K} := by
    rw [← hΦ_mp.measure_preimage hA_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply (hA_meas.preimage Φ_v.measurable), hpre_A]
    congr 1 with r
  have h_meas : Measurable (fun r : ℝ ↦ volume {z : Pᗮ | (r • w : E) + (z : E) ∈ K}) := by
    convert measurable_measure_prodMk_left (ν := (volume : Measure Pᗮ))
      (hA_meas.preimage Φ_v.measurable) using 1
    ext r; rw [hpre_A]; rfl
  have h_int : Integrable (fun r : ℝ ↦ g (r • w)) :=
    integrable_toReal_of_lintegral_ne_top h_meas.aemeasurable
      (h_lin ▸ volume_centralSection_ne_top hK (v : E))
  have h_real : centralSectionVolume K (v : E) = ∫ r : ℝ, g (r • w) := by
    rw [centralSectionVolume_def, measureReal_def, h_lin]
    have h_eq := ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ measureReal_nonneg)
    have h_lin2 : ∫⁻ r : ℝ, ENNReal.ofReal (g (r • w)) =
        ∫⁻ r : ℝ, volume {z : Pᗮ | (r • w : E) + (z : E) ∈ K} :=
      lintegral_congr fun r ↦ ENNReal.ofReal_toReal (hg_fin (r • w))
    rw [h_lin2] at h_eq
    rw [← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have h_split : ∫ r : ℝ, g (r • w) = 2 * ∫ r in Ioi (0 : ℝ), g (r • w) := by
    have hadd := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) h_int
    rw [compl_Ioi] at hadd
    have hmp_neg : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
    have hneg_Iic : ∫ r in Iic (0 : ℝ), g (r • w) = ∫ r in Ioi (0 : ℝ), g (r • w) := by
      have himg : (MeasurableEquiv.neg ℝ) ⁻¹' Ici 0 = Iic (0 : ℝ) := by ext r; simp
      have hpre_int := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun r ↦ g (r • w)) (Ici 0)
      have heq_fn : (fun r : ℝ ↦ g ((MeasurableEquiv.neg ℝ r) • w)) = fun r : ℝ ↦ g (r • w) := by
        ext r; simp only [MeasurableEquiv.neg_apply, neg_smul, hg_neg]
      rw [himg, heq_fn] at hpre_int
      exact hpre_int.trans (setIntegral_congr_set Ioi_ae_eq_Ici.symm)
    rw [← hadd, hneg_Iic]; ring
  exact ⟨h_int, h_real.trans h_split⟩

private lemma projection_body_props {P : Submodule ℝ E} {K_PW : Set (P × Pᗮ)}
    (hK_PW : IsCenteredSymmetricConvexBody K_PW)
    (hg_fin : ∀ p : P, volume (Prod.mk p ⁻¹' K_PW) ≠ ⊤) :
    IsCenteredSymmetricConvexBody (Prod.fst '' K_PW) ∧
      ∀ p ∈ interior (Prod.fst '' K_PW), 0 < volume.real (Prod.mk p ⁻¹' K_PW) := by
  have hK_PW_cpt : IsCompact K_PW :=
    Metric.isCompact_of_isClosed_isBounded hK_PW.isClosed hK_PW.isBounded
  have hS_body : IsCenteredSymmetricConvexBody (Prod.fst '' K_PW) := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hK_PW.mem_nhds_zero
    have hsub : ball (0 : P) δ ⊆ Prod.fst '' K_PW := fun p hp ↦ ⟨(p, 0), hball (by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg p)]
      exact mem_ball_zero_iff.mp hp), rfl⟩
    exact ⟨hK_PW.convex.linear_image (LinearMap.fst ℝ P Pᗮ),
      (hK_PW_cpt.image continuous_fst).isClosed,
      (LipschitzWith.prod_fst.isBounded_image hK_PW.isBounded),
      interior_maximal hsub isOpen_ball (Metric.mem_ball_self hδ_pos),
      fun _ ⟨⟨p, z⟩, hpz, h⟩ ↦ ⟨(-p, -z), hK_PW.neg_mem hpz, h ▸ rfl⟩⟩
  refine ⟨hS_body, fun p hp ↦ ?_⟩
  have hfin_int : ∃ z : Pᗮ, (p, z) ∈ interior K_PW := by
    by_cases hp0 : p = 0
    · subst hp0; exact ⟨0, hK_PW.zero_mem_interior⟩
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      let t : ℝ := 1 + δ / (2 * ‖p‖)
      have ht_gt : 1 < t := lt_add_of_pos_right 1
        (div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hp0)))
      have ht_pos : 0 < t := zero_lt_one.trans ht_gt
      have htp_ball : t • p ∈ ball p δ := by
        rw [Metric.mem_ball, dist_eq_norm, show t • p - p = (δ / (2 * ‖p‖)) • p by
            dsimp [t]; rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le
            (mul_nonneg zero_le_two (norm_nonneg p)))]
        calc (δ / (2 * ‖p‖)) * ‖p‖ = δ / 2 := by field_simp [norm_ne_zero_iff.mpr hp0]
          _ < δ := half_lt_self hδ_pos
      obtain ⟨⟨q, z⟩, hqz, hqp⟩ := interior_subset (hball htp_ball)
      dsimp only at hqp; rw [hqp] at hqz
      refine ⟨t⁻¹ • z, hK_PW.mem_interior_iff_gauge_lt_one.mpr ?_⟩
      rw [show (p, t⁻¹ • z) = t⁻¹ • (t • p, z) by
          ext <;> simp [smul_smul, inv_mul_cancel₀ ht_pos.ne'],
        hK_PW.gauge_smul, abs_of_pos (inv_pos.mpr ht_pos)]
      exact (mul_le_of_le_one_right (inv_pos.mpr ht_pos).le
        (hK_PW.mem_iff_gauge_le_one.mp hqz)).trans_lt (inv_lt_one_of_one_lt₀ ht_gt)
  obtain ⟨z, hz⟩ := hfin_int
  have hopen : IsOpen (Prod.mk p ⁻¹' interior K_PW) :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  exact ENNReal.toReal_pos ((hopen.measure_pos volume ⟨z, hz⟩).trans_le
    (measure_mono fun _ hw ↦ interior_subset (s := K_PW) hw)).ne' (hg_fin p)

private lemma ray_mem_interior_body_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} (hS : IsCenteredSymmetricConvexBody S) {q : P} (hq : q ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    r • q ∈ interior S ↔ r < radialFun S q := by
  have hgq : 0 < gauge S q := hS.pos_gauge_of_ne_zero hq
  have hRq : radialFun S q = (gauge S q)⁻¹ := by
    have hset : {c : ℝ | 0 ≤ c ∧ c • q ∈ S} = Icc 0 (gauge S q)⁻¹ := by
      ext c; simp only [mem_ofPred_eq]; refine and_congr_right fun hc ↦ ?_
      rw [hS.mem_iff_gauge_le_one, hS.gauge_smul, abs_of_nonneg hc, ← le_div_iff₀ hgq, one_div]
    rw [radialFun_def, hset, csSup_Icc (inv_pos.mpr hgq).le]
  rw [hS.mem_interior_iff_gauge_lt_one, hS.gauge_smul, abs_of_nonneg hr, hRq,
    ← lt_div_iff₀ hgq, one_div]

private lemma ray_profile_calculus {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {S : Set P} (hS_body : IsCenteredSymmetricConvexBody S)
    {g : P → ℝ} (hg_nn : ∀ p, 0 ≤ g p) (hg_pos_int : ∀ p ∈ interior S, 0 < g p)
    (hg_zero : ∀ p ∉ S, g p = 0) (hg_cont : ContinuousOn g (interior S))
    {q : P} (hq : q ≠ 0) (hfq_int : Integrable (fun t : ℝ ↦ g (t • q))) :
    let R := radialFun S q
    let F : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g (t • q)
    0 < R ∧ ContinuousOn F (Icc 0 R) ∧ StrictMonoOn F (Icc 0 R) ∧
      F 0 = 0 ∧ F R = (∫ t in Ioi (0 : ℝ), g (t • q)) ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt F (g (t • q)) t ∧ 0 < g (t • q)) := by
  intro R F
  have hS_cpt : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_body.isClosed hS_body.isBounded
  have hR_pos : 0 < R := radialFun_pos_of_zero_mem_interior hS_cpt hS_body.zero_mem_interior hq
  have hfq_cont : ContinuousOn (fun t : ℝ ↦ g (t • q)) (Ioo 0 R) :=
    hg_cont.comp (continuous_id.smul continuous_const).continuousOn
      fun t ht ↦ (ray_mem_interior_body_iff hS_body hq ht.1.le).mpr ht.2
  have hF_mono : StrictMonoOn F (Icc 0 R) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [← sub_pos]; dsimp only [F]
    rw [intervalIntegral.integral_interval_sub_left (hfq_int.intervalIntegrable (a := 0) (b := r₂))
      (hfq_int.intervalIntegrable (a := 0) (b := r₁))]
    let r₁' := r₁ + (r₂ - r₁) / 3; let r₂' := r₁ + 2 * (r₂ - r₁) / 3
    have hr1_lt : r₁ < r₁' := by dsimp [r₁']; linarith
    have hr12_lt : r₁' < r₂' := by dsimp [r₁', r₂']; linarith
    have hr2_lt : r₂' < r₂ := by dsimp [r₂']; linarith
    have hsub : Icc r₁' r₂' ⊆ Ioo 0 R := fun t ht ↦
      ⟨lt_of_le_of_lt hr₁.1 (hr1_lt.trans_le ht.1), lt_of_lt_of_le (ht.2.trans_lt hr2_lt) hr₂.2⟩
    obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨r₁', left_mem_Icc.mpr hr12_lt.le⟩ (hfq_cont.mono hsub)
    have hδ_pos : 0 < g (t_min • q) :=
      hg_pos_int _ ((ray_mem_interior_body_iff hS_body hq (hsub ht_min).1.le).mpr (hsub ht_min).2)
    have h_low : 0 < ∫ t in r₁'..r₂', g (t • q) := by
      have h_mono := intervalIntegral.integral_mono_on hr12_lt.le intervalIntegrable_const
        (hfq_int.intervalIntegrable (a := r₁') (b := r₂')) fun t ht ↦ hmin ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hr12_lt) hδ_pos) h_mono
    exact lt_of_lt_of_le h_low (intervalIntegral.integral_mono_interval hr1_lt.le hr12_lt.le
      hr2_lt.le (ae_of_all _ fun t ↦ hg_nn (t • q))
      (hfq_int.intervalIntegrable (a := r₁) (b := r₂)))
  have hFR : F R = ∫ t in Ioi (0 : ℝ), g (t • q) := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hR_pos.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : t ∈ Ioc 0 R
    · simp [ht, ht.1]
    · by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · have hgt : R < t := lt_of_not_ge fun hle ↦ ht ⟨ht0.out, hle⟩
        have h0 : g (t • q) = 0 := hg_zero (t • q) fun hm ↦ hgt.not_ge <|
          (smul_mem_iff_le_radialFun hS_cpt (hS_body.convex.starConvex hS_body.zero_mem)
            hS_body.zero_mem hq ht0.out.le).mp hm
        simp [ht, ht0, h0]
      · have hnot : t ∉ Ioc 0 R := fun h ↦ ht0 h.1; simp [ht0, hnot]
  exact ⟨hR_pos, (hfq_int.continuous_primitive 0).continuousOn, hF_mono,
    intervalIntegral.integral_same, hFR, fun t ht ↦
      ⟨intervalIntegral.integral_hasDerivAt_right (hfq_int.intervalIntegrable (a := 0) (b := t))
          hfq_int.aestronglyMeasurable.stronglyMeasurableAtFilter
          (hfq_cont.continuousAt (isOpen_Ioo.mem_nhds ht)),
        hg_pos_int _ ((ray_mem_interior_body_iff hS_body hq ht.1.le).mpr ht.2)⟩⟩

private lemma busemann_ray_convex_step_zero {P : Submodule ℝ E}
    [Subsingleton Pᗮ] {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    {g : P → ℝ} (hg_eq : ∀ p : P, g p = volume.real {z : Pᗮ | (p : E) + (z : E) ∈ K})
    {a b : P} (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc_ne : θ • a + (1 - θ) • b ≠ 0)
    (hIa : ∫ r in Ioi (0 : ℝ), g (r • a) = 1) (hIb : ∫ r in Ioi (0 : ℝ), g (r • b) = 1) :
    1 ≤ ∫ r in Ioi (0 : ℝ), g (r • (θ • a + (1 - θ) • b)) := by
  classical
  let KP : Set P := Subtype.val ⁻¹' K
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hopen : IsOpen (P.subtypeL ⁻¹' interior K) := isOpen_interior.preimage P.subtypeL.continuous
  have hsub : P.subtypeL ⁻¹' interior K ⊆ KP := fun _ hy ↦ interior_subset (s := K) hy
  have hKP : IsCenteredSymmetricConvexBody KP :=
    ⟨hK.convex.linear_preimage P.subtype, hK.isClosed.preimage P.subtypeL.continuous,
      (isBounded_closedBall (x := (0 : P)) (r := R)).subset fun p hp ↦ by
        simpa [mem_closedBall_zero_iff] using hR hp,
      interior_maximal hsub hopen (by simpa using hK.zero_mem_interior), fun _ hy ↦ hK.neg_mem hy⟩
  have hKP_cpt : IsCompact KP := Metric.isCompact_of_isClosed_isBounded hKP.isClosed hKP.isBounded
  have hg_ind : ∀ p : P, g p = if p ∈ KP then 1 else 0 := fun p ↦ by
    rw [hg_eq p]; by_cases hp : p ∈ KP
    · have huniv : {z : Pᗮ | (p : E) + (z : E) ∈ K} = univ :=
        Subsingleton.eq_univ_of_nonempty ⟨0, by simpa [KP] using hp⟩
      rw [huniv, volume_real_univ_of_subsingleton]; simp [hp]
    · have hfib : {z : Pᗮ | (p : E) + (z : E) ∈ K} = ∅ := by
        ext z; rw [Subsingleton.elim z 0]; exact ⟨fun hz ↦ hp (by simpa [KP] using hz), False.elim⟩
      rw [hfib, measureReal_empty]; simp [hp]
  have hI_radial : ∀ q : P, q ≠ 0 → ∫ r in Ioi (0 : ℝ), g (r • q) = radialFun KP q := fun q hq ↦ by
    have hfun : EqOn (fun r : ℝ ↦ g (r • q))
        ((Iic (radialFun KP q)).indicator (fun _ ↦ (1 : ℝ))) (Ioi 0) := fun r hr ↦ by
      dsimp only; rw [hg_ind]
      have hiff := smul_mem_iff_le_radialFun hKP_cpt (hKP.convex.starConvex hKP.zero_mem)
        hKP.zero_mem hq hr.out.le
      by_cases hm : r • q ∈ KP <;> simp [hm, hiff.mp, mt hiff.mpr]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, setIntegral_const, Real.volume_real_Ioc_of_le (radialFun_nonneg KP q),
      sub_zero, smul_eq_mul, mul_one]
  have ha_mem : a ∈ KP := by
    simpa [show radialFun KP a = 1 by rw [← hI_radial a ha_ne, hIa]] using
      radialFun_smul_mem hKP_cpt hKP.zero_mem ha_ne
  have hb_mem : b ∈ KP := by
    simpa [show radialFun KP b = 1 by rw [← hI_radial b hb_ne, hIb]] using
      radialFun_smul_mem hKP_cpt hKP.zero_mem hb_ne
  have hc_mem : (1 : ℝ) • (θ • a + (1 - θ) • b) ∈ KP := by
    rw [one_smul]; exact hKP.convex ha_mem hb_mem hθ0.le (sub_nonneg.mpr hθ1.le) (by ring)
  rw [hI_radial _ hc_ne]; exact le_csSup (bddAbove_radialSet hKP_cpt hc_ne) ⟨zero_le_one, hc_mem⟩

private lemma busemann_ray_convex_step_pos {P : Submodule ℝ E}
    (hm_pos : 0 < Module.finrank ℝ Pᗮ) {K_PW : Set (P × Pᗮ)}
    (hK_PW : IsCenteredSymmetricConvexBody K_PW)
    {g : P → ℝ} (hg_def : ∀ p : P, g p = volume.real (Prod.mk p ⁻¹' K_PW))
    (hg_fin : ∀ p : P, volume (Prod.mk p ⁻¹' K_PW) ≠ ⊤)
    (hS_body : IsCenteredSymmetricConvexBody (Prod.fst '' K_PW))
    (hg_pos_int : ∀ p ∈ interior (Prod.fst '' K_PW), 0 < g p)
    (hg_cont : ContinuousOn g (interior (Prod.fst '' K_PW)))
    (hI_int : ∀ q : P, q ≠ 0 → Integrable (fun r : ℝ ↦ g (r • q)))
    {a b : P} (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc_ne : θ • a + (1 - θ) • b ≠ 0)
    (hIa : ∫ r in Ioi (0 : ℝ), g (r • a) = 1) (hIb : ∫ r in Ioi (0 : ℝ), g (r • b) = 1) :
    1 ≤ ∫ r in Ioi (0 : ℝ), g (r • (θ • a + (1 - θ) • b)) := by
  let S : Set P := Prod.fst '' K_PW; let c : P := θ • a + (1 - θ) • b
  let m : ℝ := Module.finrank ℝ Pᗮ; have hm_real : 0 < m := Nat.cast_pos.mpr hm_pos
  have hg_nn : ∀ p : P, 0 ≤ g p := fun p ↦ by rw [hg_def p]; exact measureReal_nonneg
  have hg_zero : ∀ p ∉ S, g p = 0 := fun p hp ↦ by
    have hempty : Prod.mk p ⁻¹' K_PW = ∅ := by
      ext z; exact ⟨fun hz ↦ hp ⟨(p, z), hz, rfl⟩, False.elim⟩
    rw [hg_def p, hempty, measureReal_empty]
  have hg_conc : ConcaveOn ℝ S (fun p ↦ g p ^ (1 / m)) := by
    simpa [m, one_div, hg_def] using hK_PW.convex.concaveOn_volume_real_preimage_prodMk_rpow hg_fin
  let Ra := radialFun S a; let Rb := radialFun S b; let Rc := radialFun S c
  let Fa : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g (s • a)
  let Fb : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g (s • b)
  obtain ⟨hRa_pos, hFa_cont, hFa_mono, hFa0, hFaR, hFa_deriv⟩ :=
    ray_profile_calculus hS_body hg_nn hg_pos_int hg_zero hg_cont ha_ne (hI_int a ha_ne)
  obtain ⟨hRb_pos, hFb_cont, hFb_mono, hFb0, hFbR, hFb_deriv⟩ :=
    ray_profile_calculus hS_body hg_nn hg_pos_int hg_zero hg_cont hb_ne (hI_int b hb_ne)
  obtain ⟨hRc_pos, -, -, -, -, _⟩ :=
    ray_profile_calculus hS_body hg_nn hg_pos_int hg_zero hg_cont hc_ne (hI_int c hc_ne)
  rw [hIa] at hFaR; rw [hIb] at hFbR
  let r : ℝ → ℝ := fun u ↦ sInf {t ∈ Icc 0 Ra | u ≤ Fa t}
  let s : ℝ → ℝ := fun u ↦ sInf {t ∈ Icc 0 Rb | u ≤ Fb t}
  obtain ⟨hr_props, hr_mono⟩ := monotone_inverse_hasDerivAt hRa_pos hFa_cont hFa_mono hFa0 hFaR
    (fun t ht ↦ (hFa_deriv t ht).1) (fun t ht ↦ (hFa_deriv t ht).2)
  obtain ⟨hs_props, hs_mono⟩ := monotone_inverse_hasDerivAt hRb_pos hFb_cont hFb_mono hFb0 hFbR
    (fun t ht ↦ (hFb_deriv t ht).1) (fun t ht ↦ (hFb_deriv t ht).2)
  let t : ℝ → ℝ := fun u ↦ (θ / r u + (1 - θ) / s u)⁻¹
  let α : ℝ → ℝ := fun u ↦ θ * t u / r u; let β : ℝ → ℝ := fun u ↦ (1 - θ) * t u / s u
  let t' : ℝ → ℝ := fun u ↦ α u ^ 2 / (θ * g (r u • a)) + β u ^ 2 / ((1 - θ) * g (s u • b))
  have ht_pos : ∀ u ∈ Ioo 0 1, 0 < t u := fun u hu ↦ inv_pos.mpr
    (add_pos (div_pos hθ0 (hr_props u hu).1.1) (div_pos (sub_pos.mpr hθ1) (hs_props u hu).1.1))
  have hα_pos : ∀ u ∈ Ioo 0 1, 0 < α u := fun u hu ↦
    div_pos (mul_pos hθ0 (ht_pos u hu)) (hr_props u hu).1.1
  have hβ_pos : ∀ u ∈ Ioo 0 1, 0 < β u := fun u hu ↦
    div_pos (mul_pos (sub_pos.mpr hθ1) (ht_pos u hu)) (hs_props u hu).1.1
  have hαβ_eq : ∀ u ∈ Ioo 0 1, α u + β u = 1 := fun u hu ↦ by
    have hsum := add_pos (div_pos hθ0 (hr_props u hu).1.1)
      (div_pos (sub_pos.mpr hθ1) (hs_props u hu).1.1)
    calc α u + β u = t u * (θ / r u + (1 - θ) / s u) := by dsimp [α, β]; ring
      _ = 1 := inv_mul_cancel₀ hsum.ne'
  have htc_comb : ∀ u ∈ Ioo 0 1, t u • c = α u • (r u • a) + β u • (s u • b) := fun u hu ↦ by
    dsimp only [c, α, β]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      div_mul_cancel₀ _ (hr_props u hu).1.1.ne', div_mul_cancel₀ _ (hs_props u hu).1.1.ne',
      mul_comm (t u) θ, mul_comm (t u) (1 - θ)]
  have htc_int : ∀ u ∈ Ioo 0 1, t u ∈ Ioo 0 Rc := fun u hu ↦
    ⟨ht_pos u hu, (ray_mem_interior_body_iff hS_body hc_ne (ht_pos u hu).le).mp (by
      rw [htc_comb u hu]
      exact hS_body.convex.interior
        ((ray_mem_interior_body_iff hS_body ha_ne (hr_props u hu).1.1.le).mpr (hr_props u hu).1.2)
        ((ray_mem_interior_body_iff hS_body hb_ne (hs_props u hu).1.1.le).mpr (hs_props u hu).1.2)
        (hα_pos u hu).le (hβ_pos u hu).le (hαβ_eq u hu))⟩
  have ht_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt t (t' u) u := fun u hu ↦ by
    have hrp := (hr_props u hu).1.1.ne'; have hsp := (hs_props u hu).1.1.ne'
    have hga_ne := (hFa_deriv (r u) (hr_props u hu).1).2.ne'
    have hgb_ne := (hFb_deriv (s u) (hs_props u hu).1).2.ne'
    have hsum_ne := (add_pos (div_pos hθ0 (hr_props u hu).1.1)
      (div_pos (sub_pos.mpr hθ1) (hs_props u hu).1.1)).ne'
    refine (((((hasDerivAt_const u θ).div (hr_props u hu).2.2.2 hrp).add
      ((hasDerivAt_const u (1 - θ)).div (hs_props u hu).2.2.2 hsp))).inv hsum_ne).congr_deriv ?_
    simp only [Pi.add_apply, Pi.div_apply]
    dsimp only [t', α, β, t, r, s, Ra, Rb, Fa, Fb, S] at *
    field_simp [hrp, hsp, hsum_ne, hθ0.ne', (sub_pos.mpr hθ1).ne', hga_ne, hgb_ne]; ring
  have ht'_cont : ContinuousOn t' (Ioo 0 1) := by
    have hr_c : ContinuousOn r (Ioo 0 1) := fun u hu ↦ (hr_props u hu).2.2.1.continuousWithinAt
    have hs_c : ContinuousOn s (Ioo 0 1) := fun u hu ↦ (hs_props u hu).2.2.1.continuousWithinAt
    have ht_c : ContinuousOn t (Ioo 0 1) :=
      ((continuousOn_const.div hr_c fun u hu ↦ (hr_props u hu).1.1.ne').add
        (continuousOn_const.div hs_c fun u hu ↦ (hs_props u hu).1.1.ne')).inv₀ fun u hu ↦
          (add_pos (div_pos hθ0 (hr_props u hu).1.1)
            (div_pos (sub_pos.mpr hθ1) (hs_props u hu).1.1)).ne'
    have hga : ContinuousOn (fun u ↦ g (r u • a)) (Ioo 0 1) :=
      (hg_cont.comp (continuous_id.smul continuous_const).continuousOn
        fun τ (hτ : τ ∈ Ioo 0 Ra) ↦ (ray_mem_interior_body_iff hS_body ha_ne hτ.1.le).mpr hτ.2).comp
          hr_c fun u hu ↦ (hr_props u hu).1
    have hgb : ContinuousOn (fun u ↦ g (s u • b)) (Ioo 0 1) :=
      (hg_cont.comp (continuous_id.smul continuous_const).continuousOn
        fun τ (hτ : τ ∈ Ioo 0 Rb) ↦ (ray_mem_interior_body_iff hS_body hb_ne hτ.1.le).mpr hτ.2).comp
          hs_c fun u hu ↦ (hs_props u hu).1
    exact (((((continuousOn_const.mul ht_c).div hr_c
        fun u hu ↦ (hr_props u hu).1.1.ne').pow 2).div (continuousOn_const.mul hga)
        fun u hu ↦ mul_ne_zero hθ0.ne' (hFa_deriv (r u) (hr_props u hu).1).2.ne').add
      ((((continuousOn_const.mul ht_c).div hs_c
        fun u hu ↦ (hs_props u hu).1.1.ne').pow 2).div (continuousOn_const.mul hgb)
        fun u hu ↦ mul_ne_zero (sub_pos.mpr hθ1).ne' (hFb_deriv (s u) (hs_props u hu).1).2.ne'))
  have h_pointwise : ∀ u ∈ Ioo 0 1, 1 ≤ g (t u • c) * t' u := fun u hu ↦ by
    have hA := (hFa_deriv (r u) (hr_props u hu).1).2
    have hB := (hFb_deriv (s u) (hs_props u hu).1).2
    have hconc := hg_conc.2
      (interior_subset ((ray_mem_interior_body_iff hS_body ha_ne (hr_props u hu).1.1.le).mpr
        (hr_props u hu).1.2))
      (interior_subset ((ray_mem_interior_body_iff hS_body hb_ne (hs_props u hu).1.1.le).mpr
        (hs_props u hu).1.2)) (hα_pos u hu).le (hβ_pos u hu).le (hαβ_eq u hu)
    rw [← htc_comb u hu] at hconc; simp only [smul_eq_mul] at hconc
    have hpow := Real.rpow_le_rpow
      (add_nonneg (mul_nonneg (hα_pos u hu).le (Real.rpow_nonneg hA.le _))
        (mul_nonneg (hβ_pos u hu).le (Real.rpow_nonneg hB.le _))) hconc hm_real.le
    rw [← Real.rpow_mul (hg_nn _), one_div_mul_cancel hm_real.ne', Real.rpow_one] at hpow
    exact (two_point_holder_ineq hA hB (hα_pos u hu) (hβ_pos u hu) (hαβ_eq u hu)
      hθ0 hθ1 hm_real).trans (mul_le_mul_of_nonneg_right hpow
        (add_nonneg (div_nonneg (sq_nonneg _) (mul_pos hθ0 hA).le)
          (div_nonneg (sq_nonneg _) (mul_pos (sub_pos.mpr hθ1) hB).le)))
  have h_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), 1 - 2 * ε ≤ ∫ r in Ioi (0 : ℝ), g (r • c) := fun ε hε ↦ by
    have hle_eps : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub_Ioo : uIcc ε (1 - ε) ⊆ Ioo 0 1 := by
      rw [uIcc_of_le hle_eps]
      exact fun u hu ↦ ⟨lt_of_lt_of_le hε.1 hu.1, lt_of_le_of_lt hu.2 (by linarith [hε.1])⟩
    have hfc_cont0 : ContinuousOn (fun τ : ℝ ↦ g (τ • c)) (Ioo 0 Rc) :=
      hg_cont.comp (continuous_id.smul continuous_const).continuousOn
        fun τ (hτ : τ ∈ Ioo 0 Rc) ↦ (ray_mem_interior_body_iff hS_body hc_ne hτ.1.le).mpr hτ.2
    have hcomp_cont : ContinuousOn (fun u ↦ g (t u • c) * t' u) (uIcc ε (1 - ε)) :=
      (hfc_cont0.comp (fun u hu ↦ (ht_deriv u (hsub_Ioo hu)).continuousAt.continuousWithinAt)
        fun u hu ↦ htc_int u (hsub_Ioo hu)).mul (ht'_cont.mono hsub_Ioo)
    have h_int_ge : 1 - 2 * ε ≤ ∫ u in ε..(1 - ε), g (t u • c) * t' u := by
      have hmono := intervalIntegral.integral_mono_on hle_eps
        (intervalIntegrable_const (μ := volume)) hcomp_cont.intervalIntegrable
        fun u hu ↦ h_pointwise u (hsub_Ioo (uIcc_of_le hle_eps ▸ hu))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono; linarith
    have hε_m : ε ∈ Ioo 0 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
    have h1ε_m : 1 - ε ∈ Ioo 0 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hte_le : t ε ≤ t (1 - ε) := inv_anti₀
      (add_pos (div_pos hθ0 (hr_props _ h1ε_m).1.1)
        (div_pos (sub_pos.mpr hθ1) (hs_props _ h1ε_m).1.1))
      (add_le_add (div_le_div_of_nonneg_left hθ0.le (hr_props ε hε_m).1.1
          (hr_mono.monotoneOn hε_m h1ε_m hle_eps))
        (div_le_div_of_nonneg_left (sub_pos.mpr hθ1).le (hs_props ε hε_m).1.1
          (hs_mono.monotoneOn hε_m h1ε_m hle_eps)))
    have h_le_Ic : ∫ τ in t ε..t (1 - ε), g (τ • c) ≤ ∫ r in Ioi (0 : ℝ), g (r • c) := by
      rw [intervalIntegral.integral_of_le hte_le]
      exact setIntegral_mono_set (hI_int c hc_ne).integrableOn
        (ae_of_all _ fun τ ↦ hg_nn (τ • c))
        (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (ht_pos ε hε_m).le)))
    exact h_int_ge.trans ((intervalIntegral.integral_comp_mul_deriv'
      (fun u hu ↦ ht_deriv u (hsub_Ioo hu)) (ht'_cont.mono hsub_Ioo)
      (hfc_cont0.mono (by rintro _ ⟨u, hu, rfl⟩; exact htc_int u (hsub_Ioo hu)))) ▸ h_le_Ic)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : min (δ / 2) (1 / 4) ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  linarith [h_eps _ hε, min_le_left (δ / 2) (1 / 4)]

private lemma busemannSectionNorm_add_le_of_linearIndependent {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) {x y : E} (hli : LinearIndependent ℝ ![x, y]) :
    busemannSectionNorm K (x + y) ≤ busemannSectionNorm K x + busemannSectionNorm K y := by
  let P : Submodule ℝ E := Submodule.span ℝ ({x, y} : Set E)
  have hP_span : P = Submodule.span ℝ (Set.range ![x, y]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  have hdimP : Module.finrank ℝ P = 2 := by
    rw [hP_span, finrank_span_eq_card hli, Fintype.card_fin]
  let bP : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hdimP)
  let J : P ≃ₗᵢ[ℝ] P := bP.repr.trans (rot90Fin2.trans bP.repr.symm)
  let K_PW : Set (P × Pᗮ) := {pz : P × Pᗮ | (pz.1 : E) + (pz.2 : E) ∈ K}
  let L_PW : (P × Pᗮ) ≃L[ℝ] E :=
    { toFun := fun pz ↦ (pz.1 : E) + (pz.2 : E)
      invFun := fun z ↦ (P.orthogonalProjectionOnto z, Pᗮ.orthogonalProjectionOnto z)
      left_inv := fun ⟨p, w⟩ ↦ Prod.ext
        (by simp [P.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property])
        (by simp [P.orthogonalProjectionOnto_orthogonal_apply_eq_zero p.property])
      right_inv := fun z ↦ P.starProjection_add_starProjection_orthogonal z
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_add]
      continuous_toFun := (P.subtypeL.continuous.comp continuous_fst).add
        (Pᗮ.subtypeL.continuous.comp continuous_snd)
      continuous_invFun := P.orthogonalProjectionOnto.continuous.prodMk
        Pᗮ.orthogonalProjectionOnto.continuous }
  have hK_PW : IsCenteredSymmetricConvexBody K_PW := by
    rw [show K_PW = L_PW.symm '' K by
      ext pz; exact ⟨fun h ↦ ⟨L_PW pz, h, L_PW.symm_apply_apply pz⟩,
        fun ⟨z, hz, hzeq⟩ ↦ by change L_PW pz ∈ K; rwa [← hzeq, L_PW.apply_symm_apply]⟩]
    exact hK.image_continuousLinearEquiv L_PW.symm
  obtain ⟨R_PW, hR_PW⟩ := hK_PW.isBounded.subset_closedBall (0 : P × Pᗮ)
  have hg_fin : ∀ p : P, volume (Prod.mk p ⁻¹' K_PW) ≠ ⊤ := fun p ↦
    ((isBounded_closedBall (x := (0 : Pᗮ)) (r := R_PW)).subset fun z hz ↦ by
      have h1 := mem_closedBall_zero_iff.mp (hR_PW hz); rw [Prod.norm_mk] at h1
      exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans h1)).measure_lt_top.ne
  obtain ⟨hS_body, hg_pos_int⟩ := projection_body_props hK_PW hg_fin
  let g : P → ℝ := fun p ↦ volume.real (Prod.mk p ⁻¹' K_PW)
  have hsection_eq : ∀ v : P, v ≠ 0 →
      Integrable (fun r : ℝ ↦ g (r • J (‖v‖⁻¹ • v))) ∧
        centralSectionVolume K (v : E) = 2 * ∫ r in Ioi (0 : ℝ), g (r • J (‖v‖⁻¹ • v)) :=
    fun v hv ↦ centralSectionVolume_plane_eq hK P bP v hv hg_fin
  let I : P → ℝ := fun q ↦ ∫ r in Ioi (0 : ℝ), g (r • q)
  have hI_int : ∀ q : P, q ≠ 0 → Integrable (fun r : ℝ ↦ g (r • q)) := fun q hq ↦ by
    let u₀ : P := ‖q‖⁻¹ • q; let v₀ : P := J.symm u₀
    have hu₀_ne : u₀ ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) hq
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hu₀_ne (by simpa [v₀] using congrArg J h0)
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [show ‖v₀‖ = ‖u₀‖ from J.symm.norm_map u₀, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
    have h1 := (hsection_eq v₀ hv₀_ne).1
    rw [show J (‖v₀‖⁻¹ • v₀) = u₀ by
      rw [hv₀_norm, inv_one, one_smul]; exact J.apply_symm_apply u₀] at h1
    rw [show (fun r : ℝ ↦ g (r • q)) = fun r : ℝ ↦ g ((r * ‖q‖) • u₀) by
      ext r; conv_lhs => rw [(smul_inv_smul₀ (norm_ne_zero_iff.mpr hq) q).symm, smul_smul]]
    exact h1.comp_mul_right' (norm_ne_zero_iff.mpr hq)
  have hI_scale : ∀ (q : P) {c : ℝ}, 0 < c → I (c • q) = c⁻¹ * I q := fun q c hc ↦ by
    dsimp only [I]
    rw [show (fun r : ℝ ↦ g (r • (c • q))) = fun r : ℝ ↦ g ((r * c) • q) by
      ext r; rw [smul_smul], integral_comp_mul_right_Ioi (fun s : ℝ ↦ g (s • q)) 0 hc,
      zero_mul, smul_eq_mul]
  have hI_eq_norm : ∀ q : P, q ≠ 0 →
      busemannSectionNorm K (J.symm q : E) = (2 * I q)⁻¹ ∧ 0 < I q := fun q hq ↦ by
    let v₀ : P := J.symm q; let u₀ : P := ‖q‖⁻¹ • q
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hq (by simpa [v₀] using congrArg J h0)
    have hv₀_norm : ‖v₀‖ = ‖q‖ := J.symm.norm_map q
    have hsec := (hsection_eq v₀ hv₀_ne).2
    rw [show J (‖v₀‖⁻¹ • v₀) = u₀ by
      rw [hv₀_norm]; dsimp [v₀, u₀]; rw [map_smul, J.apply_symm_apply]] at hsec
    have hI_rel : I q = ‖q‖⁻¹ * I u₀ := by
      conv_lhs => rw [(smul_inv_smul₀ (norm_ne_zero_iff.mpr hq) q).symm]
      exact hI_scale u₀ (norm_pos_iff.mpr hq)
    have hIu₀_pos : 0 < I u₀ := by
      have hpos := centralSectionVolume_pos hK (v₀ : E); rw [hsec] at hpos; linarith
    have hIq_pos : 0 < I q := hI_rel ▸ mul_pos (inv_pos.mpr (norm_pos_iff.mpr hq)) hIu₀_pos
    refine ⟨?_, hIq_pos⟩
    rw [busemannSectionNorm_def, hsec]; change ‖v₀‖ / (2 * I u₀) = (2 * I q)⁻¹
    rw [hv₀_norm, show I u₀ = ‖q‖ * I q by
      rw [hI_rel, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]]
    field_simp [norm_ne_zero_iff.mpr hq, hIq_pos.ne']
  let xP : P := ⟨x, Submodule.subset_span (by simp)⟩
  let yP : P := ⟨y, Submodule.subset_span (by simp)⟩
  have hxP : xP ≠ 0 := fun h0 ↦ hli.ne_zero (i := 0) (by simpa [xP] using congrArg Subtype.val h0)
  have hyP : yP ≠ 0 := fun h0 ↦ hli.ne_zero (i := 1) (by simpa [yP] using congrArg Subtype.val h0)
  have hxyP : xP + yP ≠ 0 := fun h0 ↦ by
    have h0' := (Fintype.linearIndependent_iff.mp hli) ![1, 1]
      (by simpa [Fin.sum_univ_two] using congrArg Subtype.val h0) 0
    simp at h0'
  let a₀ : P := J xP; let b₀ : P := J yP
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ hxP (by simpa [a₀] using congrArg J.symm h0)
  have hb₀ : b₀ ≠ 0 := fun h0 ↦ hyP (by simpa [b₀] using congrArg J.symm h0)
  have hab₀ : a₀ + b₀ ≠ 0 := fun h0 ↦ hxyP (by
    have hsum : J (xP + yP) = 0 := by simpa [a₀, b₀, map_add] using h0
    simpa using congrArg J.symm hsum)
  obtain ⟨hNx, hIa₀_pos⟩ := hI_eq_norm a₀ ha₀; obtain ⟨hNy, hIb₀_pos⟩ := hI_eq_norm b₀ hb₀
  obtain ⟨hNxy, hIab₀_pos⟩ := hI_eq_norm (a₀ + b₀) hab₀
  rw [J.symm_apply_apply xP] at hNx; rw [J.symm_apply_apply yP] at hNy
  rw [map_add, J.symm_apply_apply xP, J.symm_apply_apply yP, Submodule.coe_add] at hNxy
  change busemannSectionNorm K ((xP : E) + (yP : E)) ≤
    busemannSectionNorm K (xP : E) + busemannSectionNorm K (yP : E)
  rw [hNxy, hNx, hNy]
  let a : P := I a₀ • a₀; let b : P := I b₀ • b₀
  have ha_ne : a ≠ 0 := smul_ne_zero hIa₀_pos.ne' ha₀
  have hb_ne : b ≠ 0 := smul_ne_zero hIb₀_pos.ne' hb₀
  have hIa : I a = 1 := by dsimp [a]; rw [hI_scale a₀ hIa₀_pos, inv_mul_cancel₀ hIa₀_pos.ne']
  have hIb : I b = 1 := by dsimp [b]; rw [hI_scale b₀ hIb₀_pos, inv_mul_cancel₀ hIb₀_pos.ne']
  let Sinv : ℝ := (I a₀)⁻¹ + (I b₀)⁻¹
  have hSinv_pos : 0 < Sinv := add_pos (inv_pos.mpr hIa₀_pos) (inv_pos.mpr hIb₀_pos)
  let θ : ℝ := (I a₀)⁻¹ / Sinv
  have hθ0 : 0 < θ := div_pos (inv_pos.mpr hIa₀_pos) hSinv_pos
  have hθ1 : θ < 1 := (div_lt_one hSinv_pos).mpr (lt_add_of_pos_right _ (inv_pos.mpr hIb₀_pos))
  have h1θ : 1 - θ = (I b₀)⁻¹ / Sinv := by dsimp [θ, Sinv]; field_simp [hSinv_pos.ne']; ring
  let c : P := θ • a + (1 - θ) • b
  have hc_eq : c = Sinv⁻¹ • (a₀ + b₀) := by
    dsimp [c, a, b]
    rw [smul_smul, smul_smul, h1θ, show θ * I a₀ = Sinv⁻¹ by
        dsimp [θ]; field_simp [hIa₀_pos.ne', hSinv_pos.ne'],
      show (I b₀)⁻¹ / Sinv * I b₀ = Sinv⁻¹ by field_simp [hIb₀_pos.ne', hSinv_pos.ne'], smul_add]
  have hc_ne : c ≠ 0 := by rw [hc_eq]; exact smul_ne_zero (inv_pos.mpr hSinv_pos).ne' hab₀
  have hIc_ge : 1 ≤ I c := by
    rcases eq_or_ne (Module.finrank ℝ Pᗮ) 0 with hm0 | hm_ne
    · have : Subsingleton Pᗮ := Module.finrank_zero_iff.mp hm0
      exact busemann_ray_convex_step_zero hK (fun _ ↦ rfl) ha_ne hb_ne hθ0 hθ1 hc_ne hIa hIb
    · exact busemann_ray_convex_step_pos (Nat.pos_of_ne_zero hm_ne) hK_PW (fun _ ↦ rfl) hg_fin
        hS_body hg_pos_int hK_PW.convex.continuousOn_volume_real_preimage_prodMk
        hI_int ha_ne hb_ne hθ0 hθ1 hc_ne hIa hIb
  rw [hc_eq, hI_scale (a₀ + b₀) (inv_pos.mpr hSinv_pos), inv_inv] at hIc_ge
  have hle : (I (a₀ + b₀))⁻¹ ≤ Sinv := (inv_le_iff_one_le_mul₀ hIab₀_pos).mpr hIc_ge
  simpa [Sinv, mul_inv, add_mul, one_div] using
    mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Busemann's Intersection Body Theorem**: for every centered symmetric convex body `K` in a
finite-dimensional real inner product space `E`, `busemannSectionNorm K` satisfies the triangle
inequality `busemannSectionNorm K (x + y) ≤ busemannSectionNorm K x + busemannSectionNorm K y`. -/
theorem busemannSectionNorm_add_le {K : Set E} (hK : IsCenteredSymmetricConvexBody K)
    (x y : E) :
    busemannSectionNorm K (x + y) ≤ busemannSectionNorm K x + busemannSectionNorm K y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hxy : x + y = 0
  · rw [hxy, busemannSectionNorm_zero]
    exact add_nonneg (busemannSectionNorm_nonneg K x) (busemannSectionNorm_nonneg K y)
  by_cases hli : LinearIndependent ℝ ![x, y]
  · exact busemannSectionNorm_add_le_of_linearIndependent hK hli
  · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
    obtain ⟨f, hf_sum, i, hi⟩ := hli
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf_sum
    have hf1 : f 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero] at hf_sum
      have hf0 : f 0 ≠ 0 := by fin_cases i <;> [exact hi; exact (hi h1).elim]
      exact hx ((smul_eq_zero.mp hf_sum).resolve_left hf0)
    have hy_eq : y = (-(f 0 / f 1)) • x := by
      have h1 : f 1 • y = -(f 0 • x) := eq_neg_of_add_eq_zero_right hf_sum
      calc y = (f 1)⁻¹ • (f 1 • y) := (inv_smul_smul₀ hf1 y).symm
        _ = (f 1)⁻¹ • (-(f 0 • x)) := by rw [h1]
        _ = (-(f 0 / f 1)) • x := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    let c : ℝ := -(f 0 / f 1)
    rw [show x + y = (1 + c) • x by rw [hy_eq, add_smul, one_smul], hy_eq,
      busemannSectionNorm_smul, busemannSectionNorm_smul]
    calc |1 + c| * busemannSectionNorm K x
        ≤ (|1| + |c|) * busemannSectionNorm K x :=
          mul_le_mul_of_nonneg_right (abs_add_le 1 c) (busemannSectionNorm_nonneg K x)
      _ = busemannSectionNorm K x + |c| * busemannSectionNorm K x := by
          rw [abs_one, add_mul, one_mul]

/-- For a centered symmetric convex body `K`, `busemannSectionNorm K` is globally Lipschitz. -/
theorem lipschitzWith_busemannSectionNorm {K : Set E} (hK : IsCenteredSymmetricConvexBody K) :
    ∃ C : NNReal, LipschitzWith C (busemannSectionNorm K) := by
  obtain ⟨_, C, _, hC_pos, hbound⟩ := exists_busemannSectionNorm_equiv_norm hK
  let Cnn : NNReal := ⟨C, hC_pos.le⟩
  refine ⟨Cnn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  change busemannSectionNorm K x - busemannSectionNorm K y ≤ C * ‖x - y‖ ∧
    busemannSectionNorm K y - busemannSectionNorm K x ≤ C * ‖x - y‖
  have h1 := busemannSectionNorm_add_le hK (x - y) y; rw [sub_add_cancel] at h1
  have h2 := busemannSectionNorm_add_le hK (y - x) x
  rw [sub_add_cancel, show y - x = -(x - y) by abel, busemannSectionNorm_neg] at h2
  exact ⟨sub_le_iff_le_add.mpr (h1.trans (add_le_add (hbound (x - y)).2 le_rfl)),
    sub_le_iff_le_add.mpr (h2.trans (add_le_add (hbound (x - y)).2 le_rfl))⟩

/-- For a centered symmetric convex body `K`, `busemannSectionNorm K` is continuous on `E`. -/
theorem continuous_busemannSectionNorm {K : Set E} (hK : IsCenteredSymmetricConvexBody K) :
    Continuous (busemannSectionNorm K) :=
  (lipschitzWith_busemannSectionNorm hK).choose_spec.continuous

/-- The bundled `Seminorm ℝ E` given by `busemannSectionNorm K` for a centered symmetric convex
body `K`. -/
noncomputable def busemannSeminorm {K : Set E} (hK : IsCenteredSymmetricConvexBody K) :
    Seminorm ℝ E :=
  Seminorm.of (busemannSectionNorm K) (busemannSectionNorm_add_le hK)
    (fun c x ↦ by simp [Real.norm_eq_abs])

/-- Evaluation of `busemannSeminorm` agrees with `busemannSectionNorm`. -/
@[simp, grind =]
theorem busemannSeminorm_apply {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    busemannSeminorm hK x = busemannSectionNorm K x := rfl

/-- `busemannSectionNorm K` is convex on `Set.univ` for every centered symmetric convex body `K`. -/
theorem convexOn_busemannSectionNorm {K : Set E} (hK : IsCenteredSymmetricConvexBody K) :
    ConvexOn ℝ Set.univ (busemannSectionNorm K) :=
  (busemannSeminorm hK).convexOn

/-- The **intersection body** $I K = \{x \in E \mid \|x\|_{I K} \le 1\}$ associated to a subset
$K \subseteq E$. -/
def intersectionBody (K : Set E) : Set E := {x : E | busemannSectionNorm K x ≤ 1}

/-- Definitional unfolding of `Convex.intersectionBody`. -/
theorem intersectionBody_def (K : Set E) :
    intersectionBody K = {x : E | busemannSectionNorm K x ≤ 1} := rfl

/-- Membership characterization for `Convex.intersectionBody`. -/
@[simp, grind =]
theorem mem_intersectionBody_iff (K : Set E) (x : E) :
    x ∈ intersectionBody K ↔ busemannSectionNorm K x ≤ 1 := Iff.rfl

/-- **Busemann's Intersection Body Theorem (body formulation)**: `intersectionBody K`
of a centered symmetric convex body `K` is again a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_intersectionBody {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) :
    IsCenteredSymmetricConvexBody (intersectionBody K) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_busemannSectionNorm_equiv_norm hK
  refine ⟨?_, isClosed_le (continuous_busemannSectionNorm hK) continuous_const, ?_, ?_,
    fun x hx ↦ by rw [mem_intersectionBody_iff] at hx ⊢; rwa [busemannSectionNorm_neg]⟩
  · intro x hx y hy a b ha hb hab; rw [mem_intersectionBody_iff] at hx hy ⊢
    calc busemannSectionNorm K (a • x + b • y)
        ≤ a * busemannSectionNorm K x + b * busemannSectionNorm K y := by
          simpa [busemannSectionNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] using
            busemannSectionNorm_add_le hK (a • x) (b • y)
      _ ≤ 1 := by nlinarith
  · refine (isBounded_closedBall (x := (0 : E)) (r := c⁻¹)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    have h1 := (hbound x).1.trans ((mem_intersectionBody_iff K x).mp hx)
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ := by nlinarith [inv_pos.mpr hc]
  · refine interior_maximal (fun x hx ↦ ?_) isOpen_ball (mem_ball_self (inv_pos.mpr hC))
    rw [mem_intersectionBody_iff]
    exact (hbound x).2.trans (by
      calc C * ‖x‖ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le hC.le
        _ = 1 := mul_inv_cancel₀ hC.ne')

/-- The Minkowski gauge of `intersectionBody K` equals `busemannSectionNorm K`. -/
theorem gauge_intersectionBody {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    gauge (intersectionBody K) x = busemannSectionNorm K x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos := busemannSectionNorm_pos hK hx
    have hset : {r : ℝ | r ∈ Ioi 0 ∧ x ∈ r • intersectionBody K} =
        Ici (busemannSectionNorm K x) := by
      ext r; simp only [mem_ofPred_eq, mem_Ioi, mem_Ici]; constructor
      · rintro ⟨hr, h⟩
        rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_intersectionBody_iff,
          busemannSectionNorm_smul, abs_of_pos (inv_pos.mpr hr)] at h
        exact (inv_mul_le_one₀ hr).mp h
      · intro hle; have hr : 0 < r := hpos.trans_le hle
        refine ⟨hr, ?_⟩
        rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_intersectionBody_iff,
          busemannSectionNorm_smul, abs_of_pos (inv_pos.mpr hr)]
        exact (inv_mul_le_one₀ hr).mpr hle
    rw [gauge_def, hset, csInf_Ici]

/-- Linear isometric equivalences commute with taking `intersectionBody`. -/
@[simp, grind =]
theorem intersectionBody_image_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (Φ : E ≃ₗᵢ[ℝ] F) (K : Set E) :
    intersectionBody (Φ '' K) = Φ '' intersectionBody K := by
  ext y; constructor
  · intro hy; refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [mem_intersectionBody_iff] at hy ⊢
    rwa [← busemannSectionNorm_image_linearIsometryEquiv Φ K (Φ.symm y), Φ.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_intersectionBody_iff] at hx ⊢; rwa [busemannSectionNorm_image_linearIsometryEquiv]

end BusemannIntersectionTheorem

end Convex
