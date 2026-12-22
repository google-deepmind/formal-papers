module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Spherical Radial Contraction, Focal Ellipse Optics, and Triangle Cotangent Extremality

This module develops three foundational results in Euclidean and inner product space geometry:
exterior Lipschitz contraction of `EuclideanGeometry.sphereRadialProj` and cyclic sphere-projection
fixed-point theorems in real Hilbert spaces; Fréchet/directional derivatives of two-focus distance
sums, focal ellipse optical stationarity, and unit-vector bisector norms; and the half-angle
cotangent sum-to-product identity, sharp equilateral minimum `3 * √3`, sublevel/level compactness,
and critical-point uniqueness on `EuclideanGeometry.triangleAngleSimplex`.

## Main declarations

* `Real.strictAntiOn_cot`: strict antitonicity of `Real.cot` on `(0, π)`.
* `EuclideanGeometry.sphereRadialProj`, `EuclideanGeometry.dist_sphereRadialProj_center`,
  `EuclideanGeometry.sphereRadialProj_of_mem_sphere`, `EuclideanGeometry.dist_sphereRadialProj_le`,
  `EuclideanGeometry.outward_ray_iff_sphereRadialProj`,
  `EuclideanGeometry.existsUnique_cyclic_sphereRadialProj_symm`,
  `EuclideanGeometry.existsUnique_cyclic_sphereRadialProj`: spherical radial projection, sharp
  contraction, and backward/forward cyclic fixed-point theorems.
* `EuclideanGeometry.hasFDerivAt_dist_left`, `EuclideanGeometry.hasFDerivAt_dist_add_dist`,
  `EuclideanGeometry.hasDerivAt_dist_add_dist`,
  `EuclideanGeometry.hasDerivAt_dist_add_dist_smul_sub_unit`,
  `EuclideanGeometry.hasDerivAt_dist_add_dist_sub_unit`,
  `EuclideanGeometry.norm_half_smul_sub_eq_sin_half_angle`,
  `EuclideanGeometry.norm_half_smul_add_eq_cos_half_angle`: distance derivatives, focal ellipse
  optics, and bisector norm identities.
* `EuclideanGeometry.triangleAngleSimplex`, `EuclideanGeometry.cotHalfSum`,
  `EuclideanGeometry.cot_half_sum_eq_prod`, `EuclideanGeometry.three_mul_sqrt_three_le_cotHalfSum`,
  `EuclideanGeometry.cotHalfSum_eq_three_mul_sqrt_three_iff`,
  `EuclideanGeometry.isCompact_cotHalfSum_sublevel`, `EuclideanGeometry.isCompact_cotHalfSum_level`,
  `EuclideanGeometry.hasDerivAt_cotHalfSum_fst`, `EuclideanGeometry.hasDerivAt_cotHalfSum_snd`,
  `EuclideanGeometry.cotHalfSum_critical_point_iff`: triangle cotangent extremality.

## References

* Maxim Arnold, Lael Costa, Serge Tabachnikov, *A family of maps and a vector field on plane
  polygons*, arXiv:2402.15848 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Real

/-- The real cotangent function is strictly decreasing on `(0, π)`. -/
theorem strictAntiOn_cot : StrictAntiOn Real.cot (Set.Ioo 0 Real.pi) := by
  intro u hu v hv huv
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hsub : 0 < Real.sin (v - u) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr huv) (by linarith [hu.1, hv.2])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_pos,
    show Real.cos u / Real.sin u - Real.cos v / Real.sin v =
      Real.sin (v - u) / (Real.sin u * Real.sin v) by
      rw [Real.sin_sub]; field_simp [hsu.ne', hsv.ne']]
  positivity

end Real

namespace EuclideanGeometry

section SphereRadialProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection of `x` onto the sphere of center `c` and radius `r` in a real inner product
space, defined by `c + (r / ‖x - c‖) • (x - c)`. -/
noncomputable def sphereRadialProj (c : E) (r : ℝ) (x : E) : E :=
  c + (r / ‖x - c‖) • (x - c)

/-- Unfolding identity for `sphereRadialProj`. -/
theorem sphereRadialProj_def (c : E) (r : ℝ) (x : E) :
    sphereRadialProj c r x = c + (r / ‖x - c‖) • (x - c) :=
  rfl

@[simp, grind =]
theorem sphereRadialProj_self (c : E) (r : ℝ) : sphereRadialProj c r c = c := by
  simp [sphereRadialProj]

@[simp, grind =]
theorem sphereRadialProj_zero (c x : E) : sphereRadialProj c 0 x = c := by
  simp [sphereRadialProj]

@[simp, grind =]
theorem sphereRadialProj_sub_center (c : E) (r : ℝ) (x : E) :
    sphereRadialProj c r x - c = (r / ‖x - c‖) • (x - c) := by
  simp [sphereRadialProj]

/-- For `r ≥ 0` and `x ≠ c`, `sphereRadialProj c r x` lies at distance `r` from `c`. -/
theorem dist_sphereRadialProj_center {c x : E} {r : ℝ} (hr : 0 ≤ r) (hx : x ≠ c) :
    dist (sphereRadialProj c r x) c = r := by
  have hnorm : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [dist_eq_norm, sphereRadialProj_sub_center, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr hnorm.le), div_mul_cancel₀ _ hnorm.ne']

/-- For `r ≥ 0` and `x ≠ c`, `sphereRadialProj c r x` belongs to `Metric.sphere c r`. -/
theorem sphereRadialProj_mem_sphere {c x : E} {r : ℝ} (hr : 0 ≤ r) (hx : x ≠ c) :
    sphereRadialProj c r x ∈ Metric.sphere c r :=
  dist_sphereRadialProj_center hr hx

/-- Radial projection onto a sphere of radius `r > 0` fixes every point on the sphere. -/
theorem sphereRadialProj_of_mem_sphere {c x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere c r) : sphereRadialProj c r x = x := by
  have hnorm : ‖x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  rw [sphereRadialProj_def, hnorm, div_self hr.ne', one_smul, add_sub_cancel]

/-- Radial projection onto a sphere of radius `r > 0` is idempotent away from the center. -/
theorem sphereRadialProj_idempotent {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ c) :
    sphereRadialProj c r (sphereRadialProj c r x) = sphereRadialProj c r x :=
  sphereRadialProj_of_mem_sphere hr (sphereRadialProj_mem_sphere hr.le hx)

/-- Sharp exterior Lipschitz contraction inequality for radial projection onto a sphere in a real
inner product space: if `0 ≤ r`, `0 < d`, `d ≤ dist x c`, and `d ≤ dist y c`, then
`dist (sphereRadialProj c r x) (sphereRadialProj c r y) ≤ (r / d) * dist x y`. -/
theorem dist_sphereRadialProj_le {c x y : E} {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hx : d ≤ dist x c) (hy : d ≤ dist y c) :
    dist (sphereRadialProj c r x) (sphereRadialProj c r y) ≤ (r / d) * dist x y := by
  set u : E := x - c; set v : E := y - c
  have had : d ≤ ‖u‖ := by simpa [u, dist_eq_norm] using hx
  have hbd : d ≤ ‖v‖ := by simpa [v, dist_eq_norm] using hy
  have ha : 0 < ‖u‖ := lt_of_lt_of_le hd had
  have hb : 0 < ‖v‖ := lt_of_lt_of_le hd hbd
  have hdiff :
      sphereRadialProj c r x - sphereRadialProj c r y = r • ((1 / ‖u‖) • u - (1 / ‖v‖) • v) := by
    simp only [sphereRadialProj, u, v, smul_sub, smul_smul, mul_one_div]; abel
  have hunit_sq :
      ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖ ^ 2 = (‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2) / (‖u‖ * ‖v‖) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), abs_of_pos (one_div_pos.mpr hb),
      one_div_mul_cancel ha.ne', one_div_mul_cancel hb.ne', real_inner_smul_left,
      real_inner_smul_right]
    field_simp [ha.ne', hb.ne']; ring
  have hsq : ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖ ^ 2 ≤ (‖u - v‖ / d) ^ 2 := by
    rw [hunit_sq, div_pow]
    have hnum : ‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    exact (div_le_div_of_nonneg_right hnum (mul_pos ha hb).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd) (by nlinarith))
  have hle_unit : ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖ ≤ ‖u - v‖ / d := by
    nlinarith [norm_nonneg ((1 / ‖u‖) • u - (1 / ‖v‖) • v), div_nonneg (norm_nonneg (u - v)) hd.le]
  have huv : ‖u - v‖ = dist x y := by rw [show u - v = x - y by simp [u, v], dist_eq_norm]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    r * ‖(1 / ‖u‖) • u - (1 / ‖v‖) • v‖ ≤ r * (‖u - v‖ / d) :=
      mul_le_mul_of_nonneg_left hle_unit hr
    _ = (r / d) * dist x y := by rw [huv]; ring

/-- Characterization of the outward ray equation `q = p + (t / ‖p - a‖) • (p - a)` for `t > 0` in
terms of radial sphere projection `p = sphereRadialProj q t a` from outside the closed ball. -/
theorem outward_ray_iff_sphereRadialProj {a p q : E} {t : ℝ} (ht : 0 < t) :
    (p ≠ a ∧ q = p + (t / ‖p - a‖) • (p - a)) ↔
      (t < dist a q ∧ p = sphereRadialProj q t a) := by
  constructor
  · rintro ⟨hpa, hq⟩
    have hnorm : 0 < ‖p - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpa)
    have hqa : q - a = (1 + t / ‖p - a‖) • (p - a) := by
      rw [hq, add_sub_right_comm, add_smul, one_smul]
    have haq_norm : ‖a - q‖ = ‖p - a‖ + t := by
      rw [norm_sub_rev, hqa, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        add_mul, one_mul, div_mul_cancel₀ _ hnorm.ne']
    refine ⟨by rw [dist_eq_norm, haq_norm]; linarith, ?_⟩
    rw [sphereRadialProj_def, haq_norm,
      show a - q = -(1 + t / ‖p - a‖) • (p - a) by rw [← neg_sub, hqa, neg_smul],
      smul_smul, hq, add_assoc, ← add_smul,
      show t / ‖p - a‖ + t / (‖p - a‖ + t) * -(1 + t / ‖p - a‖) = 0 by
        field_simp [hnorm.ne', (show ‖p - a‖ + t ≠ 0 by linarith)]; ring,
      zero_smul, add_zero]
  · rintro ⟨hdist, hp⟩
    have haq_norm : t < ‖a - q‖ := by simpa [dist_eq_norm] using hdist
    have haq_pos : 0 < ‖a - q‖ := lt_trans ht haq_norm
    have hsub : p - a = ((t - ‖a - q‖) / ‖a - q‖) • (a - q) := by
      rw [hp, sphereRadialProj_def,
        show q + (t / ‖a - q‖) • (a - q) - a = (-1 + t / ‖a - q‖) • (a - q) by
          rw [add_smul, neg_one_smul, neg_sub]; abel]
      congr 1; field_simp [haq_pos.ne']; ring
    have hpa_norm : ‖p - a‖ = ‖a - q‖ - t := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos haq_pos,
        abs_of_neg (sub_neg.mpr haq_norm), neg_sub, div_mul_cancel₀ _ haq_pos.ne']
    refine ⟨fun h ↦ by simp [h] at hpa_norm; linarith, ?_⟩
    rw [hpa_norm, hsub, hp, sphereRadialProj_def, add_assoc, smul_smul, ← add_smul,
      show t / ‖a - q‖ + t / (‖a - q‖ - t) * ((t - ‖a - q‖) / ‖a - q‖) = 0 by
        field_simp [haq_pos.ne', (show ‖a - q‖ - t ≠ 0 by linarith)]; ring,
      zero_smul, add_zero]

private lemma finRotate_mod_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    finRotate n ⟨k % n, Nat.mod_lt k hn⟩ = ⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [finRotate_apply]; ext; simp [Fin.val_add, Nat.add_mod]

private lemma finRotate_symm_rev {n : ℕ} (i : Fin n) :
    Fin.rev ((finRotate n).symm (Fin.rev i)) = finRotate n i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hi : i = Fin.last m
    · subst hi
      have hs : (finRotate (m + 1)).symm 0 = Fin.last m := by
        rw [Equiv.symm_apply_eq, finRotate_last]
      rw [Fin.rev_last, hs, Fin.rev_last, finRotate_last]
    · have hilt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h ↦ hi (Fin.ext h)
      have hrev_ne : Fin.rev i ≠ 0 := fun h ↦ by
        have hv : (Fin.rev i).val = 0 := congrArg Fin.val h
        rw [Fin.val_rev] at hv; omega
      ext
      rw [Fin.val_rev, coe_finRotate_symm_of_ne_zero hrev_ne, Fin.val_rev,
        coe_finRotate_of_ne_last hi]
      omega

private lemma rev_finRotate {n : ℕ} (i : Fin n) :
    Fin.rev (finRotate n i) = (finRotate n).symm (Fin.rev i) := by
  have := congrArg Fin.rev (finRotate_symm_rev i)
  rw [Fin.rev_rev] at this
  exact this.symm

private lemma finRotate_symm_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((finRotate n).symm i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    by_cases h0 : i = 0
    · subst h0
      have hs : (finRotate (m + 1)).symm 0 = Fin.last m := by
        rw [Equiv.symm_apply_eq, finRotate_last]
      simp [hs]
    · have hne : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      simp only [hne, ite_false, coe_finRotate_symm_of_ne_zero h0]

private noncomputable def cycleStep {n : ℕ} (hn : 0 < n) (Q : Fin n → E) (t : ℝ) : ℕ → E → E
  | 0, x => x
  | k + 1, x => sphereRadialProj (Q ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) t (cycleStep hn Q t k x)

private lemma cycleStep_mem_and_lip {n : ℕ} (hn : 0 < n) (Q : Fin n → E) {t d : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hsep : ∀ i : Fin n, d ≤ dist (Q i) (Q (finRotate n i)) - t)
    {x y : E} (hx : x ∈ Metric.sphere (Q ⟨0, hn⟩) t) (hy : y ∈ Metric.sphere (Q ⟨0, hn⟩) t)
    (k : ℕ) :
    cycleStep hn Q t k x ∈ Metric.sphere (Q ⟨k % n, Nat.mod_lt k hn⟩) t ∧
    cycleStep hn Q t k y ∈ Metric.sphere (Q ⟨k % n, Nat.mod_lt k hn⟩) t ∧
    dist (cycleStep hn Q t k x) (cycleStep hn Q t k y) ≤ (t / d) ^ k * dist x y := by
  induction k with
  | zero =>
    have h0 : (⟨0 % n, Nat.mod_lt 0 hn⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp
    exact ⟨by rwa [h0], by rwa [h0], by simp [cycleStep]⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hyk, hlip⟩
    set i : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    set j : Fin n := ⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩
    have hj : j = finRotate n i := (finRotate_mod_eq hn k).symm
    have hdist_ge : ∀ z, z ∈ Metric.sphere (Q i) t → d ≤ dist z (Q j) := fun z hz ↦ by
      have htri := dist_triangle (Q i) z (Q j)
      have hzi : dist (Q i) z = t := by rw [dist_comm]; exact hz
      have hs := hsep i; rw [← hj] at hs; linarith
    have hxd := hdist_ge _ hxk; have hyd := hdist_ge _ hyk
    refine ⟨sphereRadialProj_mem_sphere ht.le (fun h ↦ by rw [h, dist_self] at hxd; linarith),
      sphereRadialProj_mem_sphere ht.le (fun h ↦ by rw [h, dist_self] at hyd; linarith), ?_⟩
    calc
      dist (cycleStep hn Q t (k + 1) x) (cycleStep hn Q t (k + 1) y)
          ≤ (t / d) * dist (cycleStep hn Q t k x) (cycleStep hn Q t k y) :=
            dist_sphereRadialProj_le ht.le hd hxd hyd
      _ ≤ (t / d) * ((t / d) ^ k * dist x y) :=
            mul_le_mul_of_nonneg_left hlip (div_nonneg ht.le hd.le)
      _ = (t / d) ^ (k + 1) * dist x y := by rw [pow_succ', mul_assoc]

/-- **Cyclic Sphere-Projection Fixed-Point Theorem (backward cyclic neighbors)**: in a complete
real inner product space `E`, given `n > 0`, centers `Q : Fin n → E`, and `t > 0` satisfying
`2 * t < dist (Q i) (Q (finRotate n i))` for every `i`, there exists a unique `P : Fin n → E` with
`P i ≠ P ((finRotate n).symm i)` and
`Q i = P i + (t / ‖P i - P ((finRotate n).symm i)‖) • (P i - P ((finRotate n).symm i))` for all
`i`. -/
theorem existsUnique_cyclic_sphereRadialProj_symm [CompleteSpace E] {n : ℕ} (hn : 0 < n)
    (Q : Fin n → E) {t : ℝ} (ht : 0 < t)
    (hsep : ∀ i : Fin n, 2 * t < dist (Q i) (Q (finRotate n i))) :
    ∃! P : Fin n → E,
      (∀ i, P i ≠ P ((finRotate n).symm i)) ∧
      (∀ i, Q i = P i +
        (t / ‖P i - P ((finRotate n).symm i)‖) • (P i - P ((finRotate n).symm i))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set f : Fin n → ℝ := fun i ↦ dist (Q i) (Q (finRotate n i)) - t
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set d : ℝ := f i₀
  have htd : t < d := by have := hsep i₀; dsimp [d, f]; linarith
  have hd : 0 < d := lt_trans ht htd
  have hsep_d : ∀ i : Fin n, d ≤ dist (Q i) (Q (finRotate n i)) - t := fun i ↦
    hi₀ i (Finset.mem_univ i)
  set S : Set E := Metric.sphere (Q ⟨0, hn⟩) t
  have : CompleteSpace S := Metric.isClosed_sphere.completeSpace_coe
  have hq0_ne : Q (finRotate n ⟨0, hn⟩) ≠ Q ⟨0, hn⟩ := fun h ↦ by
    have h0 := hsep ⟨0, hn⟩; rw [h, dist_self] at h0; linarith
  have : Nonempty S :=
    ⟨⟨sphereRadialProj (Q ⟨0, hn⟩) t (Q (finRotate n ⟨0, hn⟩)),
      sphereRadialProj_mem_sphere ht.le hq0_ne⟩⟩
  have hn_mod : (⟨n % n, Nat.mod_lt n hn⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp
  let T : S → S := fun x ↦
    ⟨cycleStep hn Q t n x.val, by
      have hmem := (cycleStep_mem_and_lip hn Q ht hd hsep_d x.property x.property n).1
      rwa [hn_mod] at hmem⟩
  set K : NNReal := ⟨(t / d) ^ n, pow_nonneg (div_nonneg ht.le hd.le) n⟩
  have hT_contr : ContractingWith K T :=
    ⟨pow_lt_one₀ (div_nonneg ht.le hd.le) ((div_lt_one hd).mpr htd) hn.ne',
      LipschitzWith.of_dist_le_mul fun x y ↦
        (cycleStep_mem_and_lip hn Q ht hd hsep_d x.property y.property n).2.2⟩
  set x₀ : S := hT_contr.fixedPoint T
  have hx₀_fix : cycleStep hn Q t n x₀.val = x₀.val :=
    congrArg Subtype.val hT_contr.fixedPoint_isFixedPt
  let P : Fin n → E := fun i ↦ cycleStep hn Q t i.val x₀.val
  have hP_proj : ∀ i : Fin n, P i = sphereRadialProj (Q i) t (P ((finRotate n).symm i)) := by
    intro i
    have hval := finRotate_symm_val hn i
    cases hv : i.val with
    | zero =>
      rw [hv] at hval; simp only [ite_true] at hval
      have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
      have hidx : (⟨((n - 1) + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
        ext; simp [hnm1, hv]
      calc
        P i = x₀.val := by simp [P, hv, cycleStep]
        _ = cycleStep hn Q t ((n - 1) + 1) x₀.val := by rw [hnm1, hx₀_fix]
        _ = sphereRadialProj (Q i) t (P ((finRotate n).symm i)) := by
            simp only [cycleStep, hidx, P, hval]
    | succ m =>
      rw [hv] at hval; simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hval
      have hidx : (⟨(m + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
        ext; exact (Nat.mod_eq_of_lt (by omega : m + 1 < n)).trans hv.symm
      simp only [P, hv, cycleStep, hidx, hval]
  have hP_sphere : ∀ i : Fin n, P i ∈ Metric.sphere (Q i) t := fun i ↦ by
    have hmem := (cycleStep_mem_and_lip hn Q ht hd hsep_d x₀.property x₀.property i.val).1
    rwa [show (⟨i.val % n, Nat.mod_lt i.val hn⟩ : Fin n) = i from
      Fin.ext (Nat.mod_eq_of_lt i.isLt)] at hmem
  have hall :
      ∀ i : Fin n, P i ≠ P ((finRotate n).symm i) ∧
        Q i = P i + (t / ‖P i - P ((finRotate n).symm i)‖) • (P i - P ((finRotate n).symm i)) := by
    intro i
    rw [outward_ray_iff_sphereRadialProj ht]
    refine ⟨?_, hP_proj i⟩
    set j := (finRotate n).symm i
    have htri := dist_triangle (Q j) (P j) (Q i)
    have hdist_j : dist (Q j) (P j) = t := by rw [dist_comm]; exact hP_sphere j
    have hsep_j : 2 * t < dist (Q j) (Q i) := by
      have h := hsep j; rwa [show finRotate n j = i from Equiv.apply_symm_apply _ i] at h
    linarith
  refine ⟨P, ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2⟩, ?_⟩
  rintro P' ⟨hP'_ne, hP'_eq⟩
  have hP'_proj : ∀ i : Fin n,
      t < dist (P' ((finRotate n).symm i)) (Q i) ∧
      P' i = sphereRadialProj (Q i) t (P' ((finRotate n).symm i)) :=
    fun i ↦ (outward_ray_iff_sphereRadialProj ht).mp ⟨hP'_ne i, hP'_eq i⟩
  have hP'_mem : P' ⟨0, hn⟩ ∈ S := by
    rcases hP'_proj ⟨0, hn⟩ with ⟨hd0, hproj0⟩
    rw [hproj0]
    exact sphereRadialProj_mem_sphere ht.le fun h ↦ by rw [h, dist_self] at hd0; linarith
  have hP'_step : ∀ k : ℕ, cycleStep hn Q t k (P' ⟨0, hn⟩) = P' ⟨k % n, Nat.mod_lt k hn⟩ := by
    intro k
    induction k with
    | zero => exact congrArg P' (Fin.ext (Nat.zero_mod n).symm)
    | succ k ih =>
      rw [cycleStep, ih]
      set j : Fin n := ⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩
      rw [show (⟨k % n, Nat.mod_lt k hn⟩ : Fin n) = (finRotate n).symm j from
        ((Equiv.symm_apply_eq (finRotate n)).mpr (finRotate_mod_eq hn k).symm).symm]
      exact (hP'_proj j).2.symm
  have hP'0_fix : T ⟨P' ⟨0, hn⟩, hP'_mem⟩ = ⟨P' ⟨0, hn⟩, hP'_mem⟩ := by
    ext; dsimp [T]; rw [hP'_step n, hn_mod]
  have hP'0_eq : P' ⟨0, hn⟩ = x₀.val := congrArg Subtype.val (hT_contr.fixedPoint_unique hP'0_fix)
  funext i
  have hstep_i := hP'_step i.val
  rw [show (⟨i.val % n, Nat.mod_lt i.val hn⟩ : Fin n) = i from
    Fin.ext (Nat.mod_eq_of_lt i.isLt), hP'0_eq] at hstep_i
  exact hstep_i.symm

/-- **Cyclic Sphere-Projection Fixed-Point Theorem (forward cyclic neighbors)**: in a complete
real inner product space `E`, given `n > 0`, centers `Q : Fin n → E`, and `t > 0` satisfying
`2 * t < dist (Q i) (Q (finRotate n i))` for every `i`, there exists a unique `P : Fin n → E` with
`P i ≠ P (finRotate n i)` and
`Q i = P i + (t / ‖P i - P (finRotate n i)‖) • (P i - P (finRotate n i))` for all `i`. -/
theorem existsUnique_cyclic_sphereRadialProj [CompleteSpace E] {n : ℕ} (hn : 0 < n)
    (Q : Fin n → E) {t : ℝ} (ht : 0 < t)
    (hsep : ∀ i : Fin n, 2 * t < dist (Q i) (Q (finRotate n i))) :
    ∃! P : Fin n → E,
      (∀ i, P i ≠ P (finRotate n i)) ∧
      (∀ i, Q i = P i + (t / ‖P i - P (finRotate n i)‖) • (P i - P (finRotate n i))) := by
  let Qrev : Fin n → E := fun i ↦ Q (Fin.rev i)
  have hsep_rev : ∀ i : Fin n, 2 * t < dist (Qrev i) (Qrev (finRotate n i)) := fun i ↦ by
    set j : Fin n := (finRotate n).symm (Fin.rev i)
    calc
      2 * t < dist (Q j) (Q (finRotate n j)) := hsep j
      _ = dist (Q (Fin.rev i)) (Q ((finRotate n).symm (Fin.rev i))) := by
          rw [show finRotate n j = Fin.rev i from Equiv.apply_symm_apply _ _, dist_comm]
      _ = dist (Qrev i) (Qrev (finRotate n i)) := by simp only [Qrev, rev_finRotate]
  obtain ⟨Prev, ⟨hPrev_ne, hPrev_eq⟩, hPrev_uniq⟩ :=
    existsUnique_cyclic_sphereRadialProj_symm hn Qrev ht hsep_rev
  refine ⟨fun i ↦ Prev (Fin.rev i), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · dsimp only; rw [rev_finRotate]; exact hPrev_ne (Fin.rev i)
  · dsimp only; rw [rev_finRotate]
    have h := hPrev_eq (Fin.rev i)
    dsimp only [Qrev] at h; rwa [Fin.rev_rev] at h
  · rintro P' ⟨hP'_ne, hP'_eq⟩
    have hP'_rev : (fun i ↦ P' (Fin.rev i)) = Prev := hPrev_uniq _ ⟨fun i ↦ by
        have h := hP'_ne (Fin.rev i)
        rwa [← finRotate_symm_rev (Fin.rev i), Fin.rev_rev] at h,
      fun i ↦ by
        have h := hP'_eq (Fin.rev i)
        rwa [← finRotate_symm_rev (Fin.rev i), Fin.rev_rev] at h⟩
    funext i
    have h := congrFun hP'_rev (Fin.rev i)
    rwa [Fin.rev_rev] at h

end SphereRadialProj

section FocalEllipseOptics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, `y ↦ ‖y‖` has Fréchet derivative `v ↦ ⟪(1 / ‖x‖) • x, v⟫` at
every `x ≠ 0`. -/
theorem hasFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ ((1 / ‖x‖) • x)) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show ((fun t : ℝ ↦ √t) ∘ fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, Real.sqrt_sq hnorm_pos.le,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hnorm_pos.ne']

/-- In a real inner product space, `x ↦ dist x A` has Fréchet derivative
`v ↦ ⟪(1 / ‖B - A‖) • (B - A), v⟫` at every `B ≠ A`. -/
theorem hasFDerivAt_dist_left {A B : E} (hBA : B ≠ A) :
    HasFDerivAt (fun x : E ↦ dist x A) (innerSL ℝ ((1 / ‖B - A‖) • (B - A))) B := by
  simpa [Function.comp_def, dist_eq_norm] using
    (hasFDerivAt_norm_of_ne_zero (sub_ne_zero.mpr hBA)).comp B ((hasFDerivAt_id B).sub_const A)

/-- In a real inner product space, `x ↦ dist x A + dist x C` has Fréchet derivative
`v ↦ ⟪(1 / ‖B - A‖) • (B - A) + (1 / ‖B - C‖) • (B - C), v⟫` at `B` (`B ≠ A`, `B ≠ C`). -/
theorem hasFDerivAt_dist_add_dist {A B C : E} (hBA : B ≠ A) (hBC : B ≠ C) :
    HasFDerivAt (fun x : E ↦ dist x A + dist x C)
      (innerSL ℝ ((1 / ‖B - A‖) • (B - A) + (1 / ‖B - C‖) • (B - C))) B := by
  convert (hasFDerivAt_dist_left hBA).add (hasFDerivAt_dist_left hBC) using 1
  ext v; simp

/-- Directional derivative of `s ↦ dist (B + s • v) A + dist (B + s • v) C` at `s = 0` for
`B ≠ A` and `B ≠ C`. -/
theorem hasDerivAt_dist_add_dist {A B C : E} (hBA : B ≠ A) (hBC : B ≠ C) (v : E) :
    HasDerivAt (fun s : ℝ ↦ dist (B + s • v) A + dist (B + s • v) C)
      ⟪(1 / ‖B - A‖) • (B - A) + (1 / ‖B - C‖) • (B - C), v⟫ 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ B + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add B
  have hF :
      HasFDerivAt (fun x : E ↦ dist x A + dist x C)
        (innerSL ℝ ((1 / ‖B - A‖) • (B - A) + (1 / ‖B - C‖) • (B - C)))
        ((fun s : ℝ ↦ B + s • v) 0) := by
    simpa using hasFDerivAt_dist_add_dist hBA hBC
  simpa only [Function.comp_def, innerSL_apply_apply] using hF.comp_hasDerivAt (0 : ℝ) hline

/-- **Focal Ellipse Optical Property (scaled exterior bisector)**: for `B ≠ A`, `B ≠ C`, and any
`c : ℝ`, the sum of focal distances `s ↦ dist (B + s • (c • u)) A + dist (B + s • (c • u)) C` has
derivative `0` at `s = 0` for `u = (1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C)`. -/
theorem hasDerivAt_dist_add_dist_smul_sub_unit {A B C : E} (hBA : B ≠ A) (hBC : B ≠ C) (c : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        dist (B + s • (c • ((1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C)))) A +
        dist (B + s • (c • ((1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C)))) C)
      0 0 := by
  set e₁ : E := (1 / ‖B - A‖) • (B - A); set e₂ : E := (1 / ‖B - C‖) • (B - C)
  have hunit : ∀ {w : E}, w ≠ 0 → ‖(1 / ‖w‖) • w‖ = 1 := fun {w} hw ↦ by
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']
  have horth : ⟪e₁ + e₂, c • (e₁ - e₂)⟫ = 0 := by
    rw [real_inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunit (sub_ne_zero.mpr hBA),
      hunit (sub_ne_zero.mpr hBC), real_inner_comm e₂ e₁]
    ring
  have hd := hasDerivAt_dist_add_dist hBA hBC (c • (e₁ - e₂))
  rwa [horth] at hd

/-- **Focal Ellipse Optical Property**: for `B ≠ A` and `B ≠ C`, the sum of focal distances
`s ↦ dist (B + s • u) A + dist (B + s • u) C` is stationary at `s = 0` along
`u = (1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C)`. -/
theorem hasDerivAt_dist_add_dist_sub_unit {A B C : E} (hBA : B ≠ A) (hBC : B ≠ C) :
    HasDerivAt
      (fun s : ℝ ↦
        dist (B + s • ((1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C))) A +
        dist (B + s • ((1 / ‖B - A‖) • (B - A) - (1 / ‖B - C‖) • (B - C))) C)
      0 0 := by
  simpa [one_smul] using hasDerivAt_dist_add_dist_smul_sub_unit hBA hBC 1

/-- Exterior bisector norm identity: for unit vectors `e₁, e₂`,
`‖(1 / 2) • (e₁ - e₂)‖ = sin (angle e₁ e₂ / 2)`. -/
theorem norm_half_smul_sub_eq_sin_half_angle {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) :
    ‖(1 / 2 : ℝ) • (e₁ - e₂)‖ = Real.sin (InnerProductGeometry.angle e₁ e₂ / 2) := by
  set θ := InnerProductGeometry.angle e₁ e₂
  have hθ0 := InnerProductGeometry.angle_nonneg e₁ e₂
  have hθπ := InnerProductGeometry.angle_le_pi e₁ e₂
  have hcos : Real.cos θ = ⟪e₁, e₂⟫ := by
    simpa [θ, he₁, he₂] using InnerProductGeometry.cos_angle e₁ e₂
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖(1 / 2 : ℝ) • (e₁ - e₂)‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
      norm_sub_sq_real, he₁, he₂, ← hcos, Real.sin_sq_eq_half_sub,
      show 2 * (θ / 2) = θ by ring]
    ring
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • (e₁ - e₂))]

/-- Interior bisector norm identity: for unit vectors `e₁, e₂`,
`‖(1 / 2) • (e₁ + e₂)‖ = cos (angle e₁ e₂ / 2)`. -/
theorem norm_half_smul_add_eq_cos_half_angle {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) :
    ‖(1 / 2 : ℝ) • (e₁ + e₂)‖ = Real.cos (InnerProductGeometry.angle e₁ e₂ / 2) := by
  set θ := InnerProductGeometry.angle e₁ e₂
  have hθ0 := InnerProductGeometry.angle_nonneg e₁ e₂
  have hθπ := InnerProductGeometry.angle_le_pi e₁ e₂
  have hcos : Real.cos θ = ⟪e₁, e₂⟫ := by
    simpa [θ, he₁, he₂] using InnerProductGeometry.cos_angle e₁ e₂
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : ‖(1 / 2 : ℝ) • (e₁ + e₂)‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
      norm_add_sq_real, he₁, he₂, ← hcos, Real.cos_sq, show 2 * (θ / 2) = θ by ring]
    ring
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • (e₁ + e₂))]

end FocalEllipseOptics

section TriangleCotExtremality

/-- The open simplex of interior angle triples `(α, β, γ)` of nondegenerate Euclidean triangles. -/
def triangleAngleSimplex : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = Real.pi}

@[simp, grind =]
theorem mem_triangleAngleSimplex_iff {p : ℝ × ℝ × ℝ} :
    p ∈ triangleAngleSimplex ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = Real.pi :=
  Iff.rfl

/-- Sum of half-angle cotangents `cot(α/2) + cot(β/2) + cot(γ/2)`. -/
noncomputable def cotHalfSum (α β γ : ℝ) : ℝ :=
  Real.cot (α / 2) + Real.cot (β / 2) + Real.cot (γ / 2)

/-- Unfolding identity for `cotHalfSum`. -/
theorem cotHalfSum_def (α β γ : ℝ) :
    cotHalfSum α β γ = Real.cot (α / 2) + Real.cot (β / 2) + Real.cot (γ / 2) :=
  rfl

private lemma cot_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi / 2) :
    0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))

/-- Half-angle cotangent sum-to-product identity on `triangleAngleSimplex`:
`cot(α/2) + cot(β/2) + cot(γ/2) = cot(α/2) * cot(β/2) * cot(γ/2)`. -/
theorem cot_half_sum_eq_prod {α β γ : ℝ} (h : (α, β, γ) ∈ triangleAngleSimplex) :
    Real.cot (α / 2) + Real.cot (β / 2) + Real.cot (γ / 2) =
      Real.cot (α / 2) * Real.cot (β / 2) * Real.cot (γ / 2) := by
  rcases h with ⟨hα, hβ, hγ, hsum⟩
  dsimp only at hα hβ hγ hsum
  have hsα : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsγ : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  field_simp [hsα.ne', hsβ.ne', hsγ.ne']
  rw [show γ / 2 = Real.pi / 2 - (α / 2 + β / 2) by linarith,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_add, Real.cos_add]
  ring

private lemma cotHalfSum_cube_nonneg {α β γ : ℝ} (h : (α, β, γ) ∈ triangleAngleSimplex) :
    0 < cotHalfSum α β γ ∧
      0 ≤ cotHalfSum α β γ ^ 3 - 27 * cotHalfSum α β γ ∧
      (cotHalfSum α β γ ^ 3 - 27 * cotHalfSum α β γ = 0 →
        Real.cot (α / 2) = Real.cot (β / 2) ∧ Real.cot (β / 2) = Real.cot (γ / 2)) := by
  rcases h with ⟨hα, hβ, hγ, hsum⟩; dsimp only at hα hβ hγ hsum
  set x := Real.cot (α / 2); set y := Real.cot (β / 2); set z := Real.cot (γ / 2)
  have hx : 0 < x := cot_pos_of_mem_Ioo_pi_div_two (by linarith) (by linarith)
  have hy : 0 < y := cot_pos_of_mem_Ioo_pi_div_two (by linarith) (by linarith)
  have hz : 0 < z := cot_pos_of_mem_Ioo_pi_div_two (by linarith) (by linarith)
  have hprod : x + y + z = x * y * z := cot_half_sum_eq_prod ⟨hα, hβ, hγ, hsum⟩
  have hid :
      (x + y + z) ^ 3 - 27 * (x + y + z) =
        (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
          3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
    calc
      (x + y + z) ^ 3 - 27 * (x + y + z) = (x + y + z) ^ 3 - 27 * (x * y * z) := by rw [hprod]
      _ = _ := by ring
  have h1 : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
  have h2 : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by positivity
  refine ⟨by change 0 < x + y + z; linarith, ?_, fun h0 ↦ ?_⟩
  · change 0 ≤ (x + y + z) ^ 3 - 27 * (x + y + z); rw [hid]; nlinarith
  change (x + y + z) ^ 3 - 27 * (x + y + z) = 0 at h0
  rw [hid] at h0
  have hsq0 : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)],
    by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]⟩

/-- Global equilateral lower bound on `triangleAngleSimplex`: `3 * √3 ≤ cotHalfSum α β γ`. -/
theorem three_mul_sqrt_three_le_cotHalfSum {α β γ : ℝ}
    (h : (α, β, γ) ∈ triangleAngleSimplex) : 3 * √3 ≤ cotHalfSum α β γ := by
  obtain ⟨hS, hcub, _⟩ := cotHalfSum_cube_nonneg h
  have hsq : 27 ≤ cotHalfSum α β γ ^ 2 := by
    have hfac : 0 ≤ cotHalfSum α β γ * (cotHalfSum α β γ ^ 2 - 27) := by nlinarith
    nlinarith [mul_nonneg_iff_of_pos_left hS |>.mp hfac]
  have h3 : (3 * √3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3pos : 0 ≤ 3 * √3 := by positivity
  nlinarith

/-- Sharp equality characterization on `triangleAngleSimplex`: `cotHalfSum α β γ = 3 * √3` if and
only if `α = π / 3 ∧ β = π / 3 ∧ γ = π / 3`. -/
theorem cotHalfSum_eq_three_mul_sqrt_three_iff {α β γ : ℝ}
    (h : (α, β, γ) ∈ triangleAngleSimplex) :
    cotHalfSum α β γ = 3 * √3 ↔ α = Real.pi / 3 ∧ β = Real.pi / 3 ∧ γ = Real.pi / 3 := by
  constructor
  · intro heq
    obtain ⟨_, _, hzero⟩ := cotHalfSum_cube_nonneg h
    rcases h with ⟨hα, hβ, hγ, hsum⟩; dsimp only at hα hβ hγ hsum
    have h3 : (3 * √3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have ⟨hxy, hyz⟩ := hzero (by
      rw [heq, show (3 * √3) ^ 3 = (3 * √3) ^ 2 * (3 * √3) by ring, h3]; ring)
    have hinj := Real.strictAntiOn_cot.injOn
    have hαβ := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
    have hβγ := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hyz
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cotHalfSum_def, show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring

private lemma lower_bound_of_cot_le (θ c : ℝ) (h0 : 0 < θ) (hcot : Real.cot θ ≤ c) :
    min (Real.pi / 4) (1 / (2 * max c 1)) ≤ θ := by
  by_cases hle : θ ≤ Real.pi / 4
  · refine le_trans (min_le_right _ _) ?_
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨h0.le, by linarith⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
      have hsqrt2 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [Real.cos_pi_div_four] at h1; linarith
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin θ ≤ θ := (Real.sin_lt h0).le
    have hM_pos : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    have hcot_ge : 1 / (2 * θ) ≤ Real.cot θ := by
      rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ (by positivity) hsin_pos]; nlinarith
    have h1 : 1 / (2 * θ) ≤ max c 1 := le_trans hcot_ge (le_trans hcot (le_max_left c 1))
    rw [div_le_iff₀ (by positivity)] at h1 ⊢; linarith
  · exact le_trans (min_le_left _ _) (le_of_not_ge hle)

private lemma cotHalfSum_sublevel_compact_ambient (c : ℝ) :
    ∃ K : Set (ℝ × ℝ × ℝ),
      IsCompact K ∧ K ⊆ triangleAngleSimplex ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ cotHalfSum p.1 p.2.1 p.2.2) K ∧
      {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 ≤ c} ⊆ K := by
  set δ : ℝ := min (Real.pi / 4) (1 / (2 * max c 1))
  have hM : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set I : Set ℝ := Set.Icc (2 * δ) (Real.pi - 2 * δ)
  set K : Set (ℝ × ℝ × ℝ) :=
    (I ×ˢ (I ×ˢ I)) ∩ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = Real.pi}
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right <|
      isClosed_eq ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)) continuous_const
  have hK_sub : K ⊆ triangleAngleSimplex := by
    rintro ⟨α, β, γ⟩ ⟨⟨hα, hβ, hγ⟩, hsum⟩
    exact ⟨lt_of_lt_of_le (by linarith) hα.1, lt_of_lt_of_le (by linarith) hβ.1,
      lt_of_lt_of_le (by linarith) hγ.1, hsum⟩
  have hterm :
      ∀ (g : ℝ × ℝ × ℝ → ℝ), Continuous g → (∀ p ∈ K, 0 < g p ∧ g p < Real.pi) →
        ContinuousOn (fun p ↦ Real.cot (g p / 2)) K := fun g hg hrange ↦ by
    rw [show (fun p ↦ Real.cot (g p / 2)) = fun p ↦ Real.cos (g p / 2) / Real.sin (g p / 2) from
      funext fun p ↦ Real.cot_eq_cos_div_sin _]
    exact ContinuousOn.div (Real.continuous_cos.comp (hg.div_const 2)).continuousOn
      (Real.continuous_sin.comp (hg.div_const 2)).continuousOn fun p hp ↦
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hrange p hp).1])
          (by linarith [(hrange p hp).2, Real.pi_pos])).ne'
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ cotHalfSum p.1 p.2.1 p.2.2) K :=
    ((hterm (fun p ↦ p.1) continuous_fst fun p hp ↦
        ⟨lt_of_lt_of_le (by linarith) hp.1.1.1, lt_of_le_of_lt hp.1.1.2 (by linarith)⟩).add
      (hterm (fun p ↦ p.2.1) (continuous_fst.comp continuous_snd) fun p hp ↦
        ⟨lt_of_lt_of_le (by linarith) hp.1.2.1.1, lt_of_le_of_lt hp.1.2.1.2 (by linarith)⟩)).add
      (hterm (fun p ↦ p.2.2) (continuous_snd.comp continuous_snd) fun p hp ↦
        ⟨lt_of_lt_of_le (by linarith) hp.1.2.2.1, lt_of_le_of_lt hp.1.2.2.2 (by linarith)⟩)
  have hsub_K : {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 ≤ c} ⊆ K := by
    rintro ⟨α, β, γ⟩ ⟨⟨hα, hβ, hγ, hsum⟩, hle⟩
    dsimp only at hα hβ hγ hsum hle
    have hcα := cot_pos_of_mem_Ioo_pi_div_two (θ := α / 2) (by linarith) (by linarith)
    have hcβ := cot_pos_of_mem_Ioo_pi_div_two (θ := β / 2) (by linarith) (by linarith)
    have hcγ := cot_pos_of_mem_Ioo_pi_div_two (θ := γ / 2) (by linarith) (by linarith)
    rw [cotHalfSum_def] at hle
    have hα_lb := lower_bound_of_cot_le (α / 2) c (by linarith) (by linarith)
    have hβ_lb := lower_bound_of_cot_le (β / 2) c (by linarith) (by linarith)
    have hγ_lb := lower_bound_of_cot_le (γ / 2) c (by linarith) (by linarith)
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      hsum⟩
  exact ⟨K, hK_compact, hK_sub, hK_cont, hsub_K⟩

/-- Every sublevel set `{p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 ≤ c}` is compact
in `ℝ × ℝ × ℝ`. -/
theorem isCompact_cotHalfSum_sublevel (c : ℝ) :
    IsCompact {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 ≤ c} := by
  obtain ⟨K, hK_compact, hK_sub, hK_cont, hsub_K⟩ := cotHalfSum_sublevel_compact_ambient c
  rw [show {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 ≤ c} =
      K ∩ (fun p : ℝ × ℝ × ℝ ↦ cotHalfSum p.1 p.2.1 p.2.2) ⁻¹' Set.Iic c from
    Set.ext fun p ↦ ⟨fun hp ↦ ⟨hsub_K hp, hp.2⟩, fun ⟨hpK, hple⟩ ↦ ⟨hK_sub hpK, hple⟩⟩]
  exact hK_compact.of_isClosed_subset
    (hK_cont.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_Iic) Set.inter_subset_left

/-- Every level set `{p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 = c}` is compact in
`ℝ × ℝ × ℝ`. -/
theorem isCompact_cotHalfSum_level (c : ℝ) :
    IsCompact {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 = c} := by
  obtain ⟨K, hK_compact, hK_sub, hK_cont, hsub_K⟩ := cotHalfSum_sublevel_compact_ambient c
  rw [show {p ∈ triangleAngleSimplex | cotHalfSum p.1 p.2.1 p.2.2 = c} =
      K ∩ (fun p : ℝ × ℝ × ℝ ↦ cotHalfSum p.1 p.2.1 p.2.2) ⁻¹' {c} from
    Set.ext fun p ↦ ⟨fun hp ↦ ⟨hsub_K ⟨hp.1, le_of_eq hp.2⟩, hp.2⟩,
      fun ⟨hpK, hpeq⟩ ↦ ⟨hK_sub hpK, hpeq⟩⟩]
  exact hK_compact.of_isClosed_subset
    (hK_cont.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_singleton)
    Set.inter_subset_left

/-- Partial derivative of `(α, β) ↦ cotHalfSum α β (π - α - β)` with respect to `α` on
`0 < α, 0 < β, α + β < π`. -/
theorem hasDerivAt_cotHalfSum_fst {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β < Real.pi) :
    HasDerivAt (fun α' ↦ cotHalfSum α' β (Real.pi - α' - β))
      (-(1 / (2 * Real.sin (α / 2) ^ 2)) +
        1 / (2 * Real.sin ((Real.pi - α - β) / 2) ^ 2)) α := by
  have hsα : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsγ : Real.sin ((Real.pi - α - β) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h1 : HasDerivAt (fun α' : ℝ ↦ Real.cot (α' / 2))
      (-(Real.sin (α / 2) ^ 2)⁻¹ * (1 / 2)) α := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cot hsα).comp α ((hasDerivAt_id α).div_const 2)
  have h3_inner : HasDerivAt (fun α' : ℝ ↦ (Real.pi - α' - β) / 2) (-(1 / 2)) α :=
    ((((hasDerivAt_id α).const_sub Real.pi).sub_const β).div_const 2).congr_deriv (by ring)
  have h3 : HasDerivAt (fun α' : ℝ ↦ Real.cot ((Real.pi - α' - β) / 2))
      (-(Real.sin ((Real.pi - α - β) / 2) ^ 2)⁻¹ * (-(1 / 2))) α := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cot hsγ).comp α h3_inner
  exact ((h1.add (hasDerivAt_const α (Real.cot (β / 2)))).add h3).congr_deriv (by
    simp only [← one_div]; ring)

/-- Partial derivative of `(α, β) ↦ cotHalfSum α β (π - α - β)` with respect to `β` on
`0 < α, 0 < β, α + β < π`. -/
theorem hasDerivAt_cotHalfSum_snd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β < Real.pi) :
    HasDerivAt (fun β' ↦ cotHalfSum α β' (Real.pi - α - β'))
      (-(1 / (2 * Real.sin (β / 2) ^ 2)) +
        1 / (2 * Real.sin ((Real.pi - α - β) / 2) ^ 2)) β := by
  have hcomm :
      (fun β' ↦ cotHalfSum α β' (Real.pi - α - β')) =
        fun β' ↦ cotHalfSum β' α (Real.pi - β' - α) := by
    funext β'; simp only [cotHalfSum_def]; congr 1
    · ring
    · congr 1; ring
  rw [hcomm]
  exact (hasDerivAt_cotHalfSum_fst hβ hα (by linarith)).congr_deriv (by
    rw [show Real.pi - β - α = Real.pi - α - β by ring])

/-- Uniqueness of the equilateral critical point: on `{(α, β) | 0 < α ∧ 0 < β ∧ α + β < π}`,
both coordinate partial derivatives of `cotHalfSum α β (π - α - β)` vanish if and only if
`α = π / 3 ∧ β = π / 3`. -/
theorem cotHalfSum_critical_point_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β < Real.pi) :
    deriv (fun α' ↦ cotHalfSum α' β (Real.pi - α' - β)) α = 0 ∧
      deriv (fun β' ↦ cotHalfSum α β' (Real.pi - α - β')) β = 0 ↔
      α = Real.pi / 3 ∧ β = Real.pi / 3 := by
  rw [(hasDerivAt_cotHalfSum_fst hα hβ hsum).deriv,
    (hasDerivAt_cotHalfSum_snd hα hβ hsum).deriv]
  set γ : ℝ := Real.pi - α - β
  have hγ : 0 < γ := by linarith
  have hsin_eq :
      ∀ {u v : ℝ}, 0 < u → u < Real.pi → 0 < v → v < Real.pi →
        (-(1 / (2 * Real.sin (u / 2) ^ 2)) + 1 / (2 * Real.sin (v / 2) ^ 2) = 0 ↔ u = v) := by
    intro u v hu0 huπ hv0 hvπ
    have hsu : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsv : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ring⟩
    have h1 : 1 / (2 * Real.sin (u / 2) ^ 2) = 1 / (2 * Real.sin (v / 2) ^ 2) := by linarith
    have h2 : 2 * Real.sin (u / 2) ^ 2 = 2 * Real.sin (v / 2) ^ 2 := by
      simpa using congrArg Inv.inv h1
    have hsin : Real.sin (u / 2) = Real.sin (v / 2) := by nlinarith
    have hhalf := Real.strictMonoOn_sin.injOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsin
    linarith
  rw [hsin_eq hα (by linarith) hγ (by linarith), hsin_eq hβ (by linarith) hγ (by linarith)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩⟩

end TriangleCotExtremality

section Witnesses

/-- The equilateral angle triple `(π/3, π/3, π/3)` lies in `triangleAngleSimplex`. -/
theorem equilateral_mem_triangleAngleSimplex :
    (Real.pi / 3, Real.pi / 3, Real.pi / 3) ∈ triangleAngleSimplex :=
  ⟨by positivity, by positivity, by positivity, by ring⟩

/-- The equilateral triple `(π/3, π/3, π/3)` achieves the global minimum `3 * √3`. -/
theorem cotHalfSum_equilateral :
    cotHalfSum (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) = 3 * √3 :=
  (cotHalfSum_eq_three_mul_sqrt_three_iff equilateral_mem_triangleAngleSimplex).mpr ⟨rfl, rfl, rfl⟩

/-- The right-isosceles angle triple `(π/2, π/4, π/4)` lies in `triangleAngleSimplex`. -/
theorem rightIsosceles_mem_triangleAngleSimplex :
    (Real.pi / 2, Real.pi / 4, Real.pi / 4) ∈ triangleAngleSimplex :=
  ⟨by positivity, by positivity, by positivity, by ring⟩

/-- The right-isosceles triple `(π/2, π/4, π/4)` strictly exceeds `3 * √3`. -/
theorem three_mul_sqrt_three_lt_cotHalfSum_rightIsosceles :
    3 * √3 < cotHalfSum (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) := by
  have hle := three_mul_sqrt_three_le_cotHalfSum rightIsosceles_mem_triangleAngleSimplex
  have hne : cotHalfSum (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) ≠ 3 * √3 := fun heq ↦ by
    have h :=
      (cotHalfSum_eq_three_mul_sqrt_three_iff rightIsosceles_mem_triangleAngleSimplex).mp heq
    linarith [h.1, Real.pi_pos]
  exact lt_of_le_of_ne hle hne.symm

/-- Non-membership witness: `(0, π/2, π/2)` does not lie in `triangleAngleSimplex`. -/
theorem degenerate_notMem_triangleAngleSimplex :
    (0, Real.pi / 2, Real.pi / 2) ∉ triangleAngleSimplex := by
  simp [triangleAngleSimplex]

/-- Sharpness witness in `EuclideanSpace ℝ (Fin 2)`: radial projection onto the unit circle
contracts `x = (2, 0)` and `y = (0, 2)` by the exact factor `r / d = 1 / 2`. -/
theorem sphereRadialProj_contraction_witness_fin2 :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      dist x 0 = 2 ∧ dist y 0 = 2 ∧
      dist (sphereRadialProj 0 1 x) (sphereRadialProj 0 1 y) = (1 / 2 : ℝ) * dist x y ∧
      dist x y = 2 * √2 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hx_norm : ‖x‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
  have hy_norm : ‖y‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [y, Fin.sum_univ_two]
  have hxy_dist : dist x y = 2 * √2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, x, y, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hval : ((2 - 0 : ℝ) ^ 2 + (0 - 2 : ℝ) ^ 2) = 2 ^ 2 * 2 := by norm_num
    change √((2 - 0 : ℝ) ^ 2 + (0 - 2 : ℝ) ^ 2) = 2 * √2
    rw [hval, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨x, y, by simpa [dist_zero_right] using hx_norm,
    by simpa [dist_zero_right] using hy_norm, ?_, hxy_dist⟩
  rw [sphereRadialProj_def, sphereRadialProj_def, sub_zero, sub_zero, zero_add, zero_add,
    hx_norm, hy_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), dist_eq_norm]

end Witnesses

end EuclideanGeometry
