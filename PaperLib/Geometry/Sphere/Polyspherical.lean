module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Inductive Sphere Splitting and Polyspherical Coordinates

This module formalizes inductive sphere splitting (spherical joins) and standard Vilenkin–Klimyk
polyspherical coordinates on the unit `n`-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`.

Following the classical recursive decomposition (Vilenkin & Klimyk, *Representation of Lie Groups
and Special Functions, Vol. 2*, 1993), splitting `ℝ^(m + k) ≅ ℝ^m × ℝ^k` sends unit vectors
`w ∈ S^(m - 1)`, `z ∈ S^(k - 1)`, and `θ ∈ ℝ` to `(cos θ · w, sin θ · z) ∈ S^(m + k - 1)`.
Iterating one coordinate at a time yields the standard `n`-parameter polyspherical coordinate map
`θ ↦ polysphericalCoord n θ` on `ℝ^(n + 1)` and its restriction `polysphericalSphere n` to `S^n`,
whose hemispherical image over `[0, π)^n` covers every antipodal pair `{x, -x}` and whose
extension to `[0, π)^(n - 1) × [0, 2π)` is surjective onto `S^n` for `n ≥ 1`.

## Main declarations

* `Geometry.Sphere.polysphericalJoinVec`, `Geometry.Sphere.polysphericalJoin`: inductive sphere
  splitting `(w, z, θ) ↦ (cos θ · w, sin θ · z)` on Euclidean spaces and unit spheres, with
  `Geometry.Sphere.norm_polysphericalJoinVec` and surjectivity
  `Geometry.Sphere.surjective_polysphericalJoin` over `θ ∈ [0, π / 2]`.
* `Geometry.Sphere.polysphericalCoord`, `Geometry.Sphere.polysphericalSphere`: standard
  Vilenkin–Klimyk polyspherical parametrization on `ℝ^(n + 1)` and `S^n`, with explicit coordinate
  formulas, recursive relation `Geometry.Sphere.polysphericalCoord_succ`, and unit-norm identity
  `Geometry.Sphere.norm_polysphericalCoord`.
* `Geometry.Sphere.posAngleBox`, `Geometry.Sphere.fullAngleBox`: positive-angle box `[0, π)^n`
  and full-sphere angle box `[0, π)^(n - 1) × [0, 2π)`.
* `Geometry.Sphere.hemi_or_neg_mem_image_posAngleBox`,
  `Geometry.Sphere.surjective_polysphericalSphere_fullAngleBox`: hemispherical covering of
  antipodal pairs by `posAngleBox n` and surjectivity of `polysphericalSphere n` on
  `fullAngleBox n` for `n ≥ 1`.
* `Geometry.Sphere.polysphericalCoord_finTwo_witness`,
  `Geometry.Sphere.hemi_not_surjective_finOne_witness`,
  `Geometry.Sphere.not_surjective_polysphericalSphere_zero`: concrete `S²` coordinate witness and
  sharpness counterexamples on `S¹` and `S⁰`.

## References

* Daniel Livschitz, Weiqing Gu, *The LG Fibration*, arXiv:2212.02029 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Geometry.Sphere

/-! ### Private Helpers -/

private noncomputable def unitNormalize {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  if hy : y = 0 then ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩

private lemma norm_smul_unitNormalize {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ • (unitNormalize hd y : EuclideanSpace ℝ (Fin d)) = y := by
  by_cases hy : y = 0
  · simp [unitNormalize, hy]
  · simp [unitNormalize, hy, smul_smul]

private noncomputable def initVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.castSucc)

private lemma norm_sq_initVec_add_last (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖initVec n x‖ ^ 2 + (x (Fin.last n)) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [initVec]

private lemma prod_Ioi_castSucc {n : ℕ} (k : Fin n) (f : Fin (n + 1) → ℝ) :
    (∏ m ∈ Finset.Ioi k.castSucc, f m) =
      (∏ ℓ ∈ Finset.Ioi k, f ℓ.castSucc) * f (Fin.last n) := by
  have hset : Finset.Ioi k.castSucc =
      insert (Fin.last n) ((Finset.Ioi k).map Fin.castSuccEmb) := by
    ext m
    refine Fin.lastCases ?_ (fun j ↦ ?_) m
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.le_last]
  have hnot : Fin.last n ∉ (Finset.Ioi k).map Fin.castSuccEmb := by simp
  rw [hset, Finset.prod_insert hnot, Finset.prod_map, mul_comm]
  rfl

/-! ### Inductive Sphere Splitting -/

/-- Inductive sphere join on Euclidean vectors, sending `(w, z, θ)` to `(cos θ · w, sin θ · z)`.
-/
noncomputable def polysphericalJoinVec {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) : EuclideanSpace ℝ (Fin (m + k)) :=
  (EuclideanSpace.equiv (Fin (m + k)) ℝ).symm <|
    Fin.addCases (fun i ↦ Real.cos θ * w i) (fun j ↦ Real.sin θ * z j)

/-- Definitional unfolding of `Geometry.Sphere.polysphericalJoinVec`. -/
theorem polysphericalJoinVec_def {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) :
    polysphericalJoinVec w z θ =
      (EuclideanSpace.equiv (Fin (m + k)) ℝ).symm
        (Fin.addCases (fun i ↦ Real.cos θ * w i) (fun j ↦ Real.sin θ * z j)) := by rfl

/-- Coordinate evaluation of `Geometry.Sphere.polysphericalJoinVec`. -/
@[simp, grind =]
theorem polysphericalJoinVec_apply {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) (i : Fin (m + k)) :
    polysphericalJoinVec w z θ i =
      Fin.addCases (fun a ↦ Real.cos θ * w a) (fun b ↦ Real.sin θ * z b) i := by rfl

/-- Left-block coordinate evaluation of `Geometry.Sphere.polysphericalJoinVec`. -/
theorem polysphericalJoinVec_castAdd {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) (i : Fin m) :
    polysphericalJoinVec w z θ (Fin.castAdd k i) = Real.cos θ * w i := by simp

/-- Right-block coordinate evaluation of `Geometry.Sphere.polysphericalJoinVec`. -/
theorem polysphericalJoinVec_natAdd {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) (j : Fin k) :
    polysphericalJoinVec w z θ (Fin.natAdd m j) = Real.sin θ * z j := by simp

/-- Shifting the join angle by `π` negates `Geometry.Sphere.polysphericalJoinVec`. -/
theorem polysphericalJoinVec_add_pi {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) :
    polysphericalJoinVec w z (θ + Real.pi) = -polysphericalJoinVec w z θ := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Squared Euclidean norm of `Geometry.Sphere.polysphericalJoinVec`. -/
theorem norm_sq_polysphericalJoinVec {m k : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) (θ : ℝ) :
    ‖polysphericalJoinVec w z θ‖ ^ 2 =
      Real.cos θ ^ 2 * ‖w‖ ^ 2 + Real.sin θ ^ 2 * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp [mul_pow, Finset.mul_sum]

/-- The spherical join of two unit vectors has unit norm. -/
theorem norm_polysphericalJoinVec {m k : ℕ} {w : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (θ : ℝ) :
    ‖polysphericalJoinVec w z θ‖ = 1 := by
  have hsq : ‖polysphericalJoinVec w z θ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_polysphericalJoinVec, hw, hz]; simp
  nlinarith [norm_nonneg (polysphericalJoinVec w z θ)]

/-- The spherical join of points on unit spheres lies on the unit sphere in `ℝ^(m + k)`. -/
theorem polysphericalJoinVec_mem_sphere {m k : ℕ} {w : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin k)}
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (θ : ℝ) :
    polysphericalJoinVec w z θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hw hz ⊢
  exact norm_polysphericalJoinVec hw hz θ

/-- Inductive sphere join on unit spheres, sending `(w, z, θ)` to `(cos θ · w, sin θ · z)`. -/
noncomputable def polysphericalJoin {m k : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 :=
  ⟨polysphericalJoinVec (w : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin k)) θ,
    polysphericalJoinVec_mem_sphere w.property z.property θ⟩

/-- Definitional unfolding of `Geometry.Sphere.polysphericalJoin`. -/
theorem polysphericalJoin_def {m k : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (θ : ℝ) :
    polysphericalJoin w z θ =
      ⟨polysphericalJoinVec (w : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin k)) θ,
        polysphericalJoinVec_mem_sphere w.property z.property θ⟩ := by rfl

/-- Ambient coercion of `Geometry.Sphere.polysphericalJoin` agrees with
`Geometry.Sphere.polysphericalJoinVec`. -/
@[simp, grind =]
theorem coe_polysphericalJoin {m k : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (θ : ℝ) :
    (polysphericalJoin w z θ : EuclideanSpace ℝ (Fin (m + k))) =
      polysphericalJoinVec (w : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin k)) θ := by
  rfl

/-- Shifting the join angle by `π` negates `Geometry.Sphere.polysphericalJoin`. -/
theorem polysphericalJoin_add_pi {m k : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (θ : ℝ) :
    polysphericalJoin w z (θ + Real.pi) = -polysphericalJoin w z θ := by
  ext1; exact polysphericalJoinVec_add_pi _ _ θ

/-- Surjectivity of `Geometry.Sphere.polysphericalJoin` with angle `θ ∈ [0, π / 2]` whenever
`1 ≤ m` and `1 ≤ k`. -/
theorem surjective_polysphericalJoin {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1) :
    ∃ w z, ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), polysphericalJoin w z θ = x := by
  let xv : EuclideanSpace ℝ (Fin (m + k)) := x
  let u : EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ xv (Fin.castAdd k i))
  let v : EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ xv (Fin.natAdd m j))
  have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    have hx : ‖xv‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hxsq : ∑ i : Fin (m + k), ‖xv i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
    rw [← hxsq, Fin.sum_univ_add]; rfl
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have hθ_mem : Real.arccos ‖u‖ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (norm_nonneg u)⟩
  have hcos : Real.cos (Real.arccos ‖u‖) = ‖u‖ :=
    Real.cos_arccos (by linarith [norm_nonneg u]) hu_le
  have hsin : Real.sin (Real.arccos ‖u‖) = ‖v‖ := by
    rw [Real.sin_arccos, show 1 - ‖u‖ ^ 2 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg v)]
  refine ⟨unitNormalize hm u, unitNormalize hk v, Real.arccos ‖u‖, hθ_mem, ?_⟩
  ext1; ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [coe_polysphericalJoin, polysphericalJoinVec_castAdd, hcos]
    simpa [u, xv] using congrArg (fun q : EuclideanSpace ℝ (Fin m) ↦ q a)
      (norm_smul_unitNormalize hm u)
  · rw [coe_polysphericalJoin, polysphericalJoinVec_natAdd, hsin]
    simpa [v, xv] using congrArg (fun q : EuclideanSpace ℝ (Fin k) ↦ q b)
      (norm_smul_unitNormalize hk v)

/-- Surjectivity of `Geometry.Sphere.polysphericalJoin` with angle `θ ∈ [0, 2π)` whenever
`1 ≤ m` and `1 ≤ k`. -/
theorem surjective_polysphericalJoin_Ico {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1) :
    ∃ w z, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), polysphericalJoin w z θ = x := by
  obtain ⟨w, z, θ, hθ, rfl⟩ := surjective_polysphericalJoin hm hk x
  exact ⟨w, z, θ, ⟨hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩, rfl⟩

/-- The unit sphere in `EuclideanSpace ℝ (Fin 0)` is empty, showing necessity of `1 ≤ m, k` in
`Geometry.Sphere.surjective_polysphericalJoin`. -/
theorem isEmpty_sphere_fin_zero : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  refine ⟨fun x ↦ ?_⟩
  have h := mem_sphere_zero_iff_norm.1 x.property
  rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
  norm_num at h

/-! ### Standard Vilenkin–Klimyk Polyspherical Coordinates -/

/-- Standard Vilenkin–Klimyk polyspherical coordinate map `Fin n → ℝ` into `ℝ^(n + 1)`. -/
noncomputable def polysphericalCoord (n : ℕ) (θ : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm <|
    Fin.cases (∏ k : Fin n, Real.cos (θ k))
      (fun k ↦ Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ))

/-- Definitional unfolding of `Geometry.Sphere.polysphericalCoord`. -/
theorem polysphericalCoord_def (n : ℕ) (θ : Fin n → ℝ) :
    polysphericalCoord n θ =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (Fin.cases (∏ k : Fin n, Real.cos (θ k))
          (fun k ↦ Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ))) := by rfl

/-- Coordinate evaluation of `Geometry.Sphere.polysphericalCoord`. -/
@[simp, grind =]
theorem polysphericalCoord_apply (n : ℕ) (θ : Fin n → ℝ) (i : Fin (n + 1)) :
    polysphericalCoord n θ i =
      Fin.cases (∏ k : Fin n, Real.cos (θ k))
        (fun k ↦ Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) i := by rfl

/-- Zero-th coordinate of `Geometry.Sphere.polysphericalCoord`. -/
theorem polysphericalCoord_zero (n : ℕ) (θ : Fin n → ℝ) :
    polysphericalCoord n θ 0 = ∏ k : Fin n, Real.cos (θ k) := by simp

/-- Successor coordinate of `Geometry.Sphere.polysphericalCoord`. -/
theorem polysphericalCoord_succ_index {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    polysphericalCoord n θ k.succ =
      Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ) := by simp

/-- Base dimension `n = 0` evaluation of `Geometry.Sphere.polysphericalCoord`. -/
theorem polysphericalCoord_zero_dim (θ : Fin 0 → ℝ) : polysphericalCoord 0 θ 0 = 1 := by simp

/-- Inductive sphere-splitting relation for `Geometry.Sphere.polysphericalCoord`:
`polysphericalCoord (n + 1) θ` equals the spherical join of `polysphericalCoord n (Fin.init θ)`
with `(1 : ℝ) ∈ S⁰` at the last angle `θ (Fin.last n)`. -/
theorem polysphericalCoord_succ (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    polysphericalCoord (n + 1) θ =
      polysphericalJoinVec (polysphericalCoord n (Fin.init θ))
        (EuclideanSpace.single (0 : Fin 1) 1) (θ (Fin.last n)) := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · change polysphericalCoord (n + 1) θ 0 =
      polysphericalJoinVec (polysphericalCoord n (Fin.init θ))
        (EuclideanSpace.single (0 : Fin 1) 1) (θ (Fin.last n)) (Fin.castAdd 1 0)
    rw [polysphericalCoord_zero, polysphericalJoinVec_castAdd, polysphericalCoord_zero,
      Fin.prod_univ_castSucc, mul_comm]; rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [polysphericalCoord_succ_index, show (Fin.last n).succ = Fin.natAdd (n + 1) 0 from
        Fin.ext (by simp), polysphericalJoinVec_natAdd]
      simp [Finset.eq_empty_iff_forall_notMem.2 fun m hm ↦
        (Fin.le_last m).not_gt (Finset.mem_Ioi.1 hm)]
    · rw [polysphericalCoord_succ_index, show j.castSucc.succ = Fin.castAdd 1 j.succ from
        Fin.ext (by simp), polysphericalJoinVec_castAdd, polysphericalCoord_succ_index,
        prod_Ioi_castSucc]
      dsimp [Fin.init]; ring

/-- Adding `π` to the final angle negates `Geometry.Sphere.polysphericalCoord`. -/
theorem polysphericalCoord_update_last_add_pi (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    polysphericalCoord (n + 1)
        (Function.update θ (Fin.last n) (θ (Fin.last n) + Real.pi)) =
      -polysphericalCoord (n + 1) θ := by
  rw [polysphericalCoord_succ, polysphericalCoord_succ, Fin.init_update_last,
    Function.update_self, polysphericalJoinVec_add_pi]

/-- Every point `Geometry.Sphere.polysphericalCoord n θ` has Euclidean norm `1`. -/
theorem norm_polysphericalCoord (n : ℕ) (θ : Fin n → ℝ) : ‖polysphericalCoord n θ‖ = 1 := by
  induction n with
  | zero =>
    have hsq : ‖polysphericalCoord 0 θ‖ ^ 2 = 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (polysphericalCoord 0 θ)]
  | succ n ih =>
    rw [polysphericalCoord_succ]
    exact norm_polysphericalJoinVec (ih (Fin.init θ)) (by simp) (θ (Fin.last n))

/-- Every point `Geometry.Sphere.polysphericalCoord n θ` belongs to the unit `n`-sphere. -/
theorem polysphericalCoord_mem_sphere (n : ℕ) (θ : Fin n → ℝ) :
    polysphericalCoord n θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_polysphericalCoord n θ

/-- Polyspherical coordinate map taking values in the unit sphere `S^n ⊆ ℝ^(n + 1)`. -/
noncomputable def polysphericalSphere (n : ℕ) (θ : Fin n → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨polysphericalCoord n θ, polysphericalCoord_mem_sphere n θ⟩

/-- Definitional unfolding of `Geometry.Sphere.polysphericalSphere`. -/
theorem polysphericalSphere_def (n : ℕ) (θ : Fin n → ℝ) :
    polysphericalSphere n θ =
      ⟨polysphericalCoord n θ, polysphericalCoord_mem_sphere n θ⟩ := by rfl

/-- Ambient Euclidean coercion of `Geometry.Sphere.polysphericalSphere`. -/
@[simp, grind =]
theorem coe_polysphericalSphere (n : ℕ) (θ : Fin n → ℝ) :
    (polysphericalSphere n θ : EuclideanSpace ℝ (Fin (n + 1))) = polysphericalCoord n θ := by rfl

/-- On `S⁰`, `Geometry.Sphere.polysphericalSphere` maps to the positive unit vector `e₀`. -/
theorem polysphericalSphere_zero_dim (θ : Fin 0 → ℝ) :
    (polysphericalSphere 0 θ : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 := by
  ext i; obtain rfl : i = 0 := Fin.fin_one_eq_zero i; simp

/-- Inductive sphere-splitting identity for `Geometry.Sphere.polysphericalSphere`. -/
theorem polysphericalSphere_succ (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    polysphericalSphere (n + 1) θ =
      polysphericalJoin (polysphericalSphere n (Fin.init θ))
        ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ (θ (Fin.last n)) := by
  ext1; exact polysphericalCoord_succ n θ

/-- Adding `π` to the last angle negates `Geometry.Sphere.polysphericalSphere`. -/
theorem polysphericalSphere_update_last_add_pi (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    polysphericalSphere (n + 1)
        (Function.update θ (Fin.last n) (θ (Fin.last n) + Real.pi)) =
      -polysphericalSphere (n + 1) θ := by
  ext1; exact polysphericalCoord_update_last_add_pi n θ

/-! ### Positive-Angle Hemispherical Union and Full Surjectivity -/

/-- Standard positive-angle parameter box `[0, π)^n`. -/
def posAngleBox (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | ∀ k : Fin n, θ k ∈ Set.Ico 0 Real.pi}

/-- Definitional unfolding of `Geometry.Sphere.posAngleBox`. -/
theorem posAngleBox_def (n : ℕ) :
    posAngleBox n = {θ | ∀ k : Fin n, θ k ∈ Set.Ico 0 Real.pi} := by rfl

/-- Membership criterion for `Geometry.Sphere.posAngleBox`. -/
@[simp, grind =]
theorem mem_posAngleBox {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ posAngleBox n ↔ ∀ k : Fin n, θ k ∈ Set.Ico 0 Real.pi :=
  Iff.rfl

/-- Standard full-sphere parameter box `[0, π)^(n - 1) × [0, 2π)` (and `univ` for `n = 0`). -/
def fullAngleBox (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | (∀ k : Fin n, k.val + 1 < n → θ k ∈ Set.Ico 0 Real.pi) ∧
    ∀ (hn : 0 < n), θ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ Set.Ico 0 (2 * Real.pi)}

/-- Definitional unfolding of `Geometry.Sphere.fullAngleBox`. -/
theorem fullAngleBox_def (n : ℕ) :
    fullAngleBox n =
      {θ | (∀ k : Fin n, k.val + 1 < n → θ k ∈ Set.Ico 0 Real.pi) ∧
        ∀ (hn : 0 < n), θ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ Set.Ico 0 (2 * Real.pi)} := by
  rfl

/-- Membership criterion for `Geometry.Sphere.fullAngleBox`. -/
@[simp, grind =]
theorem mem_fullAngleBox {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ fullAngleBox n ↔
      (∀ k : Fin n, k.val + 1 < n → θ k ∈ Set.Ico 0 Real.pi) ∧
        ∀ (hn : 0 < n), θ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ Set.Ico 0 (2 * Real.pi) :=
  Iff.rfl

/-- Every parameter tuple in `Geometry.Sphere.posAngleBox n` lies in
`Geometry.Sphere.fullAngleBox n`. -/
theorem posAngleBox_subset_fullAngleBox (n : ℕ) : posAngleBox n ⊆ fullAngleBox n := by
  intro θ hθ
  refine ⟨fun k _ ↦ hθ k, fun hn ↦ ?_⟩
  have hk := hθ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  exact ⟨hk.1, hk.2.trans (by linarith [Real.pi_pos])⟩

/-- Appending an angle `α ∈ [0, π)` to `φ ∈ posAngleBox n` remains in `posAngleBox (n + 1)`. -/
theorem snoc_mem_posAngleBox {n : ℕ} {φ : Fin n → ℝ} {α : ℝ} (hφ : φ ∈ posAngleBox n)
    (hα : α ∈ Set.Ico 0 Real.pi) : Fin.snoc φ α ∈ posAngleBox (n + 1) := by
  intro k; refine Fin.lastCases (by simpa using hα) (fun j ↦ by simpa using hφ j) k

/-- Adding `π` to the last coordinate maps `posAngleBox (n + 1)` into `fullAngleBox (n + 1)`. -/
theorem update_last_add_pi_mem_fullAngleBox {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : θ ∈ posAngleBox (n + 1)) :
    Function.update θ (Fin.last n) (θ (Fin.last n) + Real.pi) ∈ fullAngleBox (n + 1) := by
  refine ⟨fun k hk ↦ ?_, fun _ ↦ ?_⟩
  · have hne : k ≠ Fin.last n := fun heq ↦ by subst heq; simp at hk
    simpa [Function.update_of_ne hne] using hθ k
  · have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
        Fin.last n := by ext; simp
    rw [hlast, Function.update_self]
    have hlt := hθ (Fin.last n)
    exact ⟨by linarith [hlt.1, Real.pi_pos], by linarith [hlt.2]⟩

private lemma polysphericalSphere_snoc_eq_joinVec_last (n : ℕ) (φ : Fin n → ℝ) (α : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (hinit : Real.cos α • polysphericalCoord n φ = initVec (n + 1) x)
    (hlast : Real.sin α = (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :
    polysphericalSphere (n + 1) (Fin.snoc φ α) = x := by
  ext1; rw [coe_polysphericalSphere, polysphericalCoord_succ, Fin.init_snoc, Fin.snoc_last]; ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change polysphericalJoinVec (polysphericalCoord n φ) (EuclideanSpace.single (0 : Fin 1) 1) α
        (Fin.natAdd (n + 1) 0) = (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
    rw [polysphericalJoinVec_natAdd]; simpa using hlast
  · change polysphericalJoinVec (polysphericalCoord n φ) (EuclideanSpace.single (0 : Fin 1) 1) α
        (Fin.castAdd 1 j) = (x : EuclideanSpace ℝ (Fin (n + 2))) j.castSucc
    rw [polysphericalJoinVec_castAdd]
    simpa [initVec] using congrArg (fun q : EuclideanSpace ℝ (Fin (n + 1)) ↦ q j) hinit

private lemma mem_image_posAngleBox_of_last_pos_step (n : ℕ)
    (ih : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      y ∈ polysphericalSphere n '' posAngleBox n ∨
        -y ∈ polysphericalSphere n '' posAngleBox n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (hxpos : 0 < (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :
    x ∈ polysphericalSphere (n + 1) '' posAngleBox (n + 1) := by
  let s : ℝ := (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
  let u : EuclideanSpace ℝ (Fin (n + 1)) := initVec (n + 1) x
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have hsum : ‖u‖ ^ 2 + s ^ 2 = 1 := by
    have hsq := norm_sq_initVec_add_last (n + 1) x; simpa [u, s, hx1] using hsq
  by_cases hu0 : u = 0
  · have hs1 : s = 1 := by rw [hu0, norm_zero] at hsum; nlinarith [show 0 ≤ s from hxpos.le]
    let φ₀ : Fin n → ℝ := fun _ ↦ 0
    refine ⟨Fin.snoc φ₀ (Real.pi / 2), snoc_mem_posAngleBox (fun _ ↦ ⟨le_rfl, Real.pi_pos⟩)
      ⟨div_nonneg Real.pi_pos.le two_pos.le, div_lt_self Real.pi_pos one_lt_two⟩, ?_⟩
    refine polysphericalSphere_snoc_eq_joinVec_last n φ₀ (Real.pi / 2) x
      (by simpa [Real.cos_pi_div_two, u] using hu0.symm)
      (by simpa [Real.sin_pi_div_two, s] using hs1.symm)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hu_lt : ‖u‖ < 1 := by nlinarith [show 0 < s from hxpos]
    have harc_pos : 0 < Real.arccos ‖u‖ := Real.arccos_pos.2 hu_lt
    have harc_lt : Real.arccos ‖u‖ < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hu_pos
    have hsin_arc : Real.sin (Real.arccos ‖u‖) = s := by
      rw [Real.sin_arccos, show 1 - ‖u‖ ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hxpos.le]
    have hcos_arc : Real.cos (Real.arccos ‖u‖) = ‖u‖ :=
      Real.cos_arccos (by linarith) hu_lt.le
    let uhat : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hu_pos.ne']⟩
    rcases ih uhat with ⟨φ, hφ, hφ_eq⟩ | ⟨φ, hφ, hφ_eq⟩
    · refine ⟨Fin.snoc φ (Real.arccos ‖u‖), snoc_mem_posAngleBox hφ
        ⟨harc_pos.le, harc_lt.trans (div_lt_self Real.pi_pos one_lt_two)⟩, ?_⟩
      refine polysphericalSphere_snoc_eq_joinVec_last n φ (Real.arccos ‖u‖) x ?_ hsin_arc
      have hco := congrArg Subtype.val hφ_eq; rw [coe_polysphericalSphere] at hco
      rw [hcos_arc, hco]; simp [uhat, u, smul_smul, mul_inv_cancel₀ hu_pos.ne']
    · refine ⟨Fin.snoc φ (Real.pi - Real.arccos ‖u‖), snoc_mem_posAngleBox hφ
        ⟨by linarith [Real.arccos_le_pi ‖u‖], by linarith⟩, ?_⟩
      refine polysphericalSphere_snoc_eq_joinVec_last n φ (Real.pi - Real.arccos ‖u‖) x ?_
        (by rw [Real.sin_pi_sub, hsin_arc])
      have hco := congrArg Subtype.val hφ_eq
      rw [coe_polysphericalSphere, coe_neg_sphere] at hco
      rw [Real.cos_pi_sub, hcos_arc, hco, neg_smul, smul_neg, neg_neg]
      simp [uhat, u, smul_smul, mul_inv_cancel₀ hu_pos.ne']

/-- For every point `x ∈ S^n`, either `x` or `-x` lies in the image of
`Geometry.Sphere.posAngleBox n` under `Geometry.Sphere.polysphericalSphere n`. -/
theorem hemi_or_neg_mem_image_posAngleBox (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    x ∈ polysphericalSphere n '' posAngleBox n ∨
      -x ∈ polysphericalSphere n '' posAngleBox n := by
  induction n with
  | zero =>
    have hsq : (x : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 = 1 := by
      have hx : ‖(x : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
      simpa [hx] using (EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))).symm
    rcases sq_eq_one_iff.1 hsq with hx1 | hx1
    · left; refine ⟨Fin.elim0, fun k ↦ k.elim0, ?_⟩
      ext1; ext i; obtain rfl : i = 0 := Fin.fin_one_eq_zero i; simp [hx1]
    · right; refine ⟨Fin.elim0, fun k ↦ k.elim0, ?_⟩
      ext1; ext i; obtain rfl : i = 0 := Fin.fin_one_eq_zero i; simp [hx1]
  | succ n ih =>
    let s : ℝ := (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
    rcases lt_trichotomy s 0 with hs | hs | hs
    · right
      exact mem_image_posAngleBox_of_last_pos_step n ih (-x) (by simpa [s] using neg_pos.2 hs)
    · have hx1 : ‖(x : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
      let u : EuclideanSpace ℝ (Fin (n + 1)) := initVec (n + 1) x
      have hu_sq : ‖u‖ ^ 2 = 1 := by
        have hnsq := norm_sq_initVec_add_last (n + 1) x
        rw [hx1, one_pow] at hnsq; change ‖u‖ ^ 2 + s ^ 2 = 1 at hnsq; rw [hs] at hnsq; linarith
      let uhat : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        ⟨u, by rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg u]⟩
      rcases ih uhat with ⟨φ, hφ, hφ_eq⟩ | ⟨φ, hφ, hφ_eq⟩
      · left; refine ⟨Fin.snoc φ 0, snoc_mem_posAngleBox hφ ⟨le_rfl, Real.pi_pos⟩, ?_⟩
        refine polysphericalSphere_snoc_eq_joinVec_last n φ 0 x
          (by simpa [uhat, u] using congrArg Subtype.val hφ_eq) (by simpa [s] using hs.symm)
      · right; refine ⟨Fin.snoc φ 0, snoc_mem_posAngleBox hφ ⟨le_rfl, Real.pi_pos⟩, ?_⟩
        refine polysphericalSphere_snoc_eq_joinVec_last n φ 0 (-x) ?_ (by simp [s, hs])
        have hco := congrArg Subtype.val hφ_eq
        rw [coe_polysphericalSphere, coe_neg_sphere] at hco
        rw [Real.cos_zero, one_smul, hco]; ext j; simp [uhat, u, initVec]
    · left; exact mem_image_posAngleBox_of_last_pos_step n ih x hs

/-- Every point on `S^(n + 1)` with strictly positive last coordinate lies in the image of
`Geometry.Sphere.posAngleBox (n + 1)`. -/
theorem mem_image_posAngleBox_of_last_pos (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (hxpos : 0 < (x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :
    x ∈ polysphericalSphere (n + 1) '' posAngleBox (n + 1) :=
  mem_image_posAngleBox_of_last_pos_step n (hemi_or_neg_mem_image_posAngleBox n) x hxpos

/-- For `n ≥ 1`, `Geometry.Sphere.polysphericalSphere n` maps `Geometry.Sphere.fullAngleBox n`
surjectively onto `S^n`. -/
theorem surjective_polysphericalSphere_fullAngleBox {n : ℕ} (hn : 1 ≤ n) :
    ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ θ ∈ fullAngleBox n, polysphericalSphere n θ = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  intro x
  rcases hemi_or_neg_mem_image_posAngleBox (m + 1) x with ⟨θ, hθ, hθ_eq⟩ | ⟨θ, hθ, hθ_eq⟩
  · exact ⟨θ, posAngleBox_subset_fullAngleBox (m + 1) hθ, hθ_eq⟩
  · refine ⟨Function.update θ (Fin.last m) (θ (Fin.last m) + Real.pi),
      update_last_add_pi_mem_fullAngleBox hθ, ?_⟩
    rw [polysphericalSphere_update_last_add_pi, hθ_eq, neg_neg]

/-- For `n ≥ 1`, `Geometry.Sphere.polysphericalSphere n` is surjective onto `S^n`. -/
theorem surjective_polysphericalSphere {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (polysphericalSphere n) := by
  intro x; obtain ⟨θ, _, hθ⟩ := surjective_polysphericalSphere_fullAngleBox hn x; exact ⟨θ, hθ⟩

/-! ### Concrete Low-Dimensional Witnesses and Sharpness -/

/-- Explicit `3`-dimensional coordinate formula for `Geometry.Sphere.polysphericalCoord 2`. -/
theorem polysphericalCoord_fin_two (θ₀ θ₁ : ℝ) :
    polysphericalCoord 2 ![θ₀, θ₁] =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![Real.cos θ₀ * Real.cos θ₁, Real.sin θ₀ * Real.cos θ₁, Real.sin θ₁] := by
  ext i; fin_cases i
  · change polysphericalCoord 2 ![θ₀, θ₁] 0 = Real.cos θ₀ * Real.cos θ₁
    rw [polysphericalCoord_zero, Fin.prod_univ_two]; simp
  · change polysphericalCoord 2 ![θ₀, θ₁] (Fin.succ 0) = Real.sin θ₀ * Real.cos θ₁
    rw [polysphericalCoord_succ_index]
    simp [show Finset.Ioi (0 : Fin 2) = {1} by decide]
  · change polysphericalCoord 2 ![θ₀, θ₁] (Fin.succ 1) = Real.sin θ₁
    rw [polysphericalCoord_succ_index]
    simp [show Finset.Ioi (1 : Fin 2) = ∅ by decide]

/-- Concrete nontrivial witness on `S²` at `(θ₀, θ₁) = (π / 3, π / 4)`. -/
theorem polysphericalCoord_finTwo_witness :
    polysphericalCoord 2 ![Real.pi / 3, Real.pi / 4] =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![Real.sqrt 2 / 4, Real.sqrt 3 * Real.sqrt 2 / 4, Real.sqrt 2 / 2] := by
  rw [polysphericalCoord_fin_two]; ext i; fin_cases i
  · simp [Real.cos_pi_div_three, Real.cos_pi_div_four]; ring
  · simp [Real.sin_pi_div_three, Real.cos_pi_div_four]; ring
  · simp [Real.sin_pi_div_four]

/-- Sharpness witness on `S¹`: `(-1, 0)` lies outside `polysphericalSphere 1 '' posAngleBox 1`,
while its antipode `(1, 0)` lies in it and `(-1, 0)` lies in
`polysphericalSphere 1 '' fullAngleBox 1`. -/
theorem hemi_not_surjective_finOne_witness :
    let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨-EuclideanSpace.single 0 1, by simp⟩
    x₀ ∉ polysphericalSphere 1 '' posAngleBox 1 ∧
      -x₀ ∈ polysphericalSphere 1 '' posAngleBox 1 ∧
      x₀ ∈ polysphericalSphere 1 '' fullAngleBox 1 := by
  intro x₀; refine ⟨?_, ?_, ?_⟩
  · rintro ⟨θ, hθ, hθ_eq⟩
    have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 2)) 0) hθ_eq
    have hcos : Real.cos (θ 0) = -1 := by
      simpa [x₀, polysphericalCoord_zero, Fin.prod_univ_one] using h0
    have hmem : θ 0 ∈ Set.Ico 0 Real.pi := hθ 0
    have harc := Real.arccos_cos hmem.1 hmem.2.le
    rw [hcos, Real.arccos_neg_one] at harc; linarith [hmem.2]
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, Real.pi_pos⟩, ?_⟩
    ext1; ext i; fin_cases i
    · simp [x₀]
    · dsimp; rw [coe_polysphericalSphere, show (1 : Fin 2) = Fin.succ 0 from rfl,
        polysphericalCoord_succ_index]; simp [x₀]
  · refine ⟨fun _ ↦ Real.pi, ⟨fun k hk ↦ by simp at hk,
      fun _ ↦ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩, ?_⟩
    ext1; ext i; fin_cases i
    · simp [x₀]
    · dsimp; rw [coe_polysphericalSphere, show (1 : Fin 2) = Fin.succ 0 from rfl,
        polysphericalCoord_succ_index]; simp [x₀]

/-- Sharpness witness on `S⁰`: `polysphericalSphere 0` is not surjective because `(-1)` is not in
its range. -/
theorem not_surjective_polysphericalSphere_zero :
    ¬ Function.Surjective (polysphericalSphere 0) := by
  intro hsurj
  obtain ⟨θ, hθ⟩ := hsurj ⟨-EuclideanSpace.single 0 1, by simp⟩
  have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
    (p : EuclideanSpace ℝ (Fin 1)) 0) hθ
  simp at h0; linarith

end Geometry.Sphere
