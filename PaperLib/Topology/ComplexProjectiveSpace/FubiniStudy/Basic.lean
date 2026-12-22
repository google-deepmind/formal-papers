module

public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hermitian Overlap, Projective Orthogonality, and Fubini–Study / Chordal Distances

This module constructs the Hermitian overlap modulus, projective orthogonality, chordal distance,
and intrinsic Fubini–Study distance on `TauCeti.ComplexProjectiveSpace n` directly from the
standard Hermitian inner product on the unit sphere of `EuclideanSpace ℂ (Fin (n + 1))`:

1. **Hermitian overlap (`innerNorm`) and projective orthogonality (`IsOrthogonal`)**: descending
   `(v, w) ↦ ‖⟪v, w⟫_ℂ‖` defines a symmetric, jointly continuous, `U(n + 1)`-invariant overlap in
   `[0, 1]` satisfying `innerNorm p q = 1 ↔ p = q` and `innerNorm_affineParam`; vanishing defines
   `IsOrthogonal p q`, admitting partners iff `0 < n`.
2. **Minimum Hopf-fibre distance and three-vector Hermitian inequality**: `dist v (u • w)` over
   `u : sphere (0 : ℂ) 1` has exact minimum `√(2 * (1 - innerNorm (mk n v) (mk n w)))`, dominating
   `chordalDist`, and orthogonal decomposition gives `norm_inner_mul_sub_sqrt_le_norm_inner`.
3. **Chordal (`chordalDist`) and Fubini–Study (`fubiniStudyDist`) metrics and Jordan bounds**:
   metric laws, diameter characterizations via `IsOrthogonal`, `cos`/`sin` identities, and sharp
   bounds `2 / π * fubiniStudyDist p q ≤ chordalDist p q ≤ fubiniStudyDist p q`.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.innerNorm`, `innerNorm_mk`, `innerNorm_eq_one_iff`,
  `innerNorm_affineParam`: Hermitian overlap modulus `κ(p, q)` and affine chart formula.
* `TauCeti.ComplexProjectiveSpace.IsOrthogonal`, `isOrthogonal_mk_iff`, `exists_isOrthogonal_iff`,
  `instNontrivialSucc`: projective orthogonality and nontriviality of
  `ComplexProjectiveSpace (n + 1)`.
* `TauCeti.ComplexProjectiveSpace.sqrt_two_mul_one_sub_innerNorm_le_dist_smul`,
  `exists_dist_smul_eq_sqrt_two_mul_one_sub_innerNorm`, `chordalDist_mk_le_dist`,
  `norm_inner_mul_sub_sqrt_le_norm_inner`, `innerNorm_mul_sub_chordalDist_mul_le_innerNorm`:
  minimum orbit distance and three-vector Hermitian addition inequality.
* `TauCeti.ComplexProjectiveSpace.chordalDist`, `fubiniStudyDist`, `chordalDist_triangle`,
  `fubiniStudyDist_triangle`, `chordalDist_le_fubiniStudyDist`,
  `two_div_pi_mul_fubiniStudyDist_le_chordalDist`, `chordalDist_eq_fubiniStudyDist_iff`,
  `two_div_pi_mul_fubiniStudyDist_eq_chordalDist_iff`: chordal and Fubini–Study metrics and sharp
  bi-Lipschitz bounds.

## References

* Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space*, arXiv:2208.03001 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix Metric Set

namespace TauCeti.ComplexProjectiveSpace

noncomputable section

/-! ### 1. Hermitian overlap `innerNorm` and projective orthogonality `IsOrthogonal` -/

section Overlap

variable {n : ℕ}

/-- The Hermitian overlap modulus `κ(p, q) = ‖⟪v, w⟫_ℂ‖` between two projective points
`p, q : ComplexProjectiveSpace n`, defined by descending the norm of the standard Hermitian inner
product on unit-sphere representatives via double `ComplexProjectiveSpace.lift`. -/
def innerNorm (p q : ComplexProjectiveSpace n) : ℝ :=
  ComplexProjectiveSpace.lift n
    (fun v ↦ ComplexProjectiveSpace.lift n
      (fun w ↦ ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))‖)
      (fun _ _ ↦ by simp [TauCeti.Sphere.coe_sphere_smul, inner_smul_right, norm_eq_of_mem_sphere])
      q)
    (fun _ _ ↦ by
      induction q using ComplexProjectiveSpace.inductionOn with
      | h _ => simp [TauCeti.Sphere.coe_sphere_smul, inner_smul_left, norm_eq_of_mem_sphere]) p

/-- Unfolding identity for `innerNorm` in terms of double `ComplexProjectiveSpace.lift`. -/
theorem innerNorm_def (p q : ComplexProjectiveSpace n) :
    innerNorm p q =
      ComplexProjectiveSpace.lift n
        (fun v ↦ ComplexProjectiveSpace.lift n
          (fun w ↦ ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
            (w : EuclideanSpace ℂ (Fin (n + 1)))‖)
          (fun _ _ ↦ by
            simp [TauCeti.Sphere.coe_sphere_smul, inner_smul_right, norm_eq_of_mem_sphere]) q)
        (fun _ _ ↦ by
          induction q using ComplexProjectiveSpace.inductionOn with
          | h _ => simp [TauCeti.Sphere.coe_sphere_smul, inner_smul_left, norm_eq_of_mem_sphere])
        p := by rfl

/-- On unit-sphere representatives `v` and `w`, `innerNorm (mk n v) (mk n w)` equals the norm of
their standard Hermitian inner product `‖⟪v, w⟫_ℂ‖`. -/
@[simp, grind =]
theorem innerNorm_mk (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    innerNorm (mk n v) (mk n w) =
      ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
  rw [innerNorm_def, ComplexProjectiveSpace.lift_mk, ComplexProjectiveSpace.lift_mk]

/-- The Hermitian overlap modulus `innerNorm` is symmetric. -/
theorem innerNorm_comm (p q : ComplexProjectiveSpace n) : innerNorm p q = innerNorm q p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [innerNorm_mk, innerNorm_mk, norm_inner_symm]

/-- The Hermitian overlap of any projective point with itself is `1`. -/
@[simp, grind =]
theorem innerNorm_self (p : ComplexProjectiveSpace n) : innerNorm p p = 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v => simp [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere]

/-- The Hermitian overlap modulus is nonnegative. -/
theorem innerNorm_nonneg (p q : ComplexProjectiveSpace n) : 0 ≤ innerNorm p q := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  exact innerNorm_mk v w ▸ norm_nonneg _

/-- By Cauchy–Schwarz on the unit sphere, `innerNorm p q ≤ 1` for all `p, q`. -/
theorem innerNorm_le_one (p q : ComplexProjectiveSpace n) : innerNorm p q ≤ 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [innerNorm_mk]
  exact (norm_inner_le_norm _ _).trans (by simp [norm_eq_of_mem_sphere])

/-- The Hermitian overlap `innerNorm` is jointly continuous on
`ComplexProjectiveSpace n × ComplexProjectiveSpace n`. -/
@[continuity, fun_prop]
theorem continuous_innerNorm :
    Continuous (fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦
      innerNorm pq.1 pq.2) := by
  rw [((isOpenQuotientMap_mk n).prodMap (isOpenQuotientMap_mk n)).isQuotientMap.continuous_iff]
  have heq :
      ((fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦ innerNorm pq.1 pq.2) ∘
        Prod.map (mk n) (mk n)) =
      fun vw : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        ‖inner ℂ (vw.1 : EuclideanSpace ℂ (Fin (n + 1)))
          (vw.2 : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
    ext ⟨v, w⟩
    simp
  rw [heq]
  fun_prop

/-- Left action of the unitary group `U(n + 1)` preserves `innerNorm`. -/
@[simp, grind =]
theorem innerNorm_smul (A : unitaryGroup (Fin (n + 1)) ℂ) (p q : ComplexProjectiveSpace n) :
    innerNorm (A • p) (A • q) = innerNorm p q := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [smul_mk, smul_mk, innerNorm_mk, innerNorm_mk, LinearIsometryEquiv.coe_smul_unitSphere,
    LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.inner_map_map]

/-- Cauchy–Schwarz rigidity on `ComplexProjectiveSpace n`: `innerNorm p q = 1` if and only if
`p = q`. -/
@[simp, grind =]
theorem innerNorm_eq_one_iff {p q : ComplexProjectiveSpace n} :
    innerNorm p q = 1 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ innerNorm_self p⟩
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [innerNorm_mk] at h
  let c : ℂ := inner ℂ (w : EuclideanSpace ℂ (Fin (n + 1))) (v : EuclideanSpace ℂ (Fin (n + 1)))
  have hc : ‖c‖ = 1 := by rwa [norm_inner_symm]
  have hre : RCLike.re (inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
      (c • (w : EuclideanSpace ℂ (Fin (n + 1))))) = 1 := by
    rw [inner_smul_right,
      ← inner_conj_symm (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))]
    change RCLike.re (c * starRingEnd ℂ c) = 1
    rw [mul_comm, RCLike.conj_mul, hc]
    norm_num
  have hsq : ‖(v : EuclideanSpace ℂ (Fin (n + 1))) -
      c • (w : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, hc, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w]
    ring
  have hsub : (v : EuclideanSpace ℂ (Fin (n + 1))) = c • (w : EuclideanSpace ℂ (Fin (n + 1))) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine (mk_eq_mk_iff n v w).mpr ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, Subtype.ext ?_⟩
  rw [TauCeti.Sphere.coe_sphere_smul, hsub]

/-- The Hermitian overlap `innerNorm p q` is strictly less than `1` if and only if `p ≠ q`. -/
theorem innerNorm_lt_one_iff {p q : ComplexProjectiveSpace n} :
    innerNorm p q < 1 ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, Ne, innerNorm_eq_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨innerNorm_le_one p q, h⟩⟩

private lemma unitSphere_rep_of_mk_eq_affineParam {k : Fin (n + 1)} {z : Fin n → ℂ}
    {v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} (hv : mk n v = affineParam k z) :
    let z' : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)
    (v : EuclideanSpace ℂ (Fin (n + 1))) = v.val k • z' ∧ ‖v.val k‖ = ‖z'‖⁻¹ := by
  intro z'
  have hkk : v.val k / v.val k = 1 := by
    simpa only [ratio_mk, ratio_affineParam, Fin.insertNth_apply_same, div_one] using
      congrArg (ratio k k) hv
  have hvk : v.val k ≠ 0 := fun h0 ↦ by simp [h0] at hkk
  have hvec : (v : EuclideanSpace ℂ (Fin (n + 1))) = v.val k • z' := by
    ext j
    have hj := congrArg (ratio k j) hv
    rw [ratio_mk, ratio_affineParam, Fin.insertNth_apply_same, div_one] at hj
    simp only [PiLp.smul_apply, z', smul_eq_mul, (div_eq_iff hvk).mp hj, mul_comm]
  refine ⟨hvec, eq_inv_of_mul_eq_one_left ?_⟩
  have h1 := congrArg norm hvec
  rwa [norm_eq_of_mem_sphere v, norm_smul, eq_comm] at h1

/-- Affine chart formula for the Hermitian overlap modulus: on the `k`-th standard affine
parametrization, `innerNorm (affineParam k z) (affineParam k w)` equals
`‖⟪z̃, w̃⟫_ℂ‖ / (‖z̃‖ * ‖w̃‖)`, where `z̃` and `w̃` insert `1` in coordinate `k`. -/
theorem innerNorm_affineParam (k : Fin (n + 1)) (z w : Fin n → ℂ) :
    innerNorm (affineParam k z) (affineParam k w) =
      ‖inner ℂ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z))
          (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w))‖ /
        (‖WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)‖ *
          ‖WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w)‖) := by
  obtain ⟨v, hv⟩ := mk_surjective n (affineParam k z)
  obtain ⟨u, hu⟩ := mk_surjective n (affineParam k w)
  obtain ⟨hv_eq, hv_norm⟩ := unitSphere_rep_of_mk_eq_affineParam hv
  obtain ⟨hu_eq, hu_norm⟩ := unitSphere_rep_of_mk_eq_affineParam hu
  rw [← hv, ← hu, innerNorm_mk, hv_eq, hu_eq, inner_smul_left, inner_smul_right, norm_mul,
    norm_mul, RCLike.norm_conj, hv_norm, hu_norm]
  ring

/-- Affine inverse-chart form of `innerNorm_affineParam` via `(affineChart k).symm`. -/
theorem innerNorm_affineChart_symm (k : Fin (n + 1)) (z w : Fin n → ℂ) :
    innerNorm ((affineChart k).symm z) ((affineChart k).symm w) =
      ‖inner ℂ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z))
          (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w))‖ /
        (‖WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)‖ *
          ‖WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 w)‖) := by
  rw [affineChart_symm_apply, affineChart_symm_apply, innerNorm_affineParam]

/-- Two projective points `p, q : ComplexProjectiveSpace n` are projectively orthogonal (`p ⊥ q`)
if their Hermitian overlap modulus `innerNorm p q` vanishes. -/
def IsOrthogonal (p q : ComplexProjectiveSpace n) : Prop := innerNorm p q = 0

/-- Defining characterization of `IsOrthogonal` via vanishing of `innerNorm`. -/
@[grind =]
theorem isOrthogonal_iff {p q : ComplexProjectiveSpace n} :
    IsOrthogonal p q ↔ innerNorm p q = 0 := by rfl

/-- Two unit-sphere representatives project to orthogonal points of `ComplexProjectiveSpace n` if
and only if their standard Hermitian inner product vanishes. -/
@[simp, grind =]
theorem isOrthogonal_mk_iff {v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsOrthogonal (mk n v) (mk n w) ↔
      inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1))) = 0 := by
  rw [isOrthogonal_iff, innerNorm_mk, norm_eq_zero]

/-- Projective orthogonality is symmetric. -/
theorem IsOrthogonal.symm {p q : ComplexProjectiveSpace n} (h : IsOrthogonal p q) :
    IsOrthogonal q p := by
  rwa [isOrthogonal_iff, innerNorm_comm]

/-- Symmetry equivalence for projective orthogonality. -/
theorem isOrthogonal_comm {p q : ComplexProjectiveSpace n} :
    IsOrthogonal p q ↔ IsOrthogonal q p := ⟨IsOrthogonal.symm, IsOrthogonal.symm⟩

/-- Projective orthogonality is irreflexive: no projective point is orthogonal to itself. -/
@[simp]
theorem not_isOrthogonal_self (p : ComplexProjectiveSpace n) : ¬ IsOrthogonal p p := by
  rw [isOrthogonal_iff, innerNorm_self]
  exact one_ne_zero

/-- Projectively orthogonal points are distinct. -/
theorem IsOrthogonal.ne {p q : ComplexProjectiveSpace n} (h : IsOrthogonal p q) : p ≠ q :=
  fun hpq ↦ not_isOrthogonal_self p (hpq ▸ h)

/-- Unitary transformations preserve projective orthogonality. -/
@[simp, grind =]
theorem isOrthogonal_smul_iff (A : unitaryGroup (Fin (n + 1)) ℂ) (p q : ComplexProjectiveSpace n) :
    IsOrthogonal (A • p) (A • q) ↔ IsOrthogonal p q := by
  rw [isOrthogonal_iff, isOrthogonal_iff, innerNorm_smul]

end Overlap

section OrthogonalityWitnesses

/-- Explicit positive witness for `IsOrthogonal` on `ComplexProjectiveSpace (n + 1)`: the base
point `[e₀]` is projectively orthogonal to `[e₁]`. -/
theorem isOrthogonal_basePoint_mk_single_one (n : ℕ) :
    IsOrthogonal (basePoint (n + 1)) (mk (n + 1) ⟨EuclideanSpace.single 1 1, by simp⟩) := by
  rw [basePoint_def, isOrthogonal_mk_iff]
  simp [EuclideanSpace.inner_single_right]

/-- Complex projective space `ComplexProjectiveSpace (n + 1)` of positive dimension is
nontrivial. -/
instance (priority := 50) instNontrivialSucc (n : ℕ) :
    Nontrivial (ComplexProjectiveSpace (n + 1)) :=
  ⟨⟨basePoint (n + 1), mk (n + 1) ⟨EuclideanSpace.single 1 1, by simp⟩,
    (isOrthogonal_basePoint_mk_single_one n).ne⟩⟩

/-- Explicit negative witness for `IsOrthogonal` on `ComplexProjectiveSpace (n + 1)`: `basePoint`
is not orthogonal to itself. -/
theorem not_isOrthogonal_basePoint_self (n : ℕ) :
    ¬ IsOrthogonal (basePoint (n + 1)) (basePoint (n + 1)) :=
  not_isOrthogonal_self (basePoint (n + 1))

/-- Non-vacuity witness: on `ComplexProjectiveSpace (n + 1)`, there exist projectively orthogonal
points. -/
theorem exists_isOrthogonal_succ (n : ℕ) :
    ∃ p q : ComplexProjectiveSpace (n + 1), IsOrthogonal p q :=
  ⟨basePoint (n + 1), mk (n + 1) ⟨EuclideanSpace.single 1 1, by simp⟩,
    isOrthogonal_basePoint_mk_single_one n⟩

/-- Strengthened non-tautology witness: on `ComplexProjectiveSpace (n + 1)`, there exist distinct
projective points that are not projectively orthogonal. -/
theorem exists_ne_not_isOrthogonal (n : ℕ) :
    ∃ p q : ComplexProjectiveSpace (n + 1), p ≠ q ∧ ¬ IsOrthogonal p q := by
  refine ⟨affineParam (0 : Fin (n + 2)) 0, affineParam (0 : Fin (n + 2)) (fun _ ↦ 1), ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun p ↦ affineChart (0 : Fin (n + 2)) p 0) heq
    simp at h0
  · rw [isOrthogonal_iff, innerNorm_affineParam]
    have h2 : WithLp.toLp 2
        (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (n + 2)) 1 (fun _ ↦ 1)) ≠ 0 := fun h ↦
      by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) ↦ v 0) h
    have h0_eq : WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (n + 2)) 1 0) =
        EuclideanSpace.single 0 (1 : ℂ) := by
      ext j
      refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
    have hnorm0 : ‖EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℂ)‖ = 1 := by simp
    rw [h0_eq, EuclideanSpace.inner_single_left, hnorm0]
    simp only [Fin.insertNth_apply_same, map_one, one_mul, norm_one]
    exact div_ne_zero one_ne_zero (norm_ne_zero_iff.mpr h2)

/-- Sharp existence criterion for projective orthogonality: a point `p : ComplexProjectiveSpace n`
admits a projectively orthogonal partner `q` if and only if `0 < n`. -/
theorem exists_isOrthogonal_iff {n : ℕ} (p : ComplexProjectiveSpace n) :
    (∃ q : ComplexProjectiveSpace n, IsOrthogonal p q) ↔ 0 < n := by
  cases n with
  | zero =>
    simp only [lt_self_iff_false, iff_false, not_exists]
    intro q
    rw [Subsingleton.elim q p]
    exact not_isOrthogonal_self p
  | succ m =>
    simp only [Nat.zero_lt_succ, iff_true]
    obtain ⟨A, rfl⟩ :=
      MulAction.exists_smul_eq (unitaryGroup (Fin (m + 2)) ℂ) (basePoint (m + 1)) p
    exact ⟨A • mk (m + 1) ⟨EuclideanSpace.single 1 1, by simp⟩,
      (isOrthogonal_smul_iff _ _ _).mpr (isOrthogonal_basePoint_mk_single_one m)⟩

end OrthogonalityWitnesses

/-! ### 2. Chordal & Fubini–Study distances, orbit minimum, and three-vector inequality -/

section OrbitAndThreeVector

variable {n : ℕ}

/-- The chordal distance `d_ch(p, q) = √(1 - κ(p, q)²)` on `ComplexProjectiveSpace n`. -/
def chordalDist (p q : ComplexProjectiveSpace n) : ℝ := Real.sqrt (1 - innerNorm p q ^ 2)

/-- Unfolding identity for `chordalDist`. -/
theorem chordalDist_def (p q : ComplexProjectiveSpace n) :
    chordalDist p q = Real.sqrt (1 - innerNorm p q ^ 2) := by rfl

/-- The intrinsic Fubini–Study Riemannian distance `d_FS(p, q) = arccos(κ(p, q))` on
`ComplexProjectiveSpace n`, taking values in `[0, π / 2]`. -/
def fubiniStudyDist (p q : ComplexProjectiveSpace n) : ℝ := Real.arccos (innerNorm p q)

/-- Unfolding identity for `fubiniStudyDist`. -/
theorem fubiniStudyDist_def (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist p q = Real.arccos (innerNorm p q) := by rfl

private lemma dist_unitSphere_smul_sq (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (u : sphere (0 : ℂ) 1) :
    dist v (u • w) ^ 2 =
      2 - 2 * ((u : ℂ) *
        inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))).re := by
  rw [Subtype.dist_eq, dist_eq_norm, TauCeti.Sphere.coe_sphere_smul, norm_sub_sq (𝕜 := ℂ),
    inner_smul_right, norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w,
    norm_eq_of_mem_sphere u]
  change 1 ^ 2 - 2 * ((u : ℂ) * inner ℂ _ _).re + (1 * 1) ^ 2 = _
  ring

/-- For unit-sphere vectors `v, w` and any unit scalar `u : sphere (0 : ℂ) 1`, the Euclidean
distance `dist v (u • w)` is bounded below by `√(2 * (1 - innerNorm (mk n v) (mk n w)))`. -/
theorem sqrt_two_mul_one_sub_innerNorm_le_dist_smul
    (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (u : sphere (0 : ℂ) 1) :
    Real.sqrt (2 * (1 - innerNorm (mk n v) (mk n w))) ≤ dist v (u • w) := by
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
  rw [dist_unitSphere_smul_sq, innerNorm_mk]
  have hre : ((u : ℂ) *
      inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))).re ≤
      ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_eq_of_mem_sphere u, one_mul]
  linarith

/-- For any unit-sphere vectors `v, w`, there exists a phase `c : sphere (0 : ℂ) 1` attaining the
minimum Euclidean fibre distance `dist v (c • w) = √(2 * (1 - innerNorm (mk n v) (mk n w)))`. -/
theorem exists_dist_smul_eq_sqrt_two_mul_one_sub_innerNorm
    (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ c : sphere (0 : ℂ) 1,
      dist v (c • w) = Real.sqrt (2 * (1 - innerNorm (mk n v) (mk n w))) := by
  set z : ℂ := inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (w : EuclideanSpace ℂ (Fin (n + 1)))
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_unitSphere_smul_sq, innerNorm_mk]
    change Real.sqrt (2 - 2 * (((1 : sphere (0 : ℂ) 1) : ℂ) * z).re) = Real.sqrt (2 * (1 - ‖z‖))
    simp [hz]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc_norm : ‖starRingEnd ℂ z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self hnorm]
    refine ⟨⟨starRingEnd ℂ z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr hc_norm⟩, ?_⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_unitSphere_smul_sq, innerNorm_mk]
    have hmul : (starRingEnd ℂ z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
      rw [div_mul_eq_mul_div, RCLike.conj_mul z]
      field_simp [Complex.ofReal_ne_zero.mpr hnorm]
      rfl
    change Real.sqrt (2 - 2 * ((starRingEnd ℂ z / (‖z‖ : ℂ)) * z).re) = Real.sqrt (2 * (1 - ‖z‖))
    rw [hmul, Complex.ofReal_re]
    ring_nf

/-- The chordal distance is submetric under the Hopf projection `mk n`: for all unit vectors
`v, w`, `chordalDist (mk n v) (mk n w) ≤ dist v w`. -/
theorem chordalDist_mk_le_dist (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    chordalDist (mk n v) (mk n w) ≤ dist v w := by
  have h1 : Real.sqrt (2 * (1 - innerNorm (mk n v) (mk n w))) ≤ dist v w := by
    simpa only [one_smul] using sqrt_two_mul_one_sub_innerNorm_le_dist_smul v w 1
  refine (Real.sqrt_le_sqrt ?_).trans h1
  nlinarith [innerNorm_nonneg (mk n v) (mk n w), innerNorm_le_one (mk n v) (mk n w)]

private lemma norm_sub_inner_smul_eq_sqrt
    (x v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ‖(x : EuclideanSpace ℂ (Fin (n + 1))) -
        inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (x : EuclideanSpace ℂ (Fin (n + 1))) •
          (v : EuclideanSpace ℂ (Fin (n + 1)))‖ =
      Real.sqrt (1 - ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (x : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2) := by
  set c : ℂ := inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) (x : EuclideanSpace ℂ (Fin (n + 1)))
  have hre : RCLike.re (inner ℂ (x : EuclideanSpace ℂ (Fin (n + 1)))
      (c • (v : EuclideanSpace ℂ (Fin (n + 1))))) = ‖c‖ ^ 2 := by
    rw [inner_smul_right,
      ← inner_conj_symm (x : EuclideanSpace ℂ (Fin (n + 1))) (v : EuclideanSpace ℂ (Fin (n + 1)))]
    change (c * starRingEnd ℂ c).re = ‖c‖ ^ 2
    rw [mul_comm, RCLike.conj_mul]
    norm_cast
  have hsq : ‖(x : EuclideanSpace ℂ (Fin (n + 1))) -
      c • (v : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere v]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Three-vector Hermitian inequality**: for all unit vectors `u, v, w` in
`EuclideanSpace ℂ (Fin (n + 1))`,
`‖⟪u, v⟫_ℂ‖ * ‖⟪v, w⟫_ℂ‖ - √(1 - ‖⟪u, v⟫_ℂ‖²) * √(1 - ‖⟪v, w⟫_ℂ‖²) ≤ ‖⟪u, w⟫_ℂ‖`. -/
theorem norm_inner_mul_sub_sqrt_le_norm_inner
    (u v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ‖inner ℂ (u : EuclideanSpace ℂ (Fin (n + 1))) v‖ *
        ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) w‖ -
      Real.sqrt (1 - ‖inner ℂ (u : EuclideanSpace ℂ (Fin (n + 1))) v‖ ^ 2) *
        Real.sqrt (1 - ‖inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) w‖ ^ 2) ≤
      ‖inner ℂ (u : EuclideanSpace ℂ (Fin (n + 1))) w‖ := by
  let u' : EuclideanSpace ℂ (Fin (n + 1)) := u
  let v' : EuclideanSpace ℂ (Fin (n + 1)) := v
  let w' : EuclideanSpace ℂ (Fin (n + 1)) := w
  let u_perp : EuclideanSpace ℂ (Fin (n + 1)) := u' - inner ℂ v' u' • v'
  let w_perp : EuclideanSpace ℂ (Fin (n + 1)) := w' - inner ℂ v' w' • v'
  have hvv : inner ℂ v' v' = 1 := by
    simp [v', inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere v]
  have hvw_perp : inner ℂ v' w_perp = 0 := by
    rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hdecomp : inner ℂ u' v' * inner ℂ v' w' = inner ℂ u' w' - inner ℂ u_perp w_perp := by
    have hperp : inner ℂ u_perp w_perp = inner ℂ u' w' - inner ℂ u' v' * inner ℂ v' w' := by
      rw [inner_sub_left, inner_smul_left, hvw_perp, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]
      ring
    rw [hperp]
    ring
  have htri : ‖inner ℂ u' v'‖ * ‖inner ℂ v' w'‖ ≤ ‖inner ℂ u' w'‖ + ‖inner ℂ u_perp w_perp‖ := by
    rw [← norm_mul, hdecomp]
    exact norm_sub_le _ _
  have hcs : ‖inner ℂ u_perp w_perp‖ ≤
      Real.sqrt (1 - ‖inner ℂ u' v'‖ ^ 2) * Real.sqrt (1 - ‖inner ℂ v' w'‖ ^ 2) :=
    (norm_inner_le_norm u_perp w_perp).trans_eq <| by
      rw [norm_sub_inner_smul_eq_sqrt u v, norm_sub_inner_smul_eq_sqrt w v, norm_inner_symm v' u']
  linarith

/-- Projective form of the three-vector Hermitian inequality: for all
`p, q, r : ComplexProjectiveSpace n`,
`innerNorm p q * innerNorm q r - chordalDist p q * chordalDist q r ≤ innerNorm p r`. -/
theorem innerNorm_mul_sub_chordalDist_mul_le_innerNorm (p q r : ComplexProjectiveSpace n) :
    innerNorm p q * innerNorm q r - chordalDist p q * chordalDist q r ≤ innerNorm p r := by
  induction p using ComplexProjectiveSpace.inductionOn with | h u => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction r using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [chordalDist_def, chordalDist_def, innerNorm_mk, innerNorm_mk, innerNorm_mk]
  exact norm_inner_mul_sub_sqrt_le_norm_inner u v w

end OrbitAndThreeVector

/-! ### 3. Metric axioms, trigonometric identities, and sharp bi-Lipschitz bounds -/

section MetricAndBiLipschitz

variable {n : ℕ}

/-- Cosine of the Fubini–Study distance recovers the Hermitian overlap modulus `innerNorm`. -/
@[simp, grind =]
theorem cos_fubiniStudyDist (p q : ComplexProjectiveSpace n) :
    Real.cos (fubiniStudyDist p q) = innerNorm p q :=
  Real.cos_arccos (by linarith [innerNorm_nonneg p q]) (innerNorm_le_one p q)

/-- Sine of the Fubini–Study distance equals the chordal distance `chordalDist`. -/
@[simp, grind =]
theorem sin_fubiniStudyDist (p q : ComplexProjectiveSpace n) :
    Real.sin (fubiniStudyDist p q) = chordalDist p q :=
  Real.sin_arccos (innerNorm p q)

/-- Inverse trigonometric conversion between `fubiniStudyDist` and `chordalDist`. -/
theorem fubiniStudyDist_eq_arcsin_chordalDist (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist p q = Real.arcsin (chordalDist p q) :=
  Real.arccos_eq_arcsin (innerNorm_nonneg p q)

/-- Square of the chordal distance: `chordalDist p q ^ 2 = 1 - innerNorm p q ^ 2`. -/
theorem chordalDist_sq (p q : ComplexProjectiveSpace n) :
    chordalDist p q ^ 2 = 1 - innerNorm p q ^ 2 :=
  Real.sq_sqrt (by nlinarith [innerNorm_nonneg p q, innerNorm_le_one p q])

/-- Pythagorean identity between `innerNorm` and `chordalDist`. -/
theorem innerNorm_sq_add_chordalDist_sq (p q : ComplexProjectiveSpace n) :
    innerNorm p q ^ 2 + chordalDist p q ^ 2 = 1 := by
  rw [chordalDist_sq]
  ring

/-- The Fubini–Study distance from any projective point to itself is `0`. -/
@[simp, grind =]
theorem fubiniStudyDist_self (p : ComplexProjectiveSpace n) : fubiniStudyDist p p = 0 := by
  simp [fubiniStudyDist_def]

/-- The Fubini–Study distance is symmetric. -/
theorem fubiniStudyDist_comm (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist p q = fubiniStudyDist q p := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, innerNorm_comm]

/-- The Fubini–Study distance is nonnegative. -/
theorem fubiniStudyDist_nonneg (p q : ComplexProjectiveSpace n) : 0 ≤ fubiniStudyDist p q :=
  Real.arccos_nonneg _

/-- The Fubini–Study distance on `ComplexProjectiveSpace n` is bounded above by `π / 2`. -/
theorem fubiniStudyDist_le_pi_div_two (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist p q ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (innerNorm_nonneg p q)

/-- The Fubini–Study distance vanishes if and only if `p = q`. -/
@[simp, grind =]
theorem fubiniStudyDist_eq_zero_iff {p q : ComplexProjectiveSpace n} :
    fubiniStudyDist p q = 0 ↔ p = q := by
  rw [fubiniStudyDist_def, Real.arccos_eq_zero, ← innerNorm_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (innerNorm_le_one p q) h, fun h ↦ h.ge⟩

/-- The Fubini–Study distance is strictly positive if and only if `p ≠ q`. -/
theorem fubiniStudyDist_pos_iff {p q : ComplexProjectiveSpace n} :
    0 < fubiniStudyDist p q ↔ p ≠ q := by
  rw [fubiniStudyDist_def, Real.arccos_pos, innerNorm_lt_one_iff]

/-- Two projective points lie at maximal Fubini–Study distance `π / 2` if and only if they are
projectively orthogonal. -/
@[simp, grind =]
theorem fubiniStudyDist_eq_pi_div_two_iff {p q : ComplexProjectiveSpace n} :
    fubiniStudyDist p q = Real.pi / 2 ↔ IsOrthogonal p q := by
  rw [fubiniStudyDist_def, Real.arccos_eq_pi_div_two, isOrthogonal_iff]

/-- The Fubini–Study distance is strictly less than `π / 2` if and only if `p` and `q` are not
projectively orthogonal. -/
theorem fubiniStudyDist_lt_pi_div_two_iff {p q : ComplexProjectiveSpace n} :
    fubiniStudyDist p q < Real.pi / 2 ↔ ¬ IsOrthogonal p q := by
  rw [lt_iff_le_and_ne, Ne, fubiniStudyDist_eq_pi_div_two_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fubiniStudyDist_le_pi_div_two p q, h⟩⟩

/-- Triangle inequality for the Fubini–Study distance on `ComplexProjectiveSpace n`. -/
theorem fubiniStudyDist_triangle (p q r : ComplexProjectiveSpace n) :
    fubiniStudyDist p r ≤ fubiniStudyDist p q + fubiniStudyDist q r := by
  have hcos : Real.cos (fubiniStudyDist p q + fubiniStudyDist q r) ≤ innerNorm p r := by
    rw [Real.cos_add, cos_fubiniStudyDist, cos_fubiniStudyDist, sin_fubiniStudyDist,
      sin_fubiniStudyDist]
    exact innerNorm_mul_sub_chordalDist_mul_le_innerNorm p q r
  have h0 : 0 ≤ fubiniStudyDist p q + fubiniStudyDist q r :=
    add_nonneg (fubiniStudyDist_nonneg p q) (fubiniStudyDist_nonneg q r)
  have hpi : fubiniStudyDist p q + fubiniStudyDist q r ≤ Real.pi := by
    linarith [fubiniStudyDist_le_pi_div_two p q, fubiniStudyDist_le_pi_div_two q r]
  exact (fubiniStudyDist_def p r).trans_le
    ((Real.arccos_le_arccos hcos).trans_eq (Real.arccos_cos h0 hpi))

/-- Joint continuity of `fubiniStudyDist` on
`ComplexProjectiveSpace n × ComplexProjectiveSpace n`. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyDist :
    Continuous (fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦
      fubiniStudyDist pq.1 pq.2) :=
  continuous_innerNorm.arccos

/-- Left action of `U(n + 1)` preserves `fubiniStudyDist`. -/
@[simp, grind =]
theorem fubiniStudyDist_smul (A : unitaryGroup (Fin (n + 1)) ℂ) (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist (A • p) (A • q) = fubiniStudyDist p q := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, innerNorm_smul]

/-- The chordal distance from any projective point to itself is `0`. -/
@[simp, grind =]
theorem chordalDist_self (p : ComplexProjectiveSpace n) : chordalDist p p = 0 := by
  simp [chordalDist_def]

/-- The chordal distance is symmetric. -/
theorem chordalDist_comm (p q : ComplexProjectiveSpace n) :
    chordalDist p q = chordalDist q p := by
  rw [chordalDist_def, chordalDist_def, innerNorm_comm]

/-- The chordal distance is nonnegative. -/
theorem chordalDist_nonneg (p q : ComplexProjectiveSpace n) : 0 ≤ chordalDist p q :=
  Real.sqrt_nonneg _

/-- The chordal distance on `ComplexProjectiveSpace n` is bounded above by `1`. -/
theorem chordalDist_le_one (p q : ComplexProjectiveSpace n) : chordalDist p q ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (innerNorm p q)])

/-- The chordal distance vanishes if and only if `p = q`. -/
@[simp, grind =]
theorem chordalDist_eq_zero_iff {p q : ComplexProjectiveSpace n} :
    chordalDist p q = 0 ↔ p = q := by
  have hnn : 0 ≤ 1 - innerNorm p q ^ 2 := by nlinarith [innerNorm_nonneg p q, innerNorm_le_one p q]
  rw [chordalDist_def, Real.sqrt_eq_zero hnn]
  exact ⟨fun h ↦ innerNorm_eq_one_iff.mp (by nlinarith [innerNorm_nonneg p q]), fun h ↦ by simp [h]⟩

/-- The chordal distance is strictly positive if and only if `p ≠ q`. -/
theorem chordalDist_pos_iff {p q : ComplexProjectiveSpace n} :
    0 < chordalDist p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, chordalDist_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨chordalDist_nonneg p q, h⟩⟩

/-- Two projective points lie at maximal chordal distance `1` if and only if they are projectively
orthogonal. -/
@[simp, grind =]
theorem chordalDist_eq_one_iff {p q : ComplexProjectiveSpace n} :
    chordalDist p q = 1 ↔ IsOrthogonal p q := by
  refine ⟨fun h ↦ isOrthogonal_iff.mpr ?_, fun h ↦ by simp [chordalDist_def, isOrthogonal_iff.mp h]⟩
  have hsq := chordalDist_sq p q
  rw [h, one_pow] at hsq
  nlinarith

/-- The chordal distance is strictly less than `1` if and only if `p` and `q` are not projectively
orthogonal. -/
theorem chordalDist_lt_one_iff {p q : ComplexProjectiveSpace n} :
    chordalDist p q < 1 ↔ ¬ IsOrthogonal p q := by
  rw [lt_iff_le_and_ne, Ne, chordalDist_eq_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨chordalDist_le_one p q, h⟩⟩

/-- Triangle inequality for the chordal distance on `ComplexProjectiveSpace n`. -/
theorem chordalDist_triangle (p q r : ComplexProjectiveSpace n) :
    chordalDist p r ≤ chordalDist p q + chordalDist q r := by
  set α : ℝ := fubiniStudyDist p q
  set β : ℝ := fubiniStudyDist q r
  rcases le_or_gt (α + β) (Real.pi / 2) with hle | hgt
  · have hsin : Real.sin (fubiniStudyDist p r) ≤ Real.sin (α + β) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, fubiniStudyDist_nonneg p r]) hle
        (fubiniStudyDist_triangle p q r)
    rw [sin_fubiniStudyDist, Real.sin_add, sin_fubiniStudyDist, sin_fubiniStudyDist,
      cos_fubiniStudyDist, cos_fubiniStudyDist] at hsin
    nlinarith [chordalDist_nonneg p q, chordalDist_nonneg q r,
      innerNorm_le_one p q, innerNorm_le_one q r]
  · have hcos_le : Real.cos α ≤ Real.sin β := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, fubiniStudyDist_le_pi_div_two p q])
        (fubiniStudyDist_le_pi_div_two q r) (by linarith)
    have hsum_ge_one : 1 ≤ chordalDist p q + innerNorm p q := by
      nlinarith [innerNorm_sq_add_chordalDist_sq p q, chordalDist_nonneg p q, innerNorm_nonneg p q]
    linarith [sin_fubiniStudyDist q r, cos_fubiniStudyDist p q, chordalDist_le_one p r]

/-- Joint continuity of `chordalDist` on
`ComplexProjectiveSpace n × ComplexProjectiveSpace n`. -/
@[continuity, fun_prop]
theorem continuous_chordalDist :
    Continuous (fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦
      chordalDist pq.1 pq.2) := by
  simp only [chordalDist_def]
  fun_prop

/-- Left action of `U(n + 1)` preserves `chordalDist`. -/
@[simp, grind =]
theorem chordalDist_smul (A : unitaryGroup (Fin (n + 1)) ℂ) (p q : ComplexProjectiveSpace n) :
    chordalDist (A • p) (A • q) = chordalDist p q := by
  rw [chordalDist_def, chordalDist_def, innerNorm_smul]

/-- Upper chordal bound: `chordalDist p q ≤ fubiniStudyDist p q` for all `p, q`. -/
theorem chordalDist_le_fubiniStudyDist (p q : ComplexProjectiveSpace n) :
    chordalDist p q ≤ fubiniStudyDist p q := by
  rw [← sin_fubiniStudyDist]
  exact Real.sin_le (fubiniStudyDist_nonneg p q)

/-- Sharp Jordan lower bound relating the Fubini–Study and chordal distances:
`2 / π * fubiniStudyDist p q ≤ chordalDist p q` for all `p, q`. -/
theorem two_div_pi_mul_fubiniStudyDist_le_chordalDist (p q : ComplexProjectiveSpace n) :
    2 / Real.pi * fubiniStudyDist p q ≤ chordalDist p q := by
  rw [← sin_fubiniStudyDist]
  exact Real.mul_le_sin (fubiniStudyDist_nonneg p q) (fubiniStudyDist_le_pi_div_two p q)

/-- Sharp Jordan upper bound on `fubiniStudyDist` in terms of `chordalDist`:
`fubiniStudyDist p q ≤ π / 2 * chordalDist p q`. -/
theorem fubiniStudyDist_le_pi_div_two_mul_chordalDist (p q : ComplexProjectiveSpace n) :
    fubiniStudyDist p q ≤ Real.pi / 2 * chordalDist p q := by
  calc
    fubiniStudyDist p q = Real.pi / 2 * (2 / Real.pi * fubiniStudyDist p q) := by field_simp
    _ ≤ Real.pi / 2 * chordalDist p q :=
      mul_le_mul_of_nonneg_left (two_div_pi_mul_fubiniStudyDist_le_chordalDist p q)
        (half_pos Real.pi_pos).le

/-- Equality holds in `chordalDist p q ≤ fubiniStudyDist p q` if and only if `p = q`. -/
theorem chordalDist_eq_fubiniStudyDist_iff {p q : ComplexProjectiveSpace n} :
    chordalDist p q = fubiniStudyDist p q ↔ p = q := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
  have hlt := Real.sin_lt (fubiniStudyDist_pos_iff.mpr hne)
  rw [sin_fubiniStudyDist] at hlt
  linarith

/-- Strict inequality `chordalDist p q < fubiniStudyDist p q` holds if and only if `p ≠ q`. -/
theorem chordalDist_lt_fubiniStudyDist_iff {p q : ComplexProjectiveSpace n} :
    chordalDist p q < fubiniStudyDist p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, Ne, chordalDist_eq_fubiniStudyDist_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨chordalDist_le_fubiniStudyDist p q, h⟩⟩

/-- Equality holds in Jordan's bound `2 / π * fubiniStudyDist p q ≤ chordalDist p q` if and only
if `p = q` or `IsOrthogonal p q`. -/
theorem two_div_pi_mul_fubiniStudyDist_eq_chordalDist_iff {p q : ComplexProjectiveSpace n} :
    2 / Real.pi * fubiniStudyDist p q = chordalDist p q ↔ p = q ∨ IsOrthogonal p q := by
  refine ⟨fun heq ↦ by_contra fun hnor ↦ ?_, ?_⟩
  · push Not at hnor
    have hjordan := Real.mul_lt_sin (fubiniStudyDist_pos_iff.mpr hnor.1)
      (fubiniStudyDist_lt_pi_div_two_iff.mpr hnor.2)
    rw [sin_fubiniStudyDist] at hjordan
    linarith
  · rintro (rfl | horth)
    · simp
    · rw [fubiniStudyDist_eq_pi_div_two_iff.mpr horth, chordalDist_eq_one_iff.mpr horth]
      field_simp

/-- Equality holds in `fubiniStudyDist p q ≤ π / 2 * chordalDist p q` if and only if `p = q` or
`IsOrthogonal p q`. -/
theorem fubiniStudyDist_eq_pi_div_two_mul_chordalDist_iff {p q : ComplexProjectiveSpace n} :
    fubiniStudyDist p q = Real.pi / 2 * chordalDist p q ↔ p = q ∨ IsOrthogonal p q := by
  rw [← two_div_pi_mul_fubiniStudyDist_eq_chordalDist_iff]
  exact ⟨fun h ↦ by rw [h]; field_simp, fun h ↦ by rw [← h]; field_simp⟩

end MetricAndBiLipschitz

end

end TauCeti.ComplexProjectiveSpace
