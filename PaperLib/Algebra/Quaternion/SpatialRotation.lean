module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Unit Quaternions and Three-Dimensional Spatial Rotations

This module develops the canonical real quaternion calculus on `ℍ[ℝ]` (`Quaternion ℝ`) and
`EuclideanSpace ℝ (Fin 3)` for three-dimensional spatial rotations, building directly on
`Mathlib.Analysis.Quaternion`, `Mathlib.LinearAlgebra.CrossProduct`, and
`Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic`:

1. **Scalar–vector decomposition (`Quaternion.mkVec`, `Quaternion.vecPart`, `Quaternion.ofVec`)**:
   explicit identification of `ℍ[ℝ]` with pairs `(u, v) ∈ ℝ × EuclideanSpace ℝ (Fin 3)`,
   Hamilton's product law in inner and cross products, conjugation and reduced-norm identities, and
   the pure quaternion embedding `ofVec v = mkVec 0 v`.
2. **Spatial rotation action and axis–angle quaternions (`Quaternion.rotateVec`,
   `Quaternion.axisAngleQuat`)**:
   adjoint rotation action `rotateVec q v = (q * ofVec v * star q).vecPart`, group-action and
   linearity laws, preservation of the Euclidean inner product, norm, and cross product for unit
   quaternions (`normSq q = 1`), Rodrigues's rotation formula for `axisAngleQuat N θ`, axis
   invariance, kernel characterization (`±1`), and conjugation equivariance.
3. **Shortest-arc rotation quaternion (`Quaternion.arcQuat`)**:
   closed-form unit quaternion carrying a unit vector `U` to a non-antipodal unit vector `V`, its
   axis–angle identification at half the Euclidean angle `InnerProductGeometry.angle U V`, and the
   intertwining identity `axisAngleQuat V θ * arcQuat U V = arcQuat U V * axisAngleQuat U θ`.
4. **Concrete nontriviality witnesses**:
   explicit `90°` rotation about the `z`-axis via `axisAngleQuat` and `arcQuat` carrying the first
   standard basis vector to the second.

## Main declarations

* `Quaternion.mkVec`, `Quaternion.vecPart`, `Quaternion.ofVec`: scalar–vector construction, vector
  part projection, and pure quaternion embedding on `ℍ[ℝ]` and `EuclideanSpace ℝ (Fin 3)`.
* `Quaternion.mkVec_mul_mkVec`, `Quaternion.ofVec_mul_ofVec`: Hamilton's scalar–vector product law
  in terms of inner and cross products.
* `Quaternion.rotateVec`, `Quaternion.ofVec_rotateVec`, `Quaternion.rotateVec_mul`,
  `Quaternion.inner_rotateVec`, `Quaternion.norm_rotateVec`, `Quaternion.rotateVec_cross`:
  quaternionic spatial rotation action and its $\mathrm{SO}(3)$ invariance properties for unit
  quaternions.
* `Quaternion.axisAngleQuat`, `Quaternion.rotateVec_axisAngleQuat`,
  `Quaternion.rotateVec_axisAngleQuat_self`, `Quaternion.rotateVec_eq_id_iff_of_normSq_one`,
  `Quaternion.rotateVec_axisAngleQuat_eq_id_iff`: axis–angle unit quaternions, Rodrigues's rotation
  formula, fixed axis, and kernel characterization.
* `Quaternion.mul_axisAngleQuat_mul_star`, `Quaternion.axisAngleQuat_mul_eq_mul_axisAngleQuat`:
  conjugation equivariance and intertwining law for axis–angle quaternions.
* `Quaternion.arcQuat`, `Quaternion.normSq_arcQuat`, `Quaternion.rotateVec_arcQuat`,
  `Quaternion.arcQuat_eq_axisAngleQuat`, `Quaternion.axisAngleQuat_mul_arcQuat`: shortest-arc unit
  quaternion rotating a unit vector `U` to a non-antipodal unit vector `V`, its axis–angle
  identification, and intertwining with axis rotations.
* `Quaternion.rotateVec_axisAngleQuat_e2_quarter_pi`,
  `Quaternion.axisAngleQuat_e2_quarter_pi_ne_id`, `Quaternion.rotateVec_arcQuat_e0_e1`: concrete
  nontrivial spatial rotation witnesses on `EuclideanSpace ℝ (Fin 3)`.

## References

* Slawomir Breiter, Krzysztof Langner, *Kustaanheimo-Stiefel transformation with an arbitrary
  defining vector*, arXiv:1701.02147 (2017) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Scalar–vector decomposition and Hamilton's product formula -/

section ScalarVector

private lemma inner_euclidean_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma norm_sq_euclidean_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_fin3]; ring

private lemma cross_ofLp_coord (u v : EuclideanSpace ℝ (Fin 3)) :
    ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) 0 = u 1 * v 2 - u 2 * v 1) ∧
    ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) 1 = u 2 * v 0 - u 0 * v 2) ∧
    ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) 2 = u 0 * v 1 - u 1 * v 0) := by
  simp [cross_apply]

/-- Construct a real quaternion `⟨u, v 0, v 1, v 2⟩` from a scalar `u : ℝ` and a vector
`v : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  ⟨u, v 0, v 1, v 2⟩

/-- Explicit definition of `Quaternion.mkVec`. -/
theorem mkVec_def (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : mkVec u v = ⟨u, v 0, v 1, v 2⟩ := by
  rfl

@[simp, grind =] theorem re_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v).re = u := by rfl

@[simp, grind =] theorem imI_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v).imI = v 0 := by rfl

@[simp, grind =] theorem imJ_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v).imJ = v 1 := by rfl

@[simp, grind =] theorem imK_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v).imK = v 2 := by rfl

/-- Two scalar–vector quaternions are equal if and only if their scalar and vector parts agree. -/
theorem mkVec_inj {u₁ u₂ : ℝ} {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} :
    mkVec u₁ v₁ = mkVec u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg QuaternionAlgebra.re h, ?_⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  ext i; fin_cases i
  · simpa using congrArg QuaternionAlgebra.imI h
  · simpa using congrArg QuaternionAlgebra.imJ h
  · simpa using congrArg QuaternionAlgebra.imK h

@[simp, grind =] theorem mkVec_zero : mkVec 0 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext <;> simp [mkVec_def]

@[simp, grind =] theorem mkVec_add (u₁ u₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    mkVec u₁ v₁ + mkVec u₂ v₂ = mkVec (u₁ + u₂) (v₁ + v₂) := by ext <;> simp [mkVec_def]

@[simp, grind =] theorem mkVec_smul (c u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    c • mkVec u v = mkVec (c * u) (c • v) := by ext <;> simp [mkVec_def]

@[simp, grind =] theorem star_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    star (mkVec u v) = mkVec u (-v) := by ext <;> simp [mkVec_def]

/-- Reduced norm of a scalar–vector quaternion: `normSq (mkVec u v) = u ^ 2 + ‖v‖ ^ 2`. -/
theorem normSq_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    normSq (mkVec u v) = u ^ 2 + ‖v‖ ^ 2 := by
  rw [normSq_def', norm_sq_euclidean_fin3]
  simp only [re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec]; ring

/-- The three-dimensional Euclidean vector part `(q.imI, q.imJ, q.imK)` of a real quaternion
`q : ℍ[ℝ]`. -/
noncomputable def vecPart (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

/-- Explicit definition of `Quaternion.vecPart`. -/
theorem vecPart_def (q : ℍ[ℝ]) : vecPart q = WithLp.toLp 2 ![q.imI, q.imJ, q.imK] := by rfl

@[simp, grind =] theorem vecPart_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v).vecPart = v := by ext i; fin_cases i <;> simp [vecPart_def, mkVec_def]

@[simp, grind =] theorem mkVec_re_vecPart (q : ℍ[ℝ]) : mkVec q.re q.vecPart = q := by
  ext <;> simp [mkVec_def, vecPart_def]

@[simp, grind =] theorem vecPart_add (q₁ q₂ : ℍ[ℝ]) :
    (q₁ + q₂).vecPart = q₁.vecPart + q₂.vecPart := by ext i; fin_cases i <;> simp [vecPart_def]

@[simp, grind =] theorem vecPart_smul (c : ℝ) (q : ℍ[ℝ]) :
    (c • q).vecPart = c • q.vecPart := by ext i; fin_cases i <;> simp [vecPart_def]

@[simp, grind =] theorem vecPart_star (q : ℍ[ℝ]) : (star q).vecPart = -q.vecPart := by
  ext i; fin_cases i <;> simp [vecPart_def]

@[simp, grind =] theorem vecPart_zero : (0 : ℍ[ℝ]).vecPart = 0 := by
  ext i; fin_cases i <;> simp [vecPart_def]

@[simp, grind =] theorem vecPart_one : (1 : ℍ[ℝ]).vecPart = 0 := by
  ext i; fin_cases i <;> simp [vecPart_def]

@[simp, grind =] theorem vecPart_neg (q : ℍ[ℝ]) : (-q).vecPart = -q.vecPart := by
  ext i; fin_cases i <;> simp [vecPart_def]

/-- Hamilton's product formula in scalar–vector form:
`mkVec u v * mkVec u' v' = mkVec (u * u' - ⟪v, v'⟫) (u • v' + u' • v + v × v')`. -/
theorem mkVec_mul_mkVec (u u' : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    mkVec u v * mkVec u' v' =
      mkVec (u * u' - ⟪v, v'⟫)
        (u • v' + u' • v + WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')) := by
  have hc := cross_ofLp_coord v v'
  ext
  · rw [re_mul, re_mkVec, inner_euclidean_fin3]
    simp only [re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec]; ring
  · rw [imI_mul, imI_mkVec]
    simp only [re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hc.1]; ring
  · rw [imJ_mul, imJ_mkVec]
    simp only [re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hc.2.1]; ring
  · rw [imK_mul, imK_mkVec]
    simp only [re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hc.2.2]; ring

/-- Scalar part of the product of two scalar–vector quaternions. -/
theorem re_mkVec_mul_mkVec (u u' : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v * mkVec u' v').re = u * u' - ⟪v, v'⟫ := by
  rw [mkVec_mul_mkVec, re_mkVec]

/-- Vector part of the product of two scalar–vector quaternions. -/
theorem vecPart_mkVec_mul_mkVec (u u' : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    (mkVec u v * mkVec u' v').vecPart =
      u • v' + u' • v + WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v') := by
  rw [mkVec_mul_mkVec, vecPart_mkVec]

/-- Embed a three-dimensional Euclidean vector `v : EuclideanSpace ℝ (Fin 3)` as the pure
quaternion `mkVec 0 v = ⟨0, v 0, v 1, v 2⟩`. -/
noncomputable def ofVec (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := mkVec 0 v

/-- Explicit definition of `Quaternion.ofVec`. -/
theorem ofVec_def (v : EuclideanSpace ℝ (Fin 3)) : ofVec v = mkVec 0 v := by rfl

@[simp, grind =] theorem re_ofVec (v : EuclideanSpace ℝ (Fin 3)) : (ofVec v).re = 0 := by rfl

@[simp, grind =] theorem vecPart_ofVec (v : EuclideanSpace ℝ (Fin 3)) : (ofVec v).vecPart = v :=
  vecPart_mkVec 0 v

theorem ofVec_inj {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} : ofVec v₁ = ofVec v₂ ↔ v₁ = v₂ := by
  simp [ofVec_def, mkVec_inj]

@[simp, grind =] theorem ofVec_zero : ofVec (0 : EuclideanSpace ℝ (Fin 3)) = 0 := mkVec_zero

@[simp, grind =] theorem ofVec_add (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ofVec (v₁ + v₂) = ofVec v₁ + ofVec v₂ := by
  rw [ofVec_def, ofVec_def, ofVec_def, mkVec_add, zero_add]

@[simp, grind =] theorem ofVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ofVec (c • v) = c • ofVec v := by rw [ofVec_def, ofVec_def, mkVec_smul, mul_zero]

@[simp, grind =] theorem star_ofVec (v : EuclideanSpace ℝ (Fin 3)) : star (ofVec v) = -ofVec v := by
  ext <;> simp [ofVec_def, mkVec_def]

/-- Reduced norm of a pure quaternion: `normSq (ofVec v) = ‖v‖ ^ 2`. -/
theorem normSq_ofVec (v : EuclideanSpace ℝ (Fin 3)) : normSq (ofVec v) = ‖v‖ ^ 2 := by
  rw [ofVec_def, normSq_mkVec, zero_pow two_ne_zero, zero_add]

/-- Product of two pure quaternions: `ofVec u * ofVec v = mkVec (-⟪u, v⟫) (u × v)`. -/
theorem ofVec_mul_ofVec (u v : EuclideanSpace ℝ (Fin 3)) :
    ofVec u * ofVec v = mkVec (-⟪u, v⟫) (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
  rw [ofVec_def, ofVec_def, mkVec_mul_mkVec]; simp

end ScalarVector

/-! ### 2. Spatial rotation action and axis–angle unit quaternions -/

section SpatialRotation

private lemma re_mul_symm (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
  simp only [re_mul]; ring

private lemma star_mul_self_eq_one {q : ℍ[ℝ]} (hq : normSq q = 1) : star q * q = 1 := by
  rw [star_mul_self, hq, coe_one]

private lemma self_mul_star_eq_one {q : ℍ[ℝ]} (hq : normSq q = 1) : q * star q = 1 := by
  rw [self_mul_star, hq, coe_one]

private lemma dotProduct_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫ := by
  rw [inner_euclidean_fin3, dotProduct, Fin.sum_univ_three]

/-- Adjoint spatial action of a real quaternion `q : ℍ[ℝ]` on `v : EuclideanSpace ℝ (Fin 3)`,
defined as the vector part of `q * ofVec v * star q`. When `normSq q = 1`, this is a proper
three-dimensional Euclidean rotation. -/
noncomputable def rotateVec (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (q * ofVec v * star q).vecPart

/-- Explicit definition of `Quaternion.rotateVec`. -/
theorem rotateVec_def (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec q v = (q * ofVec v * star q).vecPart := by rfl

/-- Conjugation of a pure quaternion `ofVec v` by any quaternion `q` remains pure and equals
`ofVec (rotateVec q v)`. -/
theorem ofVec_rotateVec (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    ofVec (rotateVec q v) = q * ofVec v * star q := by
  have hre : (q * ofVec v * star q).re = 0 := by
    calc (q * ofVec v * star q).re
        = (q * (ofVec v * star q)).re := by rw [mul_assoc]
      _ = (ofVec v * star q * q).re := re_mul_symm q (ofVec v * star q)
      _ = (ofVec v * (star q * q)).re := by rw [mul_assoc]
      _ = 0 := by rw [star_mul_self, mul_coe_eq_smul, re_smul, re_ofVec, smul_zero]
  have h0 :
      ofVec (rotateVec q v) =
        mkVec (q * ofVec v * star q).re (q * ofVec v * star q).vecPart := by
    rw [hre, ofVec_def, rotateVec_def]
  exact h0.trans (mkVec_re_vecPart (q * ofVec v * star q))

@[simp, grind =] theorem rotateVec_one (v : EuclideanSpace ℝ (Fin 3)) : rotateVec 1 v = v := by
  simp [rotateVec_def]

/-- Associativity of the quaternionic rotation action:
`rotateVec (q₁ * q₂) v = rotateVec q₁ (rotateVec q₂ v)`. -/
theorem rotateVec_mul (q₁ q₂ : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec (q₁ * q₂) v = rotateVec q₁ (rotateVec q₂ v) := by
  apply ofVec_inj.mp
  rw [ofVec_rotateVec, ofVec_rotateVec, ofVec_rotateVec, star_mul]
  simp only [mul_assoc]

@[simp, grind =] theorem rotateVec_neg (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec (-q) v = rotateVec q v := by simp [rotateVec_def]

@[simp, grind =] theorem rotateVec_add (q : ℍ[ℝ]) (u v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec q (u + v) = rotateVec q u + rotateVec q v := by
  simp [rotateVec_def, mul_add, add_mul]

@[simp, grind =] theorem rotateVec_smul (q : ℍ[ℝ]) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec q (c • v) = c • rotateVec q v := by simp [rotateVec_def]

private lemma ofVec_rotateVec_mul_ofVec_rotateVec {q : ℍ[ℝ]} (hq : normSq q = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ofVec (rotateVec q u) * ofVec (rotateVec q v) = q * (ofVec u * ofVec v) * star q := by
  rw [ofVec_rotateVec, ofVec_rotateVec]
  calc (q * ofVec u * star q) * (q * ofVec v * star q)
      = q * ofVec u * (star q * q) * ofVec v * star q := by simp only [mul_assoc]
    _ = q * (ofVec u * ofVec v) * star q := by
      rw [star_mul_self_eq_one hq, mul_one]; simp only [mul_assoc]

/-- Every unit quaternion (`normSq q = 1`) preserves the Euclidean inner product on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_rotateVec {q : ℍ[ℝ]} (hq : normSq q = 1) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪rotateVec q u, rotateVec q v⟫ = ⟪u, v⟫ := by
  have hre := congrArg QuaternionAlgebra.re (ofVec_rotateVec_mul_ofVec_rotateVec hq u v)
  rw [ofVec_mul_ofVec, re_mkVec] at hre
  have hconj_re : (q * (ofVec u * ofVec v) * star q).re = (ofVec u * ofVec v).re := by
    calc (q * (ofVec u * ofVec v) * star q).re
        = (q * ((ofVec u * ofVec v) * star q)).re := by rw [mul_assoc]
      _ = ((ofVec u * ofVec v) * star q * q).re := re_mul_symm q ((ofVec u * ofVec v) * star q)
      _ = ((ofVec u * ofVec v) * (star q * q)).re := by rw [mul_assoc]
      _ = (ofVec u * ofVec v).re := by rw [star_mul_self_eq_one hq, mul_one]
  rw [hconj_re, ofVec_mul_ofVec, re_mkVec] at hre
  linarith

/-- Every unit quaternion (`normSq q = 1`) preserves Euclidean norms on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_rotateVec {q : ℍ[ℝ]} (hq : normSq q = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateVec q v‖ = ‖v‖ := by
  have hsq : ‖rotateVec q v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rotateVec hq]
  nlinarith [norm_nonneg (rotateVec q v), norm_nonneg v]

/-- Every unit quaternion (`normSq q = 1`) preserves the three-dimensional cross product
(confirming proper orientation-preserving $\mathrm{SO}(3)$ action). -/
theorem rotateVec_cross {q : ℍ[ℝ]} (hq : normSq q = 1) (u v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec q (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) =
      WithLp.toLp 2 (WithLp.ofLp (rotateVec q u) ⨯₃ WithLp.ofLp (rotateVec q v)) := by
  have hdecomp :
      ofVec u * ofVec v =
        ((-⟪u, v⟫ : ℝ) : ℍ[ℝ]) + ofVec (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
    rw [ofVec_mul_ofVec]; ext <;> simp [mkVec_def, ofVec_def]
  have hconj :
      q * (ofVec u * ofVec v) * star q =
        ((-⟪u, v⟫ : ℝ) : ℍ[ℝ]) +
          ofVec (rotateVec q (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v))) := by
    rw [hdecomp, mul_add, add_mul, ofVec_rotateVec]; congr 1
    rw [mul_coe_eq_smul, smul_mul_assoc, self_mul_star_eq_one hq, Algebra.smul_def, mul_one]; rfl
  have hvec := congrArg vecPart ((ofVec_rotateVec_mul_ofVec_rotateVec hq u v).trans hconj)
  rw [ofVec_mul_ofVec, vecPart_mkVec, vecPart_add, vecPart_ofVec] at hvec
  have hre0 : vecPart ((-⟪u, v⟫ : ℝ) : ℍ[ℝ]) = 0 := by
    ext i; fin_cases i <;> simp [vecPart_def]
  rw [hre0, zero_add] at hvec
  exact hvec.symm

/-- Axis–angle quaternion `cos θ + (sin θ) N` for an axis `N : EuclideanSpace ℝ (Fin 3)` and
half-angle `θ : ℝ` (representing rotation by angle `2 * θ` about `N` when `‖N‖ = 1`). -/
noncomputable def axisAngleQuat (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℍ[ℝ] :=
  mkVec (Real.cos θ) (Real.sin θ • N)

/-- Explicit definition of `Quaternion.axisAngleQuat`. -/
theorem axisAngleQuat_def (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    axisAngleQuat N θ = mkVec (Real.cos θ) (Real.sin θ • N) := by rfl

@[simp, grind =] theorem re_axisAngleQuat (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    (axisAngleQuat N θ).re = Real.cos θ := by rfl

@[simp, grind =] theorem vecPart_axisAngleQuat (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    (axisAngleQuat N θ).vecPart = Real.sin θ • N := vecPart_mkVec _ _

/-- For a unit axis `‖N‖ = 1`, `axisAngleQuat N θ` is a unit quaternion (`normSq = 1`). -/
theorem normSq_axisAngleQuat {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ : ℝ) :
    normSq (axisAngleQuat N θ) = 1 := by
  rw [axisAngleQuat_def, normSq_mkVec, norm_smul, Real.norm_eq_abs, hN, mul_one, sq_abs]
  exact Real.cos_sq_add_sin_sq θ

@[simp, grind =] theorem star_axisAngleQuat (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    star (axisAngleQuat N θ) = axisAngleQuat N (-θ) := by
  rw [axisAngleQuat_def, axisAngleQuat_def, star_mkVec, Real.cos_neg, Real.sin_neg, neg_smul]

@[simp, grind =] theorem axisAngleQuat_zero (N : EuclideanSpace ℝ (Fin 3)) :
    axisAngleQuat N 0 = 1 := by ext <;> simp [axisAngleQuat_def, mkVec_def]

/-- One-parameter subgroup law: for a unit axis `‖N‖ = 1`,
`axisAngleQuat N θ₁ * axisAngleQuat N θ₂ = axisAngleQuat N (θ₁ + θ₂)`. -/
theorem axisAngleQuat_add {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ₁ θ₂ : ℝ) :
    axisAngleQuat N θ₁ * axisAngleQuat N θ₂ = axisAngleQuat N (θ₁ + θ₂) := by
  rw [axisAngleQuat_def, axisAngleQuat_def, axisAngleQuat_def, mkVec_mul_mkVec]
  have hinner : ⟪Real.sin θ₁ • N, Real.sin θ₂ • N⟫ = Real.sin θ₁ * Real.sin θ₂ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hN]; ring
  have hcross : WithLp.ofLp (Real.sin θ₁ • N) ⨯₃ WithLp.ofLp (Real.sin θ₂ • N) = 0 := by
    change (Real.sin θ₁ • WithLp.ofLp N) ⨯₃ (Real.sin θ₂ • WithLp.ofLp N) = 0
    rw [LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero]
  rw [hinner, hcross, WithLp.toLp_zero, add_zero, Real.cos_add, Real.sin_add]
  congr 1; rw [smul_smul, smul_smul, ← add_smul]; ring_nf

/-- Negating the rotation axis is equivalent to negating the half-angle. -/
theorem axisAngleQuat_neg_axis (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    axisAngleQuat (-N) θ = axisAngleQuat N (-θ) := by
  rw [axisAngleQuat_def, axisAngleQuat_def, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

/-- For a unit axis `‖N‖ = 1`, `axisAngleQuat N θ * star (axisAngleQuat N θ) = 1`. -/
theorem axisAngleQuat_mul_star {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ : ℝ) :
    axisAngleQuat N θ * star (axisAngleQuat N θ) = 1 :=
  self_mul_star_eq_one (normSq_axisAngleQuat hN θ)

/-- Rodrigues's rotation formula: for a unit axis `‖N‖ = 1` and half-angle `θ`, the action of
`axisAngleQuat N θ` rotates `v` by angle `2 * θ` about `N`:
`rotateVec (axisAngleQuat N θ) v = cos(2θ) • v + sin(2θ) • (N × v) + (1 - cos(2θ)) • ⟪N, v⟫ • N`. -/
theorem rotateVec_axisAngleQuat {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec (axisAngleQuat N θ) v =
      Real.cos (2 * θ) • v +
        Real.sin (2 * θ) • WithLp.toLp 2 (WithLp.ofLp N ⨯₃ WithLp.ofLp v) +
        (1 - Real.cos (2 * θ)) • (⟪N, v⟫ • N) := by
  have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have htriple :
      WithLp.toLp 2 ((WithLp.ofLp N ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp N) = v - ⟪N, v⟫ • N := by
    ext i; rw [PiLp.sub_apply, PiLp.smul_apply]
    change ((WithLp.ofLp N ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp N) i = v i - ⟪N, v⟫ • N i
    rw [cross_cross_eq_smul_sub_smul, dotProduct_ofLp, dotProduct_ofLp, hNN, real_inner_comm]; simp
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h1cos2 : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by linarith
  rw [rotateVec_def, axisAngleQuat_def, ofVec_def, star_mkVec, mkVec_mul_mkVec,
    vecPart_mkVec_mul_mkVec, zero_smul, add_zero, mul_zero, zero_sub, real_inner_smul_left]
  have hcross1 :
      WithLp.ofLp (Real.sin θ • N) ⨯₃ WithLp.ofLp v =
        Real.sin θ • (WithLp.ofLp N ⨯₃ WithLp.ofLp v) := by
    change (Real.sin θ • WithLp.ofLp N) ⨯₃ WithLp.ofLp v = _; rw [LinearMap.map_smul₂]
  have hanti : WithLp.ofLp v ⨯₃ WithLp.ofLp N = -(WithLp.ofLp N ⨯₃ WithLp.ofLp v) :=
    (cross_anticomm (WithLp.ofLp N) (WithLp.ofLp v)).symm
  have hcross2 :
      WithLp.toLp 2
        (WithLp.ofLp (Real.cos θ • v +
            WithLp.toLp 2 (Real.sin θ • (WithLp.ofLp N ⨯₃ WithLp.ofLp v))) ⨯₃
          WithLp.ofLp (-(Real.sin θ • N))) =
      (Real.sin θ * Real.cos θ) • WithLp.toLp 2 (WithLp.ofLp N ⨯₃ WithLp.ofLp v) -
        (Real.sin θ ^ 2) • (v - ⟪N, v⟫ • N) := by
    change WithLp.toLp 2
      ((Real.cos θ • WithLp.ofLp v + Real.sin θ • (WithLp.ofLp N ⨯₃ WithLp.ofLp v)) ⨯₃
        (-(Real.sin θ • WithLp.ofLp N))) = _
    rw [map_neg, map_smul, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
      hanti, smul_neg, smul_add, smul_neg, neg_add, neg_neg, smul_smul, smul_smul, ← sq,
      WithLp.toLp_add, WithLp.toLp_neg, WithLp.toLp_smul, WithLp.toLp_smul, htriple,
      ← sub_eq_add_neg]
  rw [hcross1, hcross2, WithLp.toLp_smul, h1cos2, hcos2, hsin2]
  module

/-- Rotation about a unit axis `N` fixes `N`. -/
theorem rotateVec_axisAngleQuat_self {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ : ℝ) :
    rotateVec (axisAngleQuat N θ) N = N := by
  rw [rotateVec_axisAngleQuat hN θ N, cross_self, WithLp.toLp_zero, smul_zero, add_zero,
    real_inner_self_eq_norm_sq, hN, one_pow, one_smul, ← add_smul]
  simp

/-- Kernel of the double cover `S³ → SO(3)`: a unit quaternion acts as the identity on
`EuclideanSpace ℝ (Fin 3)` if and only if it equals `1` or `-1`. -/
theorem rotateVec_eq_id_iff_of_normSq_one {q : ℍ[ℝ]} (hq : normSq q = 1) :
    (∀ v : EuclideanSpace ℝ (Fin 3), rotateVec q v = v) ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro hid
    have hcomm : ∀ v : EuclideanSpace ℝ (Fin 3), q * ofVec v = ofVec v * q := fun v ↦ by
      have hv := congrArg ofVec (hid v); rw [ofVec_rotateVec] at hv
      calc q * ofVec v = (q * ofVec v * star q) * q := by
            rw [mul_assoc, mul_assoc, star_mul_self_eq_one hq, mul_one]
        _ = ofVec v * q := by rw [hv]
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    have hJ : q.imJ = 0 := by
      have hk := congrArg QuaternionAlgebra.imK (hcomm e0)
      simp only [imK_mul, ofVec_def, re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, e0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk; linarith
    have hK : q.imK = 0 := by
      have hj := congrArg QuaternionAlgebra.imJ (hcomm e0)
      simp only [imJ_mul, ofVec_def, re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, e0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj; linarith
    have hI : q.imI = 0 := by
      have hk := congrArg QuaternionAlgebra.imK (hcomm e1)
      simp only [imK_mul, ofVec_def, re_mkVec, imI_mkVec, imJ_mkVec, imK_mkVec, e1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk; linarith
    have hre2 : q.re ^ 2 = 1 := by rw [normSq_def'] at hq; nlinarith
    rcases sq_eq_one_iff.mp hre2 with hre | hre
    · left; ext <;> simp [hre, hI, hJ, hK]
    · right; ext <;> simp [hre, hI, hJ, hK]
  · rintro (rfl | rfl) v
    · exact rotateVec_one v
    · rw [rotateVec_neg, rotateVec_one]

/-- For a unit axis `‖N‖ = 1`, `axisAngleQuat N θ` acts as the identity on
`EuclideanSpace ℝ (Fin 3)` if and only if `Real.sin θ = 0`. -/
theorem rotateVec_axisAngleQuat_eq_id_iff {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) (θ : ℝ) :
    (∀ v : EuclideanSpace ℝ (Fin 3), rotateVec (axisAngleQuat N θ) v = v) ↔ Real.sin θ = 0 := by
  rw [rotateVec_eq_id_iff_of_normSq_one (normSq_axisAngleQuat hN θ)]
  have hNne : N ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hN; norm_num at hN
  constructor
  · rintro (h | h)
    · have hv := congrArg vecPart h; rw [vecPart_axisAngleQuat, vecPart_one] at hv
      exact (smul_eq_zero.mp hv).resolve_right hNne
    · have hv := congrArg vecPart h
      rw [vecPart_axisAngleQuat, vecPart_neg, vecPart_one, neg_zero] at hv
      exact (smul_eq_zero.mp hv).resolve_right hNne
  · intro hsin
    have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_one_iff.mp hcos2 with hcos | hcos
    · left; ext <;> simp [axisAngleQuat_def, mkVec_def, hcos, hsin]
    · right; ext <;> simp [axisAngleQuat_def, mkVec_def, hcos, hsin]

/-- Conjugation equivariance of axis–angle quaternions: for any unit quaternion `q`
(`normSq q = 1`), conjugating `axisAngleQuat U θ` by `q` rotates the axis `U` by `q`. -/
theorem mul_axisAngleQuat_mul_star {q : ℍ[ℝ]} (hq : normSq q = 1)
    (U : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    q * axisAngleQuat U θ * star q = axisAngleQuat (rotateVec q U) θ := by
  have hdecomp (V : EuclideanSpace ℝ (Fin 3)) :
      axisAngleQuat V θ = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • ofVec V := by
    ext <;> simp [axisAngleQuat_def, mkVec_def, ofVec_def]
  rw [hdecomp U, hdecomp (rotateVec q U), mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ofVec_rotateVec]
  congr 1
  rw [mul_coe_eq_smul, smul_mul_assoc, self_mul_star_eq_one hq, Algebra.smul_def, mul_one]; rfl

/-- Intertwining law: if a unit quaternion `q` rotates `U` to `V`, then
`axisAngleQuat V θ * q = q * axisAngleQuat U θ`. -/
theorem axisAngleQuat_mul_eq_mul_axisAngleQuat {q : ℍ[ℝ]} (hq : normSq q = 1)
    {U V : EuclideanSpace ℝ (Fin 3)} (hUV : rotateVec q U = V) (θ : ℝ) :
    axisAngleQuat V θ * q = q * axisAngleQuat U θ := by
  rw [← hUV, ← mul_axisAngleQuat_mul_star hq U θ, mul_assoc, mul_assoc,
    star_mul_self_eq_one hq, mul_one]

end SpatialRotation

/-! ### 3. Shortest-arc rotation quaternion -/

section ShortestArc

/-- Shortest-arc unit quaternion rotating a unit vector `U` to a non-antipodal unit vector `V`
(`⟪U, V⟫ ≠ -1`):
`arcQuat U V = (√(2 * (1 + ⟪U, V⟫)))⁻¹ • mkVec (1 + ⟪U, V⟫) (U × V)`. -/
noncomputable def arcQuat (U V : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (Real.sqrt (2 * (1 + ⟪U, V⟫)))⁻¹ •
    mkVec (1 + ⟪U, V⟫) (WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp V))

/-- Explicit definition of `Quaternion.arcQuat`. -/
theorem arcQuat_def (U V : EuclideanSpace ℝ (Fin 3)) :
    arcQuat U V =
      (Real.sqrt (2 * (1 + ⟪U, V⟫)))⁻¹ •
        mkVec (1 + ⟪U, V⟫) (WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp V)) := by rfl

private lemma norm_sq_cross_eq (U V : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp V)‖ ^ 2 = ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫ ^ 2 := by
  have hc := cross_ofLp_coord U V
  rw [norm_sq_euclidean_fin3, norm_sq_euclidean_fin3, norm_sq_euclidean_fin3,
    inner_euclidean_fin3]
  simp only [hc.1, hc.2.1, hc.2.2]; ring

private lemma one_add_inner_pos {U V : EuclideanSpace ℝ (Fin 3)}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U, V⟫ ≠ -1) : 0 < 1 + ⟪U, V⟫ := by
  have hcs : |⟪U, V⟫| ≤ 1 := by simpa [hU, hV] using abs_real_inner_le_norm U V
  linarith [lt_of_le_of_ne (abs_le.mp hcs).1 hUV.symm]

/-- For non-antipodal unit vectors `U, V`, `arcQuat U V` is a unit quaternion (`normSq = 1`). -/
theorem normSq_arcQuat {U V : EuclideanSpace ℝ (Fin 3)}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U, V⟫ ≠ -1) :
    normSq (arcQuat U V) = 1 := by
  have h2pos : 0 < 2 * (1 + ⟪U, V⟫) := by linarith [one_add_inner_pos hU hV hUV]
  rw [arcQuat_def, normSq_smul, normSq_mkVec, norm_sq_cross_eq, hU, hV]
  have hnum : (1 + ⟪U, V⟫) ^ 2 + (1 ^ 2 * 1 ^ 2 - ⟪U, V⟫ ^ 2) = 2 * (1 + ⟪U, V⟫) := by ring
  rw [hnum, inv_pow, Real.sq_sqrt h2pos.le]
  exact inv_mul_cancel₀ h2pos.ne'

/-- For non-antipodal unit vectors `U, V`, `arcQuat U V` rotates `U` to `V`. -/
theorem rotateVec_arcQuat {U V : EuclideanSpace ℝ (Fin 3)}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U, V⟫ ≠ -1) :
    rotateVec (arcQuat U V) U = V := by
  have h2pos : 0 < 2 * (1 + ⟪U, V⟫) := by linarith [one_add_inner_pos hU hV hUV]
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV, one_pow]
  set s : ℝ := (Real.sqrt (2 * (1 + ⟪U, V⟫)))⁻¹
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp V)
  set c : ℝ := 1 + ⟪U, V⟫
  set q₀ : ℍ[ℝ] := mkVec c w
  have hsq : s ^ 2 = (2 * c)⁻¹ := by
    rw [show s = (Real.sqrt (2 * c))⁻¹ from rfl, inv_pow, Real.sq_sqrt h2pos.le]
  have hrot : rotateVec (arcQuat U V) U = (s ^ 2) • rotateVec q₀ U := by
    rw [arcQuat_def, rotateVec_def, rotateVec_def]
    change (s • q₀ * ofVec U * star (s • q₀)).vecPart = s ^ 2 • (q₀ * ofVec U * star q₀).vecPart
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq, vecPart_smul]
  have hwU_inner : ⟪w, U⟫ = 0 := by
    rw [real_inner_comm, ← dotProduct_ofLp]; exact dot_self_cross (WithLp.ofLp U) (WithLp.ofLp V)
  have hwU_cross : WithLp.toLp 2 (WithLp.ofLp w ⨯₃ WithLp.ofLp U) = V - ⟪U, V⟫ • U := by
    ext i; rw [PiLp.sub_apply, PiLp.smul_apply]
    change ((WithLp.ofLp U ⨯₃ WithLp.ofLp V) ⨯₃ WithLp.ofLp U) i = V i - ⟪U, V⟫ • U i
    rw [cross_cross_eq_smul_sub_smul, dotProduct_ofLp, dotProduct_ofLp, hUU, real_inner_comm]; simp
  have hU_cross_w : WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp w) = -(V - ⟪U, V⟫ • U) := by
    rw [← hwU_cross, ← WithLp.toLp_neg, cross_anticomm]
  have hV_cross_w : WithLp.toLp 2 (WithLp.ofLp V ⨯₃ WithLp.ofLp w) = U - ⟪U, V⟫ • V := by
    ext i; rw [PiLp.sub_apply, PiLp.smul_apply]
    change (WithLp.ofLp V ⨯₃ (WithLp.ofLp U ⨯₃ WithLp.ofLp V)) i = U i - ⟪U, V⟫ • V i
    rw [cross_cross_eq_smul_sub_smul', dotProduct_ofLp, dotProduct_ofLp, hVV, real_inner_comm]; simp
  have hq0 : rotateVec q₀ U = (2 * c) • V := by
    rw [rotateVec_def, ofVec_def]
    change (mkVec c w * mkVec 0 U * star (mkVec c w)).vecPart = (2 * c) • V
    rw [star_mkVec, mkVec_mul_mkVec, vecPart_mkVec_mul_mkVec, zero_smul, add_zero, hwU_inner,
      mul_zero, zero_sub, neg_zero, zero_smul, zero_add, hwU_cross]
    have hcross_final :
        WithLp.toLp 2 (WithLp.ofLp (c • U + (V - ⟪U, V⟫ • U)) ⨯₃ WithLp.ofLp (-w)) =
          -((c - ⟪U, V⟫) • (-(V - ⟪U, V⟫ • U)) + (U - ⟪U, V⟫ • V)) := by
      have hlin : c • U + (V - ⟪U, V⟫ • U) = (c - ⟪U, V⟫) • U + V := by module
      rw [hlin]
      change WithLp.toLp 2 (((c - ⟪U, V⟫) • WithLp.ofLp U + WithLp.ofLp V) ⨯₃ (-WithLp.ofLp w)) = _
      rw [map_neg, LinearMap.map_add₂, LinearMap.map_smul₂, WithLp.toLp_neg, WithLp.toLp_add,
        WithLp.toLp_smul, hU_cross_w, hV_cross_w]
    rw [hcross_final, show c = 1 + ⟪U, V⟫ from rfl]; module
  rw [hrot, hsq, hq0, smul_smul, inv_mul_cancel₀ h2pos.ne', one_smul]

/-- Axis–angle identification of `arcQuat U V`: when `U, V` are unit vectors forming angle
`a = InnerProductGeometry.angle U V` with `0 < Real.sin a` and unit normal
`n = (Real.sin a)⁻¹ • (U × V)`, `arcQuat U V = axisAngleQuat n (a / 2)`. -/
theorem arcQuat_eq_axisAngleQuat {U V : EuclideanSpace ℝ (Fin 3)}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hsin : 0 < Real.sin (InnerProductGeometry.angle U V)) :
    arcQuat U V =
      axisAngleQuat
        ((Real.sin (InnerProductGeometry.angle U V))⁻¹ •
          WithLp.toLp 2 (WithLp.ofLp U ⨯₃ WithLp.ofLp V))
        (InnerProductGeometry.angle U V / 2) := by
  set a := InnerProductGeometry.angle U V
  have ha0 : 0 ≤ a := InnerProductGeometry.angle_nonneg U V
  have hapi : a ≤ Real.pi := InnerProductGeometry.angle_le_pi U V
  have hcos_a : Real.cos a = ⟪U, V⟫ := by simpa [a, hU, hV] using InnerProductGeometry.cos_angle U V
  have hcos_half_nonneg : 0 ≤ Real.cos (a / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_half_sq : 2 * Real.cos (a / 2) ^ 2 = 1 + Real.cos a := by
    have h := Real.cos_two_mul (a / 2); rw [show 2 * (a / 2) = a by ring] at h; linarith
  have hsqrt : Real.sqrt (2 * (1 + ⟪U, V⟫)) = 2 * Real.cos (a / 2) := by
    rw [show 2 * (1 + ⟪U, V⟫) = (2 * Real.cos (a / 2)) ^ 2 by rw [← hcos_a]; linarith,
      Real.sqrt_sq (by linarith)]
  have hsin_eq : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    have h := Real.sin_two_mul (a / 2); rwa [show 2 * (a / 2) = a by ring] at h
  have hcos_half_pos : 0 < Real.cos (a / 2) :=
    lt_of_le_of_ne hcos_half_nonneg fun h0 ↦ by rw [← h0, mul_zero] at hsin_eq; linarith
  have hsin_half_ne : Real.sin (a / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hsin_eq; linarith
  rw [arcQuat_def, axisAngleQuat_def, mkVec_smul, hsqrt]
  congr 1
  · rw [← hcos_a, ← hcos_half_sq]; field_simp [hcos_half_pos.ne']
  · rw [smul_smul]; congr 1; rw [hsin_eq]; field_simp [hcos_half_pos.ne', hsin_half_ne]

/-- Intertwining of axis rotations by the shortest-arc quaternion:
`axisAngleQuat V θ * arcQuat U V = arcQuat U V * axisAngleQuat U θ`. -/
theorem axisAngleQuat_mul_arcQuat {U V : EuclideanSpace ℝ (Fin 3)}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U, V⟫ ≠ -1) (θ : ℝ) :
    axisAngleQuat V θ * arcQuat U V = arcQuat U V * axisAngleQuat U θ :=
  axisAngleQuat_mul_eq_mul_axisAngleQuat (normSq_arcQuat hU hV hUV)
    (rotateVec_arcQuat hU hV hUV) θ

end ShortestArc

/-! ### 4. Concrete nontrivial spatial rotation witnesses -/

section Witnesses

private lemma norm_std_basis_vec {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin3]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

/-- Concrete `90°` rotation witness: rotating `e₀ = (1, 0, 0)` about `e₂ = (0, 0, 1)` by half-angle
`π / 4` (full angle `π / 2`) sends `e₀` to `e₁ = (0, 1, 0)`. -/
theorem rotateVec_axisAngleQuat_e2_quarter_pi :
    rotateVec (axisAngleQuat (WithLp.toLp 2 ![0, 0, 1]) (Real.pi / 4))
      (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, 1, 0] := by
  have he2 : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_std_basis_vec (by norm_num)
  rw [rotateVec_axisAngleQuat he2 (Real.pi / 4), show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hinner :
      ⟪(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![1, 0, 0]⟫ = 0 := by
    rw [inner_euclidean_fin3]; norm_num
  rw [hinner, zero_smul, zero_smul, zero_add, smul_zero, add_zero, one_smul]
  ext i; fin_cases i <;> simp [cross_apply]

/-- Non-identity witness: `axisAngleQuat e₂ (π / 4)` does not act as the identity on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem axisAngleQuat_e2_quarter_pi_ne_id :
    ¬ (∀ v : EuclideanSpace ℝ (Fin 3),
        rotateVec (axisAngleQuat (WithLp.toLp 2 ![0, 0, 1]) (Real.pi / 4)) v = v) := by
  intro hid
  have h := hid (WithLp.toLp 2 ![1, 0, 0])
  rw [rotateVec_axisAngleQuat_e2_quarter_pi] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  norm_num at h0

/-- Concrete shortest-arc witness: `arcQuat e₀ e₁` rotates `e₀ = (1, 0, 0)` to `e₁ = (0, 1, 0)`
and has reduced norm `1`. -/
theorem rotateVec_arcQuat_e0_e1 :
    normSq (arcQuat (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0])) = 1 ∧
      rotateVec (arcQuat (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]))
        (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, 1, 0] := by
  have he0 : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_std_basis_vec (by norm_num)
  have he1 : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_std_basis_vec (by norm_num)
  have hinner :
      ⟪(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![0, 1, 0]⟫ ≠ -1 := by
    rw [inner_euclidean_fin3]; norm_num
  exact ⟨normSq_arcQuat he0 he1 hinner, rotateVec_arcQuat he0 he1 hinner⟩

end Witnesses

end Quaternion
