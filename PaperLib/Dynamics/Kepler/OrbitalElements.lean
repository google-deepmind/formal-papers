module

public import PaperLib.Dynamics.Kepler.Basic
public import PaperLib.Dynamics.RigidBody.EulerAngles

/-!
# Classical Keplerian Orbital Elements and Perifocal-to-Inertial Transformation

Reusable paper-independent definitions and theorems for classical three-dimensional Keplerian
orbital elements $(a, e, i, \Omega, \omega, \nu)$ and their transformation between the perifocal
coordinate frame and the three-dimensional inertial reference frame.

## Main declarations

- `Dynamics.OrbitalElements`: classical 6-parameter Keplerian orbital elements `(a, e, inc, raan,
  argPeriapsis, trueAnomaly)` in radians.
- `Dynamics.OrbitalElements.IsElliptical`: predicate $a > 0 \wedge 0 \le e < 1$.
- `Dynamics.OrbitalElements.IsCircular`, `Dynamics.OrbitalElements.IsNonEquatorial`:
  non-degeneracy predicates $e = 0$ and $\sin i \ne 0$.
- `Dynamics.OrbitalElements.semiLatusRectum`, `Dynamics.OrbitalElements.periapsisRadius`,
  `Dynamics.OrbitalElements.apoapsisRadius`, `Dynamics.OrbitalElements.radiusAtTrueAnomaly`:
  conic geometry quantities $p = a(1 - e^2)$, $r_p = a(1 - e)$, $r_a = a(1 + e)$, and
  $r(\nu) = p / (1 + e \cos \nu)$.
- `Dynamics.OrbitalElements.perifocalPos`, `Dynamics.OrbitalElements.perifocalVel`,
  `Dynamics.OrbitalElements.perifocalToInertialMatrix`,
  `Dynamics.OrbitalElements.toInertialPosVel`: perifocal state vectors and proper $Z$--$X$--$Z$
  inertial frame transformation.
- `Dynamics.OrbitalElements.perifocalToInertialMatrix_mem_specialOrthogonalGroup`,
  `Dynamics.OrbitalElements.sqrt_dotProduct_inertialPos`,
  `Dynamics.OrbitalElements.specificEnergy_toInertialPosVel`,
  `Dynamics.OrbitalElements.specificAngMom_toInertialPosVel`,
  `Dynamics.OrbitalElements.circularEquatorialOrbit_witness`,
  `Dynamics.OrbitalElements.eccentricInclinedOrbit_witness`:
  orthogonality of the perifocal-to-inertial frame, exact conic radius identity, vis-viva specific
  mechanical energy $-\mu/(2a)$, specific angular momentum vector $\sqrt{\mu p}\,Q e_2$, and
  concrete non-degenerate witnesses.

## References

* Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, Suman Chakravorty, *Optimal Control
  with Lyapunov Stability Guarantees for Space Applications*, arXiv:2510.08854 (2025) (source
  licensed under CC0 1.0).
-/

public section

open Matrix
open scoped Matrix

namespace Dynamics

/-- Classical three-dimensional Keplerian orbital elements $(a, e, i, \Omega, \omega, \nu)$
with angles in radians. -/
@[ext]
structure OrbitalElements where
  /-- Semi-major axis $a$. -/
  a : ℝ
  /-- Orbital eccentricity $e$. -/
  e : ℝ
  /-- Orbital inclination $i$ (radians). -/
  inc : ℝ
  /-- Right ascension / longitude of the ascending node $\Omega$ (radians). -/
  raan : ℝ
  /-- Argument of periapsis $\omega$ (radians). -/
  argPeriapsis : ℝ
  /-- True anomaly $\nu$ (radians). -/
  trueAnomaly : ℝ

namespace OrbitalElements

/-- Definitional extensionality lemma for `OrbitalElements`. -/
theorem ext_iff' (oe₁ oe₂ : OrbitalElements) :
    oe₁ = oe₂ ↔
      oe₁.a = oe₂.a ∧ oe₁.e = oe₂.e ∧ oe₁.inc = oe₂.inc ∧
      oe₁.raan = oe₂.raan ∧ oe₁.argPeriapsis = oe₂.argPeriapsis ∧
      oe₁.trueAnomaly = oe₂.trueAnomaly := by
  cases oe₁; cases oe₂; simp

/-- Semi-major axis projection `mk.a`. -/
@[simp]
lemma a_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).a = a := rfl

/-- Eccentricity projection `mk.e`. -/
@[simp]
lemma e_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).e = e := rfl

/-- Inclination projection `mk.inc`. -/
@[simp]
lemma inc_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).inc = inc := rfl

/-- RAAN projection `mk.raan`. -/
@[simp]
lemma raan_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).raan = raan := rfl

/-- Argument of periapsis projection `mk.argPeriapsis`. -/
@[simp]
lemma argPeriapsis_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).argPeriapsis = argPeriapsis := rfl

/-- True anomaly projection `mk.trueAnomaly`. -/
@[simp]
lemma trueAnomaly_mk (a e inc raan argPeriapsis trueAnomaly : ℝ) :
    (OrbitalElements.mk a e inc raan argPeriapsis trueAnomaly).trueAnomaly = trueAnomaly := rfl

/-- Predicate asserting that `oe` defines a bound elliptical orbit ($a > 0$ and $0 \le e < 1$). -/
@[expose] def IsElliptical (oe : OrbitalElements) : Prop :=
  0 < oe.a ∧ 0 ≤ oe.e ∧ oe.e < 1

/-- Definitional unfolding of `IsElliptical`. -/
theorem isElliptical_def (oe : OrbitalElements) :
    oe.IsElliptical = (0 < oe.a ∧ 0 ≤ oe.e ∧ oe.e < 1) := by rfl

/-- Predicate asserting that `oe` defines a circular orbit ($e = 0$). -/
@[expose] def IsCircular (oe : OrbitalElements) : Prop :=
  oe.e = 0

/-- Definitional unfolding of `IsCircular`. -/
theorem isCircular_def (oe : OrbitalElements) : oe.IsCircular = (oe.e = 0) := by rfl

/-- Characterization of `IsCircular`. -/
@[simp]
lemma isCircular_iff (oe : OrbitalElements) : oe.IsCircular ↔ oe.e = 0 := Iff.rfl

/-- Predicate asserting that `oe` has non-equatorial inclination ($\sin i \ne 0$). -/
@[expose] def IsNonEquatorial (oe : OrbitalElements) : Prop :=
  Real.sin oe.inc ≠ 0

/-- Definitional unfolding of `IsNonEquatorial`. -/
theorem isNonEquatorial_def (oe : OrbitalElements) :
    oe.IsNonEquatorial = (Real.sin oe.inc ≠ 0) := by rfl

/-- Semi-latus rectum $p = a(1 - e^2)$ of a Keplerian orbit. -/
@[expose] def semiLatusRectum (oe : OrbitalElements) : ℝ :=
  oe.a * (1 - oe.e ^ 2)

/-- Definitional formula for `semiLatusRectum`. -/
theorem semiLatusRectum_def (oe : OrbitalElements) :
    oe.semiLatusRectum = oe.a * (1 - oe.e ^ 2) := by rfl

/-- Periapsis radius $r_p = a(1 - e)$ of a Keplerian orbit. -/
@[expose] def periapsisRadius (oe : OrbitalElements) : ℝ :=
  oe.a * (1 - oe.e)

/-- Definitional formula for `periapsisRadius`. -/
theorem periapsisRadius_def (oe : OrbitalElements) :
    oe.periapsisRadius = oe.a * (1 - oe.e) := by rfl

/-- Apoapsis radius $r_a = a(1 + e)$ of a Keplerian orbit. -/
@[expose] def apoapsisRadius (oe : OrbitalElements) : ℝ :=
  oe.a * (1 + oe.e)

/-- Definitional formula for `apoapsisRadius`. -/
theorem apoapsisRadius_def (oe : OrbitalElements) :
    oe.apoapsisRadius = oe.a * (1 + oe.e) := by rfl

/-- Conic orbital radius $r(\nu) = \frac{p}{1 + e \cos \nu}$ at true anomaly $\nu$. -/
@[expose] noncomputable def radiusAtTrueAnomaly (oe : OrbitalElements) : ℝ :=
  oe.semiLatusRectum / (1 + oe.e * Real.cos oe.trueAnomaly)

/-- Definitional formula for `radiusAtTrueAnomaly`. -/
theorem radiusAtTrueAnomaly_def (oe : OrbitalElements) :
    oe.radiusAtTrueAnomaly = oe.semiLatusRectum / (1 + oe.e * Real.cos oe.trueAnomaly) := by rfl

/-- Perifocal position vector $\boldsymbol{r}_{\mathrm{pqw}} =
[r \cos \nu, r \sin \nu, 0]^T$ in the orbital plane frame. -/
@[expose] noncomputable def perifocalPos (oe : OrbitalElements) : Fin 3 → ℝ :=
  let r := oe.radiusAtTrueAnomaly
  ![r * Real.cos oe.trueAnomaly, r * Real.sin oe.trueAnomaly, 0]

/-- Definitional formula for `perifocalPos`. -/
theorem perifocalPos_def (oe : OrbitalElements) :
    oe.perifocalPos =
      ![oe.radiusAtTrueAnomaly * Real.cos oe.trueAnomaly,
        oe.radiusAtTrueAnomaly * Real.sin oe.trueAnomaly, 0] := by rfl

/-- Third perifocal position coordinate vanishes identically. -/
@[simp]
lemma perifocalPos_two (oe : OrbitalElements) : oe.perifocalPos 2 = 0 := by rfl

/-- Perifocal velocity vector $\boldsymbol{v}_{\mathrm{pqw}} =
\sqrt{\frac{\mu}{p}} [-\sin \nu, e + \cos \nu, 0]^T$ in the orbital plane frame. -/
@[expose] noncomputable def perifocalVel (μ : ℝ) (oe : OrbitalElements) : Fin 3 → ℝ :=
  let vfac := Real.sqrt (μ / oe.semiLatusRectum)
  ![-vfac * Real.sin oe.trueAnomaly, vfac * (oe.e + Real.cos oe.trueAnomaly), 0]

/-- Definitional formula for `perifocalVel`. -/
theorem perifocalVel_def (μ : ℝ) (oe : OrbitalElements) :
    oe.perifocalVel μ =
      ![-Real.sqrt (μ / oe.semiLatusRectum) * Real.sin oe.trueAnomaly,
        Real.sqrt (μ / oe.semiLatusRectum) * (oe.e + Real.cos oe.trueAnomaly), 0] := by rfl

/-- Third perifocal velocity coordinate vanishes identically. -/
@[simp]
lemma perifocalVel_two (μ : ℝ) (oe : OrbitalElements) : oe.perifocalVel μ 2 = 0 := by rfl

/-- Proper $Z$--$X$--$Z$ direction cosine matrix $Q_{\mathrm{pqw}\to\mathrm{ijk}} =
R_z(\Omega) R_x(i) R_z(\omega) = \mathrm{eulerZXZ}(\Omega, i, \omega)$ transforming perifocal
coordinates into the three-dimensional inertial frame. -/
@[expose] noncomputable def perifocalToInertialMatrix (oe : OrbitalElements) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  eulerZXZ oe.raan oe.inc oe.argPeriapsis

/-- Definitional formula for `perifocalToInertialMatrix`. -/
theorem perifocalToInertialMatrix_def (oe : OrbitalElements) :
    oe.perifocalToInertialMatrix = eulerZXZ oe.raan oe.inc oe.argPeriapsis := by rfl

/-- Transformation from classical Keplerian orbital elements `oe` and gravitational parameter `μ`
to three-dimensional inertial position and velocity vectors $(\boldsymbol{r}, \boldsymbol{v})$. -/
@[expose] noncomputable def toInertialPosVel (μ : ℝ) (oe : OrbitalElements) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let Q := oe.perifocalToInertialMatrix
  (Q *ᵥ oe.perifocalPos, Q *ᵥ oe.perifocalVel μ)

/-- Definitional formula for `toInertialPosVel`. -/
theorem toInertialPosVel_def (μ : ℝ) (oe : OrbitalElements) :
    oe.toInertialPosVel μ =
      (oe.perifocalToInertialMatrix *ᵥ oe.perifocalPos,
       oe.perifocalToInertialMatrix *ᵥ oe.perifocalVel μ) := by rfl

/-- First projection of `toInertialPosVel` equals `Q *ᵥ perifocalPos`. -/
@[simp]
lemma toInertialPosVel_fst (μ : ℝ) (oe : OrbitalElements) :
    (oe.toInertialPosVel μ).1 = oe.perifocalToInertialMatrix *ᵥ oe.perifocalPos := by rfl

/-- Second projection of `toInertialPosVel` equals `Q *ᵥ perifocalVel`. -/
@[simp]
lemma toInertialPosVel_snd (μ : ℝ) (oe : OrbitalElements) :
    (oe.toInertialPosVel μ).2 = oe.perifocalToInertialMatrix *ᵥ oe.perifocalVel μ := by rfl

/-- For any elliptical orbit, $1 - e^2 > 0$, $p > 0$, $r_p > 0$, $r_a > 0$, and
$1 + e \cos \nu > 0$. -/
theorem IsElliptical.pos_invariants {oe : OrbitalElements} (hoe : oe.IsElliptical) :
    0 < 1 - oe.e ^ 2 ∧ 0 < oe.semiLatusRectum ∧ 0 < oe.periapsisRadius ∧
      0 < oe.apoapsisRadius ∧ 0 < 1 + oe.e * Real.cos oe.trueAnomaly := by
  rcases hoe with ⟨ha, he0, he1⟩
  have h1me2 : 0 < 1 - oe.e ^ 2 := by nlinarith
  have hp : 0 < oe.semiLatusRectum := mul_pos ha h1me2
  have hrp : 0 < oe.periapsisRadius := mul_pos ha (by linarith)
  have hra : 0 < oe.apoapsisRadius := mul_pos ha (by linarith)
  have hcos_ge : -1 ≤ Real.cos oe.trueAnomaly := Real.neg_one_le_cos _
  have hden : 0 < 1 + oe.e * Real.cos oe.trueAnomaly := by nlinarith
  exact ⟨h1me2, hp, hrp, hra, hden⟩

/-- The conic radius $r(\nu)$ of an elliptical orbit is strictly positive. -/
theorem IsElliptical.radiusAtTrueAnomaly_pos {oe : OrbitalElements} (hoe : oe.IsElliptical) :
    0 < oe.radiusAtTrueAnomaly := by
  obtain ⟨_, hp, _, _, hden⟩ := hoe.pos_invariants
  exact div_pos hp hden

/-- The conic radius $r(\nu)$ of an elliptical orbit lies between periapsis $r_p = a(1 - e)$
and apoapsis $r_a = a(1 + e)$. -/
theorem IsElliptical.periapsisRadius_le_radiusAtTrueAnomaly_le_apoapsisRadius
    {oe : OrbitalElements} (hoe : oe.IsElliptical) :
    oe.periapsisRadius ≤ oe.radiusAtTrueAnomaly ∧
      oe.radiusAtTrueAnomaly ≤ oe.apoapsisRadius := by
  obtain ⟨_, _, _, _, hden⟩ := hoe.pos_invariants
  rcases hoe with ⟨ha, he0, he1⟩
  have hcos_ge : -1 ≤ Real.cos oe.trueAnomaly := Real.neg_one_le_cos _
  have hcos_le : Real.cos oe.trueAnomaly ≤ 1 := Real.cos_le_one _
  rw [radiusAtTrueAnomaly_def, semiLatusRectum_def, periapsisRadius_def, apoapsisRadius_def]
  have hfac : oe.a * (1 - oe.e ^ 2) = oe.a * (1 - oe.e) * (1 + oe.e) := by ring
  rw [hfac, le_div_iff₀ hden, div_le_iff₀ hden]
  have hle1 : 1 + oe.e * Real.cos oe.trueAnomaly ≤ 1 + oe.e := by nlinarith
  have hge1 : 1 - oe.e ≤ 1 + oe.e * Real.cos oe.trueAnomaly := by nlinarith
  have hrp_nn : 0 ≤ oe.a * (1 - oe.e) := by nlinarith
  have hra_nn : 0 ≤ oe.a * (1 + oe.e) := by nlinarith
  refine ⟨mul_le_mul_of_nonneg_left hle1 hrp_nn, ?_⟩
  calc
    oe.a * (1 - oe.e) * (1 + oe.e)
      = oe.a * (1 + oe.e) * (1 - oe.e) := by ring
    _ ≤ oe.a * (1 + oe.e) * (1 + oe.e * Real.cos oe.trueAnomaly) :=
        mul_le_mul_of_nonneg_left hge1 hra_nn

/-- The perifocal-to-inertial transformation matrix belongs to $\mathrm{SO}(3)$. -/
theorem perifocalToInertialMatrix_mem_specialOrthogonalGroup (oe : OrbitalElements) :
    oe.perifocalToInertialMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  eulerZXZ_mem_specialOrthogonalGroup oe.raan oe.inc oe.argPeriapsis

private lemma dotProduct_mulVec_of_mem_so3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1.1
  calc
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v)
      = ((Q *ᵥ u) ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec (Q *ᵥ u) Q v
    _ = ((u ᵥ* Qᵀ) ᵥ* Q) ⬝ᵥ v := by rw [← vecMul_transpose]
    _ = (u ᵥ* (Qᵀ * Q)) ⬝ᵥ v := by rw [← vecMul_vecMul]
    _ = u ⬝ᵥ v := by rw [hQtQ, vecMul_one]

private lemma crossProduct_mulVec_of_mem_so3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (Q *ᵥ u) (Q *ᵥ v) = Q *ᵥ crossProduct u v := by
  rw [← TauCeti.crossProductMatrix_mulVec (Q *ᵥ u) (Q *ᵥ v),
    ← TauCeti.crossProductMatrix_mulVec u v]
  have hconj := crossProductMatrix_conj_of_mem_specialOrthogonalGroup hQ u
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1.1
  calc
    TauCeti.crossProductMatrix ℝ (Q *ᵥ u) *ᵥ (Q *ᵥ v)
      = (Q * TauCeti.crossProductMatrix ℝ u * Qᵀ) *ᵥ (Q *ᵥ v) := by rw [← hconj]
    _ = (Q * (TauCeti.crossProductMatrix ℝ u * (Qᵀ * Q))) *ᵥ v := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
    _ = Q *ᵥ (TauCeti.crossProductMatrix ℝ u *ᵥ v) := by
          rw [hQtQ, Matrix.mul_one, ← mulVec_mulVec]

/-- Squared Euclidean norm of the perifocal position vector equals $r(\nu)^2$. -/
theorem perifocalPos_dot_self (oe : OrbitalElements) :
    oe.perifocalPos ⬝ᵥ oe.perifocalPos = oe.radiusAtTrueAnomaly ^ 2 := by
  rw [perifocalPos_def, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc : Real.cos oe.trueAnomaly ^ 2 + Real.sin oe.trueAnomaly ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq oe.trueAnomaly
  calc
    oe.radiusAtTrueAnomaly * Real.cos oe.trueAnomaly *
        (oe.radiusAtTrueAnomaly * Real.cos oe.trueAnomaly) +
      oe.radiusAtTrueAnomaly * Real.sin oe.trueAnomaly *
        (oe.radiusAtTrueAnomaly * Real.sin oe.trueAnomaly) + 0 * 0
      = oe.radiusAtTrueAnomaly ^ 2 *
          (Real.cos oe.trueAnomaly ^ 2 + Real.sin oe.trueAnomaly ^ 2) := by ring
    _ = oe.radiusAtTrueAnomaly ^ 2 := by rw [hsc, mul_one]

/-- Squared Euclidean norm of the inertial position vector equals $r(\nu)^2$. -/
theorem inertialPos_dot_self (μ : ℝ) (oe : OrbitalElements) :
    let r := (oe.toInertialPosVel μ).1
    r ⬝ᵥ r = oe.radiusAtTrueAnomaly ^ 2 := by
  dsimp only [toInertialPosVel]
  rw [dotProduct_mulVec_of_mem_so3 (perifocalToInertialMatrix_mem_specialOrthogonalGroup oe),
    perifocalPos_dot_self]

/-- Euclidean distance $\|\boldsymbol{r}\|_2$ of the inertial position equals $r(\nu)$ whenever
$r(\nu) \ge 0$ (in particular, for every elliptical orbit). -/
theorem sqrt_dotProduct_inertialPos (μ : ℝ) {oe : OrbitalElements}
    (hr : 0 ≤ oe.radiusAtTrueAnomaly) :
    let r := (oe.toInertialPosVel μ).1
    Real.sqrt (r ⬝ᵥ r) = oe.radiusAtTrueAnomaly := by
  dsimp only
  rw [inertialPos_dot_self, Real.sqrt_sq hr]

/-- The inertial position vector of any elliptical orbit is nonzero. -/
theorem IsElliptical.inertialPos_ne_zero (μ : ℝ) {oe : OrbitalElements}
    (hoe : oe.IsElliptical) :
    (oe.toInertialPosVel μ).1 ≠ 0 := by
  intro h0
  have hsq : oe.radiusAtTrueAnomaly ^ 2 = 0 := by
    rw [← inertialPos_dot_self μ oe, h0, zero_dotProduct]
  exact hoe.radiusAtTrueAnomaly_pos.ne' (sq_eq_zero_iff.mp hsq)

/-- Squared Euclidean norm of the perifocal/inertial velocity vector:
$\|\boldsymbol{v}\|_2^2 = \frac{\mu}{p} (1 + e^2 + 2 e \cos \nu)$ whenever $\mu \ge 0$ and
$p > 0$. -/
theorem inertialVel_dot_self {μ : ℝ} (hμ : 0 ≤ μ) {oe : OrbitalElements}
    (hp : 0 < oe.semiLatusRectum) :
    let v := (oe.toInertialPosVel μ).2
    v ⬝ᵥ v = (μ / oe.semiLatusRectum) * (1 + oe.e ^ 2 + 2 * oe.e * Real.cos oe.trueAnomaly) := by
  dsimp only [toInertialPosVel]
  rw [dotProduct_mulVec_of_mem_so3 (perifocalToInertialMatrix_mem_specialOrthogonalGroup oe),
    perifocalVel_def, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hv2 : Real.sqrt (μ / oe.semiLatusRectum) * Real.sqrt (μ / oe.semiLatusRectum) =
      μ / oe.semiLatusRectum := Real.mul_self_sqrt (div_nonneg hμ hp.le)
  have hsc : Real.sin oe.trueAnomaly ^ 2 + Real.cos oe.trueAnomaly ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq oe.trueAnomaly
  calc
    -Real.sqrt (μ / oe.semiLatusRectum) * Real.sin oe.trueAnomaly *
        (-Real.sqrt (μ / oe.semiLatusRectum) * Real.sin oe.trueAnomaly) +
      Real.sqrt (μ / oe.semiLatusRectum) * (oe.e + Real.cos oe.trueAnomaly) *
        (Real.sqrt (μ / oe.semiLatusRectum) * (oe.e + Real.cos oe.trueAnomaly)) + 0 * 0
      = (Real.sqrt (μ / oe.semiLatusRectum) * Real.sqrt (μ / oe.semiLatusRectum)) *
          ((Real.sin oe.trueAnomaly ^ 2 + Real.cos oe.trueAnomaly ^ 2) +
            oe.e ^ 2 + 2 * oe.e * Real.cos oe.trueAnomaly) := by ring
    _ = (μ / oe.semiLatusRectum) * (1 + oe.e ^ 2 + 2 * oe.e * Real.cos oe.trueAnomaly) := by
          rw [hv2, hsc]

/-- **Vis-viva specific mechanical energy identity**: for any $\mu > 0$ and any elliptical
Keplerian elements `oe`, the inertial state $(\boldsymbol{r}, \boldsymbol{v})$ satisfies
$\frac{1}{2} \|\boldsymbol{v}\|_2^2 - \frac{\mu}{\|\boldsymbol{r}\|_2} = -\frac{\mu}{2 a}$. -/
theorem specificEnergy_toInertialPosVel {μ : ℝ} (hμ : 0 < μ) {oe : OrbitalElements}
    (hoe : oe.IsElliptical) :
    let rv := oe.toInertialPosVel μ
    (1 / 2 : ℝ) * (rv.2 ⬝ᵥ rv.2) - μ / Real.sqrt (rv.1 ⬝ᵥ rv.1) = -(μ / (2 * oe.a)) := by
  intro rv
  obtain ⟨h1me2, hp, _, _, hden⟩ := hoe.pos_invariants
  have ha_ne : oe.a ≠ 0 := hoe.1.ne'
  have hp_ne : oe.semiLatusRectum ≠ 0 := hp.ne'
  have hden_ne : 1 + oe.e * Real.cos oe.trueAnomaly ≠ 0 := hden.ne'
  have hr_eq : Real.sqrt (rv.1 ⬝ᵥ rv.1) = oe.radiusAtTrueAnomaly :=
    sqrt_dotProduct_inertialPos μ hoe.radiusAtTrueAnomaly_pos.le
  have hv_eq : rv.2 ⬝ᵥ rv.2 =
      (μ / oe.semiLatusRectum) * (1 + oe.e ^ 2 + 2 * oe.e * Real.cos oe.trueAnomaly) :=
    inertialVel_dot_self hμ.le hp
  rw [hr_eq, hv_eq, radiusAtTrueAnomaly_def, semiLatusRectum_def]
  change (1 / 2 : ℝ) * ((μ / (oe.a * (1 - oe.e ^ 2))) *
      (1 + oe.e ^ 2 + 2 * oe.e * Real.cos oe.trueAnomaly)) -
    μ / ((oe.a * (1 - oe.e ^ 2)) / (1 + oe.e * Real.cos oe.trueAnomaly)) =
    -(μ / (2 * oe.a))
  have h1me2_ne : 1 - oe.e ^ 2 ≠ 0 := h1me2.ne'
  field_simp [ha_ne, h1me2_ne, hden_ne]
  ring

/-- Perifocal specific angular momentum $\boldsymbol{r}_{\mathrm{pqw}} \times
\boldsymbol{v}_{\mathrm{pqw}}$ equals $[0, 0, \sqrt{\mu p}]^T$ whenever $p > 0$ and
$1 + e \cos \nu \ne 0$. -/
theorem perifocal_cross_vel (μ : ℝ) {oe : OrbitalElements}
    (hp : 0 < oe.semiLatusRectum) (hden : 1 + oe.e * Real.cos oe.trueAnomaly ≠ 0) :
    crossProduct oe.perifocalPos (oe.perifocalVel μ) =
      ![0, 0, Real.sqrt (μ * oe.semiLatusRectum)] := by
  set p := oe.semiLatusRectum
  set c := Real.cos oe.trueAnomaly
  set s := Real.sin oe.trueAnomaly
  have hp_ne : p ≠ 0 := hp.ne'
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq oe.trueAnomaly
  have hr_vfac : oe.radiusAtTrueAnomaly * Real.sqrt (μ / p) * (1 + oe.e * c) =
      Real.sqrt (μ * p) := by
    rw [radiusAtTrueAnomaly_def]
    change (p / (1 + oe.e * c)) * Real.sqrt (μ / p) * (1 + oe.e * c) = Real.sqrt (μ * p)
    have hdiv : (p / (1 + oe.e * c)) * (1 + oe.e * c) = p := div_mul_cancel₀ p hden
    calc
      (p / (1 + oe.e * c)) * Real.sqrt (μ / p) * (1 + oe.e * c)
        = ((p / (1 + oe.e * c)) * (1 + oe.e * c)) * Real.sqrt (μ / p) := by ring
      _ = p * Real.sqrt (μ / p) := by rw [hdiv]
      _ = Real.sqrt (p ^ 2) * Real.sqrt (μ / p) := by rw [Real.sqrt_sq hp.le]
      _ = Real.sqrt (p ^ 2 * (μ / p)) :=
          (Real.sqrt_mul (sq_nonneg p) (μ / p)).symm
      _ = Real.sqrt (μ * p) := by
          congr 1; field_simp [hp_ne]
  ext i
  fin_cases i
  · simp [perifocalPos_def, perifocalVel_def]
  · simp [perifocalPos_def, perifocalVel_def]
  · simp only [perifocalPos_def, perifocalVel_def, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    calc
      (oe.radiusAtTrueAnomaly * c) * (Real.sqrt (μ / p) * (oe.e + c)) -
          (oe.radiusAtTrueAnomaly * s) * (-Real.sqrt (μ / p) * s)
        = oe.radiusAtTrueAnomaly * Real.sqrt (μ / p) *
            ((c ^ 2 + s ^ 2) + oe.e * c) := by ring
      _ = oe.radiusAtTrueAnomaly * Real.sqrt (μ / p) * (1 + oe.e * c) := by rw [hsc]
      _ = Real.sqrt (μ * p) := hr_vfac

/-- **Inertial specific angular momentum vector**: for any $\mu \ge 0$ and elliptical orbit `oe`,
$\boldsymbol{r} \times \boldsymbol{v} = Q_{\mathrm{pqw}\to\mathrm{ijk}} [0, 0, \sqrt{\mu p}]^T$,
and its squared Euclidean norm equals $\mu p$. -/
theorem specificAngMom_toInertialPosVel {μ : ℝ} (hμ : 0 ≤ μ) {oe : OrbitalElements}
    (hoe : oe.IsElliptical) :
    let rv := oe.toInertialPosVel μ
    let h := crossProduct rv.1 rv.2
    h = oe.perifocalToInertialMatrix *ᵥ ![0, 0, Real.sqrt (μ * oe.semiLatusRectum)] ∧
      h ⬝ᵥ h = μ * oe.semiLatusRectum := by
  intro rv h
  obtain ⟨_, hp, _, _, hden⟩ := hoe.pos_invariants
  have hSO := perifocalToInertialMatrix_mem_specialOrthogonalGroup oe
  have hvec : h = oe.perifocalToInertialMatrix *ᵥ ![0, 0, Real.sqrt (μ * oe.semiLatusRectum)] := by
    dsimp [h, rv, toInertialPosVel]
    rw [crossProduct_mulVec_of_mem_so3 hSO, perifocal_cross_vel μ hp hden.ne']
  refine ⟨hvec, ?_⟩
  rw [hvec, dotProduct_mulVec_of_mem_so3 hSO, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
  exact Real.mul_self_sqrt (mul_nonneg hμ hp.le)

/-- Non-degenerate circular equatorial witness ($a = 7000$, $e = 0$, $i = 0$, $\Omega = 0$,
$\omega = 0$, $\nu = 0$): `IsElliptical`, `IsCircular`, `¬ IsNonEquatorial`, and
`toInertialPosVel 1 = (![7000, 0, 0], ![0, √(1 / 7000), 0])`. -/
theorem circularEquatorialOrbit_witness :
    let oe : OrbitalElements := ⟨7000, 0, 0, 0, 0, 0⟩
    oe.IsElliptical ∧ oe.IsCircular ∧ ¬ oe.IsNonEquatorial ∧
      oe.toInertialPosVel 1 = (![7000, 0, 0], ![0, Real.sqrt (1 / 7000), 0]) := by
  intro oe
  have hQ : oe.perifocalToInertialMatrix = 1 := by
    rw [perifocalToInertialMatrix_def]
    dsimp [oe]
    rw [eulerZXZ_def, rotMatZ_zero, rotMatX_zero, mul_one, mul_one]
  refine ⟨by norm_num [IsElliptical, oe], rfl, by simp [IsNonEquatorial, oe], ?_⟩
  rw [toInertialPosVel_def, hQ, one_mulVec, one_mulVec, perifocalPos_def, perifocalVel_def,
    radiusAtTrueAnomaly_def, semiLatusRectum_def]
  dsimp [oe]
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, mul_one,
    Real.cos_zero, mul_zero, add_zero, div_one, Real.sin_zero, zero_add]

/-- Non-degenerate eccentric inclined witness ($a = 7000$, $e = 1/10$, $i = \pi/4$, $\Omega = 0$,
$\omega = 0$, $\nu = 0$): `IsElliptical`, `¬ IsCircular`, `IsNonEquatorial`, and exact
vis-viva energy `-1 / 14000` and angular momentum norm squared `6930`. -/
theorem eccentricInclinedOrbit_witness :
    let oe : OrbitalElements := ⟨7000, 1 / 10, Real.pi / 4, 0, 0, 0⟩
    let rv := oe.toInertialPosVel 1
    oe.IsElliptical ∧ ¬ oe.IsCircular ∧ oe.IsNonEquatorial ∧
      rv.1 ≠ 0 ∧
      (1 / 2 : ℝ) * (rv.2 ⬝ᵥ rv.2) - 1 / Real.sqrt (rv.1 ⬝ᵥ rv.1) = -(1 / 14000 : ℝ) ∧
      crossProduct rv.1 rv.2 ⬝ᵥ crossProduct rv.1 rv.2 = 6930 := by
  intro oe rv
  have hoe : oe.IsElliptical := by norm_num [IsElliptical, oe]
  have hncirc : ¬ oe.IsCircular := by norm_num [IsCircular, oe]
  have hneq : oe.IsNonEquatorial := by
    rw [isNonEquatorial_def]
    simp [oe, Real.sin_pi_div_four]
  have hrne : rv.1 ≠ 0 := hoe.inertialPos_ne_zero 1
  have henergy := specificEnergy_toInertialPosVel (μ := 1) zero_lt_one hoe
  have hang := (specificAngMom_toInertialPosVel (μ := 1) zero_le_one hoe).2
  have henergy' : (1 / 2 : ℝ) * (rv.2 ⬝ᵥ rv.2) - 1 / Real.sqrt (rv.1 ⬝ᵥ rv.1) =
      -(1 / 14000 : ℝ) := by
    rw [henergy]
    norm_num [oe]
  have hang' : crossProduct rv.1 rv.2 ⬝ᵥ crossProduct rv.1 rv.2 = 6930 := by
    rw [hang]
    norm_num [semiLatusRectum, oe]
  exact ⟨hoe, hncirc, hneq, hrne, henergy', hang'⟩

end OrbitalElements

end Dynamics
