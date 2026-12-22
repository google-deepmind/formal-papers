module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Bases
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Normalized Haar Measure and Sphere Quotient Integration on Special Orthogonal Groups

This module develops normalized Haar probability measure, canonical Euclidean and unit-sphere
actions, stabilizer subgroup embeddings, a Borel-measurable sphere coset section, the quotient
integration theorem identifying $SO(d)$ with the skew-product
$SO(d)/SO(d-1) \times SO(d-1) \cong \mathbb{S}^{d-1} \times SO(d-1)$, and explicit $SO(2)$
angular integration.

## Main declarations

- `Matrix.SpecialOrthogonalGroup.haarProbMeasure`: normalized Haar probability measure $\mu_d$ on
  `Matrix.specialOrthogonalGroup (Fin d) ℝ`, with probability, Haar, left/right/inv-invariance,
  open-positivity, and uniqueness (`eq_haarProbMeasure_of_isMulLeftInvariant`).
- `Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.actSphere`, `Matrix.SpecialOrthogonalGroup.northPole`,
  `Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq`: canonical action of $SO(d)$ on
  $\mathbb{R}^d$ and $\mathbb{S}^{d-1}$, preservation of
  `TauCeti.Probability.uniformSphereMeasure`, and transitivity on $\mathbb{S}^{d-1}$ for $d \ge 2$.
- `Matrix.SpecialOrthogonalGroup.stabilizerEmb`,
  `Matrix.SpecialOrthogonalGroup.mem_range_stabilizerEmb_pred_iff`: upper-left block-diagonal
  subgroup embedding $SO(m) \hookrightarrow SO(d)$ fixing coordinates $m, \dots, d - 1$, with
  exact stabilizer characterization for `northPole d`.
- `Matrix.SpecialOrthogonalGroup.sphereSection`,
  `Matrix.SpecialOrthogonalGroup.integral_stabilizer_eq_of_actSphere_eq`,
  `Matrix.SpecialOrthogonalGroup.lintegral_haarProbMeasure_eq_sphere_stabilizer`,
  `Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_eq_sphere_stabilizer`,
  `Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_eq_sphere_stabilizer_of_actSphere_eq`,
  `Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_two_step`: explicit Borel-measurable
  section sending `northPole d` to $\eta$, coset-representative independence, quotient integration
  for Lebesgue (`ℝ≥0∞`) and Bochner integrals, and two-step quotient disintegration.
- `Matrix.SpecialOrthogonalGroup.so2Rotation`,
  `Matrix.SpecialOrthogonalGroup.so2Rotation_surjective`,
  `Matrix.SpecialOrthogonalGroup.existsUnique_so2Rotation_Ico`,
  `Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two`: planar rotations in $SO(2)$
  and the exact $(2\pi)^{-1}$ angular Haar integral formula, plus dimension $2$ and $3$ witnesses.

## References

* Eike Hermann Müller, *Exact conservation laws for neural network integrators of dynamical
  systems*, arXiv:2209.11661 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set

namespace Matrix.SpecialOrthogonalGroup

/-! ### 1. Topology, Measurability, and Normalized Haar Probability Measure on $SO(d)$ -/

section HaarMeasure

/-- The normalized Haar probability measure $\mu_d$ on `Matrix.specialOrthogonalGroup (Fin d) ℝ`,
defined as `MeasureTheory.Measure.haarMeasure ⊤` on the compact group $SO(d)$. -/
def haarProbMeasure (d : ℕ) : Measure (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.specialOrthogonalGroup (Fin d) ℝ))

/-- Definitional characterization of `Matrix.SpecialOrthogonalGroup.haarProbMeasure`. -/
theorem haarProbMeasure_def (d : ℕ) :
    haarProbMeasure d = Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.specialOrthogonalGroup (Fin d) ℝ)) := rfl

instance instIsHaarMeasureHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsHaarMeasure := by rw [haarProbMeasure_def]; infer_instance

instance instIsProbabilityMeasureHaarProbMeasure (d : ℕ) :
    IsProbabilityMeasure (haarProbMeasure d) where
  measure_univ := by
    rw [haarProbMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.specialOrthogonalGroup (Fin d) ℝ)]
    exact Measure.haarMeasure_self

instance instIsMulLeftInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulLeftInvariant := inferInstance

instance instIsMulRightInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure d)

instance instIsInvInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure d)

/-- Any left-invariant probability measure on $SO(d)$ coincides with `haarProbMeasure d`. -/
theorem eq_haarProbMeasure_of_isMulLeftInvariant (d : ℕ)
    (ν : Measure (Matrix.specialOrthogonalGroup (Fin d) ℝ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = haarProbMeasure d :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProbMeasure d) (by simp)

end HaarMeasure

/-! ### 2. Canonical Action of $SO(d)$ on $\mathbb{R}^d$ and $\mathbb{S}^{d-1}$ -/

section ActionAndSphere

/-- The canonical linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` induced by an
element of `Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
def toLinearIsometryEquiv {d : ℕ} :
    Matrix.specialOrthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom.comp
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- Definitional expansion of `toLinearIsometryEquiv`. -/
theorem toLinearIsometryEquiv_def {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    toLinearIsometryEquiv g = Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨g.val, g.property.1⟩ : Matrix.unitaryGroup (Fin d) ℝ) := rfl

/-- Evaluation of `toLinearIsometryEquiv g` on `x : EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem toLinearIsometryEquiv_apply {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toLinearIsometryEquiv g x = WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := by
  rw [toLinearIsometryEquiv_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- Coordinatewise formula for `toLinearIsometryEquiv g x`. -/
theorem toLinearIsometryEquiv_apply_ofLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (toLinearIsometryEquiv g x).ofLp i =
      ∑ j : Fin d, (g : Matrix (Fin d) (Fin d) ℝ) i j * x.ofLp j := by
  rw [toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]

/-- Action of `toLinearIsometryEquiv g` on standard basis vectors. -/
@[grind =]
theorem toLinearIsometryEquiv_single {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (j : Fin d) :
    toLinearIsometryEquiv g (EuclideanSpace.single j 1) =
      WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ).col j) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_single ⟨g.val, g.property.1⟩ j

/-- Injectivity of `toLinearIsometryEquiv`. -/
theorem toLinearIsometryEquiv_injective (d : ℕ) :
    Function.Injective (toLinearIsometryEquiv (d := d)) := fun g₁ g₂ h ↦ by
  have hu : (⟨g₁.val, g₁.property.1⟩ : Matrix.unitaryGroup (Fin d) ℝ) = ⟨g₂.val, g₂.property.1⟩ :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv (𝕜 := ℝ) (ι := Fin d)).injective h
  exact Subtype.ext (congrArg (Subtype.val : Matrix.unitaryGroup (Fin d) ℝ → _) hu)

/-- Canonical action of `g ∈ SO(d)` on a unit vector `η ∈ 𝕊^{d-1}`. -/
def actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  toLinearIsometryEquiv g • η

/-- Definitional characterization of `actSphere`. -/
theorem actSphere_def {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g η = toLinearIsometryEquiv g • η := rfl

/-- Embedded Euclidean vector of `actSphere g η`. -/
@[simp, grind =]
theorem coe_actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (actSphere g η : EuclideanSpace ℝ (Fin d)) =
      toLinearIsometryEquiv g (η : EuclideanSpace ℝ (Fin d)) := by
  rw [actSphere_def, LinearIsometryEquiv.coe_smul_unitSphere]

/-- Identity element of $SO(d)$ acts trivially on $\mathbb{S}^{d-1}$. -/
@[simp, grind =]
theorem actSphere_one {d : ℕ} (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) η = η := Subtype.ext (by simp)

/-- Multiplicativity of `actSphere`: `(g₁ * g₂)` acts as `g₁` followed by `g₂`. -/
@[simp, grind =]
theorem actSphere_mul {d : ℕ} (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere (g₁ * g₂) η = actSphere g₁ (actSphere g₂ η) :=
  Subtype.ext (by simp [actSphere_def, map_mul, mul_smul])

/-- Inverse action law on $\mathbb{S}^{d-1}$. -/
@[simp, grind =]
theorem actSphere_inv_actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g⁻¹ (actSphere g η) = η := by
  rw [← actSphere_mul, inv_mul_cancel, actSphere_one]

/-- Inverse-first action law on $\mathbb{S}^{d-1}$. -/
@[simp, grind =]
theorem actSphere_actSphere_inv {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g (actSphere g⁻¹ η) = η := by
  rw [← actSphere_mul, mul_inv_cancel, actSphere_one]

/-- Equivalence `actSphere g η = η' ↔ η = actSphere g⁻¹ η'`. -/
theorem actSphere_eq_iff {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η η' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g η = η' ↔ η = actSphere g⁻¹ η' :=
  ⟨fun h ↦ by rw [← h, actSphere_inv_actSphere],
    fun h ↦ by rw [h, actSphere_actSphere_inv]⟩

/-- Joint continuity of `(g, η) ↦ actSphere g η` on $SO(d) \times \mathbb{S}^{d-1}$. -/
@[continuity, fun_prop]
theorem continuous_actSphere {d : ℕ} :
    Continuous fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ actSphere p.1 p.2 :=
  continuous_smul

/-- Continuity of `η ↦ actSphere g η` for fixed `g ∈ SO(d)`. -/
@[continuity, fun_prop]
theorem continuous_actSphere_right {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Continuous (actSphere g) :=
  continuous_actSphere.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `g ↦ actSphere g η` for fixed `η ∈ 𝕊^{d-1}`. -/
@[continuity, fun_prop]
theorem continuous_actSphere_left {d : ℕ}
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous fun g : Matrix.specialOrthogonalGroup (Fin d) ℝ ↦ actSphere g η :=
  continuous_actSphere.comp (continuous_id.prodMk continuous_const)

/-- Orthogonal invariance of the Euclidean inner product under `actSphere`. -/
@[grind =]
theorem inner_actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (η ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(actSphere g η : EuclideanSpace ℝ (Fin d)),
      (actSphere g ν : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ⟪(η : EuclideanSpace ℝ (Fin d)), (ν : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  simp only [coe_actSphere, LinearIsometryEquiv.inner_map_map]

/-- The action of `g ∈ SO(d)` on $\mathbb{S}^{d-1}$ preserves `uniformSphereMeasure`. -/
theorem measurePreserving_actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (actSphere g)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) where
  measurable := (continuous_actSphere_right g).measurable
  map_eq := by
    let e := toLinearIsometryEquiv g
    have heq : actSphere g = Subtype.map e (fun x hx ↦ by simpa using hx) :=
      funext fun η ↦ Subtype.ext (coe_actSphere g η)
    rw [heq]; exact e.map_uniformSphereMeasure

/-- The distinguished north pole $e^{d-1} \in \mathbb{S}^{d-1}$ for positive dimension `d`. -/
def northPole (d : ℕ) [NeZero d] : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.zero_lt_one⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- Definitional characterization of `northPole d`. -/
theorem coe_northPole (d : ℕ) [NeZero d] :
    (northPole d : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.zero_lt_one⟩ 1 := rfl

/-- Coordinatewise formula for `northPole d`. -/
@[simp, grind =]
theorem coe_northPole_apply (d : ℕ) [NeZero d] (i : Fin d) :
    (northPole d : EuclideanSpace ℝ (Fin d)).ofLp i = if i.val = d - 1 then 1 else 0 := by
  rw [coe_northPole, EuclideanSpace.single, PiLp.ofLp_single]; simp [Pi.single_apply, Fin.ext_iff]

/-- Action of `g` on `northPole d` is the last column of `g`. -/
@[grind =]
theorem coe_actSphere_northPole {d : ℕ} [NeZero d]
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (actSphere g (northPole d) : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ).col
        ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.zero_lt_one⟩) := by
  rw [coe_actSphere, coe_northPole, toLinearIsometryEquiv_single]

end ActionAndSphere

/-! ### 3. Stabilizer Subgroup Embeddings $SO(m) \hookrightarrow SO(d)$ -/

section StabilizerEmbedding

private lemma sumDiff_symm_of_lt {m d : ℕ} (hmd : m ≤ d) {i : Fin d} (hi : i.val < m) :
    finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hmd).symm i) =
      Sum.inl (⟨i.val, hi⟩ : Fin m) := by rw [Equiv.symm_apply_eq]; ext; simp

private lemma sumDiff_symm_of_ge {m d : ℕ} (hmd : m ≤ d) {i : Fin d} (hi : m ≤ i.val) :
    finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hmd).symm i) =
      Sum.inr (⟨i.val - m, by omega⟩ : Fin (d - m)) := by
  rw [Equiv.symm_apply_eq]; ext; simp; omega

/-- Block-diagonal subgroup embedding $SO(m) \hookrightarrow SO(d)$ for `m ≤ d`, placing
`h ∈ SO(m)` in the upper-left $m \times m$ block (`i.val < m`) and $I_{d-m}$ in the lower-right
coordinates (`m ≤ i.val`). -/
def stabilizerEmb {m d : ℕ} (hmd : m ≤ d) :
    Matrix.specialOrthogonalGroup (Fin m) ℝ →* Matrix.specialOrthogonalGroup (Fin d) ℝ where
  toFun h :=
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd))
    ⟨Matrix.reindex e e (Matrix.fromBlocks (h : Matrix (Fin m) (Fin m) ℝ) 0 0 1), by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨(Matrix.reindex_fromBlocks_zero_zero_mem_unitary_iff e).mpr
        ⟨h.property.1, one_mem _⟩, ?_⟩
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      exact h.property.2⟩
  map_one' := Subtype.ext <| by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd))
    change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  map_mul' h₁ h₂ := Subtype.ext <| by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd))
    change Matrix.reindex e e
        (Matrix.fromBlocks
          ((h₁ : Matrix (Fin m) (Fin m) ℝ) * (h₂ : Matrix (Fin m) (Fin m) ℝ)) 0 0 1) =
      Matrix.reindex e e (Matrix.fromBlocks (h₁ : Matrix (Fin m) (Fin m) ℝ) 0 0 1) *
        Matrix.reindex e e (Matrix.fromBlocks (h₂ : Matrix (Fin m) (Fin m) ℝ) 0 0 1)
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- Underlying matrix of `stabilizerEmb hmd h`. -/
theorem coe_stabilizerEmb {m d : ℕ} (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) :
    (stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd)))
        (Matrix.fromBlocks (h : Matrix (Fin m) (Fin m) ℝ) 0 0 1) := rfl

/-- Entrywise evaluation of `stabilizerEmb hmd h` at arbitrary indices `i, j : Fin d`. -/
theorem stabilizerEmb_apply {m d : ℕ} (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) (i j : Fin d) :
    (stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) i j =
      if hi : i.val < m then
        if hj : j.val < m then
          (h : Matrix (Fin m) (Fin m) ℝ) ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0
      else if i = j then 1 else 0 := by
  rw [coe_stabilizerEmb, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · rw [sumDiff_symm_of_lt hmd hi, sumDiff_symm_of_lt hmd hj]; simp [hi, hj]
  · rw [sumDiff_symm_of_lt hmd hi, sumDiff_symm_of_ge hmd (Nat.le_of_not_lt hj)]; simp [hi, hj]
  · have hij : i ≠ j := fun e ↦ hi (e ▸ hj)
    rw [sumDiff_symm_of_ge hmd (Nat.le_of_not_lt hi), sumDiff_symm_of_lt hmd hj]; simp [hi, hij]
  · rw [sumDiff_symm_of_ge hmd (Nat.le_of_not_lt hi),
      sumDiff_symm_of_ge hmd (Nat.le_of_not_lt hj)]
    simp only [hi, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff]
    have hsub : (i.val - m = j.val - m) ↔ (i.val = j.val) := by omega
    simp [hsub]

/-- Upper-left block entry evaluation for `stabilizerEmb hmd`. -/
@[simp, grind =]
theorem stabilizerEmb_castLE {m d : ℕ} (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    (stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hmd i) (Fin.castLE hmd j) =
      (h : Matrix (Fin m) (Fin m) ℝ) i j := by rw [stabilizerEmb_apply]; simp [i.isLt, j.isLt]

/-- Tail row entries of `stabilizerEmb hmd h`. -/
@[simp, grind =]
theorem stabilizerEmb_apply_of_le_left {m d : ℕ} (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) {i : Fin d} (hi : m ≤ i.val) (j : Fin d) :
    (stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) i j = if i = j then 1 else 0 := by
  rw [stabilizerEmb_apply]; simp [Nat.not_lt_of_ge hi]

/-- Tail column entries of `stabilizerEmb hmd h`. -/
@[simp, grind =]
theorem stabilizerEmb_apply_of_le_right {m d : ℕ} (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) (i : Fin d) {j : Fin d} (hj : m ≤ j.val) :
    (stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) i j = if i = j then 1 else 0 := by
  rw [stabilizerEmb_apply]
  by_cases hi : i.val < m
  · have hij : i ≠ j := fun e ↦ Nat.not_lt_of_ge hj (e ▸ hi)
    simp [hi, Nat.not_lt_of_ge hj, hij]
  · simp [hi]

/-- Injectivity of `stabilizerEmb hmd`. -/
theorem stabilizerEmb_injective {m d : ℕ} (hmd : m ≤ d) :
    Function.Injective (stabilizerEmb hmd) := fun _ _ heq ↦ by
  ext i j
  simpa [stabilizerEmb_castLE] using
    congrFun (congrFun (congrArg Subtype.val heq) (Fin.castLE hmd i)) (Fin.castLE hmd j)

/-- Continuity of `stabilizerEmb hmd`. -/
@[continuity, fun_prop]
theorem continuous_stabilizerEmb {m d : ℕ} (hmd : m ≤ d) :
    Continuous (stabilizerEmb hmd) := by
  refine continuous_induced_rng.2 ?_
  have hcont : Continuous fun h : Matrix.specialOrthogonalGroup (Fin m) ℝ ↦
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmd)))
        (Matrix.fromBlocks (h : Matrix (Fin m) (Fin m) ℝ) 0 0 1) :=
    (continuous_subtypeVal.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _
  exact hcont.congr fun h ↦ (coe_stabilizerEmb hmd h).symm

/-- Measurability of `stabilizerEmb hmd`. -/
@[fun_prop]
theorem measurable_stabilizerEmb {m d : ℕ} (hmd : m ≤ d) : Measurable (stabilizerEmb hmd) :=
  (continuous_stabilizerEmb hmd).measurable

/-- Functoriality of `stabilizerEmb` under nested inclusions `k ≤ m ≤ d`. -/
@[simp]
theorem stabilizerEmb_comp {k m d : ℕ} (hkm : k ≤ m) (hmd : m ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    stabilizerEmb hmd (stabilizerEmb hkm h) = stabilizerEmb (hkm.trans hmd) h := by
  ext i j; rw [stabilizerEmb_apply, stabilizerEmb_apply]
  by_cases hi_m : i.val < m <;> by_cases hj_m : j.val < m
  · simp only [hi_m, ↓reduceDIte, hj_m]; rw [stabilizerEmb_apply]
    by_cases hi_k : i.val < k <;> by_cases hj_k : j.val < k <;> simp [hi_k, hj_k, Fin.ext_iff]
  · have hj_k : ¬ j.val < k := fun hlt ↦ hj_m (lt_of_lt_of_le hlt hkm)
    have hij : i ≠ j := fun e ↦ hj_m (e ▸ hi_m)
    by_cases hi_k : i.val < k
    · simp [hi_m, hj_m, hi_k, hj_k]
    · simp [hi_m, hj_m, hi_k, hij]
  · have hij : i ≠ j := fun e ↦ hi_m (e ▸ hj_m)
    have hi_k : ¬ i.val < k := fun hlt ↦ hi_m (lt_of_lt_of_le hlt hkm)
    simp [hi_m, hij, hi_k]
  · have hi_k : ¬ i.val < k := fun hlt ↦ hi_m (lt_of_lt_of_le hlt hkm)
    simp [hi_m, hi_k]

/-- Every element in the image of `stabilizerEmb hmd.le` fixes `northPole d` whenever `m < d`. -/
@[simp, grind =]
theorem stabilizerEmb_actSphere_northPole {m d : ℕ} [NeZero d] (hmd : m < d)
    (h : Matrix.specialOrthogonalGroup (Fin m) ℝ) :
    actSphere (stabilizerEmb hmd.le h) (northPole d) = northPole d := by
  ext i
  rw [coe_actSphere_northPole, WithLp.ofLp_toLp, Matrix.col_apply,
    stabilizerEmb_apply_of_le_right hmd.le h i (Nat.le_pred_of_lt hmd), coe_northPole_apply]
  simp [Fin.ext_iff]

/-- **Stabilizer characterization of $SO(d - 1) \le SO(d)$**: for positive dimension `d`, a
matrix `g ∈ SO(d)` belongs to the range of `stabilizerEmb (Nat.sub_le d 1)` if and only if it
fixes `northPole d`. -/
theorem mem_range_stabilizerEmb_pred_iff {d : ℕ} [NeZero d]
    {g : Matrix.specialOrthogonalGroup (Fin d) ℝ} :
    g ∈ (stabilizerEmb (Nat.sub_le d 1)).range ↔ actSphere g (northPole d) = northPole d := by
  have hd : 1 ≤ d := NeZero.one_le
  refine ⟨fun ⟨h, hh⟩ ↦ hh ▸ stabilizerEmb_actSphere_northPole
      (Nat.sub_lt hd Nat.zero_lt_one) h, fun hfix ↦ ?_⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hlast_val : last.val = d - 1 := rfl
  have hcol : ∀ i : Fin d,
      (g : Matrix (Fin d) (Fin d) ℝ) i last = if i = last then 1 else 0 := fun i ↦ by
    have hi := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (x : EuclideanSpace ℝ (Fin d)).ofLp i) hfix
    rw [coe_actSphere_northPole, WithLp.ofLp_toLp, Matrix.col_apply, coe_northPole_apply] at hi
    simpa [Fin.ext_iff, hlast_val] using hi
  have hrow_sq : ∑ j : Fin d, ((g : Matrix (Fin d) (Fin d) ℝ) last j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 g.property.1) last) last
  have hlast_one : (g : Matrix (Fin d) (Fin d) ℝ) last last = 1 := by simpa using hcol last
  have hrow : ∀ j : Fin d,
      (g : Matrix (Fin d) (Fin d) ℝ) last j = if last = j then 1 else 0 := fun j ↦ by
    by_cases hj : j = last
    · subst hj; simp [hlast_one]
    · have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin d ↦ ((g : Matrix (Fin d) (Fin d) ℝ) last k) ^ 2) (Finset.mem_univ last)
      rw [hlast_one, one_pow, hrow_sq] at hsplit
      have hsum0 : ∑ k ∈ Finset.univ.erase last,
          ((g : Matrix (Fin d) (Fin d) ℝ) last k) ^ 2 = 0 := by linarith
      have hj0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      simp [Ne.symm hj, hj0]
  let B : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Matrix.of fun i j ↦
    (g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (Nat.sub_le d 1) i)
      (Fin.castLE (Nat.sub_le d 1) j)
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.sub_le d 1)))
  have hBg : (g : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.reindex e e (Matrix.fromBlocks B 0 0 1) := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [e, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    by_cases hi : i.val < d - 1 <;> by_cases hj : j.val < d - 1
    · rw [sumDiff_symm_of_lt (Nat.sub_le d 1) hi, sumDiff_symm_of_lt (Nat.sub_le d 1) hj]; simp [B]
    · have hj_last : j = last := Fin.ext (by omega)
      have hij : i ≠ last := fun heq ↦ by omega
      subst hj_last
      rw [sumDiff_symm_of_lt (Nat.sub_le d 1) hi,
        sumDiff_symm_of_ge (Nat.sub_le d 1) (Nat.le_of_not_lt hj)]
      simp [hcol i, hij]
    · have hi_last : i = last := Fin.ext (by omega)
      have hij : last ≠ j := fun heq ↦ by omega
      subst hi_last
      rw [sumDiff_symm_of_ge (Nat.sub_le d 1) (Nat.le_of_not_lt hi),
        sumDiff_symm_of_lt (Nat.sub_le d 1) hj]
      simp [hrow j, hij]
    · have hi_last : i = last := Fin.ext (by omega)
      have hj_last : j = last := Fin.ext (by omega)
      subst hi_last; subst hj_last
      rw [sumDiff_symm_of_ge (Nat.sub_le d 1) (Nat.le_of_not_lt hi)]; simp [hlast_one]
  have hB_orth : B ∈ Matrix.orthogonalGroup (Fin (d - 1)) ℝ :=
    ((Matrix.reindex_fromBlocks_zero_zero_mem_unitary_iff e).mp (hBg ▸ g.property.1)).1
  have hB_det : B.det = 1 := by
    have hg_det : (Matrix.reindex e e (Matrix.fromBlocks B 0 0 1)).det = 1 := hBg ▸ g.property.2
    rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      at hg_det
  refine ⟨⟨B, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hB_orth, hB_det⟩⟩,
    Subtype.ext ?_⟩
  rw [coe_stabilizerEmb]; exact hBg.symm

end StabilizerEmbedding

/-! ### 4. Measurable Coset Section and Sphere Quotient Integration -/

section QuotientIntegration

private lemma firstBasisVec_dotProduct_self {d : ℕ} (hd : 2 ≤ d) :
    (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp ⬝ᵥ
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp = 1 := by
  rw [EuclideanSpace.dotProduct_ofLp_self, PiLp.norm_single, norm_one, one_pow]

private lemma firstBasisVec_dotProduct_northPole {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp ⬝ᵥ
      (northPole d : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
  have hne : (⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.zero_lt_one⟩ : Fin d) ≠
      ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [coe_northPole, EuclideanSpace.single, PiLp.ofLp_single, PiLp.ofLp_single,
    dotProduct_single, mul_one, Pi.single_eq_of_ne hne]

private lemma reflectionMatrix_sub_mulVec_northPole {d : ℕ} [NeZero d]
    {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hη : η ≠ northPole d) :
    TauCeti.reflectionMatrix
        ((η : EuclideanSpace ℝ (Fin d)) - (northPole d : EuclideanSpace ℝ (Fin d))).ofLp
        (2 / (((η : EuclideanSpace ℝ (Fin d)) -
          (northPole d : EuclideanSpace ℝ (Fin d))).ofLp ⬝ᵥ
          ((η : EuclideanSpace ℝ (Fin d)) -
          (northPole d : EuclideanSpace ℝ (Fin d))).ofLp)) *ᵥ
      (northPole d : EuclideanSpace ℝ (Fin d)).ofLp = (η : EuclideanSpace ℝ (Fin d)).ofLp := by
  let u : EuclideanSpace ℝ (Fin d) := (northPole d : EuclideanSpace ℝ (Fin d))
  let y : EuclideanSpace ℝ (Fin d) := (η : EuclideanSpace ℝ (Fin d))
  let v : Fin d → ℝ := (y - u).ofLp
  have hv_ne0 : v ⬝ᵥ v ≠ 0 := by
    rw [show v ⬝ᵥ v = ‖y - u‖ ^ 2 from EuclideanSpace.dotProduct_ofLp_self (y - u)]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e ↦ hη (Subtype.ext e)))
  have hu_norm : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [EuclideanSpace.dotProduct_ofLp_self, norm_eq_of_mem_sphere (northPole d), one_pow]
  have hy_norm : y.ofLp ⬝ᵥ y.ofLp = 1 := by
    rw [EuclideanSpace.dotProduct_ofLp_self, norm_eq_of_mem_sphere η, one_pow]
  have hvv_exp : v ⬝ᵥ v = 2 * (1 - y.ofLp ⬝ᵥ u.ofLp) := by
    change (y.ofLp - u.ofLp) ⬝ᵥ (y.ofLp - u.ofLp) = _
    simp only [sub_dotProduct, dotProduct_sub, hy_norm, hu_norm, dotProduct_comm u.ofLp y.ofLp]
    ring
  have hvu : v ⬝ᵥ u.ofLp = y.ofLp ⬝ᵥ u.ofLp - 1 := by
    change (y.ofLp - u.ofLp) ⬝ᵥ u.ofLp = _; simp only [sub_dotProduct, hu_norm]
  have hscal : (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ u.ofLp) = -1 := by
    rw [hvv_exp] at hv_ne0; rw [hvu, hvv_exp]
    have h1 : 1 - y.ofLp ⬝ᵥ u.ofLp ≠ 0 := fun h0 ↦ hv_ne0 (by rw [h0, mul_zero])
    field_simp; ring
  change TauCeti.reflectionMatrix v (2 / (v ⬝ᵥ v)) *ᵥ u.ofLp = y.ofLp
  rw [TauCeti.reflectionMatrix_mulVec, hscal]
  change u.ofLp - (-1 : ℝ) • (y.ofLp - u.ofLp) = y.ofLp
  module

/-- Explicit Borel-measurable coset section $\eta \mapsto g_\eta \in SO(d)$ for `2 ≤ d`, sending
`northPole d` to $\eta$. Away from `northPole d`, $g_\eta$ is the reflection across
$\eta - e^{d-1}$ followed on the right by the reflection across $e_0$ (which fixes `northPole d`);
at $\eta = e^{d-1}$ it equals `1`. -/
def sphereSection (d : ℕ) (hd : 2 ≤ d)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  if hη : η = @northPole d ⟨by omega⟩ then 1
  else
    let np : EuclideanSpace ℝ (Fin d) :=
      (@northPole d ⟨by omega⟩ : EuclideanSpace ℝ (Fin d))
    let v : Fin d → ℝ := ((η : EuclideanSpace ℝ (Fin d)) - np).ofLp
    TauCeti.reflectionPair v (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp
      (2 / (v ⬝ᵥ v)) 2
      (div_mul_cancel₀ _ <| by
        rw [show v ⬝ᵥ v = ‖(η : EuclideanSpace ℝ (Fin d)) - np‖ ^ 2 from
          EuclideanSpace.dotProduct_ofLp_self _]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e ↦ hη (Subtype.ext e))))
      (by rw [firstBasisVec_dotProduct_self hd, mul_one])

/-- `sphereSection` evaluates to `1` at `northPole d`. -/
@[simp, grind =]
theorem sphereSection_northPole (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    sphereSection d hd (northPole d) = 1 := by simp [sphereSection]

/-- Underlying matrix of `sphereSection` away from `northPole d`. -/
theorem coe_sphereSection_of_ne {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hη : η ≠ northPole d) :
    let v : Fin d → ℝ :=
      ((η : EuclideanSpace ℝ (Fin d)) - (northPole d : EuclideanSpace ℝ (Fin d))).ofLp
    (sphereSection d hd η : Matrix (Fin d) (Fin d) ℝ) =
      TauCeti.reflectionMatrix v (2 / (v ⬝ᵥ v)) *
        TauCeti.reflectionMatrix
          (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp 2 := by
  simp [sphereSection, hη]

/-- The section `sphereSection d hd η` always sends `northPole d` to `η`. -/
@[simp, grind =]
theorem actSphere_sphereSection_northPole (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere (sphereSection d hd η) (northPole d) = η := by
  by_cases hη : η = northPole d
  · subst hη; simp
  · apply Subtype.ext; apply WithLp.ofLp_injective 2
    rw [coe_actSphere, toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      coe_sphereSection_of_ne hd hη, ← Matrix.mulVec_mulVec]
    have hfix : TauCeti.reflectionMatrix
          (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp 2 *ᵥ
          (northPole d : EuclideanSpace ℝ (Fin d)).ofLp =
        (northPole d : EuclideanSpace ℝ (Fin d)).ofLp := by
      rw [TauCeti.reflectionMatrix_mulVec, firstBasisVec_dotProduct_northPole hd, mul_zero,
        zero_smul, sub_zero]
    rw [hfix]; exact reflectionMatrix_sub_mulVec_northPole hη

/-- **Transitivity of $SO(d)$ on $\mathbb{S}^{d-1}$**: for `2 ≤ d`, every unit vector $\eta$
equals `actSphere g (northPole d)` for some `g ∈ SO(d)`. -/
theorem exists_actSphere_northPole_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin d) ℝ, actSphere g (northPole d) = η :=
  ⟨sphereSection d hd η, actSphere_sphereSection_northPole d hd η⟩

/-- Continuity of `sphereSection d hd` away from the single point `northPole d`. -/
theorem continuousOn_sphereSection (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ContinuousOn (sphereSection d hd) {northPole d}ᶜ := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hv : Continuous fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((η : EuclideanSpace ℝ (Fin d)) - (northPole d : EuclideanSpace ℝ (Fin d))).ofLp := by
    fun_prop
  have hR : ContinuousOn (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      TauCeti.reflectionMatrix
        ((η : EuclideanSpace ℝ (Fin d)) - (northPole d : EuclideanSpace ℝ (Fin d))).ofLp
        (2 / (((η : EuclideanSpace ℝ (Fin d)) -
          (northPole d : EuclideanSpace ℝ (Fin d))).ofLp ⬝ᵥ
          ((η : EuclideanSpace ℝ (Fin d)) -
          (northPole d : EuclideanSpace ℝ (Fin d))).ofLp))) {northPole d}ᶜ :=
    TauCeti.Matrix.continuousOn_reflectionMatrix.comp hv.continuousOn fun η hη h0 ↦
      hη (Subtype.ext (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)))
  have hM := (continuous_id.matrix_mul (continuous_const (y := TauCeti.reflectionMatrix
    (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)).ofLp 2))).comp_continuousOn hR
  exact hM.congr fun η hη ↦ coe_sphereSection_of_ne hd hη

/-- Borel measurability of `sphereSection d hd`. -/
@[fun_prop]
theorem measurable_sphereSection (d : ℕ) (hd : 2 ≤ d) : Measurable (sphereSection d hd) := by
  have : NeZero d := ⟨by omega⟩
  exact measurable_of_continuousOn_compl_singleton (northPole d) (continuousOn_sphereSection d hd)

/-- **Coset-representative independence (Lebesgue integral)**: if `g₁` and `g₂` send
`northPole d` to the same point on $\mathbb{S}^{d-1}$, then the `SO(d - 1)` fiber integrals
agree. -/
theorem lintegral_stabilizer_eq_of_actSphere_eq {d : ℕ} [NeZero d]
    {g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ}
    (hact : actSphere g₁ (northPole d) = actSphere g₂ (northPole d))
    (f : Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ≥0∞) :
    (∫⁻ h, f (g₁ * stabilizerEmb (Nat.sub_le d 1) h) ∂haarProbMeasure (d - 1)) =
      ∫⁻ h, f (g₂ * stabilizerEmb (Nat.sub_le d 1) h) ∂haarProbMeasure (d - 1) := by
  obtain ⟨k, hk⟩ := mem_range_stabilizerEmb_pred_iff.mpr
    (by rw [actSphere_mul, hact, actSphere_inv_actSphere] :
      actSphere (g₂⁻¹ * g₁) (northPole d) = northPole d)
  have hrep : g₁ = g₂ * stabilizerEmb (Nat.sub_le d 1) k := by rw [hk, mul_inv_cancel_left]
  simp_rw [hrep, mul_assoc, ← map_mul]
  exact lintegral_mul_left_eq_self (fun h ↦ f (g₂ * stabilizerEmb (Nat.sub_le d 1) h)) k

/-- **Coset-representative independence (Bochner integral)**: if `g₁` and `g₂` send
`northPole d` to the same point on $\mathbb{S}^{d-1}$, then the `SO(d - 1)` Bochner integrals
agree. -/
theorem integral_stabilizer_eq_of_actSphere_eq {d : ℕ} [NeZero d]
    {g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ}
    (hact : actSphere g₁ (northPole d) = actSphere g₂ (northPole d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.specialOrthogonalGroup (Fin d) ℝ → E) :
    (∫ h, f (g₁ * stabilizerEmb (Nat.sub_le d 1) h) ∂haarProbMeasure (d - 1)) =
      ∫ h, f (g₂ * stabilizerEmb (Nat.sub_le d 1) h) ∂haarProbMeasure (d - 1) := by
  obtain ⟨k, hk⟩ := mem_range_stabilizerEmb_pred_iff.mpr
    (by rw [actSphere_mul, hact, actSphere_inv_actSphere] :
      actSphere (g₂⁻¹ * g₁) (northPole d) = northPole d)
  have hrep : g₁ = g₂ * stabilizerEmb (Nat.sub_le d 1) k := by rw [hk, mul_inv_cancel_left]
  simp_rw [hrep, mul_assoc, ← map_mul]
  exact integral_mul_left_eq_self (fun h ↦ f (g₂ * stabilizerEmb (Nat.sub_le d 1) h)) k

private def extractStabilizerPred (d : ℕ) (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ := by
  classical
  let B : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Matrix.of fun i j ↦
    (g : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (Nat.sub_le d 1) i)
      (Fin.castLE (Nat.sub_le d 1) j)
  exact if hB : B ∈ Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ then ⟨B, hB⟩ else 1

private lemma extractStabilizerPred_stabilizerEmb {d : ℕ}
    (h : Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ) :
    extractStabilizerPred d (stabilizerEmb (Nat.sub_le d 1) h) = h := by
  have hB : Matrix.of (fun i j : Fin (d - 1) ↦
      (stabilizerEmb (Nat.sub_le d 1) h : Matrix (Fin d) (Fin d) ℝ)
        (Fin.castLE (Nat.sub_le d 1) i) (Fin.castLE (Nat.sub_le d 1) j)) =
      (h : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) := by ext i j; simp [Matrix.of_apply]
  apply Subtype.ext; unfold extractStabilizerPred; dsimp only; simp only [hB, h.property,
    ↓reduceDIte]

private lemma measurable_extractStabilizerPred (d : ℕ) :
    Measurable (extractStabilizerPred d) := by
  classical
  let Bfn : Matrix.specialOrthogonalGroup (Fin d) ℝ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    fun g ↦ Matrix.of fun i j ↦ (g : Matrix (Fin d) (Fin d) ℝ)
      (Fin.castLE (Nat.sub_le d 1) i) (Fin.castLE (Nat.sub_le d 1) j)
  have hBmeas : Measurable Bfn :=
    (Continuous.matrixOf (continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_subtypeVal.matrix_elem _ _)).measurable
  have hs : MeasurableSet (Bfn ⁻¹' (Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :
      Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ))) :=
    (TauCeti.Matrix.isClosed_specialOrthogonalGroup).measurableSet.preimage hBmeas
  have hite : Measurable fun g ↦
      if g ∈ Bfn ⁻¹' (Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ))
      then Bfn g else (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :=
    Measurable.ite hs hBmeas measurable_const
  have heq : (fun g ↦ (extractStabilizerPred d g : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) =
      fun g ↦ if g ∈ Bfn ⁻¹' (Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ))
        then Bfn g else 1 := funext fun g ↦ by
    unfold extractStabilizerPred; dsimp only
    change (if hB : Bfn g ∈ Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ
        then (⟨Bfn g, hB⟩ : Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ) else 1).val = _
    by_cases hg : Bfn g ∈ Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ
    · have hmem : g ∈ Bfn ⁻¹' (Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) := hg
      simp only [hg, ↓reduceDIte, hmem, ↓reduceIte]
    · have hmem : g ∉ Bfn ⁻¹' (Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) := hg
      simp only [hg, ↓reduceDIte, hmem, ↓reduceIte, OneMemClass.coe_one]
  exact (heq ▸ hite).subtype_mk

/-- **Quotient measure identity**: for `2 ≤ d`, the product of `uniformSphereMeasure` on
$\mathbb{S}^{d-1}$ and `haarProbMeasure (d - 1)` on $SO(d - 1)$ pushes forward under
`(η, h) ↦ sphereSection d hd η * stabilizerEmb _ h` to `haarProbMeasure d`. -/
theorem map_sphereSection_mul_stabilizerEmb (d : ℕ) (hd : 2 ≤ d) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (haarProbMeasure (d - 1))).map
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ ↦
        sphereSection d hd p.1 * stabilizerEmb (Nat.sub_le d 1) p.2) =
      haarProbMeasure d := by
  have : NeZero d := ⟨by omega⟩
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let μ' := haarProbMeasure (d - 1)
  let emb := stabilizerEmb (Nat.sub_le d 1)
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ →
      Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun p ↦ sphereSection d hd p.1 * emb p.2
  have hΦ : Measurable Φ :=
    ((measurable_sphereSection d hd).comp measurable_fst).mul
      ((measurable_stabilizerEmb (Nat.sub_le d 1)).comp measurable_snd)
  let ν : Measure (Matrix.specialOrthogonalGroup (Fin d) ℝ) := (σ.prod μ').map Φ
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    let k : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ := fun η ↦
      extractStabilizerPred d
        ((sphereSection d hd (actSphere g η))⁻¹ * (g * sphereSection d hd η))
    have hk_meas : Measurable k := (measurable_extractStabilizerPred d).comp <|
      ((measurable_sphereSection d hd).comp (continuous_actSphere_right g).measurable).inv.mul
        (measurable_const.mul (measurable_sphereSection d hd))
    have hk_eq : ∀ η,
        emb (k η) = (sphereSection d hd (actSphere g η))⁻¹ * (g * sphereSection d hd η) := by
      intro η
      obtain ⟨u, hu⟩ := mem_range_stabilizerEmb_pred_iff.mpr
        (by rw [actSphere_mul, actSphere_mul, actSphere_sphereSection_northPole, actSphere_eq_iff,
          inv_inv, actSphere_sphereSection_northPole] :
          actSphere ((sphereSection d hd (actSphere g η))⁻¹ * (g * sphereSection d hd η))
            (northPole d) = northPole d)
      dsimp [k]; rw [← hu, extractStabilizerPred_stabilizerEmb]
    let T : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ :=
      fun p ↦ (actSphere g p.1, k p.1 * p.2)
    have hT_mp : MeasurePreserving T (σ.prod μ') (σ.prod μ') :=
      (measurePreserving_actSphere g).skew_product (g := fun η h ↦ k η * h)
        ((hk_meas.comp measurable_fst).mul measurable_snd)
        (Filter.Eventually.of_forall fun η ↦ map_mul_left_eq_self μ' (k η))
    have hcomm : (g * ·) ∘ Φ = Φ ∘ T := funext fun p ↦ by
      dsimp [Φ, T]; rw [map_mul, hk_eq p.1, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left]
    change ν.map (g * ·) = ν; dsimp [ν]
    rw [Measure.map_map (measurable_const_mul g) hΦ, hcomm,
      ← Measure.map_map hΦ hT_mp.measurable, hT_mp.map_eq]⟩
  exact eq_haarProbMeasure_of_isMulLeftInvariant d ν

/-- **Sphere quotient integration formula (Lebesgue integral)**: for `2 ≤ d` and any
a.e.-measurable function `f : SO(d) → ℝ≥0∞`, `haarProbMeasure d` disintegrates over
`uniformSphereMeasure` and `haarProbMeasure (d - 1)` via `sphereSection`. -/
theorem lintegral_haarProbMeasure_eq_sphere_stabilizer {d : ℕ} (hd : 2 ≤ d)
    {f : Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (haarProbMeasure d)) :
    ∫⁻ g, f g ∂haarProbMeasure d =
      ∫⁻ η, ∫⁻ h, f (sphereSection d hd η * stabilizerEmb (Nat.sub_le d 1) h)
          ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : NeZero d := ⟨by omega⟩
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ →
      Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun p ↦ sphereSection d hd p.1 * stabilizerEmb (Nat.sub_le d 1) p.2
  have hΦ : Measurable Φ :=
    ((measurable_sphereSection d hd).comp measurable_fst).mul
      ((measurable_stabilizerEmb (Nat.sub_le d 1)).comp measurable_snd)
  have hf_map : AEMeasurable f
      (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (haarProbMeasure (d - 1))).map Φ) := by rwa [map_sphereSection_mul_stabilizerEmb d hd]
  rw [← map_sphereSection_mul_stabilizerEmb d hd, lintegral_map' hf_map hΦ.aemeasurable]
  exact lintegral_prod (f ∘ Φ) (hf_map.comp_measurable hΦ)

/-- **Sphere quotient integration formula for arbitrary coset representatives (Lebesgue)**:
holds for any family `g_rep : 𝕊^{d-1} → SO(d)` with `g_rep η e^{d-1} = η`. -/
theorem lintegral_haarProbMeasure_eq_sphere_stabilizer_of_actSphere_eq {d : ℕ} [NeZero d]
    (hd : 2 ≤ d)
    (g_rep : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hg_rep : ∀ η, actSphere (g_rep η) (northPole d) = η)
    {f : Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (haarProbMeasure d)) :
    ∫⁻ g, f g ∂haarProbMeasure d =
      ∫⁻ η, ∫⁻ h, f (g_rep η * stabilizerEmb (Nat.sub_le d 1) h)
          ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [lintegral_haarProbMeasure_eq_sphere_stabilizer hd hf]
  exact lintegral_congr fun η ↦ lintegral_stabilizer_eq_of_actSphere_eq
    (by rw [actSphere_sphereSection_northPole, hg_rep η]) f

/-- **Sphere quotient integration formula (Bochner integral)**: for `2 ≤ d` and any integrable
function `f : SO(d) → E`, `haarProbMeasure d` disintegrates over `uniformSphereMeasure` and
`haarProbMeasure (d - 1)` via `sphereSection`. -/
theorem integral_haarProbMeasure_eq_sphere_stabilizer {d : ℕ} (hd : 2 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.specialOrthogonalGroup (Fin d) ℝ → E}
    (hf : Integrable f (haarProbMeasure d)) :
    ∫ g, f g ∂haarProbMeasure d =
      ∫ η, ∫ h, f (sphereSection d hd η * stabilizerEmb (Nat.sub_le d 1) h)
          ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : NeZero d := ⟨by omega⟩
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ →
      Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun p ↦ sphereSection d hd p.1 * stabilizerEmb (Nat.sub_le d 1) p.2
  have hΦ : Measurable Φ :=
    ((measurable_sphereSection d hd).comp measurable_fst).mul
      ((measurable_stabilizerEmb (Nat.sub_le d 1)).comp measurable_snd)
  have hf_map : Integrable f
      (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (haarProbMeasure (d - 1))).map Φ) := by rwa [map_sphereSection_mul_stabilizerEmb d hd]
  rw [← map_sphereSection_mul_stabilizerEmb d hd, integral_map hΦ.aemeasurable hf_map.1]
  exact integral_prod (f ∘ Φ) ((integrable_map_measure hf_map.1 hΦ.aemeasurable).mp hf_map)

/-- **Sphere quotient integration formula for arbitrary coset representatives (Bochner)**:
for `2 ≤ d`, `Integrable f (haarProbMeasure d)`, and any family `g_rep : 𝕊^{d-1} → SO(d)`
with `∀ η, actSphere (g_rep η) (northPole d) = η`, the `SO(d)` integral disintegrates over
`uniformSphereMeasure` and `haarProbMeasure (d - 1)`. -/
theorem integral_haarProbMeasure_eq_sphere_stabilizer_of_actSphere_eq {d : ℕ} [NeZero d]
    (hd : 2 ≤ d)
    (g_rep : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hg_rep : ∀ η, actSphere (g_rep η) (northPole d) = η)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.specialOrthogonalGroup (Fin d) ℝ → E}
    (hf : Integrable f (haarProbMeasure d)) :
    ∫ g, f g ∂haarProbMeasure d =
      ∫ η, ∫ h, f (g_rep η * stabilizerEmb (Nat.sub_le d 1) h) ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [integral_haarProbMeasure_eq_sphere_stabilizer hd hf]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun η ↦
    integral_stabilizer_eq_of_actSphere_eq
      (by rw [actSphere_sphereSection_northPole, hg_rep η]) f

/-- **Two-step quotient integration on $SO(d)$**: for `3 ≤ d` (in particular `4 ≤ d`) and any
integrable `f : SO(d) → E`, disintegrating `haarProbMeasure d` across $\mathbb{S}^{d-1}$,
$\mathbb{S}^{d-2}$, and $SO(d - 2)$ yields the triple integral formula. -/
theorem integral_haarProbMeasure_two_step {d : ℕ} [NeZero d] [NeZero (d - 1)] (hd : 3 ≤ d)
    (g_rep : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hg_rep : ∀ η, actSphere (g_rep η) (northPole d) = η)
    (h_rep : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 →
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ)
    (hh_rep : ∀ ν, actSphere (h_rep ν) (northPole (d - 1)) = ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.specialOrthogonalGroup (Fin d) ℝ → E}
    (hf : Integrable f (haarProbMeasure d)) :
    ∫ g, f g ∂haarProbMeasure d =
      ∫ η, ∫ ν, ∫ k,
          f (g_rep η * stabilizerEmb (Nat.sub_le d 1)
            (h_rep ν * stabilizerEmb (Nat.sub_le (d - 1) 1) k))
          ∂haarProbMeasure (d - 1 - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hd2 : 2 ≤ d := by omega
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ →
      Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun p ↦ sphereSection d hd2 p.1 * stabilizerEmb (Nat.sub_le d 1) p.2
  have hΦ : Measurable Φ :=
    ((measurable_sphereSection d hd2).comp measurable_fst).mul
      ((measurable_stabilizerEmb (Nat.sub_le d 1)).comp measurable_snd)
  have hfib_ae : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      Integrable (fun h ↦ f (sphereSection d hd2 η * stabilizerEmb (Nat.sub_le d 1) h))
        (haarProbMeasure (d - 1)) := by
    rw [← map_sphereSection_mul_stabilizerEmb d hd2] at hf
    exact ((integrable_map_measure hf.1 hΦ.aemeasurable).mp hf).prod_right_ae
  rw [integral_haarProbMeasure_eq_sphere_stabilizer hd2 hf]
  refine integral_congr_ae ?_
  filter_upwards [hfib_ae] with η hη_int
  have hη_rep_int :
      Integrable (fun h ↦ f (g_rep η * stabilizerEmb (Nat.sub_le d 1) h))
        (haarProbMeasure (d - 1)) := by
    obtain ⟨u, hu⟩ := mem_range_stabilizerEmb_pred_iff.mpr
      (by
        rw [actSphere_mul, actSphere_sphereSection_northPole, actSphere_eq_iff, inv_inv,
          hg_rep η] :
        actSphere ((g_rep η)⁻¹ * sphereSection d hd2 η) (northPole d) = northPole d)
    have hrep_eq : sphereSection d hd2 η = g_rep η * stabilizerEmb (Nat.sub_le d 1) u := by
      rw [hu, mul_inv_cancel_left]
    have hcomp_u :=
      (measurePreserving_mul_left (haarProbMeasure (d - 1)) u⁻¹).integrable_comp_of_integrable
        hη_int
    have hshift :
        (fun h ↦ f (g_rep η * stabilizerEmb (Nat.sub_le d 1) h)) =
          (fun h ↦ f (sphereSection d hd2 η * stabilizerEmb (Nat.sub_le d 1) h)) ∘
            (u⁻¹ * ·) := by
      funext h
      change f (g_rep η * stabilizerEmb (Nat.sub_le d 1) h) =
        f (sphereSection d hd2 η * stabilizerEmb (Nat.sub_le d 1) (u⁻¹ * h))
      rw [hrep_eq, mul_assoc, ← map_mul, mul_inv_cancel_left]
    rwa [hshift]
  have hact_eq : actSphere (sphereSection d hd2 η) (northPole d) =
      actSphere (g_rep η) (northPole d) := by
    rw [actSphere_sphereSection_northPole, hg_rep η]
  rw [integral_stabilizer_eq_of_actSphere_eq hact_eq f]
  exact integral_haarProbMeasure_eq_sphere_stabilizer_of_actSphere_eq (by omega) h_rep hh_rep
    hη_rep_int

end QuotientIntegration

/-! ### 5. Planar Rotations `so2Rotation` and Haar Integral on $SO(2)$ -/

section PlanarRotations

/-- Planar rotation matrix $h(\gamma) \in SO(2)$ by angle $\gamma \in \mathbb{R}$, given by
$\begin{pmatrix} \cos\gamma & -\sin\gamma \\ \sin\gamma & \cos\gamma \end{pmatrix}$. -/
def so2Rotation (γ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos γ else -Real.sin γ)
      else (if j = 0 then Real.sin γ else Real.cos γ), by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, by simp, by simpa [sq] using Real.cos_sq_add_sin_sq γ⟩⟩

/-- Definitional entry formula for `so2Rotation`. -/
theorem coe_so2Rotation (γ : ℝ) :
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos γ else -Real.sin γ)
        else (if j = 0 then Real.sin γ else Real.cos γ) := rfl

/-- Upper-left `(0, 0)` entry of `so2Rotation γ`. -/
@[simp, grind =]
theorem so2Rotation_apply_zero_zero (γ : ℝ) :
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.cos γ := rfl

/-- Upper-right `(0, 1)` entry of `so2Rotation γ`. -/
@[simp, grind =]
theorem so2Rotation_apply_zero_one (γ : ℝ) :
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -Real.sin γ := rfl

/-- Lower-left `(1, 0)` entry of `so2Rotation γ`. -/
@[simp, grind =]
theorem so2Rotation_apply_one_zero (γ : ℝ) :
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sin γ := rfl

/-- Lower-right `(1, 1)` entry of `so2Rotation γ`. -/
@[simp, grind =]
theorem so2Rotation_apply_one_one (γ : ℝ) :
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.cos γ := rfl

/-- At angle `0`, `so2Rotation 0` is the identity in $SO(2)$. -/
@[simp, grind =]
theorem so2Rotation_zero : so2Rotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle-addition law `so2Rotation (γ₁ + γ₂) = so2Rotation γ₁ * so2Rotation γ₂`. -/
theorem so2Rotation_add (γ₁ γ₂ : ℝ) :
    so2Rotation (γ₁ + γ₂) = so2Rotation γ₁ * so2Rotation γ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Angle negation inverts `so2Rotation γ` in $SO(2)$. -/
@[simp, grind =]
theorem so2Rotation_neg (γ : ℝ) : so2Rotation (-γ) = (so2Rotation γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← so2Rotation_add, neg_add_cancel, so2Rotation_zero])

/-- Angle subtraction sends `γ₁ - γ₂` to `so2Rotation γ₁ * (so2Rotation γ₂)⁻¹`. -/
theorem so2Rotation_sub (γ₁ γ₂ : ℝ) :
    so2Rotation (γ₁ - γ₂) = so2Rotation γ₁ * (so2Rotation γ₂)⁻¹ := by
  rw [sub_eq_add_neg, so2Rotation_add, so2Rotation_neg]

/-- `so2Rotation` is $2\pi$-periodic. -/
theorem so2Rotation_periodic : Function.Periodic so2Rotation (2 * Real.pi) := fun γ ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Continuity of `so2Rotation : ℝ → SO(2)`. -/
@[continuity, fun_prop]
theorem continuous_so2Rotation : Continuous so2Rotation := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j <;> dsimp
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos

private def so2CircleHomeomorph : Circle ≃ₜ Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then z.val.re else -z.val.im)
      else (if j = 0 then z.val.im else z.val.re), by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    have hz : Complex.normSq z.val = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
    exact ⟨rfl, by simp, by simpa [Complex.normSq_apply, sq] using hz⟩⟩
  invFun h :=
    ⟨⟨(h : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩,
      mem_sphere_zero_iff_norm.mpr (by
        obtain ⟨-, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.property
        rw [h01, neg_sq] at hsq
        rw [Complex.norm_def, Real.sqrt_eq_one]; simpa [Complex.normSq_apply, sq] using hsq)⟩
  left_inv _ := by ext; rfl
  right_inv h := by
    obtain ⟨h00, h01, -⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.property
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> dsimp
    · exact Complex.continuous_re.comp continuous_subtypeVal
    · exact (Complex.continuous_im.comp continuous_subtypeVal).neg
    · exact Complex.continuous_im.comp continuous_subtypeVal
    · exact Complex.continuous_re.comp continuous_subtypeVal
  continuous_invFun :=
    Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtypeVal.matrix_elem 0 0).prodMk
        (continuous_subtypeVal.matrix_elem 1 0))) _

private def so2AddCircleHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  AddCircle.homeomorphCircle'.trans so2CircleHomeomorph

private lemma so2AddCircleHomeomorph_coe (γ : ℝ) :
    so2AddCircleHomeomorph (γ : AddCircle (2 * Real.pi)) = so2Rotation γ := by
  ext i j
  change (if i = 0 then (if j = 0 then (Circle.exp γ : ℂ).re else -(Circle.exp γ : ℂ).im)
      else (if j = 0 then (Circle.exp γ : ℂ).im else (Circle.exp γ : ℂ).re)) =
    (so2Rotation γ : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rotation, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]

private lemma so2AddCircleHomeomorph_add (x y : AddCircle (2 * Real.pi)) :
    so2AddCircleHomeomorph (x + y) = so2AddCircleHomeomorph x * so2AddCircleHomeomorph y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, so2AddCircleHomeomorph_coe, so2AddCircleHomeomorph_coe,
    so2AddCircleHomeomorph_coe, so2Rotation_add]

/-- Every element of $SO(2)$ is a planar rotation `so2Rotation γ` for some `γ : ℝ`. -/
theorem so2Rotation_surjective : Function.Surjective so2Rotation := fun h ↦ by
  obtain ⟨x, hx⟩ := so2AddCircleHomeomorph.surjective h
  obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨γ, by simpa [QuotientAddGroup.mk'_apply, so2AddCircleHomeomorph_coe] using hx⟩

/-- Every element of $SO(2)$ arises from a unique angle `γ ∈ Set.Ico 0 (2 * Real.pi)`. -/
theorem existsUnique_so2Rotation_Ico (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ∃! γ : ℝ, γ ∈ Set.Ico 0 (2 * Real.pi) ∧ so2Rotation γ = h := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let x : AddCircle (2 * Real.pi) := so2AddCircleHomeomorph.symm h
  let e := AddCircle.equivIco (2 * Real.pi) 0
  have hcoe : ((e x : ℝ) : AddCircle (2 * Real.pi)) = x := e.symm_apply_apply x
  refine ⟨(e x).val, ⟨by simpa using (e x).property, ?_⟩, fun γ ⟨hγ_mem, hγ_eq⟩ ↦ ?_⟩
  · rw [← so2AddCircleHomeomorph_coe, hcoe, so2AddCircleHomeomorph.apply_symm_apply]
  · have hcoe_eq : (γ : AddCircle (2 * Real.pi)) = ((e x : ℝ) : AddCircle (2 * Real.pi)) := by
      apply so2AddCircleHomeomorph.injective
      rw [so2AddCircleHomeomorph_coe, hγ_eq, hcoe, so2AddCircleHomeomorph.apply_symm_apply]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (by simpa using hγ_mem) (e x).property).mp hcoe_eq

private lemma map_so2AddCircleHomeomorph_haarAddCircle :
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩).map so2AddCircleHomeomorph =
      haarProbMeasure 2 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let μC : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let ν := μC.map so2AddCircleHomeomorph
  have hmeas : Measurable so2AddCircleHomeomorph := so2AddCircleHomeomorph.continuous.measurable
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    obtain ⟨x₀, rfl⟩ := so2AddCircleHomeomorph.surjective g
    have hcomm : (so2AddCircleHomeomorph x₀ * ·) ∘ so2AddCircleHomeomorph =
        so2AddCircleHomeomorph ∘ (x₀ + ·) :=
      funext fun y ↦ (so2AddCircleHomeomorph_add x₀ y).symm
    change ν.map (so2AddCircleHomeomorph x₀ * ·) = ν; dsimp [ν]
    rw [Measure.map_map (measurable_const_mul _) hmeas, hcomm,
      ← Measure.map_map hmeas (measurable_const_add x₀), map_add_left_eq_self μC x₀]⟩
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  exact eq_haarProbMeasure_of_isMulLeftInvariant 2 ν

/-- **Haar integral formula on $SO(2)$**: for any real normed space `E` and any function
`f : SO(2) → E`, the normalized Haar integral equals `(2 * Real.pi)⁻¹` times the interval
integral of `f (so2Rotation γ)` over `0..2 * Real.pi`. -/
theorem integral_haarProbMeasure_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.specialOrthogonalGroup (Fin 2) ℝ → E) :
    ∫ h, f h ∂haarProbMeasure 2 =
      (2 * Real.pi)⁻¹ • ∫ γ in (0 : ℝ)..(2 * Real.pi), f (so2Rotation γ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [← map_so2AddCircleHomeomorph_haarAddCircle]
  have heq :
      ∫ h, f h ∂Measure.map so2AddCircleHomeomorph.toMeasurableEquiv AddCircle.haarAddCircle =
        ∫ x : AddCircle (2 * Real.pi), f (so2AddCircleHomeomorph x) ∂AddCircle.haarAddCircle :=
    integral_map_equiv so2AddCircleHomeomorph.toMeasurableEquiv f
  rw [← so2AddCircleHomeomorph.toMeasurableEquiv_coe, heq, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun x : AddCircle (2 * Real.pi) ↦ f (so2AddCircleHomeomorph x))]
  simp only [zero_add, so2AddCircleHomeomorph_coe]

/-- Non-vacuity witness on $SO(2)$: `so2Rotation Real.pi ≠ 1`. -/
theorem so2Rotation_pi_ne_one : so2Rotation Real.pi ≠ 1 := fun h ↦ by
  have h00 : (so2Rotation Real.pi : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by rw [h]; rfl
  simp at h00; norm_num at h00

/-- Non-commutativity witness on $SO(3)$: the planar rotation by $\pi/2$ in the $(0, 1)$-plane
and a reflection-pair rotation exchanging coordinate axes do not commute. -/
theorem exists_noncomm_specialOrthogonalGroup_fin_three :
    ∃ g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g₁ * g₂ ≠ g₂ * g₁ := by
  let g₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    stabilizerEmb (by omega : 2 ≤ 3) (so2Rotation (Real.pi / 2))
  let v : Fin 3 → ℝ := ![0, 1, 1]
  let g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    TauCeti.reflectionPair v (Pi.single 0 1) 1 2
      (by simp [v, dotProduct, Fin.sum_univ_three]; norm_num)
      (by simp [dotProduct_single])
  refine ⟨g₁, g₂, fun hcomm ↦ ?_⟩
  have hent := congrFun (congrFun (congrArg Subtype.val hcomm) 2) 0
  have h10 : (g₁ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 := by
    simpa [g₁] using stabilizerEmb_castLE (by omega : 2 ≤ 3) (so2Rotation (Real.pi / 2)) 1 0
  have h20 : (g₁ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by
    rw [stabilizerEmb_apply_of_le_left (by omega : 2 ≤ 3) _ (by decide) 0]; simp
  simp [g₂, TauCeti.coe_reflectionPair, TauCeti.reflectionMatrix_apply, Matrix.mul_apply,
    Fin.sum_univ_three, v, h10, h20] at hent

end PlanarRotations

end Matrix.SpecialOrthogonalGroup
