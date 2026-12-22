module

public import PaperLib.Dynamics.Teichmuller.PlanarLattice.Basic
public import PaperLib.Dynamics.Teichmuller.SiegelVeech.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Geometry.Lie.Subgroup.Countable.Examples
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

import PaperLib.Dynamics.Teichmuller.PlanarLattice.CountingBounds

/-!
# The Unit-Area Torus Stratum $\mathcal{H}_1(0)$ and Lattice Holonomy Configurations

We construct the canonical homogeneous-space model of the unit-area torus stratum
$\mathcal{H}_1(0) \cong \mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}_2(\mathbb{Z})$
(`Dynamics.UnitAreaTorusStratum`), equip it with its quotient measurable structure coinciding with
the Borel $\sigma$-algebra of the quotient topology, define the column vectors
`Dynamics.sl2ColVec₀` and `Dynamics.sl2ColVec₁`, and construct the $\mathrm{SL}_2(\mathbb{R})$-
equivariant nonzero and primitive saddle-connection holonomy configurations
`Dynamics.unitTorusAllHolonomy` and `Dynamics.unitTorusPrimHolonomy` together with their
antipodal symmetry, countability, ball-intersection finiteness, and nontriviality witnesses.

## Main declarations

- `Dynamics.UnitAreaTorusStratum`, `Dynamics.instMeasurableSpaceUnitAreaTorusStratum`,
  `Dynamics.measurable_from_unitAreaTorusStratum_iff`,
  `Dynamics.instBorelSpaceUnitAreaTorusStratum`, `Dynamics.instNontrivialUnitAreaTorusStratum`.
- `Dynamics.sl2ColVec₀`, `Dynamics.sl2ColVec₁`, `Dynamics.planarBasisDet_sl2ColVec`.
- `Dynamics.unitTorusAllHolonomy`, `Dynamics.unitTorusPrimHolonomy`,
  `Dynamics.unitTorusAllHolonomy_smul`, `Dynamics.unitTorusPrimHolonomy_smul`,
  `Dynamics.unitTorusPrimHolonomy_subset_unitTorusAllHolonomy`,
  `Dynamics.finite_unitTorusAllHolonomy_inter_closedBall`,
  `Dynamics.finite_unitTorusPrimHolonomy_inter_closedBall`,
  `Dynamics.unitTorusAllHolonomy_nonempty`.
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped Dynamics MatrixGroups Pointwise Topology

namespace Dynamics

/-! ### Unit-area torus stratum $\mathcal{H}_1(0)$ and holonomy configurations -/

section StratumAndHolonomy

/-- Canonical model of the unit-area torus stratum
$\mathcal{H}_1(0) \cong \mathrm{SL}_2(\mathbb{R}) / \mathrm{SL}_2(\mathbb{Z})$. -/
abbrev UnitAreaTorusStratum : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ TauCeti.Lie.integralSL2Subgroup

/-- Quotient measurable structure on `Dynamics.UnitAreaTorusStratum` coinduced from the subspace
measurable structure of $\mathrm{SL}_2(\mathbb{R}) \subseteq \mathrm{Mat}_{2 \times 2}(\mathbb{R})$.
Definitionally equal to `QuotientGroup.measurableSpace` whenever $\mathrm{SL}_2(\mathbb{R})$ carries
`Subtype.instMeasurableSpace`. -/
scoped instance instMeasurableSpaceUnitAreaTorusStratum :
    MeasurableSpace UnitAreaTorusStratum :=
  @QuotientGroup.measurableSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) _
    (@Subtype.instMeasurableSpace (Matrix (Fin 2) (Fin 2) ℝ) _ inferInstance)
    TauCeti.Lie.integralSL2Subgroup

/-- Measurability criterion for maps out of `Dynamics.UnitAreaTorusStratum` with respect to its
quotient measurable structure. -/
theorem measurable_from_unitAreaTorusStratum_iff {α : Type*} [MeasurableSpace α]
    {f : UnitAreaTorusStratum → α} :
    Measurable f ↔
      @Measurable (SL(2, ℝ)) α Subtype.instMeasurableSpace _ (f ∘ QuotientGroup.mk) :=
  @QuotientGroup.measurable_from_quotient α _ (SL(2, ℝ)) _ Subtype.instMeasurableSpace
    TauCeti.Lie.integralSL2Subgroup f

private theorem isClosed_integralSL2Subgroup :
    IsClosed (TauCeti.Lie.integralSL2Subgroup : Set (SL(2, ℝ))) := by
  have heq : (TauCeti.Lie.integralSL2Subgroup : Set (SL(2, ℝ))) =
      ⋂ i : Fin 2, ⋂ j : Fin 2,
        (fun g : SL(2, ℝ) ↦ g.val i j) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext g
    simp only [SetLike.mem_coe, TauCeti.Lie.mem_integralSL2Subgroup, mem_iInter, mem_preimage,
      mem_range]
    refine ⟨fun ⟨γ, hγ⟩ i j ↦ ⟨γ.val i j, by rw [← hγ]; rfl⟩, fun h ↦ ?_⟩
    choose M hM using h
    have hdet : (Matrix.of M).det = 1 := by
      apply Int.cast_injective (α := ℝ)
      calc ((Matrix.of M).det : ℝ)
          = ((Int.castRingHom ℝ).mapMatrix (Matrix.of M)).det :=
            RingHom.map_det (Int.castRingHom ℝ) (Matrix.of M)
        _ = g.val.det := congrArg Matrix.det (by ext i j; exact hM i j)
        _ = ((1 : ℤ) : ℝ) := by rw [g.property, Int.cast_one]
    exact ⟨⟨Matrix.of M, hdet⟩, Subtype.ext (by ext i j; exact hM i j)⟩
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hcont : Continuous (fun g : SL(2, ℝ) ↦ g.val i j) :=
    (continuous_apply_apply i j).comp continuous_subtypeVal
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont

/-- The quotient measurable structure on `Dynamics.UnitAreaTorusStratum` coincides with the Borel
$\sigma$-algebra of the quotient topology. -/
scoped instance instBorelSpaceUnitAreaTorusStratum : BorelSpace UnitAreaTorusStratum := by
  let _ : MeasurableSpace (SL(2, ℝ)) := Subtype.instMeasurableSpace
  have _ : BorelSpace (SL(2, ℝ)) :=
    inferInstanceAs (BorelSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})
  have _ : PolishSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  have _ : PolishSpace (SL(2, ℝ)) :=
    (isClosed_eq continuous_id.matrix_det continuous_const :
      IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1}).polishSpace
  have _ : T1Space UnitAreaTorusStratum :=
    QuotientGroup.t1Space_iff.mpr isClosed_integralSL2Subgroup
  have _ : SecondCountableTopology UnitAreaTorusStratum := inferInstance
  exact Quotient.borelSpace

/-- First column vector $g e_0 \in \mathbb{R}^2$ of $g \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2ColVec₀ (g : SL(2, ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  sl2PlanarAct g (WithLp.toLp 2 ![1, 0])

/-- Second column vector $g e_1 \in \mathbb{R}^2$ of $g \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2ColVec₁ (g : SL(2, ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  sl2PlanarAct g (WithLp.toLp 2 ![0, 1])

/-- Definitional formula for `Dynamics.sl2ColVec₀`. -/
theorem sl2ColVec₀_def (g : SL(2, ℝ)) :
    sl2ColVec₀ g = sl2PlanarAct g (WithLp.toLp 2 ![1, 0]) := by rfl

/-- Definitional formula for `Dynamics.sl2ColVec₁`. -/
theorem sl2ColVec₁_def (g : SL(2, ℝ)) :
    sl2ColVec₁ g = sl2PlanarAct g (WithLp.toLp 2 ![0, 1]) := by rfl

/-- Coordinatewise evaluation of `Dynamics.sl2ColVec₀` gives the first column entries of `g`. -/
@[simp, grind =]
theorem sl2ColVec₀_apply (g : SL(2, ℝ)) (i : Fin 2) : (sl2ColVec₀ g).ofLp i = g.val i 0 := by
  rw [sl2ColVec₀_def, sl2PlanarAct_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinatewise evaluation of `Dynamics.sl2ColVec₁` gives the second column entries of `g`. -/
@[simp, grind =]
theorem sl2ColVec₁_apply (g : SL(2, ℝ)) (i : Fin 2) : (sl2ColVec₁ g).ofLp i = g.val i 1 := by
  rw [sl2ColVec₁_def, sl2PlanarAct_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Left multiplication by `h ∈ SL(2, ℝ)` transforms `Dynamics.sl2ColVec₀` by `sl2PlanarAct h`. -/
@[simp, grind =]
theorem sl2ColVec₀_mul (h g : SL(2, ℝ)) : sl2ColVec₀ (h * g) = sl2PlanarAct h (sl2ColVec₀ g) := by
  rw [sl2ColVec₀_def, sl2ColVec₀_def, sl2PlanarAct_mul]

/-- Left multiplication by `h ∈ SL(2, ℝ)` transforms `Dynamics.sl2ColVec₁` by `sl2PlanarAct h`. -/
@[simp, grind =]
theorem sl2ColVec₁_mul (h g : SL(2, ℝ)) : sl2ColVec₁ (h * g) = sl2PlanarAct h (sl2ColVec₁ g) := by
  rw [sl2ColVec₁_def, sl2ColVec₁_def, sl2PlanarAct_mul]

/-- The columns `(sl2ColVec₀ g, sl2ColVec₁ g)` of every $g \in \mathrm{SL}_2(\mathbb{R})$ form a
positively oriented unit-area planar basis. -/
@[simp, grind =]
theorem planarBasisDet_sl2ColVec (g : SL(2, ℝ)) :
    planarBasisDet (sl2ColVec₀ g) (sl2ColVec₁ g) = 1 := by
  rw [planarBasisDet_def, sl2ColVec₀_apply, sl2ColVec₀_apply, sl2ColVec₁_apply, sl2ColVec₁_apply]
  have hdet := g.property; rw [Matrix.det_fin_two] at hdet; linarith

private theorem planarBasisDet_sl2ColVec_ne_zero (g : SL(2, ℝ)) :
    planarBasisDet (sl2ColVec₀ g) (sl2ColVec₁ g) ≠ 0 := by
  rw [planarBasisDet_sl2ColVec]; exact one_ne_zero

private theorem sl2PlanarAct_eq_smul (g : SL(2, ℝ)) (v : EuclideanSpace ℝ (Fin 2)) :
    sl2PlanarAct g v = g • v := by
  ext i; rw [sl2PlanarAct_apply]; rfl

private theorem sl2ColVec_mul_int (g : SL(2, ℝ)) (γ : SL(2, ℤ)) :
    sl2ColVec₀ (g * (γ : SL(2, ℝ))) =
        planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) (γ.val 0 0, γ.val 1 0) ∧
      sl2ColVec₁ (g * (γ : SL(2, ℝ))) =
        planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) (γ.val 0 1, γ.val 1 1) := by
  constructor <;> (
    ext i
    rw [planarLatticeVec_def]
    simp only [sl2ColVec₀_apply, sl2ColVec₁_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, Int.coe_castRingHom]
    ring)

private def intTransposeGL (γ : SL(2, ℤ)) : GL (Fin 2) ℤ :=
  ((Matrix.isUnit_iff_isUnit_det γ.valᵀ).mpr
    (by rw [Matrix.det_transpose, γ.property]; exact isUnit_one)).unit

private theorem sl2_eq_mul_int_of_rel {a b : SL(2, ℝ)}
    (hab : (QuotientGroup.leftRel TauCeti.Lie.integralSL2Subgroup) a b) :
    ∃ γ : SL(2, ℤ), b = a * (γ : SL(2, ℝ)) := by
  obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp (QuotientGroup.leftRel_apply.mp hab)
  exact ⟨γ, by rw [hγ, mul_inv_cancel_left]⟩

/-- Full nonzero saddle-connection holonomy configuration
$\mathcal{S}_{\mathrm{all}}(g\,\mathrm{SL}_2(\mathbb{Z})) = g\mathbb{Z}^2 \setminus \{0\}$
on `Dynamics.UnitAreaTorusStratum`. -/
def unitTorusAllHolonomy (x : UnitAreaTorusStratum) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Quotient.liftOn' x (fun g ↦ planarLatticeAll (sl2ColVec₀ g) (sl2ColVec₁ g)) fun g _ hab ↦ by
    obtain ⟨γ, rfl⟩ := sl2_eq_mul_int_of_rel hab
    rw [(sl2ColVec_mul_int g γ).1, (sl2ColVec_mul_int g γ).2]
    simpa [intTransposeGL, Matrix.transpose_apply] using
      (planarLatticeAll_gl2_basisChange (intTransposeGL γ) (sl2ColVec₀ g) (sl2ColVec₁ g)).symm

/-- Primitive saddle-connection holonomy configuration
$\mathcal{S}_{\mathrm{prim}}(g\,\mathrm{SL}_2(\mathbb{Z}))$ on `Dynamics.UnitAreaTorusStratum`. -/
def unitTorusPrimHolonomy (x : UnitAreaTorusStratum) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Quotient.liftOn' x (fun g ↦ planarLatticePrim (sl2ColVec₀ g) (sl2ColVec₁ g)) fun g _ hab ↦ by
    obtain ⟨γ, rfl⟩ := sl2_eq_mul_int_of_rel hab
    rw [(sl2ColVec_mul_int g γ).1, (sl2ColVec_mul_int g γ).2]
    simpa [intTransposeGL, Matrix.transpose_apply] using
      (planarLatticePrim_gl2_basisChange (intTransposeGL γ) (sl2ColVec₀ g) (sl2ColVec₁ g)).symm

/-- Definitional quotient formula for `Dynamics.unitTorusAllHolonomy`. -/
theorem unitTorusAllHolonomy_def (x : UnitAreaTorusStratum) :
    unitTorusAllHolonomy x =
      Quotient.liftOn' x (fun g ↦ planarLatticeAll (sl2ColVec₀ g) (sl2ColVec₁ g))
        (fun g _ hab ↦ by
          obtain ⟨γ, rfl⟩ := sl2_eq_mul_int_of_rel hab
          rw [(sl2ColVec_mul_int g γ).1, (sl2ColVec_mul_int g γ).2]
          simpa [intTransposeGL, Matrix.transpose_apply] using
            (planarLatticeAll_gl2_basisChange (intTransposeGL γ)
              (sl2ColVec₀ g) (sl2ColVec₁ g)).symm) := by rfl

/-- Definitional quotient formula for `Dynamics.unitTorusPrimHolonomy`. -/
theorem unitTorusPrimHolonomy_def (x : UnitAreaTorusStratum) :
    unitTorusPrimHolonomy x =
      Quotient.liftOn' x (fun g ↦ planarLatticePrim (sl2ColVec₀ g) (sl2ColVec₁ g))
        (fun g _ hab ↦ by
          obtain ⟨γ, rfl⟩ := sl2_eq_mul_int_of_rel hab
          rw [(sl2ColVec_mul_int g γ).1, (sl2ColVec_mul_int g γ).2]
          simpa [intTransposeGL, Matrix.transpose_apply] using
            (planarLatticePrim_gl2_basisChange (intTransposeGL γ)
              (sl2ColVec₀ g) (sl2ColVec₁ g)).symm) := by rfl

/-- Evaluation of `Dynamics.unitTorusAllHolonomy` on a coset representative `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem unitTorusAllHolonomy_mk (g : SL(2, ℝ)) :
    unitTorusAllHolonomy (QuotientGroup.mk g) =
      planarLatticeAll (sl2ColVec₀ g) (sl2ColVec₁ g) := by rfl

/-- Evaluation of `Dynamics.unitTorusPrimHolonomy` on a coset representative
`QuotientGroup.mk g`. -/
@[simp, grind =]
theorem unitTorusPrimHolonomy_mk (g : SL(2, ℝ)) :
    unitTorusPrimHolonomy (QuotientGroup.mk g) =
      planarLatticePrim (sl2ColVec₀ g) (sl2ColVec₁ g) := by rfl

/-- $\mathrm{SL}_2(\mathbb{R})$-equivariance of `Dynamics.unitTorusAllHolonomy`. -/
@[simp, grind =]
theorem unitTorusAllHolonomy_smul (h : SL(2, ℝ)) (x : UnitAreaTorusStratum) :
    unitTorusAllHolonomy (h • x) = sl2PlanarAct h '' unitTorusAllHolonomy x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change planarLatticeAll (sl2ColVec₀ (h * g)) (sl2ColVec₁ (h * g)) =
      sl2PlanarAct h '' planarLatticeAll (sl2ColVec₀ g) (sl2ColVec₁ g)
    rw [sl2ColVec₀_mul, sl2ColVec₁_mul, funext (sl2PlanarAct_eq_smul h)]
    exact (sl2_smul_planarLatticeAll h (sl2ColVec₀ g) (sl2ColVec₁ g)).symm

/-- $\mathrm{SL}_2(\mathbb{R})$-equivariance of `Dynamics.unitTorusPrimHolonomy`. -/
@[simp, grind =]
theorem unitTorusPrimHolonomy_smul (h : SL(2, ℝ)) (x : UnitAreaTorusStratum) :
    unitTorusPrimHolonomy (h • x) = sl2PlanarAct h '' unitTorusPrimHolonomy x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change planarLatticePrim (sl2ColVec₀ (h * g)) (sl2ColVec₁ (h * g)) =
      sl2PlanarAct h '' planarLatticePrim (sl2ColVec₀ g) (sl2ColVec₁ g)
    rw [sl2ColVec₀_mul, sl2ColVec₁_mul, funext (sl2PlanarAct_eq_smul h)]
    exact (sl2_smul_planarLatticePrim h (sl2ColVec₀ g) (sl2ColVec₁ g)).symm

/-- The zero vector does not belong to `Dynamics.unitTorusAllHolonomy x`. -/
@[simp]
theorem zero_notMem_unitTorusAllHolonomy (x : UnitAreaTorusStratum) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ unitTorusAllHolonomy x := by
  induction x using QuotientGroup.induction_on with | H g => exact zero_notMem_planarLatticeAll _ _

/-- The zero vector does not belong to `Dynamics.unitTorusPrimHolonomy x`. -/
@[simp]
theorem zero_notMem_unitTorusPrimHolonomy (x : UnitAreaTorusStratum) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ unitTorusPrimHolonomy x := by
  induction x using QuotientGroup.induction_on with
  | H g => exact zero_notMem_planarLatticePrim (planarBasisDet_sl2ColVec_ne_zero g)

/-- Primitive saddle-connection holonomies form a subset of all nonzero holonomies on
`Dynamics.UnitAreaTorusStratum`. -/
theorem unitTorusPrimHolonomy_subset_unitTorusAllHolonomy (x : UnitAreaTorusStratum) :
    unitTorusPrimHolonomy x ⊆ unitTorusAllHolonomy x := by
  induction x using QuotientGroup.induction_on with
  | H g => exact planarLatticePrim_subset_planarLatticeAll (planarBasisDet_sl2ColVec_ne_zero g)

/-- For every `x : UnitAreaTorusStratum`, `unitTorusAllHolonomy x` is countable. -/
theorem countable_unitTorusAllHolonomy (x : UnitAreaTorusStratum) :
    (unitTorusAllHolonomy x).Countable := by
  induction x using QuotientGroup.induction_on with | H g => exact countable_planarLatticeAll _ _

/-- For every `x : UnitAreaTorusStratum`, `unitTorusPrimHolonomy x` is countable. -/
theorem countable_unitTorusPrimHolonomy (x : UnitAreaTorusStratum) :
    (unitTorusPrimHolonomy x).Countable := by
  induction x using QuotientGroup.induction_on with | H g => exact countable_planarLatticePrim _ _

/-- Antipodal symmetry of `Dynamics.unitTorusAllHolonomy`. -/
@[simp]
theorem neg_mem_unitTorusAllHolonomy_iff {x : UnitAreaTorusStratum}
    {v : EuclideanSpace ℝ (Fin 2)} :
    -v ∈ unitTorusAllHolonomy x ↔ v ∈ unitTorusAllHolonomy x := by
  induction x using QuotientGroup.induction_on with | H g => exact neg_mem_planarLatticeAll_iff

/-- Antipodal symmetry of `Dynamics.unitTorusPrimHolonomy`. -/
@[simp]
theorem neg_mem_unitTorusPrimHolonomy_iff {x : UnitAreaTorusStratum}
    {v : EuclideanSpace ℝ (Fin 2)} :
    -v ∈ unitTorusPrimHolonomy x ↔ v ∈ unitTorusPrimHolonomy x := by
  induction x using QuotientGroup.induction_on with | H g => exact neg_mem_planarLatticePrim_iff

/-- Every closed metric ball meets `unitTorusAllHolonomy x` in finitely many holonomy vectors. -/
theorem finite_unitTorusAllHolonomy_inter_closedBall (x : UnitAreaTorusStratum) (R : ℝ) :
    (unitTorusAllHolonomy x ∩ Metric.closedBall 0 R).Finite := by
  induction x using QuotientGroup.induction_on with
  | H g => exact finite_planarLatticeAll_inter_closedBall (planarBasisDet_sl2ColVec_ne_zero g) R

/-- Every closed metric ball meets `unitTorusPrimHolonomy x` in finitely many holonomy vectors. -/
theorem finite_unitTorusPrimHolonomy_inter_closedBall (x : UnitAreaTorusStratum) (R : ℝ) :
    (unitTorusPrimHolonomy x ∩ Metric.closedBall 0 R).Finite := by
  induction x using QuotientGroup.induction_on with
  | H g => exact finite_planarLatticePrim_inter_closedBall (planarBasisDet_sl2ColVec_ne_zero g) R

/-- For every `x : UnitAreaTorusStratum`, `unitTorusAllHolonomy x` is nonempty. -/
theorem unitTorusAllHolonomy_nonempty (x : UnitAreaTorusStratum) :
    (unitTorusAllHolonomy x).Nonempty := by
  induction x using QuotientGroup.induction_on with
  | H g => exact ⟨sl2ColVec₀ g, fst_mem_planarLatticeAll (planarBasisDet_sl2ColVec_ne_zero g)⟩

/-- `Dynamics.UnitAreaTorusStratum` is nontrivial, witnessed by the square torus `1` and the
stretched rectangular torus `diag(2, 1/2)`. -/
scoped instance instNontrivialUnitAreaTorusStratum : Nontrivial UnitAreaTorusStratum := by
  let g₂ : SL(2, ℝ) :=
    ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (2 : ℝ) else 0) else (if j = 0 then 0 else (2 : ℝ)⁻¹),
     by rw [Matrix.det_fin_two]; norm_num⟩
  refine ⟨⟨QuotientGroup.mk 1, QuotientGroup.mk g₂, fun heq ↦ ?_⟩⟩
  have hmem : g₂ ∈ TauCeti.Lie.integralSL2Subgroup := by
    simpa using QuotientGroup.eq.mp heq
  obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp hmem
  have h11 : ((γ.val 1 1 : ℤ) : ℝ) = (2 : ℝ)⁻¹ := by
    simpa [g₂] using congrArg (fun M : SL(2, ℝ) ↦ M.val 1 1) hγ
  have h2 : (2 : ℤ) * γ.val 1 1 = 1 := by
    apply Int.cast_injective (α := ℝ); push_cast; rw [h11]; norm_num
  omega

end StratumAndHolonomy

end Dynamics
