module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HomogeneousOrbit
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Unimodular Lattices, Mahler Compactness, Borel Non-Lattices, and Stationary Equidistribution

Under standard Lean axioms, foundational infrastructure for homogeneous dynamics on unimodular
lattice spaces and
$\mathrm{SL}(2, \mathbb{R})$ quotients: unimodular lattices and the Euclidean Minkowski systole,
Mahler's compactness criterion, diagonal cusp escape and non-cocompactness of
$\mathrm{SL}(n, \mathbb{Z})$, uniqueness of invariant quotient probability measures,
non-unimodularity of the planar Borel subgroup `Dynamics.upperParabolicSubgroup` and non-periodicity
of cocompact horocycle flows, and stationary measures with circle time-average equidistribution.

## Main declarations

- `Dynamics.specialLinearIntSubgroup`, `Dynamics.discreteTopology_specialLinearIntSubgroup`,
  `Dynamics.isClosed_specialLinearIntSubgroup`, `Dynamics.instT2SpaceQuotientSpecialLinearInt`,
  `Dynamics.unimodularLatticeOfMatrix`, `Dynamics.unimodularLatticeOfCoset`,
  `Dynamics.unimodularLatticeOfCoset_injective`.
- `Dynamics.minkowskiSystole`, `Dynamics.cosetMinkowskiSystole`,
  `Dynamics.cosetMinkowskiSystole_pos`, `Dynamics.exists_norm_eq_cosetMinkowskiSystole`,
  `Dynamics.cosetMinkowskiSystole_le_sqrt`, `Dynamics.continuous_cosetMinkowskiSystole`,
  `Dynamics.exists_pos_le_cosetMinkowskiSystole_of_isCompact`,
  `Dynamics.isCompact_setOf_le_cosetMinkowskiSystole`,
  `Dynamics.isCompact_closure_iff_exists_pos_le_cosetMinkowskiSystole`.
- `Dynamics.diagonalEscapeFlow`, `Dynamics.cosetMinkowskiSystole_diagonalEscapeFlow_le`,
  `Dynamics.tendsto_cocompact_diagonalEscapeFlow`,
  `Dynamics.not_compactSpace_quotient_specialLinearIntSubgroup`,
  `Dynamics.not_isCocompactLattice_specialLinearIntSubgroup`.
- `Dynamics.eq_of_smulInvariant_probabilityMeasure_quotient`, `Dynamics.sl2UpperHorocycleSubgroup`,
  `Dynamics.modularCharacter_upperParabolicSubgroup_sl2Geodesic`,
  `Dynamics.not_isMeasureLattice_upperParabolicSubgroup`,
  `Dynamics.not_periodic_sl2UpperHorocycle_of_isCocompactLattice`,
  `Dynamics.sl2UpperHorocycle_one_smul_one_eq_one`,
  `Dynamics.exists_pos_period_of_isMeasureLattice_sl2UpperHorocycle`,
  `Dynamics.exists_pos_period_of_isCocompactLattice_sl2UpperHorocycle`.
- `Dynamics.IsStationaryMeasure`, `Dynamics.IsStationaryErgodicMeasure`, `Dynamics.signPairMeasure`,
  `Dynamics.isStationaryErgodicMeasure_negOne_signPairMeasure`,
  `Dynamics.not_isStationaryMeasure_dirac_imag`,
  `Dynamics.not_isStationaryErgodicMeasure_negOne_plusZero`,
  `Dynamics.tendsto_timeAverage_intMulSubgroup`.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Module Set Topology
open scoped ENNReal MatrixGroups NNReal Pointwise

namespace Dynamics

/-! ### 1. Arithmetic subgroup $\mathrm{SL}(n, \mathbb{Z})$ and unimodular lattices -/

section UnimodularLattices

/-- Canonical Borel measurable space on $\mathrm{SL}(n, \mathbb{R})$ induced from matrices. -/
instance instMeasurableSpaceSpecialLinearGroup (n : ℕ) : MeasurableSpace SL(n, ℝ) :=
  inferInstanceAs (MeasurableSpace {A : Matrix (Fin n) (Fin n) ℝ // A.det = 1})

/-- The matrix-induced measurable space on $\mathrm{SL}(n, \mathbb{R})$ is Borel. -/
instance instBorelSpaceSpecialLinearGroup (n : ℕ) : BorelSpace SL(n, ℝ) :=
  inferInstanceAs (BorelSpace {A : Matrix (Fin n) (Fin n) ℝ // A.det = 1})

/-- The arithmetic subgroup $\mathrm{SL}(n, \mathbb{Z}) \le \mathrm{SL}(n, \mathbb{R})$. -/
def specialLinearIntSubgroup (n : ℕ) : Subgroup SL(n, ℝ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range

theorem specialLinearIntSubgroup_def (n : ℕ) :
    specialLinearIntSubgroup n = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range := by rfl

@[simp, grind =] theorem mem_specialLinearIntSubgroup_iff {n : ℕ} (g : SL(n, ℝ)) :
    g ∈ specialLinearIntSubgroup n ↔
      ∃ γ : SL(n, ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = g := Iff.rfl

/-- The arithmetic subgroup $\mathrm{SL}(n, \mathbb{Z}) \le \mathrm{SL}(n, \mathbb{R})$ carries the
discrete subspace topology. -/
theorem discreteTopology_specialLinearIntSubgroup (n : ℕ) :
    DiscreteTopology (specialLinearIntSubgroup n) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun γ₀ ↦ ?_
  let U : Set SL(n, ℝ) := ⋂ i : Fin n, ⋂ j : Fin n,
    (fun g : SL(n, ℝ) ↦ |g.val i j - γ₀.val.val i j|) ⁻¹' Iio (1 : ℝ)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_Iio.preimage (((continuous_apply_apply i j).comp
      (continuous_subtypeVal : Continuous (fun g : SL(n, ℝ) ↦ g.val))).sub continuous_const).abs
  rw [show ({γ₀} : Set (specialLinearIntSubgroup n)) = Subtype.val ⁻¹' U by
    ext γ; simp only [U, mem_preimage, mem_iInter, mem_Iio, mem_singleton_iff]
    refine ⟨fun h ↦ by subst h; simp, fun h ↦ Subtype.ext (Subtype.ext ?_)⟩
    obtain ⟨m, hm⟩ := (mem_specialLinearIntSubgroup_iff _).mp γ.property
    obtain ⟨m₀, hm₀⟩ := (mem_specialLinearIntSubgroup_iff _).mp γ₀.property
    ext i j; have hij := h i j; rw [← hm, ← hm₀] at hij ⊢
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      Int.coe_castRingHom] at hij ⊢
    have hint : |m.val i j - m₀.val i j| < 1 := Int.cast_lt.mp (by
      simpa [Int.cast_abs, Int.cast_sub] using hij :
        ((|m.val i j - m₀.val i j| : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
    rw [abs_lt] at hint; exact congrArg (Int.cast : ℤ → ℝ) (by omega)]
  exact hU_open.preimage continuous_subtypeVal

/-- The arithmetic subgroup $\mathrm{SL}(n, \mathbb{Z})$ is closed in
$\mathrm{SL}(n, \mathbb{R})$. -/
theorem isClosed_specialLinearIntSubgroup (n : ℕ) :
    IsClosed (specialLinearIntSubgroup n : Set SL(n, ℝ)) :=
  have _ := discreteTopology_specialLinearIntSubgroup n
  Subgroup.isClosed_of_discreteTopology

/-- The homogeneous space $\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ is Hausdorff. -/
instance instT2SpaceQuotientSpecialLinearInt (n : ℕ) :
    T2Space (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :=
  have _ := isClosed_specialLinearIntSubgroup n
  QuotientGroup.instT2Space

/-- The unimodular Euclidean lattice $g \mathbb{Z}^n \le \mathbb{R}^n$ associated to
$g \in \mathrm{SL}(n, \mathbb{R})$, equipped with the Euclidean $L^2$ norm. -/
noncomputable def unimodularLatticeOfMatrix {n : ℕ} (g : SL(n, ℝ)) :
    AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := range (fun z : Fin n → ℤ ↦ WithLp.toLp 2 (g.val.mulVec (fun i ↦ (z i : ℝ))))
  add_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, by ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by ext i; simp [Matrix.mulVec]⟩
  neg_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨-z, by ext i; simp [Matrix.mulVec, dotProduct]⟩

theorem unimodularLatticeOfMatrix_def {n : ℕ} (g : SL(n, ℝ)) :
    (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin n))) =
      range (fun z : Fin n → ℤ ↦ WithLp.toLp 2 (g.val.mulVec (fun i ↦ (z i : ℝ)))) := by rfl

@[simp, grind =] theorem mem_unimodularLatticeOfMatrix_iff {n : ℕ} {g : SL(n, ℝ)}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ unimodularLatticeOfMatrix g ↔
      ∃ z : Fin n → ℤ, WithLp.toLp 2 (g.val.mulVec (fun i ↦ (z i : ℝ))) = v := Iff.rfl

/-- Right multiplication by any integral unimodular matrix $\gamma \in \mathrm{SL}(n, \mathbb{Z})$
preserves the lattice $g \mathbb{Z}^n \le \mathbb{R}^n$. -/
theorem unimodularLatticeOfMatrix_mul_int {n : ℕ} (g : SL(n, ℝ)) (γ : SL(n, ℤ)) :
    unimodularLatticeOfMatrix (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) =
      unimodularLatticeOfMatrix g := by
  have hsub (h : SL(n, ℝ)) (δ : SL(n, ℤ)) :
      unimodularLatticeOfMatrix (h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) ≤
        unimodularLatticeOfMatrix h := by
    rintro _ ⟨z, rfl⟩; refine ⟨δ.val.mulVec z, congrArg (WithLp.toLp 2) ?_⟩
    change h.val.mulVec _ = (h.val * (Int.castRingHom ℝ).mapMatrix δ.val).mulVec _
    rw [← Matrix.mulVec_mulVec]; congr 1; ext i; simp [Matrix.mulVec, dotProduct]
  refine le_antisymm (hsub g γ) ((le_of_eq (congrArg unimodularLatticeOfMatrix ?_).symm).trans
    (hsub _ γ⁻¹))
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The unimodular Euclidean lattice $g \mathbb{Z}^n \le \mathbb{R}^n$ attached to a coset
$g \mathrm{SL}(n, \mathbb{Z}) \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$. -/
noncomputable def unimodularLatticeOfCoset {n : ℕ}
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
  Quotient.liftOn' x unimodularLatticeOfMatrix fun a b hab ↦ by
    obtain ⟨γ, hγ⟩ := (mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp hab)
    rw [show b = a * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ by
      rw [hγ, mul_inv_cancel_left], unimodularLatticeOfMatrix_mul_int]

@[simp, grind =] theorem unimodularLatticeOfCoset_mk {n : ℕ} (g : SL(n, ℝ)) :
    unimodularLatticeOfCoset (QuotientGroup.mk g) = unimodularLatticeOfMatrix g := by
  rw [unimodularLatticeOfCoset]; rfl

/-- Two cosets in $\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ generating the same
unimodular lattice in $\mathbb{R}^n$ coincide. -/
theorem unimodularLatticeOfCoset_injective {n : ℕ} :
    Function.Injective (unimodularLatticeOfCoset (n := n)) := fun x₁ x₂ ↦
  Quotient.inductionOn₂ x₁ x₂ fun g₁ g₂ hlat ↦ by
    rw [QuotientGroup.eq]; change g₁⁻¹ * g₂ ∈ specialLinearIntSubgroup n
    let M : Matrix (Fin n) (Fin n) ℝ := (g₁⁻¹ * g₂).val
    have hentry : ∀ j : Fin n, ∃ z : Fin n → ℤ, ∀ i : Fin n, (z i : ℝ) = M i j := fun j ↦ by
      let ej : Fin n → ℤ := Pi.single j 1
      obtain ⟨z, hz⟩ := mem_unimodularLatticeOfMatrix_iff.mp
        (show WithLp.toLp 2 (g₂.val.mulVec (fun k ↦ (ej k : ℝ))) ∈ unimodularLatticeOfMatrix g₁ by
          rw [show unimodularLatticeOfMatrix g₁ = unimodularLatticeOfMatrix g₂ from hlat]
          exact ⟨ej, rfl⟩)
      refine ⟨z, fun i ↦ ?_⟩
      have hz' := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ g₁⁻¹.val.mulVec v.ofLp) hz
      have hmul1 : g₁⁻¹.val * g₁.val = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      simp only [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec] at hz'
      rw [congr_fun hz' i,
        show (g₁⁻¹.val * g₂.val) = M from (Matrix.SpecialLinearGroup.coe_mul _ _).symm]
      simp [M, ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    classical
    let A : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ Classical.choose (hentry j) i
    have hAdet : A.det = 1 := Int.cast_injective (α := ℝ) <| by
      have hmap : (A.det : ℝ) = ((Int.castRingHom ℝ).mapMatrix A).det :=
        RingHom.map_det (Int.castRingHom ℝ) A
      rw [hmap, show (Int.castRingHom ℝ).mapMatrix A = M from
          Matrix.ext fun i j ↦ Classical.choose_spec (hentry j) i]; simpa [M] using
              (g₁⁻¹ * g₂).property
    exact ⟨⟨A, hAdet⟩, Subtype.ext (Matrix.ext fun i j ↦ Classical.choose_spec (hentry j) i)⟩

end UnimodularLattices

/-! ### 2. Minkowski systole, continuity, and Mahler's compactness criterion -/

section MinkowskiSystoleAndMahler

/-- The Euclidean $L^2$ Minkowski systole $\mathrm{sys}(\Lambda) = \inf_{v \in \Lambda \setminus
\{0\}} \|v\|_2$ of a subset $\Lambda \subseteq \mathbb{R}^n$. -/
noncomputable def minkowskiSystole {n : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (norm '' {v : EuclideanSpace ℝ (Fin n) | v ∈ Λ ∧ v ≠ 0})

theorem minkowskiSystole_def {n : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiSystole Λ = sInf (norm '' {v : EuclideanSpace ℝ (Fin n) | v ∈ Λ ∧ v ≠ 0}) := by rfl

@[simp] theorem minkowskiSystole_empty (n : ℕ) :
    minkowskiSystole (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [minkowskiSystole_def]

@[simp] theorem minkowskiSystole_singleton_zero (n : ℕ) :
    minkowskiSystole ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [minkowskiSystole_def]

/-- The Minkowski systole of any subset of $\mathbb{R}^n$ is nonnegative. -/
theorem minkowskiSystole_nonneg {n : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ minkowskiSystole Λ := Real.sInf_nonneg <| by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg v

/-- Every nonzero vector $v \in \Lambda$ bounds `minkowskiSystole Λ` from above. -/
theorem minkowskiSystole_le_norm {n : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Λ) (hv0 : v ≠ 0) : minkowskiSystole Λ ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨v, ⟨hv, hv0⟩, rfl⟩

/-- The Minkowski systole $\mathrm{sys}(g \mathbb{Z}^n)$ on
$\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$. -/
noncomputable def cosetMinkowskiSystole {n : ℕ}
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) : ℝ :=
  minkowskiSystole (unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin n)))

theorem cosetMinkowskiSystole_def {n : ℕ} (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :
    cosetMinkowskiSystole x =
      minkowskiSystole (unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin n))) := by rfl

@[simp, grind =] theorem cosetMinkowskiSystole_mk {n : ℕ} (g : SL(n, ℝ)) :
    cosetMinkowskiSystole (QuotientGroup.mk g) =
      minkowskiSystole (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [cosetMinkowskiSystole, unimodularLatticeOfCoset_mk]

private lemma sl_coe_mul_inv {n : ℕ} (g : SL(n, ℝ)) : g.val * g⁻¹.val = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl_coe_inv_mul {n : ℕ} (g : SL(n, ℝ)) : g⁻¹.val * g.val = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private noncomputable def slLinearEquiv {n : ℕ} (g : SL(n, ℝ)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (g.val.mulVec v.ofLp)
      invFun := fun v ↦ WithLp.toLp 2 (g⁻¹.val.mulVec v.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun _ ↦ by
        ext i; simp only [Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec]
      right_inv := fun _ ↦ by
        ext i; simp only [Matrix.mulVec_mulVec, sl_coe_mul_inv, Matrix.one_mulVec] }

private noncomputable def unimodularLatticeBasis {n : ℕ} (g : SL(n, ℝ)) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (slLinearEquiv g).toLinearEquiv

private lemma unimodularLatticeBasis_apply_ofLp {n : ℕ} (g : SL(n, ℝ)) (k i : Fin n) :
    (unimodularLatticeBasis g k).ofLp i = g.val i k := by
  simp only [unimodularLatticeBasis, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change (g.val.mulVec (Pi.single k 1)) i =
      g.val i k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma mem_unimodularLatticeOfMatrix_iff_mem_span {n : ℕ} {g : SL(n, ℝ)}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ unimodularLatticeOfMatrix g ↔ v ∈ Submodule.span ℤ (range (unimodularLatticeBasis g)) := by
  rw [mem_unimodularLatticeOfMatrix_iff, Basis.mem_span_iff_repr_mem]
  constructor
  · rintro ⟨z, rfl⟩ i; refine ⟨z i, ?_⟩
    change (z i : ℝ) = (g⁻¹.val.mulVec (g.val.mulVec fun k ↦ (z k : ℝ))) i
    rw [Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec]
  · intro h; choose z hz using h; refine ⟨z, ?_⟩
    rw [← (unimodularLatticeBasis g).sum_repr v]; ext r
    simp only [← hz, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, unimodularLatticeBasis_apply_ofLp, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma unimodularLatticeSpan_covolume {n : ℕ} (g : SL(n, ℝ)) :
    ZLattice.covolume (Submodule.span ℤ (range (unimodularLatticeBasis g))) volume = 1 := by
  let L₀ := Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
  have hcomap : Submodule.span ℤ (range (unimodularLatticeBasis g)) =
      ZLattice.comap ℝ L₀ (slLinearEquiv g).symm.toLinearMap := by
    ext v; simp only [L₀, ZLattice.mem_comap, Basis.mem_span_iff_repr_mem, unimodularLatticeBasis,
      Basis.map_repr, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv]; rfl
  rw [hcomap, ZLattice.covolume_comap_continuousLinearEquiv L₀ (slLinearEquiv g).symm volume]
  have hdet : |(slLinearEquiv g).symm.toLinearMap.det| = 1 := by
    have heq : (slLinearEquiv g).symm.toLinearMap.det = g⁻¹.val.det := by
      rw [← Matrix.det_mulVecLin g⁻¹.val, ← LinearMap.det_conj g⁻¹.val.mulVecLin
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm]; congr 1
    rw [heq, g⁻¹.property, abs_one]
  let hstd := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [hdet, inv_one, one_mul, ZLattice.covolume_eq_measure_fundamentalDomain L₀ volume
    (ZSpan.isAddFundamentalDomain hstd volume), measureReal_def,
    show ZSpan.fundamentalDomain hstd =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.pi Set.univ (fun _ ↦ Ico (0 : ℝ) 1) by
      ext v; simp [ZSpan.mem_fundamentalDomain, hstd],
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

private lemma norm_le_sqrt_of_mem_euclideanUnitCube {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ ConvexBody.euclideanUnitCube n) : ‖u‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt <| Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ by
    have hi : |u.ofLp i| ≤ 1 := (ConvexBody.mem_euclideanUnitCube.mp hu) i
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u.ofLp i)]).trans_eq (by simp)

private lemma norm_le_sum_abs_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v.ofLp i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 = ∑ i : Fin n, |v.ofLp i| * |v.ofLp i| := by
        simp [Real.norm_eq_abs, sq]
    _ ≤ ∑ i : Fin n, |v.ofLp i| * (∑ j : Fin n, |v.ofLp j|) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j ↦ |v.ofLp j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin n, |v.ofLp i|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma norm_mulVec_sub_self_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A.mulVec w.ofLp) - w‖ ≤
      (∑ i : Fin n, ∑ j : Fin n, |A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j|) * ‖w‖ := by
  refine (norm_le_sum_abs_ofLp _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply,
    show A.mulVec w.ofLp i - w.ofLp i =
      ∑ j : Fin n, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * w.ofLp j by
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)).trans (by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (abs_nonneg _))

private lemma sl_mulVec_int_ne_zero {n : ℕ} (g : SL(n, ℝ)) {z : Fin n → ℤ} (hz : z ≠ 0) :
    WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z k : ℝ))) ≠ 0 := fun h0 ↦ by
  have hinv := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ g⁻¹.val.mulVec u.ofLp) h0
  simp only [Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec, WithLp.ofLp_zero,
    Matrix.mulVec_zero] at hinv
  exact hz (funext fun k ↦ Int.cast_injective (α := ℝ) (by simpa using congr_fun hinv k))

/-- Every unimodular lattice coset $x \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$
($n \ge 1$) has a nonzero lattice vector attaining its Euclidean Minkowski systole. -/
theorem exists_norm_eq_cosetMinkowskiSystole {n : ℕ} [NeZero n]
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :
    ∃ v ∈ unimodularLatticeOfCoset x, v ≠ 0 ∧ ‖v‖ = cosetMinkowskiSystole x := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [unimodularLatticeOfCoset_mk, cosetMinkowskiSystole_mk]
  let L := Submodule.span ℤ (range (unimodularLatticeBasis g))
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let v₁ : EuclideanSpace ℝ (Fin n) := unimodularLatticeBasis g i₀
  have hv₁_mem : v₁ ∈ unimodularLatticeOfMatrix g :=
    mem_unimodularLatticeOfMatrix_iff_mem_span.mpr (Submodule.subset_span (mem_range_self i₀))
  have hv₁_ne : v₁ ≠ 0 := (unimodularLatticeBasis g).ne_zero i₀
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 ‖v₁‖ ∩ ((unimodularLatticeOfMatrix g : Set _) \ {0})
  have hS_fin : S.Finite := by
    rw [show S = Metric.closedBall 0 ‖v₁‖ ∩ ((L : Set _) \ {0}) by
      simp only [S, Set.ext fun _ ↦ mem_unimodularLatticeOfMatrix_iff_mem_span]; rfl]
    exact (Metric.finite_isBounded_inter_isClosed
      (isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L)))
      Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
      ).subset (inter_subset_inter_right _ sdiff_subset)
  have hv₁_ball : v₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖v₁‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_fin.toFinset.exists_min_image norm
    ⟨v₁, hS_fin.mem_toFinset.mpr ⟨hv₁_ball, hv₁_mem, hv₁_ne⟩⟩
  obtain ⟨_, hv₀_mem, hv₀_ne⟩ := hS_fin.mem_toFinset.mp hv₀S
  refine ⟨v₀, hv₀_mem, hv₀_ne, le_antisymm ?_ (minkowskiSystole_le_norm hv₀_mem hv₀_ne)⟩
  rw [minkowskiSystole_def]
  refine le_csInf ⟨‖v₀‖, v₀, ⟨hv₀_mem, hv₀_ne⟩, rfl⟩ fun _ ⟨w, ⟨hw_mem, hw_ne⟩, hw_eq⟩ ↦ ?_
  rw [← hw_eq]; by_cases hw : ‖w‖ ≤ ‖v₁‖
  · exact hv₀_min w (hS_fin.mem_toFinset.mpr
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw, hw_mem, hw_ne⟩)
  · exact (hv₀_min v₁ (hS_fin.mem_toFinset.mpr ⟨hv₁_ball, hv₁_mem, hv₁_ne⟩)).trans (le_of_not_ge hw)

/-- Every unimodular lattice coset $x \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$
($n \ge 1$) has strictly positive Minkowski systole. -/
theorem cosetMinkowskiSystole_pos {n : ℕ} [NeZero n]
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) : 0 < cosetMinkowskiSystole x := by
  obtain ⟨v, _, hv0, hv_eq⟩ := exists_norm_eq_cosetMinkowskiSystole x
  exact hv_eq ▸ norm_pos_iff.mpr hv0

/-- **Minkowski's systole upper bound.** For $n \ge 1$ and every unimodular lattice coset
$x \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$, one has
$\mathrm{sys}(x) \le \sqrt{n}$. -/
theorem cosetMinkowskiSystole_le_sqrt {n : ℕ} [NeZero n]
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) : cosetMinkowskiSystole x ≤ Real.sqrt n := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [cosetMinkowskiSystole_mk]
  let L := Submodule.span ℤ (range (unimodularLatticeBasis g))
  let K := ConvexBody.euclideanUnitCube n
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := hdim.symm ▸ Nat.pos_of_ne_zero (NeZero.ne n)
  have hmink := ZLattice.successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := K) (fun _ hv ↦ ConvexBody.neg_mem_euclideanUnitCube hv) hE
  rw [ConvexBody.volume_real_euclideanUnitCube, unimodularLatticeSpan_covolume g, mul_one,
    show (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) = (2 : ℝ) ^ n by rw [hdim],
    congrArg (ZLattice.successiveMin L K ⟨0, hE⟩ ^ ·) hdim] at hmink
  have hlam_le : ZLattice.successiveMin L K ⟨0, hE⟩ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow : ZLattice.successiveMin L K ⟨0, hE⟩ ^ n ≤ 1 := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    linarith [one_lt_pow₀ hgt (NeZero.ne n)]
  obtain ⟨v, hvL, hv0, hvK⟩ := (ZLattice.successiveMin_zero_le_iff L
    (ConvexBody.zero_mem_interior_euclideanUnitCube n) hE zero_le_one).mp hlam_le
  rw [one_smul] at hvK
  exact (minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff_mem_span.mpr hvL) hv0).trans
    (norm_le_sqrt_of_mem_euclideanUnitCube hvK)

private lemma cosetMinkowskiSystole_zero_eq_zero (x : SL(0, ℝ) ⧸ specialLinearIntSubgroup 0) :
    cosetMinkowskiSystole x = 0 := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [cosetMinkowskiSystole_mk, minkowskiSystole_def,
    show {v : EuclideanSpace ℝ (Fin 0) | v ∈ (unimodularLatticeOfMatrix g : Set _) ∧ v ≠ 0} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun v hv ↦ hv.2 (Subsingleton.elim v 0)]; simp

/-- The Minkowski systole is continuous on
$\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$. -/
theorem continuous_cosetMinkowskiSystole (n : ℕ) :
    Continuous (cosetMinkowskiSystole (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuous_const.congr fun x ↦ (cosetMinkowskiSystole_zero_eq_zero x).symm
  have _ : NeZero n := ⟨hn.ne'⟩
  rw [(QuotientGroup.isQuotientMap_mk (specialLinearIntSubgroup n)).continuous_iff,
    continuous_iff_continuousAt]
  intro g₀
  obtain ⟨v₀, hv₀_mem, hv₀_ne, hv₀_norm⟩ :=
    exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g₀)
  obtain ⟨z₀, rfl⟩ := mem_unimodularLatticeOfMatrix_iff.mp hv₀_mem
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by subst h0; apply hv₀_ne; ext i; simp [Matrix.mulVec]
  let err : SL(n, ℝ) → ℝ := fun g ↦
    ∑ i : Fin n, ∑ j : Fin n, |((g₀ * g⁻¹).val i j) - (1 : Matrix (Fin n) (Fin n) ℝ) i j|
  have hval_cont : Continuous (fun g : SL(n, ℝ) ↦ g.val) := continuous_subtypeVal
  have herr_cont : Continuous err := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      have h1 : Continuous (fun g : SL(n, ℝ) ↦ (g₀ * g⁻¹).val i j) :=
        (continuous_apply_apply i j).comp (hval_cont.comp ((continuous_const_mul g₀).comp
          continuous_inv))
      (h1.sub continuous_const).abs
  have herr_zero : err g₀ = 0 := by
    simp only [err, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, sub_self, abs_zero,
      Finset.sum_const_zero]
  have hlower : ∀ g : SL(n, ℝ),
      cosetMinkowskiSystole (QuotientGroup.mk g₀) / (1 + err g) ≤
        cosetMinkowskiSystole (QuotientGroup.mk g) := fun g ↦ by
    obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ := exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g)
    obtain ⟨z, rfl⟩ := mem_unimodularLatticeOfMatrix_iff.mp hw_mem
    have hz_ne : z ≠ 0 := fun h0 ↦ by subst h0; apply hw_ne; ext i; simp [Matrix.mulVec]
    let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g₀.val.mulVec (fun k ↦ (z k : ℝ)))
    have hsub := norm_mulVec_sub_self_le (g₀ * g⁻¹).val
      (WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z k : ℝ))))
    rw [show WithLp.toLp 2 ((g₀ * g⁻¹).val.mulVec
        (WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z k : ℝ)))).ofLp) = w₀ by
      ext i; simp [w₀, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]] at hsub
    have htri := norm_sub_norm_le w₀ (WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z k : ℝ))))
    have hsys0 : cosetMinkowskiSystole (QuotientGroup.mk g₀) ≤ ‖w₀‖ :=
      minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨z, rfl⟩)
        (sl_mulVec_int_ne_zero g₀ hz_ne)
    have herr_nn : 0 ≤ err g :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [div_le_iff₀ (by linarith), ← hw_norm]; linarith
  have hlow_lim : Tendsto (fun g : SL(n, ℝ) ↦
      cosetMinkowskiSystole (QuotientGroup.mk g₀) / (1 + err g)) (𝓝 g₀)
      (𝓝 (cosetMinkowskiSystole (QuotientGroup.mk g₀))) := by
    have hdiv := (tendsto_const_nhds (x := cosetMinkowskiSystole (QuotientGroup.mk g₀))).div
      (tendsto_const_nhds.add (herr_zero ▸ herr_cont.tendsto g₀)) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [add_zero, div_one] using hdiv.congr fun g ↦ Pi.div_apply _ _ g
  have hup_lim : Tendsto (fun g : SL(n, ℝ) ↦
      ‖WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z₀ k : ℝ)))‖) (𝓝 g₀)
      (𝓝 (cosetMinkowskiSystole (QuotientGroup.mk g₀))) := by
    have hcont : Continuous
        (fun g : SL(n, ℝ) ↦ ‖WithLp.toLp 2 (g.val.mulVec (fun k ↦ (z₀ k : ℝ)))‖) :=
      Continuous.norm <|
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
          have hij : Continuous (fun g : SL(n, ℝ) ↦ g.val i j) :=
            (continuous_apply_apply i j).comp hval_cont
          hij.mul continuous_const)
    simpa [hv₀_norm] using hcont.tendsto g₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim hlower fun g ↦
    minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₀, rfl⟩)
      (sl_mulVec_int_ne_zero g hz₀_ne)

/-- On every compact subset $K \subseteq \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$
($n \ge 1$), the Minkowski systole is bounded uniformly away from zero. -/
theorem exists_pos_le_cosetMinkowskiSystole_of_isCompact {n : ℕ} [NeZero n]
    {K : Set (SL(n, ℝ) ⧸ specialLinearIntSubgroup n)} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, ε ≤ cosetMinkowskiSystole x := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  obtain ⟨x₀, _, hx₀min⟩ := hK.exists_isMinOn hKne (continuous_cosetMinkowskiSystole n).continuousOn
  exact ⟨cosetMinkowskiSystole x₀, cosetMinkowskiSystole_pos x₀, fun x hx ↦ hx₀min hx⟩

/-- **Mahler's compactness theorem (thick-part compactness).** For every $n \in \mathbb{N}$ and
every $\varepsilon > 0$, the thick locus
$\{x \in \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z}) \mid \mathrm{sys}(x) \ge
\varepsilon\}$ is compact. -/
theorem isCompact_setOf_le_cosetMinkowskiSystole {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n | ε ≤ cosetMinkowskiSystole x} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {x : SL(0, ℝ) ⧸ specialLinearIntSubgroup 0 | ε ≤ cosetMinkowskiSystole x} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ by linarith [cosetMinkowskiSystole_zero_eq_zero x,
        hx.out]]; exact isCompact_empty
  have _ : NeZero n := ⟨hn.ne'⟩
  let M : ℝ := max 1 (((n : ℝ) + 1) / 2) * (Real.sqrt n / ε) ^ (n - 1)
  let B : Set SL(n, ℝ) := {h : SL(n, ℝ) | ∀ i j : Fin n, |h.val i j| ≤ M}
  have hB_compact : IsCompact B := by
    let box : Set (Matrix (Fin n) (Fin n) ℝ) := Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Icc (-M) M
    rw [show B = (Subtype.val : SL(n, ℝ) → Matrix (Fin n) (Fin n) ℝ) ⁻¹' box by
      ext h; exact ⟨fun hh i _ j _ ↦ abs_le.mp (hh i j),
        fun hh i j ↦ abs_le.mpr (hh i trivial j trivial)⟩]
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine (hB_compact.image continuous_quotient_mk').of_isClosed_subset
    (isClosed_le continuous_const (continuous_cosetMinkowskiSystole n)) fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with | H g =>
  let L := Submodule.span ℤ (range (unimodularLatticeBasis g))
  let K := ConvexBody.euclideanUnitCube n
  have hK0 := ConvexBody.zero_mem_interior_euclideanUnitCube n
  have hKsymm : ∀ v ∈ K, -v ∈ K := fun _ hv ↦ ConvexBody.neg_mem_euclideanUnitCube hv
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := hdim.symm ▸ hn
  have hlam0_pos : 0 < ZLattice.successiveMin L K ⟨0, hE⟩ :=
    ZLattice.successiveMin_pos L hK0 ⟨0, hE⟩
  obtain ⟨v₀, hv₀L, hv₀_ne, hv₀K⟩ := (ZLattice.successiveMin_zero_le_iff L hK0 hE hlam0_pos.le).mp
    le_rfl
  obtain ⟨u₀, hu₀K, hu₀eq⟩ := Set.mem_smul_set.mp hv₀K
  have hlam0_ge : ε / Real.sqrt n ≤ ZLattice.successiveMin L K ⟨0, hE⟩ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
    have hv₀_norm : ‖v₀‖ ≤ Real.sqrt n * ZLattice.successiveMin L K ⟨0, hE⟩ := by
      rw [← hu₀eq, norm_smul, Real.norm_of_nonneg hlam0_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_sqrt_of_mem_euclideanUnitCube hu₀K) hlam0_pos.le
    linarith [hx.out.trans
      (minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff_mem_span.mpr hv₀L) hv₀_ne)]
  have hprod_le : ∏ i, ZLattice.successiveMin L K i ≤ 1 := by
    have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume
      (K := K) hKsymm
    rw [ConvexBody.volume_real_euclideanUnitCube,
      show (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) = (2 : ℝ) ^ n by rw [hdim],
      unimodularLatticeSpan_covolume g, mul_one] at hmink
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hlam_le : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      ZLattice.successiveMin L K i ≤ (Real.sqrt n / ε) ^ (n - 1) := fun i ↦ by
    have hprod_ge : ZLattice.successiveMin L K i * (ε / Real.sqrt n) ^ (n - 1) ≤
        ∏ j, ZLattice.successiveMin L K j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine mul_le_mul_of_nonneg_left ?_ (ZLattice.successiveMin_nonneg L K i)
      calc (ε / Real.sqrt n) ^ (n - 1) = ∏ _j ∈ Finset.univ.erase i, (ε / Real.sqrt n) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, hdim]
        _ ≤ ∏ j ∈ Finset.univ.erase i, ZLattice.successiveMin L K j := by
            gcongr with j _
            exact hlam0_ge.trans
              (ZLattice.monotone_successiveMin L hK0 (Fin.mk_le_mk.2 j.val.zero_le))
    exact ((le_div_iff₀ (by positivity : 0 < (ε / Real.sqrt n) ^ (n - 1))).mpr
      (hprod_ge.trans hprod_le)).trans_eq (by rw [one_div, ← inv_pow, inv_div])
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin L hK0 hKsymm
  let b' : Basis (Fin n) ℤ L := b.reindex (finCongr hdim)
  have hb'_bound : ∀ j i : Fin n, |(b' j : EuclideanSpace ℝ (Fin n)).ofLp i| ≤ M := fun j i ↦ by
    let idx := (finCongr hdim).symm j
    obtain ⟨u, huK, hueq⟩ := Set.mem_smul_set.mp (hb idx)
    have hfac_nn : 0 ≤ max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L K idx :=
      mul_nonneg (le_max_of_le_left zero_le_one) (ZLattice.successiveMin_nonneg L K idx)
    rw [show (b' j : EuclideanSpace ℝ (Fin n)) =
        (max 1 ((((idx : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L K idx) • u by
      simpa [b', idx, Basis.reindex_apply] using hueq.symm,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hfac_nn]
    have hidx_le : ((idx : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by have := idx.isLt; omega : (idx : ℕ) ≤ n)
    refine (mul_le_mul_of_nonneg_left ((ConvexBody.mem_euclideanUnitCube.mp huK) i)
      hfac_nn).trans ?_
    rw [mul_one]
    exact mul_le_mul (max_le_max_left 1 (by linarith)) (hlam_le idx)
      (ZLattice.successiveMin_nonneg L K idx) (le_max_of_le_left zero_le_one)
  let eL : Basis (Fin n) ℤ L :=
    Basis.span ((unimodularLatticeBasis g).linearIndependent.restrict_scalars' ℤ)
  let Γmat : Matrix (Fin n) (Fin n) ℤ := eL.toMatrix b'
  have hΓdet : Γmat.det = 1 ∨ Γmat.det = -1 := Int.isUnit_iff.mp <|
    isUnit_iff_exists_inv.mpr ⟨(b'.toMatrix eL).det, by
      rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip eL b', Matrix.det_one]⟩
  let sgn : Fin n → ℤ := fun j ↦ if j.val = 0 ∧ Γmat.det = -1 then -1 else 1
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal sgn
  have hDdet : D.det = if Γmat.det = -1 then -1 else 1 := by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (congrArg Fin.val h0))
        simp [sgn, hne], mul_one]; simp [sgn, i₀]
  let γ : SL(n, ℤ) := ⟨Γmat * D, by
    rw [Matrix.det_mul, hDdet]; rcases hΓdet with h | h <;> simp [h]⟩
  refine ⟨g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ, fun i j ↦ ?_,
    QuotientGroup.eq.mpr (by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact (specialLinearIntSubgroup n).inv_mem
        ((mem_specialLinearIntSubgroup_iff _).mpr ⟨γ, rfl⟩))⟩
  have hb'_col : (b' j : EuclideanSpace ℝ (Fin n)) =
      ∑ k : Fin n, (Γmat k j : ℝ) • unimodularLatticeBasis g k := by
    have hval := congrArg (L.subtype : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n)) (eL.sum_repr (b' j)).symm
    rw [map_sum] at hval
    rw [show (b' j : EuclideanSpace ℝ (Fin n)) = L.subtype (b' j) from rfl, hval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (eL.repr (b' j) k : ℤ) • (eL k : EuclideanSpace ℝ (Fin n)) = _
    rw [show (eL k : EuclideanSpace ℝ (Fin n)) = unimodularLatticeBasis g k from
      congrArg Subtype.val (Basis.span_apply _ k), Int.cast_smul_eq_zsmul]; rfl
  have hentry : (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).val i j =
      (sgn j : ℝ) * (b' j : EuclideanSpace ℝ (Fin n)).ofLp i := by
    change (g.val * (Int.castRingHom ℝ).mapMatrix (Γmat * D)) i j = _
    rw [Matrix.mul_apply, hb'_col, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [D, Matrix.mul_diagonal, unimodularLatticeBasis_apply_ofLp]; ring
  rw [hentry, abs_mul, show |(sgn j : ℝ)| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul]
  exact hb'_bound j i

/-- **Mahler's compactness criterion.** For $n \ge 1$, a subset
$S \subseteq \mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ has compact closure if and
only if its Minkowski systole is uniformly bounded away from zero. -/
theorem isCompact_closure_iff_exists_pos_le_cosetMinkowskiSystole {n : ℕ} [NeZero n]
    (S : Set (SL(n, ℝ) ⧸ specialLinearIntSubgroup n)) :
    IsCompact (closure S) ↔ ∃ ε > 0, ∀ x ∈ S, ε ≤ cosetMinkowskiSystole x :=
  ⟨fun hcomp ↦ let ⟨ε, hε, hbd⟩ := exists_pos_le_cosetMinkowskiSystole_of_isCompact hcomp
     ⟨ε, hε, fun x hx ↦ hbd x (subset_closure hx)⟩,
   fun ⟨_, hε, hbd⟩ ↦ (isCompact_setOf_le_cosetMinkowskiSystole hε).of_isClosed_subset
     isClosed_closure (closure_minimal hbd
       (isClosed_le continuous_const (continuous_cosetMinkowskiSystole n)))⟩

end MinkowskiSystoleAndMahler

/-! ### 3. Diagonal cusp escape and non-cocompactness of $\mathrm{SL}(n, \mathbb{Z})$ -/

section DiagonalCuspEscape

/-- Split diagonal flow $a_t = \mathrm{diag}(e^{-t}, e^t, 1, \dots, 1) \in
\mathrm{SL}(n, \mathbb{R})$ for $n \ge 2$ (and $1$ for $n < 2$). -/
noncomputable def diagonalEscapeFlow (n : ℕ) (t : ℝ) : SL(n, ℝ) :=
  if hn : 2 ≤ n then
    ⟨Matrix.diagonal fun i : Fin n ↦
      if i.val = 0 then Real.exp (-t) else if i.val = 1 then Real.exp t else 1, by
      rw [Matrix.det_diagonal]
      let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ h01,
        Finset.prod_eq_one fun i hi ↦ by
          have hne1 : i.val ≠ 1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
          have hne0 : i.val ≠ 0 :=
            fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Fin.ext h)
          simp [hne0, hne1], mul_one]; simp [i₀, i₁, ← Real.exp_add]⟩
  else 1

theorem diagonalEscapeFlow_def {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (diagonalEscapeFlow n t).val = Matrix.diagonal (fun i : Fin n ↦
      if i.val = 0 then Real.exp (-t) else if i.val = 1 then Real.exp t else 1) := by
  simp [diagonalEscapeFlow, hn]

@[simp, grind =] theorem diagonalEscapeFlow_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (i j : Fin n) :
    (diagonalEscapeFlow n t).val i j =
      if i = j then (if i.val = 0 then Real.exp (-t) else if i.val = 1 then Real.exp t else 1)
      else 0 := by rw [diagonalEscapeFlow_def hn, Matrix.diagonal_apply]

/-- Exponential systole collapse $\mathrm{sys}(a_t \mathbb{Z}^n) \le e^{-t}$ along the split
diagonal escape flow for $n \ge 2$. -/
theorem cosetMinkowskiSystole_diagonalEscapeFlow_le {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    cosetMinkowskiSystole (QuotientGroup.mk (diagonalEscapeFlow n t)) ≤ Real.exp (-t) := by
  rw [cosetMinkowskiSystole_mk]
  let i₀ : Fin n := ⟨0, by omega⟩; let z₀ : Fin n → ℤ := Pi.single i₀ 1
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((diagonalEscapeFlow n t).val.mulVec (fun k ↦ (z₀ k : ℝ)))
  have hv₀_eq : ∀ j : Fin n, v₀.ofLp j = if j = i₀ then Real.exp (-t) else 0 := fun j ↦ by
    change ((diagonalEscapeFlow n t).val.mulVec (fun k ↦ (z₀ k : ℝ))) j = _
    rw [diagonalEscapeFlow_def hn, Matrix.mulVec_diagonal]
    by_cases hj : j = i₀ <;> simp [hj, z₀, i₀]
  have hv₀_norm : ‖v₀‖ = Real.exp (-t) := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hv₀_eq j, hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [hv₀_eq i₀, Real.sqrt_sq (Real.exp_pos (-t)).le]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ (Real.exp_pos (-t)).ne' <| by
    simpa [hv₀_eq i₀] using congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i₀) h0
  exact (minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨z₀, rfl⟩)
    hv₀_ne).trans_eq hv₀_norm

/-- The diagonal trajectory $t \mapsto a_t \mathrm{SL}(n, \mathbb{Z})$ escapes every compact
subset of $\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ as $t \to +\infty$
($n \ge 2$). -/
theorem tendsto_cocompact_diagonalEscapeFlow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun t : ℝ ↦
      (QuotientGroup.mk (diagonalEscapeFlow n t) : SL(n, ℝ) ⧸ specialLinearIntSubgroup n))
      atTop (cocompact (SL(n, ℝ) ⧸ specialLinearIntSubgroup n)) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]; intro K hK
  obtain ⟨ε, hε, hbd⟩ := exists_pos_le_cosetMinkowskiSystole_of_isCompact hK
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  filter_upwards [hexp.eventually (Iio_mem_nhds hε)] with t ht htK
  linarith [hbd _ htK, cosetMinkowskiSystole_diagonalEscapeFlow_le hn t, ht]

/-- For $n \ge 2$, the homogeneous quotient
$\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$ is not compact. -/
theorem not_compactSpace_quotient_specialLinearIntSubgroup {n : ℕ} (hn : 2 ≤ n) :
    ¬ CompactSpace (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) := fun _ ↦ by
  have hbot : Tendsto (fun t : ℝ ↦
      (QuotientGroup.mk (diagonalEscapeFlow n t) : SL(n, ℝ) ⧸ specialLinearIntSubgroup n))
      atTop ⊥ := by simpa [cocompact_eq_bot] using tendsto_cocompact_diagonalEscapeFlow hn
  exact Filter.empty_notMem (f := (atTop : Filter ℝ)) (hbot (mem_bot (s := (∅ : Set _))))

/-- For $n \ge 2$, $\mathrm{SL}(n, \mathbb{Z})$ is not a cocompact lattice in
$\mathrm{SL}(n, \mathbb{R})$. -/
theorem not_isCocompactLattice_specialLinearIntSubgroup {n : ℕ} (hn : 2 ≤ n) :
    ¬ (specialLinearIntSubgroup n).IsCocompactLattice := fun h ↦
  not_compactSpace_quotient_specialLinearIntSubgroup hn h.compactSpace_quotient

end DiagonalCuspEscape

/-! ### 4. Uniqueness of invariant quotient probability measures -/

section QuotientMeasureUniqueness

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] {Γ : Subgroup G}

private lemma exists_countable_injOn_open_cover [SecondCountableTopology G] [DiscreteTopology Γ] :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
      ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n) := by
  obtain ⟨V, hVo, hV1⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1V : (1 : G) ∈ V := show (1 : Γ) ∈ Subtype.val ⁻¹' V by rw [hV1]; rfl
  have hnhds : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt (hVo.mem_nhds (by simpa using h1V))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  rcases mem_nhds_iff.mp hU₁ with ⟨W₁, hW₁U, hW₁o, h1W₁⟩
  rcases mem_nhds_iff.mp hU₂ with ⟨W₂, hW₂U, hW₂o, h1W₂⟩
  let W := W₁ ∩ W₂; have h1W : (1 : G) ∈ W := ⟨h1W₁, h1W₂⟩
  have hinjW : ∀ x : G, InjOn (QuotientGroup.mk (s := Γ)) ((x * ·) '' W) := by
    rintro x _ ⟨u, ⟨hu₁, _⟩, rfl⟩ _ ⟨v, ⟨_, hv₂⟩, rfl⟩ hab
    have hmem : u⁻¹ * v ∈ Γ := by simpa [mul_assoc] using QuotientGroup.eq.mp hab
    have h1 : (⟨u⁻¹ * v, hmem⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := by
      rw [← hV1]; exact hsub (show (u, v) ∈ U₁ ×ˢ U₂ from ⟨hW₁U hu₁, hW₂U hv₂⟩)
    rw [inv_mul_eq_one.mp (congrArg Subtype.val (mem_singleton_iff.mp h1))]
  have hWo' : ∀ x : G, IsOpen ((x * ·) '' W) := fun x ↦ by
    rw [show (x * ·) '' W = (x⁻¹ * ·) ⁻¹' W by
      ext y; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [mul_assoc] using hw,
        fun hy ↦ ⟨x⁻¹ * y, hy, by group⟩⟩]
    exact (hW₁o.inter hW₂o).preimage (continuous_const_mul x⁻¹)
  obtain ⟨t, htc, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : G ↦ (x * ·) '' W) hWo'
  obtain ⟨x₀, hx₀, _⟩ := mem_iUnion₂.mp
    (by rw [htcov]; exact mem_iUnion.mpr ⟨1, 1, h1W, mul_one 1⟩ : (1 : G) ∈ ⋃ x ∈ t, (x * ·) '' W)
  obtain ⟨f, rfl⟩ := htc.exists_eq_range ⟨x₀, hx₀⟩
  refine ⟨fun n ↦ (f n * ·) '' W, fun n ↦ hWo' (f n), eq_univ_iff_forall.mpr fun y ↦ ?_,
    fun n ↦ hinjW (f n)⟩
  rcases mem_iUnion₂.mp (by rw [htcov]; exact mem_iUnion.mpr ⟨y, 1, h1W, mul_one y⟩ :
    y ∈ ⋃ x ∈ range f, (x * ·) '' W) with ⟨_, ⟨n, rfl⟩, hyn⟩
  exact mem_iUnion.mpr ⟨n, hyn⟩

private lemma isOpenEmbedding_quotientMk_subtype {U : Set G} (hUo : IsOpen U)
    (hinj : InjOn (QuotientGroup.mk (s := Γ)) U) :
    Topology.IsOpenEmbedding (fun u : U ↦ QuotientGroup.mk (s := Γ) u.val) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtypeVal)
    (fun a b hab ↦ Subtype.ext (hinj a.property b.property hab))
    (QuotientGroup.isOpenMap_coe.comp hUo.isOpenEmbedding_subtypeVal.isOpenMap)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]

private lemma measurableSet_quotientMk_image_of_subset {U S : Set G} (hUo : IsOpen U)
    (hinj : InjOn (QuotientGroup.mk (s := Γ)) U) (hSm : MeasurableSet S) (hSU : S ⊆ U) :
    MeasurableSet (QuotientGroup.mk (s := Γ) '' S) := by
  rw [show QuotientGroup.mk (s := Γ) '' S =
      (fun u : U ↦ QuotientGroup.mk (s := Γ) u.val) '' (Subtype.val ⁻¹' S) by
    ext y; exact ⟨by rintro ⟨x, hxS, rfl⟩; exact ⟨⟨x, hSU hxS⟩, hxS, rfl⟩,
      by rintro ⟨⟨x, _⟩, hxS, rfl⟩; exact ⟨x, hxS, rfl⟩⟩]
  exact (isOpenEmbedding_quotientMk_subtype hUo hinj).measurableEmbedding.measurableSet_image.mpr
    (hSm.preimage measurable_subtypeVal)

private noncomputable def liftedQuotientMeasure (U : ℕ → Set G) (m : Measure (G ⧸ Γ)) : Measure G :=
  Measure.sum fun n : ℕ ↦ ((m.comap (fun u : U n ↦ QuotientGroup.mk (s := Γ) u.val)).restrict
    (Subtype.val ⁻¹' disjointed U n)).map Subtype.val

private lemma liftedQuotientMeasure_apply {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n))
    (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n)) (m : Measure (G ⧸ Γ))
    {A : Set G} (hA : MeasurableSet A) :
    liftedQuotientMeasure U m A =
      ∑' n : ℕ, m (QuotientGroup.mk (s := Γ) '' (A ∩ disjointed U n)) := by
  rw [liftedQuotientMeasure, Measure.sum_apply _ hA]; congr 1; ext n
  rw [Measure.map_apply measurable_subtypeVal hA,
    Measure.restrict_apply' ((MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n).preimage
      measurable_subtypeVal),
    (isOpenEmbedding_quotientMk_subtype (hUo n) (hinj n)).measurableEmbedding.comap_apply]
  congr 1; ext y
  exact ⟨by rintro ⟨⟨x, _⟩, ⟨hxA, hxE⟩, rfl⟩; exact ⟨x, ⟨hxA, hxE⟩, rfl⟩,
    by rintro ⟨x, ⟨hxA, hxE⟩, rfl⟩; exact ⟨⟨x, disjointed_subset U n hxE⟩, ⟨hxA, hxE⟩, rfl⟩⟩

private lemma liftedQuotientMeasure_eq_of_injOn {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n))
    (hcov : (⋃ n, U n) = univ) (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n))
    (m : Measure (G ⧸ Γ)) {B : Set G} (hB : MeasurableSet B)
    (hBinj : InjOn (QuotientGroup.mk (s := Γ)) B) :
    liftedQuotientMeasure U m B = m (QuotientGroup.mk (s := Γ) '' B) := by
  rw [liftedQuotientMeasure_apply hUo hinj m hB]
  have hdisj : Pairwise fun i j ↦
      Disjoint (QuotientGroup.mk (s := Γ) '' (B ∩ disjointed U i))
        (QuotientGroup.mk (s := Γ) '' (B ∩ disjointed U j)) := fun i j hij ↦
    Set.disjoint_iff.mpr fun _ ⟨⟨a, ⟨haB, haE⟩, ha⟩, ⟨b, ⟨hbB, hbE⟩, hb⟩⟩ ↦ by
      obtain rfl : a = b := hBinj haB hbB (ha.trans hb.symm)
      exact Set.disjoint_left.mp (disjoint_disjointed U hij) haE hbE
  rw [← measure_iUnion hdisj fun n ↦ measurableSet_quotientMk_image_of_subset (hUo n) (hinj n)
      (hB.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n))
      (inter_subset_right.trans (disjointed_subset U n)),
    ← image_iUnion, ← inter_iUnion, iUnion_disjointed, hcov, inter_univ]

private lemma isHaarMeasure_liftedQuotientMeasure [SecondCountableTopology G]
    {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n)) (hcov : (⋃ n, U n) = univ)
    (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n))
    {m : Measure (G ⧸ Γ)} [IsFiniteMeasure m] [NeZero m] [SMulInvariantMeasure G (G ⧸ Γ) m] :
    Measure.IsHaarMeasure (liftedQuotientMeasure U m) := by
  have hinv : ∀ g : G, Measure.map (fun x : G ⧸ Γ ↦ g • x) m = m := fun g ↦ by
    ext E hE; rw [Measure.map_apply (continuous_const_smul g).measurable hE,
      MeasureTheory.measure_preimage_smul]
  have _ : Measure.IsMulLeftInvariant (liftedQuotientMeasure U m) := ⟨fun g ↦ by
    ext A hA
    rw [Measure.map_apply (continuous_const_mul g).measurable hA,
      liftedQuotientMeasure_apply hUo hinj m hA]
    have hpre : (g * ·) ⁻¹' A = ⋃ n : ℕ, (g⁻¹ * ·) '' (A ∩ disjointed U n) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, by rintro ⟨n, y, ⟨hyA, _⟩, rfl⟩; simpa [mul_assoc] using hyA⟩
      rcases mem_iUnion.mp (by rw [iUnion_disjointed, hcov]; trivial : g * x ∈ ⋃ n, disjointed U n)
        with ⟨n, hn⟩
      exact ⟨n, g * x, ⟨hx, hn⟩, by group⟩
    have hmeas : ∀ n : ℕ, MeasurableSet ((g⁻¹ * ·) '' (A ∩ disjointed U n)) := fun n ↦ by
      rw [show (g⁻¹ * ·) '' (A ∩ disjointed U n) = (g * ·) ⁻¹' (A ∩ disjointed U n) by ext x; simp]
      exact (hA.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n)).preimage
        (continuous_const_mul g).measurable
    have hdisj : Pairwise fun i j ↦
        Disjoint ((g⁻¹ * ·) '' (A ∩ disjointed U i)) ((g⁻¹ * ·) '' (A ∩ disjointed U j)) :=
      fun i j hij ↦ Set.disjoint_iff.mpr fun _ ⟨⟨a, ⟨_, haE⟩, ha⟩, ⟨b, ⟨_, hbE⟩, hb⟩⟩ ↦ by
        obtain rfl : a = b := mul_left_cancel (ha.trans hb.symm)
        exact Set.disjoint_left.mp (disjoint_disjointed U hij) haE hbE
    rw [hpre, measure_iUnion hdisj hmeas]; congr 1; ext n
    have hinjn : InjOn (QuotientGroup.mk (s := Γ)) ((g⁻¹ * ·) '' (A ∩ disjointed U n)) := by
      rintro _ ⟨a, ⟨_, haE⟩, rfl⟩ _ ⟨b, ⟨_, hbE⟩, rfl⟩ hab
      have h1 : (g⁻¹ * a)⁻¹ * (g⁻¹ * b) ∈ Γ := QuotientGroup.eq.mp hab
      rw [show (g⁻¹ * a)⁻¹ * (g⁻¹ * b) = a⁻¹ * b by group] at h1
      rw [hinj n (disjointed_subset U n haE) (disjointed_subset U n hbE) (QuotientGroup.eq.mpr h1)]
    rw [liftedQuotientMeasure_eq_of_injOn hUo hcov hinj m (hmeas n) hinjn]
    have himg : QuotientGroup.mk (s := Γ) '' ((g⁻¹ * ·) '' (A ∩ disjointed U n)) =
        (fun x : G ⧸ Γ ↦ g • x) ⁻¹' (QuotientGroup.mk (s := Γ) '' (A ∩ disjointed U n)) := by
      ext y; induction y using QuotientGroup.induction_on with | H z =>
      simp only [mem_image, mem_preimage]
      refine ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, hzw⟩
                 exact ⟨a, ha, by simpa [mul_assoc] using congrArg (g • ·) hzw⟩,
              by rintro ⟨a, ha, hza⟩
                 exact ⟨g⁻¹ * a, ⟨a, ha, rfl⟩, by simpa [smul_smul] using congrArg (g⁻¹ • ·) hza⟩⟩
    rw [himg, ← Measure.map_apply (continuous_const_smul g).measurable
      (measurableSet_quotientMk_image_of_subset (hUo n) (hinj n)
        (hA.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n))
        (inter_subset_right.trans (disjointed_subset U n))), hinv g]⟩
  have hm_openPos : m.IsOpenPosMeasure := ⟨fun V hVo ⟨v₀, hv₀⟩ ↦ by
    induction v₀ using QuotientGroup.induction_on with | H g₀ =>
    have hcovV : ∀ y : G ⧸ Γ, ∃ g : G, y ∈ (fun x : G ⧸ Γ ↦ g • x) '' V := fun y ↦ by
      induction y using QuotientGroup.induction_on with | H g =>
      exact ⟨g * g₀⁻¹, QuotientGroup.mk g₀, hv₀, by
        change QuotientGroup.mk (g * g₀⁻¹ * g₀) = QuotientGroup.mk g; rw [inv_mul_cancel_right]⟩
    choose f hf using hcovV
    have hpreV : ∀ y : G ⧸ Γ,
        (fun x : G ⧸ Γ ↦ f y • x) '' V = (fun x : G ⧸ Γ ↦ (f y)⁻¹ • x) ⁻¹' V := fun y ↦ by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [smul_smul] using hw,
        fun hz ↦ ⟨(f y)⁻¹ • z, hz, by simp [smul_smul]⟩⟩
    obtain ⟨t, htc, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : G ⧸ Γ ↦ (fun x : G ⧸ Γ ↦ f y • x) '' V)
      fun y ↦ by rw [hpreV y]; exact hVo.preimage (continuous_const_smul _)
    intro hmV0
    exact NeZero.ne m <| Measure.measure_univ_eq_zero.mp <| by
      rw [← eq_univ_iff_forall.mpr fun y ↦ htcov.symm ▸ mem_iUnion.mpr ⟨y, hf y⟩]
      refine (measure_biUnion_null_iff htc).mpr fun y _ ↦ ?_
      rw [hpreV y, ← Measure.map_apply (continuous_const_smul _).measurable hVo.measurableSet,
        hinv (f y)⁻¹, hmV0]⟩
  have _ : IsFiniteMeasureOnCompacts (liftedQuotientMeasure U m) := ⟨fun K hKc ↦ by
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hUo (by rw [hcov]; exact subset_univ K)
    exact ((measure_mono hs).trans (measure_biUnion_finset_le s U)).trans_lt <|
      ENNReal.sum_lt_top.mpr fun n _ ↦ by
        rw [liftedQuotientMeasure_eq_of_injOn hUo hcov hinj m (hUo n).measurableSet (hinj n)]
        exact measure_lt_top m _⟩
  have _ : (liftedQuotientMeasure U m).IsOpenPosMeasure := ⟨fun V hVo ⟨v₀, hv₀⟩ ↦ by
    rcases mem_iUnion.mp (by rw [hcov]; trivial : v₀ ∈ ⋃ n, U n) with ⟨n, hn⟩
    have hle : liftedQuotientMeasure U m (V ∩ U n) ≤ liftedQuotientMeasure U m V :=
      measure_mono inter_subset_left
    rw [liftedQuotientMeasure_eq_of_injOn hUo hcov hinj m (hVo.inter (hUo n)).measurableSet
      ((hinj n).mono inter_subset_right)] at hle
    exact fun h0 ↦ (QuotientGroup.isOpenMap_coe (V ∩ U n) (hVo.inter (hUo n))).measure_ne_zero m
      ⟨QuotientGroup.mk v₀, v₀, ⟨hv₀, hn⟩, rfl⟩ (nonpos_iff_eq_zero.mp (hle.trans (le_of_eq h0)))⟩
  exact {}

private lemma quotient_measure_eq_tsum_lifted {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n))
    (hcov : (⋃ n, U n) = univ) (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n))
    (m : Measure (G ⧸ Γ)) {B : Set (G ⧸ Γ)} (hB : MeasurableSet B) :
    m B = ∑' n : ℕ, liftedQuotientMeasure U m
      (QuotientGroup.mk (s := Γ) ⁻¹'
        (B ∩ disjointed (fun k ↦ QuotientGroup.mk '' U k) n) ∩ U n) := by
  let V : ℕ → Set (G ⧸ Γ) := fun k ↦ QuotientGroup.mk (s := Γ) '' U k
  have hVo : ∀ k, IsOpen (V k) := fun k ↦ QuotientGroup.isOpenMap_coe (U k) (hUo k)
  have hVcov : (⋃ k, V k) = univ := by
    rw [← image_iUnion, hcov, image_univ_of_surjective QuotientGroup.mk_surjective]
  have hmeasF : ∀ n, MeasurableSet (B ∩ disjointed V n) :=
    fun n ↦ hB.inter (MeasurableSet.disjointed (fun k ↦ (hVo k).measurableSet) n)
  conv_lhs => rw [show B = ⋃ n : ℕ, B ∩ disjointed V n by
    rw [← inter_iUnion, iUnion_disjointed, hVcov, inter_univ]]
  rw [measure_iUnion (fun i j hij ↦
    (disjoint_disjointed V hij).mono inter_subset_right inter_subset_right) hmeasF]
  congr 1; ext n
  have hSm : MeasurableSet (QuotientGroup.mk (s := Γ) ⁻¹' (B ∩ disjointed V n) ∩ U n) :=
    ((hmeasF n).preimage continuous_quotient_mk'.measurable).inter (hUo n).measurableSet
  rw [liftedQuotientMeasure_eq_of_injOn hUo hcov hinj m hSm ((hinj n).mono inter_subset_right)]
  congr 1; ext y
  refine ⟨fun hy ↦ ?_, by rintro ⟨x, ⟨hxB, _⟩, rfl⟩; exact hxB⟩
  rcases disjointed_subset V n hy.2 with ⟨x, hxU, rfl⟩; exact ⟨x, ⟨hy, hxU⟩, rfl⟩

end QuotientMeasureUniqueness

/-- **Uniqueness of invariant quotient probability measures.** On a locally compact second-countable
topological group $G$ modulo a discrete subgroup $\Gamma \le G$, any two $G$-left-invariant Borel
probability measures on $G / \Gamma$ are equal. -/
theorem eq_of_smulInvariant_probabilityMeasure_quotient {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ : Subgroup G} [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {m₁ m₂ : Measure (G ⧸ Γ)} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    [SMulInvariantMeasure G (G ⧸ Γ) m₁] [SMulInvariantMeasure G (G ⧸ Γ) m₂] : m₁ = m₂ := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨U, hUo, hcov, hinj⟩ := exists_countable_injOn_open_cover (Γ := Γ)
  let μ₁ := liftedQuotientMeasure U m₁; let μ₂ := liftedQuotientMeasure U m₂
  have _ : μ₁.IsHaarMeasure := isHaarMeasure_liftedQuotientMeasure hUo hcov hinj
  have _ : μ₂.IsHaarMeasure := isHaarMeasure_liftedQuotientMeasure hUo hcov hinj
  let c : ℝ≥0 := Measure.haarScalarFactor μ₂ μ₁
  have hμ : μ₂ = c • μ₁ := Measure.isMulLeftInvariant_eq_smul_of_regular μ₂ μ₁
  have hm : m₂ = c • m₁ := by
    ext B hB
    rw [quotient_measure_eq_tsum_lifted hUo hcov hinj m₂ hB, smul_apply,
      quotient_measure_eq_tsum_lifted hUo hcov hinj m₁ hB, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    congr 1; ext n
    simpa only [smul_apply, ENNReal.smul_def, smul_eq_mul] using
      congrArg (fun ν : Measure G ↦ ν _) hμ
  have huniv := congrArg (fun ν : Measure (G ⧸ Γ) ↦ ν univ) hm
  rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
  rw [hm, ENNReal.coe_inj.mp huniv.symm, one_smul]

/-! ### 5. Borel subgroup non-unimodularity and horocycle periodicity -/

section BorelAndHorocycle

/-- The upper-unitriangular horocycle subgroup $\{u_s \mid s \in \mathbb{R}\} \le
\mathrm{SL}(2, \mathbb{R})$. -/
def sl2UpperHorocycleSubgroup : Subgroup SL(2, ℝ) := sl2UpperHorocycleHom.range

theorem sl2UpperHorocycleSubgroup_def :
    sl2UpperHorocycleSubgroup = sl2UpperHorocycleHom.range := by rfl

@[simp, grind =] theorem mem_sl2UpperHorocycleSubgroup_iff {g : SL(2, ℝ)} :
    g ∈ sl2UpperHorocycleSubgroup ↔ ∃ s : ℝ, sl2UpperHorocycle s = g :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨Multiplicative.toAdd s, by simpa [sl2UpperHorocycleHom_def] using hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨Multiplicative.ofAdd s, by simpa using hs⟩⟩

private noncomputable def borelCoordHomeo : ℝ × ℝ ≃ₜ upperParabolicSubgroup where
  toFun p := ⟨sl2Geodesic p.1 * sl2UpperHorocycle p.2,
    upperParabolicSubgroup.mul_mem (sl2Geodesic_mem_upperParabolicSubgroup p.1)
      (sl2UpperHorocycle_mem_upperParabolicSubgroup p.2)⟩
  invFun M := (Real.log (M.val.val 0 0), (M.val.val 0 0)⁻¹ * M.val.val 0 1)
  left_inv p := Prod.ext (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply, (Real.exp_pos p.1).ne'])
  right_inv M := by
    have hM := mem_upperParabolicSubgroup_iff.mp M.property
    exact Subtype.ext ((eq_sl2Geodesic_mul_sl2UpperHorocycle_iff M.property).mpr
      ⟨Real.exp_log hM.2, by rw [Real.exp_log hM.2, mul_inv_cancel_left₀ hM.2.ne']⟩).symm
  continuous_toFun := ((continuous_sl2Geodesic.comp continuous_fst).mul
    (continuous_sl2UpperHorocycle.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hval : Continuous (fun M : upperParabolicSubgroup ↦ (M.val : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (continuous_subtypeVal : Continuous (fun g : SL(2, ℝ) ↦ g.val)).comp continuous_subtypeVal
    have h00 := (continuous_apply_apply 0 0).comp hval
    exact Continuous.prodMk
      (continuous_iff_continuousAt.mpr fun M ↦
        ContinuousAt.log h00.continuousAt (mem_upperParabolicSubgroup_iff.mp M.property).2.ne')
      ((h00.inv₀ fun M ↦ (mem_upperParabolicSubgroup_iff.mp M.property).2.ne').mul
        ((continuous_apply_apply 0 1).comp hval))

private lemma borelCoordHomeo_mul (p q : ℝ × ℝ) :
    borelCoordHomeo p * borelCoordHomeo q =
      borelCoordHomeo (p.1 + q.1, Real.exp (-2 * q.1) * p.2 + q.2) := Subtype.ext <| by
  change sl2Geodesic p.1 * sl2UpperHorocycle p.2 * (sl2Geodesic q.1 * sl2UpperHorocycle q.2) =
    sl2Geodesic (p.1 + q.1) * sl2UpperHorocycle (Real.exp (-2 * q.1) * p.2 + q.2)
  rw [sl2Geodesic_add, sl2UpperHorocycle_add, mul_assoc, ← mul_assoc (sl2UpperHorocycle p.2),
    sl2UpperHorocycle_mul_sl2Geodesic]; group

/-- The connected upper-triangular parabolic subgroup $P \le \mathrm{SL}(2, \mathbb{R})$ is
locally compact (homeomorphic to $\mathbb{R}^2$). -/
instance instLocallyCompactSpaceUpperParabolicSubgroup :
    LocallyCompactSpace upperParabolicSubgroup :=
  borelCoordHomeo.symm.isClosedEmbedding.locallyCompactSpace

private lemma isFiniteMeasureOnCompacts_map_homeo {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace α] [BorelSpace α]
    [MeasurableSpace β] [BorelSpace β] (h : α ≃ₜ β) (μ : Measure α) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (Measure.map h μ) := ⟨fun K hK ↦ by
  rw [Measure.map_apply h.continuous.measurable hK.measurableSet]
  exact (h.isClosedEmbedding.isCompact_preimage hK).measure_lt_top⟩

private lemma isOpenPosMeasure_map_homeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β]
    (h : α ≃ₜ β) (μ : Measure α) [μ.IsOpenPosMeasure] :
    (Measure.map h μ).IsOpenPosMeasure := ⟨fun U hUo ⟨u, hu⟩ ↦ by
  rw [Measure.map_apply h.continuous.measurable hUo.measurableSet]
  exact (hUo.preimage h.continuous).measure_ne_zero μ ⟨h.symm u, by simpa using hu⟩⟩

/-- The modular character of the connected upper-triangular parabolic subgroup
$P \le \mathrm{SL}(2, \mathbb{R})$ evaluates on the diagonal geodesic element $g_t$ to $e^{2t}$. -/
theorem modularCharacter_upperParabolicSubgroup_sl2Geodesic (t : ℝ) :
    (Measure.modularCharacter
      (⟨sl2Geodesic t, sl2Geodesic_mem_upperParabolicSubgroup t⟩ : upperParabolicSubgroup) : ℝ) =
      Real.exp (2 * t) := by
  let leb2 : Measure (ℝ × ℝ) := volume.prod volume
  let μ : Measure upperParabolicSubgroup := Measure.map borelCoordHomeo leb2
  have hΦ_meas := borelCoordHomeo.continuous.measurable
  have _ : μ.IsMulLeftInvariant := ⟨fun g ↦ by
    obtain ⟨p₀, rfl⟩ := borelCoordHomeo.surjective g
    let L : ℝ × ℝ → ℝ × ℝ := fun q ↦ (p₀.1 + q.1, Real.exp (-2 * q.1) * p₀.2 + q.2)
    have hL_cont : Continuous L := (continuous_const.add continuous_fst).prodMk
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).add continuous_snd)
    have hL_pres : Measure.map L leb2 = leb2 := by
      ext E hE
      rw [Measure.map_apply hL_cont.measurable hE,
        Measure.prod_apply (hE.preimage hL_cont.measurable), Measure.prod_apply hE,
        show (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' (L ⁻¹' E))) =
            ∫⁻ x : ℝ, volume (Prod.mk (p₀.1 + x) ⁻¹' E) from lintegral_congr fun x ↦ by
          change volume ((fun y : ℝ ↦ Real.exp (-2 * x) * p₀.2 + y) ⁻¹'
            (Prod.mk (p₀.1 + x) ⁻¹' E)) = _; exact measure_preimage_add _ _ _]
      exact lintegral_add_left_eq_self (fun x ↦ volume (Prod.mk x ⁻¹' E)) p₀.1
    rw [show μ = Measure.map borelCoordHomeo leb2 from rfl,
      Measure.map_map (continuous_const_mul _).measurable hΦ_meas,
      show ((borelCoordHomeo p₀ * ·) ∘ borelCoordHomeo) = borelCoordHomeo ∘ L from
        funext fun q ↦ borelCoordHomeo_mul p₀ q,
      ← Measure.map_map hΦ_meas hL_cont.measurable, hL_pres]⟩
  have _ := isFiniteMeasureOnCompacts_map_homeo borelCoordHomeo leb2
  have _ := isOpenPosMeasure_map_homeo borelCoordHomeo leb2
  have _ : μ.IsHaarMeasure := {}
  have _ : SecondCountableTopology upperParabolicSubgroup :=
    borelCoordHomeo.symm.isInducing.secondCountableTopology
  let gt : upperParabolicSubgroup := ⟨sl2Geodesic t, sl2Geodesic_mem_upperParabolicSubgroup t⟩
  have hgt : gt = borelCoordHomeo (t, 0) := Subtype.ext <| by
    change sl2Geodesic t = sl2Geodesic t * sl2UpperHorocycle 0; simp
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hΦQ_meas : MeasurableSet (borelCoordHomeo '' Q) :=
    borelCoordHomeo.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod measurableSet_Icc)
  have hμQ : μ (borelCoordHomeo '' Q) = 1 := by
    rw [Measure.map_apply hΦ_meas hΦQ_meas, borelCoordHomeo.preimage_image]
    dsimp only [leb2, Q]; rw [Measure.prod_prod]; simp
  have hpre : borelCoordHomeo ⁻¹' ((· * gt) ⁻¹' (borelCoordHomeo '' Q)) =
      Icc (-t) (1 - t) ×ˢ Icc 0 (Real.exp (2 * t)) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, hgt, borelCoordHomeo_mul, mem_image,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right, Q, mem_prod, mem_Icc, add_zero]
    have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hinv : (Real.exp (-2 * t))⁻¹ = Real.exp (2 * t) := by rw [← Real.exp_neg]; congr 1; ring
    refine ⟨fun ⟨⟨_, _⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩,
        ⟨nonneg_of_mul_nonneg_right hy0 hpos, by
          calc y = (Real.exp (-2 * t))⁻¹ * (Real.exp (-2 * t) * y) := by field_simp
            _ ≤ (Real.exp (-2 * t))⁻¹ * 1 := mul_le_mul_of_nonneg_left hy1 (inv_nonneg.mpr hpos.le)
            _ = Real.exp (2 * t) := by rw [mul_one, hinv]⟩⟩,
      fun ⟨⟨_, _⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨mul_nonneg hpos.le hy0,
        (mul_le_mul_of_nonneg_left hy1 hpos.le).trans_eq (by rw [← Real.exp_add]; simp)⟩⟩⟩
  have hμpre : μ ((· * gt) ⁻¹' (borelCoordHomeo '' Q)) = ENNReal.ofReal (Real.exp (2 * t)) := by
    rw [Measure.map_apply hΦ_meas (hΦQ_meas.preimage (continuous_mul_const gt).measurable),
      preimage_preimage, show (fun x ↦ borelCoordHomeo x * gt) ⁻¹' (borelCoordHomeo '' Q) =
        borelCoordHomeo ⁻¹' ((· * gt) ⁻¹' (borelCoordHomeo '' Q)) from rfl, hpre]
    dsimp only [leb2]; rw [Measure.prod_prod]; simp [Real.volume_Icc]
  have hmod := Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular μ gt
    (borelCoordHomeo '' Q)
  rw [hμQ, mul_one, hμpre] at hmod
  simpa [ENNReal.toReal_ofReal (Real.exp_pos (2 * t)).le] using (congrArg ENNReal.toReal hmod).symm

/-- The connected upper-triangular parabolic subgroup $P \le \mathrm{SL}(2, \mathbb{R})$ is not
unimodular and therefore admits no finite-covolume measure lattice with respect to any regular left
Haar measure. -/
theorem not_isMeasureLattice_upperParabolicSubgroup
    (μ : Measure upperParabolicSubgroup) [μ.IsHaarMeasure] [μ.Regular]
    (Γ : Subgroup upperParabolicSubgroup) : ¬ Γ.IsMeasureLattice μ := fun hΓ ↦ by
  let g₁ : upperParabolicSubgroup := ⟨sl2Geodesic 1, sl2Geodesic_mem_upperParabolicSubgroup 1⟩
  have h1 := congrArg (NNReal.toReal : ℝ≥0 → ℝ) (modularCharacter_eq_one_of_isMeasureLattice hΓ g₁)
  rw [modularCharacter_upperParabolicSubgroup_sl2Geodesic 1, NNReal.coe_one] at h1
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2 * 1)]

/-- On any cocompact lattice quotient $\mathrm{SL}(2, \mathbb{R}) / \Gamma$, the upper horocycle
flow has no nontrivial periodic points. -/
theorem not_periodic_sl2UpperHorocycle_of_isCocompactLattice
    {Γ : Subgroup SL(2, ℝ)} (hΓ : Γ.IsCocompactLattice)
    (x : SL(2, ℝ) ⧸ Γ) {s : ℝ} (hs : s ≠ 0) : sl2UpperHorocycle s • x ≠ x := fun hper ↦ by
  induction x using QuotientGroup.induction_on with | H g =>
  have _ : DiscreteTopology Γ := hΓ.discreteTopology
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have hγ₀_mem : g⁻¹ * sl2UpperHorocycle s * g ∈ Γ := by
    simpa [mul_assoc] using QuotientGroup.eq.mp (hper : QuotientGroup.mk (sl2UpperHorocycle s * g) =
      (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ)).symm
  have hγ₀_ne : g⁻¹ * sl2UpperHorocycle s * g ≠ 1 := fun h1 ↦ hs <| by
    have hu1 : sl2UpperHorocycle s = 1 := by
      calc sl2UpperHorocycle s = g * (g⁻¹ * sl2UpperHorocycle s * g) * g⁻¹ := by group
        _ = 1 := by rw [h1]; group
    simpa using congrArg (fun M : SL(2, ℝ) ↦ M.val 0 1) hu1
  obtain ⟨K, hK_comp, hK_mul⟩ :=
    ((Subgroup.isCocompactLattice_iff_exists_isCompact_mul_eq_univ Γ).mp hΓ).2
  have hrep : ∀ k : ℕ, ∃ γ : Γ, sl2Geodesic (-(k : ℝ)) * g * (γ : SL(2, ℝ)) ∈ K := fun k ↦ by
    rcases Set.mem_mul.mp (hK_mul.symm ▸ mem_univ (sl2Geodesic (-(k : ℝ)) * g)) with
      ⟨y, hyK, δ, hδ, hyδ⟩
    exact ⟨⟨δ⁻¹, Γ.inv_mem hδ⟩, by simpa [← hyδ, mul_assoc] using hyK⟩
  choose γ hγK using hrep
  obtain ⟨h, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hγK
  let γ₀ : Γ := ⟨g⁻¹ * sl2UpperHorocycle s * g, hγ₀_mem⟩
  let η : ℕ → Γ := fun j ↦ (γ (φ j))⁻¹ * γ₀ * γ (φ j)
  have hη_ne : ∀ j, η j ≠ 1 := fun j h1 ↦ hγ₀_ne <| by
    simpa [η, γ₀, mul_assoc] using
      congrArg (fun w : Γ ↦ (γ (φ j) : SL(2, ℝ)) * w.val * (γ (φ j) : SL(2, ℝ))⁻¹) h1
  have hu_lim : Tendsto (fun j : ℕ ↦ sl2UpperHorocycle (Real.exp (-2 * (φ j : ℝ)) * s))
      atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun j : ℕ ↦ Real.exp (-2 * (φ j : ℝ)) * s) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)).const_mul_atBot
        (by norm_num : (0 : ℝ) < 2))).mul_const s
    simpa only [Function.comp_def, sl2UpperHorocycle_zero] using
      (continuous_sl2UpperHorocycle.tendsto 0).comp hexp0
  have hconj_eq : ∀ j : ℕ,
      (sl2Geodesic (-(φ j : ℝ)) * g * (γ (φ j) : SL(2, ℝ))) * (η j : SL(2, ℝ)) *
        (sl2Geodesic (-(φ j : ℝ)) * g * (γ (φ j) : SL(2, ℝ)))⁻¹ =
        sl2UpperHorocycle (Real.exp (-2 * (φ j : ℝ)) * s) := fun j ↦ by
    calc (sl2Geodesic (-(φ j : ℝ)) * g * (γ (φ j) : SL(2, ℝ))) * (η j : SL(2, ℝ)) *
          (sl2Geodesic (-(φ j : ℝ)) * g * (γ (φ j) : SL(2, ℝ)))⁻¹
        = sl2Geodesic (-(φ j : ℝ)) * sl2UpperHorocycle s * (sl2Geodesic (-(φ j : ℝ)))⁻¹ := by
          simp only [η, γ₀, Subgroup.coe_mul, Subgroup.coe_inv]; group
      _ = sl2UpperHorocycle (Real.exp (-2 * (φ j : ℝ)) * s) := by
          rw [sl2Geodesic_mul_sl2UpperHorocycle, mul_inv_cancel_right]; congr 1; ring_nf
  have hη_coe_lim : Tendsto (fun j : ℕ ↦ (η j : SL(2, ℝ))) atTop (𝓝 1) := by
    have h1 := (hφ_lim.inv.mul hu_lim).mul hφ_lim; rw [mul_one, inv_mul_cancel] at h1
    exact h1.congr fun j ↦ by dsimp only [Function.comp_apply]; rw [← hconj_eq j]; group
  obtain ⟨N, hN⟩ := tendsto_atTop'.mp
    (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hη_coe_lim : Tendsto η atTop (𝓝 (1 : Γ)))
    _ ((isOpen_discrete ({(1 : Γ)} : Set Γ)).mem_nhds rfl)
  exact hη_ne N (hN N le_rfl)

/-- Sharpness (under standard Lean axioms) witness: on the non-cocompact quotient
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$, the basepoint is fixed by the
horocycle shear $u_1 \in \mathrm{SL}(2, \mathbb{Z})$. -/
theorem sl2UpperHorocycle_one_smul_one_eq_one :
    sl2UpperHorocycle 1 • (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) =
      QuotientGroup.mk 1 := by
  change QuotientGroup.mk (sl2UpperHorocycle 1 * 1) =
    (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)
  rw [mul_one, QuotientGroup.eq, mul_one]
  refine (specialLinearIntSubgroup 2).inv_mem ((mem_specialLinearIntSubgroup_iff _).mpr ?_)
  let u1Z : SL(2, ℤ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num⟩
  refine ⟨u1Z, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [Matrix.SpecialLinearGroup.map_apply_coe]; fin_cases i <;> fin_cases j <;> simp [u1Z]

private def sl2UpperHorocycleHomeo : ℝ ≃ₜ sl2UpperHorocycleSubgroup where
  toFun s := ⟨sl2UpperHorocycle s, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨s, rfl⟩⟩
  invFun u := u.val.val 0 1
  left_inv s := by simp
  right_inv u := by
    obtain ⟨s, hs⟩ :=
        mem_sl2UpperHorocycleSubgroup_iff.mp u.property; exact Subtype.ext (by simp [← hs])
  continuous_toFun := continuous_sl2UpperHorocycle.subtype_mk _
  continuous_invFun := (continuous_apply_apply 0 1).comp
    ((continuous_subtypeVal : Continuous (fun g : SL(2, ℝ) ↦ g.val)).comp continuous_subtypeVal)

/-- The upper horocycle subgroup $\{u_s \mid s \in \mathbb{R}\} \le \mathrm{SL}(2, \mathbb{R})$ is
locally compact (homeomorphic to $\mathbb{R}$). -/
instance instLocallyCompactSpaceSl2UpperHorocycleSubgroup :
    LocallyCompactSpace sl2UpperHorocycleSubgroup :=
  sl2UpperHorocycleHomeo.symm.isClosedEmbedding.locallyCompactSpace

private lemma exists_pos_period_of_ne_bot_sl2UpperHorocycle
    {Λ : Subgroup sl2UpperHorocycleSubgroup} (hΛ : Λ ≠ ⊥) :
    ∃ T > 0, (⟨sl2UpperHorocycle T, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨T, rfl⟩⟩ :
      sl2UpperHorocycleSubgroup) ∈ Λ := by
  obtain ⟨u, huΛ, hu1⟩ : ∃ u ∈ Λ, u ≠ 1 := by
    by_contra h; push Not at h; exact hΛ ((Subgroup.eq_bot_iff_forall Λ).mpr h)
  obtain ⟨t, ht⟩ := mem_sl2UpperHorocycleSubgroup_iff.mp u.property
  have ht0 : t ≠ 0 := by rintro rfl; exact hu1 (Subtype.ext (by simpa using ht.symm))
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · exact ⟨-t, neg_pos.mpr hlt, (Subtype.ext (by simp [← ht, sl2UpperHorocycle_inv]) :
      u⁻¹ = ⟨sl2UpperHorocycle (-t), _⟩) ▸ Λ.inv_mem huΛ⟩
  · exact ⟨t, hgt, (Subtype.ext ht.symm : u = ⟨sl2UpperHorocycle t, _⟩) ▸ huΛ⟩

/-- Every cocompact lattice in the horocycle subgroup contains $u_T$ for some $T > 0$. -/
theorem exists_pos_period_of_isCocompactLattice_sl2UpperHorocycle
    {Λ : Subgroup sl2UpperHorocycleSubgroup} (hΛ : Λ.IsCocompactLattice) :
    ∃ T > 0, (⟨sl2UpperHorocycle T, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨T, rfl⟩⟩ :
      sl2UpperHorocycleSubgroup) ∈ Λ :=
  exists_pos_period_of_ne_bot_sl2UpperHorocycle fun hbot ↦ by
    rw [hbot] at hΛ
    exact Subgroup.not_isCocompactLattice_bot_of_not_compactSpace
      (fun _ ↦ not_compactSpace_iff.mpr inferInstance sl2UpperHorocycleHomeo.symm.compactSpace) hΛ

/-- Every finite-covolume measure lattice in the horocycle subgroup (with respect to a Haar measure)
contains $u_T$ for some $T > 0$. -/
theorem exists_pos_period_of_isMeasureLattice_sl2UpperHorocycle
    {μ : Measure sl2UpperHorocycleSubgroup} [μ.IsHaarMeasure]
    {Λ : Subgroup sl2UpperHorocycleSubgroup} (hΛ : Λ.IsMeasureLattice μ) :
    ∃ T > 0, (⟨sl2UpperHorocycle T, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨T, rfl⟩⟩ :
      sl2UpperHorocycleSubgroup) ∈ Λ :=
  exists_pos_period_of_ne_bot_sl2UpperHorocycle fun hbot ↦ by
    rw [hbot] at hΛ
    let ν : Measure ℝ := Measure.map sl2UpperHorocycleHomeo.symm μ
    have hm := sl2UpperHorocycleHomeo.symm.continuous.measurable
    have _ : ν.IsAddLeftInvariant := ⟨fun a ↦ by
      let ua := sl2UpperHorocycleHomeo a
      have hcomm : (a + ·) ∘ sl2UpperHorocycleHomeo.symm = sl2UpperHorocycleHomeo.symm ∘ (ua * ·) :=
        funext fun u ↦ by
          obtain ⟨s, rfl⟩ := sl2UpperHorocycleHomeo.surjective u
          simp [show ua * sl2UpperHorocycleHomeo s = sl2UpperHorocycleHomeo (a + s) from
            Subtype.ext (sl2UpperHorocycle_add a s).symm]
      rw [show ν = Measure.map sl2UpperHorocycleHomeo.symm μ from rfl,
        Measure.map_map (continuous_const_add a).measurable hm, hcomm,
        ← Measure.map_map hm (continuous_const_mul ua).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have _ := isFiniteMeasureOnCompacts_map_homeo sl2UpperHorocycleHomeo.symm μ
    have _ := isOpenPosMeasure_map_homeo sl2UpperHorocycleHomeo.symm μ
    have _ : ν.IsAddHaarMeasure := {}
    have hR : ν univ = ⊤ := by
      rw [Measure.isAddLeftInvariant_eq_smul ν volume, smul_apply, Real.volume_univ,
        ENNReal.smul_def, smul_eq_mul, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr
          (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume).ne')]
    rw [show ν = Measure.map sl2UpperHorocycleHomeo.symm μ from rfl,
      Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hR
    exact Subgroup.not_isMeasureLattice_bot_of_measure_univ_eq_top hR hΛ

end BorelAndHorocycle

/-! ### 6. Stationary measures and circle time-average equidistribution -/

section StationaryAndEquidistribution

section StationaryPredicates
variable {G X : Type*} [MeasurableSpace G] [SMul G X] [MeasurableSpace X]

/-- A probability measure $\nu$ on a measurable $G$-space $X$ is **$\beta$-stationary** if
$\int_G \nu(g^{-1} E) \, d\beta(g) = \nu(E)$ for every measurable set $E \subseteq X$. -/
def IsStationaryMeasure (β : Measure G) (ν : Measure X) : Prop :=
  IsProbabilityMeasure β ∧ IsProbabilityMeasure ν ∧
    ∀ E : Set X, MeasurableSet E → ∫⁻ g : G, ν ((fun y : X ↦ g • y) ⁻¹' E) ∂β = ν E

theorem isStationaryMeasure_def (β : Measure G) (ν : Measure X) :
    IsStationaryMeasure β ν = (IsProbabilityMeasure β ∧ IsProbabilityMeasure ν ∧
      ∀ E : Set X, MeasurableSet E → ∫⁻ g : G, ν ((fun y : X ↦ g • y) ⁻¹' E) ∂β = ν E) := by rfl

@[simp, grind =] theorem isStationaryMeasure_iff {β : Measure G} {ν : Measure X} :
    IsStationaryMeasure β ν ↔ IsProbabilityMeasure β ∧ IsProbabilityMeasure ν ∧
      ∀ E : Set X, MeasurableSet E → ∫⁻ g : G, ν ((fun y : X ↦ g • y) ⁻¹' E) ∂β = ν E := Iff.rfl

theorem IsStationaryMeasure.isProbabilityMeasure_left {β : Measure G} {ν : Measure X}
    (h : IsStationaryMeasure β ν) : IsProbabilityMeasure β := h.1

theorem IsStationaryMeasure.isProbabilityMeasure_right {β : Measure G} {ν : Measure X}
    (h : IsStationaryMeasure β ν) : IsProbabilityMeasure ν := h.2.1

theorem IsStationaryMeasure.lintegral_preimage_eq {β : Measure G} {ν : Measure X}
    (h : IsStationaryMeasure β ν) {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ g : G, ν ((fun y : X ↦ g • y) ⁻¹' E) ∂β = ν E := h.2.2 E hE

/-- Every $G$-invariant probability measure $\nu$ on $X$ is $\beta$-stationary. -/
theorem isStationaryMeasure_of_smulInvariantMeasure (β : Measure G) (ν : Measure X)
    [IsProbabilityMeasure β] [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν] :
    IsStationaryMeasure β ν :=
  ⟨inferInstance, inferInstance, fun E hE ↦ by
    simp_rw [show ∀ g : G, ν ((fun y : X ↦ g • y) ⁻¹' E) = ν E from
      fun g ↦ SMulInvariantMeasure.measure_preimage_smul (μ := ν) g hE]; simp⟩

/-- A probability measure $\nu$ on $X$ is **$\beta$-stationary and $\beta$-ergodic** if it is
$\beta$-stationary and every $\beta$-a.e. $\nu$-invariant measurable set has measure $0$ or $1$. -/
def IsStationaryErgodicMeasure (β : Measure G) (ν : Measure X) : Prop :=
  IsStationaryMeasure β ν ∧
    ∀ E : Set X, MeasurableSet E →
      (∀ᵐ g ∂β, ((fun y : X ↦ g • y) ⁻¹' E : Set X) =ᵐ[ν] E) → ν E = 0 ∨ ν E = 1

theorem isStationaryErgodicMeasure_def (β : Measure G) (ν : Measure X) :
    IsStationaryErgodicMeasure β ν = (IsStationaryMeasure β ν ∧
      ∀ E : Set X, MeasurableSet E →
        (∀ᵐ g ∂β, ((fun y : X ↦ g • y) ⁻¹' E : Set X) =ᵐ[ν] E) → ν E = 0 ∨ ν E = 1) := by rfl

@[simp, grind =] theorem isStationaryErgodicMeasure_iff {β : Measure G} {ν : Measure X} :
    IsStationaryErgodicMeasure β ν ↔ IsStationaryMeasure β ν ∧
      ∀ E : Set X, MeasurableSet E →
        (∀ᵐ g ∂β, ((fun y : X ↦ g • y) ⁻¹' E : Set X) =ᵐ[ν] E) → ν E = 0 ∨ ν E = 1 := Iff.rfl

theorem IsStationaryErgodicMeasure.isStationaryMeasure {β : Measure G} {ν : Measure X}
    (h : IsStationaryErgodicMeasure β ν) : IsStationaryMeasure β ν := h.1

theorem IsStationaryErgodicMeasure.measure_eq_zero_or_one {β : Measure G} {ν : Measure X}
    (h : IsStationaryErgodicMeasure β ν) {E : Set X} (hE : MeasurableSet E)
    (hinv : ∀ᵐ g ∂β, ((fun y : X ↦ g • y) ⁻¹' E : Set X) =ᵐ[ν] E) : ν E = 0 ∨ ν E = 1 :=
  h.2 E hE hinv
end StationaryPredicates

/-- Equal-weight two-point probability measure $\frac{1}{2}(\delta_1 + \delta_{-1})$ on
$\mathbb{C}$. -/
noncomputable def signPairMeasure : Measure ℂ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

theorem signPairMeasure_def :
    signPairMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1)) := by rfl

@[simp] theorem signPairMeasure_apply {E : Set ℂ} (hE : MeasurableSet E) :
    signPairMeasure E = (2 : ℝ≥0∞)⁻¹ * (E.indicator 1 (1 : ℂ) + E.indicator 1 (-1 : ℂ)) := by
  simp [signPairMeasure, Measure.dirac_apply' _ hE, mul_add]

/-- `Dynamics.signPairMeasure` is a Borel probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_signPairMeasure : IsProbabilityMeasure signPairMeasure := ⟨by
  rw [signPairMeasure_apply MeasurableSet.univ]; simp only [indicator_univ, Pi.one_apply]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

/-- Positive `[Nontrivial]` witness: under $z \mapsto (-1) \cdot z$ on $\mathbb{C}$,
`signPairMeasure` is stationary and ergodic. -/
theorem isStationaryErgodicMeasure_negOne_signPairMeasure :
    IsStationaryErgodicMeasure (Measure.dirac (-1 : ℂ)) signPairMeasure := by
  refine ⟨⟨Measure.dirac.isProbabilityMeasure, isProbabilityMeasure_signPairMeasure,
    fun E hE ↦ ?_⟩, fun E hE hae ↦ ?_⟩
  · rw [lintegral_dirac, signPairMeasure_apply ((measurable_const_smul (-1 : ℂ)) hE),
      signPairMeasure_apply hE,
      show ((fun y : ℂ ↦ (-1 : ℂ) • y) ⁻¹' E).indicator (1 : ℂ → ℝ≥0∞) 1 = E.indicator 1 (-1) by
        by_cases hm : (-1 : ℂ) ∈ E <;> simp [hm],
      show ((fun y : ℂ ↦ (-1 : ℂ) • y) ⁻¹' E).indicator (1 : ℂ → ℝ≥0∞) (-1) = E.indicator 1 1 by
        by_cases h1 : (1 : ℂ) ∈ E <;> simp [h1], add_comm]
  · have hae1 : (((fun y : ℂ ↦ (-1 : ℂ) • y) ⁻¹' E : Set ℂ)) =ᵐ[signPairMeasure] E := by
      by_contra hnot
      exact one_ne_zero ((Measure.dirac_apply_of_mem hnot).symm.trans (ae_iff.mp hae))
    have hpre := (measurable_const_smul (-1 : ℂ)) hE
    have hd1 := (ae_eq_set.mp hae1).1; have hd2 := (ae_eq_set.mp hae1).2
    rw [signPairMeasure_apply (hpre.diff hE)] at hd1
    rw [signPairMeasure_apply (hE.diff hpre)] at hd2
    by_cases h1 : (1 : ℂ) ∈ E <;> by_cases hm : (-1 : ℂ) ∈ E
    · right; rw [signPairMeasure_apply hE, indicator_of_mem h1, indicator_of_mem hm]
      simp only [Pi.one_apply]; norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
    · exfalso; rw [indicator_of_mem (by simp [h1, hm] : (1 : ℂ) ∈ E \ _)] at hd2
      exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp)) (by simp)).ne' hd2
    · exfalso; rw [indicator_of_mem
        (by simp [h1, hm] : (1 : ℂ) ∈ ((fun y : ℂ ↦ (-1 : ℂ) • y) ⁻¹' E) \ E)] at hd1
      exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp)) (by simp)).ne' hd1
    · left; rw [signPairMeasure_apply hE, indicator_of_notMem h1, indicator_of_notMem hm]; simp

/-- Positive `[Nontrivial]` witness for `Dynamics.IsStationaryMeasure` on $\mathbb{C}$. -/
theorem isStationaryMeasure_negOne_signPairMeasure :
    IsStationaryMeasure (Measure.dirac (-1 : ℂ)) signPairMeasure :=
  isStationaryErgodicMeasure_negOne_signPairMeasure.isStationaryMeasure

/-- Negative `[Nontrivial]` witness: under multiplication by $i \in \mathbb{C}$, $\delta_1$ is
not stationary. -/
theorem not_isStationaryMeasure_dirac_imag :
    ¬ IsStationaryMeasure (Measure.dirac Complex.I) (Measure.dirac (1 : ℂ)) := fun h ↦ by
  have heq := h.lintegral_preimage_eq (measurableSet_singleton 1)
  rw [lintegral_dirac, Measure.dirac_apply' _ (measurableSet_singleton 1),
    Measure.dirac_apply' _ ((measurable_const_smul Complex.I) (measurableSet_singleton 1)),
    indicator_of_notMem (fun hm ↦ by
      have := congrArg Complex.im (by simpa using hm : Complex.I = 1); norm_num at this),
    indicator_of_mem (mem_singleton 1)] at heq; exact zero_ne_one heq

/-- Separation witness: averaging `signPairMeasure` with $\delta_0$ destroys stationary ergodicity
under $z \mapsto (-1) \cdot z$. -/
theorem not_isStationaryErgodicMeasure_negOne_plusZero :
    ¬ IsStationaryErgodicMeasure (Measure.dirac (-1 : ℂ))
      ((2 : ℝ≥0∞)⁻¹ • (signPairMeasure + Measure.dirac (0 : ℂ))) := fun h ↦ by
  let ν : Measure ℂ := (2 : ℝ≥0∞)⁻¹ • (signPairMeasure + Measure.dirac (0 : ℂ))
  have hae : ∀ᵐ g ∂(Measure.dirac (-1 : ℂ)),
      ((fun y : ℂ ↦ g • y) ⁻¹' ({0} : Set ℂ)) =ᵐ[ν] {0} :=
    ae_iff.mpr <| measure_mono_null (t := ({(-1 : ℂ)} : Set ℂ)ᶜ)
      (fun g hg hm ↦ hg (by rw [mem_singleton_iff.mp hm,
        show ((fun y : ℂ ↦ (-1 : ℂ) • y) ⁻¹' ({0} : Set ℂ)) = {0} by ext z; simp]))
      (by rw [Measure.dirac_apply' _ (measurableSet_singleton (-1)).compl,
            indicator_of_notMem (by simp)])
  have hor := h.measure_eq_zero_or_one (measurableSet_singleton 0) hae
  have hval : ν {0} = (2 : ℝ≥0∞)⁻¹ := by
    simp only [ν, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
      signPairMeasure_apply (measurableSet_singleton 0)]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
      indicator_of_notMem (by simp : (1 : ℂ) ∉ ({0} : Set ℂ)),
      indicator_of_notMem (by simp : (-1 : ℂ) ∉ ({0} : Set ℂ)),
      indicator_of_mem (mem_singleton 0)]; simp
  rw [hval] at hor; rcases hor with h0 | h1
  · exact (ENNReal.inv_ne_zero.mpr (by simp)) h0
  · have h2 := congrArg (2 * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one] at h2; norm_num at h2

/-- **Under standard Lean axioms, circle time-average equidistribution.** For every
$x \in \mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$ and bounded continuous $\varphi$,
$T^{-1} \int_0^T \varphi(t \cdot x)\,dt \to \int \varphi \, d\mu_{\mathbb{R}/\mathbb{Z}}$. -/
theorem tendsto_timeAverage_intMulSubgroup
    (x : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup)
    (φ : BoundedContinuousFunction (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ (Multiplicative.ofAdd t • x))
      atTop (𝓝 (∫ y, φ y ∂QuotientGroup.mulRealUnitQuotientProb)) := by
  induction x using QuotientGroup.induction_on with | H x₀ =>
  let p : ℝ → Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup :=
    fun t ↦ QuotientGroup.mk (Multiplicative.ofAdd t)
  have hp_cont : Continuous p := continuous_quotient_mk'.comp continuous_ofAdd
  have hp_per : Function.Periodic (fun u ↦ φ (p u)) 1 := fun u ↦ by
    change φ (QuotientGroup.mk (Multiplicative.ofAdd (u + 1))) =
      φ (QuotientGroup.mk (Multiplicative.ofAdd u))
    congr 1; rw [QuotientGroup.eq]
    exact QuotientGroup.mem_intMulSubgroup_iff.mpr ⟨-1, Multiplicative.toAdd.injective (by simp)⟩
  let f : ℝ → ℝ := fun t ↦ φ (Multiplicative.ofAdd t • QuotientGroup.mk x₀)
  have hf_eq : ∀ t : ℝ, f t = φ (p (t + Multiplicative.toAdd x₀)) := fun t ↦ by
    change φ (QuotientGroup.mk (Multiplicative.ofAdd t * x₀)) =
      φ (QuotientGroup.mk (Multiplicative.ofAdd (t + Multiplicative.toAdd x₀)))
    rw [ofAdd_add, ofAdd_toAdd]
  have hf_cont : Continuous f :=
    φ.continuous.comp (continuous_smul.comp (continuous_ofAdd.prodMk continuous_const))
  have hf_per : Function.Periodic f 1 := fun t ↦ by
    rw [hf_eq, hf_eq, add_right_comm]; exact hp_per _
  have hint_eq : ∫ t in (0 : ℝ)..1, f t = ∫ y, φ y ∂QuotientGroup.mulRealUnitQuotientProb := by
    have hmap : QuotientGroup.mulRealUnitQuotientProb =
        Measure.map p (volume.restrict (Ioc (0 : ℝ) 1)) := by
      ext A hA; rw [QuotientGroup.mulRealUnitQuotientProb_apply hA,
        Measure.map_apply hp_cont.measurable hA,
        Measure.restrict_apply (hA.preimage hp_cont.measurable), zero_add]; rfl
    simp_rw [hf_eq]
    rw [intervalIntegral.integral_comp_add_right (fun u ↦ φ (p u)) (Multiplicative.toAdd x₀),
      zero_add, add_comm 1 (Multiplicative.toAdd x₀),
      hp_per.intervalIntegral_add_eq (Multiplicative.toAdd x₀) 0, zero_add, hmap,
      integral_map hp_cont.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      intervalIntegral.integral_of_le zero_le_one]
  set I : ℝ := ∫ y, φ y ∂QuotientGroup.mulRealUnitQuotientProb
  have hI_le : |I| ≤ ‖φ‖ := by
    rw [← hint_eq, ← Real.norm_eq_abs]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ‖φ‖) fun t _ ↦ φ.norm_coe_le_norm _
  have hbound : ∀ T : ℝ, 0 < T →
      |T⁻¹ * (∫ t in (0 : ℝ)..T, f t) - I| ≤ (2 * ‖φ‖) / T := fun T hT ↦ by
    let N : ℕ := ⌊T⌋₊
    have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT.le
    have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have hsplit : ∫ t in (0 : ℝ)..T, f t = (N : ℝ) * I + ∫ t in (N : ℝ)..T, f t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (0 : ℝ) (N : ℝ)) (hf_cont.intervalIntegrable (N : ℝ) T)]
      congr 1; induction N with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _), ih,
          hf_per.intervalIntegral_add_eq (k : ℝ) 0, zero_add, hint_eq]; ring
    have hrem : |∫ t in (N : ℝ)..T, f t| ≤ ‖φ‖ := by
      rw [← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
        φ.norm_coe_le_norm _).trans ((mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (by linarith)]; linarith) (norm_nonneg φ)).trans_eq (mul_one _))
    rw [show T⁻¹ * (∫ t in (0 : ℝ)..T, f t) - I =
        (((N : ℝ) - T) * I + ∫ t in (N : ℝ)..T, f t) / T by rw [hsplit]; field_simp; ring,
      abs_div, abs_of_pos hT]
    refine div_le_div_of_nonneg_right ?_ hT.le
    calc |((N : ℝ) - T) * I + ∫ t in (N : ℝ)..T, f t|
        ≤ |T - (N : ℝ)| * |I| + |∫ t in (N : ℝ)..T, f t| := by
          rw [← abs_sub_comm (N : ℝ) T, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * ‖φ‖ + ‖φ‖ := by gcongr; rw [abs_of_nonneg (by linarith)]; linarith
      _ = 2 * ‖φ‖ := by ring
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 1 ((2 * ‖φ‖ + 1) / ε), fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hTge : (2 * ‖φ‖ + 1) / ε ≤ T := (le_max_right _ _).trans hT
  rw [Real.dist_eq]
  exact ((hbound T hTpos).trans_lt
      (div_lt_div_of_pos_right (by linarith : 2 * ‖φ‖ < 2 * ‖φ‖ + 1) hTpos)).trans_le
    ((div_le_iff₀ hTpos).mpr (by have := (div_le_iff₀ hε).mp hTge; linarith))

end StationaryAndEquidistribution
end Dynamics
