module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-Invariant Measures

This module proves uniqueness up to a nonnegative scalar multiple for
$\mathrm{SL}(d, \mathbb{R})$-invariant locally finite Borel measures on
$\mathbb{R}^d \setminus \{0\}$ ($d \ge 2$) and on the open set of linearly independent pairs in
$\mathbb{R}^d \times \mathbb{R}^d$ ($d \ge 3$), using standard Lean axioms and uniqueness of left
Haar measure on explicit simply transitive open charts.

## Main declarations

- `Dynamics.map_mulVec_volume`, `Dynamics.map_mulVec_prod_volume`:
  $\mathrm{SL}(d, \mathbb{R})$-invariance of Lebesgue measure on $\mathbb{R}^d$ and
  $\mathbb{R}^d \times \mathbb{R}^d$.
- `Dynamics.slInvariant_measure_eq_smul_volume_punctured`: every locally finite
  $\mathrm{SL}(d, \mathbb{R})$-invariant Borel measure on $\mathbb{R}^d$ ($d \ge 2$) giving
  measure zero to $\{0\}$ is a nonnegative scalar multiple of Lebesgue measure.
- `Dynamics.indepPairSet`, `Dynamics.indepPairSet_def`, `Dynamics.mem_indepPairSet_iff`,
  `Dynamics.linearIndependent_pair_iff_exists_minor_ne_zero`, `Dynamics.isOpen_indepPairSet`,
  `Dynamics.volume_compl_indepPairSet_eq_zero`: the open set of linearly independent pairs in
  $\mathbb{R}^d \times \mathbb{R}^d$ and its null complement for $d \ge 2$.
- `Dynamics.slInvariant_measure_eq_smul_volume_indepPairs`: every locally finite
  $\mathrm{SL}(d, \mathbb{R})$-invariant Borel measure on $\mathbb{R}^d \times \mathbb{R}^d$
  ($d \ge 3$) supported on linearly independent pairs is a nonnegative scalar multiple of product
  Lebesgue measure.

## References

* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal MatrixGroups

namespace Dynamics

/-! ### 1. Abstract chart Haar uniqueness, patching, and Lebesgue invariance -/

section ChartAndPatching

private lemma isMulLeftInvariant_comap_of_equivariant
    {X G : Type*} [MeasurableSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {φ : G → X} (hφ : MeasurableEmbedding φ)
    {act : G → X → X} (hact_meas : ∀ g, Measurable (act g))
    (hact_inv : ∀ g x, act g⁻¹ (act g x) = x)
    (heq : ∀ g h, act g (φ h) = φ (g * h))
    {m : Measure X} (hm : ∀ g, Measure.map (act g) m = m) :
    Measure.IsMulLeftInvariant (Measure.comap φ m) := by
  refine ⟨fun g ↦ ?_⟩
  ext s hs
  have hmul_meas : Measurable (g * · : G → G) := (continuous_const_mul g).measurable
  have hpre : φ '' ((g * ·) ⁻¹' s) = act g ⁻¹' (φ '' s) := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h, hh, (heq g h).symm⟩
    · rintro ⟨h', hh', hx⟩
      refine ⟨g⁻¹ * h', by simpa using hh', ?_⟩
      calc
        φ (g⁻¹ * h') = act g⁻¹ (φ h') := (heq g⁻¹ h').symm
        _ = act g⁻¹ (act g x) := by rw [hx]
        _ = x := hact_inv g x
  rw [Measure.map_apply hmul_meas hs,
    Measure.comap_apply φ hφ.injective hφ.measurableSet_image' _ (hmul_meas hs),
    Measure.comap_apply φ hφ.injective hφ.measurableSet_image' _ hs, hpre,
    ← Measure.map_apply (hact_meas g) (hφ.measurableSet_image.mpr hs), hm g]

private lemma restrict_eq_smul_of_equivariant_openEmbedding
    {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {φ : G → X} (hφ : IsOpenEmbedding φ)
    {act : G → X → X} (hact_meas : ∀ g, Measurable (act g))
    (hact_inv : ∀ g x, act g⁻¹ (act g x) = x)
    (heq : ∀ g h, act g (φ h) = φ (g * h))
    {ν μ : Measure X} [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    [Measure.IsOpenPosMeasure μ]
    (hν : ∀ g, Measure.map (act g) ν = ν)
    (hμ : ∀ g, Measure.map (act g) μ = μ) :
    ∃ c : ℝ≥0, ν.restrict (Set.range φ) = (c : ℝ≥0∞) • μ.restrict (Set.range φ) := by
  have hme : MeasurableEmbedding φ := hφ.measurableEmbedding
  have hfin_ν : IsFiniteMeasureOnCompacts (Measure.comap φ ν) :=
    IsFiniteMeasureOnCompacts.comap' ν hφ.continuous hme
  have hfin_μ : IsFiniteMeasureOnCompacts (Measure.comap φ μ) :=
    IsFiniteMeasureOnCompacts.comap' μ hφ.continuous hme
  have hinv_ν : Measure.IsMulLeftInvariant (Measure.comap φ ν) :=
    isMulLeftInvariant_comap_of_equivariant hme hact_meas hact_inv heq hν
  have hinv_μ : Measure.IsMulLeftInvariant (Measure.comap φ μ) :=
    isMulLeftInvariant_comap_of_equivariant hme hact_meas hact_inv heq hμ
  have hpos_μ : Measure.IsOpenPosMeasure (Measure.comap φ μ) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [Measure.comap_apply φ hme.injective hme.measurableSet_image' _ hU.measurableSet]
    exact (hφ.isOpenMap U hU).measure_ne_zero μ (hUne.image φ)
  have hhaar_μ : Measure.IsHaarMeasure (Measure.comap φ μ) := ⟨⟩
  let c : ℝ≥0 := Measure.haarScalarFactor (Measure.comap φ ν) (Measure.comap φ μ)
  have hEq : Measure.comap φ ν = (c : ℝ≥0∞) • Measure.comap φ μ := by
    simpa [c] using Measure.isMulLeftInvariant_eq_smul (Measure.comap φ ν) (Measure.comap φ μ)
  refine ⟨c, ?_⟩
  ext t ht
  have hpre_meas : MeasurableSet (φ ⁻¹' t) := hφ.continuous.measurable ht
  have himg : φ '' (φ ⁻¹' t) = t ∩ Set.range φ := Set.image_preimage_eq_inter_range
  rw [Measure.restrict_apply ht, smul_apply, Measure.restrict_apply ht, smul_eq_mul, ← himg]
  have h1 := Measure.comap_apply φ hme.injective hme.measurableSet_image' ν hpre_meas
  have h2 := Measure.comap_apply φ hme.injective hme.measurableSet_image' μ hpre_meas
  rw [← h1, ← h2, hEq, smul_apply, smul_eq_mul]

private lemma restrict_preimage_eq_smul
    {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} {c : ℝ≥0} {U : Set X} (hU : MeasurableSet U)
    {T Tinv : X → X} (hT : Measurable T) (hTinv : Measurable Tinv)
    (hleft : ∀ x, Tinv (T x) = x)
    (hν : Measure.map T ν = ν) (hμ : Measure.map T μ = μ)
    (hres : ν.restrict U = (c : ℝ≥0∞) • μ.restrict U) :
    ν.restrict (T ⁻¹' U) = (c : ℝ≥0∞) • μ.restrict (T ⁻¹' U) := by
  ext t ht
  have hset : T ⁻¹' (Tinv ⁻¹' t ∩ U) = t ∩ T ⁻¹' U := by ext x; simp [hleft x]
  have hmeas_int : MeasurableSet (Tinv ⁻¹' t ∩ U) := (hTinv ht).inter hU
  rw [Measure.restrict_apply ht, smul_apply, Measure.restrict_apply ht, smul_eq_mul, ← hset,
    ← Measure.map_apply hT hmeas_int, hν, ← Measure.map_apply hT hmeas_int, hμ]
  have hcongr := congrArg (fun m : Measure X ↦ m (Tinv ⁻¹' t)) hres
  simpa [Measure.restrict_apply (hTinv ht), smul_apply, smul_eq_mul] using hcongr

private lemma restrict_union_eq_smul
    {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {c : ℝ≥0}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνA : ν.restrict A = (c : ℝ≥0∞) • μ.restrict A)
    (hνB : ν.restrict B = (c : ℝ≥0∞) • μ.restrict B) :
    ν.restrict (A ∪ B) = (c : ℝ≥0∞) • μ.restrict (A ∪ B) := by
  ext t ht
  have hdisj : Disjoint (t ∩ A) (t ∩ (B \ A)) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_self_right
  have hunion : t ∩ (A ∪ B) = (t ∩ A) ∪ (t ∩ (B \ A)) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
  have hdiff : t ∩ (B \ A) = (t \ A) ∩ B := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  have hmeas2 : MeasurableSet (t ∩ (B \ A)) := ht.inter (hB.diff hA)
  rw [Measure.restrict_apply ht, smul_apply, Measure.restrict_apply ht, smul_eq_mul,
    hunion, measure_union hdisj hmeas2, measure_union hdisj hmeas2]
  have h1 : ν (t ∩ A) = (c : ℝ≥0∞) * μ (t ∩ A) := by
    simpa [Measure.restrict_apply ht, smul_apply, smul_eq_mul] using
      congrArg (fun m : Measure X ↦ m t) hνA
  have h2 : ν (t ∩ (B \ A)) = (c : ℝ≥0∞) * μ (t ∩ (B \ A)) := by
    rw [hdiff]
    simpa [Measure.restrict_apply (ht.diff hA), smul_apply, smul_eq_mul] using
      congrArg (fun m : Measure X ↦ m (t \ A)) hνB
  rw [h1, h2, mul_add]

private lemma measure_eq_smul_of_finite_cover
    {X ι : Type*} [MeasurableSpace X] [Finite ι]
    {ν μ : Measure X} {c : ℝ≥0}
    (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hres : ∀ i, ν.restrict (U i) = (c : ℝ≥0∞) • μ.restrict (U i))
    (hν_compl : ν (⋃ i, U i)ᶜ = 0) (hμ_compl : μ (⋃ i, U i)ᶜ = 0) :
    ν = (c : ℝ≥0∞) • μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hS : ∀ S : Finset ι,
      ν.restrict (⋃ i ∈ S, U i) = (c : ℝ≥0∞) • μ.restrict (⋃ i ∈ S, U i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S _ ih =>
      simpa [Finset.set_biUnion_insert] using
        restrict_union_eq_smul (hU a) (Finset.measurableSet_biUnion S fun i _ ↦ hU i) (hres a) ih
  have hfull : ν.restrict (⋃ i, U i) = (c : ℝ≥0∞) • μ.restrict (⋃ i, U i) := by
    simpa using hS Finset.univ
  have hν_ae : ∀ᵐ x ∂ν, x ∈ ⋃ i, U i := by rw [ae_iff]; exact hν_compl
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ ⋃ i, U i := by rw [ae_iff]; exact hμ_compl
  rwa [Measure.restrict_eq_self_of_ae_mem hν_ae,
    Measure.restrict_eq_self_of_ae_mem hμ_ae] at hfull

private lemma continuous_mulVec_sl {d : ℕ} (g : SL(d, ℝ)) :
    Continuous (fun x : Fin d → ℝ ↦ g.val.mulVec x) :=
  (Matrix.toLin' g.val).continuous_of_finiteDimensional

private lemma sl_inv_mulVec {d : ℕ} (g : SL(d, ℝ)) (x : Fin d → ℝ) :
    (g⁻¹).val.mulVec (g.val.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec]
  have h : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [h, Matrix.one_mulVec]

/-- Every matrix in `SL(d, ℝ)` preserves Lebesgue measure on `Fin d → ℝ`. -/
theorem map_mulVec_volume {d : ℕ} (g : SL(d, ℝ)) :
    Measure.map (fun x : Fin d → ℝ ↦ g.val.mulVec x) (volume : Measure (Fin d → ℝ)) = volume := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' g.val
  have hdet : LinearMap.det f = 1 := by simp [f]
  have hf_eq : (fun x : Fin d → ℝ ↦ g.val.mulVec x) = f := by ext x i; rfl
  rw [hf_eq, Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (by rw [hdet]; exact one_ne_zero), hdet]
  simp

/-- The diagonal action of `SL(d, ℝ)` on `(Fin d → ℝ) × (Fin d → ℝ)` preserves product Lebesgue
measure. -/
theorem map_mulVec_prod_volume {d : ℕ} (g : SL(d, ℝ)) :
    Measure.map
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2))
        ((volume : Measure (Fin d → ℝ)).prod volume) =
      (volume : Measure (Fin d → ℝ)).prod volume := by
  have hm : Measurable (fun x : Fin d → ℝ ↦ g.val.mulVec x) := (continuous_mulVec_sl g).measurable
  have h := Measure.map_prod_map (volume : Measure (Fin d → ℝ)) volume hm hm
  rw [map_mulVec_volume g] at h
  exact h.symm

private noncomputable def signedPermSL {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ)
    (hdet : (∏ a : Fin d, ε a) * (Equiv.Perm.sign σ : ℝ) = 1) : SL(d, ℝ) :=
  ⟨Matrix.diagonal ε * (1 : Matrix (Fin d) (Fin d) ℝ).submatrix σ id, by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
    exact hdet⟩

private lemma signedPermSL_mulVec_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ)
    (hdet : (∏ a : Fin d, ε a) * (Equiv.Perm.sign σ : ℝ) = 1) (x : Fin d → ℝ) (a : Fin d) :
    (signedPermSL σ ε hdet).val.mulVec x a = ε a * x (σ a) := by
  simp only [signedPermSL, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ a)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma volume_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (Fin d → ℝ)) ({0} : Set (Fin d → ℝ)) = 0 := by
  have hne : (⊥ : Submodule ℝ (Fin d → ℝ)) ≠ ⊤ := by
    intro h
    have hmem : (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin d → ℝ) ∈
        (⊥ : Submodule ℝ (Fin d → ℝ)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, by omega⟩
    simp at h0
  have hset : ({0} : Set (Fin d → ℝ)) = (⊥ : Submodule ℝ (Fin d → ℝ)) := by ext x; simp
  rw [hset]
  exact Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) (⊥ : Submodule ℝ (Fin d → ℝ)) hne

end ChartAndPatching

/-! ### 2. Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-invariant measures on
$\mathbb{R}^d \setminus \{0\}$ -/

section PuncturedSpace

private structure HalfSpaceChart (d : ℕ) (hd : 2 ≤ d) where
  val : Fin d → ℝ
  pos : 0 < val ⟨0, by omega⟩

private lemma HalfSpaceChart.ext {d : ℕ} {hd : 2 ≤ d} {x y : HalfSpaceChart d hd}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instTopHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    TopologicalSpace (HalfSpaceChart d hd) :=
  TopologicalSpace.induced HalfSpaceChart.val inferInstance

private instance instMeasHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    MeasurableSpace (HalfSpaceChart d hd) :=
  borel (HalfSpaceChart d hd)

private instance instBorelHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    BorelSpace (HalfSpaceChart d hd) :=
  ⟨rfl⟩

private lemma range_halfSpaceChart_val {d : ℕ} {hd : 2 ≤ d} :
    Set.range (HalfSpaceChart.val (d := d) (hd := hd)) =
      {x : Fin d → ℝ | 0 < x ⟨0, by omega⟩} := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.pos, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma isOpenEmbedding_halfSpaceChart_val {d : ℕ} {hd : 2 ≤ d} :
    IsOpenEmbedding (HalfSpaceChart.val (d := d) (hd := hd)) := by
  refine ⟨⟨⟨rfl⟩, fun _ _ h ↦ HalfSpaceChart.ext h⟩, ?_⟩
  rw [range_halfSpaceChart_val]
  exact isOpen_lt continuous_const (continuous_apply _)

private instance instSecondCountableHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    SecondCountableTopology (HalfSpaceChart d hd) :=
  isOpenEmbedding_halfSpaceChart_val.isInducing.secondCountableTopology

private instance instLocallyCompactHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    LocallyCompactSpace (HalfSpaceChart d hd) :=
  isOpenEmbedding_halfSpaceChart_val.locallyCompactSpace

private noncomputable def scale1 {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) : ℝ :=
  (x.val ⟨0, by omega⟩) ^ (-(((d - 1 : ℕ) : ℝ)⁻¹))

private noncomputable def mat1 {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if j = ⟨0, by omega⟩ then x.val i
    else if i = j then scale1 x
    else 0

private lemma det_mat1 {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) : (mat1 x).det = 1 := by
  have hlt : (mat1 x).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by rw [h] at hij'; exact Nat.not_lt_zero i.val hij'
    simp [mat1, hj0, ne_of_lt hij']
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  let i0 : Fin d := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ mat1 x i i) (Finset.mem_univ i0)]
  have hdiag_rest : ∏ i ∈ Finset.univ.erase i0, mat1 x i i = (scale1 x) ^ (d - 1) := by
    have hcongr :
        ∏ i ∈ Finset.univ.erase i0, mat1 x i i = ∏ _i ∈ Finset.univ.erase i0, scale1 x :=
      Finset.prod_congr rfl fun i hi ↦ by simp [mat1, i0, (Finset.mem_erase.mp hi).1]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  rw [hdiag_rest, show mat1 x i0 i0 = x.val i0 by simp [mat1, i0], scale1, ← Real.rpow_natCast,
    ← Real.rpow_mul x.pos.le]
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [neg_mul, inv_mul_cancel₀ hd1, Real.rpow_neg_one, mul_inv_cancel₀ x.pos.ne']

private noncomputable def toSL1 {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) : SL(d, ℝ) :=
  ⟨mat1 x, det_mat1 x⟩

private lemma toSL1_injective {d : ℕ} {hd : 2 ≤ d} :
    Function.Injective (toSL1 (d := d) (hd := hd)) := by
  intro x y hxy
  apply HalfSpaceChart.ext
  ext i
  simpa [toSL1, mat1] using congrArg (fun g : SL(d, ℝ) ↦ g.val i ⟨0, by omega⟩) hxy

private lemma mat1_mulVec_apply {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) (v : Fin d → ℝ)
    (i : Fin d) :
    (mat1 x).mulVec v i =
      if i = ⟨0, by omega⟩ then x.val ⟨0, by omega⟩ * v ⟨0, by omega⟩
      else x.val i * v ⟨0, by omega⟩ + scale1 x * v i := by
  let i0 : Fin d := ⟨0, by omega⟩
  simp only [Matrix.mulVec, dotProduct]
  by_cases hi : i = i0
  · subst hi
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i0]
    · simp [mat1, i0]
    · intro j _ hj; simp [mat1, i0, hj, Ne.symm hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have htail : ∑ j ∈ Finset.univ.erase i0, mat1 x i j * v j = mat1 x i i * v i := by
      rw [Finset.sum_eq_single i]
      · intro j hj hji; simp [mat1, i0, (Finset.mem_erase.mp hj).1, Ne.symm hji]
      · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).elim
    rw [htail]
    simp [mat1, i0, hi]

private noncomputable instance instOneHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    One (HalfSpaceChart d hd) where
  one := ⟨Pi.single ⟨0, by omega⟩ 1, by simp⟩

private noncomputable instance instMulHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    Mul (HalfSpaceChart d hd) where
  mul x y := ⟨(mat1 x).mulVec y.val, by
    rw [mat1_mulVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact mul_pos x.pos y.pos⟩

private noncomputable instance instInvHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    Inv (HalfSpaceChart d hd) where
  inv x := ⟨fun i ↦
    if i = ⟨0, by omega⟩ then (x.val ⟨0, by omega⟩)⁻¹
    else -((scale1 x)⁻¹ * (x.val ⟨0, by omega⟩)⁻¹) * x.val i,
    by simpa using inv_pos.mpr x.pos⟩

private lemma halfSpace_one_val {d : ℕ} {hd : 2 ≤ d} :
    (1 : HalfSpaceChart d hd).val = Pi.single ⟨0, by omega⟩ 1 := rfl

private lemma halfSpace_mul_val {d : ℕ} {hd : 2 ≤ d} (x y : HalfSpaceChart d hd) :
    (x * y).val = (mat1 x).mulVec y.val := rfl

private lemma halfSpace_inv_val {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) (i : Fin d) :
    x⁻¹.val i =
      if i = ⟨0, by omega⟩ then (x.val ⟨0, by omega⟩)⁻¹
      else -((scale1 x)⁻¹ * (x.val ⟨0, by omega⟩)⁻¹) * x.val i := rfl

private lemma toSL1_one {d : ℕ} {hd : 2 ≤ d} :
    toSL1 (1 : HalfSpaceChart d hd) = 1 := by
  ext i j
  let i0 : Fin d := ⟨0, by omega⟩
  by_cases hj : j = i0
  · subst hj; simp [toSL1, mat1, halfSpace_one_val, i0, Pi.single_apply, Matrix.one_apply]
  · simp [toSL1, mat1, halfSpace_one_val, scale1, i0, hj, Matrix.one_apply]

private lemma toSL1_mul {d : ℕ} {hd : 2 ≤ d} (x y : HalfSpaceChart d hd) :
    toSL1 (x * y) = toSL1 x * toSL1 y := by
  ext i j
  let i0 : Fin d := ⟨0, by omega⟩
  change mat1 (x * y) i j = (mat1 x * mat1 y) i j
  by_cases hj : j = i0
  · subst hj
    simp only [mat1, halfSpace_mul_val, i0, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hij : i = j
      · subst hij
        have hpos_xy : (x * y).val i0 = x.val i0 * y.val i0 := by
          simpa [halfSpace_mul_val, i0] using mat1_mulVec_apply x y.val i0
        simp only [mat1, i0, hj, ↓reduceIte, Matrix.of_apply, scale1, hpos_xy]
        exact Real.mul_rpow x.pos.le y.pos.le
      · simp [mat1, i0, hj, hij]
    · intro k _ hkj; simp [mat1, i0, hj, hkj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma halfSpace_mul_inv_right {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) :
    x * x⁻¹ = 1 := by
  apply HalfSpaceChart.ext
  ext i
  let i0 : Fin d := ⟨0, by omega⟩
  have hrx : x.val i0 ≠ 0 := x.pos.ne'
  have hsx : scale1 x ≠ 0 := (Real.rpow_pos_of_pos x.pos _).ne'
  change (mat1 x).mulVec x⁻¹.val i = (Pi.single i0 (1 : ℝ) : Fin d → ℝ) i
  rw [mat1_mulVec_apply]
  by_cases hi : i = i0
  · subst hi; simp [halfSpace_inv_val, i0, mul_inv_cancel₀ hrx]
  · simp only [hi, ↓reduceIte, halfSpace_inv_val, i0, Pi.single_eq_of_ne hi]
    field_simp [hrx, hsx]
    ring

private lemma toSL1_inv {d : ℕ} {hd : 2 ≤ d} (x : HalfSpaceChart d hd) :
    toSL1 x⁻¹ = (toSL1 x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← toSL1_mul, halfSpace_mul_inv_right, toSL1_one])

private noncomputable instance instGroupHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    Group (HalfSpaceChart d hd) where
  mul_assoc x y z := toSL1_injective (by simp [toSL1_mul, mul_assoc])
  one_mul x := toSL1_injective (by simp [toSL1_mul, toSL1_one])
  mul_one x := toSL1_injective (by simp [toSL1_mul, toSL1_one])
  inv_mul_cancel x := toSL1_injective (by simp [toSL1_mul, toSL1_inv, toSL1_one])

private lemma continuous_toSL1 {d : ℕ} {hd : 2 ≤ d} :
    Continuous (toSL1 (d := d) (hd := hd)) := by
  have hval : Continuous (HalfSpaceChart.val (d := d) (hd := hd)) :=
    isOpenEmbedding_halfSpaceChart_val.continuous
  have hscale : Continuous (scale1 (d := d) (hd := hd)) :=
    ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp hval).rpow_const fun x ↦ Or.inl x.pos.ne'
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  change Continuous fun x : HalfSpaceChart d hd ↦ mat1 x i j
  simp only [mat1, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply i).comp hval
  · exact hscale
  · exact continuous_const

private instance instTopologicalGroupHalfSpaceChart {d : ℕ} {hd : 2 ≤ d} :
    IsTopologicalGroup (HalfSpaceChart d hd) where
  continuous_mul := by
    rw [isOpenEmbedding_halfSpaceChart_val.isInducing.continuous_iff]
    refine continuous_pi fun i ↦ ?_
    refine ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp
      (Matrix.SpecialLinearGroup.continuous_apply _
        ((continuous_toSL1.comp continuous_fst).mul
          (continuous_toSL1.comp continuous_snd)) i)).congr fun p ↦ ?_
    change (toSL1 p.1 * toSL1 p.2).val i ⟨0, by omega⟩ = (p.1 * p.2).val i
    rw [← toSL1_mul]; simp [toSL1, mat1]
  continuous_inv := by
    rw [isOpenEmbedding_halfSpaceChart_val.isInducing.continuous_iff]
    refine continuous_pi fun i ↦ ?_
    refine ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ continuous_toSL1.inv i)).congr fun x ↦ ?_
    change (toSL1 x)⁻¹.val i ⟨0, by omega⟩ = x⁻¹.val i
    rw [← toSL1_inv]; simp [toSL1, mat1]

/-- Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-invariant measures on
$\mathbb{R}^d \setminus \{0\}$ for $d \ge 2$: every Borel measure on `Fin d → ℝ` that vanishes on
`{0}`, is finite on closed balls, and is invariant under the linear action of `SL(d, ℝ)` is a
nonnegative scalar multiple of Lebesgue measure. -/
theorem slInvariant_measure_eq_smul_volume_punctured {d : ℕ} (hd : 2 ≤ d)
    (ν : Measure (Fin d → ℝ))
    (hzero : ν ({0} : Set (Fin d → ℝ)) = 0)
    (hfin : ∀ R : ℝ, 0 < R → ν (Metric.closedBall 0 R) < ⊤)
    (hinv : ∀ g : SL(d, ℝ), Measure.map (fun x ↦ g.val.mulVec x) ν = ν) :
    ∃ c : ℝ≥0, ν = (c : ℝ≥0∞) • (volume : Measure (Fin d → ℝ)) := by
  have hfin_comp : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
    have hRpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hsub : K ⊆ Metric.closedBall 0 (max R 1) :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
    exact (measure_mono hsub).trans_lt (hfin (max R 1) hRpos)
  obtain ⟨c, hc⟩ := restrict_eq_smul_of_equivariant_openEmbedding
    (φ := HalfSpaceChart.val (d := d) (hd := hd))
    isOpenEmbedding_halfSpaceChart_val
    (act := fun g x ↦ (toSL1 g).val.mulVec x)
    (fun g ↦ (continuous_mulVec_sl (toSL1 g)).measurable)
    (fun g x ↦ by rw [toSL1_inv]; exact sl_inv_mulVec (toSL1 g) x)
    (fun _ _ ↦ rfl)
    (fun g ↦ hinv (toSL1 g))
    (fun g ↦ map_mulVec_volume (toSL1 g))
  rw [range_halfSpaceChart_val] at hc
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let U : Fin d × Bool → Set (Fin d → ℝ) := fun k ↦
    {x | 0 < (if k.2 then (1 : ℝ) else -1) * x k.1}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply k.1))
  have hU_res : ∀ k,
      ν.restrict (U k) = (c : ℝ≥0∞) • (volume : Measure (Fin d → ℝ)).restrict (U k) := by
    intro ⟨i, s⟩
    let σ : Equiv.Perm (Fin d) := Equiv.swap i0 i
    let sgn : ℝ := if s then 1 else -1
    have hsgn2 : sgn * sgn = 1 := by cases s <;> norm_num [sgn]
    let ε : Fin d → ℝ := fun a ↦
      if a = i0 then sgn else if a = i1 then (Equiv.Perm.sign σ : ℝ) * sgn else 1
    have hprod_ε : (∏ a : Fin d, ε a) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      have h1 : ∏ a : Fin d, ε a = ε i0 * ε i1 := by
        rw [← Finset.mul_prod_erase Finset.univ ε (Finset.mem_univ i0)]
        congr 1
        rw [Finset.prod_eq_single i1]
        · intro a ha hai1; simp [ε, (Finset.mem_erase.mp ha).1, hai1]
        · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).elim
      have hsig2 : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [h1, show ε i0 = sgn by simp [ε],
        show ε i1 = (Equiv.Perm.sign σ : ℝ) * sgn by simp [ε, hi01.symm]]
      calc
        sgn * ((Equiv.Perm.sign σ : ℝ) * sgn) * (Equiv.Perm.sign σ : ℝ) =
            (sgn * sgn) * ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) := by ring
        _ = 1 := by rw [hsgn2, hsig2, mul_one]
    let g : SL(d, ℝ) := signedPermSL σ ε hprod_ε
    have hpre : (fun x : Fin d → ℝ ↦ g.val.mulVec x) ⁻¹' {x | 0 < x i0} = U (i, s) := by
      ext x
      change 0 < (signedPermSL σ ε hprod_ε).val.mulVec x i0 ↔ 0 < sgn * x i
      rw [signedPermSL_mulVec_apply]
      simp [ε, σ]
    rw [← hpre]
    exact restrict_preimage_eq_smul
      (isOpen_lt continuous_const (continuous_apply i0)).measurableSet
      (continuous_mulVec_sl g).measurable
      (continuous_mulVec_sl g⁻¹).measurable
      (sl_inv_mulVec g)
      (hinv g) (map_mulVec_volume g) hc
  have hcover : (⋃ k, U k)ᶜ = ({0} : Set (Fin d → ℝ)) := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, U, Set.mem_ofPred_eq]
    constructor
    · intro hx
      ext i
      rw [Pi.zero_apply]
      have hpos : ¬ (0 < (1 : ℝ) * x i) := fun h ↦ hx ⟨(i, true), by simpa using h⟩
      have hneg : ¬ (0 < (-1 : ℝ) * x i) := fun h ↦ hx ⟨(i, false), by simpa using h⟩
      linarith
    · rintro rfl ⟨⟨i, s⟩, hs⟩
      simp at hs
  refine ⟨c, measure_eq_smul_of_finite_cover U (fun k ↦ (hU_open k).measurableSet) hU_res ?_ ?_⟩
  · rw [hcover]; exact hzero
  · rw [hcover]; exact volume_singleton_zero_eq_zero (by omega)

end PuncturedSpace

/-! ### 3. Linearly independent pairs and uniqueness on $\mathbb{R}^d \times \mathbb{R}^d$ -/

section IndepPairs

/-- The set of pairs `(x, y)` in `(Fin d → ℝ) × (Fin d → ℝ)` that are linearly independent over
`ℝ`. -/
def indepPairSet (d : ℕ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {p | LinearIndependent ℝ ![p.1, p.2]}

/-- Definitional expansion of `indepPairSet`. -/
theorem indepPairSet_def (d : ℕ) :
    indepPairSet d = {p : (Fin d → ℝ) × (Fin d → ℝ) | LinearIndependent ℝ ![p.1, p.2]} := by
  rw [indepPairSet]

/-- Membership characterization for `indepPairSet`. -/
@[simp, grind =]
theorem mem_indepPairSet_iff {d : ℕ} {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ indepPairSet d ↔ LinearIndependent ℝ ![p.1, p.2] := by
  rw [indepPairSet_def]; rfl

/-- Two vectors in `Fin d → ℝ` are linearly independent over `ℝ` if and only if some $2 \times 2$
minor `x i * y j - x j * y i` is nonzero. -/
theorem linearIndependent_pair_iff_exists_minor_ne_zero {d : ℕ} (x y : Fin d → ℝ) :
    LinearIndependent ℝ ![x, y] ↔ ∃ i j : Fin d, x i * y j - x j * y i ≠ 0 := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hy0, hno⟩
    by_contra hall
    push Not at hall
    have hyne : ∃ j0 : Fin d, y j0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hy0 (funext h)
    obtain ⟨j0, hj0⟩ := hyne
    refine hno (x j0 / y j0) ?_
    ext i
    have hmul : x i * y j0 = x j0 * y i := sub_eq_zero.mp (hall i j0)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hj0]
    linarith
  · rintro ⟨i, j, hne⟩
    refine ⟨fun hy0 ↦ hne (by subst hy0; simp), fun a ha ↦ hne ?_⟩
    have hi : a * y i = x i := by simpa using congrFun ha i
    have hj : a * y j = x j := by simpa using congrFun ha j
    rw [← hi, ← hj]
    ring

/-- The set `indepPairSet d` of linearly independent pairs in `(Fin d → ℝ) × (Fin d → ℝ)` is
open. -/
theorem isOpen_indepPairSet (d : ℕ) : IsOpen (indepPairSet d) := by
  have heq :
      indepPairSet d =
        ⋃ i : Fin d, ⋃ j : Fin d,
          {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 i * p.2 j - p.1 j * p.2 i ≠ 0} := by
    ext ⟨x, y⟩
    simp [mem_indepPairSet_iff, linearIndependent_pair_iff_exists_minor_ne_zero]
  rw [heq]
  refine isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_ne.preimage ?_
  exact (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)).sub
    (((continuous_apply j).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd))

/-- For $d \ge 2$, the complement of `indepPairSet d` has product Lebesgue measure zero. -/
theorem volume_compl_indepPairSet_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ((volume : Measure (Fin d → ℝ)).prod volume) (indepPairSet d)ᶜ = 0 := by
  rw [Measure.prod_apply (isOpen_indepPairSet d).isClosed_compl.measurableSet]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (isOpen_indepPairSet d).isClosed_compl.measurableSet)).mpr ?_
  have hae : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ≠ 0 := by
    rw [ae_iff]
    simpa using volume_singleton_zero_eq_zero (d := d) (by omega)
  filter_upwards [hae] with x hx
  have hsub : Prod.mk x ⁻¹' (indepPairSet d)ᶜ ⊆
      (Submodule.span ℝ ({x} : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    intro y hy
    simp only [Set.mem_preimage, mem_compl_iff, mem_indepPairSet_iff,
      linearIndependent_pair_iff_exists_minor_ne_zero] at hy
    push Not at hy
    have hxne : ∃ i0 : Fin d, x i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i0, hi0⟩ := hxne
    have hy_eq : y = (y i0 / x i0) • x := by
      ext j
      have hmul : x i0 * y j = x j * y i0 := sub_eq_zero.mp (hy i0 j)
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hi0]
      linarith
    rw [hy_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hne_top : Submodule.span ℝ ({x} : Set (Fin d → ℝ)) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin d → ℝ))) = 1 :=
      finrank_span_singleton hx
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  exact measure_mono_null hsub
    (Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) _ hne_top)

private structure IndepPairChart (d : ℕ) (hd : 3 ≤ d) where
  val : (Fin d → ℝ) × (Fin d → ℝ)
  pos : 0 < val.1 (⟨0, by omega⟩ : Fin d) * val.2 (⟨1, by omega⟩ : Fin d) -
            val.1 (⟨1, by omega⟩ : Fin d) * val.2 (⟨0, by omega⟩ : Fin d)

private lemma IndepPairChart.ext {d : ℕ} {hd : 3 ≤ d} {p q : IndepPairChart d hd}
    (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

private instance instTopIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    TopologicalSpace (IndepPairChart d hd) :=
  TopologicalSpace.induced IndepPairChart.val inferInstance

private instance instMeasIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    MeasurableSpace (IndepPairChart d hd) :=
  borel (IndepPairChart d hd)

private instance instBorelIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    BorelSpace (IndepPairChart d hd) :=
  ⟨rfl⟩

private lemma range_indepPairChart_val {d : ℕ} {hd : 3 ≤ d} :
    Set.range (IndepPairChart.val (d := d) (hd := hd)) =
      {p : (Fin d → ℝ) × (Fin d → ℝ) |
        0 < p.1 (⟨0, by omega⟩ : Fin d) * p.2 (⟨1, by omega⟩ : Fin d) -
            p.1 (⟨1, by omega⟩ : Fin d) * p.2 (⟨0, by omega⟩ : Fin d)} := by
  ext p
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.pos, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

private lemma isOpenEmbedding_indepPairChart_val {d : ℕ} {hd : 3 ≤ d} :
    IsOpenEmbedding (IndepPairChart.val (d := d) (hd := hd)) := by
  refine ⟨⟨⟨rfl⟩, fun _ _ h ↦ IndepPairChart.ext h⟩, ?_⟩
  rw [range_indepPairChart_val]
  refine isOpen_lt continuous_const ?_
  exact (((continuous_apply (⟨0, by omega⟩ : Fin d)).comp continuous_fst).mul
      ((continuous_apply (⟨1, by omega⟩ : Fin d)).comp continuous_snd)).sub
    (((continuous_apply (⟨1, by omega⟩ : Fin d)).comp continuous_fst).mul
      ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp continuous_snd))

private instance instSecondCountableIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    SecondCountableTopology (IndepPairChart d hd) :=
  isOpenEmbedding_indepPairChart_val.isInducing.secondCountableTopology

private instance instLocallyCompactIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    LocallyCompactSpace (IndepPairChart d hd) :=
  isOpenEmbedding_indepPairChart_val.locallyCompactSpace

private def det2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) : ℝ :=
  p.val.1 (⟨0, by omega⟩ : Fin d) * p.val.2 (⟨1, by omega⟩ : Fin d) -
  p.val.1 (⟨1, by omega⟩ : Fin d) * p.val.2 (⟨0, by omega⟩ : Fin d)

private noncomputable def scale2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) : ℝ :=
  (det2 p) ^ (-(((d - 2 : ℕ) : ℝ)⁻¹))

private noncomputable def mat2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if j = (⟨0, by omega⟩ : Fin d) then p.val.1 i
    else if j = (⟨1, by omega⟩ : Fin d) then p.val.2 i
    else if i = j then scale2 p
    else 0

private lemma det_mat2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) : (mat2 p).det = 1 := by
  let e : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (d - 2) = d))
  have he0 : e (Sum.inl 0) = (⟨0, by omega⟩ : Fin d) := by ext; simp [e]
  have he1 : e (Sum.inl 1) = (⟨1, by omega⟩ : Fin d) := by ext; simp [e]
  have her_ne0 : ∀ k : Fin (d - 2), e (Sum.inr k) ≠ (⟨0, by omega⟩ : Fin d) := fun k h ↦ by
    have := congrArg Fin.val h; simp [e] at this
  have her_ne1 : ∀ k : Fin (d - 2), e (Sum.inr k) ≠ (⟨1, by omega⟩ : Fin d) := fun k h ↦ by
    have := congrArg Fin.val h; simp [e] at this; omega
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![p.val.1 ⟨0, by omega⟩, p.val.2 ⟨0, by omega⟩;
       p.val.1 ⟨1, by omega⟩, p.val.2 ⟨1, by omega⟩]
  let C : Matrix (Fin (d - 2)) (Fin 2) ℝ :=
    Matrix.of fun k b ↦ mat2 p (e (Sum.inr k)) (e (Sum.inl b))
  let D : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ := scale2 p • 1
  have hblocks :
      Matrix.reindex e.symm e.symm (mat2 p) = Matrix.fromBlocks A 0 C D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a <;> fin_cases b <;>
        simp [Matrix.reindex_apply, Matrix.fromBlocks, A, mat2, he0, he1]
    · have hne : e (Sum.inl a) ≠ e (Sum.inr b) := e.injective.ne (by simp)
      simp [Matrix.reindex_apply, Matrix.fromBlocks, mat2, her_ne0 b, her_ne1 b, hne]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, C]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, D, mat2, her_ne0 b, her_ne1 b,
        e.injective.eq_iff, Matrix.one_apply]
  rw [← Matrix.det_reindex_self e.symm (mat2 p), hblocks, Matrix.det_fromBlocks_zero₁₂]
  have hdetA : A.det = det2 p := by simp [A, det2, Matrix.det_fin_two]; ring
  have hdetD : D.det = (scale2 p) ^ (d - 2) := by simp [D, Fintype.card_fin]
  have hpos : 0 < det2 p := p.pos
  rw [hdetA, hdetD, scale2, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  have hd2 : ((d - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [neg_mul, inv_mul_cancel₀ hd2, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne']

private noncomputable def toSL2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) : SL(d, ℝ) :=
  ⟨mat2 p, det_mat2 p⟩

private lemma toSL2_injective {d : ℕ} {hd : 3 ≤ d} :
    Function.Injective (toSL2 (d := d) (hd := hd)) := by
  intro p q hpq
  apply IndepPairChart.ext
  ext i
  · simpa [toSL2, mat2] using congrArg (fun g : SL(d, ℝ) ↦ g.val i ⟨0, by omega⟩) hpq
  · have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun he ↦ by
      have := congrArg Fin.val he; simp at this
    simpa [toSL2, mat2, h10] using congrArg (fun g : SL(d, ℝ) ↦ g.val i ⟨1, by omega⟩) hpq

private lemma mat2_mulVec_apply {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) (v : Fin d → ℝ)
    (i : Fin d) :
    (mat2 p).mulVec v i =
      if i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ then
        p.val.1 i * v ⟨0, by omega⟩ + p.val.2 i * v ⟨1, by omega⟩
      else
        p.val.1 i * v ⟨0, by omega⟩ + p.val.2 i * v ⟨1, by omega⟩ + scale2 p * v i := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
    show mat2 p i i0 = p.val.1 i by simp [mat2, i0],
    show mat2 p i i1 = p.val.2 i by simp [mat2, i0, i1, h10], ← add_assoc]
  by_cases hi : i = i0 ∨ i = i1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, mat2 p i j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hij : i ≠ j := by rcases hi with rfl | rfl <;> [exact hj0.symm; exact hj1.symm]
      simp [mat2, i0, i1, hj0, hj1, hij]
    rw [hrest, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    push Not at hi
    have hmem : i ∈ (Finset.univ.erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨hi.2, Finset.mem_erase.mpr ⟨hi.1, Finset.mem_univ i⟩⟩
    rw [Finset.sum_eq_single i]
    · simp [mat2, i0, i1, hi.1, hi.2]
    · intro j hj hji
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [mat2, i0, i1, hj0, hj1, Ne.symm hji]
    · intro h; exact (h hmem).elim

private noncomputable instance instOneIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    One (IndepPairChart d hd) where
  one := ⟨(Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1), by
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [h01, h01.symm]⟩

private noncomputable instance instMulIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    Mul (IndepPairChart d hd) where
  mul p q := ⟨((mat2 p).mulVec q.val.1, (mat2 p).mulVec q.val.2), by
    have h01 :
        (mat2 p).mulVec q.val.1 ⟨0, by omega⟩ * (mat2 p).mulVec q.val.2 ⟨1, by omega⟩ -
        (mat2 p).mulVec q.val.1 ⟨1, by omega⟩ * (mat2 p).mulVec q.val.2 ⟨0, by omega⟩ =
        det2 p * det2 q := by
      simp only [mat2_mulVec_apply, true_or, or_true, ↓reduceIte, det2]
      ring
    rw [h01]
    exact mul_pos p.pos q.pos⟩

private noncomputable instance instInvIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    Inv (IndepPairChart d hd) where
  inv p :=
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let δ : ℝ := det2 p
    let s : ℝ := scale2 p
    let x0 : ℝ := δ⁻¹ * p.val.2 i1
    let x1 : ℝ := -(δ⁻¹ * p.val.1 i1)
    let y0 : ℝ := -(δ⁻¹ * p.val.2 i0)
    let y1 : ℝ := δ⁻¹ * p.val.1 i0
    ⟨(fun i ↦
        if i = i0 then x0 else if i = i1 then x1
        else -(s⁻¹ * (p.val.1 i * x0 + p.val.2 i * x1)),
      fun i ↦
        if i = i0 then y0 else if i = i1 then y1
        else -(s⁻¹ * (p.val.1 i * y0 + p.val.2 i * y1))), by
      have h10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
      have hδpos : 0 < δ := p.pos
      have hdet : x0 * y1 - x1 * y0 = δ⁻¹ := by
        have hδ : δ ≠ 0 := hδpos.ne'
        dsimp only [x0, x1, y0, y1]
        have hsub : p.val.1 i0 * p.val.2 i1 - p.val.1 i1 * p.val.2 i0 = δ := rfl
        field_simp [hδ]
        linarith
      simpa [i0, i1, h10, hdet] using inv_pos.mpr hδpos⟩

private lemma indepPair_one_val {d : ℕ} {hd : 3 ≤ d} :
    (1 : IndepPairChart d hd).val = (Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1) :=
  rfl

private lemma indepPair_mul_val {d : ℕ} {hd : 3 ≤ d} (p q : IndepPairChart d hd) :
    (p * q).val = ((mat2 p).mulVec q.val.1, (mat2 p).mulVec q.val.2) :=
  rfl

private lemma indepPair_inv_val1 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) (i : Fin d) :
    p⁻¹.val.1 i =
      if i = ⟨0, by omega⟩ then (det2 p)⁻¹ * p.val.2 ⟨1, by omega⟩
      else if i = ⟨1, by omega⟩ then -((det2 p)⁻¹ * p.val.1 ⟨1, by omega⟩)
      else -((scale2 p)⁻¹ * (p.val.1 i * ((det2 p)⁻¹ * p.val.2 ⟨1, by omega⟩) +
        p.val.2 i * -((det2 p)⁻¹ * p.val.1 ⟨1, by omega⟩))) :=
  rfl

private lemma indepPair_inv_val2 {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) (i : Fin d) :
    p⁻¹.val.2 i =
      if i = ⟨0, by omega⟩ then -((det2 p)⁻¹ * p.val.2 ⟨0, by omega⟩)
      else if i = ⟨1, by omega⟩ then (det2 p)⁻¹ * p.val.1 ⟨0, by omega⟩
      else -((scale2 p)⁻¹ * (p.val.1 i * -((det2 p)⁻¹ * p.val.2 ⟨0, by omega⟩) +
        p.val.2 i * ((det2 p)⁻¹ * p.val.1 ⟨0, by omega⟩))) :=
  rfl

private lemma toSL2_one {d : ℕ} {hd : 3 ≤ d} :
    toSL2 (1 : IndepPairChart d hd) = 1 := by
  ext i j
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hdet1 : det2 (1 : IndepPairChart d hd) = 1 := by
    simp [det2, indepPair_one_val, i0, i1, h01, h01.symm]
  by_cases hj0 : j = i0
  · subst hj0; simp [toSL2, mat2, indepPair_one_val, i0, Pi.single_apply, Matrix.one_apply]
  · by_cases hj1 : j = i1
    · subst hj1
      simp [toSL2, mat2, indepPair_one_val, i0, i1, hj0, Pi.single_apply, Matrix.one_apply]
    · simp [toSL2, mat2, scale2, hdet1, i0, i1, hj0, hj1, Matrix.one_apply]

private lemma toSL2_mul {d : ℕ} {hd : 3 ≤ d} (p q : IndepPairChart d hd) :
    toSL2 (p * q) = toSL2 p * toSL2 q := by
  ext i j
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  change mat2 (p * q) i j = (mat2 p * mat2 q) i j
  by_cases hj0 : j = i0
  · subst hj0
    simp only [mat2, indepPair_mul_val, i0, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
  · by_cases hj1 : j = i1
    · subst hj1
      simp only [mat2, indepPair_mul_val, i0, i1, h10, ↓reduceIte, Matrix.mul_apply,
        Matrix.of_apply, Matrix.mulVec, dotProduct]
    · simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst hij
          have hdet_mul : det2 (p * q) = det2 p * det2 q := by
            simp only [det2, indepPair_mul_val, mat2_mulVec_apply, true_or, or_true, ↓reduceIte]
            ring
          simp only [mat2, i0, i1, hj0, hj1, ↓reduceIte, Matrix.of_apply, scale2, hdet_mul]
          exact Real.mul_rpow p.pos.le q.pos.le
        · simp [mat2, i0, i1, hj0, hj1, hij]
      · intro k _ hkj; simp [mat2, i0, i1, hj0, hj1, hkj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma indepPair_mul_inv_right {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) :
    p * p⁻¹ = 1 := by
  apply IndepPairChart.ext
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hδ : det2 p ≠ 0 := p.pos.ne'
  have hs : scale2 p ≠ 0 := (Real.rpow_pos_of_pos p.pos _).ne'
  have hdet_eq : p.val.1 i0 * p.val.2 i1 - p.val.1 i1 * p.val.2 i0 = det2 p := rfl
  ext i
  · change (mat2 p).mulVec p⁻¹.val.1 i = (Pi.single i0 (1 : ℝ) : Fin d → ℝ) i
    rw [mat2_mulVec_apply]
    by_cases hi0 : i = i0
    · subst hi0
      simp only [true_or, ↓reduceIte, indepPair_inv_val1, i0, i1, h10, Pi.single_eq_same]
      field_simp [hδ]; linarith
    · by_cases hi1 : i = i1
      · subst hi1
        simp only [or_true, ↓reduceIte, indepPair_inv_val1, i0, i1, h10, Pi.single_eq_of_ne h10]
        field_simp [hδ]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> contradiction]
        simp only [indepPair_inv_val1, i0, i1, h10, hi0, hi1, ↓reduceIte, Pi.single_eq_of_ne hi0]
        field_simp [hs]; ring
  · change (mat2 p).mulVec p⁻¹.val.2 i = (Pi.single i1 (1 : ℝ) : Fin d → ℝ) i
    rw [mat2_mulVec_apply]
    by_cases hi0 : i = i0
    · subst hi0
      simp only [true_or, ↓reduceIte, indepPair_inv_val2, i0, i1, h10,
        Pi.single_eq_of_ne h10.symm]
      field_simp [hδ]; ring
    · by_cases hi1 : i = i1
      · subst hi1
        simp only [or_true, ↓reduceIte, indepPair_inv_val2, i0, i1, h10, Pi.single_eq_same]
        field_simp [hδ]; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> contradiction]
        simp only [indepPair_inv_val2, i0, i1, h10, hi0, hi1, ↓reduceIte, Pi.single_eq_of_ne hi1]
        field_simp [hs]; ring

private lemma toSL2_inv {d : ℕ} {hd : 3 ≤ d} (p : IndepPairChart d hd) :
    toSL2 p⁻¹ = (toSL2 p)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← toSL2_mul, indepPair_mul_inv_right, toSL2_one])

private noncomputable instance instGroupIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    Group (IndepPairChart d hd) where
  mul_assoc p q r := toSL2_injective (by simp [toSL2_mul, mul_assoc])
  one_mul p := toSL2_injective (by simp [toSL2_mul, toSL2_one])
  mul_one p := toSL2_injective (by simp [toSL2_mul, toSL2_one])
  inv_mul_cancel p := toSL2_injective (by simp [toSL2_mul, toSL2_inv, toSL2_one])

private lemma continuous_toSL2 {d : ℕ} {hd : 3 ≤ d} :
    Continuous (toSL2 (d := d) (hd := hd)) := by
  have hval : Continuous (IndepPairChart.val (d := d) (hd := hd)) :=
    isOpenEmbedding_indepPairChart_val.continuous
  have hf1 : ∀ i, Continuous fun p : IndepPairChart d hd ↦ p.val.1 i := fun i ↦
    (continuous_apply i).comp (continuous_fst.comp hval)
  have hf2 : ∀ i, Continuous fun p : IndepPairChart d hd ↦ p.val.2 i := fun i ↦
    (continuous_apply i).comp (continuous_snd.comp hval)
  have hdet : Continuous (det2 (d := d) (hd := hd)) :=
    ((hf1 ⟨0, by omega⟩).mul (hf2 ⟨1, by omega⟩)).sub
      ((hf1 ⟨1, by omega⟩).mul (hf2 ⟨0, by omega⟩))
  have hscale : Continuous (scale2 (d := d) (hd := hd)) :=
    hdet.rpow_const fun p ↦ Or.inl p.pos.ne'
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  change Continuous fun p : IndepPairChart d hd ↦ mat2 p i j
  simp only [mat2, Matrix.of_apply]
  split_ifs
  · exact hf1 i
  · exact hf2 i
  · exact hscale
  · exact continuous_const

private instance instTopologicalGroupIndepPairChart {d : ℕ} {hd : 3 ≤ d} :
    IsTopologicalGroup (IndepPairChart d hd) where
  continuous_mul := by
    rw [isOpenEmbedding_indepPairChart_val.isInducing.continuous_iff]
    have hmul : Continuous fun pq : IndepPairChart d hd × IndepPairChart d hd ↦
        toSL2 pq.1 * toSL2 pq.2 :=
      (continuous_toSL2.comp continuous_fst).mul (continuous_toSL2.comp continuous_snd)
    have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · refine ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ hmul i)).congr fun pq ↦ ?_
      change (toSL2 pq.1 * toSL2 pq.2).val i ⟨0, by omega⟩ = (pq.1 * pq.2).val.1 i
      rw [← toSL2_mul]; simp [toSL2, mat2]
    · refine ((continuous_apply (⟨1, by omega⟩ : Fin d)).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ hmul i)).congr fun pq ↦ ?_
      change (toSL2 pq.1 * toSL2 pq.2).val i ⟨1, by omega⟩ = (pq.1 * pq.2).val.2 i
      rw [← toSL2_mul]; simp [toSL2, mat2, h10]
  continuous_inv := by
    rw [isOpenEmbedding_indepPairChart_val.isInducing.continuous_iff]
    have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · refine ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ continuous_toSL2.inv i)).congr fun p ↦ ?_
      change (toSL2 p)⁻¹.val i ⟨0, by omega⟩ = p⁻¹.val.1 i
      rw [← toSL2_inv]; simp [toSL2, mat2]
    · refine ((continuous_apply (⟨1, by omega⟩ : Fin d)).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ continuous_toSL2.inv i)).congr fun p ↦ ?_
      change (toSL2 p)⁻¹.val i ⟨1, by omega⟩ = p⁻¹.val.2 i
      rw [← toSL2_inv]; simp [toSL2, mat2, h10]

/-- Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-invariant measures on linearly independent pairs in
$\mathbb{R}^d \times \mathbb{R}^d$ for $d \ge 3$: every Borel measure on
`(Fin d → ℝ) × (Fin d → ℝ)` supported on `indepPairSet d`, finite on products of closed balls,
and invariant under the diagonal action of `SL(d, ℝ)` is a nonnegative scalar multiple of product
Lebesgue measure. -/
theorem slInvariant_measure_eq_smul_volume_indepPairs {d : ℕ} (hd : 3 ≤ d)
    (ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
    (hsupp : ν (indepPairSet d)ᶜ = 0)
    (hfin : ∀ R : ℝ, 0 < R → ν (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) < ⊤)
    (hinv : ∀ g : SL(d, ℝ),
      Measure.map
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) ν = ν) :
    ∃ c : ℝ≥0, ν = (c : ℝ≥0∞) • ((volume : Measure (Fin d → ℝ)).prod volume) := by
  have hfin_comp : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨R₁, hR₁⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : Fin d → ℝ)
    obtain ⟨R₂, hR₂⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : Fin d → ℝ)
    let R : ℝ := max 1 (max R₁ R₂)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsub : K ⊆ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R := fun p hp ↦
      ⟨Metric.closedBall_subset_closedBall
        ((le_max_left R₁ R₂).trans (le_max_right 1 _)) (hR₁ ⟨p, hp, rfl⟩),
       Metric.closedBall_subset_closedBall
        ((le_max_right R₁ R₂).trans (le_max_right 1 _)) (hR₂ ⟨p, hp, rfl⟩)⟩
    exact (measure_mono hsub).trans_lt (hfin R hRpos)
  let μ₀ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ))
  have hvol_eq : μ₀ = (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) :=
    (Measure.volume_eq_prod (Fin d → ℝ) (Fin d → ℝ)).symm
  have hfin_vol : IsFiniteMeasureOnCompacts μ₀ := by rw [hvol_eq]; infer_instance
  have hpos_vol : Measure.IsOpenPosMeasure μ₀ := by rw [hvol_eq]; infer_instance
  have hact_meas : ∀ g : SL(d, ℝ),
      Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) :=
    fun g ↦ (((continuous_mulVec_sl g).comp continuous_fst).prodMk
      ((continuous_mulVec_sl g).comp continuous_snd)).measurable
  obtain ⟨c, hc⟩ := restrict_eq_smul_of_equivariant_openEmbedding
    (φ := IndepPairChart.val (d := d) (hd := hd))
    isOpenEmbedding_indepPairChart_val
    (act := fun g p ↦ ((toSL2 g).val.mulVec p.1, (toSL2 g).val.mulVec p.2))
    (fun g ↦ hact_meas (toSL2 g))
    (fun g p ↦ by rw [toSL2_inv]; exact Prod.ext (sl_inv_mulVec _ p.1) (sl_inv_mulVec _ p.2))
    (fun _ _ ↦ rfl)
    (fun g ↦ hinv (toSL2 g))
    (fun g ↦ map_mulVec_prod_volume (toSL2 g))
  rw [range_indepPairChart_val] at hc
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i2] at this
  let V : {k : Fin d × Fin d // k.1 ≠ k.2} → Set ((Fin d → ℝ) × (Fin d → ℝ)) := fun k ↦
    {p | 0 < p.1 k.val.1 * p.2 k.val.2 - p.1 k.val.2 * p.2 k.val.1}
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦
    isOpen_lt continuous_const
      ((((continuous_apply k.val.1).comp continuous_fst).mul
          ((continuous_apply k.val.2).comp continuous_snd)).sub
        (((continuous_apply k.val.2).comp continuous_fst).mul
          ((continuous_apply k.val.1).comp continuous_snd)))
  have hV_res : ∀ k, ν.restrict (V k) =
      (c : ℝ≥0∞) • ((volume : Measure (Fin d → ℝ)).prod volume).restrict (V k) := by
    rintro ⟨⟨i, j⟩, hij⟩
    let σ₁ : Equiv.Perm (Fin d) := Equiv.swap i0 i
    let σ : Equiv.Perm (Fin d) := σ₁ * Equiv.swap i1 (σ₁⁻¹ j)
    have hσ_i0 : σ i0 = i := by
      have hne : i0 ≠ σ₁⁻¹ j := fun h ↦ by
        have : σ₁ i0 = j := by rw [h]; simp
        exact hij (by simpa [σ₁] using this)
      rw [show σ i0 = σ₁ (Equiv.swap i1 (σ₁⁻¹ j) i0) from rfl,
        Equiv.swap_apply_of_ne_of_ne h01 hne]
      simp [σ₁]
    have hσ_i1 : σ i1 = j := by simp [σ, Equiv.Perm.mul_apply]
    let ε : Fin d → ℝ := fun a ↦ if a = i2 then (Equiv.Perm.sign σ : ℝ) else 1
    have hprod_ε : (∏ a : Fin d, ε a) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      have h1 : ∏ a : Fin d, ε a = (Equiv.Perm.sign σ : ℝ) := by
        rw [Finset.prod_eq_single i2]
        · simp [ε]
        · intro a _ ha; simp [ε, ha]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [h1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    let g : SL(d, ℝ) := signedPermSL σ ε hprod_ε
    have hpre :
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) ⁻¹'
          {p | 0 < p.1 i0 * p.2 i1 - p.1 i1 * p.2 i0} = V ⟨(i, j), hij⟩ := by
      ext ⟨x, y⟩
      change 0 < (signedPermSL σ ε hprod_ε).val.mulVec x i0 *
          (signedPermSL σ ε hprod_ε).val.mulVec y i1 -
          (signedPermSL σ ε hprod_ε).val.mulVec x i1 *
          (signedPermSL σ ε hprod_ε).val.mulVec y i0 ↔
        0 < x i * y j - x j * y i
      rw [signedPermSL_mulVec_apply, signedPermSL_mulVec_apply,
        signedPermSL_mulVec_apply, signedPermSL_mulVec_apply, hσ_i0, hσ_i1]
      simp [ε, h02, h12]
    rw [← hpre]
    exact restrict_preimage_eq_smul (hV_open ⟨(i0, i1), h01⟩).measurableSet
      (hact_meas g) (hact_meas g⁻¹)
      (fun p ↦ Prod.ext (sl_inv_mulVec g p.1) (sl_inv_mulVec g p.2))
      (hinv g) (map_mulVec_prod_volume g) hc
  have hcover : (⋃ k, V k) = indepPairSet d := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_indepPairSet_iff,
      linearIndependent_pair_iff_exists_minor_ne_zero, V, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨i, j⟩, _⟩, hpos⟩; exact ⟨i, j, ne_of_gt hpos⟩
    · rintro ⟨i, j, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hji : (j, i).1 ≠ (j, i).2 := by intro h; dsimp only at h; subst h; simp at hlt
        exact ⟨⟨(j, i), hji⟩, by linarith⟩
      · have hij : (i, j).1 ≠ (i, j).2 := by intro h; dsimp only at h; subst h; simp at hgt
        exact ⟨⟨(i, j), hij⟩, hgt⟩
  refine ⟨c, measure_eq_smul_of_finite_cover V (fun k ↦ (hV_open k).measurableSet) hV_res ?_ ?_⟩
  · rw [hcover]; exact hsupp
  · rw [hcover]; exact volume_compl_indepPairSet_eq_zero (by omega)

end IndepPairs

end Dynamics
