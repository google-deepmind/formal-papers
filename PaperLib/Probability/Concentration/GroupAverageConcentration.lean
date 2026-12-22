module

public import PaperLib.RepresentationTheory.Rep.UnitaryGroupAverage
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Concentration.ComplexMatrixBernstein
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concentration of Random Sparse Group-Averaging Operators

For a finite group `G` and `m` independent uniform samples `S = (g₁, …, g_m)` from `G`, this
module establishes the dimension-free high-probability spectral approximation bound for the
empirical group-averaging operator `sampleGroupAverage U hU S = m⁻¹ ∑ j, U (S j)⁻¹` relative to
the orthogonal projection `fullGroupAverage U hU = |G|⁻¹ ∑ g, U g` onto `G`-invariants:

1. **Product uniform sampling space (`Representation.groupSampleMeasure`)**: equips `Fin m → G`
   with the discrete product σ-algebra `groupSampleMeasurableSpace G m` and the i.i.d. uniform
   probability measure `groupSampleMeasure G m = Measure.pi (fun _ ↦ uniformOn Set.univ)`.
2. **Representation-universal good event (`Representation.goodGroupSample`)**: defines the event
   `goodGroupSample G m δ` depending solely on `(G, m, δ)` (and not on the target Hilbert space)
   where every nontrivial canonical irreducible block `C : ConjClasses G` satisfies
   `‖sampleGroupAverage (unitaryIrrepRep G C) _ S‖ ≤ √(8 / (3 * m) * log (2 * |G| / δ))`.
3. **High-probability spectral bound (`Representation.measureReal_compl_goodGroupSample_le`,
   `Representation.measureReal_norm_sampleGroupAverage_sub_fullGroupAverage_le`)**: combines
   `Matrix.complex_matrix_bernstein_norm` on each nontrivial irreducible block `unitaryIrrep G C`
   with `sum_nontrivial_unitaryIrrepDim_le` and
   `norm_sampleGroupAverage_sub_fullGroupAverage_le_of_sample` to prove that `goodGroupSample G m δ`
   has probability at least `1 - δ` and implies
   `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 √(8 / (3 * m) * log (2 * |G| / δ))`
   simultaneously for every unitary representation `U` of `G` on any (possibly
   infinite-dimensional) real or complex inner product space.
4. **Non-vacuity and sample-size sharpness witnesses**:
   * `Representation.exists_goodGroupSample_perm3`: nontrivial positive probability and strictly
     sub-unit spectral bound on `Equiv.Perm (Fin 3)` at `m = 128`, `δ = 1 / 4`.
   * `Representation.not_goodGroupSample_spectral_bound_at_zero`: sharpness of `0 < m` at `m = 0`.

## Main declarations

* `Representation.groupSampleMeasurableSpace`, `Representation.groupSampleMeasure`,
  `Representation.groupSampleMeasure_def`, `Representation.isProbabilityMeasure_groupSampleMeasure`,
  `Representation.measurableSet_of_groupSampleMeasurableSpace`,
  `Representation.integral_sampleGroupAverage`
* `Representation.goodGroupSample`, `Representation.mem_goodGroupSample_iff`,
  `Representation.measurableSet_goodGroupSample`
* `Representation.norm_sampleGroupAverage_sub_fullGroupAverage_le_of_mem_goodGroupSample`,
  `Representation.measureReal_compl_goodGroupSample_le`,
  `Representation.measureReal_goodGroupSample_ge`,
  `Representation.measureReal_norm_sampleGroupAverage_sub_fullGroupAverage_le`
* `Representation.exists_goodGroupSample_perm3`,
  `Representation.not_goodGroupSample_spectral_bound_at_zero`

## References

* Behrooz Tahmasebi, Melanie Weber, *Sparse Data Augmentation for Optimization with Provable
  Guarantees*, arXiv:2609.08133 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Representation

section SampleSpace

/-- Discrete product σ-algebra on `Fin m → G` for finite-group sampling. -/
@[instance_reducible, expose]
def groupSampleMeasurableSpace (G : Type*) (m : ℕ) : MeasurableSpace (Fin m → G) :=
  @MeasurableSpace.pi (Fin m) (fun _ ↦ G) (fun _ ↦ ⊤)

/-- Product uniform probability measure on `Fin m → G` representing `m` i.i.d. uniform draws
from `G`. -/
@[expose]
def groupSampleMeasure (G : Type*) (m : ℕ) :
    @Measure (Fin m → G) (groupSampleMeasurableSpace G m) :=
  let _ : MeasurableSpace G := ⊤
  Measure.pi fun _ : Fin m ↦ uniformOn Set.univ

/-- Definitional unfolding of `Representation.groupSampleMeasure`. -/
theorem groupSampleMeasure_def (G : Type*) (m : ℕ) :
    groupSampleMeasure G m =
      let _ : MeasurableSpace G := ⊤
      Measure.pi fun _ : Fin m ↦ uniformOn Set.univ :=
  rfl

@[instance_reducible]
private def topMeasurableSpace (α : Type*) : MeasurableSpace α := ⊤

attribute [local instance] topMeasurableSpace

/-- For any nonempty finite type `G`, `groupSampleMeasure G m` is a probability measure. -/
@[instance]
theorem isProbabilityMeasure_groupSampleMeasure (G : Type*) [Nonempty G] [Finite G] (m : ℕ) :
    IsProbabilityMeasure (groupSampleMeasure G m) := by
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact Measure.pi.instIsProbabilityMeasure _

/-- Every subset of `Fin m → G` is measurable with respect to `groupSampleMeasurableSpace G m`. -/
theorem measurableSet_of_groupSampleMeasurableSpace (G : Type*) [Finite G] (m : ℕ)
    (s : Set (Fin m → G)) :
    @MeasurableSet (Fin m → G) (groupSampleMeasurableSpace G m) s := by
  classical
  have hsingle : ∀ x : Fin m → G,
      @MeasurableSet (Fin m → G) (groupSampleMeasurableSpace G m) ({x} : Set (Fin m → G)) := by
    intro x
    have hpi : ({x} : Set (Fin m → G)) = Set.pi Set.univ fun j : Fin m ↦ ({x j} : Set G) := by
      ext y
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSpace.measurableSet_top
  have hunion : s = ⋃ x ∈ s.toFinite.toFinset, ({x} : Set (Fin m → G)) := by
    ext y
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ hsingle x

end SampleSpace

/-! ### Representation-Universal Good Event and Spectral Concentration -/

section SpectralConcentration

attribute [local instance] topMeasurableSpace

private lemma integral_uniformOn_top {G E : Type*} [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : G → E) :
    ∫ g : G, f g ∂(uniformOn (Set.univ : Set G)) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f g := by
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [Measure.real, uniformOn_univ]

/-- Unbiasedness of `sampleGroupAverage` under `groupSampleMeasure G m` for `0 < m`:
`𝔼[Π_S] = Π_G` on any complete real or complex inner product space. -/
theorem integral_sampleGroupAverage {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
    [IsScalarTower ℝ 𝕜 H] [SMulCommClass 𝕜 ℝ H] [CompleteSpace H]
    (U : Representation 𝕜 G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {m : ℕ} (hm : 0 < m) :
    ∫ S, sampleGroupAverage U hU S ∂(groupSampleMeasure G m) = fullGroupAverage U hU := by
  let _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let _ := groupSampleMeasurableSpace G m
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let ev : (H →L[𝕜] H) →L[ℝ] H :=
    (ContinuousLinearMap.apply 𝕜 H v).restrictScalars ℝ
  have hcomm : (∫ S, sampleGroupAverage U hU S ∂(groupSampleMeasure G m)) v =
      ∫ S, sampleGroupAverage U hU S v ∂(groupSampleMeasure G m) :=
    (ev.integral_comp_comm Integrable.of_finite).symm
  rw [hcomm]
  let unitOp : G → H := fun g ↦ U g⁻¹ v
  have hpt : (fun S : Fin m → G ↦ sampleGroupAverage U hU S v) =
      fun S ↦ ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m, unitOp (S j) := by
    ext S
    rw [sampleGroupAverage_apply]
    have hsmul : ((m : 𝕜)⁻¹ : 𝕜) • ∑ j : Fin m, unitOp (S j) =
        (((m : ℝ)⁻¹ : ℝ) : 𝕜) • ∑ j : Fin m, unitOp (S j) := by simp
    rw [hsmul, algebraMap_smul]
  have hint_sum : ∀ s : Finset (Fin m),
      ∫ S, (∑ j ∈ s, unitOp (S j)) ∂(groupSampleMeasure G m) =
        ∑ j ∈ s, ∫ S, unitOp (S j) ∂(groupSampleMeasure G m) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
  rw [hpt, integral_smul, hint_sum]
  let ν : Measure G := uniformOn Set.univ
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hterm : ∀ j : Fin m, ∫ S, unitOp (S j) ∂(groupSampleMeasure G m) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g v := by
    intro j
    have hp : MeasurePreserving (Function.eval j) (groupSampleMeasure G m) ν :=
      measurePreserving_eval (fun _ : Fin m ↦ ν) j
    have hmap : ∫ S, unitOp (Function.eval j S) ∂(groupSampleMeasure G m) =
        ∫ g : G, unitOp g ∂ν := by
      rw [← hp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
        (Integrable.of_finite (f := unitOp)).aestronglyMeasurable]
    change ∫ S, unitOp (Function.eval j S) ∂(groupSampleMeasure G m) = _
    rw [hmap, integral_uniformOn_top]
    congr 1
    exact Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ U g v)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul, fullGroupAverage_apply]
  have hG_smul : (((Fintype.card G : ℕ) : 𝕜)⁻¹ : 𝕜) • ∑ g : G, U g v =
      ((((Fintype.card G : ℝ)⁻¹ : ℝ) : 𝕜)) • ∑ g : G, U g v := by simp
  rw [hG_smul, algebraMap_smul]

/-- Representation-universal good sampling event on `Fin m → G`: every nontrivial canonical
irreducible block `C : ConjClasses G` has sampled operator norm at most
`√(8 / (3 * m) * log (2 * |G| / δ))`. -/
@[expose]
def goodGroupSample (G : Type*) [Group G] [Fintype G] (m : ℕ) (δ : ℝ) : Set (Fin m → G) :=
  {S | ∀ C : ConjClasses G, IsNontrivialIrrep G C →
    ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖ ≤
      Real.sqrt (8 / (3 * m) * Real.log (2 * Fintype.card G / δ))}

/-- Membership characterization for `Representation.goodGroupSample`. -/
@[simp, grind =]
theorem mem_goodGroupSample_iff {G : Type*} [Group G] [Fintype G] {m : ℕ} {δ : ℝ}
    {S : Fin m → G} :
    S ∈ goodGroupSample G m δ ↔
      ∀ C : ConjClasses G, IsNontrivialIrrep G C →
        ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖ ≤
          Real.sqrt (8 / (3 * m) * Real.log (2 * Fintype.card G / δ)) :=
  Iff.rfl

/-- `goodGroupSample G m δ` is measurable in `groupSampleMeasurableSpace G m`. -/
@[measurability]
theorem measurableSet_goodGroupSample (G : Type*) [Group G] [Fintype G] (m : ℕ) (δ : ℝ) :
    @MeasurableSet (Fin m → G) (groupSampleMeasurableSpace G m) (goodGroupSample G m δ) :=
  measurableSet_of_groupSampleMeasurableSpace G m (goodGroupSample G m δ)

/-- On `goodGroupSample G m δ` (for `0 < m`), every unitary representation `U` of `G` on any
(possibly infinite-dimensional) real or complex inner product space satisfies the deterministic
spectral approximation bound `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 τ`. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_le_of_mem_goodGroupSample
    {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (U : Representation 𝕜 G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} {S : Fin m → G} (hS : S ∈ goodGroupSample G m δ) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤
      min 1 (Real.sqrt (8 / (3 * m) * Real.log (2 * Fintype.card G / δ))) :=
  norm_sampleGroupAverage_sub_fullGroupAverage_le_of_sample U hU hm S (Real.sqrt_nonneg _)
    (mem_goodGroupSample_iff.mp hS)

private lemma single_irrep_tail_le {G : Type*} [Group G] [Fintype G]
    {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (C : ConjClasses G) (hC : IsNontrivialIrrep G C) :
    (groupSampleMeasure G m).real
        {S | τ < ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖} ≤
      2 * (unitaryIrrepDim G C : ℝ) * Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
  let _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let d := unitaryIrrepDim G C
  have hd_pos : 0 < d := NeZero.pos d
  have _ : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, hd_pos⟩⟩
  let e : Matrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let U := unitaryIrrep G C
  let M : G → Matrix (Fin d) (Fin d) ℂ := fun g ↦ e.symm (U g⁻¹)
  let X : Fin m → (Fin m → G) → Matrix (Fin d) (Fin d) ℂ := fun j S ↦ M (S j)
  have hU_unit : ∀ g (v w : EuclideanSpace ℂ (Fin d)), ⟪U g v, U g w⟫_ℂ = ⟪v, w⟫_ℂ :=
    isUnitary_unitaryIrrepRep G C
  have hU_mul : ∀ g h : G, U (g * h) = (U g).comp (U h) := fun g h ↦ by
    ext v
    have h1 : U (g * h) v = unitaryIrrepRep G C (g * h) v := rfl
    rw [h1, map_mul]
    rfl
  have hU_one : U 1 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) := by
    ext v
    have h1 : U 1 v = unitaryIrrepRep G C 1 v := rfl
    rw [h1, map_one]
    rfl
  have hU_adj : ∀ g : G, ContinuousLinearMap.adjoint (U g⁻¹) = U g := by
    intro g
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hmul : U g (U g⁻¹ w) = w := by
      change ((U g).comp (U g⁻¹)) w = w
      rw [← hU_mul g g⁻¹, mul_inv_cancel, hU_one, ContinuousLinearMap.id_apply]
    calc ⟪v, U g⁻¹ w⟫_ℂ
        = ⟪U g v, U g (U g⁻¹ w)⟫_ℂ := (hU_unit g v (U g⁻¹ w)).symm
      _ = ⟪U g v, w⟫_ℂ := by rw [hmul]
  have hM_star : ∀ g : G, Matrix.conjTranspose (M g) = M g⁻¹ := by
    intro g
    apply e.injective
    change e (star (e.symm (U g⁻¹))) = e (e.symm (U (g⁻¹)⁻¹))
    rw [map_star, e.apply_symm_apply, e.apply_symm_apply, inv_inv]
    exact hU_adj g
  have hM_mul_star : ∀ g : G, M g * Matrix.conjTranspose (M g) = 1 := by
    intro g
    rw [hM_star g]
    apply e.injective
    change e (e.symm (U g⁻¹) * e.symm (U (g⁻¹)⁻¹)) = e 1
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, map_one, inv_inv]
    change ((U g⁻¹).comp (U g)) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))
    rw [← hU_mul, inv_mul_cancel, hU_one]
  have hM_star_mul : ∀ g : G, Matrix.conjTranspose (M g) * M g = 1 := by
    intro g
    rw [hM_star g]
    apply e.injective
    change e (e.symm (U (g⁻¹)⁻¹) * e.symm (U g⁻¹)) = e 1
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, map_one, inv_inv]
    change ((U g).comp (U g⁻¹)) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))
    rw [← hU_mul, mul_inv_cancel, hU_one]
  have hM_norm : ∀ g : G, ‖M g‖ ≤ 1 := by
    intro g
    have he_norm : ‖M g‖ = ‖U g⁻¹‖ := by
      simpa [M, e] using (Matrix.l2_opNorm_toEuclideanCLM (M g)).symm
    rw [he_norm]
    refine (U g⁻¹).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [one_mul, ← ContinuousLinearMap.coe_coe]
    have hnorm : ‖U g⁻¹ v‖ = ‖v‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hU_unit, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact hnorm.le
  have hX_ind : iIndepFun X (groupSampleMeasure G m) := by
    rw [groupSampleMeasure_def]
    exact (iIndepFun_pi (X := fun _ : Fin m ↦ (id : G → G))
      (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ M) (fun _ ↦ measurable_from_top)
  have hX_meas : ∀ j : Fin m, AEMeasurable (X j) (groupSampleMeasure G m) := fun j ↦
    ((measurable_from_top (f := M)).comp (measurable_pi_apply j)).aemeasurable
  have hX_mean : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∫ S, X j S ∂(groupSampleMeasure G m) = 0 := by
    intro j _
    let ν : Measure G := uniformOn Set.univ
    have _ : IsProbabilityMeasure ν :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have hp : MeasurePreserving (Function.eval j) (groupSampleMeasure G m) ν :=
      measurePreserving_eval (fun _ : Fin m ↦ ν) j
    have hint_map : ∫ S, M (S j) ∂(groupSampleMeasure G m) = ∫ g : G, M g ∂ν := by
      change ∫ S, M (Function.eval j S) ∂(groupSampleMeasure G m) = ∫ g : G, M g ∂ν
      rw [← hp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
        (measurable_from_top (f := M)).aestronglyMeasurable]
    change ∫ S, M (S j) ∂(groupSampleMeasure G m) = 0
    rw [hint_map]
    let eCLE : Matrix (Fin d) (Fin d) ℂ ≃L[ℝ]
        (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
      { toLinearEquiv := e.toAlgEquiv.toLinearEquiv.restrictScalars ℝ
        continuous_toFun := LinearMap.continuous_of_finiteDimensional _
        continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
    apply eCLE.injective
    rw [map_zero, ← eCLE.integral_comp_comm]
    have hcomp : (fun g : G ↦ eCLE (M g)) = fun g : G ↦ U g⁻¹ := funext fun g ↦
      e.apply_symm_apply (U g⁻¹)
    rw [hcomp, integral_uniformOn_top]
    have hinv_sum : ∑ g : G, U g⁻¹ = ∑ g : G, U g :=
      Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ U g)
    have hzero : ∑ g : G, U g = 0 := sum_nontrivial_unitaryIrrep_eq_zero G C hC
    rw [hinv_sum, hzero, smul_zero]
  have hX_bdd : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∀ᵐ S ∂(groupSampleMeasure G m), ‖X j S‖ ≤ (1 : ℝ) :=
    fun j _ ↦ Filter.Eventually.of_forall fun S ↦ hM_norm (S j)
  have h1_norm : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hv_left : ‖∑ j ∈ (Finset.univ : Finset (Fin m)),
      ∫ S, X j S * Matrix.conjTranspose (X j S) ∂(groupSampleMeasure G m)‖ ≤ (m : ℝ) := by
    have hpt : ∀ (j : Fin m) (S : Fin m → G), X j S * Matrix.conjTranspose (X j S) = 1 :=
      fun j S ↦ hM_mul_star (S j)
    simp_rw [hpt, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) h1_norm
  have hv_right : ‖∑ j ∈ (Finset.univ : Finset (Fin m)),
      ∫ S, Matrix.conjTranspose (X j S) * X j S ∂(groupSampleMeasure G m)‖ ≤ (m : ℝ) := by
    have hpt : ∀ (j : Fin m) (S : Fin m → G), Matrix.conjTranspose (X j S) * X j S = 1 :=
      fun j S ↦ hM_star_mul (S j)
    simp_rw [hpt, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) h1_norm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_nn : (0 : ℝ) ≤ (m : ℝ) * τ := mul_nonneg hm_pos.le hτ0
  have hbern := Matrix.complex_matrix_bernstein_norm hX_ind hX_meas zero_le_one hX_mean hX_bdd
    hv_left hv_right ht_nn
  have hsub :
      {S | τ < ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖} ⊆
        {S | (m : ℝ) * τ ≤ ‖∑ j ∈ (Finset.univ : Finset (Fin m)), X j S‖} := by
    intro S hS
    rw [Set.mem_ofPred_eq] at hS ⊢
    have havg_norm :
        ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖ =
          (m : ℝ)⁻¹ * ‖∑ j ∈ (Finset.univ : Finset (Fin m)), X j S‖ := by
      have he_sum : e (∑ j ∈ (Finset.univ : Finset (Fin m)), X j S) =
          ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact e.apply_symm_apply (U (S j)⁻¹)
      have hnorm_sum : ‖∑ j ∈ (Finset.univ : Finset (Fin m)), X j S‖ =
          ‖∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap‖ := by
        rw [← he_sum]
        exact (Matrix.l2_opNorm_toEuclideanCLM _).symm
      rw [hnorm_sum, ← Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), ← norm_smul]
      congr 1
      ext v
      simp [sampleGroupAverage_apply]
    rw [havg_norm] at hS
    have hmul : (m : ℝ) * τ < (m : ℝ) * ((m : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ, X j S‖) :=
      mul_lt_mul_of_pos_left hS hm_pos
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
    exact hmul.le
  have hexp_le :
      Real.exp (-(((m : ℝ) * τ) ^ 2 / 2) / ((m : ℝ) + 1 * ((m : ℝ) * τ) / 3)) ≤
        Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdenom_pos : 0 < (m : ℝ) + 1 * ((m : ℝ) * τ) / 3 := by positivity
    have hdenom_le : (m : ℝ) + 1 * ((m : ℝ) * τ) / 3 ≤ 4 * (m : ℝ) / 3 := by nlinarith
    have hnum_nn : 0 ≤ ((m : ℝ) * τ) ^ 2 / 2 := by positivity
    have hdiv_ge : ((m : ℝ) * τ) ^ 2 / 2 / (4 * (m : ℝ) / 3) ≤
        ((m : ℝ) * τ) ^ 2 / 2 / ((m : ℝ) + 1 * ((m : ℝ) * τ) / 3) :=
      div_le_div_of_nonneg_left hnum_nn hdenom_pos hdenom_le
    have halg : ((m : ℝ) * τ) ^ 2 / 2 / (4 * (m : ℝ) / 3) = 3 * (m : ℝ) * τ ^ 2 / 8 := by
      field_simp [hm_pos.ne']
      ring
    rw [neg_div]
    linarith
  have hcard_eq : ((Fintype.card (Fin d) + Fintype.card (Fin d) : ℕ) : ℝ) = 2 * (d : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_add]
    ring
  calc (groupSampleMeasure G m).real
        {S | τ < ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖}
      ≤ (groupSampleMeasure G m).real
          {S | (m : ℝ) * τ ≤ ‖∑ j ∈ (Finset.univ : Finset (Fin m)), X j S‖} :=
        measureReal_mono hsub
    _ ≤ ((Fintype.card (Fin d) + Fintype.card (Fin d) : ℕ) : ℝ) *
          Real.exp (-(((m : ℝ) * τ) ^ 2 / 2) / ((m : ℝ) + 1 * ((m : ℝ) * τ) / 3)) := hbern
    _ ≤ 2 * (d : ℝ) * Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
        rw [hcard_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **High-probability complement bound for sparse group averaging**: for any finite group `G`,
any `0 < m`, and any `0 < δ`, the failure probability of `goodGroupSample G m δ` under `m`
i.i.d. uniform draws from `G` is at most `δ`. -/
theorem measureReal_compl_goodGroupSample_le {G : Type*} [Group G] [Fintype G]
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    (groupSampleMeasure G m).real (goodGroupSample G m δ)ᶜ ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  · push Not at hδ1
    set τ : ℝ := Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * (Fintype.card G : ℝ) / δ))
    have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
    by_cases hτ1 : 1 ≤ τ
    · have huniv : goodGroupSample G m δ = Set.univ := by
        ext S
        simp only [mem_goodGroupSample_iff, Set.mem_univ, iff_true]
        intro C _
        exact (norm_sampleGroupAverage_le (unitaryIrrepRep G C)
          (isUnitary_unitaryIrrepRep G C) S).trans hτ1
      rw [huniv, Set.compl_univ, measureReal_empty]
      exact hδ.le
    · push Not at hτ1
      classical
      have _ : Finite (ConjClasses G) :=
        Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
      let _ := Fintype.ofFinite (ConjClasses G)
      let nontriv : Finset (ConjClasses G) :=
        Finset.univ.filter (fun C ↦ IsNontrivialIrrep G C)
      let tailSet : ConjClasses G → Set (Fin m → G) := fun C ↦
        {S | τ < ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖}
      have hcompl_eq : (goodGroupSample G m δ)ᶜ = ⋃ C ∈ nontriv, tailSet C := by
        ext S
        simp only [Set.mem_compl_iff, mem_goodGroupSample_iff, not_forall, not_le,
          Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          nontriv, tailSet, τ]
      have hunion : (groupSampleMeasure G m).real (goodGroupSample G m δ)ᶜ ≤
          ∑ C ∈ nontriv, (groupSampleMeasure G m).real (tailSet C) := by
        rw [hcompl_eq]
        exact measureReal_biUnion_finset_le nontriv _
      have hterm : ∀ C ∈ nontriv, (groupSampleMeasure G m).real (tailSet C) ≤
          2 * (unitaryIrrepDim G C : ℝ) * Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) :=
        fun C hC ↦ single_irrep_tail_le hm hτ0 hτ1.le C (Finset.mem_filter.mp hC).2
      have hsum_le :
          ∑ C ∈ nontriv, (groupSampleMeasure G m).real (tailSet C) ≤
          2 * (∑ C ∈ nontriv, (unitaryIrrepDim G C : ℝ)) *
            Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
        calc ∑ C ∈ nontriv, (groupSampleMeasure G m).real (tailSet C)
            ≤ ∑ C ∈ nontriv,
                2 * (unitaryIrrepDim G C : ℝ) * Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) :=
              Finset.sum_le_sum hterm
          _ = 2 * (∑ C ∈ nontriv, (unitaryIrrepDim G C : ℝ)) *
                Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hdim_sum : (∑ C ∈ nontriv, (unitaryIrrepDim G C : ℝ)) ≤ (Fintype.card G : ℝ) := by
        have hnat := sum_nontrivial_unitaryIrrepDim_le G
        have hnat' : ∑ C ∈ nontriv, unitaryIrrepDim G C ≤ Fintype.card G :=
          hnat.trans (Nat.sub_le _ _)
        exact_mod_cast hnat'
      have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hlog_arg_gt_one : 1 < 2 * (Fintype.card G : ℝ) / δ := by
        have hG1 : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.mpr Fintype.card_pos
        rw [one_lt_div hδ]
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card G : ℝ) / δ) :=
        (Real.log_pos hlog_arg_gt_one).le
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hrad_nn : 0 ≤ 8 / (3 * (m : ℝ)) * Real.log (2 * (Fintype.card G : ℝ) / δ) := by
        positivity
      have hτ_sq : τ ^ 2 = 8 / (3 * (m : ℝ)) * Real.log (2 * (Fintype.card G : ℝ) / δ) :=
        Real.sq_sqrt hrad_nn
      have hexp_eq : Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) = δ / (2 * (Fintype.card G : ℝ)) := by
        have harg : -(3 * (m : ℝ) * τ ^ 2 / 8) = -Real.log (2 * (Fintype.card G : ℝ) / δ) := by
          rw [hτ_sq]
          field_simp [hm_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc (groupSampleMeasure G m).real (goodGroupSample G m δ)ᶜ
          ≤ 2 * (∑ C ∈ nontriv, (unitaryIrrepDim G C : ℝ)) *
              Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := hunion.trans hsum_le
        _ ≤ 2 * (Fintype.card G : ℝ) * Real.exp (-(3 * (m : ℝ) * τ ^ 2 / 8)) := by
            gcongr
        _ = 2 * (Fintype.card G : ℝ) * (δ / (2 * (Fintype.card G : ℝ))) := by rw [hexp_eq]
        _ = δ := by field_simp [hG_pos.ne']

/-- **High-probability guarantee for `goodGroupSample G m δ`**: for any finite group `G`, any
`0 < m`, and any `0 < δ`, `(groupSampleMeasure G m).real (goodGroupSample G m δ) ≥ 1 - δ`. -/
theorem measureReal_goodGroupSample_ge {G : Type*} [Group G] [Fintype G]
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (groupSampleMeasure G m).real (goodGroupSample G m δ) := by
  have hcompl := measureReal_compl_goodGroupSample_le (G := G) hm hδ
  have hprob_eq : (groupSampleMeasure G m).real (goodGroupSample G m δ)ᶜ =
      1 - (groupSampleMeasure G m).real (goodGroupSample G m δ) := by
    let _ := groupSampleMeasurableSpace G m
    have h1 : groupSampleMeasure G m (goodGroupSample G m δ) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [measureReal_def, measureReal_def,
      prob_compl_eq_one_sub (measurableSet_goodGroupSample G m δ),
      ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- **Spectral approximation of finite-group unitary averaging**: for any finite group `G`, any
`0 < m`, and any `0 < δ`, there exists a single measurable event `E` on `Fin m → G` (independent
of the representation space) of probability at least `1 - δ` under `groupSampleMeasure G m` such
that for every `S ∈ E` and every unitary representation `U` of `G` on any (possibly
infinite-dimensional) real or complex inner product space `H`,
`‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 √(8 / (3 * m) * log (2 * |G| / δ))`. -/
theorem measureReal_norm_sampleGroupAverage_sub_fullGroupAverage_le
    {G : Type*} [Group G] [Fintype G] {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set (Fin m → G),
      @MeasurableSet (Fin m → G) (groupSampleMeasurableSpace G m) E ∧
      1 - δ ≤ (groupSampleMeasure G m).real E ∧
      ∀ S ∈ E, ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (U : Representation 𝕜 G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜),
        ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤
          min 1 (Real.sqrt (8 / (3 * m) * Real.log (2 * Fintype.card G / δ))) :=
  ⟨goodGroupSample G m δ, measurableSet_goodGroupSample G m δ,
    measureReal_goodGroupSample_ge hm hδ,
    fun _ hS _ _ _ _ _ U hU ↦
      norm_sampleGroupAverage_sub_fullGroupAverage_le_of_mem_goodGroupSample U hU hm hS⟩

end SpectralConcentration

/-! ### Non-Vacuity and Sample-Size Sharpness Witnesses -/

section Witnesses

/-- Positive intended-domain witness on `Equiv.Perm (Fin 3)` (`|S₃| = 6`): at `m = 128` and
`δ = 1 / 4`, the good event has probability at least `3 / 4 > 0`, the spectral bound is strictly
sub-unit (`< 1`), and there exists a sample `S : Fin 128 → Equiv.Perm (Fin 3)` attaining this
sub-unit spectral bound on every unitary representation of `Equiv.Perm (Fin 3)`. -/
theorem exists_goodGroupSample_perm3 :
    (3 : ℝ) / 4 ≤ (groupSampleMeasure (Equiv.Perm (Fin 3)) 128).real
        (goodGroupSample (Equiv.Perm (Fin 3)) 128 (1 / 4)) ∧
      Real.sqrt (8 / (3 * (128 : ℕ)) *
        Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 4))) < 1 ∧
      ∃ S : Fin 128 → Equiv.Perm (Fin 3),
        ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
          (U : Representation 𝕜 (Equiv.Perm (Fin 3)) H)
          (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜),
          ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤
            Real.sqrt (8 / (3 * (128 : ℕ)) *
              Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 4))) := by
  have hprob : (3 : ℝ) / 4 ≤ (groupSampleMeasure (Equiv.Perm (Fin 3)) 128).real
      (goodGroupSample (Equiv.Perm (Fin 3)) 128 (1 / 4)) := by
    have h := measureReal_goodGroupSample_ge (G := Equiv.Perm (Fin 3))
      (by decide : 0 < 128) (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hlt1 : Real.sqrt (8 / (3 * (128 : ℕ)) *
      Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 4))) < 1 := by
    have hlog48 : Real.log (2 * (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) / (1 / 4)) < 4 := by
      have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
      rw [hcard]
      have harg : (2 * ((6 : ℕ) : ℝ) / (1 / 4) : ℝ) = 48 := by norm_num
      rw [harg, Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp4 : (48 : ℝ) < Real.exp 4 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 7
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
        norm_num [Nat.factorial] at hsum
        linarith
      exact hexp4
    have hrad : 8 / (3 * ((128 : ℕ) : ℝ)) *
        Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 4)) < 1 := by
      linarith
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hrad)
  have hne : (goodGroupSample (Equiv.Perm (Fin 3)) 128 (1 / 4)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob
    linarith
  obtain ⟨S, hS⟩ := hne
  refine ⟨hprob, hlt1, S, fun U hU ↦ ?_⟩
  exact (norm_sampleGroupAverage_sub_fullGroupAverage_le_of_mem_goodGroupSample U hU
    (by decide : 0 < 128) hS).trans (min_le_right _ _)

/-- Sharpness witness for `0 < m`: when `m = 0`, the unique empty tuple `S = Fin.elim0` on
`Equiv.Perm (Fin 3)` belongs to `goodGroupSample (Equiv.Perm (Fin 3)) 0 (1 / 2)`, yet for the
trivial representation `U = Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ`, the operator norm
`‖sampleGroupAverage U hU S - fullGroupAverage U hU‖` equals `1` whereas the `m = 0` formula
evaluates to `0`. -/
theorem not_goodGroupSample_spectral_bound_at_zero :
    let S : Fin 0 → Equiv.Perm (Fin 3) := Fin.elim0
    let U : Representation ℝ (Equiv.Perm (Fin 3)) ℝ :=
      Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ
    have hU : ∀ g (v w : ℝ), ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ := fun _ _ _ ↦ rfl
    S ∈ goodGroupSample (Equiv.Perm (Fin 3)) 0 (1 / 2) ∧
      ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ = 1 ∧
      min 1 (Real.sqrt (8 / (3 * (0 : ℕ)) *
        Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 2)))) = 0 := by
  let S : Fin 0 → Equiv.Perm (Fin 3) := Fin.elim0
  let U : Representation ℝ (Equiv.Perm (Fin 3)) ℝ :=
    Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ
  have hU : ∀ g (v w : ℝ), ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ := fun _ _ _ ↦ rfl
  have hmem : S ∈ goodGroupSample (Equiv.Perm (Fin 3)) 0 (1 / 2) := by
    intro C _
    have hzero : sampleGroupAverage (unitaryIrrepRep (Equiv.Perm (Fin 3)) C)
        (isUnitary_unitaryIrrepRep (Equiv.Perm (Fin 3)) C) S = 0 := by
      ext v
      simp [sampleGroupAverage_apply]
    rw [hzero, norm_zero]
    exact Real.sqrt_nonneg _
  have hS0 : sampleGroupAverage U hU S = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [sampleGroupAverage_apply]
  have hG1 : fullGroupAverage U hU = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [fullGroupAverage_apply, ContinuousLinearMap.id_apply]
    have htriv : ∀ g : Equiv.Perm (Fin 3), U g v = v := fun _ ↦ rfl
    simp_rw [htriv, Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hnorm1 : ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ = 1 := by
    rw [hS0, hG1, zero_sub, norm_neg, ContinuousLinearMap.norm_id]
  have hrhs0 : min (1 : ℝ) (Real.sqrt (8 / (3 * ((0 : ℕ) : ℝ)) *
      Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 2)))) = 0 := by
    simp
  exact ⟨hmem, hnorm1, hrhs0⟩

end Witnesses

end Representation

end
