module

public import TauCeti.Probability.Exchangeability.Arrays.Basic

import TauCeti.Probability.Exchangeability.Arrays.Ergodic

/-!
# Exchangeable Replica Overlap Arrays, Gibbs Laws, and Overlap Cones

Core definitions and basic structural properties for infinite symmetric positive-semidefinite
replica overlap arrays, Gibbs replica overlap laws on separable real Hilbert spaces,
Ghirlanda–Guerra defects and identities, and ultrametric overlap cones.

## Main declarations

* `ProbabilityTheory.OverlapArray`, `ProbabilityTheory.overlapCoord`,
  `ProbabilityTheory.overlapPrincipal`, `ProbabilityTheory.psdOverlapCone`,
  `ProbabilityTheory.unitPsdOverlapCone`, `ProbabilityTheory.permOverlap`.
* `ProbabilityTheory.IsWeaklyExchangeable`, `ProbabilityTheory.IsReplicaOverlapLaw`,
  `ProbabilityTheory.isWeaklyExchangeable_iff_forall_perm`,
  `ProbabilityTheory.isWeaklyExchangeable_iff_jointlyExchangeable`,
  `ProbabilityTheory.integral_permOverlap_eq`.
* `ProbabilityTheory.hilbertOverlapMap`, `ProbabilityTheory.gibbsReplicaInfiniteLaw`,
  `ProbabilityTheory.gibbsOverlapLaw`, `ProbabilityTheory.map_permOverlap_gibbsOverlapLaw`,
  `ProbabilityTheory.gibbsOverlapLaw_psdOverlapCone_eq_one`,
  `ProbabilityTheory.isReplicaOverlapLaw_gibbsOverlapLaw`,
  `ProbabilityTheory.gibbsOverlapLaw_unitPsdOverlapCone_eq_one`.
* `ProbabilityTheory.ghirlandaGuerraDefect`, `ProbabilityTheory.SatisfiesGhirlandaGuerra`,
  `ProbabilityTheory.SatisfiesAsymptoticGhirlandaGuerra`, `ProbabilityTheory.ultrametricSet012`,
  `ProbabilityTheory.ultrametricCone`, `ProbabilityTheory.HasUltrametricSupport`.
* `ProbabilityTheory.isClosed_psdOverlapCone`, `ProbabilityTheory.isClosed_unitPsdOverlapCone`,
  `ProbabilityTheory.isClosed_ultrametricSet012`, `ProbabilityTheory.isClosed_ultrametricCone`.
-/

public section

open MeasureTheory TopologicalSpace Filter Set RealInnerProductSpace
open scoped Topology

namespace ProbabilityTheory

/-- Infinite replica overlap array space `[-1, 1]^(ℕ × ℕ)` with product topology and Borel
`σ`-algebra. -/
abbrev OverlapArray : Type := ℕ × ℕ → Set.Icc (-1 : ℝ) 1

/-- Real-valued `(ℓ, ℓ')`-coordinate evaluation `Q ↦ (Q (ℓ, ℓ') : ℝ)` on `OverlapArray`. -/
def overlapCoord (ℓ ℓ' : ℕ) (Q : OverlapArray) : ℝ := (Q (ℓ, ℓ') : ℝ)

/-- Definitional unfolding of `overlapCoord` as a function on `OverlapArray`. -/
lemma overlapCoord_def (ℓ ℓ' : ℕ) : overlapCoord ℓ ℓ' = fun Q ↦ (Q (ℓ, ℓ') : ℝ) := by rfl

/-- Pointwise evaluation of `overlapCoord ℓ ℓ' Q` as the real value of entry `(ℓ, ℓ')`. -/
@[simp, grind =] lemma overlapCoord_apply (ℓ ℓ' : ℕ) (Q : OverlapArray) :
    overlapCoord ℓ ℓ' Q = (Q (ℓ, ℓ') : ℝ) := by rfl

/-- Coordinate evaluation `overlapCoord ℓ ℓ'` is continuous on `OverlapArray`. -/
@[fun_prop] lemma continuous_overlapCoord (ℓ ℓ' : ℕ) : Continuous (overlapCoord ℓ ℓ') :=
  continuous_subtypeVal.comp (continuous_apply (ℓ, ℓ'))

/-- Coordinate evaluation `overlapCoord ℓ ℓ'` is measurable on `OverlapArray`. -/
@[fun_prop] lemma measurable_overlapCoord (ℓ ℓ' : ℕ) : Measurable (overlapCoord ℓ ℓ') :=
  (continuous_overlapCoord ℓ ℓ').measurable

/-- Upper-left `n × n` principal submatrix projection `OverlapArray → (Fin n × Fin n → [-1, 1])`. -/
def overlapPrincipal (n : ℕ) (Q : OverlapArray) : Fin n × Fin n → Set.Icc (-1 : ℝ) 1 :=
  fun p ↦ Q (p.1, p.2)

/-- Definitional unfolding of the `n × n` principal submatrix projection `overlapPrincipal n`. -/
lemma overlapPrincipal_def (n : ℕ) :
    overlapPrincipal n = fun (Q : OverlapArray) (p : Fin n × Fin n) ↦ Q (p.1, p.2) := by rfl

/-- Pointwise evaluation of the `n × n` principal submatrix projection `overlapPrincipal n Q p`. -/
@[simp, grind =] lemma overlapPrincipal_apply (n : ℕ) (Q : OverlapArray) (p : Fin n × Fin n) :
    overlapPrincipal n Q p = Q (p.1, p.2) := by rfl

/-- The `n × n` principal submatrix projection `overlapPrincipal n` is continuous. -/
@[fun_prop] lemma continuous_overlapPrincipal (n : ℕ) : Continuous (overlapPrincipal n) :=
  continuous_pi fun p ↦ continuous_apply ((p.1 : ℕ), (p.2 : ℕ))

/-- The `n × n` principal submatrix projection `overlapPrincipal n` is measurable. -/
@[fun_prop] lemma measurable_overlapPrincipal (n : ℕ) : Measurable (overlapPrincipal n) :=
  (continuous_overlapPrincipal n).measurable

/-- Cone `𝓜_psd` of infinite symmetric positive-semidefinite overlap arrays in `OverlapArray`. -/
def psdOverlapCone : Set OverlapArray :=
  {Q | (∀ ℓ ℓ', Q (ℓ, ℓ') = Q (ℓ', ℓ)) ∧ ∀ (n : ℕ) (c : Fin n → ℝ),
    0 ≤ ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' Q}

/-- Definitional characterization of the symmetric positive-semidefinite cone `psdOverlapCone`. -/
lemma psdOverlapCone_def : psdOverlapCone =
    {Q | (∀ ℓ ℓ', Q (ℓ, ℓ') = Q (ℓ', ℓ)) ∧ ∀ (n : ℕ) (c : Fin n → ℝ),
      0 ≤ ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' Q} := by rfl

/-- Membership criterion for the symmetric positive-semidefinite overlap cone `psdOverlapCone`. -/
@[simp, grind =] lemma mem_psdOverlapCone_iff {Q : OverlapArray} : Q ∈ psdOverlapCone ↔
    (∀ ℓ ℓ', Q (ℓ, ℓ') = Q (ℓ', ℓ)) ∧ ∀ (n : ℕ) (c : Fin n → ℝ),
      0 ≤ ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' Q := by rfl

/-- Subset `𝓜_{psd, 1}` of symmetric positive-semidefinite overlap arrays with unit diagonal. -/
def unitPsdOverlapCone : Set OverlapArray :=
  {Q ∈ psdOverlapCone | ∀ ℓ, overlapCoord ℓ ℓ Q = 1}

/-- Definitional characterization of the unit-diagonal overlap cone `unitPsdOverlapCone`. -/
lemma unitPsdOverlapCone_def :
    unitPsdOverlapCone = {Q ∈ psdOverlapCone | ∀ ℓ, overlapCoord ℓ ℓ Q = 1} := by rfl

/-- Membership criterion for the unit-diagonal positive-semidefinite cone `unitPsdOverlapCone`. -/
@[simp, grind =] lemma mem_unitPsdOverlapCone_iff {Q : OverlapArray} :
    Q ∈ unitPsdOverlapCone ↔ Q ∈ psdOverlapCone ∧ ∀ ℓ, overlapCoord ℓ ℓ Q = 1 := by rfl

/-- Diagonal replica-index action `(Θ_τ Q)_{ℓ, ℓ'} = Q_{τ(ℓ), τ(ℓ')}` on `OverlapArray`. -/
def permOverlap (τ : Equiv.Perm ℕ) (Q : OverlapArray) : OverlapArray := fun p ↦ Q (τ p.1, τ p.2)

/-- Definitional unfolding of the diagonal permutation action `permOverlap τ`. -/
lemma permOverlap_def (τ : Equiv.Perm ℕ) : permOverlap τ = fun Q p ↦ Q (τ p.1, τ p.2) := by rfl

/-- Pointwise entry formula `(permOverlap τ Q) (ℓ, ℓ') = Q (τ ℓ, τ ℓ')`. -/
@[simp, grind =] lemma permOverlap_apply (τ : Equiv.Perm ℕ) (Q : OverlapArray) (p : ℕ × ℕ) :
    permOverlap τ Q p = Q (τ p.1, τ p.2) := by rfl

/-- The diagonal replica permutation map `permOverlap τ` is continuous on `OverlapArray`. -/
@[fun_prop] lemma continuous_permOverlap (τ : Equiv.Perm ℕ) : Continuous (permOverlap τ) :=
  continuous_pi fun p ↦ continuous_apply (τ p.1, τ p.2)

/-- The diagonal replica permutation map `permOverlap τ` is measurable on `OverlapArray`. -/
@[fun_prop] lemma measurable_permOverlap (τ : Equiv.Perm ℕ) : Measurable (permOverlap τ) :=
  (continuous_permOverlap τ).measurable

/-- Weak exchangeability of `μ ∈ ProbabilityMeasure OverlapArray`: invariance under `permOverlap τ`
for every finitely supported permutation `τ : Equiv.Perm ℕ`. -/
def IsWeaklyExchangeable (μ : ProbabilityMeasure OverlapArray) : Prop :=
  ∀ τ : Equiv.Perm ℕ, {k | τ k ≠ k}.Finite → μ.map (permOverlap τ) = μ

/-- Definitional unfolding of `IsWeaklyExchangeable`. -/
lemma isWeaklyExchangeable_def (μ : ProbabilityMeasure OverlapArray) : IsWeaklyExchangeable μ =
    (∀ τ : Equiv.Perm ℕ, {k | τ k ≠ k}.Finite → μ.map (permOverlap τ) = μ) := by rfl

/-- Characterization of `IsWeaklyExchangeable μ` by invariance under all finitely supported
permutations of `ℕ`. -/
@[simp, grind =] lemma isWeaklyExchangeable_iff {μ : ProbabilityMeasure OverlapArray} :
    IsWeaklyExchangeable μ ↔
      ∀ τ : Equiv.Perm ℕ, {k | τ k ≠ k}.Finite → μ.map (permOverlap τ) = μ := by rfl

/-- Weak exchangeability (invariance under finitely supported permutations of `ℕ`) is equivalent
to invariance under **all** bijections `τ : Equiv.Perm ℕ`. -/
theorem isWeaklyExchangeable_iff_forall_perm {μ : ProbabilityMeasure OverlapArray} :
    IsWeaklyExchangeable μ ↔ ∀ τ : Equiv.Perm ℕ, μ.map (permOverlap τ) = μ := by
  refine ⟨fun h τ ↦ ?_, fun h τ _ ↦ h τ⟩
  have hsmul : SMulInvariantMeasure TauCeti.FinitaryPerm OverlapArray
      (μ : Measure OverlapArray) := ⟨fun g s hs ↦ by
    have hfin : {k | (TauCeti.FinitaryPerm.toPerm g)⁻¹ k ≠ k}.Finite :=
      (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm g⁻¹).subset fun k hk ↦ by
        simp only [TauCeti.FinitaryPerm.toPerm_inv, MulAction.mem_fixedBy, Equiv.Perm.smul_def,
          mem_compl_iff]; exact hk
    have hmap := congrArg ProbabilityMeasure.toMeasure (h (TauCeti.FinitaryPerm.toPerm g)⁻¹ hfin)
    rw [ProbabilityMeasure.toMeasure_map] at hmap
    have hfun : (fun Q : OverlapArray ↦ g • Q) = permOverlap (TauCeti.FinitaryPerm.toPerm g)⁻¹ := by
      ext Q p; simp [TauCeti.Probability.finitaryPerm_smul_array_apply]
    rw [hfun, ← Measure.map_apply (measurable_permOverlap _) hs, hmap]⟩
  have hj := TauCeti.Probability.jointlyExchangeable_of_smulInvariantMeasure
    (ρ := (μ : Measure OverlapArray))
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, permOverlap_def]
  simpa only [Measure.map_id'] using TauCeti.Probability.jointlyExchangeable_iff.mp hj τ

/-- Weak exchangeability of `μ` on `OverlapArray` is equivalent to `TauCeti`'s
`JointlyExchangeable` predicate for the coordinate array `(p, Q) ↦ Q p`. -/
theorem isWeaklyExchangeable_iff_jointlyExchangeable {μ : ProbabilityMeasure OverlapArray} :
    IsWeaklyExchangeable μ ↔
      TauCeti.Probability.JointlyExchangeable (μ : Measure OverlapArray) (fun p Q ↦ Q p) := by
  rw [isWeaklyExchangeable_iff_forall_perm, TauCeti.Probability.jointlyExchangeable_iff]
  refine forall_congr' fun τ ↦ ?_
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map,
    permOverlap_def, Measure.map_id']

/-- An exchangeable replica overlap law on `OverlapArray` is a weakly exchangeable probability
measure supported on `psdOverlapCone`. -/
def IsReplicaOverlapLaw (μ : ProbabilityMeasure OverlapArray) : Prop :=
  IsWeaklyExchangeable μ ∧ (μ : Measure OverlapArray) psdOverlapCone = 1

/-- Definitional unfolding of `IsReplicaOverlapLaw`. -/
lemma isReplicaOverlapLaw_def (μ : ProbabilityMeasure OverlapArray) : IsReplicaOverlapLaw μ =
    (IsWeaklyExchangeable μ ∧ (μ : Measure OverlapArray) psdOverlapCone = 1) := by rfl

/-- Characterization of `IsReplicaOverlapLaw μ` as weak exchangeability together with full mass on
`psdOverlapCone`. -/
@[simp, grind =] lemma isReplicaOverlapLaw_iff {μ : ProbabilityMeasure OverlapArray} :
    IsReplicaOverlapLaw μ ↔
      IsWeaklyExchangeable μ ∧ (μ : Measure OverlapArray) psdOverlapCone = 1 := by rfl

section HilbertOverlapGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_closedBall_mem_Icc (u w : Metric.closedBall (0 : H) 1) :
    ⟪(u : H), (w : H)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hu : ‖(u : H)‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp u.property
  have hw : ‖(w : H)‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp w.property
  exact abs_le.mp ((abs_real_inner_le_norm (u : H) (w : H)).trans
    ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by linarith)))

/-- Continuous Gram overlap map sending a replica sequence in the closed unit ball of a real
Hilbert space `H` to its array of pairwise inner products in `OverlapArray`. -/
def hilbertOverlapMap (v : ℕ → Metric.closedBall (0 : H) 1) : OverlapArray :=
  fun p ↦ ⟨⟪(v p.1 : H), (v p.2 : H)⟫, inner_closedBall_mem_Icc (v p.1) (v p.2)⟩

/-- Pointwise real value of `hilbertOverlapMap`:
`(hilbertOverlapMap v p : ℝ) = ⟪(v p.1 : H), (v p.2 : H)⟫`. -/
@[simp, grind =] lemma hilbertOverlapMap_coe_apply (v : ℕ → Metric.closedBall (0 : H) 1)
    (p : ℕ × ℕ) : (hilbertOverlapMap v p : ℝ) = ⟪(v p.1 : H), (v p.2 : H)⟫ := by rfl

/-- The Gram overlap map `hilbertOverlapMap` is continuous for the product topologies. -/
@[fun_prop] lemma continuous_hilbertOverlapMap : Continuous (hilbertOverlapMap (H := H)) :=
  continuous_pi fun p ↦ Continuous.subtype_mk
    (Continuous.inner (continuous_subtypeVal.comp (continuous_apply p.1))
      (continuous_subtypeVal.comp (continuous_apply p.2))) _

/-- Every Gram array `hilbertOverlapMap v` lies in the symmetric positive-semidefinite cone
`psdOverlapCone`. -/
lemma hilbertOverlapMap_mem_psdOverlapCone (v : ℕ → Metric.closedBall (0 : H) 1) :
    hilbertOverlapMap v ∈ psdOverlapCone := ⟨fun ℓ ℓ' ↦ Subtype.ext
  (real_inner_comm (v ℓ' : H) (v ℓ : H)), fun n c ↦ by
  have hnorm : ∑ ℓ : Fin n, ∑ ℓ' : Fin n,
      c ℓ * c ℓ' * overlapCoord ℓ ℓ' (hilbertOverlapMap v) =
      ‖∑ ℓ : Fin n, c ℓ • (v ℓ : H)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    simp only [hilbertOverlapMap_coe_apply, overlapCoord_apply, real_inner_smul_left,
      real_inner_smul_right]; ring
  exact hnorm ▸ sq_nonneg _⟩
end HilbertOverlapGeometry

section GibbsReplicaLawDef
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H]

/-- Annealed infinite-replica probability measure `𝔼 G^{⊗∞}` on `(Metric.closedBall 0 1)^ℕ`
associated to a random Borel probability measure `G` on the closed unit ball of `H`. -/
noncomputable def gibbsReplicaInfiniteLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    ProbabilityMeasure (ℕ → Metric.closedBall (0 : H) 1) :=
  ⟨P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)),
    isProbabilityMeasure_bind
      (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable
      (.of_forall fun _ ↦ inferInstance)⟩

/-- Definitional characterization of the underlying measure of `gibbsReplicaInfiniteLaw`. -/
lemma gibbsReplicaInfiniteLaw_def (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    (gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)) =
      P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦
        (G ω : Measure (Metric.closedBall (0 : H) 1)) := by rfl

/-- Evaluation of `gibbsReplicaInfiniteLaw P G hG` on a measurable set `E` as a Lebesgue integral
of the quenched infinite-product probabilities. -/
@[simp, grind =] lemma gibbsReplicaInfiniteLaw_toMeasure_apply (P : Measure Ω)
    [IsProbabilityMeasure P] (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1))
    (hG : Measurable G) {E : Set (ℕ → Metric.closedBall (0 : H) 1)} (hE : MeasurableSet E) :
    (gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)) E =
      ∫⁻ ω, Measure.infinitePi
        (fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1))) E ∂P :=
  Measure.bind_apply hE (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable
end GibbsReplicaLawDef

section GibbsOverlapLawDef
variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Gibbs replica overlap law `μ_G = (hilbertOverlapMap)_* (𝔼 G^{⊗∞})` in
`ProbabilityMeasure OverlapArray`. -/
noncomputable def gibbsOverlapLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    ProbabilityMeasure OverlapArray :=
  (gibbsReplicaInfiniteLaw P G hG).map hilbertOverlapMap

/-- Definitional unfolding of `gibbsOverlapLaw` as a pushforward along `hilbertOverlapMap`. -/
lemma gibbsOverlapLaw_def (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    gibbsOverlapLaw P G hG = (gibbsReplicaInfiniteLaw P G hG).map hilbertOverlapMap := by rfl

/-- Underlying measure of `gibbsOverlapLaw P G hG` as the pushforward of `gibbsReplicaInfiniteLaw`
along `hilbertOverlapMap`. -/
@[simp, grind =] lemma gibbsOverlapLaw_toMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    (gibbsOverlapLaw P G hG : Measure OverlapArray) =
      (gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)).map
        hilbertOverlapMap := by rfl
end GibbsOverlapLawDef

/-- The `n`-replica Ghirlanda–Guerra defect `Δ_n(μ; ψ, f)` of `μ ∈ ProbabilityMeasure OverlapArray`
for `ψ : (Fin n × Fin n → [-1, 1]) → ℝ` and `f : [-1, 1] → ℝ`. -/
noncomputable def ghirlandaGuerraDefect (n : ℕ) (μ : ProbabilityMeasure OverlapArray)
    (ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ) : ℝ :=
  (∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray)) -
    (1 / (n : ℝ)) * (∫ Q, ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
      (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) -
    (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
      ∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray)

/-- Definitional expansion of the `n`-replica Ghirlanda–Guerra defect `ghirlandaGuerraDefect`. -/
lemma ghirlandaGuerraDefect_def (n : ℕ) (μ : ProbabilityMeasure OverlapArray)
    (ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    ghirlandaGuerraDefect n μ ψ f =
      (∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray)) -
        (1 / (n : ℝ)) * (∫ Q, ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
          (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) -
        (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) := by rfl

/-- Exact Ghirlanda–Guerra identities: `Δ_n(μ; ψ, f) = 0` for all `n ≥ 2` and bounded Borel
`ψ` and `f`. -/
def SatisfiesGhirlandaGuerra (μ : ProbabilityMeasure OverlapArray) : Prop :=
  ∀ n ≥ 2, ∀ (ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ),
    Measurable ψ → (∃ M, ∀ x, |ψ x| ≤ M) →
      Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ghirlandaGuerraDefect n μ ψ f = 0

/-- Definitional unfolding of `SatisfiesGhirlandaGuerra`. -/
lemma satisfiesGhirlandaGuerra_def (μ : ProbabilityMeasure OverlapArray) :
    SatisfiesGhirlandaGuerra μ =
      (∀ n ≥ 2, ∀ (ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ),
        Measurable ψ → (∃ M, ∀ x, |ψ x| ≤ M) →
          Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ghirlandaGuerraDefect n μ ψ f = 0) := by rfl

/-- Characterization of `SatisfiesGhirlandaGuerra μ` by vanishing of `ghirlandaGuerraDefect` on
all `n ≥ 2` and bounded Borel test functions. -/
@[simp, grind =] lemma satisfiesGhirlandaGuerra_iff {μ : ProbabilityMeasure OverlapArray} :
    SatisfiesGhirlandaGuerra μ ↔
      ∀ n ≥ 2, ∀ (ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ),
        Measurable ψ → (∃ M, ∀ x, |ψ x| ≤ M) →
          Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ghirlandaGuerraDefect n μ ψ f = 0 := by rfl

/-- Asymptotic Ghirlanda–Guerra identities: `Δ_n(μs k; ψ, f) → 0` as `k → ∞` for all `n ≥ 2` and
continuous `ψ` and `f`. -/
def SatisfiesAsymptoticGhirlandaGuerra (μs : ℕ → ProbabilityMeasure OverlapArray) : Prop :=
  ∀ n ≥ 2, ∀ (ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
    Tendsto (fun k ↦ ghirlandaGuerraDefect n (μs k) ψ f) atTop (𝓝 0)

/-- Definitional unfolding of `SatisfiesAsymptoticGhirlandaGuerra`. -/
lemma satisfiesAsymptoticGhirlandaGuerra_def (μs : ℕ → ProbabilityMeasure OverlapArray) :
    SatisfiesAsymptoticGhirlandaGuerra μs =
      (∀ n ≥ 2, ∀ (ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
        (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
        Tendsto (fun k ↦ ghirlandaGuerraDefect n (μs k) ψ f) atTop (𝓝 0)) := by rfl

/-- Characterization of `SatisfiesAsymptoticGhirlandaGuerra μs` by convergence of
`ghirlandaGuerraDefect` to `0` on all `n ≥ 2` and continuous test functions. -/
@[simp, grind =] lemma satisfiesAsymptoticGhirlandaGuerra_iff
    {μs : ℕ → ProbabilityMeasure OverlapArray} : SatisfiesAsymptoticGhirlandaGuerra μs ↔
      ∀ n ≥ 2, ∀ (ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
        (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
        Tendsto (fun k ↦ ghirlandaGuerraDefect n (μs k) ψ f) atTop (𝓝 0) := by rfl

/-- Three-replica ultrametric set `𝓤_{0, 1, 2} = {Q | min(Q_{0, 2}, Q_{1, 2}) ≤ Q_{0, 1}}`. -/
def ultrametricSet012 : Set OverlapArray := {Q | min (Q (0, 2)) (Q (1, 2)) ≤ Q (0, 1)}

/-- Definitional characterization of the three-replica ultrametric set `ultrametricSet012`. -/
lemma ultrametricSet012_def :
    ultrametricSet012 = {Q : OverlapArray | min (Q (0, 2)) (Q (1, 2)) ≤ Q (0, 1)} := by rfl

/-- Membership criterion for the three-replica ultrametric set `ultrametricSet012`. -/
@[simp, grind =] lemma mem_ultrametricSet012_iff {Q : OverlapArray} :
    Q ∈ ultrametricSet012 ↔ min (Q (0, 2)) (Q (1, 2)) ≤ Q (0, 1) := by rfl

/-- Infinite ultrametric overlap cone `𝓤_∞` of arrays in `psdOverlapCone` satisfying
`min(Q_{ℓ₁, ℓ₃}, Q_{ℓ₂, ℓ₃}) ≤ Q_{ℓ₁, ℓ₂}` for all pairwise distinct `ℓ₁, ℓ₂, ℓ₃ : ℕ`. -/
def ultrametricCone : Set OverlapArray :=
  {Q ∈ psdOverlapCone | ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ, ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ →
    min (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃)) ≤ Q (ℓ₁, ℓ₂)}

/-- Definitional characterization of the infinite ultrametric overlap cone `ultrametricCone`. -/
lemma ultrametricCone_def : ultrametricCone =
    {Q ∈ psdOverlapCone | ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ, ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ →
      min (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃)) ≤ Q (ℓ₁, ℓ₂)} := by rfl

/-- Membership criterion for the infinite ultrametric overlap cone `ultrametricCone`. -/
@[simp, grind =] lemma mem_ultrametricCone_iff {Q : OverlapArray} :
    Q ∈ ultrametricCone ↔ Q ∈ psdOverlapCone ∧
      ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ, ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ →
        min (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃)) ≤ Q (ℓ₁, ℓ₂) := by rfl

/-- Ultrametric overlap support predicate `μ(𝓤_{0, 1, 2}) = 1`. -/
def HasUltrametricSupport (μ : ProbabilityMeasure OverlapArray) : Prop :=
  (μ : Measure OverlapArray) ultrametricSet012 = 1

/-- Definitional unfolding of `HasUltrametricSupport`. -/
lemma hasUltrametricSupport_def (μ : ProbabilityMeasure OverlapArray) :
    HasUltrametricSupport μ = ((μ : Measure OverlapArray) ultrametricSet012 = 1) := by rfl

/-- Characterization of `HasUltrametricSupport μ` as full mass on `ultrametricSet012`. -/
@[simp, grind =] lemma hasUltrametricSupport_iff {μ : ProbabilityMeasure OverlapArray} :
    HasUltrametricSupport μ ↔ (μ : Measure OverlapArray) ultrametricSet012 = 1 := by rfl

/-- The symmetric positive-semidefinite cone `psdOverlapCone` is closed in `OverlapArray`. -/
theorem isClosed_psdOverlapCone : IsClosed psdOverlapCone := by
  have h1 : IsClosed {Q : OverlapArray | ∀ ℓ ℓ', Q (ℓ, ℓ') = Q (ℓ', ℓ)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun ℓ ↦ isClosed_iInter fun ℓ' ↦
      isClosed_eq (continuous_apply (ℓ, ℓ')) (continuous_apply (ℓ', ℓ))
  have h2 : IsClosed {Q : OverlapArray | ∀ (n : ℕ) (c : Fin n → ℝ),
      0 ≤ ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' Q} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
  exact h1.inter h2

/-- The unit-diagonal positive-semidefinite cone `unitPsdOverlapCone` is closed in
`OverlapArray`. -/
theorem isClosed_unitPsdOverlapCone : IsClosed unitPsdOverlapCone := by
  change IsClosed (psdOverlapCone ∩ {Q : OverlapArray | ∀ ℓ, overlapCoord ℓ ℓ Q = 1})
  refine isClosed_psdOverlapCone.inter ?_; simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun ℓ ↦ isClosed_eq (continuous_overlapCoord ℓ ℓ) continuous_const

/-- The three-replica ultrametric set `ultrametricSet012` is closed in `OverlapArray`. -/
theorem isClosed_ultrametricSet012 : IsClosed ultrametricSet012 :=
  isClosed_le ((continuous_apply (0, 2)).min (continuous_apply (1, 2))) (continuous_apply (0, 1))

/-- The infinite ultrametric overlap cone `ultrametricCone` is closed in `OverlapArray`. -/
theorem isClosed_ultrametricCone : IsClosed ultrametricCone := by
  change IsClosed (psdOverlapCone ∩ {Q : OverlapArray | ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ,
    ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ → min (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃)) ≤ Q (ℓ₁, ℓ₂)})
  refine isClosed_psdOverlapCone.inter ?_; simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun ℓ₁ ↦ isClosed_iInter fun ℓ₂ ↦ isClosed_iInter fun ℓ₃ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply (ℓ₁, ℓ₃)).min (continuous_apply (ℓ₂, ℓ₃)))
        (continuous_apply (ℓ₁, ℓ₂))

/-- For a weakly exchangeable probability measure `μ` on `OverlapArray` and a finitely supported
permutation `τ : Equiv.Perm ℕ`, integrating any measurable function `F : OverlapArray → ℝ` against
`permOverlap τ` leaves the integral unchanged. -/
theorem integral_permOverlap_eq {μ : ProbabilityMeasure OverlapArray}
    (hμ : IsWeaklyExchangeable μ) {τ : Equiv.Perm ℕ} (hτ : {k | τ k ≠ k}.Finite)
    {F : OverlapArray → ℝ} (hF : Measurable F) :
    ∫ Q, F (permOverlap τ Q) ∂(μ : Measure OverlapArray) =
      ∫ Q, F Q ∂(μ : Measure OverlapArray) := by
  have hmap : (μ : Measure OverlapArray).map (permOverlap τ) = (μ : Measure OverlapArray) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (hμ τ hτ)
  rw [← integral_map (measurable_permOverlap τ).aemeasurable hF.aestronglyMeasurable, hmap]

section GibbsOverlapProperties
variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- The Gram overlap map `hilbertOverlapMap` is Borel measurable on a separable Hilbert space. -/
@[fun_prop] lemma measurable_hilbertOverlapMap : Measurable (hilbertOverlapMap (H := H)) :=
  continuous_hilbertOverlapMap.measurable

/-- Every Gibbs replica overlap law `gibbsOverlapLaw P G hG` is invariant under **every** bijection
`τ : Equiv.Perm ℕ`. -/
theorem map_permOverlap_gibbsOverlapLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G)
    (τ : Equiv.Perm ℕ) : (gibbsOverlapLaw P G hG).map (permOverlap τ) = gibbsOverlapLaw P G hG := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, gibbsOverlapLaw_toMeasure,
    Measure.map_map (measurable_permOverlap τ) measurable_hilbertOverlapMap,
    show permOverlap τ ∘ hilbertOverlapMap (H := H) =
      hilbertOverlapMap (H := H) ∘ (fun v i ↦ v (τ i)) from rfl,
    ← Measure.map_map measurable_hilbertOverlapMap
      (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))]
  congr 1
  have hmG : AEMeasurable
      (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1))) P :=
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable
  rw [gibbsReplicaInfiniteLaw_def,
    Measure.map_bind hmG (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i)).aemeasurable]
  refine Measure.bind_congr_right (.of_forall fun ω ↦ ?_)
  simpa using TauCeti.MeasureTheory.map_infinitePi_comp_injective (G ω) τ.injective measurable_id

/-- Every Gibbs replica overlap law assigns full probability mass `1` to `psdOverlapCone`. -/
theorem gibbsOverlapLaw_psdOverlapCone_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    (gibbsOverlapLaw P G hG : Measure OverlapArray) psdOverlapCone = 1 := by
  have huniv : hilbertOverlapMap (H := H) ⁻¹' psdOverlapCone = Set.univ :=
    Set.eq_univ_of_forall hilbertOverlapMap_mem_psdOverlapCone
  rw [gibbsOverlapLaw_toMeasure,
    Measure.map_apply measurable_hilbertOverlapMap isClosed_psdOverlapCone.measurableSet,
    huniv, measure_univ]

/-- Every Gibbs replica overlap law `gibbsOverlapLaw P G hG` is an exchangeable replica overlap
law (`IsReplicaOverlapLaw`). -/
theorem isReplicaOverlapLaw_gibbsOverlapLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G) :
    IsReplicaOverlapLaw (gibbsOverlapLaw P G hG) :=
  ⟨fun τ _ ↦ map_permOverlap_gibbsOverlapLaw P G hG τ,
    gibbsOverlapLaw_psdOverlapCone_eq_one P G hG⟩

/-- If `G ω` is `P`-almost surely supported on the unit sphere `{u | ‖(u : H)‖ = 1}` inside the
closed unit ball of `H`, then `gibbsOverlapLaw P G hG` is supported on `unitPsdOverlapCone`. -/
theorem gibbsOverlapLaw_unitPsdOverlapCone_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G)
    (hsphere : ∀ᵐ ω ∂P, (G ω : Measure (Metric.closedBall (0 : H) 1))
      {u : Metric.closedBall (0 : H) 1 | ‖(u : H)‖ = 1} = 1) :
    (gibbsOverlapLaw P G hG : Measure OverlapArray) unitPsdOverlapCone = 1 := by
  let S : Set (Metric.closedBall (0 : H) 1) := {u | ‖(u : H)‖ = 1}
  have hSclosed : IsClosed S :=
    isClosed_eq (continuous_norm.comp continuous_subtypeVal) continuous_const
  let S_inf : Set (ℕ → Metric.closedBall (0 : H) 1) := {v | ∀ ℓ, v ℓ ∈ S}
  have hSinf_meas : MeasurableSet S_inf := by
    have hEq : S_inf = ⋂ ℓ : ℕ, (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦ v ℓ) ⁻¹' S := by
      ext v; simp [S_inf]
    exact hEq ▸ MeasurableSet.iInter fun ℓ ↦ hSclosed.measurableSet.preimage (measurable_pi_apply ℓ)
  have hsub : S_inf ⊆ hilbertOverlapMap ⁻¹' unitPsdOverlapCone := fun v hv ↦
    ⟨hilbertOverlapMap_mem_psdOverlapCone v, fun ℓ ↦ by
      have h1 : ‖(v ℓ : H)‖ = 1 := hv ℓ; simp [overlapCoord_apply, hilbertOverlapMap_coe_apply, h1]⟩
  rw [gibbsOverlapLaw_toMeasure,
    Measure.map_apply measurable_hilbertOverlapMap isClosed_unitPsdOverlapCone.measurableSet]
  refine le_antisymm prob_le_one ?_
  have hSinf_one :
      (gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)) S_inf = 1 := by
    rw [gibbsReplicaInfiniteLaw_toMeasure_apply P G hG hSinf_meas]
    have hae : ∀ᵐ ω ∂P, Measure.infinitePi
        (fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1))) S_inf = 1 := by
      filter_upwards [hsphere] with ω hω
      rw [← mem_ae_iff_prob_eq_one hSinf_meas, mem_ae_iff]
      have hcompl : S_infᶜ = ⋃ ℓ : ℕ, (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦ v ℓ) ⁻¹' Sᶜ := by
        ext v; simp [S_inf]
      rw [hcompl]; refine measure_iUnion_null_iff.mpr fun ℓ ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply ℓ) hSclosed.measurableSet.compl,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1))) ℓ]
      exact mem_ae_iff.mp ((mem_ae_iff_prob_eq_one hSclosed.measurableSet).mpr hω)
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact hSinf_one.symm.le.trans (measure_mono hsub)
end GibbsOverlapProperties

end ProbabilityTheory
