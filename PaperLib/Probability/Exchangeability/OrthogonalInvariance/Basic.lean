module

public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Basic
public import TauCeti.Probability.Process.PathLaw.Mixture

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# Orthogonal Invariance, Gaussian Scale Mixtures, and Maxwell's Product Theorem

Euclidean orthogonal actions on coordinate tuples, orthogonal invariance for finite tuple laws,
path laws, and discrete-time processes, the centered Gaussian kernel and scale-mixture
constructions, and Maxwell's two-dimensional rotational characterization of centered real Gaussian
laws.

## Main declarations

* `PaperLib.ProbabilityTheory.euclideanTupleAct`,
  `PaperLib.ProbabilityTheory.IsOrthogonallyInvariantTupleLaw`,
  `PaperLib.ProbabilityTheory.IsOrthogonallyInvariantLaw`,
  `PaperLib.ProbabilityTheory.IsOrthogonallyInvariantProcess`,
  `PaperLib.ProbabilityTheory.not_isOrthogonallyInvariantTupleLaw_dirac_const`,
  `PaperLib.ProbabilityTheory.not_isOrthogonallyInvariantLaw_dirac_const`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantProcess_const_zero`,
  `PaperLib.ProbabilityTheory.not_isOrthogonallyInvariantProcess_const`: Euclidean orthogonal
  tuple action, orthogonal invariance for finite tuple laws, path laws, and discrete-time
  processes, and separation witnesses.
* `PaperLib.ProbabilityTheory.centeredGaussianKernel`,
  `PaperLib.ProbabilityTheory.gaussianScaleReadout`,
  `PaperLib.ProbabilityTheory.gaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.finiteGaussianScaleMixture`: centered Gaussian kernel `v ↦ N(0, v)`,
  Giry-measurable variance readout, and infinite / finite centered Gaussian scale mixtures.
* `PaperLib.ProbabilityTheory.eq_gaussianReal_of_forall_map_rotation_prod_eq`,
  `PaperLib.ProbabilityTheory.maxwell_rotation_prod_tfae`,
  `PaperLib.ProbabilityTheory.forall_map_rotation_prod_eq_iff_exists_gaussianReal`,
  `PaperLib.ProbabilityTheory.forall_map_rotation_prod_eq_iff_existsUnique_gaussianReal`:
  Maxwell's rotational characterization of centered real Gaussian probability measures.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open Complex (I)
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate Topology

namespace PaperLib.ProbabilityTheory

/-! ### Euclidean Orthogonal Action and Orthogonally Invariant Tuple Laws -/

section TupleLaw

/-- Induced coordinate action of a linear isometric equivalence of `EuclideanSpace ℝ (Fin n)` on
tuples `Fin n → ℝ`. -/
@[expose] def euclideanTupleAct {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  WithLp.ofLp (U (WithLp.toLp 2 x))

/-- Definitional expansion of `euclideanTupleAct U x`. -/
theorem euclideanTupleAct_def {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanTupleAct U x = WithLp.ofLp (U (WithLp.toLp 2 x)) := rfl

/-- Coordinatewise evaluation of `euclideanTupleAct U x` at index `i : Fin n`. -/
@[simp, grind =]
theorem euclideanTupleAct_apply {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    euclideanTupleAct U x i = (U (WithLp.toLp 2 x)).ofLp i := rfl

/-- `euclideanTupleAct U` is continuous on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_euclideanTupleAct {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (euclideanTupleAct U) :=
  (PiLp.continuous_ofLp 2 _).comp (U.continuous.comp (PiLp.continuous_toLp 2 _))

/-- `euclideanTupleAct U` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_euclideanTupleAct {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Measurable (euclideanTupleAct U) :=
  (continuous_euclideanTupleAct U).measurable

/-- The identity linear isometry acts trivially on `Fin n → ℝ`. -/
@[simp]
theorem euclideanTupleAct_refl {n : ℕ} (x : Fin n → ℝ) :
    euclideanTupleAct (.refl ℝ (EuclideanSpace ℝ (Fin n))) x = x := rfl

/-- Composition law for `euclideanTupleAct` along `LinearIsometryEquiv.trans`. -/
theorem euclideanTupleAct_trans {n : ℕ}
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanTupleAct (U.trans V) x = euclideanTupleAct V (euclideanTupleAct U x) := rfl

/-- Applying `U.symm` cancels `euclideanTupleAct U`. -/
@[simp]
theorem euclideanTupleAct_symm_apply {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanTupleAct U.symm (euclideanTupleAct U x) = x := by
  rw [euclideanTupleAct_def, euclideanTupleAct_def, WithLp.toLp_ofLp, U.symm_apply_apply,
    WithLp.ofLp_toLp]

/-- Applying `U` cancels `euclideanTupleAct U.symm`. -/
@[simp]
theorem euclideanTupleAct_apply_symm {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanTupleAct U (euclideanTupleAct U.symm x) = x := by
  rw [euclideanTupleAct_def, euclideanTupleAct_def, WithLp.toLp_ofLp, U.apply_symm_apply,
    WithLp.ofLp_toLp]

/-- Every Euclidean orthogonal transformation preserves the sum of squared coordinates. -/
theorem sum_sq_euclideanTupleAct {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    ∑ i : Fin n, (euclideanTupleAct U x i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (U (WithLp.toLp 2 x))
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (WithLp.toLp 2 x)
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  simp only [euclideanTupleAct_apply, ← h1, ← h2, U.norm_map]

private def castLEExtendIsometry {m n : ℕ} (hmn : m ≤ n)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let resL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin m ↦ u.ofLp (Fin.castLE hmn i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fwdL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun j : Fin n ↦
        if hj : j.val < m then (U (resL u)).ofLp ⟨j.val, hj⟩ else u.ofLp j
      map_add' := fun u v ↦ by
        ext j; simp only [PiLp.add_apply, map_add]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext j; simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]; split_ifs <;> simp }
  refine LinearIsometry.toLinearIsometryEquiv { toLinearMap := fwdL, norm_map' := fun u ↦ ?_ } rfl
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < m),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < m)]
  congr 1
  · have hbij1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), ‖(fwdL u).ofLp j‖ ^ 2 =
        ∑ i : Fin m, ‖(U (resL u)).ofLp i‖ ^ 2 :=
      Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun j hj ↦ by simp [fwdL, (Finset.mem_filter.mp hj).2]
    have hbij2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), ‖u.ofLp j‖ ^ 2 =
        ∑ i : Fin m, ‖(resL u).ofLp i‖ ^ 2 :=
      Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij1, hbij2, ← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2, U.norm_map]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [fwdL, (Finset.mem_filter.mp hj).2]

private theorem castLEExtendIsometry_apply_castLE {m n : ℕ} (hmn : m ≤ n)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) (i : Fin m) :
    euclideanTupleAct (castLEExtendIsometry hmn U) x (Fin.castLE hmn i) =
      euclideanTupleAct U (fun k : Fin m ↦ x (Fin.castLE hmn k)) i := by
  simp [euclideanTupleAct_apply, castLEExtendIsometry, i.isLt]; rfl

/-- A Borel measure `ρ` on `Fin n → ℝ` is an *orthogonally invariant tuple law* if it is invariant
under `euclideanTupleAct U` for every orthogonal transformation of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def IsOrthogonallyInvariantTupleLaw {n : ℕ} (ρ : Measure (Fin n → ℝ)) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ρ.map (euclideanTupleAct U) = ρ

/-- Definitional unfolding of `IsOrthogonallyInvariantTupleLaw ρ`. -/
@[grind =]
theorem isOrthogonallyInvariantTupleLaw_iff {n : ℕ} {ρ : Measure (Fin n → ℝ)} :
    IsOrthogonallyInvariantTupleLaw ρ ↔
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ρ.map (euclideanTupleAct U) = ρ := Iff.rfl

/-- Applying an orthogonal transformation preserves an orthogonally invariant tuple law. -/
theorem IsOrthogonallyInvariantTupleLaw.map_euclideanTupleAct {n : ℕ} {ρ : Measure (Fin n → ℝ)}
    (hρ : IsOrthogonallyInvariantTupleLaw ρ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ρ.map (euclideanTupleAct U) = ρ := hρ U

/-- `euclideanTupleAct U` is measure-preserving for any orthogonally invariant tuple law. -/
theorem IsOrthogonallyInvariantTupleLaw.measurePreserving_euclideanTupleAct {n : ℕ}
    {ρ : Measure (Fin n → ℝ)} (hρ : IsOrthogonallyInvariantTupleLaw ρ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (euclideanTupleAct U) ρ ρ :=
  ⟨measurable_euclideanTupleAct U, hρ U⟩

/-- The zero measure on `Fin n → ℝ` is an orthogonally invariant tuple law. -/
theorem isOrthogonallyInvariantTupleLaw_zero (n : ℕ) :
    IsOrthogonallyInvariantTupleLaw (0 : Measure (Fin n → ℝ)) := fun _ ↦ Measure.map_zero _

/-- Every orthogonally invariant tuple law is invariant under global coordinate negation. -/
theorem IsOrthogonallyInvariantTupleLaw.map_neg {n : ℕ} {ρ : Measure (Fin n → ℝ)}
    (hρ : IsOrthogonallyInvariantTupleLaw ρ) : ρ.map (fun x : Fin n → ℝ ↦ -x) = ρ := by
  have hneg : euclideanTupleAct (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) =
      fun x : Fin n → ℝ ↦ -x := by funext x i; simp
  simpa [hneg] using hρ (LinearIsometryEquiv.neg ℝ)

/-- Every orthogonally invariant tuple law is invariant under coordinate permutations. -/
theorem IsOrthogonallyInvariantTupleLaw.map_perm {n : ℕ} {ρ : Measure (Fin n → ℝ)}
    (hρ : IsOrthogonallyInvariantTupleLaw ρ) (σ : Equiv.Perm (Fin n)) :
    ρ.map (fun (x : Fin n → ℝ) (i : Fin n) ↦ x (σ i)) = ρ := by
  have hperm : euclideanTupleAct (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm) =
      fun (x : Fin n → ℝ) (i : Fin n) ↦ x (σ i) := by funext x i; simp
  simpa [hperm] using hρ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm)

/-- Restricting an orthogonally invariant tuple law on `Fin n → ℝ` to its first `m ≤ n` coordinates
via `Fin.castLE` yields an orthogonally invariant tuple law on `Fin m → ℝ`. -/
theorem IsOrthogonallyInvariantTupleLaw.map_castLE {m n : ℕ} (hmn : m ≤ n)
    {ρ : Measure (Fin n → ℝ)} (hρ : IsOrthogonallyInvariantTupleLaw ρ) :
    IsOrthogonallyInvariantTupleLaw
      (ρ.map fun (x : Fin n → ℝ) (i : Fin m) ↦ x (Fin.castLE hmn i)) := by
  intro U
  let proj : (Fin n → ℝ) → (Fin m → ℝ) := fun x i ↦ x (Fin.castLE hmn i)
  have hproj : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomm : euclideanTupleAct U ∘ proj =
      proj ∘ euclideanTupleAct (castLEExtendIsometry hmn U) :=
    funext fun x ↦ funext fun i ↦ (castLEExtendIsometry_apply_castLE hmn U x i).symm
  rw [Measure.map_map (measurable_euclideanTupleAct U) hproj, hcomm,
    ← Measure.map_map hproj (measurable_euclideanTupleAct _), hρ (castLEExtendIsometry hmn U)]

/-- Non-tautology witness: a Dirac mass at a nonzero constant vector on `Fin n → ℝ` (`n ≥ 1`) is
not orthogonally invariant. -/
theorem not_isOrthogonallyInvariantTupleLaw_dirac_const {n : ℕ} [NeZero n] {c : ℝ} (hc : c ≠ 0) :
    ¬ IsOrthogonallyInvariantTupleLaw (Measure.dirac fun _ : Fin n ↦ c) := by
  intro h
  have hneg := h.map_neg
  rw [Measure.map_dirac' (by fun_prop)] at hneg
  have hpt : (-(fun _ : Fin n ↦ c)) = fun _ : Fin n ↦ c := by
    by_contra hne
    have h1 := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ {fun _ : Fin n ↦ c}) hneg
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at h1
  have h0 := congrFun hpt 0
  simp only [Pi.neg_apply] at h0
  exact hc (by linarith)

end TupleLaw

/-! ### Orthogonally Invariant Path Laws and Processes -/

section PathAndProcess

/-- A Borel measure `ρ` on `ℕ → ℝ` is an *orthogonally invariant path law* if for every `n : ℕ`,
its `n`-prefix marginal is an orthogonally invariant tuple law on `Fin n → ℝ`. -/
@[expose] def IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ)) : Prop :=
  ∀ n : ℕ, IsOrthogonallyInvariantTupleLaw (ρ.map fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val)

/-- Definitional unfolding of `IsOrthogonallyInvariantLaw ρ`. -/
@[grind =]
theorem isOrthogonallyInvariantLaw_iff {ρ : Measure (ℕ → ℝ)} :
    IsOrthogonallyInvariantLaw ρ ↔
      ∀ n : ℕ, IsOrthogonallyInvariantTupleLaw (ρ.map fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val) :=
  Iff.rfl

/-- Prefix marginals of an orthogonally invariant path law are orthogonally invariant tuple laws. -/
theorem IsOrthogonallyInvariantLaw.prefixMarginal {ρ : Measure (ℕ → ℝ)}
    (hρ : IsOrthogonallyInvariantLaw ρ) (n : ℕ) :
    IsOrthogonallyInvariantTupleLaw (ρ.map fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val) := hρ n

/-- The zero measure on `ℕ → ℝ` is an orthogonally invariant path law. -/
theorem isOrthogonallyInvariantLaw_zero : IsOrthogonallyInvariantLaw (0 : Measure (ℕ → ℝ)) :=
  fun n ↦ by rw [Measure.map_zero]; exact isOrthogonallyInvariantTupleLaw_zero n

/-- Under an orthogonally invariant path law `ρ` on `ℕ → ℝ`, the canonical coordinate projections
form an exchangeable sequence (with no finiteness assumption on `ρ`). -/
theorem IsOrthogonallyInvariantLaw.exchangeable_coord {ρ : Measure (ℕ → ℝ)}
    (hρ : IsOrthogonallyInvariantLaw ρ) :
    TauCeti.Probability.Exchangeable ρ (fun m (x : ℕ → ℝ) ↦ x m) := by
  intro n σ
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def]
  let p_n : (ℕ → ℝ) → (Fin n → ℝ) := fun x i ↦ x i.val
  let q_σ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ y (σ i)
  have hp : Measurable p_n := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hq : Measurable q_σ := Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  change ρ.map (q_σ ∘ p_n) = ρ.map p_n
  rw [← Measure.map_map hq hp]
  exact (hρ n).map_perm σ

/-- Every finite orthogonally invariant path law on `ℕ → ℝ` is an exchangeable path law in the
sense of `TauCeti.Probability.ExchangeableLaw`. -/
theorem IsOrthogonallyInvariantLaw.exchangeableLaw {ρ : Measure (ℕ → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsOrthogonallyInvariantLaw ρ) : TauCeti.Probability.ExchangeableLaw ρ := by
  rw [← TauCeti.Probability.pathLaw_coord ρ]
  exact (TauCeti.Probability.exchangeable_iff_exchangeableLaw_pathLaw
    fun m ↦ (measurable_pi_apply m).aemeasurable).mp hρ.exchangeable_coord

/-- Every finite orthogonally invariant path law on `ℕ → ℝ` is invariant under global negation. -/
theorem IsOrthogonallyInvariantLaw.map_neg {ρ : Measure (ℕ → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsOrthogonallyInvariantLaw ρ) : ρ.map (fun x : ℕ → ℝ ↦ -x) = ρ := by
  let negInf : (ℕ → ℝ) → (ℕ → ℝ) := fun x ↦ -x
  have hmeas_neg : Measurable negInf :=
    Measurable.of_eval fun m ↦ measurable_neg.comp (measurable_pi_apply m)
  refine (TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm
  let p_n : (ℕ → ℝ) → (Fin n → ℝ) := fun x i ↦ x i.val
  let negFin : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ -y
  have hp : Measurable p_n := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hproj_eq : TauCeti.Probability.prefixProj ℝ n = p_n :=
    funext fun x ↦ funext fun i ↦ TauCeti.Probability.prefixProj_apply n x i
  rw [hproj_eq, Measure.map_map hp hmeas_neg]
  change ρ.map p_n = ρ.map (negFin ∘ p_n)
  rw [← Measure.map_map (by fun_prop) hp, (hρ n).map_neg]

/-- Non-tautology witness: a Dirac mass at a nonzero constant sequence on `ℕ → ℝ` is not an
orthogonally invariant path law. -/
theorem not_isOrthogonallyInvariantLaw_dirac_const {c : ℝ} (hc : c ≠ 0) :
    ¬ IsOrthogonallyInvariantLaw (Measure.dirac fun _ : ℕ ↦ c) := by
  intro h
  have h1 := h 1
  rw [Measure.map_dirac' (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)] at h1
  exact not_isOrthogonallyInvariantTupleLaw_dirac_const hc h1

/-- A real-valued discrete-time stochastic process `X : ℕ → Ω → ℝ` is *orthogonally invariant*
under `μ` if every coordinate `X m` is `μ`-almost everywhere measurable and its path law
`TauCeti.Probability.pathLaw μ X` is an orthogonally invariant path law. -/
def IsOrthogonallyInvariantProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : Prop :=
  (∀ m, AEMeasurable (X m) μ) ∧ IsOrthogonallyInvariantLaw (TauCeti.Probability.pathLaw μ X)

/-- Definitional unfolding of `IsOrthogonallyInvariantProcess μ X`. -/
@[grind =]
theorem isOrthogonallyInvariantProcess_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} :
    IsOrthogonallyInvariantProcess μ X ↔
      (∀ m, AEMeasurable (X m) μ) ∧
        IsOrthogonallyInvariantLaw (TauCeti.Probability.pathLaw μ X) := Iff.rfl

/-- Equivalent finite-prefix characterization of `IsOrthogonallyInvariantProcess`: every coordinate
is `μ`-almost everywhere measurable and every finite prefix law `prefixLaw μ X n` is an
orthogonally invariant tuple law. -/
theorem isOrthogonallyInvariantProcess_iff_forall_prefixLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} :
    IsOrthogonallyInvariantProcess μ X ↔
      (∀ m, AEMeasurable (X m) μ) ∧
        ∀ n : ℕ, IsOrthogonallyInvariantTupleLaw (TauCeti.Probability.prefixLaw μ X n) := by
  rw [isOrthogonallyInvariantProcess_iff]
  refine and_congr_right fun hX ↦ forall_congr' fun n ↦ ?_
  have hproj : (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val) = TauCeti.Probability.prefixProj ℝ n :=
    funext fun x ↦ funext fun i ↦ (TauCeti.Probability.prefixProj_apply n x i).symm
  rw [hproj, TauCeti.Probability.map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX) n]

/-- Every orthogonally invariant process under `μ` is exchangeable under `μ`. -/
theorem IsOrthogonallyInvariantProcess.exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsOrthogonallyInvariantProcess μ X) :
    TauCeti.Probability.Exchangeable μ X := by
  obtain ⟨hmeas, hpref⟩ := isOrthogonallyInvariantProcess_iff_forall_prefixLaw.mp hX
  intro n σ
  have hreidx := TauCeti.Probability.map_blockLaw_reindex μ
    (fun i : Fin n ↦ i.val) σ (fun j ↦ hmeas j.val)
  rw [← TauCeti.Probability.prefixLaw_def] at hreidx
  exact hreidx.symm.trans ((hpref n).map_perm σ)

/-- Under an orthogonally invariant path law `ρ` on `ℕ → ℝ`, the canonical coordinate process
`fun m x ↦ x m` is orthogonally invariant. -/
theorem IsOrthogonallyInvariantLaw.isOrthogonallyInvariantProcess_coord {ρ : Measure (ℕ → ℝ)}
    (hρ : IsOrthogonallyInvariantLaw ρ) :
    IsOrthogonallyInvariantProcess ρ (fun m (x : ℕ → ℝ) ↦ x m) :=
  ⟨fun m ↦ (measurable_pi_apply m).aemeasurable, by rwa [TauCeti.Probability.pathLaw_coord]⟩

/-- Positive witness: on any measurable space `(Ω, μ)`, the identically zero process is orthogonally
invariant under `μ`. -/
theorem isOrthogonallyInvariantProcess_const_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : IsOrthogonallyInvariantProcess μ (fun _ _ ↦ (0 : ℝ)) := by
  refine isOrthogonallyInvariantProcess_iff_forall_prefixLaw.mpr
    ⟨fun _ ↦ aemeasurable_const, fun n U ↦ ?_⟩
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.map_map (measurable_euclideanTupleAct U) measurable_const]
  congr 1; funext _
  rw [Function.comp_apply, euclideanTupleAct_def]
  change WithLp.ofLp (U 0) = 0
  rw [map_zero]; rfl

/-- Non-tautology witness: on a probability space `(Ω, μ)`, a nonzero constant process
`fun _ _ ↦ c` (`c ≠ 0`) is not orthogonally invariant under `μ`. -/
theorem not_isOrthogonallyInvariantProcess_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ} (hc : c ≠ 0) :
    ¬ IsOrthogonallyInvariantProcess μ (fun _ _ ↦ c) := by
  intro h
  have hlaw := h.2
  rw [TauCeti.Probability.pathLaw_def, Measure.map_const, measure_univ, one_smul] at hlaw
  exact not_isOrthogonallyInvariantLaw_dirac_const hc hlaw

end PathAndProcess

/-! ### Centered Gaussian Kernel, Variance Readout, and Scale Mixtures -/

section ScaleMixture

/-- Centered real Gaussian probability kernel `v ↦ N(0, v)` valued in `ProbabilityMeasure ℝ`. -/
@[expose] def centeredGaussianKernel (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v, inferInstance⟩

/-- Definitional expansion of `centeredGaussianKernel v`. -/
theorem centeredGaussianKernel_def (v : ℝ≥0) :
    centeredGaussianKernel v = ⟨gaussianReal 0 v, inferInstance⟩ := rfl

/-- Coercion of `centeredGaussianKernel v` to `Measure ℝ` equals `gaussianReal 0 v`. -/
@[simp, grind =]
theorem coe_centeredGaussianKernel (v : ℝ≥0) :
    (centeredGaussianKernel v : Measure ℝ) = gaussianReal 0 v := rfl

/-- `centeredGaussianKernel` is Giry-measurable from `ℝ≥0` to `ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_centeredGaussianKernel : Measurable centeredGaussianKernel :=
  (measurable_gaussianReal.comp (measurable_const.prodMk measurable_id)).subtype_mk

/-- Giry-measurable variance readout functional `𝒱(P) := max(0, -2 log Re P̂(1))` on
`ProbabilityMeasure ℝ`. -/
@[expose] def gaussianScaleReadout (P : ProbabilityMeasure ℝ) : ℝ≥0 :=
  Real.toNNReal (-2 * Real.log ((MeasureTheory.charFun (P : Measure ℝ) 1).re))

/-- Definitional expansion of `gaussianScaleReadout P`. -/
theorem gaussianScaleReadout_def (P : ProbabilityMeasure ℝ) :
    gaussianScaleReadout P =
      Real.toNNReal (-2 * Real.log ((MeasureTheory.charFun (P : Measure ℝ) 1).re)) := rfl

/-- The real part of `charFun P 1` equals `∫ x, cos x ∂P` for every finite Borel measure `P`. -/
theorem charFun_one_re_eq_integral_cos (P : Measure ℝ) [IsFiniteMeasure P] :
    (MeasureTheory.charFun P 1).re = ∫ x : ℝ, Real.cos x ∂P := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (((1 : ℝ) : ℂ) * x * I)) P := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all P fun x ↦ ?_)
    rw [show ((1 : ℝ) : ℂ) * x * I = (x : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_one]
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
  change (Complex.exp (((1 : ℝ) : ℂ) * x * I)).re = Real.cos x
  rw [show ((1 : ℝ) : ℂ) * x * I = (x : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Real coercion of `gaussianScaleReadout P` in terms of `∫ x, cos x ∂P`. -/
theorem coe_gaussianScaleReadout (P : ProbabilityMeasure ℝ) :
    (gaussianScaleReadout P : ℝ) =
      max 0 (-2 * Real.log (∫ x : ℝ, Real.cos x ∂(P : Measure ℝ))) := by
  rw [gaussianScaleReadout_def, Real.coe_toNNReal', max_comm, charFun_one_re_eq_integral_cos]

/-- `gaussianScaleReadout` is Borel measurable on `ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_gaussianScaleReadout : Measurable gaussianScaleReadout := by
  let κ : Kernel (ProbabilityMeasure ℝ) ℝ := ⟨Subtype.val, measurable_subtypeVal⟩
  have hchar : Measurable fun P : ProbabilityMeasure ℝ ↦ MeasureTheory.charFun (P : Measure ℝ) 1 :=
    by
    have hsm : StronglyMeasurable fun P : ProbabilityMeasure ℝ ↦
        ∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * I) ∂κ P :=
      (Measurable.stronglyMeasurable (by fun_prop)).integral_kernel
    exact (funext fun P ↦ charFun_apply_real 1 :
      (fun P : ProbabilityMeasure ℝ ↦ MeasureTheory.charFun (P : Measure ℝ) 1) =
        fun P ↦ ∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * I) ∂κ P) ▸ hsm.measurable
  exact measurable_real_toNNReal.comp
    (measurable_const.mul (Real.measurable_log.comp (Complex.continuous_re.measurable.comp hchar)))

/-- `gaussianScaleReadout` is a left inverse to `centeredGaussianKernel`. -/
@[simp]
theorem gaussianScaleReadout_centeredGaussianKernel (v : ℝ≥0) :
    gaussianScaleReadout (centeredGaussianKernel v) = v := by
  rw [gaussianScaleReadout_def, coe_centeredGaussianKernel, charFun_gaussianReal]
  have hexp :
      Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * I - (v : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) =
        ((Real.exp (-(v : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, Complex.ofReal_re, Real.log_exp, show -2 * (-(v : ℝ) / 2) = (v : ℝ) by ring,
    Real.toNNReal_coe]

/-- `centeredGaussianKernel` is injective on `ℝ≥0`. -/
theorem centeredGaussianKernel_injective : Function.Injective centeredGaussianKernel :=
  Function.LeftInverse.injective gaussianScaleReadout_centeredGaussianKernel

/-- Infinite centered Gaussian scale mixture `ℳ_∞(σ) = ∫ N(0, v)^{⊗ℕ} dσ(v)` on `ℕ → ℝ`, defined
as the de Finetti barycenter of `σ.map centeredGaussianKernel`. -/
@[expose] def gaussianScaleMixture (σ : Measure ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.deFinettiBarycenter (σ.map centeredGaussianKernel)

/-- Definitional expansion of `gaussianScaleMixture σ`. -/
theorem gaussianScaleMixture_def (σ : Measure ℝ≥0) :
    gaussianScaleMixture σ = Measure.deFinettiBarycenter (σ.map centeredGaussianKernel) := rfl

/-- Finite `n`-dimensional centered Gaussian scale mixture `ℳ_n(σ) = ∫ N(0, v)^{⊗n} dσ(v)` on
`Fin n → ℝ`. -/
@[expose] def finiteGaussianScaleMixture (n : ℕ) (σ : Measure ℝ≥0) : Measure (Fin n → ℝ) :=
  σ.bind fun v ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v

/-- Definitional expansion of `finiteGaussianScaleMixture n σ`. -/
theorem finiteGaussianScaleMixture_def (n : ℕ) (σ : Measure ℝ≥0) :
    finiteGaussianScaleMixture n σ =
      σ.bind fun v ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := rfl

/-- Explicit `Measure.bind` formula for `gaussianScaleMixture σ`. -/
theorem gaussianScaleMixture_eq_bind (σ : Measure ℝ≥0) :
    gaussianScaleMixture σ = σ.bind fun v ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v := by
  rw [gaussianScaleMixture_def, Measure.deFinettiBarycenter_def,
    Measure.bind_map measurable_centeredGaussianKernel.aemeasurable
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable]; rfl

private lemma measurable_pi_gaussianReal (n : ℕ) :
    Measurable fun v : ℝ≥0 ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := by
  simpa [ProbabilityMeasure.toMeasure_pi] using
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (ι := Fin n)
      centeredGaussianKernel measurable_centeredGaussianKernel

/-- When `σ` is a probability measure on `ℝ≥0`, `gaussianScaleMixture σ` is a probability measure.
-/
instance isProbabilityMeasure_gaussianScaleMixture (σ : Measure ℝ≥0) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (gaussianScaleMixture σ) := by
  rw [gaussianScaleMixture_def]; infer_instance

/-- When `σ` is a probability measure on `ℝ≥0`, `finiteGaussianScaleMixture n σ` is a probability
measure. -/
instance isProbabilityMeasure_finiteGaussianScaleMixture (n : ℕ) (σ : Measure ℝ≥0)
    [IsProbabilityMeasure σ] : IsProbabilityMeasure (finiteGaussianScaleMixture n σ) := by
  rw [finiteGaussianScaleMixture_def]
  exact isProbabilityMeasure_bind (measurable_pi_gaussianReal n).aemeasurable
    (.of_forall fun _ ↦ inferInstance)

/-- The infinite Gaussian scale mixture directed by the zero measure is `0`. -/
@[simp]
theorem gaussianScaleMixture_zero : gaussianScaleMixture 0 = 0 := by
  rw [gaussianScaleMixture_def, Measure.map_zero, Measure.deFinettiBarycenter_zero]

/-- The finite `n`-dimensional Gaussian scale mixture directed by the zero measure is `0`. -/
@[simp]
theorem finiteGaussianScaleMixture_zero (n : ℕ) : finiteGaussianScaleMixture n 0 = 0 := by
  rw [finiteGaussianScaleMixture_def, Measure.bind_zero_left]

/-- A Dirac point mass `δ_v` induces the centered Gaussian product law `N(0, v)^{⊗ℕ}`. -/
@[simp]
theorem gaussianScaleMixture_dirac (v : ℝ≥0) :
    gaussianScaleMixture (Measure.dirac v) =
      Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v := by
  rw [gaussianScaleMixture_def, Measure.map_dirac' measurable_centeredGaussianKernel,
    Measure.deFinettiBarycenter_dirac, coe_centeredGaussianKernel]

/-- A Dirac point mass `δ_v` induces the finite centered Gaussian product law `N(0, v)^{⊗n}`. -/
@[simp]
theorem finiteGaussianScaleMixture_dirac (n : ℕ) (v : ℝ≥0) :
    finiteGaussianScaleMixture n (Measure.dirac v) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := by
  rw [finiteGaussianScaleMixture_def, Measure.dirac_bind (measurable_pi_gaussianReal n)]

/-- The `n`-prefix marginal of `gaussianScaleMixture σ` equals `finiteGaussianScaleMixture n σ`. -/
@[simp]
theorem map_prefix_gaussianScaleMixture (n : ℕ) (σ : Measure ℝ≥0) :
    (gaussianScaleMixture σ).map (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val) =
      finiteGaussianScaleMixture n σ := by
  have hmeas_inf : Measurable fun v : ℝ≥0 ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v :=
    TauCeti.MeasureTheory.measurable_infinitePi_const.comp measurable_centeredGaussianKernel
  have hproj : Measurable fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.val :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [gaussianScaleMixture_eq_bind, finiteGaussianScaleMixture_def,
    Measure.map_bind hmeas_inf.aemeasurable hproj.aemeasurable]
  congr 1; funext v
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (centeredGaussianKernel v) n

end ScaleMixture

/-! ### Maxwell's Rotational Characterization of Centered Real Gaussian Laws -/

section Maxwell

private theorem eq_exp_of_continuous_mul_add {g : ℝ → ℝ} (hg_cont : Continuous g) (hg0 : g 0 = 1)
    (hg1_le : g 1 ≤ 1) (hmul : ∀ {u w : ℝ}, 0 ≤ u → 0 ≤ w → g (u + w) = g u * g w) :
    ∀ (u : ℝ), 0 ≤ u → g u = Real.exp (-(Real.toNNReal (-2 * Real.log (g 1)) : ℝ) * u / 2) := by
  have hpow_nat : ∀ (n : ℕ) {y : ℝ}, 0 ≤ y → g (n * y) = g y ^ n := fun n ↦ by
    induction n with
    | zero => intro y _; simpa using hg0
    | succ n ih =>
      intro y hy
      rw [show ((n + 1 : ℕ) : ℝ) * y = (n : ℝ) * y + y by push_cast; ring,
        hmul (by positivity) hy, ih hy, pow_succ]
  have hpos : ∀ {u : ℝ}, 0 ≤ u → 0 < g u := fun {u} hu ↦ by
    have htend : Tendsto (fun k : ℕ ↦ g (u * (2 : ℝ)⁻¹ ^ k)) atTop (𝓝 1) := by
      rw [← hg0]
      exact (hg_cont.tendsto 0).comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul u
    obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds zero_lt_one)).exists
    rw [show u = ((2 ^ k : ℕ) : ℝ) * (u * (2 : ℝ)⁻¹ ^ k) by
          push_cast; rw [← mul_assoc, mul_comm _ u, mul_assoc, ← mul_pow]; norm_num,
      hpow_nat (2 ^ k) (by positivity)]
    exact pow_pos hk _
  have hlog_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.log (g (a + b)) = Real.log (g a) + Real.log (g b) := fun ha hb ↦ by
    rw [hmul ha hb, Real.log_mul (hpos ha).ne' (hpos hb).ne']
  let L : ℝ →+ ℝ :=
    { toFun := fun x ↦ if 0 ≤ x then Real.log (g x) else -Real.log (g (-x))
      map_zero' := by simp [hg0]
      map_add' := fun x y ↦ by
        have hstep : ∀ {a b : ℝ}, 0 ≤ a → b < 0 →
            (if 0 ≤ a + b then Real.log (g (a + b)) else -Real.log (g (-(a + b)))) =
              Real.log (g a) + -Real.log (g (-b)) := fun {a b} ha hb ↦ by
          by_cases hab : 0 ≤ a + b
          · have h := hlog_add hab (by linarith : 0 ≤ -b)
            rw [show a + b + -b = a by ring] at h; rw [ite_eq_left hab]; linarith
          · have h := hlog_add ha (by linarith : 0 ≤ -(a + b))
            rw [show a + -(a + b) = -b by ring] at h; rw [ite_eq_right hab]; linarith
        by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
        · simp [hx, hy, add_nonneg hx hy, hlog_add hx hy]
        · simpa [hx, hy] using hstep hx (lt_of_not_ge hy)
        · rw [add_comm]; simpa [hx, hy, add_comm] using hstep hy (lt_of_not_ge hx)
        · have hxy : ¬ 0 ≤ x + y := by linarith
          simp only [hx, hy, hxy, ↓reduceIte, neg_add]
          rw [hlog_add (by linarith) (by linarith)]; ring }
  have hL_cont : Continuous L := by
    refine continuous_of_continuousAt_zero L (continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩)
    · exact (((hg_cont.comp continuous_neg).continuousAt.log (by simp [hg0])).neg
        |>.continuousWithinAt (s := Iio 0)).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun y hy ↦ by simp [L, not_le.mpr hy]) (by simp [L, hg0])
    · exact ((hg_cont.continuousAt.log (by simp [hg0])).continuousWithinAt
        (s := Ioi 0)).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by simp [L, hy.le]) (by simp [L])
  intro u hu
  have hLu : Real.log (g u) = u * Real.log (g 1) := by
    have h := map_real_smul L hL_cont u (1 : ℝ)
    simpa [L, hu, zero_le_one] using h
  have hv₀ : ((Real.toNNReal (-2 * Real.log (g 1)) : ℝ≥0) : ℝ) = -2 * Real.log (g 1) :=
    Real.coe_toNNReal _ (by linarith [Real.log_nonpos (hpos zero_le_one).le hg1_le])
  rw [← Real.exp_log (hpos hu), hLu, hv₀]; congr 1; ring

/-- **Maxwell's theorem (variance-readout reconstruction)**: if `P` is a Borel probability measure
on `ℝ` whose independent square `P.prod P` is invariant under every planar rotation, then
`P = gaussianReal 0 (gaussianScaleReadout ⟨P, inferInstance⟩)`. -/
theorem eq_gaussianReal_of_forall_map_rotation_prod_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hrot : ∀ θ : ℝ, (P.prod P).map (ContinuousLinearMap.rotation θ) = P.prod P) :
    P = gaussianReal 0 (gaussianScaleReadout ⟨P, inferInstance⟩) := by
  have hneg_P : P.map (fun x : ℝ ↦ -x) = P := by
    let rotPi : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.rotation Real.pi
    have hpi := congrArg (Measure.map Prod.fst) (hrot Real.pi)
    rw [Measure.map_map measurable_fst rotPi.measurable, Measure.map_fst_prod, measure_univ,
      one_smul] at hpi
    have hfst : Prod.fst ∘ rotPi = (fun x : ℝ ↦ -x) ∘ Prod.fst := by
      funext p; simp [rotPi, ContinuousLinearMap.rotation_apply]
    rwa [hfst, ← Measure.map_map measurable_neg measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul] at hpi
  have hchar_even : ∀ t : ℝ, MeasureTheory.charFun P (-t) = MeasureTheory.charFun P t := fun t ↦ by
    have hmul := charFun_map_mul (μ := P) (-1) t
    rw [show ((-1 : ℝ) * ·) = fun x : ℝ ↦ -x from funext fun x ↦ by ring, hneg_P] at hmul
    simpa using hmul.symm
  have hchar_real : ∀ t : ℝ, MeasureTheory.charFun P t = ((MeasureTheory.charFun P t).re : ℂ) :=
    fun t ↦ (Complex.conj_eq_iff_re.mp (by rw [← charFun_neg (μ := P) t, hchar_even])).symm
  let ψ : ℝ → ℝ := fun t ↦ (MeasureTheory.charFun P t).re
  have hψ_cont : Continuous ψ := Complex.continuous_re.comp MeasureTheory.continuous_charFun
  have hψ_even : ∀ t : ℝ, ψ (-t) = ψ t := fun t ↦ congrArg Complex.re (hchar_even t)
  have hfunc_rot : ∀ r θ : ℝ,
      MeasureTheory.charFun P (r * Real.cos θ) * MeasureTheory.charFun P (r * Real.sin θ) =
        MeasureTheory.charFun P r := by
    intro r θ
    let rot : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.rotation θ
    have hint1 : ∫ p : ℝ × ℝ, Complex.exp ((r : ℂ) * p.1 * I) ∂((P.prod P).map rot) =
        ∫ p : ℝ × ℝ, Complex.exp ((r : ℂ) * p.1 * I) ∂(P.prod P) := by rw [hrot θ]
    rw [integral_map rot.measurable.aemeasurable (by fun_prop)] at hint1
    have hlhs : ∫ p : ℝ × ℝ, Complex.exp ((r : ℂ) * (rot p).1 * I) ∂(P.prod P) =
        MeasureTheory.charFun P (r * Real.cos θ) * MeasureTheory.charFun P (r * Real.sin θ) := by
      have hfactor : (fun p : ℝ × ℝ ↦ Complex.exp ((r : ℂ) * (rot p).1 * I)) =
          fun p : ℝ × ℝ ↦ Complex.exp (((r * Real.cos θ : ℝ) : ℂ) * p.1 * I) *
            Complex.exp (((r * Real.sin θ : ℝ) : ℂ) * p.2 * I) := by
        funext p; rw [← Complex.exp_add]; congr 1
        simp only [rot, ContinuousLinearMap.rotation_apply, smul_eq_mul]; push_cast; ring
      rw [hfactor, integral_prod_mul (fun u : ℝ ↦ Complex.exp (((r * Real.cos θ : ℝ) : ℂ) * u * I))
        (fun u : ℝ ↦ Complex.exp (((r * Real.sin θ : ℝ) : ℂ) * u * I)),
        ← charFun_apply_real, ← charFun_apply_real]
    have hrhs :
        ∫ p : ℝ × ℝ, Complex.exp ((r : ℂ) * p.1 * I) ∂(P.prod P) = MeasureTheory.charFun P r := by
      rw [show (fun p : ℝ × ℝ ↦ Complex.exp ((r : ℂ) * p.1 * I)) =
          fun p ↦ Complex.exp ((r : ℂ) * p.1 * I) * (1 : ℂ) from funext fun _ ↦ (mul_one _).symm,
        integral_prod_mul (fun u : ℝ ↦ Complex.exp ((r : ℂ) * u * I)) (fun _ : ℝ ↦ (1 : ℂ)),
        integral_const]
      simp [charFun_apply_real]
    exact hlhs ▸ hrhs ▸ hint1
  have hψ_pyth : ∀ a b : ℝ, ψ a * ψ b = ψ (√(a ^ 2 + b ^ 2)) := by
    intro a b
    let z : ℂ := ⟨a, b⟩
    have hz_norm : ‖z‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    have hc := hfunc_rot ‖z‖ z.arg
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hz_norm, hchar_real a, hchar_real b,
      hchar_real √(a ^ 2 + b ^ 2), ← Complex.ofReal_mul] at hc
    exact Complex.ofReal_injective hc
  let g : ℝ → ℝ := fun u ↦ ψ (√u)
  have hg_eq := eq_exp_of_continuous_mul_add (g := g) (hψ_cont.comp Real.continuous_sqrt)
    (by simp [g, ψ])
    (by
      have h1 : |ψ 1| ≤ ‖MeasureTheory.charFun P (1 : ℝ)‖ := Complex.abs_re_le_norm _
      have h2 : ‖MeasureTheory.charFun P (1 : ℝ)‖ ≤ 1 := norm_charFun_le_one (1 : ℝ)
      simpa [g] using (le_abs_self (ψ 1)).trans (h1.trans h2))
    (fun {u w} hu hw ↦ by dsimp [g]; rw [hψ_pyth (√u) (√w), Real.sq_sqrt hu, Real.sq_sqrt hw])
  let P_prob : ProbabilityMeasure ℝ := ⟨P, inferInstance⟩
  change P = gaussianReal 0 (gaussianScaleReadout P_prob)
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  have ht : (MeasureTheory.charFun P t).re = g (t ^ 2) := by
    change ψ t = ψ √(t ^ 2)
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, hψ_even]
  have hg1 : g 1 = (MeasureTheory.charFun (P_prob : Measure ℝ) 1).re := by simp [g, ψ, P_prob]
  have hre_eq : (MeasureTheory.charFun P t).re =
      Real.exp (-(gaussianScaleReadout P_prob : ℝ) * t ^ 2 / 2) := by
    rw [ht, hg_eq (t ^ 2) (sq_nonneg t), hg1, ← gaussianScaleReadout_def]
  rw [hchar_real t, hre_eq, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- **Maxwell's rotational characterization of centered real Gaussian laws (`List.TFAE` form)**:
for a Borel probability measure `P` on `ℝ`, planar rotation invariance of `P.prod P`, existence of
`v : ℝ≥0` with `P = gaussianReal 0 v`, and unique existence of `v : ℝ≥0` with
`P = gaussianReal 0 v` are equivalent. -/
theorem maxwell_rotation_prod_tfae (P : Measure ℝ) [IsProbabilityMeasure P] :
    List.TFAE
      [∀ θ : ℝ, (P.prod P).map (ContinuousLinearMap.rotation θ) = P.prod P,
       ∃ v : ℝ≥0, P = gaussianReal 0 v,
       ∃! v : ℝ≥0, P = gaussianReal 0 v] := by
  tfae_have 3 → 2 := fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩
  tfae_have 2 → 1 := by
    rintro ⟨v, rfl⟩ θ
    exact IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 v) (by simp) θ
  tfae_have 1 → 3 := fun hrot ↦
    ⟨gaussianScaleReadout ⟨P, inferInstance⟩,
      eq_gaussianReal_of_forall_map_rotation_prod_eq hrot, fun v hv ↦ by
        have hP : (⟨P, inferInstance⟩ : ProbabilityMeasure ℝ) = centeredGaussianKernel v :=
          ProbabilityMeasure.toMeasure_injective hv
        rw [hP, gaussianScaleReadout_centeredGaussianKernel]⟩
  tfae_finish

/-- **Maxwell's rotational characterization (`∃` form)**: `P.prod P` is invariant under all planar
rotations if and only if `P = gaussianReal 0 v` for some `v : ℝ≥0`. -/
theorem forall_map_rotation_prod_eq_iff_exists_gaussianReal {P : Measure ℝ}
    [IsProbabilityMeasure P] :
    (∀ θ : ℝ, (P.prod P).map (ContinuousLinearMap.rotation θ) = P.prod P) ↔
      ∃ v : ℝ≥0, P = gaussianReal 0 v :=
  (maxwell_rotation_prod_tfae P).out 1 2

/-- **Maxwell's rotational characterization (`∃!` form)**: `P.prod P` is invariant under all planar
rotations if and only if `P = gaussianReal 0 v` for a unique `v : ℝ≥0`. -/
theorem forall_map_rotation_prod_eq_iff_existsUnique_gaussianReal {P : Measure ℝ}
    [IsProbabilityMeasure P] :
    (∀ θ : ℝ, (P.prod P).map (ContinuousLinearMap.rotation θ) = P.prod P) ↔
      ∃! v : ℝ≥0, P = gaussianReal 0 v :=
  (maxwell_rotation_prod_tfae P).out 1 3

end Maxwell

end PaperLib.ProbabilityTheory
