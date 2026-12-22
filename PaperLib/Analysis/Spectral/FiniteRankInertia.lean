module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Finite-Rank Self-Adjoint Inertia, Range Projections, and Padded Characteristic Polynomials

Spectral inertia counts, range orthogonal projections, operator-norm second countability, Borel
strong measurability, and padded characteristic polynomials for finite-rank bounded linear
operators on complex Hilbert spaces, proved under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.restrictRange`, `ContinuousLinearMap.eigenvalues_restrictRange_ne_zero`.
* `ContinuousLinearMap.posEigenvalueCount`, `ContinuousLinearMap.negEigenvalueCount`,
  `ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount`,
  `ContinuousLinearMap.finrank_le_posEigenvalueCount_of_re_inner_pos`,
  `ContinuousLinearMap.posEigenvalueCount_adjoint_comp_le`.
* `ContinuousLinearMap.rangeStarProjection`,
  `ContinuousLinearMap.secondCountableTopology_of_subset_hasFiniteRange`,
  `ContinuousLinearMap.stronglyMeasurable_rangeStarProjection`.
* `ContinuousLinearMap.paddedCharpoly`, `ContinuousLinearMap.paddedCharpoly_comp_comm`,
  `ContinuousLinearMap.sum_roots_paddedCharpoly_eq_operatorTrace`,
  `ContinuousLinearMap.exists_selfAdjoint_fin2_inertia_and_paddedCharpoly`.

## References

* Patrick Fischer, Claudio F. Paganini, *Causal Fermion Systems: Spacetime as the web of
  correlations of a many-body quantum system*, arXiv:2504.19272 (2025) (source licensed under CC
  BY 4.0).
-/
public section
open Filter MeasureTheory Set
open scoped InnerProductSpace Polynomial Topology

namespace ContinuousLinearMap
section RangeRestriction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator with `HasFiniteRange` has finite-dimensional range over `ℂ`. -/
theorem finiteDimensional_range_of_hasFiniteRange {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) :=
  (Submodule.fg_iff_finiteDimensional _).mp (LinearMap.hasFiniteRange_iff_range.mp hFR)

/-- A bounded operator with `HasFiniteRange` admits an orthogonal projection onto its range. -/
theorem hasOrthogonalProjection_range_of_hasFiniteRange {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) :
    (LinearMap.range T.toLinearMap).HasOrthogonalProjection := by
  have := finiteDimensional_range_of_hasFiniteRange hFR; infer_instance

/-- The restriction of `T : H →L[ℂ] H` as a linear endomorphism of `range T`. -/
noncomputable def restrictRange (T : H →L[ℂ] H) :
    LinearMap.range T.toLinearMap →ₗ[ℂ] LinearMap.range T.toLinearMap :=
  T.toLinearMap.restrict fun x _ ↦ LinearMap.mem_range_self T.toLinearMap x

/-- Definitional characterization of `ContinuousLinearMap.restrictRange`. -/
theorem restrictRange_def (T : H →L[ℂ] H) : T.restrictRange =
    T.toLinearMap.restrict fun x _ ↦ LinearMap.mem_range_self T.toLinearMap x := by
  rw [restrictRange]

/-- Coercion of `T.restrictRange x` to the ambient space equals `T x`. -/
@[simp] theorem coe_restrictRange_apply (T : H →L[ℂ] H) (x : LinearMap.range T.toLinearMap) :
    (T.restrictRange x : H) = T x := by rw [restrictRange]; rfl

variable [CompleteSpace H]

/-- For a self-adjoint bounded operator `T` on a complex Hilbert space, `ker T ⊓ range T = ⊥`. -/
theorem ker_inf_range_eq_bot_of_isSelfAdjoint {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T) :
    LinearMap.ker T.toLinearMap ⊓ LinearMap.range T.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro u ⟨hker, v, rfl⟩
  simpa [show T (T v) = 0 from LinearMap.mem_ker.mp hker] using hSA.isSymmetric v (T v)

/-- When `T` is self-adjoint, its restriction `T.restrictRange` to `range T` is symmetric. -/
theorem isSymmetric_restrictRange {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T) :
    T.restrictRange.IsSymmetric := fun x y ↦ hSA.isSymmetric x y

/-- For self-adjoint `T`, its restriction `T.restrictRange` to `range T` has trivial kernel. -/
theorem ker_restrictRange_eq_bot_of_isSelfAdjoint {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T) :
    LinearMap.ker T.restrictRange = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨u, hu⟩ hker
  have hu0 : u ∈ LinearMap.ker T.toLinearMap ⊓ LinearMap.range T.toLinearMap :=
    ⟨congrArg Subtype.val (LinearMap.mem_ker.mp hker), hu⟩
  rw [ker_inf_range_eq_bot_of_isSelfAdjoint hSA, Submodule.mem_bot] at hu0; exact Subtype.ext hu0

/-- Every eigenvalue of `T.restrictRange` for finite-rank self-adjoint `T` is nonzero. -/
theorem eigenvalues_restrictRange_ne_zero {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)] {d : ℕ}
    (hd : Module.finrank ℂ (LinearMap.range T.toLinearMap) = d) (i : Fin d) :
    (isSymmetric_restrictRange hSA).eigenvalues hd i ≠ 0 :=
  (isSymmetric_restrictRange hSA).eigenvalues_ne_zero_of_ker_eq_bot hd
    (ker_restrictRange_eq_bot_of_isSelfAdjoint hSA) i

end RangeRestriction

section EigenvalueCounts
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive eigenvalue count of `T` on `range T` when self-adjoint of finite range, else `0`. -/
noncomputable def posEigenvalueCount (T : H →L[ℂ] H) : ℕ :=
  @dite ℕ (IsSelfAdjoint T ∧ T.toLinearMap.HasFiniteRange) (Classical.propDecidable _)
    (fun h ↦ let _ := finiteDimensional_range_of_hasFiniteRange h.2
      {i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)) |
        0 < (isSymmetric_restrictRange h.1).eigenvalues rfl i}.ncard) (fun _ ↦ 0)

/-- Definitional formula for `ContinuousLinearMap.posEigenvalueCount`. -/
theorem posEigenvalueCount_def (T : H →L[ℂ] H) : T.posEigenvalueCount =
    @dite ℕ (IsSelfAdjoint T ∧ T.toLinearMap.HasFiniteRange) (Classical.propDecidable _)
      (fun h ↦ let _ := finiteDimensional_range_of_hasFiniteRange h.2
        {i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)) |
          0 < (isSymmetric_restrictRange h.1).eigenvalues rfl i}.ncard) (fun _ ↦ 0) := by
  rw [posEigenvalueCount]

/-- Number of strictly negative eigenvalues of `T` on `range T`, defined via `-T`. -/
noncomputable def negEigenvalueCount (T : H →L[ℂ] H) : ℕ := (-T).posEigenvalueCount

/-- Definitional formula for `ContinuousLinearMap.negEigenvalueCount`. -/
theorem negEigenvalueCount_def (T : H →L[ℂ] H) : T.negEigenvalueCount = (-T).posEigenvalueCount :=
  by rw [negEigenvalueCount]

/-- Negating an operator exchanges `posEigenvalueCount` with `negEigenvalueCount`. -/
@[simp] theorem posEigenvalueCount_neg (T : H →L[ℂ] H) :
    (-T).posEigenvalueCount = T.negEigenvalueCount := by rw [negEigenvalueCount]

/-- Negating an operator exchanges `negEigenvalueCount` with `posEigenvalueCount`. -/
@[simp] theorem negEigenvalueCount_neg (T : H →L[ℂ] H) :
    (-T).negEigenvalueCount = T.posEigenvalueCount := by rw [negEigenvalueCount, neg_neg]

/-- The zero operator has `posEigenvalueCount` equal to `0`. -/
@[simp] theorem posEigenvalueCount_zero : (0 : H →L[ℂ] H).posEigenvalueCount = 0 := by
  rw [posEigenvalueCount_def]; split_ifs with h
  · let _ := finiteDimensional_range_of_hasFiniteRange h.2
    have h0 : Module.finrank ℂ (LinearMap.range (0 : H →L[ℂ] H).toLinearMap) = 0 := by simp
    dsimp only; rw [show {i : Fin _ | 0 < (isSymmetric_restrictRange h.1).eigenvalues rfl i} = ∅
      by ext i; exact False.elim (Fin.elim0 (Fin.cast h0 i)), Set.ncard_empty]
  · rfl

/-- The zero operator has `negEigenvalueCount` equal to `0`. -/
@[simp] theorem negEigenvalueCount_zero : (0 : H →L[ℂ] H).negEigenvalueCount = 0 := by
  rw [negEigenvalueCount_def, neg_zero, posEigenvalueCount_zero]

private lemma re_inner_eq_sum_eigenvalues {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)]
    [(LinearMap.range T.toLinearMap).HasOrthogonalProjection] (v : H) :
    (⟪v, T v⟫_ℂ).re = ∑ i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)),
      (isSymmetric_restrictRange hSA).eigenvalues rfl i *
        ‖((isSymmetric_restrictRange hSA).eigenvectorBasis rfl).repr
          ((LinearMap.range T.toLinearMap).orthogonalProjectionOnto v) i‖ ^ 2 := by
  set W := LinearMap.range T.toLinearMap; set w := W.orthogonalProjectionOnto v
  set z := v - W.starProjection v
  have hz : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hTz : T z = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
    rw [← show ⟪T (T z), z⟫_ℂ = ⟪T z, T z⟫_ℂ from hSA.isSymmetric (T z) z]
    exact (Submodule.mem_orthogonal W z).mp hz _ (LinearMap.mem_range_self _ _)
  have hzw : ⟪z, T (w : H)⟫_ℂ = 0 := by
    simpa using congrArg star
      ((Submodule.mem_orthogonal W z).mp hz _ (LinearMap.mem_range_self _ _))
  have hproj : ⟪v, T v⟫_ℂ = ⟪T.restrictRange w, w⟫_ℂ := calc
    ⟪v, T v⟫_ℂ = ⟪(w : H) + z, T ((w : H) + z)⟫_ℂ := by rw [← show v = (w : H) + z by simp [w, z]]
    _ = ⟪(w : H), T (w : H)⟫_ℂ := by rw [map_add, hTz, add_zero, inner_add_left, hzw, add_zero]
    _ = ⟪T.restrictRange w, w⟫_ℂ := (hSA.isSymmetric w w).symm
  rw [congrArg Complex.re hproj]
  exact (isSymmetric_restrictRange hSA).re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl w

private lemma finiteDimensional_and_finrank_le_ncard_eigenvalues {T : H →L[ℂ] H}
    (hSA : IsSelfAdjoint T) [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)]
    [(LinearMap.range T.toLinearMap).HasOrthogonalProjection]
    {V : Submodule ℂ H} (p : ℝ → Prop)
    (hp : ∀ v ∈ V, v ≠ 0 → ∃ i, p ((isSymmetric_restrictRange hSA).eigenvalues rfl i) ∧
      ((isSymmetric_restrictRange hSA).eigenvectorBasis rfl).repr
        ((LinearMap.range T.toLinearMap).orthogonalProjectionOnto v) i ≠ 0) :
    FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ {i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)) |
        p ((isSymmetric_restrictRange hSA).eigenvalues rfl i)}.ncard := by
  classical
  let W := LinearMap.range T.toLinearMap; let hSymm := isSymmetric_restrictRange hSA
  let b := hSymm.eigenvectorBasis rfl
  let π : V →ₗ[ℂ] ({i : Fin (Module.finrank ℂ W) // p (hSymm.eigenvalues rfl i)} → ℂ) :=
    { toFun := fun v j ↦ b.repr (W.orthogonalProjectionOnto (v : H)) j.val
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    obtain ⟨i, hpi, hne⟩ := hp v v.property (fun h0 ↦ hv0 (Subtype.ext h0))
    exact hne (congrFun (LinearMap.mem_ker.mp hv) ⟨i, hpi⟩)
  refine ⟨Module.Finite.of_injective π hinj, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card] at hle
  change Module.finrank ℂ V ≤
    Nat.card ↑{i : Fin (Module.finrank ℂ W) | p (hSymm.eigenvalues rfl i)} at hle
  rwa [Nat.card_coe_set_eq] at hle

private lemma re_inner_subtype_eq_sum_and_exists_ne_zero {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)]
    {u : LinearMap.range T.toLinearMap} (hu0 : (LinearMap.range T.toLinearMap).subtype u ≠ 0) :
    (⟪((LinearMap.range T.toLinearMap).subtype u : H),
      T ((LinearMap.range T.toLinearMap).subtype u : H)⟫_ℂ).re =
      ∑ i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)),
        (isSymmetric_restrictRange hSA).eigenvalues rfl i *
          ‖((isSymmetric_restrictRange hSA).eigenvectorBasis rfl).repr u i‖ ^ 2 ∧
      ∃ i₀, ((isSymmetric_restrictRange hSA).eigenvectorBasis rfl).repr u i₀ ≠ 0 := by
  let hSymm := isSymmetric_restrictRange hSA; let b := hSymm.eigenvectorBasis rfl
  refine ⟨(congrArg Complex.re (hSA.isSymmetric u u).symm).trans
    (hSymm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl u), ?_⟩
  by_contra! hall
  exact (fun h0 : u = 0 ↦ hu0 (by simp [h0])) (b.repr.injective (by ext i; simpa using hall i))

private lemma finiteDimensional_and_finrank_le_posEigenvalueCount {T : H →L[ℂ] H}
    (hSA : IsSelfAdjoint T) (hFR : T.toLinearMap.HasFiniteRange) {V : Submodule ℂ H}
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ T.posEigenvalueCount := by
  have h : IsSelfAdjoint T ∧ T.toLinearMap.HasFiniteRange := ⟨hSA, hFR⟩
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
  rw [posEigenvalueCount_def, dite_eq_left_of_eq_true (eq_true h)]; dsimp only
  refine finiteDimensional_and_finrank_le_ncard_eigenvalues hSA (0 < ·) fun v hv hv0 ↦ ?_
  by_contra! hall; refine not_lt_of_ge ?_ (hpos v hv hv0)
  rw [re_inner_eq_sum_eigenvalues hSA v]; refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : 0 < (isSymmetric_restrictRange hSA).eigenvalues rfl i
  · rw [hall i hi]; simp
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)

/-- Any subspace on whose nonzero vectors `Re ⟪v, T v⟫_ℂ > 0` holds is finite-dimensional. -/
theorem finiteDimensional_of_re_inner_pos {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) {V : Submodule ℂ H}
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re) : FiniteDimensional ℂ V :=
  (finiteDimensional_and_finrank_le_posEigenvalueCount hSA hFR hpos).1

/-- Sylvester variational upper bound for positive eigenvalues. -/
theorem finrank_le_posEigenvalueCount_of_re_inner_pos {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) {V : Submodule ℂ H}
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re) :
    Module.finrank ℂ V ≤ T.posEigenvalueCount :=
  (finiteDimensional_and_finrank_le_posEigenvalueCount hSA hFR hpos).2

/-- Existence of a subspace of dimension `T.posEigenvalueCount` with strictly positive form. -/
theorem exists_subspace_finrank_eq_posEigenvalueCount {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = T.posEigenvalueCount ∧
      ∀ v ∈ V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re := by
  classical
  have h : IsSelfAdjoint T ∧ T.toLinearMap.HasFiniteRange := ⟨hSA, hFR⟩
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  let W := LinearMap.range T.toLinearMap; let hSymm := isSymmetric_restrictRange hSA
  let b := hSymm.eigenvectorBasis rfl; let Epos := hSymm.positiveSpectralSubspace rfl
  refine ⟨Epos.map W.subtype, inferInstance, ?_, ?_⟩
  · rw [← (Epos.equivMapOfInjective W.subtype W.injective_subtype).finrank_eq,
      hSymm.finrank_positiveSpectralSubspace rfl, posEigenvalueCount_def,
      dite_eq_left_of_eq_true (eq_true h)]
  · rintro _ ⟨u, hu, rfl⟩ hu0
    obtain ⟨heq, i₀, hi₀⟩ := re_inner_subtype_eq_sum_and_exists_ne_zero hSA hu0
    have hmem := (hSymm.mem_positiveSpectralSubspace_iff rfl).mp hu
    have hb_eq : ∀ i, b.toBasis.repr u i = b.repr u i := fun i ↦ by simp [b]
    rw [heq]; refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : b.repr u i = 0
      · rw [show (hSymm.eigenvectorBasis rfl).repr u i = 0 from hi]; simp
      · exact mul_nonneg (le_of_lt (hmem i (Finsupp.mem_support_iff.mpr (by rwa [hb_eq]))))
          (sq_nonneg _)
    · exact mul_pos (hmem i₀ (Finsupp.mem_support_iff.mpr (by rwa [hb_eq])))
        (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

/-- Any subspace on whose nonzero vectors `Re ⟪v, T v⟫_ℂ < 0` holds is finite-dimensional. -/
theorem finiteDimensional_of_re_inner_neg {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) {V : Submodule ℂ H}
    (hneg : ∀ v ∈ V, v ≠ 0 → (⟪v, T v⟫_ℂ).re < 0) : FiniteDimensional ℂ V :=
  finiteDimensional_of_re_inner_pos hSA.neg hFR.neg fun v hv hv0 ↦ by simpa using hneg v hv hv0

/-- Sylvester variational upper bound for negative eigenvalues. -/
theorem finrank_le_negEigenvalueCount_of_re_inner_neg {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) {V : Submodule ℂ H}
    (hneg : ∀ v ∈ V, v ≠ 0 → (⟪v, T v⟫_ℂ).re < 0) :
    Module.finrank ℂ V ≤ T.negEigenvalueCount :=
  finrank_le_posEigenvalueCount_of_re_inner_pos hSA.neg hFR.neg fun v hv hv0 ↦ by
    simpa using hneg v hv hv0

/-- Existence of a subspace of dimension `T.negEigenvalueCount` with strictly negative form. -/
theorem exists_subspace_finrank_eq_negEigenvalueCount {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = T.negEigenvalueCount ∧
      ∀ v ∈ V, v ≠ 0 → (⟪v, T v⟫_ℂ).re < 0 := by
  obtain ⟨V, hVfin, hVdim, hVpos⟩ := exists_subspace_finrank_eq_posEigenvalueCount hSA.neg hFR.neg
  exact ⟨V, hVfin, hVdim, fun v hv hv0 ↦ by simpa using hVpos v hv hv0⟩

/-- `T.negEigenvalueCount` equals the number of strictly negative eigenvalues on `range T`. -/
theorem negEigenvalueCount_eq_ncard {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) :
    let _ := finiteDimensional_range_of_hasFiniteRange hFR
    T.negEigenvalueCount = {i : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)) |
      (isSymmetric_restrictRange hSA).eigenvalues rfl i < 0}.ncard := by
  classical
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
  let W := LinearMap.range T.toLinearMap; let hSymm := isSymmetric_restrictRange hSA
  let b := hSymm.eigenvectorBasis rfl
  apply le_antisymm
  · obtain ⟨V, _, hVdim, hVneg⟩ := exists_subspace_finrank_eq_negEigenvalueCount hSA hFR
    rw [← hVdim]
    refine (finiteDimensional_and_finrank_le_ncard_eigenvalues hSA (· < 0) fun v hv hv0 ↦ ?_).2
    by_contra! hall; refine not_lt_of_ge ?_ (hVneg v hv hv0)
    rw [re_inner_eq_sum_eigenvalues hSA v]; refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : hSymm.eigenvalues rfl i < 0
    · rw [hall i hi]; simp
    · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
  · let Eneg := hSymm.negativeSpectralSubspace rfl
    rw [← hSymm.finrank_negativeSpectralSubspace rfl,
      (Eneg.equivMapOfInjective W.subtype W.injective_subtype).finrank_eq]
    refine finrank_le_negEigenvalueCount_of_re_inner_neg hSA hFR ?_
    rintro _ ⟨u, hu, rfl⟩ hu0
    obtain ⟨heq, i₀, hi₀⟩ := re_inner_subtype_eq_sum_and_exists_ne_zero hSA hu0
    have hmem := (hSymm.mem_negativeSpectralSubspace_iff rfl).mp hu
    have hb_eq : ∀ i, b.toBasis.repr u i = b.repr u i := fun i ↦ by simp [b]
    rw [heq]; refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : b.repr u i = 0
      · rw [show (hSymm.eigenvectorBasis rfl).repr u i = 0 from hi]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt (hmem i (Finsupp.mem_support_iff.mpr (by rwa [hb_eq])))) (sq_nonneg _)
    · exact mul_neg_of_neg_of_pos (hmem i₀ (Finsupp.mem_support_iff.mpr (by rwa [hb_eq])))
        (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

/-- Finite-rank self-adjoint rank equals `posEigenvalueCount + negEigenvalueCount`. -/
theorem finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount {T : H →L[ℂ] H}
    (hSA : IsSelfAdjoint T) (hFR : T.toLinearMap.HasFiniteRange) :
    Module.finrank ℂ (LinearMap.range T.toLinearMap) =
      T.posEigenvalueCount + T.negEigenvalueCount := by
  classical
  have h : IsSelfAdjoint T ∧ T.toLinearMap.HasFiniteRange := ⟨hSA, hFR⟩
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  rw [posEigenvalueCount_def, dite_eq_left_of_eq_true (eq_true h),
    negEigenvalueCount_eq_ncard hSA hFR]; dsimp only
  set μ := (isSymmetric_restrictRange hSA).eigenvalues rfl
  have hcompl : {i | μ i < 0} = {i | 0 < μ i}ᶜ := by
    ext i; simp only [mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun hlt ↦ not_lt.mpr (le_of_lt hlt), fun hnlt ↦
      lt_of_le_of_ne (not_lt.mp hnlt) (eigenvalues_restrictRange_ne_zero hSA rfl i)⟩
  rw [hcompl, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

private lemma isSelfAdjoint_adjoint_comp {A : H →L[ℂ] H} (hSA : IsSelfAdjoint A) (B : H₁ →L[ℂ] H) :
    IsSelfAdjoint (B.adjoint ∘L A ∘L B) := hSA.adjoint_conj B

/-- Conjugating a finite-range operator `A` by `B` preserves finite range. -/
theorem hasFiniteRange_adjoint_comp {A : H →L[ℂ] H} (hFR : A.toLinearMap.HasFiniteRange)
    (B : H₁ →L[ℂ] H) : (B.adjoint ∘L A ∘L B).toLinearMap.HasFiniteRange :=
  (hFR.comp_right B.toLinearMap).comp_left B.adjoint.toLinearMap

/-- Sylvester congruence monotonicity for `posEigenvalueCount`. -/
theorem posEigenvalueCount_adjoint_comp_le {A : H →L[ℂ] H} (hSA : IsSelfAdjoint A)
    (hFR : A.toLinearMap.HasFiniteRange) (B : H₁ →L[ℂ] H) :
    (B.adjoint ∘L A ∘L B).posEigenvalueCount ≤ A.posEigenvalueCount := by
  obtain ⟨V, _, hVdim, hVpos⟩ := exists_subspace_finrank_eq_posEigenvalueCount
    (isSelfAdjoint_adjoint_comp hSA B) (hasFiniteRange_adjoint_comp hFR B)
  rw [← hVdim]
  have hinj : Function.Injective (B.toLinearMap.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have hBv : B (v : H₁) = 0 := LinearMap.mem_ker.mp hv
    have hp := hVpos v v.property (fun h0 ↦ hv0 (Subtype.ext h0))
    rw [comp_apply, comp_apply, adjoint_inner_right, hBv, map_zero, inner_zero_right,
      Complex.zero_re] at hp; exact lt_irrefl 0 hp
  rw [← LinearMap.finrank_range_of_inj hinj,
    show LinearMap.range (B.toLinearMap.domRestrict V) = V.map B.toLinearMap by ext y; simp]
  refine finrank_le_posEigenvalueCount_of_re_inner_pos hSA hFR ?_
  rintro _ ⟨v, hv, rfl⟩ hBv0
  have hp := hVpos v hv (fun h0 ↦ hBv0 (by simp [h0]))
  rwa [comp_apply, comp_apply, adjoint_inner_right] at hp

/-- Sylvester congruence monotonicity for `negEigenvalueCount`. -/
theorem negEigenvalueCount_adjoint_comp_le {A : H →L[ℂ] H} (hSA : IsSelfAdjoint A)
    (hFR : A.toLinearMap.HasFiniteRange) (B : H₁ →L[ℂ] H) :
    (B.adjoint ∘L A ∘L B).negEigenvalueCount ≤ A.negEigenvalueCount := by
  simpa [show B.adjoint ∘L (-A) ∘L B = -(B.adjoint ∘L A ∘L B) by ext x; simp] using
    posEigenvalueCount_adjoint_comp_le hSA.neg hFR.neg B

/-- Sylvester law of inertia: congruence by an isomorphism preserves `posEigenvalueCount`. -/
theorem posEigenvalueCount_adjoint_comp_eq {A : H →L[ℂ] H} (hSA : IsSelfAdjoint A)
    (hFR : A.toLinearMap.HasFiniteRange) (B : H₁ ≃L[ℂ] H) :
    (B.toContinuousLinearMap.adjoint ∘L A ∘L B.toContinuousLinearMap).posEigenvalueCount =
      A.posEigenvalueCount := by
  apply le_antisymm (posEigenvalueCount_adjoint_comp_le hSA hFR B.toContinuousLinearMap)
  have hadj : B.symm.toContinuousLinearMap.adjoint ∘L B.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ H := by
    rw [← adjoint_comp, show B.toContinuousLinearMap ∘L B.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ H by ext x; simp, adjoint_id]
  conv_lhs => rw [← show B.symm.toContinuousLinearMap.adjoint ∘L
      (B.toContinuousLinearMap.adjoint ∘L A ∘L B.toContinuousLinearMap) ∘L
      B.symm.toContinuousLinearMap = A by
    ext x; have hx := congrArg (fun L : H →L[ℂ] H ↦ L (A x)) hadj; simp at hx ⊢]
  exact posEigenvalueCount_adjoint_comp_le
    (isSelfAdjoint_adjoint_comp hSA B.toContinuousLinearMap)
    (hasFiniteRange_adjoint_comp hFR B.toContinuousLinearMap) B.symm.toContinuousLinearMap

/-- Sylvester law of inertia: congruence by an isomorphism preserves `negEigenvalueCount`. -/
theorem negEigenvalueCount_adjoint_comp_eq {A : H →L[ℂ] H} (hSA : IsSelfAdjoint A)
    (hFR : A.toLinearMap.HasFiniteRange) (B : H₁ ≃L[ℂ] H) :
    (B.toContinuousLinearMap.adjoint ∘L A ∘L B.toContinuousLinearMap).negEigenvalueCount =
      A.negEigenvalueCount := by
  simpa [show B.toContinuousLinearMap.adjoint ∘L (-A) ∘L B.toContinuousLinearMap =
      -(B.toContinuousLinearMap.adjoint ∘L A ∘L B.toContinuousLinearMap) by ext x; simp] using
    posEigenvalueCount_adjoint_comp_eq hSA.neg hFR.neg B

end EigenvalueCounts

section RangeProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonal projection onto `range T` when `T` has finite range, and `0` otherwise. -/
noncomputable def rangeStarProjection (T : H →L[ℂ] H) : H →L[ℂ] H :=
  @dite (H →L[ℂ] H) T.toLinearMap.HasFiniteRange (Classical.propDecidable _)
    (fun hFR ↦ let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
      (LinearMap.range T.toLinearMap).starProjection) (fun _ ↦ 0)

/-- Definitional formula for `ContinuousLinearMap.rangeStarProjection`. -/
theorem rangeStarProjection_def (T : H →L[ℂ] H) : T.rangeStarProjection =
    @dite (H →L[ℂ] H) T.toLinearMap.HasFiniteRange (Classical.propDecidable _)
      (fun hFR ↦ let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
        (LinearMap.range T.toLinearMap).starProjection) (fun _ ↦ 0) := by rw [rangeStarProjection]

/-- The range projection of the zero operator vanishes. -/
@[simp] theorem rangeStarProjection_zero : (0 : H →L[ℂ] H).rangeStarProjection = 0 := by
  rw [rangeStarProjection_def]; split_ifs with hFR
  · let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR; simp
  · rfl

/-- Agreement with `Submodule.starProjection` when `T` has finite range. -/
theorem rangeStarProjection_eq_starProjection {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange)
    [(LinearMap.range T.toLinearMap).HasOrthogonalProjection] :
    T.rangeStarProjection = (LinearMap.range T.toLinearMap).starProjection := by
  rw [rangeStarProjection_def, dite_eq_left_of_eq_true (eq_true hFR)]

/-- `T.rangeStarProjection` is idempotent under operator composition. -/
@[simp] theorem rangeStarProjection_idem (T : H →L[ℂ] H) :
    T.rangeStarProjection ∘L T.rangeStarProjection = T.rangeStarProjection := by
  rw [rangeStarProjection_def]; split_ifs with hFR
  · let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
    exact (LinearMap.range T.toLinearMap).isIdempotentElem_starProjection
  · simp

/-- `T.rangeStarProjection` is a contraction (`‖T.rangeStarProjection‖ ≤ 1`). -/
theorem norm_rangeStarProjection_le_one (T : H →L[ℂ] H) : ‖T.rangeStarProjection‖ ≤ 1 := by
  rw [rangeStarProjection_def]; split_ifs with hFR
  · let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
    exact (LinearMap.range T.toLinearMap).starProjection_norm_le
  · simp

/-- Left composition of `T.rangeStarProjection` with a finite-rank operator `T` fixes `T`. -/
@[simp] theorem rangeStarProjection_comp {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange) :
    T.rangeStarProjection ∘L T = T := by
  let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
  rw [rangeStarProjection_eq_starProjection hFR]; ext x
  exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)

/-- For a finite-rank operator `T`, `T.rangeStarProjection = 0 ↔ T = 0`. -/
@[simp] theorem rangeStarProjection_eq_zero_iff {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) : T.rangeStarProjection = 0 ↔ T = 0 :=
  ⟨fun h0 ↦ by rw [← rangeStarProjection_comp hFR, h0, zero_comp],
    by rintro rfl; exact rangeStarProjection_zero⟩

private lemma gramSchmidt_fin_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → E) (N : ℕ) (k : Fin N) :
    InnerProductSpace.gramSchmidt ℂ (fun j : Fin N ↦ v j) k =
      InnerProductSpace.gramSchmidt ℂ v k := by
  obtain ⟨m, hm⟩ := k; induction m using WellFoundedLT.induction with | ind m ih => _
  rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℂ (fun j : Fin N ↦ v j) ⟨m, hm⟩).symm,
    eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℂ v m).symm]; congr 1
  exact Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_Iio.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi)))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_trans (Finset.mem_Iio.mp hj) hm⟩,
      Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_Iio.mp hj)), rfl⟩)
    (fun i hi ↦ by simp [ih i.val (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i.isLt])

private lemma span_denseSeq_eq_range [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) :
    Submodule.span ℂ (Set.range fun k : ℕ ↦ T (TopologicalSpace.denseSeq H k)) =
      LinearMap.range T.toLinearMap := by
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  set U := Submodule.span ℂ (Set.range fun k : ℕ ↦ T (TopologicalSpace.denseSeq H k))
  have hUW : U ≤ LinearMap.range T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
  have _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUW
  apply le_antisymm hUW; rintro _ ⟨x, rfl⟩
  exact U.isClosed_of_finiteDimensional.closure_subset_iff.mpr
    (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩)
    (image_closure_subset_closure_image T.continuous
      ⟨x, TopologicalSpace.denseRange_denseSeq H x, rfl⟩)

/-- Strong measurability of `rangeStarProjection` along Borel measurable finite-rank families. -/
theorem stronglyMeasurable_rangeStarProjection [TopologicalSpace.SeparableSpace H]
    {X : Type*} [MeasurableSpace X] {f : X → H →L[ℂ] H} (hf : Measurable f)
    (hFR : ∀ x, (f x).toLinearMap.HasFiniteRange) :
    MeasureTheory.StronglyMeasurable (fun x ↦ (f x).rangeStarProjection) := by
  borelize H
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let d : ℕ → H := TopologicalSpace.denseSeq H
  let g (x : X) (k : ℕ) : H := InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ f x (d j)) k
  have hq : ∀ k : ℕ, StronglyMeasurable (fun x ↦ g x k) := fun k ↦
    (Measurable.gramSchmidtNormed (𝕜 := ℂ) (fun j ↦ hf.apply_continuousLinearMap (d j))
      k).stronglyMeasurable
  have hcont_r1 : Continuous (fun w : H ↦ InnerProductSpace.rankOne ℂ w w) := by
    simp only [InnerProductSpace.rankOne_def]
    exact ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ H H).continuous.comp
      (innerSL ℂ).continuous).clm_apply continuous_id
  let S (N : ℕ) (x : X) : H →L[ℂ] H :=
    ∑ k ∈ Finset.range N, InnerProductSpace.rankOne ℂ (g x k) (g x k)
  have hSM : ∀ N : ℕ, StronglyMeasurable (S N) := fun N ↦ by
    induction N with
    | zero => simpa [S] using stronglyMeasurable_const
    | succ N ih =>
      rw [show S (N + 1) = fun x ↦ S N x + InnerProductSpace.rankOne ℂ (g x N) (g x N) by
        ext x y; simp [S, Finset.sum_range_succ]]
      exact ih.add (hcont_r1.comp_stronglyMeasurable (hq N))
  refine stronglyMeasurable_of_tendsto atTop hSM (tendsto_pi_nhds.mpr fun x ↦ ?_)
  let _ := hasOrthogonalProjection_range_of_hasFiniteRange (hFR x)
  obtain ⟨s, hs⟩ := LinearMap.hasFiniteRange_iff_range.mp (hFR x)
  have hex : ∀ y ∈ s, ∃ N : ℕ,
      y ∈ Submodule.span ℂ ((fun k : ℕ ↦ f x (d k)) '' ↑(Finset.range N)) := fun y hy ↦ by
    have hyW : y ∈ Submodule.span ℂ (Set.range fun k : ℕ ↦ f x (d k)) := by
      rw [span_denseSeq_eq_range (hFR x), ← hs]; exact Submodule.subset_span hy
    obtain ⟨t, ht_sub, hyt⟩ := Submodule.mem_span_finite_of_mem_span hyW
    choose idx hidx using fun z : t ↦ ht_sub z.property
    refine ⟨t.attach.sup idx + 1, Submodule.span_mono (fun z hz ↦ ?_) hyt⟩
    exact ⟨idx ⟨z, hz⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_attach t ⟨z, hz⟩)))), hidx ⟨z, hz⟩⟩
  choose N_of hN_of using hex; let fSup : {y // y ∈ s} → ℕ := fun y ↦ N_of y.val y.property
  refine tendsto_atTop_of_eventually_const (i₀ := s.attach.sup fSup) fun N hN ↦ ?_
  have hspanN : Submodule.span ℂ (Set.range fun j : Fin N ↦ f x (d j)) =
      LinearMap.range (f x).toLinearMap := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨d j, rfl⟩))
    rw [← hs]; refine Submodule.span_le.mpr fun y hy ↦ Submodule.span_mono ?_ (hN_of y hy)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk)
      (le_trans (Finset.le_sup (f := fSup) (Finset.mem_attach s ⟨y, hy⟩)) hN)⟩, rfl⟩
  rw [rangeStarProjection_eq_starProjection (hFR x),
    InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed
      (fun j : Fin N ↦ f x (d j)) hspanN]
  simp only [S, g, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [InnerProductSpace.gramSchmidtNormed, gramSchmidt_fin_eq (fun k ↦ f x (d k)) N j]

variable [CompleteSpace H]

/-- `T.rangeStarProjection` is self-adjoint. -/
theorem isSelfAdjoint_rangeStarProjection (T : H →L[ℂ] H) :
    IsSelfAdjoint T.rangeStarProjection := by
  rw [rangeStarProjection_def]; split_ifs with hFR
  · let _ := hasOrthogonalProjection_range_of_hasFiniteRange hFR
    exact isSelfAdjoint_starProjection _
  · exact IsSelfAdjoint.zero _

/-- For self-adjoint finite-rank `T`, `T ∘L P = T` and `P ∘L T = T`. -/
theorem comp_rangeStarProjection_of_isSelfAdjoint {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    (hFR : T.toLinearMap.HasFiniteRange) :
    T ∘L T.rangeStarProjection = T ∧ T.rangeStarProjection ∘L T = T := by
  refine ⟨?_, rangeStarProjection_comp hFR⟩
  have hadj := congrArg ContinuousLinearMap.adjoint (rangeStarProjection_comp hFR)
  rwa [adjoint_comp, hSA.adjoint_eq, (isSelfAdjoint_rangeStarProjection T).adjoint_eq] at hadj

/-- Inner-product identity `⟪u, P u⟫_ℂ = (‖P u‖ ^ 2 : ℂ)` for `P = T.rangeStarProjection`. -/
theorem inner_rangeStarProjection_self (T : H →L[ℂ] H) (u : H) :
    ⟪u, T.rangeStarProjection u⟫_ℂ = (‖T.rangeStarProjection u‖ ^ 2 : ℂ) := by
  have hidem := congrArg (fun L : H →L[ℂ] H ↦ L u) (rangeStarProjection_idem T)
  have hsym := (isSelfAdjoint_rangeStarProjection T).isSymmetric u (T.rangeStarProjection u)
  calc ⟪u, T.rangeStarProjection u⟫_ℂ
      = ⟪u, T.rangeStarProjection (T.rangeStarProjection u)⟫_ℂ := by rw [← comp_apply, hidem]
    _ = (‖T.rangeStarProjection u‖ ^ 2 : ℂ) := hsym.symm.trans (inner_self_eq_norm_sq_to_K _)

private lemma finiteRange_eq_sum_rankOne {T : H →L[ℂ] H}
    [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)] :
    T = ∑ j : Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap)),
      InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ (LinearMap.range T.toLinearMap) j : H)
        (T.adjoint (stdOrthonormalBasis ℂ (LinearMap.range T.toLinearMap) j : H)) := by
  ext x
  have hP : (LinearMap.range T.toLinearMap).starProjection (T x) = T x :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  rw [← hP, (stdOrthonormalBasis ℂ (LinearMap.range T.toLinearMap)).starProjection_eq_sum_rankOne]
  simp [InnerProductSpace.rankOne_apply, adjoint_inner_left]

private noncomputable def denseRankOneSum [TopologicalSpace.SeparableSpace H]
    (l : List (ℕ × ℕ)) : H →L[ℂ] H :=
  (l.map fun p ↦ InnerProductSpace.rankOne ℂ (TopologicalSpace.denseSeq H p.1)
    (TopologicalSpace.denseSeq H p.2)).sum

private lemma mem_closure_denseRankOneSum_of_hasFiniteRange [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange) :
    T ∈ closure (Set.range (denseRankOneSum (H := H))) := by
  set C := Set.range (denseRankOneSum (H := H))
  have hadd_C : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, by simp [denseRankOneSum, List.map_append, List.sum_append]⟩
  have hadd_cl : ∀ A ∈ closure C, ∀ B ∈ closure C, A + B ∈ closure C := fun A hA B hB ↦ by
    obtain ⟨a, ha_m, ha_l⟩ := mem_closure_iff_seq_limit.mp hA
    obtain ⟨b, hb_m, hb_l⟩ := mem_closure_iff_seq_limit.mp hB
    exact mem_closure_of_tendsto (ha_l.add hb_l)
      (Filter.Eventually.of_forall fun n ↦ hadd_C _ (ha_m n) _ (hb_m n))
  have hcont : Continuous fun p : H × H ↦ InnerProductSpace.rankOne ℂ p.1 p.2 := by
    simp only [InnerProductSpace.rankOne_def]
    exact ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp continuous_snd)).clm_apply continuous_fst
  have hrankOne (u v : H) : InnerProductSpace.rankOne ℂ u v ∈ closure C := by
    have hd := TopologicalSpace.denseRange_denseSeq H
    obtain ⟨a, ha_rng, ha⟩ := mem_closure_iff_seq_limit.mp (hd.closure_eq ▸ mem_univ u)
    obtain ⟨b, hb_rng, hb⟩ := mem_closure_iff_seq_limit.mp (hd.closure_eq ▸ mem_univ v)
    choose idxA hidxA using ha_rng; choose idxB hidxB using hb_rng
    exact mem_closure_of_tendsto ((hcont.tendsto (u, v)).comp (ha.prodMk_nhds hb))
      (Filter.Eventually.of_forall fun n ↦
        ⟨[(idxA n, idxB n)], by simp [denseRankOneSum, hidxA n, hidxB n]⟩)
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  let e := stdOrthonormalBasis ℂ (LinearMap.range T.toLinearMap)
  rw [finiteRange_eq_sum_rankOne (T := T)]
  have hsum : ∀ s : Finset (Fin (Module.finrank ℂ (LinearMap.range T.toLinearMap))),
      (∑ j ∈ s, InnerProductSpace.rankOne ℂ (e j : H) (T.adjoint (e j : H))) ∈ closure C := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (subset_closure ⟨[], rfl⟩ : (0 : H →L[ℂ] H) ∈ closure C)
    | insert x s hx ih => rw [Finset.sum_insert hx]; exact hadd_cl _ (hrankOne _ _) _ ih
  exact hsum Finset.univ

/-- Subsets of finite-rank operators on a separable Hilbert space are second countable. -/
theorem secondCountableTopology_of_subset_hasFiniteRange [TopologicalSpace.SeparableSpace H]
    {S : Set (H →L[ℂ] H)} (hS : ∀ T ∈ S, T.toLinearMap.HasFiniteRange) :
    SecondCountableTopology S :=
  ((Set.countable_range (denseRankOneSum (H := H))).isSeparable.closure.mono fun T hT ↦
    mem_closure_denseRankOneSum_of_hasFiniteRange (hS T hT)).secondCountableTopology
end RangeProjection

section PaddedCharpoly
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Characteristic polynomial of `T` on `range T` padded to degree `m`, else `X ^ m`. -/
noncomputable def paddedCharpoly (m : ℕ) (T : H →L[ℂ] H) : ℂ[X] :=
  @dite ℂ[X] T.toLinearMap.HasFiniteRange (Classical.propDecidable _)
    (fun hFR ↦ let _ := finiteDimensional_range_of_hasFiniteRange hFR
      Polynomial.X ^ (m - Module.finrank ℂ (LinearMap.range T.toLinearMap)) *
        T.restrictRange.charpoly) (fun _ ↦ Polynomial.X ^ m)

/-- Definitional formula for `ContinuousLinearMap.paddedCharpoly`. -/
theorem paddedCharpoly_def (m : ℕ) (T : H →L[ℂ] H) : T.paddedCharpoly m =
    @dite ℂ[X] T.toLinearMap.HasFiniteRange (Classical.propDecidable _)
      (fun hFR ↦ let _ := finiteDimensional_range_of_hasFiniteRange hFR
        Polynomial.X ^ (m - Module.finrank ℂ (LinearMap.range T.toLinearMap)) *
          T.restrictRange.charpoly) (fun _ ↦ Polynomial.X ^ m) := by rw [paddedCharpoly]

/-- Subspace invariance of `paddedCharpoly` on finite-dimensional `V ≥ range T` of dim `≤ m`. -/
theorem paddedCharpoly_eq_of_range_le {m : ℕ} {T : H →L[ℂ] H} {V : Submodule ℂ H}
    [FiniteDimensional ℂ V] (hV : LinearMap.range T.toLinearMap ≤ V)
    (hm : Module.finrank ℂ V ≤ m) :
    Polynomial.X ^ (m - Module.finrank ℂ V) *
        (T.toLinearMap.restrict fun x _ ↦
          hV (LinearMap.mem_range_self T.toLinearMap x)).charpoly = T.paddedCharpoly m := by
  let WV : Submodule ℂ V := (LinearMap.range T.toLinearMap).comap V.subtype
  let e : WV ≃ₗ[ℂ] LinearMap.range T.toLinearMap :=
    { toFun := fun x ↦ ⟨(x.val : H), x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, hV y.property⟩, y.property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hWfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := Module.Finite.equiv e
  have hFR : T.toLinearMap.HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr ((Submodule.fg_iff_finiteDimensional _).mpr hWfin)
  set dW := Module.finrank ℂ (LinearMap.range T.toLinearMap); set dV := Module.finrank ℂ V
  let fV : V →ₗ[ℂ] V := T.toLinearMap.restrict fun x _ ↦ hV (LinearMap.mem_range_self _ x)
  have hfW : WV ≤ WV.comap fV := fun v _ ↦ LinearMap.mem_range_self T.toLinearMap (v : H)
  have hq0 : WV.mapQ WV fV hfW = 0 := by
    ext ⟨v, hv⟩; change WV.mkQ (fV ⟨v, hv⟩) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact LinearMap.mem_range_self T.toLinearMap v
  have hdim := Submodule.finrank_quotient_add_finrank WV
  have he_dim := e.finrank_eq; have hd_le := Submodule.finrank_mono hV
  have hcp_fV : fV.charpoly = T.restrictRange.charpoly * Polynomial.X ^ (dV - dW) := by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ WV fV hfW, hq0,
      LinearMap.charpoly_zero, ← e.charpoly_conj (fV.restrict hfW),
      show e.conj (fV.restrict hfW) = T.restrictRange by ext ⟨y, hy⟩; rfl,
      show Module.finrank ℂ (V ⧸ WV) = dV - dW by omega]
  rw [paddedCharpoly_def, dite_eq_left_of_eq_true (eq_true hFR)]; dsimp only
  change Polynomial.X ^ (m - dV) * fV.charpoly =
    Polynomial.X ^ (m - dW) * T.restrictRange.charpoly
  rw [hcp_fV, show Polynomial.X ^ (m - dV) *
      (T.restrictRange.charpoly * Polynomial.X ^ (dV - dW)) =
      (Polynomial.X ^ (m - dV) * Polynomial.X ^ (dV - dW)) * T.restrictRange.charpoly by ring,
    ← pow_add, show (m - dV) + (dV - dW) = m - dW by omega]

/-- The padded characteristic polynomial of `0` at degree `m` is `X ^ m`. -/
@[simp] theorem paddedCharpoly_zero (m : ℕ) :
    (0 : H →L[ℂ] H).paddedCharpoly m = Polynomial.X ^ m := by
  have hFR : (0 : H →L[ℂ] H).toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.zero
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  rw [paddedCharpoly_def, dite_eq_left_of_eq_true (eq_true hFR)]; dsimp only
  rw [show (0 : H →L[ℂ] H).restrictRange = 0 by ext x; rfl, LinearMap.charpoly_zero,
    show Module.finrank ℂ (LinearMap.range (0 : H →L[ℂ] H).toLinearMap) = 0 by simp]; simp

/-- `T.paddedCharpoly m` is always monic. -/
theorem paddedCharpoly_monic (m : ℕ) (T : H →L[ℂ] H) : (T.paddedCharpoly m).Monic := by
  rw [paddedCharpoly_def]; split_ifs with hFR
  · let _ := finiteDimensional_range_of_hasFiniteRange hFR
    exact (Polynomial.monic_X_pow _).mul T.restrictRange.charpoly_monic
  · exact Polynomial.monic_X_pow m

/-- When `T` has finite range of dimension at most `m`, `T.paddedCharpoly m` has degree `m`. -/
theorem natDegree_paddedCharpoly {m : ℕ} {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange)
    (hm : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ m) :
    (T.paddedCharpoly m).natDegree = m := by
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  rw [paddedCharpoly_def, dite_eq_left_of_eq_true (eq_true hFR)]; dsimp only
  rw [(Polynomial.monic_X_pow _).natDegree_mul T.restrictRange.charpoly_monic,
    Polynomial.natDegree_X_pow, LinearMap.charpoly_natDegree]; omega

/-- Over `ℂ`, `T.paddedCharpoly m` splits into linear factors. -/
theorem splits_paddedCharpoly (m : ℕ) (T : H →L[ℂ] H) : (T.paddedCharpoly m).Splits :=
  IsAlgClosed.splits _

/-- When `T` has finite range of dimension at most `m`, `T.paddedCharpoly m` has `m` roots. -/
theorem card_roots_paddedCharpoly {m : ℕ} {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange)
    (hm : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ m) :
    (T.paddedCharpoly m).roots.card = m := by
  rw [(splits_paddedCharpoly m T).natDegree_eq_card_roots.symm, natDegree_paddedCharpoly hFR hm]

/-- Isospectrality of finite-rank products under `paddedCharpoly`. -/
theorem paddedCharpoly_comp_comm {m : ℕ} {A B : H →L[ℂ] H}
    (hA : A.toLinearMap.HasFiniteRange) (hB : B.toLinearMap.HasFiniteRange)
    (hmA : Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤ m)
    (hmB : Module.finrank ℂ (LinearMap.range B.toLinearMap) ≤ m) :
    (A ∘L B).paddedCharpoly m = (B ∘L A).paddedCharpoly m := by
  let _ := finiteDimensional_range_of_hasFiniteRange hA
  let _ := finiteDimensional_range_of_hasFiniteRange hB
  set WA := LinearMap.range A.toLinearMap; set WB := LinearMap.range B.toLinearMap
  set dA := Module.finrank ℂ WA; set dB := Module.finrank ℂ WB
  have hrAB : LinearMap.range (A ∘L B).toLinearMap ≤ WA := by rintro _ ⟨x, rfl⟩; exact ⟨B x, rfl⟩
  have hrBA : LinearMap.range (B ∘L A).toLinearMap ≤ WB := by rintro _ ⟨x, rfl⟩; exact ⟨A x, rfl⟩
  let P : WB →ₗ[ℂ] WA :=
    { toFun := fun y ↦ ⟨A (y : H), LinearMap.mem_range_self _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add A _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul A c _) }
  let Q : WA →ₗ[ℂ] WB :=
    { toFun := fun x ↦ ⟨B (x : H), LinearMap.mem_range_self _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add B _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul B c _) }
  have hPQ : ((A ∘L B).toLinearMap.restrict fun x _ ↦
      hrAB (LinearMap.mem_range_self (A ∘L B).toLinearMap x)) = P ∘ₗ Q := by ext x; rfl
  have hQP : ((B ∘L A).toLinearMap.restrict fun x _ ↦
      hrBA (LinearMap.mem_range_self (B ∘L A).toLinearMap x)) = Q ∘ₗ P := by ext x; rfl
  classical
  let bA := Module.Free.chooseBasis ℂ WA; let bB := Module.Free.chooseBasis ℂ WB
  have hmat : Polynomial.X ^ dB * (P ∘ₗ Q).charpoly = Polynomial.X ^ dA * (Q ∘ₗ P).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (P ∘ₗ Q) bA, ← LinearMap.charpoly_toMatrix (Q ∘ₗ P) bB,
      LinearMap.toMatrix_comp bA bB bA P Q, LinearMap.toMatrix_comp bB bA bB Q P,
      show dB = Fintype.card _ from Module.finrank_eq_card_chooseBasisIndex ℂ WB,
      show dA = Fintype.card _ from Module.finrank_eq_card_chooseBasisIndex ℂ WA]
    exact Matrix.charpoly_mul_comm' (LinearMap.toMatrix bB bA P) (LinearMap.toMatrix bA bB Q)
  apply mul_left_cancel₀ (pow_ne_zero (dA + dB) Polynomial.X_ne_zero)
  calc Polynomial.X ^ (dA + dB) * (A ∘L B).paddedCharpoly m
      = Polynomial.X ^ m * (Polynomial.X ^ dB * (P ∘ₗ Q).charpoly) := by
        rw [← paddedCharpoly_eq_of_range_le hrAB hmA, hPQ, ← mul_assoc, ← pow_add,
          show (dA + dB) + (m - dA) = m + dB by omega, pow_add, mul_assoc]
    _ = Polynomial.X ^ m * (Polynomial.X ^ dA * (Q ∘ₗ P).charpoly) := by rw [hmat]
    _ = Polynomial.X ^ (dA + dB) * (B ∘L A).paddedCharpoly m := by
        rw [← mul_assoc, ← pow_add, ← show (dA + dB) + (m - dB) = m + dA by omega,
          pow_add, mul_assoc, ← hQP, paddedCharpoly_eq_of_range_le hrBA hmB]

/-- Sum of the roots of `T.paddedCharpoly m` equals the trace of `T.restrictRange`. -/
theorem sum_roots_paddedCharpoly_eq_trace {m : ℕ} {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) : (T.paddedCharpoly m).roots.sum =
      LinearMap.trace ℂ (LinearMap.range T.toLinearMap) T.restrictRange := by
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  rw [paddedCharpoly_def, dite_eq_left_of_eq_true (eq_true hFR)]; dsimp only
  have hne := mul_ne_zero (pow_ne_zero (m - Module.finrank ℂ (LinearMap.range T.toLinearMap))
    Polynomial.X_ne_zero) T.restrictRange.charpoly_monic.ne_zero
  rw [Polynomial.roots_mul hne, Multiset.sum_add, Polynomial.roots_X_pow, Multiset.sum_nsmul,
    Multiset.sum_singleton, smul_zero, zero_add,
    ← Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

private lemma hasSummableDiagonalTrace_rankOne {ι : Type*} (b : HilbertBasis ι ℂ H) (u v : H) :
    (InnerProductSpace.rankOne ℂ u v).HasSummableDiagonalTrace b := by
  rw [hasSummableDiagonalTrace_iff]
  have hu : Summable fun i ↦ ‖⟪b i, u⟫_ℂ‖ ^ 2 := by
    simpa [b.repr_apply_apply] using (b.repr u).memℓp.summable (by norm_num)
  have hv : Summable fun i ↦ ‖⟪v, b i⟫_ℂ‖ ^ 2 :=
    (show Summable fun i ↦ ‖⟪b i, v⟫_ℂ‖ ^ 2 by
      simpa [b.repr_apply_apply] using (b.repr v).memℓp.summable (by norm_num)).congr fun i ↦ by
      rw [← inner_conj_symm v (b i), RCLike.norm_conj]
  refine Summable.of_norm_bounded ((hv.add hu).mul_left (1 / 2 : ℝ)) fun i ↦ ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul]
  nlinarith [sq_nonneg (‖⟪v, b i⟫_ℂ‖ - ‖⟪b i, u⟫_ℂ‖)]

variable [CompleteSpace H]

private lemma operatorTrace_rankOne (u v : H) :
    (InnerProductSpace.rankOne ℂ u v).operatorTrace = ⟪v, u⟫_ℂ := by
  rw [operatorTrace_def]; simp_rw [InnerProductSpace.rankOne_apply, inner_smul_right]
  exact (exists_hilbertBasis ℂ H).choose_spec.choose.tsum_inner_mul_inner v u

/-- `T.operatorTrace` agrees with the algebraic trace of `T.restrictRange` on `range T`. -/
theorem operatorTrace_eq_trace_restrictRange {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) :
    T.operatorTrace = LinearMap.trace ℂ (LinearMap.range T.toLinearMap) T.restrictRange := by
  let _ := finiteDimensional_range_of_hasFiniteRange hFR
  conv_lhs => rw [finiteRange_eq_sum_rankOne (T := T)]
  rw [operatorTrace_finset_sum fun j _ ↦ hasSummableDiagonalTrace_rankOne _ _ _]
  simp_rw [operatorTrace_rankOne, adjoint_inner_left]
  rw [LinearMap.trace_eq_sum_inner T.restrictRange
    (stdOrthonormalBasis ℂ (LinearMap.range T.toLinearMap))]; rfl

/-- Sum of the roots of `T.paddedCharpoly m` equals `T.operatorTrace`. -/
theorem sum_roots_paddedCharpoly_eq_operatorTrace {m : ℕ} {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) :
    (T.paddedCharpoly m).roots.sum = T.operatorTrace := by
  rw [sum_roots_paddedCharpoly_eq_trace hFR, operatorTrace_eq_trace_restrictRange hFR]
end PaddedCharpoly

section Benchmark
private noncomputable def benchmarkOpFin2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (2 : ℝ) • InnerProductSpace.rankOne ℂ
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) (EuclideanSpace.basisFun (Fin 2) ℂ 0) -
    (3 : ℝ) • InnerProductSpace.rankOne ℂ
      (EuclideanSpace.basisFun (Fin 2) ℂ 1) (EuclideanSpace.basisFun (Fin 2) ℂ 1)

private lemma isSelfAdjoint_real_smul_rankOne_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : ℝ) (v : E) :
    IsSelfAdjoint (r • InnerProductSpace.rankOne ℂ v v) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪((r : ℂ) • InnerProductSpace.rankOne ℂ v v) x, y⟫_ℂ =
    ⟪x, ((r : ℂ) • InnerProductSpace.rankOne ℂ v v) y⟫_ℂ
  rw [smul_apply, smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    smul_smul, smul_smul, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
    inner_conj_symm x v]; ring

/-- Non-vacuous benchmark on `EuclideanSpace ℂ (Fin 2)` for inertia, charpoly, and trace. -/
theorem exists_selfAdjoint_fin2_inertia_and_paddedCharpoly :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint T ∧ T.posEigenvalueCount = 1 ∧ T.negEigenvalueCount = 1 ∧
        T.paddedCharpoly 3 =
          Polynomial.X * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 3)) ∧
        T.operatorTrace = -1 := by
  let E := EuclideanSpace ℂ (Fin 2); set b := EuclideanSpace.basisFun (Fin 2) ℂ
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hSA : IsSelfAdjoint benchmarkOpFin2 :=
    (isSelfAdjoint_real_smul_rankOne_self 2 (b 0)).sub
      (isSelfAdjoint_real_smul_rankOne_self 3 (b 1))
  have hFR : benchmarkOpFin2.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hTe (i : Fin 2) : benchmarkOpFin2 (b i) = (![(2 : ℂ), -3] i) • b i := by
    fin_cases i <;>
      · change ((2 : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0) -
          (3 : ℂ) • InnerProductSpace.rankOne ℂ (b 1) (b 1)) _ = _
        simp [sub_apply, smul_apply, InnerProductSpace.rankOne_apply, horth, neg_smul]
  have hform (i : Fin 2) (r : ℝ) (hTi : benchmarkOpFin2 (b i) = (r : ℂ) • b i) (c : ℂ) :
      (⟪c • b i, benchmarkOpFin2 (c • b i)⟫_ℂ).re = r * ‖c‖ ^ 2 := by
    rw [show ⟪c • b i, benchmarkOpFin2 (c • b i)⟫_ℂ = (r : ℂ) * (‖c‖ ^ 2 : ℂ) by
      rw [map_smul, hTi, inner_smul_left, inner_smul_right, inner_smul_right,
        show ⟪b i, b i⟫_ℂ = 1 by simp, mul_one, ← mul_assoc, Complex.conj_mul']; ring]; norm_cast
  have hpos_ge : 1 ≤ benchmarkOpFin2.posEigenvalueCount := by
    rw [← finrank_span_singleton (b.orthonormal.ne_zero 0) (K := ℂ)]
    refine finrank_le_posEigenvalueCount_of_re_inner_pos hSA hFR fun v hv hv0 ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := fun hc0 ↦ hv0 (by simp [hc0])
    rw [hform 0 2 (hTe 0) c]; positivity
  have hneg_ge : 1 ≤ benchmarkOpFin2.negEigenvalueCount := by
    rw [← finrank_span_singleton (b.orthonormal.ne_zero 1) (K := ℂ)]
    refine finrank_le_negEigenvalueCount_of_re_inner_neg hSA hFR fun v hv hv0 ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hc0 ↦ hv0 (by simp [hc0]))
    rw [hform 1 (-3) (by simpa using hTe 1) c]; linarith
  have hsum_le : benchmarkOpFin2.posEigenvalueCount + benchmarkOpFin2.negEigenvalueCount ≤ 2 := by
    rw [← finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hSA hFR]
    simpa [finrank_euclideanSpace] using
      Submodule.finrank_le (LinearMap.range benchmarkOpFin2.toLinearMap)
  have hcp : benchmarkOpFin2.paddedCharpoly 3 =
      Polynomial.X * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 3)) := by
    have htop : Module.finrank ℂ (⊤ : Submodule ℂ E) = 2 := by simp [E, finrank_euclideanSpace]
    rw [← paddedCharpoly_eq_of_range_le (m := 3) (T := benchmarkOpFin2) (V := (⊤ : Submodule ℂ E))
      le_top (by rw [htop]; omega), htop]
    let fTop := benchmarkOpFin2.toLinearMap.restrict fun x (_ : x ∈ (⊤ : Submodule ℂ E)) ↦
      (le_top : LinearMap.range benchmarkOpFin2.toLinearMap ≤ ⊤)
        (LinearMap.mem_range_self benchmarkOpFin2.toLinearMap x)
    rw [show fTop.charpoly = benchmarkOpFin2.toLinearMap.charpoly by
        rw [← (Submodule.topEquiv : (⊤ : Submodule ℂ E) ≃ₗ[ℂ] E).charpoly_conj fTop]; congr 1,
      ← LinearMap.charpoly_toMatrix benchmarkOpFin2.toLinearMap b.toBasis,
      show LinearMap.toMatrix b.toBasis b.toBasis benchmarkOpFin2.toLinearMap =
        Matrix.diagonal ![(2 : ℂ), (-3 : ℂ)] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hTe],
      Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, sub_neg_eq_add]; ring
  have htr : benchmarkOpFin2.operatorTrace = -1 := by
    rw [← sum_roots_paddedCharpoly_eq_operatorTrace (m := 3) hFR, hcp]
    have h2 : (Polynomial.X - Polynomial.C (2 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 2
    have h3 : (Polynomial.X + Polynomial.C (3 : ℂ)) ≠ 0 := by
      simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-3 : ℂ)
    rw [Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero h2 h3)),
      Polynomial.roots_mul (mul_ne_zero h2 h3),
      show Polynomial.X + Polynomial.C (3 : ℂ) = Polynomial.X - Polynomial.C (-3 : ℂ) by
        simp [sub_neg_eq_add],
      Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; norm_num
  exact ⟨benchmarkOpFin2, hSA, by omega, by omega, hcp, htr⟩
end Benchmark
end ContinuousLinearMap
