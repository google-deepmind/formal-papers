module

public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.LipschitzFree.Basic

/-!
# Nonlinear Lipschitz Compact Mappings and Linearization

This module develops nonlinear *Lipschitz compact* mappings $f: M \to X$ from a pseudometric
space $M$ into a real normed space $X$, defined following Jiménez-Vargas, Sepulcre, and
Villegas-Vallecillos (2014) by relative compactness of the difference-quotient set
\[
  \mathcal{Q}(f) = \left\{\frac{f(x) - f(y)}{d(x, y)}: x, y \in M,\; d(x, y) \neq 0\right\}.
\]

We first prove the geometric unit-ball characterization of the Lipschitz-free space
`LipschitzFree M o` as the closed convex hull of its elementary molecules, and then deduce the
fundamental linearization theorem: a basepoint-preserving Lipschitz map `f: LipZeroMap M o X`
into a real Banach space `X` is Lipschitz compact if and only if its linearization
`LipschitzFree.lift f: LipschitzFree M o →L[ℝ] X` is a compact linear operator
(`IsCompactOperator`). We also establish automatic Lipschitz compactness when $M$ is finite or $X$
is finite-dimensional, invariance under constant shifts, vector-space and compositional stability,
and concrete positive and negative witnesses.

## Main declarations

* `Metric.differenceQuotients`, `Metric.IsLipschitzCompact`,
  `Metric.isLipschitzCompact_iff_totallyBounded`: difference quotients and the Lipschitz compact
  predicate on maps into normed spaces.
* `LipschitzFree.molecules`, `LipschitzFree.closedBall_unit_eq_closure_convexHull_molecules`:
  elementary molecules in `LipschitzFree M o` and the Hahn--Banach identification of the closed
  unit ball as $\overline{\mathrm{conv}}(\mathcal{M}(M))$.
* `LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift`: Jiménez-Vargas--Sepulcre--
  Villegas-Vallecillos linearization equivalence for `f: LipZeroMap M o X`.
* `Metric.IsLipschitzCompact.add_const`, `Metric.isLipschitzCompact_add_const_iff`,
  `Metric.isLipschitzCompact_sub_const_iff`, `Metric.IsLipschitzCompact.add`,
  `Metric.IsLipschitzCompact.smul`, `Metric.IsLipschitzCompact.restrict`,
  `Metric.IsLipschitzCompact.comp_continuousLinearMap`: algebraic, translation, restriction, and
  post-composition closure properties.
* `Metric.isLipschitzCompact_of_finite`,
  `Metric.IsLipschitz.isLipschitzCompact_of_finiteDimensional`: automatic Lipschitz compactness
  from finite domains or into finite-dimensional targets.
* `LipschitzFree.DiscreteNat`, `LipschitzFree.unitBasisMap`,
  `LipschitzFree.not_isLipschitzCompact_unitBasisMap`: concrete `1`-Lipschitz basepoint-preserving
  map from a discrete countable metric space into `ℓ^∞(ℕ, ℝ)` that is not Lipschitz compact.

## Source correspondence

* — `Metric.IsLipschitzCompact`,
  `LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift`.
* — `Metric.differenceQuotients`, `Metric.IsLipschitzCompact`,
  `Metric.isLipschitzCompact_def`, `Metric.isLipschitzCompact_iff_totallyBounded`.
* — `LipschitzFree.molecules`,
  `LipschitzFree.closedBall_unit_eq_closure_convexHull_molecules`,
  `LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift`,
  `Metric.isLipschitzCompact_of_finite`,
  `Metric.IsLipschitz.isLipschitzCompact_of_finiteDimensional`,
  `Metric.isLipschitzCompact_add_const_iff`, `Metric.IsLipschitzCompact.restrict`,
  `Metric.IsLipschitzCompact.comp_continuousLinearMap`.
* — `LipschitzFree.isLipschitzCompact_id_real`,
  `LipschitzFree.isCompactOperator_lift_idReal`, `LipschitzFree.DiscreteNat`,
  `LipschitzFree.unitBasisMap`, `LipschitzFree.not_isLipschitzCompact_unitBasisMap`,
  `LipschitzFree.not_isCompactOperator_lift_unitBasisMap`.

## References

* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Metric

section DefinitionsAndClosure

variable {M : Type u} [PseudoMetricSpace M]
  {X : Type v} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The set $\mathcal{Q}(f) = \{(dist x y)⁻¹ • (f x - f y) : dist x y ≠ 0\}$ of difference
quotients of a mapping `f : M → X` from a pseudometric space into a real seminormed space. -/
def differenceQuotients (f : M → X) : Set X :=
  { q : X | ∃ x y : M, dist x y ≠ 0 ∧ q = (dist x y)⁻¹ • (f x - f y) }

/-- Explicit membership characterization for `Metric.differenceQuotients`. -/
@[simp]
lemma mem_differenceQuotients_iff {f : M → X} {q : X} :
    q ∈ differenceQuotients f ↔ ∃ x y : M, dist x y ≠ 0 ∧ q = (dist x y)⁻¹ • (f x - f y) :=
  Iff.rfl

/-- On a separated metric space `N`, `differenceQuotients f` ranges over distinct pairs `x ≠ y`. -/
lemma mem_differenceQuotients_iff_ne {N : Type u} [MetricSpace N] {f : N → X} {q : X} :
    q ∈ differenceQuotients f ↔ ∃ x y : N, x ≠ y ∧ q = (dist x y)⁻¹ • (f x - f y) := by
  simp only [mem_differenceQuotients_iff, ne_eq, dist_eq_zero]

/-- For a Lipschitz map `f : M → X`, every difference quotient has norm at most
`Metric.lipschitzSeminorm f`. -/
theorem norm_le_lipschitzSeminorm_of_mem_differenceQuotients {f : M → X} (hf : IsLipschitz f)
    {q : X} (hq : q ∈ differenceQuotients f) :
    ‖q‖ ≤ lipschitzSeminorm f := by
  rcases hq with ⟨x, y, hd, rfl⟩
  have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg hd.symm
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos, ← dist_eq_norm]
  exact (inv_mul_le_iff₀ hdpos).mpr (by
    rw [mul_comm]
    exact dist_le_lipschitzSeminorm_mul_dist hf x y)

/-- A mapping `f : M → X` is *Lipschitz compact* if the closure of its difference-quotient set
`differenceQuotients f` is compact in `X`. -/
def IsLipschitzCompact (f : M → X) : Prop :=
  IsCompact (closure (differenceQuotients f))

/-- Explicit equational unfolding of `Metric.IsLipschitzCompact`. -/
lemma isLipschitzCompact_def (f : M → X) :
    IsLipschitzCompact f = IsCompact (closure (differenceQuotients f)) :=
  rfl

/-- Every Lipschitz compact map has totally bounded difference quotients. -/
theorem IsLipschitzCompact.totallyBounded_differenceQuotients {f : M → X}
    (hf : IsLipschitzCompact f) : TotallyBounded (differenceQuotients f) :=
  hf.totallyBounded.subset subset_closure

/-- Into a complete space `X`, `f : M → X` is Lipschitz compact if and only if
`differenceQuotients f` is totally bounded. -/
theorem isLipschitzCompact_iff_totallyBounded [CompleteSpace X] {f : M → X} :
    IsLipschitzCompact f ↔ TotallyBounded (differenceQuotients f) :=
  ⟨IsLipschitzCompact.totallyBounded_differenceQuotients,
    fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure⟩

/-- On a separated metric space `N`, every Lipschitz compact map is automatically Lipschitz. -/
theorem IsLipschitzCompact.isLipschitz {N : Type u} [MetricSpace N] {f : N → X}
    (hf : IsLipschitzCompact f) : IsLipschitz f := by
  obtain ⟨C, hCpos, hC⟩ := hf.isBounded.exists_pos_norm_le
  refine isLipschitz_iff_exists_real.mpr ⟨C, hCpos.le, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hdpos : 0 < dist x y := dist_pos.mpr hxy
    have hmem : (dist x y)⁻¹ • (f x - f y) ∈ closure (differenceQuotients f) :=
      subset_closure ⟨x, y, hdpos.ne', rfl⟩
    have hle := hC _ hmem
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos, ← dist_eq_norm,
      inv_mul_le_iff₀ hdpos, mul_comm] at hle
    exact hle

/-- Every constant map is Lipschitz compact (`differenceQuotients` is `{0}` or `∅`). -/
theorem isLipschitzCompact_const (v : X) : IsLipschitzCompact (fun _ : M ↦ v) := by
  have hsub : differenceQuotients (fun _ : M ↦ v) ⊆ ({0} : Set X) := by
    rintro _ ⟨_, _, _, rfl⟩
    simp
  exact IsCompact.of_isClosed_subset isCompact_singleton.closure isClosed_closure
    (closure_mono hsub)

/-- Shifting a map by a constant vector `x ↦ f x + v` does not change `differenceQuotients`. -/
@[simp]
theorem differenceQuotients_add_const (f : M → X) (v : X) :
    differenceQuotients (fun x ↦ f x + v) = differenceQuotients f := by
  ext q
  simp only [mem_differenceQuotients_iff, add_sub_add_right_eq_sub]

/-- Shifting a map by subtracting a constant vector `x ↦ f x - v` does not change
`differenceQuotients`. -/
@[simp]
theorem differenceQuotients_sub_const (f : M → X) (v : X) :
    differenceQuotients (fun x ↦ f x - v) = differenceQuotients f := by
  ext q
  simp only [mem_differenceQuotients_iff, sub_sub_sub_cancel_right]

/-- Adding a constant vector preserves `IsLipschitzCompact`. -/
theorem IsLipschitzCompact.add_const {f : M → X} (hf : IsLipschitzCompact f) (v : X) :
    IsLipschitzCompact (fun x ↦ f x + v) := by
  simpa only [IsLipschitzCompact, differenceQuotients_add_const] using hf

/-- Subtracting a constant vector preserves `IsLipschitzCompact`. -/
theorem IsLipschitzCompact.sub_const {f : M → X} (hf : IsLipschitzCompact f) (v : X) :
    IsLipschitzCompact (fun x ↦ f x - v) := by
  simpa only [IsLipschitzCompact, differenceQuotients_sub_const] using hf

/-- `x ↦ f x + v` is Lipschitz compact if and only if `f` is Lipschitz compact. -/
@[simp]
theorem isLipschitzCompact_add_const_iff (f : M → X) (v : X) :
    IsLipschitzCompact (fun x ↦ f x + v) ↔ IsLipschitzCompact f := by
  simp only [IsLipschitzCompact, differenceQuotients_add_const]

/-- `x ↦ f x - v` is Lipschitz compact if and only if `f` is Lipschitz compact. -/
@[simp]
theorem isLipschitzCompact_sub_const_iff (f : M → X) (v : X) :
    IsLipschitzCompact (fun x ↦ f x - v) ↔ IsLipschitzCompact f := by
  simp only [IsLipschitzCompact, differenceQuotients_sub_const]

/-- Restricting a Lipschitz compact map to a subset `s : Set M` yields a Lipschitz compact map. -/
theorem IsLipschitzCompact.restrict {f : M → X} (hf : IsLipschitzCompact f) (s : Set M) :
    IsLipschitzCompact (fun x : s ↦ f x) := by
  have hsub : differenceQuotients (fun x : s ↦ f x) ⊆ differenceQuotients f := by
    rintro _ ⟨x, y, hd, rfl⟩
    exact ⟨x.val, y.val, hd, rfl⟩
  exact IsCompact.of_isClosed_subset hf isClosed_closure (closure_mono hsub)

/-- Post-composing a Lipschitz compact map with a continuous linear operator into a normed space
preserves Lipschitz compactness. -/
theorem IsLipschitzCompact.comp_continuousLinearMap {Y : Type w} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : M → X} (hf : IsLipschitzCompact f) (T : X →L[ℝ] Y) :
    IsLipschitzCompact (T ∘ f) := by
  have himg : differenceQuotients (T ∘ f) = T '' differenceQuotients f := by
    ext q
    simp only [mem_differenceQuotients_iff, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, y, hd, rfl⟩
      exact ⟨(dist x y)⁻¹ • (f x - f y), ⟨x, y, hd, rfl⟩, by rw [map_smul, map_sub]⟩
    · rintro ⟨w, ⟨x, y, hd, rfl⟩, rfl⟩
      exact ⟨x, y, hd, by rw [map_smul, map_sub]⟩
  have hK : IsCompact (T '' closure (differenceQuotients f)) := hf.image T.continuous
  have hsub : closure (differenceQuotients (T ∘ f)) ⊆ T '' closure (differenceQuotients f) := by
    rw [himg]
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  exact IsCompact.of_isClosed_subset hK isClosed_closure hsub

/-- Scalar multiplication preserves `IsLipschitzCompact` into a normed space. -/
theorem IsLipschitzCompact.smul {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : M → Y} (c : ℝ) (hf : IsLipschitzCompact f) :
    IsLipschitzCompact (c • f) :=
  hf.comp_continuousLinearMap (c • ContinuousLinearMap.id ℝ Y)

/-- Pointwise addition of Lipschitz compact maps into a normed space is Lipschitz compact. -/
theorem IsLipschitzCompact.add {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : M → Y} (hf : IsLipschitzCompact f) (hg : IsLipschitzCompact g) :
    IsLipschitzCompact (f + g) := by
  have hsub : differenceQuotients (f + g) ⊆
      closure (differenceQuotients f) + closure (differenceQuotients g) := by
    rintro _ ⟨x, y, hd, rfl⟩
    refine ⟨(dist x y)⁻¹ • (f x - f y), subset_closure ⟨x, y, hd, rfl⟩,
      (dist x y)⁻¹ • (g x - g y), subset_closure ⟨x, y, hd, rfl⟩, ?_⟩
    simp only [Pi.add_apply]
    rw [← smul_add, add_sub_add_comm]
  have hK : IsCompact (closure (differenceQuotients f) + closure (differenceQuotients g)) :=
    IsCompact.add hf hg
  exact IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Every mapping from a finite pseudometric space into a normed space is Lipschitz compact. -/
theorem isLipschitzCompact_of_finite {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Finite M] (f : M → Y) : IsLipschitzCompact f := by
  have hfin : (differenceQuotients f).Finite := by
    refine ((Set.finite_univ (α := M × M)).image
      (fun p : M × M ↦ (dist p.1 p.2)⁻¹ • (f p.1 - f p.2))).subset ?_
    rintro _ ⟨x, y, _, rfl⟩
    exact ⟨(x, y), mem_univ _, rfl⟩
  rw [IsLipschitzCompact, hfin.isClosed.closure_eq]
  exact hfin.isCompact

/-- Every Lipschitz mapping into a finite-dimensional real normed space is Lipschitz compact. -/
theorem IsLipschitz.isLipschitzCompact_of_finiteDimensional
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : M → Y} (hf : IsLipschitz f) : IsLipschitzCompact f := by
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have hbdd : Bornology.IsBounded (differenceQuotients f) :=
    isBounded_iff_forall_norm_le.mpr
      ⟨lipschitzSeminorm f, fun _ hq ↦ norm_le_lipschitzSeminorm_of_mem_differenceQuotients hf hq⟩
  exact isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure

end DefinitionsAndClosure

end Metric

namespace LipschitzFree

section Molecules

/-- The set $\mathcal{M}(M) = \mathcal{Q}(\delta_o) \cup \{0\}$ of elementary molecules (together
with `0`) inside `LipschitzFree M o`. -/
noncomputable def molecules (M : Type u) [PseudoMetricSpace M] (o : M) : Set (LipschitzFree M o) :=
  insert 0 (differenceQuotients (dirac o))

end Molecules

section UnitBallAndLinearization

variable {M : Type u} [PseudoMetricSpace M] {o : M}

/-- `0` belongs to `molecules M o`. -/
@[simp]
theorem zero_mem_molecules (o : M) : (0 : LipschitzFree M o) ∈ molecules M o :=
  mem_insert 0 _

/-- Every elementary molecule `(dist x y)⁻¹ • (dirac o x - dirac o y)` with `dist x y ≠ 0` has
norm `1` in `LipschitzFree M o`. -/
theorem norm_molecule {x y : M} (hd : dist x y ≠ 0) :
    ‖(dist x y)⁻¹ • (dirac o x - dirac o y)‖ = 1 := by
  have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg hd.symm
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos, ← dist_eq_norm, dist_dirac,
    inv_mul_cancel₀ hd]

/-- Every element of `molecules M o` lies in the closed unit ball of `LipschitzFree M o`. -/
theorem molecules_subset_closedBall_unit (o : M) :
    molecules M o ⊆ closedBall (0 : LipschitzFree M o) 1 := by
  rintro μ (rfl | ⟨x, y, hd, rfl⟩)
  · simp
  · rw [mem_closedBall_zero_iff, norm_molecule hd]

/-- Geometric unit-ball theorem for Lipschitz-free spaces: the closed unit ball of
`LipschitzFree M o` equals the norm closure of the convex hull of `molecules M o`. -/
theorem closedBall_unit_eq_closure_convexHull_molecules (o : M) :
    closedBall (0 : LipschitzFree M o) 1 = closure (convexHull ℝ (molecules M o)) := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · by_contra hnotMem
    have hconv : Convex ℝ (closure (convexHull ℝ (molecules M o))) :=
      (convex_convexHull ℝ (molecules M o)).closure
    obtain ⟨ψ, u, hC, hμ_gt⟩ :=
      geometric_hahn_banach_closed_point hconv isClosed_closure hnotMem
    have h0mem : (0 : LipschitzFree M o) ∈ closure (convexHull ℝ (molecules M o)) :=
      subset_closure (subset_convexHull ℝ (molecules M o) (zero_mem_molecules o))
    have hu_pos : 0 < u := by
      simpa only [map_zero] using hC 0 h0mem
    let ψ' : StrongDual ℝ (LipschitzFree M o) := u⁻¹ • ψ
    let g : LipZeroMap M o ℝ := dualEquiv M o ψ'
    have hg_norm : ‖g‖ ≤ 1 := by
      refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun x y ↦ ?_
      rw [one_mul, Real.norm_eq_abs]
      rcases eq_or_ne (dist x y) 0 with hd | hd
      · have hle := g.dist_apply_le x y
        rw [hd, mul_zero, Real.dist_eq] at hle
        rwa [hd]
      · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
        have hm₁ : (dist x y)⁻¹ • (dirac o x - dirac o y) ∈
            closure (convexHull ℝ (molecules M o)) :=
          subset_closure (subset_convexHull ℝ _ (Or.inr ⟨x, y, hd, rfl⟩))
        have hm₂ : (dist y x)⁻¹ • (dirac o y - dirac o x) ∈
            closure (convexHull ℝ (molecules M o)) :=
          subset_closure (subset_convexHull ℝ _ (Or.inr ⟨y, x, by rwa [dist_comm], rfl⟩))
        have hlt₁ := hC _ hm₁
        have hlt₂ := hC _ hm₂
        rw [dist_comm] at hlt₂
        have habs_mol : |ψ ((dist x y)⁻¹ • (dirac o x - dirac o y))| ≤ u := by
          refine abs_le.mpr ⟨?_, hlt₁.le⟩
          have hneg : ψ ((dist x y)⁻¹ • (dirac o y - dirac o x)) =
              -ψ ((dist x y)⁻¹ • (dirac o x - dirac o y)) := by
            rw [← neg_sub (dirac o x) (dirac o y), smul_neg, map_neg]
          linarith
        have hval : g x - g y = ψ' (dirac o x - dirac o y) := by
          simp [g]
        have hψ' : |ψ' ((dist x y)⁻¹ • (dirac o x - dirac o y))| ≤ 1 := by
          simp only [ψ', smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hu_pos]
          exact (inv_mul_le_iff₀ hu_pos).mpr (by linarith)
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hdpos,
          inv_mul_le_iff₀ hdpos, mul_one, ← hval] at hψ'
        exact hψ'
    have hψ'_norm : ‖ψ'‖ ≤ 1 := by
      simpa [g] using hg_norm
    have hψ'μ_gt : 1 < ψ' μ := by
      simp only [ψ', smul_apply, smul_eq_mul]
      exact (lt_inv_mul_iff₀ hu_pos).mpr (by linarith)
    have hψ'μ_le : ψ' μ ≤ 1 := by
      rw [mem_closedBall_zero_iff] at hμ
      calc ψ' μ
        _ ≤ |ψ' μ| := le_abs_self _
        _ = ‖ψ' μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ'‖ * ‖μ‖ := ψ'.le_opNorm μ
        _ ≤ 1 * 1 := mul_le_mul hψ'_norm hμ (norm_nonneg μ) zero_le_one
        _ = 1 := one_mul 1
    linarith
  · refine closure_minimal
      ((convex_closedBall (0 : LipschitzFree M o) 1).convexHull_subset_iff.mpr
        (molecules_subset_closedBall_unit o))
      isClosed_closedBall

/-- Image of `molecules M o` under `lift f` equals `insert 0 (differenceQuotients f)`. -/
theorem image_lift_molecules {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : LipZeroMap M o X) :
    lift f '' molecules M o = insert 0 (differenceQuotients (f : M → X)) := by
  ext q
  simp only [molecules, image_insert_eq, map_zero, mem_insert_iff, mem_image,
    mem_differenceQuotients_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨μ, ⟨x, y, hd, rfl⟩, rfl⟩
    exact ⟨x, y, hd, by rw [map_smul, map_sub, lift_dirac, lift_dirac]⟩
  · rintro ⟨x, y, hd, rfl⟩
    exact ⟨(dist x y)⁻¹ • (dirac o x - dirac o y), ⟨x, y, hd, rfl⟩,
      by rw [map_smul, map_sub, lift_dirac, lift_dirac]⟩

/-- **Jiménez-Vargas--Sepulcre--Villegas-Vallecillos theorem**: a basepoint-preserving Lipschitz
mapping `f : LipZeroMap M o X` into a real Banach space `X` is Lipschitz compact if and only if
its linearization `LipschitzFree.lift f : LipschitzFree M o →L[ℝ] X` is a compact linear
operator. -/
theorem isLipschitzCompact_iff_isCompactOperator_lift
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : LipZeroMap M o X) :
    IsLipschitzCompact (f : M → X) ↔ IsCompactOperator (lift f) := by
  have hcomp_iff : IsCompactOperator (lift f) ↔ TotallyBounded (lift f '' closedBall 0 1) :=
    isCompactOperator_iff_totallyBounded_image_closedBall (lift f).toLinearMap zero_lt_one
  rw [isLipschitzCompact_iff_totallyBounded, hcomp_iff]
  constructor
  · intro htb
    have htb_mol : TotallyBounded (lift f '' molecules M o) := by
      rw [image_lift_molecules]
      exact htb.insert 0
    have htb_conv : TotallyBounded (closure (convexHull ℝ (lift f '' molecules M o))) :=
      htb_mol.convexHull.closure
    refine htb_conv.subset ?_
    rw [closedBall_unit_eq_closure_convexHull_molecules]
    calc lift f '' closure (convexHull ℝ (molecules M o))
      _ ⊆ closure (lift f '' convexHull ℝ (molecules M o)) :=
        image_closure_subset_closure_image (lift f).continuous
      _ = closure (convexHull ℝ (lift f '' molecules M o)) := by
        simpa using congrArg closure ((lift f).toLinearMap.image_convexHull (molecules M o))
  · intro htb
    have hsub : differenceQuotients (f : M → X) ⊆ lift f '' closedBall 0 1 := by
      calc differenceQuotients (f : M → X)
        _ ⊆ insert 0 (differenceQuotients (f : M → X)) := subset_insert 0 _
        _ = lift f '' molecules M o := (image_lift_molecules f).symm
        _ ⊆ lift f '' closedBall 0 1 := image_mono (molecules_subset_closedBall_unit o)
    exact htb.subset hsub

end UnitBallAndLinearization

section Witnesses

/-- Positive witness: `id : ℝ → ℝ` is Lipschitz compact. -/
theorem isLipschitzCompact_id_real : IsLipschitzCompact (id : ℝ → ℝ) :=
  isLipschitz_id.isLipschitzCompact_of_finiteDimensional

/-- Positive linearization witness: `lift LipZeroMap.idReal` is a compact linear operator on
`LipschitzFree ℝ 0`. -/
theorem isCompactOperator_lift_idReal : IsCompactOperator (lift LipZeroMap.idReal) :=
  (isLipschitzCompact_iff_isCompactOperator_lift LipZeroMap.idReal).mp isLipschitzCompact_id_real

/-- Countable copy of `ℕ` equipped with the `{0, 1}` discrete metric (`dist m n = 1` for `m ≠ n`),
serving as the domain for a non-compact `1`-Lipschitz witness into `ℓ^∞(ℕ, ℝ)`. -/
structure DiscreteNat where
  /-- Underlying natural number. -/
  ofNat : ℕ
  deriving DecidableEq

/-- `{0, 1}` discrete metric on `DiscreteNat`. -/
instance instMetricSpaceDiscreteNat : MetricSpace DiscreteNat where
  dist a b := if a = b then 0 else 1
  dist_self a := by simp
  dist_comm a b := by
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  dist_triangle a b c := by
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c
        · subst hbc; simp [hac]
        · simp [hac, hab, hbc]
  eq_of_dist_eq_zero {a b} h := by
    change (if a = b then (0 : ℝ) else 1) = 0 at h
    by_contra hab
    simp [hab] at h

lemma DiscreteNat.dist_eq_one_of_ne {a b : DiscreteNat} (h : a ≠ b) : dist a b = 1 := by
  change (if a = b then (0 : ℝ) else 1) = 1
  simp [h]

/-- Standard unit-vector map `DiscreteNat → ℓ^∞(ℕ, ℝ)` sending `0 ↦ 0` and `n + 1 ↦ e_{n + 1}`,
packaged as an element of `LipZeroMap DiscreteNat ⟨0⟩ (lp (fun _ : ℕ ↦ ℝ) ⊤)`. -/
noncomputable def unitBasisMap :
    LipZeroMap DiscreteNat ⟨0⟩ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  LipZeroMap.mkOfLipschitzWith
    (fun a ↦ if a.ofNat = 0 then 0 else lp.single ⊤ a.ofNat (1 : ℝ))
    (K := 1)
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        simp
      · rw [DiscreteNat.dist_eq_one_of_ne hab, NNReal.coe_one, one_mul, dist_eq_norm]
        refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
        by_cases ha : a.ofNat = 0 <;> by_cases hb : b.ofNat = 0
        · simp [ha, hb]
        · simp only [ha, hb, ↓reduceIte, zero_sub, FunLike.coe_neg, Pi.neg_apply, norm_neg,
            lp.single_apply, Pi.single_apply]
          split_ifs <;> norm_num
        · simp only [ha, hb, ↓reduceIte, sub_zero, lp.single_apply, Pi.single_apply]
          split_ifs <;> norm_num
        · simp only [ha, hb, ↓reduceIte, FunLike.coe_sub, Pi.sub_apply, lp.single_apply,
            Pi.single_apply, Real.norm_eq_abs]
          split_ifs <;> norm_num)
    (by simp)

/-- Negative witness: `unitBasisMap : DiscreteNat → ℓ^∞(ℕ, ℝ)` is globally `1`-Lipschitz and
basepoint-preserving, yet is *not* Lipschitz compact because its difference quotients contain the
1-separated sequence `e_{n + 1}`. -/
theorem not_isLipschitzCompact_unitBasisMap :
    ¬ IsLipschitzCompact (unitBasisMap : DiscreteNat → lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hcomp
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single ⊤ (n + 1) (1 : ℝ)
  have hu_mem : ∀ n : ℕ, u n ∈ closure (differenceQuotients (unitBasisMap : DiscreteNat → _)) := by
    intro n
    refine subset_closure ⟨⟨n + 1⟩, ⟨0⟩, ?_, ?_⟩
    · rw [DiscreteNat.dist_eq_one_of_ne]
      · exact one_ne_zero
      · intro h
        exact Nat.succ_ne_zero n (congrArg DiscreteNat.ofNat h)
    · have hd : dist (⟨n + 1⟩ : DiscreteNat) ⟨0⟩ = 1 :=
        DiscreteNat.dist_eq_one_of_ne fun h ↦
          Nat.succ_ne_zero n (congrArg DiscreteNat.ofNat h)
      rw [hd, inv_one, one_smul]
      simp [u, unitBasisMap]
  obtain ⟨y, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hu_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / 2) (by norm_num)
  have hlt : dist (u (φ N)) (u (φ (N + 1))) < 1 / 2 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hge : (1 : ℝ) ≤ dist (u (φ N)) (u (φ (N + 1))) := by
    rw [dist_eq_norm]
    have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (u (φ N) - u (φ (N + 1))) (φ N + 1)
    simpa [u, lp.single_apply, Pi.single_apply, hne] using hcoord
  linarith

/-- Negative linearization witness: `lift unitBasisMap` is a bounded linear operator on
`LipschitzFree DiscreteNat ⟨0⟩` that is *not* a compact operator. -/
theorem not_isCompactOperator_lift_unitBasisMap :
    ¬ IsCompactOperator (lift unitBasisMap) :=
  mt (isLipschitzCompact_iff_isCompactOperator_lift unitBasisMap).mpr
    not_isLipschitzCompact_unitBasisMap

end Witnesses

end LipschitzFree
