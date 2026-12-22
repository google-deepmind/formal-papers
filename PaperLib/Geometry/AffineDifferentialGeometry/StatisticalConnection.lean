module

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Statistical Duality, Alpha-Families, Pick Invariant, and Hessian Structures

This module proves statistical torsion--Codazzi duality, Amari $\alpha$-connection family
identities, orthonormal-basis independence and the Maschke--Pick--Berwald `List.TFAE` vanishing
criterion for the squared cubic norm and Pick invariant on smooth Riemannian manifolds, and
explicit dually flat separable exponential Hessian and non-Codazzi torsion-free perturbation models
on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric` duality lemmas:
  `isTorsionFree_conjugateConnection_iff_isCodazziPair` and
  `isStatisticalConnection_conjugateConnection_iff`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_one`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_neg_one`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.conjugateConnection_alphaConnection`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cubicForm_alphaConnection`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStatisticalConnection.alphaConnection`:
  Amari's $\alpha$-connection symmetry and statistical closure.
- `CovariantDerivative.cubicNormSq`, `CovariantDerivative.pickInvariant`,
  `Bundle.ContMDiffRiemannianMetric.cubicNormSq`, `Bundle.ContMDiffRiemannianMetric.pickInvariant`,
  `CovariantDerivative.cubicNormSq_eq_zero_tfae`: squared cubic norm $\mathcal{N}_g(\nabla)$, Pick
  invariant $J_g(\nabla)$, and the Maschke--Pick--Berwald vanishing criterion.
- `TauCeti.Manifold.expHessianRiemannianMetric`, `TauCeti.Manifold.expHessianMetric`,
  `TauCeti.Manifold.symPerturbation`, `TauCeti.Manifold.symPerturbationConnection`: separable
  exponential Hessian model on `EuclideanSpace ℝ (Fin 2)` and non-Codazzi torsion-free perturbation.

## References

* Esra Erkan, Kazuhiko Takano, Mehmet Gülbahar, *Locally Product-like Statistical Manifolds and
  Their Hypersurfaces*, arXiv:2212.02862v1 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Statistical torsion-Codazzi duality**: when `cov` is torsion-free, `g.conjugateConnection cov`
is torsion-free if and only if `(g, cov)` is a Codazzi pair. -/
theorem isTorsionFree_conjugateConnection_iff_isCodazziPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree) :
    (g.conjugateConnection cov).IsTorsionFree ↔ g.IsCodazziPair cov := by
  rw [isCodazziPair_def]
  constructor
  · intro htDual x u v w
    have hX := mdifferentiableAt_extend I E u; have hY := mdifferentiableAt_extend I E v
    have h1 := (CovariantDerivative.isTorsionFree_iff _).mp htDual hX hY
    have h2 := (CovariantDerivative.isTorsionFree_iff _).mp ht hX hY
    simp only [g.conjugateConnection_apply, extend_apply_self] at h1 h2
    have hdiff : g.conjugateDiffOneForm cov x v u - g.conjugateDiffOneForm cov x u v = 0 := by
      calc g.conjugateDiffOneForm cov x v u - g.conjugateDiffOneForm cov x u v
        _ = ((cov (extend E v) x u + g.conjugateDiffOneForm cov x v u) -
              (cov (extend E u) x v + g.conjugateDiffOneForm cov x u v)) -
            (cov (extend E v) x u - cov (extend E u) x v) := by abel
        _ = mlieBracket I (extend E u) (extend E v) x -
              mlieBracket I (extend E u) (extend E v) x := by rw [h1, h2]
        _ = 0 := sub_self _
    have hpair := congrArg (g x w) (sub_eq_zero.mp hdiff)
    simp only [g.apply_conjugateDiffOneForm] at hpair
    rw [cubicForm_apply, cubicForm_apply, cov.derivBilinearTensor_apply_comm g.apply_comm v w,
      cov.derivBilinearTensor_apply_comm g.apply_comm u w]; exact hpair
  · intro hcod; rw [conjugateConnection_def]
    refine CovariantDerivative.isTorsionFree_addOneForm ht fun x v u ↦ ?_
    rw [← sub_eq_zero]; refine (g.nondegenerate x).2 _ fun w ↦ ?_
    change g x w (g.conjugateDiffOneForm cov x v u - g.conjugateDiffOneForm cov x u v) = 0
    rw [map_sub, g.apply_conjugateDiffOneForm, g.apply_conjugateDiffOneForm,
      cov.derivBilinearTensor_apply_comm g.apply_comm w v,
      cov.derivBilinearTensor_apply_comm g.apply_comm w u,
      ← g.cubicForm_apply, ← g.cubicForm_apply, hcod x u v w, sub_self]

/-- `g.conjugateConnection cov` is statistical for `g` if and only if `cov` is statistical. -/
theorem isStatisticalConnection_conjugateConnection_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.IsStatisticalConnection (g.conjugateConnection cov) ↔ g.IsStatisticalConnection cov := by
  suffices ∀ {c}, g.IsStatisticalConnection c →
      g.IsStatisticalConnection (g.conjugateConnection c) by
    refine ⟨fun h ↦ ?_, this⟩; simpa only [g.conjugateConnection_conjugateConnection] using this h
  intro c hc
  rw [isStatisticalConnection_iff]
  refine ⟨(g.isTorsionFree_conjugateConnection_iff_isCodazziPair hc.isTorsionFree).mpr
    hc.isCodazziPair, (isCodazziPair_def g _).mpr fun x u v w ↦ ?_⟩
  simp only [g.cubicForm_conjugateConnection, neg_apply,
    hc.isCodazziPair.cubicForm_swap_first_second x u v w]

/-- At `α = 1`, Amari's `α`-connection recovers the primal connection `cov`. -/
@[simp]
theorem alphaConnection_one (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.alphaConnection cov 1 = cov := by
  ext Z x v; rw [alphaConnection_apply]; norm_num

/-- At `α = -1`, Amari's `α`-connection equals the conjugate connection `g.conjugateConnection cov`.
-/
@[simp]
theorem alphaConnection_neg_one (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    g.alphaConnection cov (-1) = g.conjugateConnection cov := by
  ext Z x v; rw [alphaConnection_apply]; norm_num

/-- The covariant derivative of `g` along `g.alphaConnection cov α` scales by `α`. -/
@[simp]
theorem derivBilinearTensor_alphaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    (g.alphaConnection cov α).derivBilinearTensor g x = α • cov.derivBilinearTensor g x := by
  ext y z v; rw [alphaConnection_def, g.derivBilinearTensor_affineCombination]
  simp only [g.derivBilinearTensor_conjugateConnection, neg_apply, smul_apply, smul_eq_mul]; ring

/-- The cubic form of `g.alphaConnection cov α` scales by `α`. -/
@[simp]
theorem cubicForm_alphaConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    g.cubicForm (g.alphaConnection cov α) x = α • g.cubicForm cov x := by
  ext u v w; simp only [cubicForm_apply, derivBilinearTensor_alphaConnection, smul_apply,
    smul_eq_mul]

/-- The conjugate difference `1`-form of `g.alphaConnection cov α` scales by `α`. -/
@[simp]
theorem conjugateDiffOneForm_alphaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    g.conjugateDiffOneForm (g.alphaConnection cov α) x = α • g.conjugateDiffOneForm cov x := by
  ext z v; rw [← sub_eq_zero]; refine (g.nondegenerate x).2 _ fun y ↦ ?_
  change g x y (g.conjugateDiffOneForm (g.alphaConnection cov α) x z v -
    (α • g.conjugateDiffOneForm cov x) z v) = 0
  simp only [map_sub, smul_apply, map_smul, g.apply_conjugateDiffOneForm,
    g.derivBilinearTensor_alphaConnection, smul_eq_mul]; ring

/-- Conjugating `g.alphaConnection cov α` negates `α`: `(∇^{(α)})^{*,g} = ∇^{(-α)}`. -/
@[simp]
theorem conjugateConnection_alphaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) :
    g.conjugateConnection (g.alphaConnection cov α) = g.alphaConnection cov (-α) := by
  ext Z x v
  simp only [conjugateConnection_apply, alphaConnection_apply,
    conjugateDiffOneForm_alphaConnection, smul_apply]; module

/-- If `cov` is statistical for `g`, then `g.alphaConnection cov α` is statistical for all `α`. -/
theorem IsStatisticalConnection.alphaConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsStatisticalConnection cov) (α : ℝ) :
    g.IsStatisticalConnection (g.alphaConnection cov α) := by
  have hDual := (g.isStatisticalConnection_conjugateConnection_iff cov).mpr h
  have htα : (g.alphaConnection cov α).IsTorsionFree := by
    rw [alphaConnection_def]
    exact h.isTorsionFree.affineCombination hDual.isTorsionFree _
  refine (isStatisticalConnection_iff g _).mpr ⟨htα, (isCodazziPair_def g _).mpr fun x u v w ↦ ?_⟩
  simp only [g.cubicForm_alphaConnection, smul_apply, smul_eq_mul,
    h.isCodazziPair.cubicForm_swap_first_second x u v w]

/-- If `cov` is statistical for `g`, then `g.alphaConnection cov 0` is Levi-Civita for `g`. -/
theorem IsStatisticalConnection.isLeviCivitaConnection_alphaConnection_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsStatisticalConnection cov) :
    g.IsLeviCivitaConnection (g.alphaConnection cov 0) := by
  have hDual := (g.isStatisticalConnection_conjugateConnection_iff cov).mpr h
  rw [alphaConnection_def]
  simpa using (g.areConjugateConnections_conjugateConnection cov).isLeviCivitaConnection_midpoint
    h.isTorsionFree hDual.isTorsionFree

end FiniteDimensional

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace CovariantDerivative

section Riemannian

open TauCeti.Manifold
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_linear_sq_eq_of_orthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V) (L : V →ₗ[ℝ] ℝ) :
    ∑ i, (L (b i)) ^ 2 = ∑ p, (L (c p)) ^ 2 := by
  classical
  have hexp (p : κ) : L (c p) = ∑ i, L (b i) * ⟪b i, c p⟫_ℝ := (b.sum_apply_mul_inner L (c p)).symm
  calc ∑ i, (L (b i)) ^ 2
    _ = ∑ i, ∑ i', L (b i) * L (b i') * ∑ p, ⟪b i, c p⟫_ℝ * ⟪c p, b i'⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have horth : ∀ i', ∑ p, ⟪b i, c p⟫_ℝ * ⟪c p, b i'⟫_ℝ = ⟪b i, b i'⟫_ℝ := fun i' ↦ by
          simpa [real_inner_comm (c _) (b i')] using c.sum_inner_mul_inner (b i) (b i')
        simp_rw [horth, b.inner_eq_ite]; simp [sq]
    _ = ∑ i, ∑ p, ∑ i', L (b i) * L (b i') * (⟪b i, c p⟫_ℝ * ⟪c p, b i'⟫_ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ i', L (b i) * L (b i') * (⟪b i, c p⟫_ℝ * ⟪c p, b i'⟫_ℝ) := Finset.sum_comm
    _ = ∑ p, (∑ i, L (b i) * ⟪b i, c p⟫_ℝ) * (∑ i', L (b i') * ⟪b i', c p⟫_ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [real_inner_comm (c p) (b i')]; ring
    _ = ∑ p, (L (c p)) ^ 2 := Finset.sum_congr rfl fun p _ ↦ by rw [← hexp p, sq]

private theorem sum_trilinear_sq_eq_of_orthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V)
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) :
    (∑ i, ∑ j, ∑ k, (T (b i) (b j) (b k)) ^ 2) = ∑ p, ∑ q, ∑ r, (T (c p) (c q) (c r)) ^ 2 := by
  have h1 (u w : V) : ∑ i, (T (b i) u w) ^ 2 = ∑ p, (T (c p) u w) ^ 2 :=
    sum_linear_sq_eq_of_orthonormalBasis b c
      { toFun := fun v ↦ T v u w, map_add' := by simp, map_smul' := by simp }
  have h2 (v w : V) : ∑ j, (T v (b j) w) ^ 2 = ∑ q, (T v (c q) w) ^ 2 :=
    sum_linear_sq_eq_of_orthonormalBasis b c
      { toFun := fun u ↦ T v u w, map_add' := by simp, map_smul' := by simp }
  have h3 (v u : V) : ∑ k, (T v u (b k)) ^ 2 = ∑ r, (T v u (c r)) ^ 2 :=
    sum_linear_sq_eq_of_orthonormalBasis b c (T v u).toLinearMap
  calc (∑ i, ∑ j, ∑ k, (T (b i) (b j) (b k)) ^ 2)
    _ = ∑ i, ∑ r, ∑ j, (T (b i) (b j) (c r)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_congr rfl fun j _ ↦ h3 (b i) (b j)).trans Finset.sum_comm
    _ = ∑ r, ∑ q, ∑ i, (T (b i) (c q) (c r)) ^ 2 :=
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ h2 (b i) (c r)).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
    _ = ∑ p, ∑ q, ∑ r, (T (c p) (c q) (c r)) ^ 2 :=
        (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ h1 (c q) (c r)).trans
          ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))

/-- Squared cubic norm `𝒩_g(∇)(x) = ∑_{i,j,k} (C^{g,∇}_x(e_i, e_j, e_k))^2` on a smooth Riemannian
manifold. -/
def cubicNormSq (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, ∑ j, ∑ k, ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x
    (e i) (e j) (e k)) ^ 2

/-- Definitional equality for `CovariantDerivative.cubicNormSq`. -/
theorem cubicNormSq_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    cov.cubicNormSq x =
      let e := stdOrthonormalBasis ℝ (TangentSpace I x)
      ∑ i, ∑ j, ∑ k, ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x
        (e i) (e j) (e k)) ^ 2 := by
  rw [cubicNormSq]

/-- Pick invariant `J_g(∇)(x) = (4 n (n - 1))⁻¹ 𝒩_g(∇)(x)` for `n = dim_ℝ E ≥ 2`, and `0` for
`n < 2`. -/
def pickInvariant (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  if 2 ≤ Module.finrank ℝ E then
    (4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))⁻¹ * cov.cubicNormSq x
  else 0

/-- Definitional equality for `CovariantDerivative.pickInvariant`. -/
theorem pickInvariant_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    cov.pickInvariant x =
      if 2 ≤ Module.finrank ℝ E then
        (4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))⁻¹ * cov.cubicNormSq x
      else 0 := by
  rw [pickInvariant]

/-- In dimension at least `2`, `pickInvariant` equals `(4 n (n - 1))⁻¹ * cubicNormSq`. -/
theorem pickInvariant_of_two_le_finrank
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    cov.pickInvariant x =
      (4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))⁻¹ * cov.cubicNormSq x := by
  rw [pickInvariant_def]; simp [hdim]

/-- In dimension less than `2`, `pickInvariant` vanishes. -/
theorem pickInvariant_of_finrank_lt_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hdim : Module.finrank ℝ E < 2) (x : M) :
    cov.pickInvariant x = 0 := by
  rw [pickInvariant_def]; simp [not_le_of_gt hdim]

/-- `cubicNormSq` is nonnegative at every point. -/
theorem cubicNormSq_nonneg (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : 0 ≤ cov.cubicNormSq x := by
  rw [cubicNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _

/-- `pickInvariant` is nonnegative at every point. -/
theorem pickInvariant_nonneg (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : 0 ≤ cov.pickInvariant x := by
  rw [pickInvariant_def]; split_ifs with hdim
  · have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    have hpos : 0 < 4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) := by nlinarith
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (cov.cubicNormSq_nonneg x)
  · exact le_rfl

/-- `cubicNormSq` is independent of the choice of orthonormal basis `b` of `TangentSpace I x`. -/
theorem cubicNormSq_eq_sum_orthonormalBasis
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.cubicNormSq x =
      ∑ i, ∑ j, ∑ k, ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x
        (b i) (b j) (b k)) ^ 2 := by
  rw [cubicNormSq_def]
  exact sum_trilinear_sq_eq_of_orthonormalBasis (stdOrthonormalBasis ℝ (TangentSpace I x)) b _

/-- Along Amari's `α`-connection family, `cubicNormSq` scales by `α ^ 2`. -/
@[simp]
theorem cubicNormSq_alphaConnection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).alphaConnection cov α).cubicNormSq x =
      α ^ 2 * cov.cubicNormSq x := by
  rw [cubicNormSq_def, cubicNormSq_def]; dsimp only; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ContMDiffNondegenerateMetric.cubicForm_alphaConnection, smul_apply, smul_eq_mul]; ring

/-- Along Amari's `α`-connection family, `pickInvariant` scales by `α ^ 2`. -/
@[simp]
theorem pickInvariant_alphaConnection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).alphaConnection cov α).pickInvariant x =
      α ^ 2 * cov.pickInvariant x := by
  rw [pickInvariant_def, pickInvariant_def]; split_ifs with hdim
  · rw [cubicNormSq_alphaConnection]; ring
  · ring

/-- Pointwise vanishing of `cubicNormSq` is equivalent to vanishing of the cubic form. -/
theorem cubicNormSq_eq_zero_iff_cubicForm_apply_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    cov.cubicNormSq x = 0 ↔
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x = 0 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let C := (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x
  constructor
  · intro h0; rw [cubicNormSq_def] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    have hentry : ∀ i j k, C (e i) (e j) (e k) = 0 := fun i j k ↦
      sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
          (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)) k (Finset.mem_univ k)
    ext u v w; change C u v w = 0
    let L₁ (a b : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ := (C a b).toLinearMap
    let L₂ (a c : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ C a y c, map_add' := by simp, map_smul' := by simp }
    let L₃ (b c : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ C z b c, map_add' := by simp, map_smul' := by simp }
    rw [show C u v w = ∑ k, C u v (e k) * ⟪e k, w⟫_ℝ from (e.sum_apply_mul_inner (L₁ u v) w).symm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show C u v (e k) = ∑ j, C u (e j) (e k) * ⟪e j, v⟫_ℝ from
      (e.sum_apply_mul_inner (L₂ u (e k)) v).symm]
    have hv0 : ∑ j, C u (e j) (e k) * ⟪e j, v⟫_ℝ = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [show C u (e j) (e k) = ∑ i, C (e i) (e j) (e k) * ⟪e i, u⟫_ℝ from
        (e.sum_apply_mul_inner (L₃ (e j) (e k)) u).symm]
      simp [hentry]
    rw [hv0, zero_mul]
  · intro hC; rw [cubicNormSq_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 := congr($hC (e i) (e j) (e k)); change C (e i) (e j) (e k) = 0 at h0
    change (C (e i) (e j) (e k)) ^ 2 = 0; rw [h0, sq, mul_zero]

/-- Global vanishing of `cubicNormSq` is equivalent to global vanishing of the cubic form. -/
theorem cubicNormSq_eq_zero_iff_cubicForm_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (∀ x : M, cov.cubicNormSq x = 0) ↔
      ∀ x : M, (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x = 0 :=
  forall_congr' cov.cubicNormSq_eq_zero_iff_cubicForm_apply_eq_zero

/-- Global vanishing of the cubic form of a statistical connection is equivalent to the
Levi-Civita property. -/
theorem cubicForm_eq_zero_iff_isLeviCivitaConnection
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov) :
    (∀ x : M, (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x = 0) ↔
      cov.IsLeviCivitaConnection := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  constructor
  · intro hC
    have hderiv : ∀ x : M,
        cov.derivBilinearTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) x = 0 := by
      intro x; ext v w u; have h0 := congr($(hC x) u v w)
      rwa [ContMDiffNondegenerateMetric.cubicForm_apply] at h0
    exact (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M)).mp
      ⟨ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mpr hderiv,
        cov.isTorsionFree_iff_torsion_eq_zero.mp hstat.isTorsionFree⟩
  · intro hlc x
    have hlc' := (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M)).mpr hlc
    ext u v w
    rw [ContMDiffNondegenerateMetric.cubicForm_apply, hlc'.derivBilinearTensor_eq_zero x]; rfl

/-- Pairwise equivalence between vanishing of `cubicNormSq` and `IsLeviCivitaConnection` for a
statistical connection. -/
theorem cubicNormSq_eq_zero_iff_isLeviCivitaConnection
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov) :
    (∀ x : M, cov.cubicNormSq x = 0) ↔ cov.IsLeviCivitaConnection :=
  cov.cubicNormSq_eq_zero_iff_cubicForm_eq_zero.trans
    (cubicForm_eq_zero_iff_isLeviCivitaConnection hstat)

/-- **Maschke-Pick-Berwald vanishing criterion (`List.TFAE`)** for a statistical connection on a
smooth Riemannian manifold. -/
theorem cubicNormSq_eq_zero_tfae
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov) :
    List.TFAE
      [∀ x : M, cov.cubicNormSq x = 0,
       ∀ x : M, (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).cubicForm cov x = 0,
       cov.IsLeviCivitaConnection] := by
  tfae_have 1 ↔ 2 := cov.cubicNormSq_eq_zero_iff_cubicForm_eq_zero
  tfae_have 2 ↔ 3 := cubicForm_eq_zero_iff_isLeviCivitaConnection hstat
  tfae_finish

/-- In dimension at least `2`, a statistical connection is Levi-Civita iff its Pick invariant
vanishes everywhere. -/
theorem pickInvariant_eq_zero_iff_isLeviCivitaConnection
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    (∀ x : M, cov.pickInvariant x = 0) ↔ cov.IsLeviCivitaConnection := by
  have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hpos : 0 < 4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) := by nlinarith
  rw [← cubicNormSq_eq_zero_iff_isLeviCivitaConnection hstat]
  refine forall_congr' fun x ↦ ?_
  rw [cov.pickInvariant_of_two_le_finrank hdim x, mul_eq_zero,
    iff_false_intro (inv_ne_zero hpos.ne'), false_or]

end Riemannian

end CovariantDerivative

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Squared cubic norm `𝒩_g(∇)(x)` with respect to an explicit `ContMDiffRiemannianMetric` `g`. -/
def cubicNormSq (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  cov.cubicNormSq x

/-- Pick invariant `J_g(∇)(x)` with respect to an explicit `ContMDiffRiemannianMetric` `g`. -/
def pickInvariant (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  cov.pickInvariant x

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

section HessianModel

open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

/-- Fiberwise bilinear form `g_ψ(x)(u, v) = e^{x_0} u_0 v_0 + e^{x_1} u_1 v_1` on `ℝ²`. -/
def expHessianForm (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
  Real.exp (x 0) •
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
    Real.exp (x 1) •
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))

/-- Definitional equality for `expHessianForm`. -/
theorem expHessianForm_def (x : EuclideanSpace ℝ (Fin 2)) :
    expHessianForm x =
      Real.exp (x 0) •
          ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        Real.exp (x 1) •
          ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
  rw [expHessianForm]

/-- Coordinate evaluation of `expHessianForm` on tangent vectors `(u, v)` at `x`. -/
@[simp, grind =]
theorem expHessianForm_apply (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x) :
    expHessianForm x u v =
      Real.exp (x 0) * tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0 +
        Real.exp (x 1) * tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x v 1 := by
  change (Real.exp (x 0) •
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
    Real.exp (x 1) •
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))
      (tangentSpaceCastModel (𝓡 2) x u) (tangentSpaceCastModel (𝓡 2) x v) = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring

private theorem contMDiff_expHessianForm :
    ContMDiff (𝓡 2)
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : EuclideanSpace ℝ (Fin 2) ↦
            TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) x (expHessianForm x)) := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1)
  have hc : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (x 0) • L₀ + Real.exp (x 1) • L₁) :=
    ((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul
      contDiff_const).add
      ((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).smul
        contDiff_const)
  intro x; rw [contMDiffAt_section_iff]
  refine (contMDiff_iff_contDiff.mpr hc x).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ ?_)
  ext u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
    inf_of_le_left, mem_univ, Trivialization.coe_linearMapAt_of_mem,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- Smooth positive-definite Riemannian metric on `EuclideanSpace ℝ (Fin 2)` given by the Hessian
`g_ψ(x)(u, v) = e^{x_0} u_0 v_0 + e^{x_1} u_1 v_1`. -/
def expHessianRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨expHessianForm, contMDiff_expHessianForm⟩
    ((mem_positiveDefiniteBilinearSections _).2
      ⟨(mem_symmetricBilinearSections _).2 fun x u v ↦ by
          change expHessianForm x u v = expHessianForm x v u
          rw [expHessianForm_apply, expHessianForm_apply]; ring,
        fun x u hu ↦ by
          change 0 < expHessianForm x u u; rw [expHessianForm_apply]
          set u' : EuclideanSpace ℝ (Fin 2) := tangentSpaceCastModel (𝓡 2) x u
          have hu' : u' ≠ 0 := by simpa [u'] using hu
          have hne : u' 0 ≠ 0 ∨ u' 1 ≠ 0 := by
            by_contra! h0; apply hu'; ext i; fin_cases i
            · exact h0.1
            · exact h0.2
          rcases hne with h0 | h1
          · linarith [mul_pos (Real.exp_pos (x 0)) (mul_self_pos.mpr h0),
              mul_nonneg (Real.exp_pos (x 1)).le (mul_self_nonneg (u' 1))]
          · linarith [mul_pos (Real.exp_pos (x 1)) (mul_self_pos.mpr h1),
              mul_nonneg (Real.exp_pos (x 0)).le (mul_self_nonneg (u' 0))]⟩)

/-- Coordinate evaluation of `expHessianRiemannianMetric.inner` at `x`. -/
@[simp, grind =]
theorem expHessianRiemannianMetric_inner (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    expHessianRiemannianMetric.inner x u v =
      Real.exp (x 0) * tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0 +
        Real.exp (x 1) * tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x v 1 :=
  (ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x u v).trans
    (expHessianForm_apply x u v)

/-- Smooth symmetric nondegenerate metric `g_ψ` on `EuclideanSpace ℝ (Fin 2)` induced by
`expHessianRiemannianMetric`. -/
def expHessianMetric :
    ContMDiffNondegenerateMetric (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2)) :=
  expHessianRiemannianMetric.toNondegenerateMetric

/-- Definitional equality for `expHessianMetric`. -/
theorem expHessianMetric_def :
    expHessianMetric = expHessianRiemannianMetric.toNondegenerateMetric := by
  rw [expHessianMetric]

/-- Coordinate evaluation of `expHessianMetric` on tangent vectors `(u, v)` at `x`. -/
@[simp, grind =]
theorem expHessianMetric_apply (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x) :
    expHessianMetric x u v =
      Real.exp (x 0) * tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0 +
        Real.exp (x 1) * tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x v 1 := by
  rw [expHessianMetric, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    expHessianRiemannianMetric_inner]

/-- Explicit cubic form of the flat directional connection on `EuclideanSpace ℝ (Fin 2)` with
respect to `expHessianMetric`:
`C^{g_ψ, ∇^{flat}}_x(u, v, w) = e^{x_0} u_0 v_0 w_0 + e^{x_1} u_1 v_1 w_1`. -/
theorem cubicForm_expHessianMetric_flat_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v w : TangentSpace (𝓡 2) x) :
    expHessianMetric.cubicForm
        (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) x u v w =
      Real.exp (x 0) * tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0 *
          tangentSpaceCastModel (𝓡 2) x w 0 +
        Real.exp (x 1) * tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x v 1 *
          tangentSpaceCastModel (𝓡 2) x w 1 := by
  let u' := tangentSpaceCastModel (𝓡 2) x u
  let v' := tangentSpaceCastModel (𝓡 2) x v
  let w' := tangentSpaceCastModel (𝓡 2) x w
  let C (a : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) y :=
    (tangentSpaceCastModel (𝓡 2) y).symm a
  have hC_diff (a : EuclideanSpace ℝ (Fin 2)) : MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y (C a y)) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hv : C v' x = v := ContinuousLinearEquiv.symm_apply_apply _ v
  have hw : C w' x = w := ContinuousLinearEquiv.symm_apply_apply _ w
  rw [ContMDiffNondegenerateMetric.cubicForm_apply, ← hv, ← hw,
    (CovariantDerivative.leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).derivBilinearTensor_apply
      (fun _ _ ↦ expHessianMetric.mdifferentiableAt_apply (by simp)) (hC_diff v') (hC_diff w') u]
  have hpar (a : EuclideanSpace ℝ (Fin 2)) :
      CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (C a) x u = 0 := by
    have h0u := congr($(leviCivitaConnection_const_model_space a x) u)
    rwa [zero_apply] at h0u
  rw [hpar v', hpar w']; simp only [map_zero, zero_apply, sub_zero]
  have hfun : (fun y ↦ expHessianMetric y (C v' y) (C w' y)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) * (v' 0 * w' 0)) +
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 1) * (v' 1 * w' 1) := by
    funext y
    simp only [Pi.add_apply, expHessianMetric_apply, C, ContinuousLinearEquiv.apply_symm_apply]
    ring
  rw [hfun, mvfderiv_eq_fderiv]
  have hd (i : Fin 2) (c : ℝ) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y i) * c)
        ((c * Real.exp (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    have hmul := (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (x i))
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul_const c
    rwa [smul_smul] at hmul
  rw [((hd 0 (v' 0 * w' 0)).add (hd 1 (v' 1 * w' 1))).fderiv]
  change (((v' 0 * w' 0 * Real.exp (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (v' 1 * w' 1 * Real.exp (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u') = _
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  change v' 0 * w' 0 * Real.exp (x 0) * u' 0 + v' 1 * w' 1 * Real.exp (x 1) * u' 1 =
    Real.exp (x 0) * u' 0 * v' 0 * w' 0 + Real.exp (x 1) * u' 1 * v' 1 * w' 1
  ring

/-- The flat directional connection on `EuclideanSpace ℝ (Fin 2)` is statistical for
`expHessianMetric`. -/
theorem isStatisticalConnection_expHessianMetric_flat :
    expHessianMetric.IsStatisticalConnection
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) := by
  refine (expHessianMetric.isStatisticalConnection_iff _).mpr
    ⟨(CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion,
      (expHessianMetric.isCodazziPair_def _).mpr fun x u v w ↦ ?_⟩
  rw [cubicForm_expHessianMetric_flat_apply, cubicForm_expHessianMetric_flat_apply]; ring

/-- The `expHessianMetric`-conjugate of the flat directional connection is statistical for
`expHessianMetric`. -/
theorem isStatisticalConnection_expHessianMetric_conjugate_flat :
    expHessianMetric.IsStatisticalConnection
      (expHessianMetric.conjugateConnection
        (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)))) :=
  (expHessianMetric.isStatisticalConnection_conjugateConnection_iff _).mpr
    isStatisticalConnection_expHessianMetric_flat

/-- The cubic form of `(expHessianMetric, flat)` is nonvanishing at every point `x : ℝ²`. -/
theorem cubicForm_expHessianMetric_flat_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    expHessianMetric.cubicForm
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) x ≠ 0 := by
  intro h0
  let e₀ : TangentSpace (𝓡 2) x := (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single 0 1)
  have hev := congr($h0 e₀ e₀ e₀)
  rw [cubicForm_expHessianMetric_flat_apply] at hev
  simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
    zero_apply] at hev
  exact (Real.exp_pos (x 0)).ne' hev

/-- The Pick invariant `J_{g_ψ}(∇^{flat})(x)` on `EuclideanSpace ℝ (Fin 2)` with respect to
`expHessianRiemannianMetric` is strictly positive at every point `x : ℝ²`. -/
theorem pickInvariant_expHessianMetric_flat_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < expHessianRiemannianMetric.pickInvariant
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) x := by
  let flat := CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  have hCne : expHessianMetric.cubicForm flat x ≠ 0 := cubicForm_expHessianMetric_flat_ne_zero x
  rw [Bundle.ContMDiffRiemannianMetric.pickInvariant]
  let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y) :=
    ⟨expHessianRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y) :=
    Bundle.instIsContMDiffRiemannianBundle expHessianRiemannianMetric
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [flat.pickInvariant_of_two_le_finrank (by omega) x, hdim]
  have hg : ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) =
      expHessianMetric := by
    ext y u v
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      expHessianRiemannianMetric.inner_riemannianBundle, expHessianMetric,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  have hne : flat.cubicNormSq x ≠ 0 := fun h0 ↦
    hCne (hg ▸ (flat.cubicNormSq_eq_zero_iff_cubicForm_apply_eq_zero x).mp h0)
  have hcoeff : (0 : ℝ) < (4 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1))⁻¹ := by norm_num
  exact mul_pos hcoeff (lt_of_le_of_ne (flat.cubicNormSq_nonneg x) hne.symm)

/-- On `EuclideanSpace ℝ (Fin 2)`, the flat directional connection and its `expHessianMetric`
conjugate connection are distinct. -/
theorem flat_ne_conjugateConnection_expHessianMetric :
    CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ≠
      expHessianMetric.conjugateConnection
        (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) := by
  let flat := CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  intro heq
  have hconj := expHessianMetric.areConjugateConnections_conjugateConnection flat
  rw [← heq] at hconj
  have hderiv := ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp
    ((expHessianMetric.areConjugateConnections_self_iff_isMetricCompatible flat).mp hconj) 0
  refine cubicForm_expHessianMetric_flat_ne_zero 0 ?_
  ext u v w; rw [ContMDiffNondegenerateMetric.cubicForm_apply, hderiv]; rfl

/-- The curvature tensor of the flat directional connection on `EuclideanSpace ℝ (Fin 2)` vanishes
identically. -/
theorem curvatureTensor_expHessianMetric_flat_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).curvatureTensor x =
      0 :=
  curvatureTensor_leviCivitaConnection_model_space x

/-- The curvature tensor of the `expHessianMetric`-conjugate connection of the flat directional
connection on `EuclideanSpace ℝ (Fin 2)` vanishes identically (dually flat Hessian structure). -/
@[simp]
theorem curvatureTensor_conjugateConnection_expHessianMetric_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) :
    (expHessianMetric.conjugateConnection
      (CovariantDerivative.leviCivitaConnection (𝓡 2)
        (EuclideanSpace ℝ (Fin 2)))).curvatureTensor x = 0 :=
  ((expHessianMetric.areConjugateConnections_conjugateConnection
    (CovariantDerivative.leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)))).forall_curvatureTensor_eq_zero_iff.mp
    curvatureTensor_leviCivitaConnection_model_space) x

/-- The curvature operator of the `expHessianMetric`-conjugate connection of the flat directional
connection vanishes on all smooth vector fields on `EuclideanSpace ℝ (Fin 2)`. -/
theorem curvatureOperator_conjugateConnection_expHessianMetric_eq_zero
    {X Y W : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hW : CMDiff ∞ (T% W)) :
    (expHessianMetric.conjugateConnection
      (CovariantDerivative.leviCivitaConnection (𝓡 2)
        (EuclideanSpace ℝ (Fin 2)))).curvatureOperator X Y W = 0 := by
  funext x
  rw [← (expHessianMetric.conjugateConnection
    (CovariantDerivative.leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)))).curvatureTensor_apply x hX hY hW,
    curvatureTensor_conjugateConnection_expHessianMetric_eq_zero]; rfl

/-- Symmetric bilinear `1`-form `A(y)(u) = (u_0 y_1 + u_1 y_0) e_0` on `ℝ²`. -/
def symPerturbation (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun y u ↦ (tangentSpaceCastModel (𝓡 2) x).symm
      ((tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x y 1 +
        tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x y 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    (fun _ _ _ ↦ by rw [← map_add, ← add_smul]; congr 2; simp only [map_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul, smul_smul]; congr 2; simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by rw [← map_add, ← add_smul]; congr 2; simp only [map_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul, smul_smul]; congr 2; simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)

/-- Definitional equality for `symPerturbation`. -/
theorem symPerturbation_def (x : EuclideanSpace ℝ (Fin 2)) (y u : TangentSpace (𝓡 2) x) :
    symPerturbation x y u =
      (tangentSpaceCastModel (𝓡 2) x).symm
        ((tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x y 1 +
          tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x y 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [symPerturbation, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]

/-- Coordinate evaluation of `symPerturbation x y u` under `tangentSpaceCastModel`. -/
@[simp, grind =]
theorem symPerturbation_apply (x : EuclideanSpace ℝ (Fin 2)) (y u : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 2) x (symPerturbation x y u) =
      (tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x y 1 +
        tangentSpaceCastModel (𝓡 2) x u 1 * tangentSpaceCastModel (𝓡 2) x y 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [symPerturbation_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Perturbed connection `∇^{flat} + symPerturbation` on Euclidean `ℝ²`. -/
def symPerturbationConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
    symPerturbation

/-- Definitional equality for `symPerturbationConnection`. -/
theorem symPerturbationConnection_def :
    symPerturbationConnection =
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
        symPerturbation := by
  rw [symPerturbationConnection]

/-- Pointwise evaluation of `symPerturbationConnection` on a vector field `Z` at `x` along `v`.
-/
@[simp, grind =]
theorem symPerturbationConnection_apply
    (Z : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    symPerturbationConnection Z x v =
      CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Z x v +
        symPerturbation x (Z x) v := by
  rw [symPerturbationConnection_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- The perturbed connection `symPerturbationConnection` on Euclidean `ℝ²` is torsion-free. -/
theorem isTorsionFree_symPerturbationConnection :
    symPerturbationConnection.IsTorsionFree := by
  rw [symPerturbationConnection_def]
  have ht : (CovariantDerivative.leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion
  refine CovariantDerivative.isTorsionFree_addOneForm ht fun x y u ↦ ?_
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  rw [symPerturbation_apply, symPerturbation_apply]; congr 1; ring

/-- On Euclidean `ℝ²` equipped with its standard Riemannian metric, the torsion-free connection
`symPerturbationConnection` fails the Codazzi condition. -/
theorem not_isCodazziPair_symPerturbationConnection :
    ¬ (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
        (EuclideanSpace ℝ (Fin 2))).IsCodazziPair symPerturbationConnection := by
  intro hcod
  let gE := ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  let flat := CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))
  let e₀ : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (tangentSpaceCastModel (𝓡 2) 0).symm (EuclideanSpace.single 0 1)
  let e₁ : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (tangentSpaceCastModel (𝓡 2) 0).symm (EuclideanSpace.single 1 1)
  have hflat0 : flat.derivBilinearTensor gE 0 = 0 :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (𝓡 2) (EuclideanSpace ℝ (Fin 2))).derivBilinearTensor_eq_zero 0
  have heval (u v w : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) :
      gE.cubicForm symPerturbationConnection 0 u v w =
        -inner ℝ (symPerturbation 0 v u) w - inner ℝ v (symPerturbation 0 w u) := by
    have hb : ∀ ⦃σ τ : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) y⦄,
        MDiffAt (T% σ) 0 → MDiffAt (T% τ) 0 → MDiffAt (fun z ↦ gE z (σ z) (τ z)) 0 :=
      fun _ _ ↦ gE.mdifferentiableAt_apply (by simp)
    rw [ContMDiffNondegenerateMetric.cubicForm_apply, symPerturbationConnection_def,
      (flat.addOneForm symPerturbation).derivBilinearTensor_apply_eq_extend hb]
    have h0 := congr($hflat0 v w u)
    rw [flat.derivBilinearTensor_apply_eq_extend hb] at h0
    change mvfderiv (𝓡 2) (fun z ↦ gE z (extend (EuclideanSpace ℝ (Fin 2)) v z)
      (extend (EuclideanSpace ℝ (Fin 2)) w z)) 0 u -
      gE 0 (flat (extend (EuclideanSpace ℝ (Fin 2)) v) 0 u) w -
      gE 0 v (flat (extend (EuclideanSpace ℝ (Fin 2)) w) 0 u) = 0 at h0
    simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self, map_add,
      gE, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] at h0 ⊢
    linarith
  have heq := hcod.cubicForm_swap_first_second 0 e₀ e₁ e₀
  rw [heval e₀ e₁ e₀, heval e₁ e₀ e₀] at heq
  have hinner (a b : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) :
      inner ℝ a b = inner ℝ (tangentSpaceCastModel (𝓡 2) 0 a) (tangentSpaceCastModel (𝓡 2) 0 b) :=
    rfl
  rw [hinner, hinner, hinner, hinner] at heq
  simp only [symPerturbation_apply, e₀, e₁, ContinuousLinearEquiv.apply_symm_apply] at heq
  have s00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
  have s01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [EuclideanSpace.single]
  have s10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [EuclideanSpace.single]
  have s11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp [EuclideanSpace.single]
  rw [s00, s01, s10, s11] at heq
  simp only [mul_one, mul_zero, add_zero, zero_add, one_smul, zero_smul, inner_zero_right,
    sub_zero] at heq
  have hone : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    simp
  linarith [heq, hone]

/-- Consequently, `symPerturbationConnection` is torsion-free but not statistical for Euclidean
`ℝ²`. -/
theorem not_isStatisticalConnection_symPerturbationConnection :
    ¬ (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
        (EuclideanSpace ℝ (Fin 2))).IsStatisticalConnection symPerturbationConnection :=
  fun h ↦ not_isCodazziPair_symPerturbationConnection h.isCodazziPair

end HessianModel

end TauCeti.Manifold
