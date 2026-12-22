module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Indefinite Contracted Second Bianchi Identity and Schur's Lemma

Domain-agnostic pseudo-Riemannian infrastructure extending
`PaperLib.Geometry.PseudoRiemannian.Curvature` without `[RiemannianBundle]`:

- Algebraic symmetries of the covariant curvature derivative `∇R` and `∇Ric` for smooth
  metric-compatible connections on `TauCeti.Manifold.ContMDiffNondegenerateMetric`.
- Differentiating metric traces along smooth metric-compatible connections, yielding smoothness and
  derivatives of scalar curvature and divergence formulas for `f • g`.
- The indefinite twice-contracted second Bianchi identity `2 div_g(Ric) = d(Scal)`.
- Pointwise and global pseudo-Einstein / Ricci-proportional predicates (`IsPseudoEinsteinAt`,
  `IsRicciProportional`, `IsPseudoEinstein`) and indefinite **Schur's lemma** (`dim ≥ 3`).
- Non-vacuity and separation witnesses on `TauCeti.Manifold.minkowskiMetric3`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `apply_derivCurvatureTensor_last_eq_neg`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.apply_derivCurvatureTensor_eq`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `apply_derivCurvatureTensor_pair_comm`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.derivRicciTensor_symm_comm`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `mvfderiv_metricTrace_eq_sum_dualBasis`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.mdifferentiableAt_scalarCurvature`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `mvfderiv_scalarCurvature_eq_sum_dualBasis`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.derivBilinearTensor_smul_metric`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.divBilin_metric_eq_zero`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.divBilin_smul_metric`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.two_mul_divBilin_ricciTensor`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `divBilin_ricciTensor_eq_half_mvfderiv_scalarCurvature`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoEinsteinAt`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsRicciProportional`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoEinstein`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_eq_of_isPseudoEinsteinAt`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.mvfderiv_einsteinFactor_eq_zero`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `isConstant_of_isRicciProportional`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `derivRicciTensor_eq_zero_of_isRicciProportional`
- `TauCeti.Manifold.minkowskiMetric3_divBilin_ricciTensor_witness`

## References

* Uday Chand De, Krishnendu De, *Pseudo generalized Ricci-recurrent spacetimes with certain
  applications to modified gravity*, arXiv:2406.16113 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section SymmetriesAndTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Last-pair skew-symmetry of `∇R` for any smooth connection compatible with a nondegenerate
metric `g`. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_last_eq_neg
    (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (d u v w z : TangentSpace I x) :
    g x (cov.derivCurvatureTensor covT x d u v w) z =
      -g x w (cov.derivCurvatureTensor covT x d u v z) := by
  obtain ⟨D, -, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hfun : (fun y ↦ g y (cov.curvatureOperator U V W y) (Z y)) =
      fun y ↦ -g y (W y) (cov.curvatureOperator U V Z y) := by
    funext y
    rw [← cov.curvatureTensor_apply y hU hV hW, ← cov.curvatureTensor_apply y hU hV hZ]
    exact hcov.apply_curvatureTensor_eq_neg y (U y) (V y) (W y) (Z y)
  have hd := congrArg (fun f ↦ mvfderiv I f x (D x)) hfun
  have hW' := hW.mdifferentiableAt (x := x) (by simp)
  have hZ' := hZ.mdifferentiableAt (x := x) (by simp)
  have hRW := (cov.contMDiff_curvatureOperator hU hV hW).mdifferentiableAt (x := x) (by simp)
  have hRZ := (cov.contMDiff_curvatureOperator hU hV hZ).mdifferentiableAt (x := x) (by simp)
  rw [hcov.mvfderiv_eq hRW hZ' (D x), mvfderiv_fun_neg, neg_apply,
    hcov.mvfderiv_eq hW' hRZ (D x)] at hd
  rw [← cov.curvatureTensor_apply x hU hV hW, ← cov.curvatureTensor_apply x hU hV hZ] at hd
  rw [cov.derivCurvatureTensor_apply covT x (D x) hU hV hW,
    cov.derivCurvatureTensor_apply covT x (D x) hU hV hZ]
  simp only [map_sub, sub_apply, hcov.apply_curvatureTensor_eq_neg, g.apply_comm x (W x)] at hd ⊢
  linarith

/-- Lowering `(∇_d R)(Y, Z) σ` via `g` expresses it as the directional derivative of
`g(R(Y, Z) σ, τ)` minus the four connection correction terms. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_eq
    (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (d : TangentSpace I x) {Y Z σ τ : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    g x (cov.derivCurvatureTensor covT x d (Y x) (Z x) (σ x)) (τ x) =
      mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (τ y)) x d -
        g x (cov.curvatureTensor x (covT Y x d) (Z x) (σ x)) (τ x) -
        g x (cov.curvatureTensor x (Y x) (covT Z x d) (σ x)) (τ x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (cov σ x d)) (τ x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (σ x)) (cov τ x d) := by
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (τ y)) =
      fun y ↦ g y (cov.curvatureOperator Y Z σ y) (τ y) := by
    funext y; rw [cov.curvatureTensor_apply y hY hZ hσ]
  have hd : mvfderiv I (fun y ↦ g y (cov.curvatureOperator Y Z σ y) (τ y)) x d =
      g x (cov (cov.curvatureOperator Y Z σ) x d) (τ x) +
        g x (cov.curvatureOperator Y Z σ x) (cov τ x d) :=
    hcov.mvfderiv_eq ((cov.contMDiff_curvatureOperator hY hZ hσ).mdifferentiableAt (x := x)
      (by simp)) (hτ.mdifferentiableAt (x := x) (by simp)) d
  rw [cov.derivCurvatureTensor_apply covT x d hY hZ hσ, hfun, hd,
    ← cov.curvatureTensor_apply x hY hZ hσ]
  simp only [map_sub, sub_apply]
  ring

/-- Pair-interchange symmetry `(∇_d Rm)(u, v, w, z) = (∇_d Rm)(w, z, u, v)` for a torsion-free
smooth connection compatible with `g`. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_pair_comm
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (d u v w z : TangentSpace I x) :
    g x (cov.derivCurvatureTensor cov x d u v w) z =
      g x (cov.derivCurvatureTensor cov x d w z u) v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hs (y : M) (a b c d' : TangentSpace I y) :
      g y (cov.curvatureTensor y a b c) d' = g y (cov.curvatureTensor y c d' a) b :=
    hcov.apply_curvatureTensor_swap_pairs ht y a b c d'
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (Z y)) =
      fun y ↦ g y (cov.curvatureTensor y (W y) (Z y) (U y)) (V y) :=
    funext fun y ↦ hs y (U y) (V y) (W y) (Z y)
  rw [hcov.apply_derivCurvatureTensor_eq cov x d hU hV hW hZ,
    hcov.apply_derivCurvatureTensor_eq cov x d hW hZ hU hV, hfun,
    hs x (cov U x d), hs x (U x) (cov V x d), hs x (U x) (V x) (cov W x d),
    hs x (U x) (V x) (W x) (cov Z x d)]
  ring

/-- Symmetry of `∇Ric` for a torsion-free smooth connection compatible with `g`. -/
theorem IsMetricCompatible.derivRicciTensor_symm_comm
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
  rw [cov.derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply_comm
    (fun y a b ↦ hcov.ricciTensor_comm ht y a b) u v

end SymmetriesAndTrace

section LocalFrameDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private noncomputable def dualFrameAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (i : Fin (finrank ℝ E)) : Π y : M, TangentSpace I y :=
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  fun y ↦ by
    classical
    exact if _ : y ∈ e.baseSet then
      g.sharp y ((LinearMap.toContinuousLinearMap (b.coord i)).comp (e.continuousLinearMapAt ℝ y))
    else 0

omit [T2Space M] in
private lemma contMDiffAt_dualFrameAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (i : Fin (finrank ℝ E)) :
    CMDiffAt ∞ (T% (dualFrameAt g x b i)) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let e' := trivializationAt ℝ (Trivial M ℝ) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let A : Π y : M, TangentSpace I y →L[ℝ] Trivial M ℝ y :=
    fun y ↦ (LinearMap.toContinuousLinearMap (b.coord i)).comp (e.continuousLinearMapAt ℝ y)
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) y (A y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b
      contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [e', Trivial.eq_trivialization]⟩) (A := A) ?_
    intro j
    let c : ℝ := if i = j then 1 else 0
    have hconst_all : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y c) := fun y ↦ by
      rw [contMDiffAt_section_iff]
      simpa [Trivial.eq_trivialization] using
        (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ c) y)
    have hconst := hconst_all.contMDiffOn (s := e.baseSet)
    refine hconst.congr fun y hy ↦ ?_
    simp only [id_eq]
    rw [Bundle.TotalSpace.mk_inj]
    simp only [A, ContinuousLinearMap.comp_apply,
      TauCeti.Manifold.continuousLinearMapAt_localFrame b hy,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, c]
  have hsharp := g.contMDiffOn_sharp (Φ := A) (le_rfl : (∞ : ℕ∞ω) ≤ ∞) hA
  have hAt := hsharp.contMDiffAt (e.open_baseSet.mem_nhds hx)
  refine hAt.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  dsimp only [dualFrameAt]
  rw [dite_eq_left_of_eq_true (eq_true hy)]

omit [T2Space M] in
private lemma mdifferentiableAt_dualFrameAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (i : Fin (finrank ℝ E)) :
    MDiffAt (T% (dualFrameAt g x b i)) x :=
  (contMDiffAt_dualFrameAt g x b i).mdifferentiableAt (by simp)

omit [T2Space M] in
private lemma apply_dualFrameAt_localFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet)
    (i j : Fin (finrank ℝ E)) :
    g y (dualFrameAt g x b i y)
        ((trivializationAt E (TangentSpace I : M → Type _) x).localFrame b j y) =
      if i = j then 1 else 0 := by
  dsimp only [dualFrameAt]
  rw [dite_eq_left_of_eq_true (eq_true hy), g.apply_sharp_apply]
  change (b.coord i)
      ((trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearMapAt ℝ y
        ((trivializationAt E (TangentSpace I : M → Type _) x).localFrame b j y)) =
    if i = j then 1 else 0
  rw [TauCeti.Manifold.continuousLinearMapAt_localFrame b hy, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply]

/-- **Differentiability of scalar curvature**: for any smooth nondegenerate metric `g` and any
smooth connection `cov`, `g.scalarCurvature cov` is `MDifferentiableAt` everywhere (no
`[RiemannianBundle]` required). -/
theorem mdifferentiableAt_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    MDiffAt (g.scalarCurvature cov) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let D := fun i ↦ dualFrameAt g x b i
  let F := fun i ↦ e.localFrame b i
  have hev : g.scalarCurvature cov =ᶠ[𝓝 x] fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [g.scalarCurvature_def]
    have hsum := LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (cov.ricciTensor y) (e.basisAt b hy) (fun i ↦ D i y) fun i j ↦ by
      rw [← e.localFrame_apply_of_mem_baseSet b hy, ContinuousLinearMap.toBilinForm_apply,
        g.apply_comm y]
      simpa only [eq_comm] using apply_dualFrameAt_localFrame g x b hy j i
    simpa only [← e.localFrame_apply_of_mem_baseSet b hy] using hsum
  have hsum : MDiffAt (fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y)) x := by
    have hfun : (fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y)) =
        ∑ i, fun y ↦ cov.ricciTensor y (F i y) (D i y) := by
      ext y; simp
    have hH : HasMFDerivAt I 𝓘(ℝ) (∑ i, fun y ↦ cov.ricciTensor y (F i y) (D i y)) x
        (∑ i, mvfderiv I (fun y ↦ cov.ricciTensor y (F i y) (D i y)) x) :=
      HasMFDerivAt.sum fun i _ ↦
        (cov.mdifferentiableAt_ricciTensor_apply
          ((contMDiffAt_localFrame_of_mem (n := ∞) e b i hx).mdifferentiableAt (x := x) (by simp))
          (mdifferentiableAt_dualFrameAt g x b i)).hasMFDerivAt
    rw [hfun]
    exact hH.mdifferentiableAt
  exact hsum.congr_of_eventuallyEq hev

end LocalFrameDual

section TraceDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- **Differentiation of a metric trace**: for any smooth metric-compatible connection `cov`, any
differentiable bilinear form field `B`, and any basis `b` of `T_x M` with `g x`-dual basis `d`,
`d(tr_g B)_x(v) = ∑ i, (∇_v B)_x(d i, b i)`. -/
theorem IsMetricCompatible.mvfderiv_metricTrace_eq_sum_dualBasis
    (hcov : g.IsMetricCompatible cov)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ y ⦃σ τ : Π z : M, TangentSpace I z⦄,
      MDiffAt (T% σ) y → MDiffAt (T% τ) y → MDiffAt (fun z ↦ B z (σ z) (τ z)) y)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x v =
      ∑ i, cov.derivBilinearTensor B x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) v := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b₀ := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let D := fun i ↦ dualFrameAt g x b₀ i
  let F := fun i ↦ e.localFrame b₀ i
  have hD (i) : MDiffAt (T% (D i)) x := mdifferentiableAt_dualFrameAt g x b₀ i
  have hF (i) : MDiffAt (T% (F i)) x :=
    (contMDiffAt_localFrame_of_mem (n := ∞) e b₀ i hx).mdifferentiableAt (x := x) (by simp)
  have hev : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, B y (F i y) (D i y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hsum := LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (B y).toBilinForm (e.basisAt b₀ hy) (fun i ↦ D i y) fun i j ↦ by
      rw [← e.localFrame_apply_of_mem_baseSet b₀ hy, ContinuousLinearMap.toBilinForm_apply,
        g.apply_comm y]
      simpa only [eq_comm] using apply_dualFrameAt_localFrame g x b₀ hy j i
    simpa only [← e.localFrame_apply_of_mem_baseSet b₀ hy,
      ContinuousLinearMap.toBilinForm_apply] using hsum
  have hderiv :
      mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm)
        x v = ∑ i, mvfderiv I (fun y ↦ B y (F i y) (D i y)) x v := by
    rw [hev.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun i _ ↦ hB x (hF i) (hD i)]
    exact _root_.sum_apply ..
  have hBterm (i) : mvfderiv I (fun y ↦ B y (F i y) (D i y)) x v =
      cov.derivBilinearTensor B x (F i x) (D i x) v +
        B x (cov (F i) x v) (D i x) + B x (F i x) (cov (D i) x v) := by
    have hdb := cov.derivBilinearTensor_apply (hB x) (hF i) (hD i) v
    linarith
  have hF_basis : ⇑(e.basisAt b₀ hx) = fun i ↦ F i x :=
    funext fun i ↦ (e.localFrame_apply_of_mem_baseSet b₀ hx).symm
  have hF_at (k) : (e.basisAt b₀ hx) k = F k x :=
    (e.localFrame_apply_of_mem_baseSet b₀ hx).symm
  let Fb : Module.Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := e.basisAt b₀ hx
  have hdual_eq (i) : D i x = (g x).toBilinForm.dualBasis (g.nondegenerate x) Fb i := by
    have hdb := (g x).toBilinForm.dualBasis_eq_iff (g.nondegenerate x) Fb (fun k ↦ D k x)
    have hcond : ∀ j k, (g x).toBilinForm (D j x) (Fb k) = if k = j then 1 else 0 := by
      intro j k
      rw [ContinuousLinearMap.toBilinForm_apply, hF_at k]
      simpa only [eq_comm] using apply_dualFrameAt_localFrame g x b₀ hx j k
    exact (congrFun (hdb.mpr hcond) i).symm
  have hg_const (i j) : mvfderiv I (fun y ↦ g y (D i y) (F j y)) x v = 0 := by
    have hevg : (fun y ↦ g y (D i y) (F j y)) =ᶠ[𝓝 x] fun _ ↦ (if i = j then 1 else 0) := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact apply_dualFrameAt_localFrame g x b₀ hy i j
    rw [hevg.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hcompat (i j) : g x (cov (D i) x v) (F j x) + g x (D i x) (cov (F j) x v) = 0 := by
    have h1 := hcov.mvfderiv_eq (hD i) (hF j) v
    rw [hg_const i j] at h1
    exact h1.symm
  let M : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ := fun i j ↦ g x (D i x) (cov (F j) x v)
  have hcovF (i) : cov (F i) x v = ∑ j, M j i • F j x := by
    have hs := LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) Fb (cov (F i) x v)
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hdual_eq, hF_at j]
    rfl
  have hcovD (i) : cov (D i) x v = ∑ j, (-M i j) • D j x := by
    have hs := LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) Fb (cov (D i) x v)
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hdual_eq, hF_at j]
    have hc : g x (cov (D i) x v) (F j x) = -M i j := by
      have := hcompat i j
      dsimp only [M]; linarith
    rw [ContinuousLinearMap.toBilinForm_apply, hc]
  have hcancel : ∑ i, (B x (cov (F i) x v) (D i x) + B x (F i x) (cov (D i) x v)) = 0 := by
    have h1 : ∑ i, B x (cov (F i) x v) (D i x) =
        ∑ i, ∑ j, M i j * B x (F i x) (D j x) := by
      have h1' : ∑ i, B x (cov (F i) x v) (D i x) =
          ∑ i, ∑ j, M j i * B x (F j x) (D i x) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcovF i, map_sum, sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul]
      rw [h1', Finset.sum_comm]
    have h2 : ∑ i, B x (F i x) (cov (D i) x v) =
        -∑ i, ∑ j, M i j * B x (F i x) (D j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcovD i, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, smul_eq_mul, neg_mul]
    rw [Finset.sum_add_distrib, h1, h2, add_neg_cancel]
  have hderiv' :
      mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm)
        x v = ∑ i, cov.derivBilinearTensor B x (F i x) (D i x) v := by
    rw [hderiv]
    simp_rw [hBterm]
    rw [Finset.sum_add_distrib, show ∑ i, (cov.derivBilinearTensor B x (F i x) (D i x) v +
        B x (cov (F i) x v) (D i x)) = (∑ i, cov.derivBilinearTensor B x (F i x) (D i x) v) +
        ∑ i, B x (cov (F i) x v) (D i x) from Finset.sum_add_distrib, add_assoc]
    rw [← Finset.sum_add_distrib, hcancel, add_zero]
  rw [hderiv']
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b' ↦ cov.derivBilinearTensor B x a b' v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change ∑ i, T (F i x) (D i x) =
      ∑ i, T ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i)
  have h1 : ∑ i, T (F i x) (D i x) = (g x).toBilinForm.metricTrace (g.nondegenerate x) T := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) T Fb]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdual_eq i, hF_at i]
  have h2 : ∑ i, T ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) T :=
    (LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) T b).symm
  exact h1.trans h2.symm

/-- Basis expansion for the directional derivative of scalar curvature along a metric-compatible
connection: `d(Scal)_x(v) = ∑ i, (∇_v Ric)_x(d i, b i)`. -/
theorem IsMetricCompatible.mvfderiv_scalarCurvature_eq_sum_dualBasis
    (hcov : g.IsMetricCompatible cov) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature cov) x v =
      ∑ i, cov.derivRicciTensor x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) v := by
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap
  have hB : ∀ y ⦃σ τ : Π z : M, TangentSpace I z⦄,
      MDiffAt (T% σ) y → MDiffAt (T% τ) y → MDiffAt (fun z ↦ B z (σ z) (τ z)) y :=
    fun y σ τ hσ hτ ↦ by
      simpa only [B, LinearMap.toContinuousBilinearMap_apply] using
        cov.mdifferentiableAt_ricciTensor_apply hσ hτ
  have htr :
      (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) =
        g.scalarCurvature cov := by
    funext y
    rw [g.scalarCurvature_def]
    congr 1
  have hres := hcov.mvfderiv_metricTrace_eq_sum_dualBasis hB x b v
  rw [htr] at hres
  dsimp only [B] at hres
  simpa only [← cov.derivRicciTensor_def] using hres

end TraceDifferentiation

section CovariantBianchiAndEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- Covariant derivative of a scalar multiple `f • g` of a nondegenerate metric `g` along a
metric-compatible connection: `(∇_v (f • g))(u, w) = (df_x v) * g_x(u, w)`. -/
theorem derivBilinearTensor_smul_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (u w v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ f y • g y) x u w v = mvfderiv I f x v * g x u w := by
  have hB : ∀ ⦃σ τ : Π z : M, TangentSpace I z⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun z ↦ (f z • g z) (σ z) (τ z)) x :=
    fun σ τ hσ hτ ↦ by
      have heq : (fun z ↦ (f z • g z) (σ z) (τ z)) = fun z ↦ f z * g z (σ z) (τ z) := by
        funext z; simp
      rw [heq]; exact hf.mul (g.mdifferentiableAt_apply (by simp) hσ hτ)
  rw [cov.derivBilinearTensor_apply_eq_extend hB]
  have hpair : (fun y ↦ (f y • g y) (extend E u y) (extend E w y)) =
      fun y ↦ f y * g y (extend E u y) (extend E w y) := funext fun y ↦ by simp
  rw [hpair, mvfderiv_fun_mul hf (g.mdifferentiableAt_apply (by simp)
      (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))]
  simp only [add_apply, smul_apply, smul_eq_mul, extend_apply_self]
  rw [hcov.mvfderiv_eq (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w) v,
    extend_apply_self, extend_apply_self]
  ring

omit [T2Space M] in
/-- The metric divergence of `g` along a metric-compatible connection vanishes identically. -/
theorem divBilin_metric_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) (x : M) :
    g.divBilin cov g x = 0 := by
  ext z
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis cov g x b z, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.1 hcov x]
  simp

omit [T2Space M] in
/-- The metric divergence of `f • g` equals the differential `df` whenever `f` is differentiable
at `x` and `cov` is compatible with `g`. -/
theorem divBilin_smul_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ f y • g y) x v = mvfderiv I f x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [g.divBilin_eq_sum_dualBasis cov (fun y ↦ f y • g y) x b v]
  simp_rw [g.derivBilinearTensor_smul_metric hcov hf]
  have hsum : (∑ i, mvfderiv I f x (d i) * g x (b i) v) =
      mvfderiv I f x (∑ i, (g x).toBilinForm v (b i) • d i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, g.apply_comm x v (b i),
      mul_comm]
  rw [hsum, LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) b v]

/-- **Twice-contracted second Bianchi identity** (indefinite, no `[RiemannianBundle]`): for a
torsion-free smooth connection `cov` compatible with a nondegenerate metric `g`,
`2 (div_g Ric)_x(v) = d(Scal)_x(v)`. -/
theorem IsMetricCompatible.two_mul_divBilin_ricciTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    2 * g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature cov) x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdd : (g x).toBilinForm.dualBasis (g.nondegenerate x) d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  have hdiv_symm : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      ∑ i, cov.derivRicciTensor x (d i) v (b i) := by
    rw [g.divBilin_eq_sum_dualBasis cov _ x b v]
    simp only [← cov.derivRicciTensor_def]
    let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun a c ↦ cov.derivRicciTensor x a v c)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hT := LinearMap.sum_apply_dualBasis_eq T (g.nondegenerate x) b d
    change ∑ i, T (b i) (d i) = ∑ i, T (d i) (b i)
    simpa only [hdd] using hT
  have hscal_symm : mvfderiv I (g.scalarCurvature cov) x v =
      ∑ j, cov.derivRicciTensor x (b j) (d j) v := by
    have hs := hcov.mvfderiv_scalarCurvature_eq_sum_dualBasis x d v
    simpa only [hdd] using hs
  have htr_eq (p : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) p = ∑ i, g x (p (b i)) (d i) := by
    rw [← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate x) b p]
    exact Finset.sum_congr rfl fun i _ ↦ g.apply_comm x (d i) (p (b i))
  have hbianchi (j) :
      ∑ i, g x (cov.derivCurvatureTensor cov x (b i) v (b j) (d j)) (d i) =
        cov.derivRicciTensor x (b j) (d j) v - cov.derivRicciTensor x v (d j) (b j) := by
    have hsub := cov.trace_derivCurvatureTensor_eq_sub ht x v (b j) (d j)
    rw [htr_eq] at hsub
    simpa only [LinearMap.flip_apply] using hsub
  have hsum_rhs : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) v (b j) (d j)) (d i) =
      mvfderiv I (g.scalarCurvature cov) x v -
        g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    simp_rw [hbianchi, Finset.sum_sub_distrib, ← hscal_symm]
    congr 1
    rw [hdiv_symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun L ↦ L (b j)) (hcov.derivRicciTensor_symm_comm ht x v (d j))
  have hsum_lhs : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) v (b j) (d j)) (d i) =
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    have hpair (i j) :
        g x (cov.derivCurvatureTensor cov x (b i) v (b j) (d j)) (d i) =
          g x (cov.derivCurvatureTensor cov x (b i) (d j) (d i) v) (b j) :=
      hcov.apply_derivCurvatureTensor_pair_comm ht x (b i) v (b j) (d j) (d i)
    simp_rw [hpair]
    rw [Finset.sum_comm, hdiv_symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let S : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun a c ↦ g x (cov.derivCurvatureTensor cov x (b i) a (d i) v) c)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hS : ∑ j, S (d j) (b j) = ∑ j, S (b j) (d j) := by
      have h0 := LinearMap.sum_apply_dualBasis_eq S (g.nondegenerate x) d b
      simpa only [hdd] using h0
    change ∑ j, S (d j) (b j) = cov.derivRicciTensor x (d i) v (b i)
    rw [hS]
    simp only [S, LinearMap.mk₂_apply]
    have htr_i : ∑ j, g x (cov.derivCurvatureTensor cov x (b i) (b j) (d i) v) (d j) =
        LinearMap.trace ℝ (TangentSpace I x)
          (((cov.derivCurvatureTensor cov x (b i)).flip (d i)).flip v) := by
      rw [htr_eq]
      simp only [LinearMap.flip_apply]
    rw [htr_i, ← cov.derivRicciTensor_eq_trace x (d i) v (b i)]
  linarith [hsum_lhs, hsum_rhs]

/-- Equivalent half-factor form of the indefinite twice-contracted second Bianchi identity:
`(div_g Ric)_x(v) = (1 / 2) d(Scal)_x(v)`. -/
theorem IsMetricCompatible.divBilin_ricciTensor_eq_half_mvfderiv_scalarCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      (1 / 2 : ℝ) * mvfderiv I (g.scalarCurvature cov) x v := by
  linarith [hcov.two_mul_divBilin_ricciTensor ht x v]

/-- Pointwise **Einstein / Ricci-proportional condition** at `x : M` with factor `c : ℝ`:
`Ric_x = c * g_x`. -/
def IsPseudoEinsteinAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) (x : M) : Prop :=
  ∀ u v : TangentSpace I x, cov.ricciTensor x u v = c * g x u v

lemma isPseudoEinsteinAt_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) (x : M) :
    g.IsPseudoEinsteinAt cov c x ↔
      ∀ u v : TangentSpace I x, cov.ricciTensor x u v = c * g x u v := Iff.rfl

@[simp, grind =]
lemma isPseudoEinsteinAt_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) (x : M) :
    g.IsPseudoEinsteinAt cov c x ↔
      ∀ u v : TangentSpace I x, cov.ricciTensor x u v = c * g x u v := Iff.rfl

/-- Global pointwise **Ricci-proportionality** with varying factor `f : M → ℝ`:
`∀ x, Ric_x = f(x) * g_x`. -/
def IsRicciProportional
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (f : M → ℝ) : Prop :=
  ∀ x : M, g.IsPseudoEinsteinAt cov (f x) x

lemma isRicciProportional_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (f : M → ℝ) :
    g.IsRicciProportional cov f ↔ ∀ x : M, g.IsPseudoEinsteinAt cov (f x) x := Iff.rfl

@[simp, grind =]
lemma isRicciProportional_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (f : M → ℝ) :
    g.IsRicciProportional cov f ↔ ∀ x : M, g.IsPseudoEinsteinAt cov (f x) x := Iff.rfl

/-- A pseudo-Riemannian metric `g` and connection `cov` are **Einstein** (`IsPseudoEinstein`) if
there is a global constant `c : ℝ` such that `Ric_x = c * g_x` everywhere. -/
def IsPseudoEinstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : Prop :=
  ∃ c : ℝ, g.IsRicciProportional cov (fun _ ↦ c)

lemma isPseudoEinstein_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    g.IsPseudoEinstein cov ↔ ∃ c : ℝ, g.IsRicciProportional cov (fun _ ↦ c) := Iff.rfl

@[simp, grind =]
lemma isPseudoEinstein_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    g.IsPseudoEinstein cov ↔ ∃ c : ℝ, g.IsRicciProportional cov (fun _ ↦ c) := Iff.rfl

/-- At a pointwise Einstein point `Ric_x = c g_x`, the scalar curvature is `c * dim M`. -/
theorem scalarCurvature_eq_of_isPseudoEinsteinAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ} {x : M}
    (h : g.IsPseudoEinsteinAt cov c x) :
    g.scalarCurvature cov x = c * (Module.finrank ℝ E : ℝ) := by
  have hric : cov.ricciTensor x = c • (g x).toBilinForm := by
    ext u v
    exact h u v
  rw [g.scalarCurvature_def, hric, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self]
  rfl

private lemma isRicciProportional_factor_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hdim : 1 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : g.IsRicciProportional cov f) :
    f = fun y ↦ (Module.finrank ℝ E : ℝ)⁻¹ * g.scalarCurvature cov y := by
  funext y
  have hy := g.scalarCurvature_eq_of_isPseudoEinsteinAt (hf y)
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Module.finrank ℝ E ≠ 0)
  rw [hy, mul_comm (f y), ← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]

/-- Local differential step of **indefinite Schur's lemma**: if `Ric = f g` with `dim M ≥ 3`
for a torsion-free metric-compatible connection `cov`, then `df_x = 0` everywhere on `M`. -/
theorem IsMetricCompatible.mvfderiv_einsteinFactor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : 3 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : g.IsRicciProportional cov f) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = 0 := by
  have hf_eq := isRicciProportional_factor_eq (by omega) hf
  have hf_diff : MDiffAt f x := by
    rw [hf_eq]
    exact (mdifferentiableAt_const (c := (Module.finrank ℝ E : ℝ)⁻¹)).mul
      (g.mdifferentiableAt_scalarCurvature cov x)
  have hric_eq : (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) =
      fun y ↦ f y • g y := by
    funext y; ext u w; exact hf y u w
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I f x v := by
    rw [hric_eq, g.divBilin_smul_metric hcov hf_diff v]
  have hscal : mvfderiv I (g.scalarCurvature cov) x v =
      (Module.finrank ℝ E : ℝ) * mvfderiv I f x v := by
    have hsc_eq : g.scalarCurvature cov = (Module.finrank ℝ E : ℝ) • f := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, g.scalarCurvature_eq_of_isPseudoEinsteinAt (hf y),
        mul_comm]
    rw [hsc_eq, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  have hbi := hcov.two_mul_divBilin_ricciTensor ht x v
  rw [hdiv, hscal] at hbi
  have hdim_sub : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hmul : ((Module.finrank ℝ E : ℝ) - 2) * mvfderiv I f x v = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hdim_sub

/-- **Indefinite Schur's lemma**: on a connected smooth manifold of dimension `≥ 3`, any
metric-compatible torsion-free connection satisfying `Ric = f g` has constant factor `f x = f y`.
-/
theorem IsMetricCompatible.schur_lemma
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    [PreconnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : g.IsRicciProportional cov f) (x y : M) :
    f x = f y := by
  have hf_eq := isRicciProportional_factor_eq (by omega) hf
  have hf_diff : MDifferentiable I 𝓘(ℝ) f := fun z ↦ by
    rw [hf_eq]
    exact (mdifferentiableAt_const (c := (Module.finrank ℝ E : ℝ)⁻¹)).mul
      (g.mdifferentiableAt_scalarCurvature cov z)
  have hmf_zero : ∀ z : M, mfderiv I 𝓘(ℝ) f z = 0 := fun z ↦
    TauCeti.mvfderiv_eq_zero_iff.1 <| ContinuousLinearMap.ext fun v ↦
      hcov.mvfderiv_einsteinFactor_eq_zero ht hdim hf z v
  exact hf_diff.apply_eq_of_mfderiv_eq_zero hmf_zero x y

/-- A connected pseudo-Riemannian manifold of dimension `≥ 3` with `Ric = f g` is Einstein
with a global constant factor. -/
theorem IsMetricCompatible.isConstant_of_isRicciProportional
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    [Nonempty M] [PreconnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : g.IsRicciProportional cov f) :
    g.IsPseudoEinstein cov := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨f x₀, fun x u v ↦ ?_⟩
  rw [← hcov.schur_lemma ht hdim hf x x₀]
  exact hf x u v

/-- A pseudo-Riemannian manifold of dimension `≥ 3` with `Ric = f g` has parallel Ricci tensor
(`∇Ric = 0`) everywhere, even without assuming connectedness. -/
theorem IsMetricCompatible.derivRicciTensor_eq_zero_of_isRicciProportional
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : 3 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : g.IsRicciProportional cov f) (x : M) :
    cov.derivRicciTensor x = 0 := by
  have hf_eq := isRicciProportional_factor_eq (by omega) hf
  have hf_diff : MDiffAt f x := by
    rw [hf_eq]
    exact (mdifferentiableAt_const (c := (Module.finrank ℝ E : ℝ)⁻¹)).mul
      (g.mdifferentiableAt_scalarCurvature cov x)
  have hric_eq : (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) =
      fun y ↦ f y • g y := by
    funext y; ext u w; exact hf y u w
  ext u w v
  rw [cov.derivRicciTensor_def, hric_eq, g.derivBilinearTensor_smul_metric hcov hf_diff u w v,
    hcov.mvfderiv_einsteinFactor_eq_zero ht hdim hf x v, zero_mul]
  rfl

end CovariantBianchiAndEinstein

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace TauCeti.Manifold

/-- Non-vacuity and separation witness on Minkowski 3-space:
for the flat Levi-Civita connection `cov0`, `div_g Ric = 0`, `minkowskiMetric3` is Einstein
(`IsPseudoEinstein`), whereas `div_g (x ↦ x₀ • minkowskiMetric3 x)(e₀) = 1 ≠ 0` (explicitly
demonstrating that non-parallel conformal scalings have nonzero divergence). -/
theorem minkowskiMetric3_divBilin_ricciTensor_witness :
    let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    let x0 : EuclideanSpace ℝ (Fin 3) := 0
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 :=
      EuclideanSpace.basisFun (Fin 3) ℝ 0
    minkowskiMetric3.IsPseudoEinstein cov0 ∧
      minkowskiMetric3.divBilin cov0
        (fun y ↦ (cov0.ricciTensor y).toContinuousBilinearMap) x0 = 0 ∧
      minkowskiMetric3.divBilin cov0 (fun x ↦ x 0 • minkowskiMetric3 x) x0 e0 = 1 := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 :=
    EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hflat : ∀ y, cov0.ricciTensor y = 0 := fun y ↦
    cov0.ricciTensor_eq_zero_of_curvatureTensor_eq_zero y
      (curvatureTensor_leviCivitaConnection_model_space y)
  have hmc : minkowskiMetric3.IsMetricCompatible cov0 := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ v
    have hfY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ : DifferentiableAt ℝ Z x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
    have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
    have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) := by
      funext y; simp only [minkowskiMetric3_apply]; rfl
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, minkowskiMetric3_apply]
    change minkowskiBilin3CLM (Y x) (fderiv ℝ Z x v) +
        minkowskiBilin3CLM (fderiv ℝ Y x v) (Z x) =
      minkowskiBilin3CLM (cov0 Y x v) (Z x) + minkowskiBilin3CLM (Y x) (cov0 Z x v)
    change cov0 Y x v = fderiv ℝ Y x v at hY'
    change cov0 Z x v = fderiv ℝ Z x v at hZ'
    rw [hY', hZ', add_comm]
  refine ⟨⟨0, fun y u v ↦ by rw [hflat y]; simp⟩, ?_, ?_⟩
  · ext v
    have hBdiff : ∀ ⦃σ τ : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y⦄,
        MDiffAt (T% σ) x0 → MDiffAt (T% τ) x0 →
        MDiffAt (fun y ↦ (cov0.ricciTensor y).toContinuousBilinearMap (σ y) (τ y)) x0 :=
      fun σ τ _ _ ↦ by simpa [hflat] using mdifferentiableAt_const (c := (0 : ℝ))
    rw [minkowskiMetric3.divBilin_eq_sum_dualBasis cov0 _ x0
      (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0)) v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [cov0.derivBilinearTensor_apply_eq_extend hBdiff]
    have hzero_fun : (fun y ↦ (cov0.ricciTensor y).toContinuousBilinearMap
        (extend (EuclideanSpace ℝ (Fin 3))
          (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) i) y)
        (extend (EuclideanSpace ℝ (Fin 3)) v y)) = fun _ ↦ (0 : ℝ) := by
      funext y; simp [hflat y]
    rw [hzero_fun, mvfderiv_const]
    simp [hflat x0]
  · let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hp : MDiffAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x0 :=
      ((proj0.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    rw [minkowskiMetric3.divBilin_smul_metric hmc hp e0, mvfderiv_eq_fderiv]
    change fderiv ℝ proj0 x0 e0 = 1
    rw [proj0.fderiv]
    simp [proj0, e0]

end TauCeti.Manifold
