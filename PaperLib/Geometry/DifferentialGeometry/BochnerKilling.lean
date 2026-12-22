module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian

/-!
# Closed Homothetic Rigidity and Bochner's Vanishing Theorem for Killing Fields

Building on `PaperLib.Geometry.DifferentialGeometry.ConformalKilling` and
`TauCeti.Manifold.IsKillingField`, this module establishes global integral rigidity theorems for
infinitesimal conformal and isometric symmetries on compact boundaryless Riemannian manifolds:

1. **Closed homothetic rigidity**: on a nonempty compact smooth boundaryless Riemannian manifold of
   dimension $n \ge 1$, every homothetic vector field has homothety constant $c = 0$, and on any
   closed Riemannian manifold a vector field is homothetic if and only if it is Killing.
2. **Pointwise Bochner identity for Killing vector fields**:
   $\frac{1}{2}\Delta(\|X\|^2)(x) = \|\nabla X(x)\|_{\mathrm{HS}}^2 - \mathrm{Ric}_x(X(x), X(x))$.
3. **Bochner's vanishing theorem (1946)**: on a compact smooth boundaryless Riemannian manifold, any
   Killing vector field satisfying $\mathrm{Ric}(X, X) \le 0$ is parallel ($\nabla X = 0$) with
   $\mathrm{Ric}(X, X) = 0$, and vanishes identically whenever $\mathrm{Ric}$ is strictly negative
   definite on nonzero tangent vectors.

## Main declarations

- `TauCeti.Manifold.IsHomotheticFieldWith.eq_zero_of_compactSpace`,
  `TauCeti.Manifold.IsHomotheticFieldWith.isKillingField_of_compactSpace`,
  `TauCeti.Manifold.IsHomotheticField.isKillingField_of_compactSpace`,
  `TauCeti.Manifold.isHomotheticField_iff_isKillingField_of_compactSpace`: closed homothetic
  rigidity.
- `TauCeti.Manifold.IsKillingField.half_mul_laplaceBeltrami_norm_sq`: pointwise Bochner identity for
  Killing vector fields.
- `TauCeti.Manifold.IsKillingField.leviCivitaConnection_eq_zero_and_ricci_eq_zero`,
  `TauCeti.Manifold.IsKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos`,
  `TauCeti.Manifold.IsKillingField.ricciTensor_eq_zero_of_ricciTensor_nonpos`,
  `TauCeti.Manifold.IsKillingField.eq_zero_of_ricciTensor_neg`: Bochner's 1946 vanishing theorem.

## Source correspondence

-
  `TauCeti.Manifold.isHomotheticField_iff_isKillingField_of_compactSpace`,
  `TauCeti.Manifold.IsKillingField.half_mul_laplaceBeltrami_norm_sq`,
  `TauCeti.Manifold.IsKillingField.eq_zero_of_ricciTensor_neg`
-
  `TauCeti.Manifold.IsHomotheticFieldWith.eq_zero_of_compactSpace`,
  `TauCeti.Manifold.IsHomotheticFieldWith.isKillingField_of_compactSpace`,
  `TauCeti.Manifold.IsHomotheticField.isKillingField_of_compactSpace`,
  `TauCeti.Manifold.isHomotheticField_iff_isKillingField_of_compactSpace`,
  `TauCeti.Manifold.IsKillingField.half_mul_laplaceBeltrami_norm_sq`,
  `TauCeti.Manifold.IsKillingField.leviCivitaConnection_eq_zero_and_ricci_eq_zero`,
  `TauCeti.Manifold.IsKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos`,
  `TauCeti.Manifold.IsKillingField.ricciTensor_eq_zero_of_ricciTensor_nonpos`,
  `TauCeti.Manifold.IsKillingField.eq_zero_of_ricciTensor_neg`
-/

public section

open Bundle CovariantDerivative MeasureTheory Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 3. Global rigidity and Bochner's vanishing theorem on closed manifolds -/
section ClosedHomotheticRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {c : ℝ} {X : Π x : M, TangentSpace I x}

/-- **Closed homothetic rigidity (conformal factor vanishing).** On a nonempty closed
positive-dimensional Riemannian manifold, every homothetic vector field with constant `c` has `c
= 0`, because `div X = dim(E) * c` integrates to zero against the positive finite Riemannian
volume. -/
theorem IsHomotheticFieldWith.eq_zero_of_compactSpace [Nonempty M]
    (hX : IsHomotheticFieldWith I c X) (hdim : 0 < Module.finrank ℝ E) :
    c = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have hint := integral_divergence_eq_zero (hX.contMDiff.of_le (by simp)) (.of_compactSpace X)
  have hdiv : divergence I X = fun _ ↦ (Module.finrank ℝ E : ℝ) * c :=
    funext fun x ↦ hX.isConformalKillingFieldWith.divergence_eq x
  rw [hdiv, MeasureTheory.integral_const, smul_eq_mul] at hint
  have hvol_pos : 0 < TauCeti.riemannianVolume I M Set.univ :=
    isOpen_univ.measure_pos (TauCeti.riemannianVolume I M) Set.univ_nonempty
  have hvol_real : 0 < (TauCeti.riemannianVolume I M).real Set.univ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨hvol_pos, measure_lt_top (TauCeti.riemannianVolume I M) Set.univ⟩
  have hdim_real : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 hdim
  exact (mul_eq_zero.1 ((mul_eq_zero.1 hint).resolve_left hvol_real.ne')).resolve_left
    hdim_real.ne'

/-- On any closed Riemannian manifold (including empty and zero-dimensional manifolds), every
vector field satisfying `IsHomotheticFieldWith I c X` is a Killing vector field. -/
theorem IsHomotheticFieldWith.isKillingField_of_compactSpace
    (hX : IsHomotheticFieldWith I c X) : IsKillingField I X := by
  by_cases hne : Nonempty M
  · by_cases hdim : 0 < Module.finrank ℝ E
    · have hc : c = 0 := hX.eq_zero_of_compactSpace hdim
      rw [hc] at hX
      exact isHomotheticFieldWith_zero_iff.1 hX
    · have hzero : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
      refine ⟨hX.contMDiff, fun Y Z _ _ x ↦ ?_⟩
      have hsub : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hzero])
      rw [hsub.elim (X x) 0, hsub.elim (mlieBracket I X Y x) 0,
        hsub.elim (mlieBracket I X Z x) 0]
      simp only [map_zero, inner_zero_left, inner_zero_right, add_zero]
  · rw [not_nonempty_iff] at hne
    exact ⟨hX.contMDiff, fun _ _ _ _ x ↦ hne.elim x⟩

/-- Every homothetic vector field on a closed Riemannian manifold is a Killing vector field. -/
theorem IsHomotheticField.isKillingField_of_compactSpace (hX : IsHomotheticField I X) :
    IsKillingField I X :=
  let ⟨_, hc⟩ := isHomotheticField_iff.1 hX; hc.isKillingField_of_compactSpace

/-- **Closed homothetic rigidity.** On a compact smooth boundaryless Riemannian manifold, a
vector field is homothetic if and only if it is a Killing vector field. -/
theorem isHomotheticField_iff_isKillingField_of_compactSpace :
    IsHomotheticField I X ↔ IsKillingField I X :=
  ⟨IsHomotheticField.isKillingField_of_compactSpace, IsKillingField.isHomotheticField⟩
end ClosedHomotheticRigidity
section BochnerKilling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Π x : M, TangentSpace I x}

/-- **Pointwise Bochner identity for Killing vector fields.** For any Killing vector field `X` on
a Riemannian manifold and any orthonormal basis `b` of `T_x M`, `(1 / 2) Δ(‖X‖²)(x) = ∑ i, ‖∇_{b
i} X‖² - Ric_x(X x, X x)`, where `Δ = div ∘ grad` is `TauCeti.Manifold.laplaceBeltrami` and `∇`
is the Levi-Civita connection. -/
theorem IsKillingField.half_mul_laplaceBeltrami_norm_sq (hX : IsKillingField I X) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x =
      ∑ i, ‖leviCivitaConnection I M X x (b i)‖ ^ 2 -
        (leviCivitaConnection I M).ricciTensor x (X x) (X x) := by
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have htor := torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [laplaceBeltrami_eq_sum_hessian I _ x b,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b]
  have hterm (i : ι) :
      hessian I (fun y ↦ ‖X y‖ ^ 2) x (b i) (b i) =
        2 * ‖leviCivitaConnection I M X x (b i)‖ ^ 2 -
          2 * inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) (X x) (X x)) := by
    rw [hcov.hessian_norm_sq hX.contMDiff x (b i) (b i),
      hX.secondCovariantDerivative_eq_curvatureTensor hcov htor x (b i) (b i),
      real_inner_self_eq_norm_sq,
      hcov.inner_curvatureTensor_eq_neg x (b i) (X x) (b i) (X x)]
    ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
section ClosedBochner

variable [I.Boundaryless] [CompactSpace M]

/-- **Bochner's vanishing theorem (1946), nonpositive Ricci curvature.** On a compact smooth
boundaryless Riemannian manifold, if `X` is a Killing vector field satisfying `Ric_x(X x, X x) ≤
0` at every point `x`, then `X` is parallel (`∇ X = 0` everywhere) and `Ric_x(X x, X x) = 0`
everywhere. -/
theorem IsKillingField.leviCivitaConnection_eq_zero_and_ricci_eq_zero (hX : IsKillingField I X)
    (hRic : ∀ x, (leviCivitaConnection I M).ricciTensor x (X x) (X x) ≤ 0) :
    (∀ x, leviCivitaConnection I M X x = 0) ∧
      ∀ x, (leviCivitaConnection I M).ricciTensor x (X x) (X x) = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖X y‖ ^ 2) := by
    have hXX : CMDiff ∞ fun y ↦ inner ℝ (X y) (X y) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hX.contMDiff hX.contMDiff
    simpa only [real_inner_self_eq_norm_sq] using hXX
  set F : M → ℝ := fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x
  have hF_cont : Continuous F :=
    continuous_const.mul (continuous_laplaceBeltrami (hnorm.of_le (by simp)))
  have hF_nonneg (x : M) : 0 ≤ F x := by
    have hb := hX.half_mul_laplaceBeltrami_norm_sq x (stdOrthonormalBasis ℝ (TangentSpace I x))
    have hsum : 0 ≤ ∑ i, ‖leviCivitaConnection I M X x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hR := hRic x
    dsimp only [F]
    linarith
  have hF_zero (x : M) : F x = 0 := by
    by_contra hx
    have hpos : 0 < F x := lt_of_le_of_ne (hF_nonneg x) (Ne.symm hx)
    have hlint := TauCeti.lintegral_riemannianVolume_pos (I := I) hF_cont ⟨x, hpos⟩
    have hF_int : Integrable F (TauCeti.riemannianVolume I M) :=
      hF_cont.integrable_of_hasCompactSupport (.of_compactSpace F)
    have hlap0 := integral_laplaceBeltrami_eq_zero (I := I) (f := fun y ↦ ‖X y‖ ^ 2)
      (hnorm.of_le (by simp)) (.of_compactSpace _)
    have hint0 : ∫ y, F y ∂TauCeti.riemannianVolume I M = 0 := by
      dsimp only [F]
      rw [integral_const_mul, hlap0, mul_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nonneg),
      hint0, ENNReal.ofReal_zero] at hlint
    exact lt_irrefl 0 hlint
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hb := hX.half_mul_laplaceBeltrami_norm_sq x b
    have hsum_zero : ∑ i, ‖leviCivitaConnection I M X x (b i)‖ ^ 2 = 0 := by
      have hFx := hF_zero x
      dsimp only [F] at hFx
      linarith [hRic x, Finset.sum_nonneg (s := Finset.univ)
        (f := fun i ↦ ‖leviCivitaConnection I M X x (b i)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
    have hbi (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        leviCivitaConnection I M X x (b i) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1 hsum_zero i
        (Finset.mem_univ i)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hi)
    ext v
    rw [← b.sum_repr' v, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hbi i, smul_zero]
  · let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hb := hX.half_mul_laplaceBeltrami_norm_sq x b
    have hFx := hF_zero x
    dsimp only [F] at hFx
    linarith [hRic x, Finset.sum_nonneg (s := Finset.univ)
      (f := fun i ↦ ‖leviCivitaConnection I M X x (b i)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]

/-- On a closed Riemannian manifold, any Killing vector field along which `Ric(X, X) ≤ 0` is
parallel (`∇ X = 0`). -/
theorem IsKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos (hX : IsKillingField I X)
    (hRic : ∀ x, (leviCivitaConnection I M).ricciTensor x (X x) (X x) ≤ 0) (x : M) :
    leviCivitaConnection I M X x = 0 := (hX.leviCivitaConnection_eq_zero_and_ricci_eq_zero hRic).1 x

/-- On a closed Riemannian manifold, any Killing vector field along which `Ric(X, X) ≤ 0`
satisfies `Ric(X, X) = 0` identically. -/
theorem IsKillingField.ricciTensor_eq_zero_of_ricciTensor_nonpos (hX : IsKillingField I X)
    (hRic : ∀ x, (leviCivitaConnection I M).ricciTensor x (X x) (X x) ≤ 0) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (X x) (X x) = 0 :=
  (hX.leviCivitaConnection_eq_zero_and_ricci_eq_zero hRic).2 x

/-- **Bochner's vanishing theorem (1946), negative Ricci curvature.** On a compact smooth
boundaryless Riemannian manifold whose Ricci curvature is strictly negative on all nonzero
tangent vectors (`∀ x v, v ≠ 0 → Ric_x(v, v) < 0`), every Killing vector field vanishes
identically. -/
theorem IsKillingField.eq_zero_of_ricciTensor_neg (hX : IsKillingField I X)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      (leviCivitaConnection I M).ricciTensor x v v < 0) :
    X = 0 := by
  have hnonpos (x : M) : (leviCivitaConnection I M).ricciTensor x (X x) (X x) ≤ 0 := by
    by_cases hx : X x = 0
    · simp [hx]
    · exact (hRic x (X x) hx).le
  have hzero := hX.ricciTensor_eq_zero_of_ricciTensor_nonpos hnonpos
  funext x
  by_contra hx
  exact (hRic x (X x) hx).ne (hzero x)
end ClosedBochner
end BochnerKilling
end TauCeti.Manifold
