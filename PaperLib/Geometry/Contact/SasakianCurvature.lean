module

public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.Contact.TransSasakianCurvature
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Arbitrary-Dimension Sasakian Curvature and Ricci Identities

Unconditional curvature and Ricci tensor identities on Sasakian (equivalently `1`-Sasakian)
manifolds of arbitrary dimension: the Reeb curvature formula `R(u, v) ξ = η(v) u - η(u) v`,
the `φ`-commutation identity
`R(u, v) (φ w) - φ (R(u, v) w) = -⟪v, w⟫ φ u + ⟪φ u, w⟫ v + ⟪u, w⟫ φ v - ⟪φ v, w⟫ u`,
and the Ricci identities `Ric(u, ξ) = (dim M - 1) η(u)` and
`Ric(φ u, φ v) = Ric(u, v) - (dim M - 1) η(u) η(v)`, together with their `(2n + 1)`-dimensional
specializations.

## Main declarations
- `TauCeti.Manifold.AlmostContactMetricStructure.IsAlphaSasakian.curvatureTensor_ξ_one`,
  `TauCeti.Manifold.AlmostContactMetricStructure.IsSasakian.curvatureTensor_ξ`:
  `R(u, v) ξ = η(v) u - η(u) v` on any `1`-Sasakian / Sasakian manifold.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsAlphaSasakian.curvatureTensor_φ_one`,
  `TauCeti.Manifold.AlmostContactMetricStructure.IsSasakian.curvatureTensor_φ`:
  `φ`-commutation curvature identity on any `1`-Sasakian / Sasakian manifold.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsAlphaSasakian.ricciTensor_ξ_one`,
  `ricciTensor_ξ_one_of_finrank`, `IsSasakian.ricciTensor_ξ`, `IsSasakian.ricciTensor_ξ_of_finrank`:
  Ricci curvature along `ξ`.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsAlphaSasakian.ricciTensor_φ_φ_one`,
  `ricciTensor_φ_φ_one_of_finrank`, `IsSasakian.ricciTensor_φ_φ`,
  `IsSasakian.ricciTensor_φ_φ_of_finrank`: `φ`-invariance identity for the Ricci tensor.

## References

* Punam Gupta, Sanjay Kumar Singh, *Second Order parallel tensor on generalized f.pk-space form
  and hypersurfaces of generalized f.pk-space form*, arXiv:2010.05548 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

namespace AlmostContactMetricStructure

namespace IsAlphaSasakian

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- On a `1`-Sasakian manifold of arbitrary dimension, `R(u, v) ξ = η(v) u - η(u) v`. -/
theorem curvatureTensor_ξ_one (h : S.IsAlphaSasakian (fun _ ↦ 1)) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x v • u - S.η x u • v := by
  have h1 := h.curvatureTensor_ξ x u v
  have h0 : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
  have h1' : mvfderiv I (fun _ : M ↦ (1 : ℝ)) x = 0 := mvfderiv_const (I := I) (c := (1 : ℝ))
  simpa [h0, h1'] using h1

private theorem covDeriv_covDeriv_φ_one (h : S.IsAlphaSasakian (fun _ ↦ 1))
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M (fun z ↦ S.φ z (Z z)) y (Y y))
        x (X x) =
      S.φ x (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M Z y (Y y)) x (X x)) +
        inner ℝ (X x) (leviCivitaConnection I M Z x (Y x)) • S.ξ x -
        S.η x (leviCivitaConnection I M Z x (Y x)) • X x +
        inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x) • S.ξ x +
        inner ℝ (Y x) (leviCivitaConnection I M Z x (X x)) • S.ξ x -
        inner ℝ (Y x) (Z x) • S.φ x (X x) +
        inner ℝ (S.φ x (X x)) (Z x) • Y x -
        S.η x (leviCivitaConnection I M Z x (X x)) • Y x -
        S.η x (Z x) • leviCivitaConnection I M Y x (X x) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  let W : Π y : M, TangentSpace I y := fun y ↦ cov Z y (Y y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply hY hZ
  have hφW : CMDiff ∞ (T% fun y ↦ S.φ y (W y)) := S.contMDiff_φ_apply hW
  let fYZ : M → ℝ := fun y ↦ inner ℝ (Y y) (Z y)
  have hfYZ : ContMDiff I 𝓘(ℝ) ∞ fYZ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hY hZ
  have hfYZd : MDiffAt fYZ x := hfYZ.contMDiffAt.mdifferentiableAt (by simp)
  let fnegηZ : M → ℝ := fun y ↦ -S.η y (Z y)
  have hfnegηZ : ContMDiff I 𝓘(ℝ) ∞ fnegηZ := (S.contMDiff_η_apply hZ).neg
  have hfnegηZd : MDiffAt fnegηZ x := hfnegηZ.contMDiffAt.mdifferentiableAt (by simp)
  have h1s : CMDiff ∞ (T% (fYZ • S.ξ)) := hfYZ.smul_section hξ
  have h2s : CMDiff ∞ (T% (fnegηZ • Y)) := hfnegηZ.smul_section hY
  have hcovPhi : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      ∀ y : M, S.covDerivPhi U V y = inner ℝ (U y) (V y) • S.ξ y - S.η y (V y) • U y := by
    intro U V hU hV y
    simpa using h.covDerivPhi_eq hU hV y
  have hcovXi : ∀ (y : M) (u : TangentSpace I y), cov S.ξ y u = -S.φ y u := fun y u ↦ by
    simpa using h.covDeriv_ξ y u
  have hcovEta : S.covDerivEta X Z x = inner ℝ (X x) (S.φ x (Z x)) := by
    rw [S.covDerivEta_eq_inner_covDeriv_ξ X hZ x, hcovXi, inner_neg_left, S.inner_φ_left, neg_neg]
  have hfun : (fun y ↦ cov (fun z ↦ S.φ z (Z z)) y (Y y)) =
      (fun y ↦ S.φ y (W y)) + ((fYZ • S.ξ) + (fnegηZ • Y)) := by
    funext y
    have hc := hcovPhi hY hZ y
    rw [covDerivPhi_def, sub_eq_iff_eq_add] at hc
    have hsmul : ∀ (g : M → ℝ) (V : Π z : M, TangentSpace I z), (g • V) y = g y • V y :=
      fun _ _ ↦ rfl
    simp only [Pi.add_apply, hsmul, fYZ, fnegηZ, W, neg_smul]
    rw [hc]
    abel
  have hφ_cov : cov (fun y ↦ S.φ y (W y)) x (X x) =
      S.covDerivPhi X W x + S.φ x (cov W x (X x)) := by
    rw [covDerivPhi_def]; abel
  have hderiv_YZ : mvfderiv I fYZ x (X x) =
      inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x)) :=
    hmc.mvfderiv_inner_eq X hYd hZd
  have hderiv_negηZ : mvfderiv I fnegηZ x (X x) =
      -(S.covDerivEta X Z x + S.η x (cov Z x (X x))) := by
    have hneg : fnegηZ = -(fun y ↦ S.η y (Z y)) := rfl
    rw [hneg, mvfderiv_neg, neg_apply, covDerivEta_def]
    ring
  change cov (fun y ↦ cov (fun z ↦ S.φ z (Z z)) y (Y y)) x (X x) = _
  rw [hfun,
    hcov.add (hφW.contMDiffAt.mdifferentiableAt (by simp))
      ((h1s.add_section h2s).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply,
    hcov.add (h1s.contMDiffAt.mdifferentiableAt (by simp))
      (h2s.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply,
    hcov.leibniz hξd hfYZd (Set.mem_univ x),
    hcov.leibniz hYd hfnegηZd (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fYZ, fnegηZ]
  rw [hφ_cov, hcovPhi hX hW x, hcovXi x (X x), hderiv_YZ, hderiv_negηZ, hcovEta, S.inner_φ_right]
  dsimp only [W]
  module

/-- **Sasakian `φ`-commutation curvature identity** (arbitrary dimension):
`R(u, v) (φ w) - φ (R(u, v) w) = -⟪v, w⟫ φ u + ⟪φ u, w⟫ v + ⟪u, w⟫ φ v - ⟪φ v, w⟫ u`. -/
theorem curvatureTensor_φ_one (h : S.IsAlphaSasakian (fun _ ↦ 1)) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.φ x w) =
      S.φ x ((leviCivitaConnection I M).curvatureTensor x u v w) -
        inner ℝ v w • S.φ x u + inner ℝ (S.φ x u) w • v +
        inner ℝ u w • S.φ x v - inner ℝ (S.φ x v) w • u := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have htor : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hXd hYd
  have hbr_φ : leviCivitaConnection I M (fun y ↦ S.φ y (Z y)) x (mlieBracket I X Y x) =
      S.φ x (leviCivitaConnection I M Z x (mlieBracket I X Y x)) +
        inner ℝ (mlieBracket I X Y x) (Z x) • S.ξ x -
        S.η x (Z x) • mlieBracket I X Y x := by
    have hc : S.covDerivPhi (mlieBracket I X Y) Z x =
        inner ℝ (mlieBracket I X Y x) (Z x) • S.ξ x -
          S.η x (Z x) • mlieBracket I X Y x := by
      simpa using h.covDerivPhi_eq (contMDiff_mlieBracket hX hY) hZ x
    rw [covDerivPhi_def, sub_eq_iff_eq_add] at hc
    rw [hc]
    abel
  rw [← hXu, ← hYv, ← hZw,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hφZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureOperator_apply,
    (leviCivitaConnection I M).curvatureOperator_apply,
    h.covDeriv_covDeriv_φ_one hX hY hZ x, h.covDeriv_covDeriv_φ_one hY hX hZ x, hbr_φ, ← htor]
  simp only [map_sub, inner_sub_left]
  module

/-- **Sasakian Ricci curvature along `ξ`** (arbitrary dimension):
`Ric(u, ξ) = (dim M - 1) * η(u)`. -/
theorem ricciTensor_ξ_one (h : S.IsAlphaSasakian (fun _ ↦ 1)) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (S.ξ x)]
  have hterm : ∀ i,
      inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) u (S.ξ x)) =
      S.η x u - inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u := fun i ↦ by
    rw [h.curvatureTensor_ξ_one x (b i) u, inner_sub_right, inner_smul_right, inner_smul_right,
      b.inner_eq_one, mul_one, S.inner_ξ_right x (b i)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hparseval : ∑ i, inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u = S.η x u := by
    have h1 := b.sum_inner_mul_inner (S.ξ x) u
    have h2 : ∀ i, inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u =
        inner ℝ (S.ξ x) (b i) * inner ℝ (b i) u := fun i ↦ by rw [real_inner_comm (b i)]
    simp_rw [h2, h1, S.inner_ξ_left]
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by
    rw [Fintype.card_fin]; rfl
  rw [hparseval, hcard]
  ring

/-- **Sasakian Ricci curvature along `ξ` in dimension `2n + 1`**: `Ric(u, ξ) = 2n * η(u)`. -/
theorem ricciTensor_ξ_one_of_finrank (h : S.IsAlphaSasakian (fun _ ↦ 1)) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = (2 * n : ℝ) * S.η x u := by
  rw [h.ricciTensor_ξ_one x u, hdim]
  push_cast
  ring

/-- **Sasakian Ricci `φ`-invariance identity** (arbitrary dimension):
`Ric(φ u, φ v) = Ric(u, v) - (dim M - 1) * η(u) * η(v)`. -/
theorem ricciTensor_φ_φ_one (h : S.IsAlphaSasakian (fun _ ↦ 1)) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 1) * S.η x u * S.η x v := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by
    rw [Fintype.card_fin]; rfl
  have hparseval : ∀ p q : TangentSpace I x,
      ∑ i, inner ℝ (b i) p * inner ℝ (b i) q = inner ℝ p q := fun p q ↦ by
    have h1 := b.sum_inner_mul_inner p q
    have h2 : ∀ i,
        inner ℝ (b i) p * inner ℝ (b i) q = inner ℝ p (b i) * inner ℝ (b i) q :=
      fun i ↦ by rw [real_inner_comm (b i)]
    simp_rw [h2]
    exact h1
  -- Step 1: Expand `Ric(φ u, φ v)` via `curvatureTensor_φ_one`.
  have hstep1 : ∀ i, inner ℝ (b i) (cov.curvatureTensor x (b i) (S.φ x u) (S.φ x v)) =
      inner ℝ (b i) (cov.curvatureTensor x v (S.φ x (b i)) (S.φ x u)) -
        inner ℝ (b i) (S.φ x v) * inner ℝ (b i) (S.φ x u) +
        inner ℝ (b i) v * inner ℝ (b i) (S.φ x (S.φ x u)) +
        (inner ℝ u v - S.η x u * S.η x v) := fun i ↦ by
    have hswap : inner ℝ (b i) (S.φ x (cov.curvatureTensor x (b i) (S.φ x u) v)) =
        inner ℝ (b i) (cov.curvatureTensor x v (S.φ x (b i)) (S.φ x u)) := by
      rw [S.inner_φ_right,
        real_inner_comm (cov.curvatureTensor x (b i) (S.φ x u) v) (S.φ x (b i)),
        hmc.inner_curvatureTensor_swap_pairs ht x (b i) (S.φ x u) v (S.φ x (b i)),
        hmc.inner_curvatureTensor_eq_neg x v (S.φ x (b i)) (b i) (S.φ x u), neg_neg]
    have hbi_φbi : inner ℝ (b i) (S.φ x (b i)) = 0 := by
      rw [real_inner_comm, S.inner_φ_self]
    have hφ2u : inner ℝ (S.φ x (S.φ x u)) v = -inner ℝ u v + S.η x u * S.η x v := by
      rw [S.φ_apply_φ, inner_add_left, inner_neg_left, inner_smul_left, S.inner_ξ_left,
        RCLike.conj_to_real]
    rw [h.curvatureTensor_φ_one x (b i) (S.φ x u) v, inner_sub_right, inner_add_right,
      inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hswap, hbi_φbi, b.inner_eq_one, hφ2u, S.inner_φ_left x (b i) v]
    ring
  -- Step 2: Expand `⟪b i, R(v, φ (b i)) (φ u)⟫` via `curvatureTensor_φ_one` again.
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x := ((cov.curvatureTensor x).flip v).flip u
  have hstep2 : ∀ i, inner ℝ (b i) (cov.curvatureTensor x v (S.φ x (b i)) (S.φ x u)) =
      inner ℝ (b i) ((-S.φ x).comp T (S.φ x (b i))) +
        inner ℝ (b i) (S.φ x u) * inner ℝ (b i) (S.φ x v) -
        inner ℝ u v + inner ℝ u v * (inner ℝ (b i) (S.ξ x) * inner ℝ (b i) (S.ξ x)) +
        inner ℝ (b i) u * inner ℝ (b i) v -
        S.η x u * (inner ℝ (b i) (S.ξ x) * inner ℝ (b i) v) := fun i ↦ by
    have hfirst : inner ℝ (b i) (S.φ x (cov.curvatureTensor x v (S.φ x (b i)) u)) =
        inner ℝ (b i) ((-S.φ x).comp T (S.φ x (b i))) := by
      rw [cov.curvatureTensor_antisymm x v (S.φ x (b i))]
      simp only [T, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.flip_apply, map_neg]
    have hbi_φbi : inner ℝ (b i) (S.φ x (b i)) = 0 := by
      rw [real_inner_comm, S.inner_φ_self]
    have hbi_φ2 : inner ℝ (b i) (S.φ x (S.φ x (b i))) =
        -1 + inner ℝ (b i) (S.ξ x) * inner ℝ (b i) (S.ξ x) := by
      rw [S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right, b.inner_eq_one,
        S.inner_ξ_right]
    have hφ2_u : inner ℝ (S.φ x (S.φ x (b i))) u =
        -inner ℝ (b i) u + inner ℝ (b i) (S.ξ x) * S.η x u := by
      rw [S.φ_apply_φ, inner_add_left, inner_neg_left, inner_smul_left, S.inner_ξ_left,
        S.inner_ξ_right, RCLike.conj_to_real]
    rw [h.curvatureTensor_φ_one x v (S.φ x (b i)) u, inner_sub_right, inner_add_right,
      inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hfirst, hbi_φbi, hbi_φ2, hφ2_u, S.inner_φ_left x (b i) u,
      real_inner_comm v u]
    ring
  -- Step 3: Evaluate the trace `tr((-φ) ∘ T ∘ φ) = Ric(u, v) - (⟪u, v⟫ - η(u) η(v))`.
  have htrace : ∑ i, inner ℝ (b i) ((-S.φ x).comp T (S.φ x (b i))) =
      cov.ricciTensor x u v - (inner ℝ u v - S.η x u * S.η x v) := by
    have hcomp : ∑ i, inner ℝ (b i) ((-S.φ x).comp T (S.φ x (b i))) =
        LinearMap.trace ℝ (TangentSpace I x) ((-S.φ x).comp (T.comp (S.φ x))) := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      rfl
    have hcyc : LinearMap.trace ℝ (TangentSpace I x) ((-S.φ x).comp (T.comp (S.φ x))) =
        LinearMap.trace ℝ (TangentSpace I x) (T.comp (-(S.φ x).comp (S.φ x))) := by
      rw [← LinearMap.trace_comp_comm' (-S.φ x) (T.comp (S.φ x)), LinearMap.comp_assoc]
      congr 1
      ext w; simp
    have hsumT : LinearMap.trace ℝ (TangentSpace I x) (T.comp (-(S.φ x).comp (S.φ x))) =
        cov.ricciTensor x v u - inner ℝ (S.ξ x) (T (S.ξ x)) := by
      rw [LinearMap.trace_eq_sum_inner _ b, cov.ricciTensor_eq_sum_inner x b v u]
      have hTφ : ∀ i, inner ℝ (b i) ((T.comp (-(S.φ x).comp (S.φ x))) (b i)) =
          inner ℝ (b i) (cov.curvatureTensor x (b i) v u) -
            inner ℝ (b i) (S.ξ x) * inner ℝ (b i) (T (S.ξ x)) := fun i ↦ by
        have hnegφ2 : (-(S.φ x).comp (S.φ x)) (b i) = b i - S.η x (b i) • S.ξ x := by
          simp only [LinearMap.neg_apply, LinearMap.comp_apply, S.φ_apply_φ]; abel
        rw [LinearMap.comp_apply, hnegφ2, map_sub, map_smul, inner_sub_right, inner_smul_right,
          S.inner_ξ_right]
        rfl
      simp_rw [hTφ, Finset.sum_sub_distrib, hparseval]
    have hTξ : inner ℝ (S.ξ x) (T (S.ξ x)) = inner ℝ u v - S.η x u * S.η x v := by
      change inner ℝ (S.ξ x) (cov.curvatureTensor x (S.ξ x) v u) = _
      rw [real_inner_comm, hmc.inner_curvatureTensor_swap_pairs ht x (S.ξ x) v u (S.ξ x),
        h.curvatureTensor_ξ_one x u (S.ξ x), S.η_ξ, one_smul, inner_sub_left, inner_smul_left,
        S.inner_ξ_left, RCLike.conj_to_real]
    rw [hcomp, hcyc, hsumT, hTξ, IsMetricCompatible.ricciTensor_comm cov hmc ht x v u]
  -- Combine Steps 1, 2, 3.
  change cov.ricciTensor x (S.φ x u) (S.φ x v) = _
  rw [cov.ricciTensor_eq_sum_inner x b (S.φ x u) (S.φ x v)]
  simp_rw [hstep1, hstep2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, htrace, hparseval, hdim]
  rw [S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right, S.inner_ξ_right,
    S.inner_ξ_left, S.η_ξ, S.inner_ξ_right, real_inner_comm (S.φ x v) (S.φ x u),
    real_inner_comm v u]
  ring

/-- **Sasakian Ricci `φ`-invariance in dimension `2n + 1`**:
`Ric(φ u, φ v) = Ric(u, v) - 2n * η(u) * η(v)`. -/
theorem ricciTensor_φ_φ_one_of_finrank (h : S.IsAlphaSasakian (fun _ ↦ 1)) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v - (2 * n : ℝ) * S.η x u * S.η x v := by
  rw [h.ricciTensor_φ_φ_one x u v, hdim]
  push_cast
  ring

end Curvature

end IsAlphaSasakian

namespace IsSasakian

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

/-- On a Sasakian manifold of arbitrary dimension, `R(u, v) ξ = η(v) u - η(u) v`. -/
theorem curvatureTensor_ξ (h : S.IsSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x v • u - S.η x u • v :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).curvatureTensor_ξ_one x u v

/-- On a Sasakian manifold of arbitrary dimension,
`R(u, v) (φ w) = φ (R(u, v) w) - ⟪v, w⟫ φ u + ⟪φ u, w⟫ v + ⟪u, w⟫ φ v - ⟪φ v, w⟫ u`. -/
theorem curvatureTensor_φ (h : S.IsSasakian) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.φ x w) =
      S.φ x ((leviCivitaConnection I M).curvatureTensor x u v w) -
        inner ℝ v w • S.φ x u + inner ℝ (S.φ x u) w • v +
        inner ℝ u w • S.φ x v - inner ℝ (S.φ x v) w • u :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).curvatureTensor_φ_one x u v w

/-- **Sasakian Ricci curvature along `ξ`** in arbitrary dimension:
`Ric(u, ξ) = (dim M - 1) * η(u)`. -/
theorem ricciTensor_ξ (h : S.IsSasakian) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.η x u :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).ricciTensor_ξ_one x u

/-- **Sasakian Ricci curvature along `ξ`** in dimension `2n + 1`:
`Ric(u, ξ) = 2n * η(u)`. -/
theorem ricciTensor_ξ_of_finrank (h : S.IsSasakian) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = (2 * n : ℝ) * S.η x u :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).ricciTensor_ξ_one_of_finrank hdim x u

/-- **Sasakian Ricci `φ`-invariance** in arbitrary dimension:
`Ric(φ u, φ v) = Ric(u, v) - (dim M - 1) * η(u) * η(v)`. -/
theorem ricciTensor_φ_φ (h : S.IsSasakian) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 1) * S.η x u * S.η x v :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).ricciTensor_φ_φ_one x u v

/-- **Sasakian Ricci `φ`-invariance in dimension `2n + 1`**:
`Ric(φ u, φ v) = Ric(u, v) - 2n * η(u) * η(v)`. -/
theorem ricciTensor_φ_φ_of_finrank (h : S.IsSasakian) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v - (2 * n : ℝ) * S.η x u * S.η x v :=
  (S.isSasakian_iff_isAlphaSasakian_one.mp h).ricciTensor_φ_φ_one_of_finrank hdim x u v

end Curvature

end IsSasakian

end AlmostContactMetricStructure

end TauCeti.Manifold
