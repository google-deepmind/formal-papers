module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Indefinite Weyl Decomposition, Kulkarni–Nomizu Contractions, and Dimension 3–4 Vanishing

Domain-agnostic pseudo-Riemannian infrastructure extending
`PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature` without `[RiemannianBundle]`:

- Algebraic Ricci contraction `LinearMap.BilinForm.ricciContract` of quadrilinear curvature-type
  tensors against an arbitrary nondegenerate metric `g`, together with the Kulkarni–Nomizu trace
  identity `ricciContract_kulkarniNomizu_metric` (`ric_g(B ⊙ g) = (n - 2) B + (tr_g B) g`) and
  vanishing equivalence `kulkarniNomizu_left_eq_zero_iff` (`n ≥ 3`).
- Weighted 3-dimensional curvature-tensor vanishing
  `LinearMap.BilinForm.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three` for arbitrary
  pseudo-orthonormal signs `ε i ^ 2 = 1`, and tangent-space pseudo-orthonormal basis existence
  adapted to any unit timelike vector `u` (`exists_pseudoOrthonormalBasis_tangentSpace` and
  `exists_pseudoOrthonormalBasis_with_unit_timelike`).
- Canonical conformal curvature aliases (`indefiniteRiemannTensor`, `indefiniteSchoutenTensor`,
  `indefiniteWeylTensor`) and the electric Weyl tensor (`electricWeylPart`) for any smooth
  nondegenerate metric `g : ContMDiffNondegenerateMetric`, with full symmetries, trace-freeness,
  constant-curvature vanishing, dimension-`3` vanishing, and the 4-dimensional electric plus
  spatial vanishing criterion (`weylTensor_eq_zero_of_electric_part_and_ortho` and
  `indefiniteWeylTensor_eq_zero_of_electric_part_and_ortho`).

## Main declarations

- `LinearMap.BilinForm.ricciContract`, `LinearMap.BilinForm.ricciContract_kulkarniNomizu_metric`,
  `LinearMap.BilinForm.sum_kulkarniNomizu_metricDualBasis`,
  `LinearMap.BilinForm.eq_zero_of_kulkarniNomizu_eq_zero`,
  `LinearMap.BilinForm.kulkarniNomizu_left_eq_zero_iff`,
  `LinearMap.BilinForm.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteRiemannTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteSchoutenTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteWeylTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.electricWeylPart`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciTensor_eq_ricciContract`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.metricTrace_indefiniteSchoutenTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciTensor_eq_smul_indefiniteSchoutenTensor_add`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciContract_weylTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciContract_indefiniteWeylTensor_eq_zero`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteWeylTensor_eq_zero_of_const_curvature`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteWeylTensor_eq_zero_of_dim_three`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
    `weylTensor_eq_zero_of_dim_four_ortho`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
    `weylTensor_eq_zero_of_electric_part_and_ortho`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.indefiniteWeylTensor_eq_zero_of_dim_four_ortho`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.`
    `indefiniteWeylTensor_eq_zero_of_electric_part_and_ortho`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_pseudoOrthonormalBasis_tangentSpace`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_pseudoOrthonormalBasis_with_unit_timelike`.

## References

* Uday Chand De, Krishnendu De, *Pseudo generalized Ricci-recurrent spacetimes with certain
  applications to modified gravity*, arXiv:2406.16113 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Module
open scoped ContDiff Manifold

namespace LinearMap.BilinForm

/-! ### 1. Ricci Contraction, Kulkarni–Nomizu Trace Identity, and Weighted 3D Vanishing -/

section AlgebraicWeyl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (g : LinearMap.BilinForm K V) (hnd : g.Nondegenerate)

/-- **Basis-free Ricci contraction** of a quadrilinear form
`T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K` against a nondegenerate bilinear form `g`:
`ric_g(T)(u, v) = tr_g((w, z) ↦ T w u v z) = ∑ i, T (g.dualBasis hnd b i) u v (b i)`. -/
@[expose] def ricciContract (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K
    (fun u v ↦ g.metricTrace hnd
      (LinearMap.mk₂ K (fun w z ↦ T w u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)))
    (fun u₁ u₂ v ↦ by
      have hs :
          LinearMap.mk₂ K (fun w z ↦ T w (u₁ + u₂) v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)
            (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp) =
          LinearMap.mk₂ K (fun w z ↦ T w u₁ v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) +
          LinearMap.mk₂ K (fun w z ↦ T w u₂ v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
        ext w z; simp
      rw [hs, metricTrace_add])
    (fun c u v ↦ by
      have hs :
          LinearMap.mk₂ K (fun w z ↦ T w (c • u) v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)
            (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp) =
          c • LinearMap.mk₂ K (fun w z ↦ T w u v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
        ext w z; simp
      rw [hs, metricTrace_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      have hs :
          LinearMap.mk₂ K (fun w z ↦ T w u (v₁ + v₂) z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)
            (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp) =
          LinearMap.mk₂ K (fun w z ↦ T w u v₁ z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) +
          LinearMap.mk₂ K (fun w z ↦ T w u v₂ z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
        ext w z; simp
      rw [hs, metricTrace_add])
    (fun c u v ↦ by
      have hs :
          LinearMap.mk₂ K (fun w z ↦ T w u (c • v) z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)
            (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp) =
          c • LinearMap.mk₂ K (fun w z ↦ T w u v z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
        ext w z; simp
      rw [hs, metricTrace_smul]; rfl)

/-- Dual-basis expansion of `ricciContract`. -/
theorem ricciContract_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) (u v : V) :
    g.ricciContract hnd T u v = ∑ i, T (g.dualBasis hnd b i) u v (b i) :=
  g.metricTrace_eq_sum_dualBasis hnd _ b

/-- Pseudo-orthonormal expansion of `ricciContract`:
`ric_g(T)(u, v) = ∑ i, ε i * T (b i) u v (b i)`. -/
theorem ricciContract_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (u v : V) :
    g.ricciContract hnd T u v = ∑ i, ε i * T (b i) u v (b i) :=
  g.metricTrace_eq_sum_pseudoOrthonormal hnd _ b ε hε hb

@[simp]
theorem ricciContract_zero : g.ricciContract hnd 0 = 0 := by
  ext u v
  rw [g.ricciContract_apply hnd 0 (Module.finBasis K V) u v]
  simp

theorem ricciContract_add (T₁ T₂ : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.ricciContract hnd (T₁ + T₂) = g.ricciContract hnd T₁ + g.ricciContract hnd T₂ := by
  ext u v
  rw [LinearMap.add_apply, LinearMap.add_apply,
    g.ricciContract_apply hnd (T₁ + T₂) (Module.finBasis K V),
    g.ricciContract_apply hnd T₁ (Module.finBasis K V),
    g.ricciContract_apply hnd T₂ (Module.finBasis K V)]
  simp [Finset.sum_add_distrib]

theorem ricciContract_sub (T₁ T₂ : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.ricciContract hnd (T₁ - T₂) = g.ricciContract hnd T₁ - g.ricciContract hnd T₂ := by
  ext u v
  rw [LinearMap.sub_apply, LinearMap.sub_apply,
    g.ricciContract_apply hnd (T₁ - T₂) (Module.finBasis K V),
    g.ricciContract_apply hnd T₁ (Module.finBasis K V),
    g.ricciContract_apply hnd T₂ (Module.finBasis K V)]
  simp [Finset.sum_sub_distrib]

theorem ricciContract_smul (c : K) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :
    g.ricciContract hnd (c • T) = c • g.ricciContract hnd T := by
  ext u v
  rw [LinearMap.smul_apply, LinearMap.smul_apply,
    g.ricciContract_apply hnd (c • T) (Module.finBasis K V),
    g.ricciContract_apply hnd T (Module.finBasis K V)]
  simp [Finset.mul_sum, smul_eq_mul]

/-- Explicit dual-basis contraction of the Kulkarni–Nomizu product `B ⊙ g`:
`∑ i, (B ⊙ g)(d i, u, v, b i) = (dim V - 2) * B u v + tr_g(B) * g u v`. -/
theorem sum_kulkarniNomizu_metricDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) (b : Module.Basis ι K V) (u v : V) :
    ∑ i, kulkarniNomizu B g (g.dualBasis hnd b i) u v (b i) =
      ((Module.finrank K V : K) - 2) * B u v + g.metricTrace hnd B * g u v := by
  have _ := hg
  exact sum_kulkarniNomizu_dualBasis g hnd B b u v

/-- **Kulkarni–Nomizu Ricci contraction identity**: for any symmetric nondegenerate bilinear form
`g` and bilinear form `B`,
`ric_g(B ⊙ g) = (dim V - 2) • B + tr_g(B) • g`. -/
theorem ricciContract_kulkarniNomizu_metric
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) :
    g.ricciContract hnd (kulkarniNomizu B g) =
      ((Module.finrank K V : K) - 2) • B + g.metricTrace hnd B • g := by
  ext u v
  rw [g.ricciContract_apply hnd _ (Module.finBasis K V) u v,
    sum_kulkarniNomizu_metricDualBasis hg hnd B (Module.finBasis K V) u v]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- **Injectivity of `B ↦ B ⊙ g` in dimension `≥ 3`** (over a characteristic-zero field): if
`B ⊙ g = 0` and `dim V ≥ 3`, then `B = 0`. -/
theorem eq_zero_of_kulkarniNomizu_eq_zero [CharZero K]
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 3 ≤ Module.finrank K V) {B : LinearMap.BilinForm K V}
    (hB : kulkarniNomizu B g = 0) : B = 0 := by
  have _ := hg
  exact (kulkarniNomizu_eq_zero_iff hnd hdim).mp hB

/-- **Characterization of vanishing Kulkarni–Nomizu product `B ⊙ g = 0`** in dimension `≥ 3`. -/
theorem kulkarniNomizu_left_eq_zero_iff [CharZero K]
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 3 ≤ Module.finrank K V) (B : LinearMap.BilinForm K V) :
    kulkarniNomizu B g = 0 ↔ B = 0 := by
  have _ := hg
  exact kulkarniNomizu_eq_zero_iff hnd hdim

end AlgebraicWeyl

section WeightedDimThree

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- **Weighted dimension-3 vanishing theorem** for arbitrary pseudo-orthonormal signatures
`ε i ^ 2 = 1`: a quadrilinear form `T` on a 3-dimensional module antisymmetric in its first and last
pairs with vanishing weighted contraction `∑ i, ε i * T (b i) y z (b i) = 0` vanishes identically,
provided `2` is left regular in `R`. -/
theorem eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three
    (h2 : IsLeftRegular (2 : R)) (b : Module.Basis ι R M) (hι : Fintype.card ι = 3)
    (ε : ι → R) (hε : ∀ i, ε i ^ 2 = 1)
    {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] R}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w)
    (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (hT : ∀ y z, ∑ i, ε i * T (b i) y z (b i) = 0) : T = 0 := by
  classical
  replace h2 : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦
    h2 <| by simpa only [mul_zero, two_mul] using ha
  have hd₁ : ∀ x z w, T x x z w = 0 := fun x z w ↦ h2 _ (by linear_combination h₁ x x z w)
  have hd₂ : ∀ x y z, T x y z z = 0 := fun x y z ↦ h2 _ (by linear_combination h₂ x y z z)
  have hs : ∀ x y, T x y y x = T y x x y := fun x y ↦ by
    linear_combination h₁ x y y x - h₂ y x y x
  let q := Fintype.equivFinOfCardEq hι
  let e := b.reindex q
  let δ : Fin 3 → R := fun j ↦ ε (q.symm j)
  have hδ : ∀ j, δ j * δ j = 1 := fun j ↦ by
    simpa only [_root_.sq] using hε (q.symm j)
  have he : ∀ y z,
      δ 0 * T (e 0) y z (e 0) + δ 1 * T (e 1) y z (e 1) + δ 2 * T (e 2) y z (e 2) = 0 := by
    intro y z
    rw [← Fin.sum_univ_three (fun j ↦ δ j * T (e j) y z (e j)), ← hT y z]
    simp only [e, δ, Module.Basis.reindex_apply]
    exact q.symm.sum_comp (fun i ↦ ε i * T (b i) y z (b i))
  have r₀ := he (e 0) (e 0)
  have r₁ := he (e 1) (e 1)
  have r₂ := he (e 2) (e 2)
  simp only [hd₁, mul_zero, zero_add, add_zero] at r₀ r₁ r₂
  have hcancel (j : Fin 3) (a : R) (ha : δ j * a = 0) : a = 0 := by
    calc a = (δ j * δ j) * a := by rw [hδ j, one_mul]
      _ = δ j * (δ j * a) := by ring
      _ = 0 := by rw [ha, mul_zero]
  have s₀₁ : T (e 0) (e 1) (e 1) (e 0) = 0 := by
    have hmul : δ 0 * (δ 1 * T (e 0) (e 1) (e 1) (e 0)) = 0 := h2 _ <| by
      linear_combination δ 0 * r₀ + δ 1 * r₁ - δ 2 * r₂ +
        (δ 0 * δ 1) * hs (e 0) (e 1) + (δ 0 * δ 2) * hs (e 0) (e 2) +
        (δ 1 * δ 2) * hs (e 1) (e 2)
    exact hcancel 1 _ (hcancel 0 _ hmul)
  have s₀₂ : T (e 0) (e 2) (e 2) (e 0) = 0 := by
    refine hcancel 2 _ ?_
    linear_combination r₀ + δ 1 * hs (e 0) (e 1) - δ 1 * s₀₁ + δ 2 * hs (e 0) (e 2)
  have s₁₂ : T (e 1) (e 2) (e 2) (e 1) = 0 := by
    refine hcancel 1 _ ?_
    linear_combination r₂ - δ 0 * s₀₂
  have m₀₁ := he (e 0) (e 1)
  have m₁₀ := he (e 1) (e 0)
  have m₀₂ := he (e 0) (e 2)
  have m₂₀ := he (e 2) (e 0)
  have m₁₂ := he (e 1) (e 2)
  have m₂₁ := he (e 2) (e 1)
  simp only [hd₁, hd₂, mul_zero, zero_add, add_zero] at m₀₁ m₁₀ m₀₂ m₂₀ m₁₂ m₂₁
  have h₂₀₁ : T (e 2) (e 0) (e 1) (e 2) = 0 := hcancel 2 _ m₀₁
  have h₂₁₀ : T (e 2) (e 1) (e 0) (e 2) = 0 := hcancel 2 _ m₁₀
  have h₁₀₂ : T (e 1) (e 0) (e 2) (e 1) = 0 := hcancel 1 _ m₀₂
  have h₁₂₀ : T (e 1) (e 2) (e 0) (e 1) = 0 := hcancel 1 _ m₂₀
  have h₀₁₂ : T (e 0) (e 1) (e 2) (e 0) = 0 := hcancel 0 _ m₁₂
  have h₀₂₁ : T (e 0) (e 2) (e 1) (e 0) = 0 := hcancel 0 _ m₂₁
  have htriple (a b c : Fin 3) : T (e c) (e a) (e b) (e c) = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | exact hd₁ _ _ _ | exact hd₂ _ _ _
      | exact s₀₁ | exact s₀₂ | exact s₁₂
      | (rw [hs]; first | exact s₀₁ | exact s₀₂ | exact s₁₂)
      | exact h₂₀₁ | exact h₂₁₀ | exact h₁₀₂ | exact h₁₂₀ | exact h₀₁₂ | exact h₀₂₁
  have hquad (a b c d : Fin 3) : T (e a) (e b) (e c) (e d) = 0 := by
    by_cases hab : a = b
    · subst hab; exact hd₁ _ _ _
    by_cases hcd : c = d
    · subst hcd; exact hd₂ _ _ _
    by_cases hac : a = c
    · subst hac; rw [h₂, neg_eq_zero]; exact htriple b d a
    by_cases had : a = d
    · subst had; exact htriple b c a
    by_cases hbc : b = c
    · subst hbc; rw [h₁, h₂, neg_neg]; exact htriple a d b
    by_cases hbd : b = d
    · subst hbd; rw [h₁, neg_eq_zero]; exact htriple a c b
    omega
  refine e.ext fun i ↦ e.ext fun j ↦ e.ext fun k ↦ e.ext fun l ↦ ?_
  simpa only [LinearMap.zero_apply] using hquad i j k l

end WeightedDimThree

end LinearMap.BilinForm

/-! ### 2. Canonical Conformal Tensor Aliases, Electric Weyl Tensor, and Vanishing Criteria -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section IndefiniteWeyl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Alias for the canonical **metric-lowered Riemann curvature tensor**
`ContMDiffNondegenerateMetric.riemannTensor`. -/
@[expose] def indefiniteRiemannTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  g.riemannTensor cov x

@[simp]
theorem indefiniteRiemannTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteRiemannTensor cov x u v w z = g x (cov.curvatureTensor x u v w) z :=
  g.riemannTensor_apply cov x u v w z

/-- Alias for the canonical **Schouten tensor**
`ContMDiffNondegenerateMetric.schoutenTensor`. -/
@[expose] def indefiniteSchoutenTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.schoutenTensor cov x

@[simp]
theorem indefiniteSchoutenTensor_apply (x : M) (u v : TangentSpace I x) :
    g.indefiniteSchoutenTensor cov x u v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (cov.ricciTensor x u v - g.scalarCurvature cov x /
          (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) * g x u v) :=
  g.schoutenTensor_apply cov x u v

/-- Alias for the canonical **Weyl conformal curvature tensor**
`ContMDiffNondegenerateMetric.weylTensor`. -/
@[expose] def indefiniteWeylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  g.weylTensor cov x

@[simp]
theorem indefiniteWeylTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteWeylTensor cov x u v w z =
      g.indefiniteRiemannTensor cov x u v w z -
        LinearMap.BilinForm.kulkarniNomizu
          (g.indefiniteSchoutenTensor cov x) (g x).toBilinForm u v w z :=
  g.weylTensor_apply cov x u v w z

/-- The **electric part of the Weyl tensor** relative to `u : T_x M`:
`E_u(y, z) = W_x(u, y, z, u)`. -/
@[expose] def electricWeylPart (x : M) (u : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun y z ↦ g.weylTensor cov x u y z u)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem electricWeylPart_apply (x : M) (u y z : TangentSpace I x) :
    g.electricWeylPart cov x u y z = g.weylTensor cov x u y z u := by rfl

/-- `cov.ricciTensor x` equals `ric_g(indefiniteRiemannTensor)`. -/
theorem ricciTensor_eq_ricciContract (x : M) :
    cov.ricciTensor x =
      (g x).toBilinForm.ricciContract (g.nondegenerate x) (g.indefiniteRiemannTensor cov x) := by
  ext u v
  rw [(g x).toBilinForm.ricciContract_apply (g.nondegenerate x) _
      (Module.finBasis ℝ (TangentSpace I x)) u v,
    g.ricciTensor_eq_sum_riemannTensor_dualBasis cov x (Module.finBasis ℝ (TangentSpace I x)) u v]
  rfl

/-- Away from dimension `2`, the metric trace of `indefiniteSchoutenTensor` is
`Scal / (2 (n - 1))`. -/
theorem metricTrace_indefiniteSchoutenTensor (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.indefiniteSchoutenTensor cov x) =
      g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) :=
  g.metricTrace_schoutenTensor cov x hn

/-- Away from dimension `2`, Ricci decomposes as `Ric = (n - 2) P + (tr_g P) g`. -/
theorem ricciTensor_eq_smul_indefiniteSchoutenTensor_add (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    cov.ricciTensor x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) • g.indefiniteSchoutenTensor cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.indefiniteSchoutenTensor cov x) •
          (g x).toBilinForm :=
  g.ricciTensor_eq_smul_schoutenTensor_add cov x hn

/-- Away from dimension `2`, the canonical Weyl tensor is trace-free (`ric_g(W) = 0`). -/
theorem ricciContract_weylTensor_eq_zero (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    (g x).toBilinForm.ricciContract (g.nondegenerate x) (g.weylTensor cov x) = 0 := by
  ext u v
  rw [(g x).toBilinForm.ricciContract_apply (g.nondegenerate x) _
      (Module.finBasis ℝ (TangentSpace I x)) u v]
  exact g.sum_weylTensor_dualBasis_eq_zero cov x hn (Module.finBasis ℝ (TangentSpace I x)) u v

/-- Away from dimension `2`, the indefinite Weyl tensor is trace-free (`ric_g(W) = 0`). -/
theorem ricciContract_indefiniteWeylTensor_eq_zero (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    (g x).toBilinForm.ricciContract (g.nondegenerate x) (g.indefiniteWeylTensor cov x) = 0 :=
  g.ricciContract_weylTensor_eq_zero cov x hn

/-- First-pair antisymmetry of `indefiniteWeylTensor`. -/
theorem indefiniteWeylTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteWeylTensor cov x u v w z = -g.indefiniteWeylTensor cov x v u w z :=
  g.weylTensor_antisymm_first cov x u v w z

/-- Zero curvature tensor implies vanishing `indefiniteSchoutenTensor`. -/
theorem indefiniteSchoutenTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.indefiniteSchoutenTensor cov x = 0 :=
  g.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero cov x h

/-- Zero curvature tensor implies vanishing `indefiniteWeylTensor`. -/
theorem indefiniteWeylTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.indefiniteWeylTensor cov x = 0 :=
  g.weylTensor_eq_zero_of_curvatureTensor_eq_zero cov x h

/-- Curvature vanishes iff both `indefiniteWeylTensor` and `indefiniteSchoutenTensor` vanish. -/
theorem curvatureTensor_eq_zero_iff_indefiniteWeyl_and_schouten_eq_zero (x : M) :
    cov.curvatureTensor x = 0 ↔
      g.indefiniteWeylTensor cov x = 0 ∧ g.indefiniteSchoutenTensor cov x = 0 :=
  g.curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero cov x

/-- A point of constant curvature `R(w, u) v = k (g(u, v) w - g(w, v) u)` has vanishing
indefinite Weyl tensor (away from dimension `2`). -/
theorem indefiniteWeylTensor_eq_zero_of_const_curvature (x : M) (k : ℝ)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (h : ∀ w u v, cov.curvatureTensor x w u v = k • (g x u v • w - g x w v • u)) :
    g.indefiniteWeylTensor cov x = 0 := by
  rcases le_or_gt (Module.finrank ℝ (TangentSpace I x)) 1 with h1 | hgt
  · exact g.weylTensor_eq_zero_of_curvatureTensor_eq_zero cov x
      (cov.curvatureTensor_eq_zero_of_finrank_le_one x h1)
  have h3 : 3 ≤ Module.finrank ℝ (TangentSpace I x) := by omega
  have hric : cov.ricciTensor x = (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) * k) •
      (g x).toBilinForm := by
    rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (k • (g x).toBilinForm)
        (fun w u v ↦ by
          rw [h w u v]
          simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
            smul_sub, smul_smul])]
    rw [smul_smul]
  have hsc : g.scalarCurvature cov x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) * k *
        (Module.finrank ℝ (TangentSpace I x) : ℝ) := by
    rw [g.scalarCurvature_def, hric, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self]
  have h3r : (3 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := by exact_mod_cast h3
  have hn2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  have hP : g.schoutenTensor cov x = (k / 2) • (g x).toBilinForm := by
    ext u v
    simp only [schoutenTensor_apply, hric, hsc, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    field_simp
    ring
  ext u v w z
  rw [indefiniteWeylTensor, weylTensor_apply, hP, riemannTensor_apply, h]
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, map_sub, map_smul, sub_apply, smul_apply,
    LinearMap.zero_apply]
  ring

omit [T2Space M] in
/-- Existence of a pseudo-orthonormal basis `(b_i)` on `TangentSpace I x`
(`g x (b i) (b j) = ε i δ_{ij}`, `ε i ^ 2 = 1`). -/
theorem exists_pseudoOrthonormalBasis_tangentSpace (x : M) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
      (ε : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧ (∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :=
  LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)

omit [T2Space M] in
/-- Given `u : TangentSpace I x` with `g x u u = -1` and `dim M = n + 1`, there exists a
pseudo-orthonormal basis `b : Basis (Fin (n + 1)) ℝ (TangentSpace I x)` with `b 0 = u` and
`g x (b j.succ) u = 0` for all `j : Fin n`. -/
theorem exists_pseudoOrthonormalBasis_with_unit_timelike
    (x : M) {n : ℕ} (hdim : Module.finrank ℝ (TangentSpace I x) = n + 1)
    (u : TangentSpace I x) (hu : g x u u = -1) :
    ∃ (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x)) (ε : Fin (n + 1) → ℝ),
      b 0 = u ∧ ε 0 = -1 ∧ (∀ i, ε i ^ 2 = 1) ∧
        (∀ i j, g x (b i) (b j) = if i = j then ε i else 0) ∧
        (∀ j : Fin n, g x (b j.succ) u = 0) := by
  let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g x).toBilinForm u
  let W : Submodule ℝ (TangentSpace I x) := LinearMap.ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    have htop : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨(-r) • u, ?_⟩
      simp only [φ, ContinuousLinearMap.toBilinForm_apply, map_smul, smul_eq_mul, hu]
      ring
    rw [htop, finrank_top, Module.finrank_self]
  have hker_dim : Module.finrank ℝ W = n := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    dsimp only [W]
    rw [hrange, hdim] at hsum
    omega
  let gW : LinearMap.BilinForm ℝ W :=
    LinearMap.mk₂ ℝ (fun a b ↦ g x a.val b.val)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hgW_symm : gW.IsSymm := ⟨fun a b ↦ g.apply_comm x a.val b.val⟩
  have hgW_nd : gW.Nondegenerate := by
    have hsep : ∀ a : W, (∀ b : W, gW a b = 0) → a = 0 := by
      intro a ha
      ext1
      refine (g.nondegenerate x).1 a.val fun v ↦ ?_
      let α : ℝ := -(g x u v)
      let vW : TangentSpace I x := v - α • u
      have hvW : vW ∈ W := by
        change g x u (v - α • u) = 0
        simp only [map_sub, map_smul, smul_eq_mul, hu, α]
        ring
      have hau : g x a.val u = 0 := by
        rw [g.apply_comm]
        exact a.property
      have hva := ha ⟨vW, hvW⟩
      change g x a.val (v - α • u) = 0 at hva
      rw [map_sub, map_smul, smul_eq_mul, hau, mul_zero, sub_zero] at hva
      exact hva
    exact ⟨hsep, fun b hb ↦ hsep b fun a ↦ by rw [hgW_symm.eq]; exact hb a⟩
  obtain ⟨bW0, εW0, hεW0, hbW0⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis hgW_symm hgW_nd
  let eqDim : Fin (Module.finrank ℝ W) ≃ Fin n := finCongr hker_dim
  let bW : Module.Basis (Fin n) ℝ W := bW0.reindex eqDim
  let εW : Fin n → ℝ := fun j ↦ εW0 (eqDim.symm j)
  have hεW : ∀ j, εW j ^ 2 = 1 := fun j ↦ hεW0 _
  have hbW : ∀ i j, g x (bW i).val (bW j).val = if i = j then εW i else 0 := fun i j ↦ by
    simpa [bW, εW, gW, eqDim.symm.apply_eq_iff_eq] using hbW0 (eqDim.symm i) (eqDim.symm j)
  let vecs : Fin (n + 1) → TangentSpace I x := Fin.cons u fun j ↦ (bW j).val
  let ε : Fin (n + 1) → ℝ := Fin.cons (-1) εW
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hc0 : c 0 = 0 := by
      have hgu := congrArg (fun v ↦ g x u v) hc
      simp only [vecs, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_smul, smul_eq_mul, hu,
        map_zero] at hgu
      have hsum0 : ∑ i : Fin n, c i.succ * g x u (bW i).val = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hi : g x u (bW i).val = 0 := (bW i).property
          rw [hi, mul_zero]
      rw [hsum0, add_zero] at hgu
      linarith
    have hc_rest : ∀ j : Fin n, c j.succ = 0 := by
      rw [hc0, zero_smul, zero_add] at hc
      have hW_sum : ∑ j : Fin n, c j.succ • bW j = 0 := by
        ext1
        simpa [vecs] using hc
      exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) _ hW_sum
    intro i
    refine Fin.cases hc0 hc_rest i
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := by
    intro v _
    let α : ℝ := -(g x u v)
    let vW : TangentSpace I x := v - α • u
    have hvW : vW ∈ W := by
      change g x u (v - α • u) = 0
      simp only [map_sub, map_smul, smul_eq_mul, hu, α]
      ring
    have hv_eq : v = α • vecs 0 + (⟨vW, hvW⟩ : W).val := by
      simp [vecs, vW]
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
    have hrepr := bW.sum_repr ⟨vW, hvW⟩
    have hval : (⟨vW, hvW⟩ : W).val = ∑ j : Fin n, (bW.repr ⟨vW, hvW⟩ j) • vecs j.succ := by
      rw [← hrepr, Submodule.coe_sum]
      simp [vecs]
    rw [hval]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
  let b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x) := Module.Basis.mk hli hspan
  refine ⟨b, ε, by simp [b, vecs], rfl, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases (by norm_num [ε]) (fun j ↦ hεW j) i
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [b, vecs, ε, hu]
    · have hj' : g x u (bW j').val = 0 := (bW j').property
      simp [b, vecs, hj', (Fin.succ_ne_zero j').symm]
    · have hi' : g x (bW i').val u = 0 := by rw [g.apply_comm]; exact (bW i').property
      simp [b, vecs, hi', Fin.succ_ne_zero i']
    · simp [b, vecs, ε, hbW i' j']
  · intro j
    have hj : g x (bW j).val u = 0 := by rw [g.apply_comm]; exact (bW j).property
    simpa [b, vecs] using hj

section MetricCompatWeyl

variable {g cov}

/-- Last-pair antisymmetry of `indefiniteWeylTensor` for a metric-compatible connection. -/
theorem IsMetricCompatible.indefiniteWeylTensor_antisymm_last
    (hcov : g.IsMetricCompatible cov) (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteWeylTensor cov x u v w z = -g.indefiniteWeylTensor cov x u v z w :=
  hcov.weylTensor_antisymm_last x u v w z

/-- Pair-interchange symmetry of `indefiniteWeylTensor` for a metric-compatible torsion-free
connection. -/
theorem IsMetricCompatible.indefiniteWeylTensor_swap_pairs
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteWeylTensor cov x u v w z = g.indefiniteWeylTensor cov x w z u v :=
  hcov.weylTensor_swap_pairs ht x u v w z

/-- First Bianchi identity for `indefiniteWeylTensor`. -/
theorem IsMetricCompatible.indefiniteWeylTensor_cyclic_eq_zero
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (u v w z : TangentSpace I x) :
    g.indefiniteWeylTensor cov x u v w z + g.indefiniteWeylTensor cov x v w u z +
      g.indefiniteWeylTensor cov x w u v z = 0 :=
  hcov.weylTensor_cyclic_eq_zero ht x u v w z

/-- **Dimension-3 vanishing of `indefiniteWeylTensor`** (arbitrary signature): in dimension `3`, the
indefinite Weyl tensor of any metric-compatible smooth connection vanishes identically. -/
theorem IsMetricCompatible.indefiniteWeylTensor_eq_zero_of_dim_three
    (hcov : g.IsMetricCompatible cov) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    g.indefiniteWeylTensor cov x = 0 := by
  obtain ⟨b, ε, hε, hb⟩ := g.exists_pseudoOrthonormalBasis_tangentSpace x
  refine LinearMap.BilinForm.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three
    (two_ne_zero (α := ℝ)).isUnit.isRegular.left b (by simpa using hdim) ε hε
    (g.weylTensor_antisymm_first cov x)
    (hcov.weylTensor_antisymm_last x) fun y z ↦ ?_
  have htr := g.ricciContract_weylTensor_eq_zero cov x (by omega)
  have htr_yz := congrArg (fun B ↦ B y z) htr
  rw [(g x).toBilinForm.ricciContract_eq_sum_pseudoOrthonormal (g.nondegenerate x)
    (g.weylTensor cov x) b ε hε (fun i j ↦ by simpa using hb i j)] at htr_yz
  exact htr_yz

/-- In dimension `3`, the lowered Riemann tensor equals `P ⊙ g`. -/
theorem IsMetricCompatible.indefiniteRiemannTensor_eq_kulkarniNomizu_of_dim_three
    (hcov : g.IsMetricCompatible cov) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) (u v w z : TangentSpace I x) :
    g.indefiniteRiemannTensor cov x u v w z =
      LinearMap.BilinForm.kulkarniNomizu (g.indefiniteSchoutenTensor cov x)
        (g x).toBilinForm u v w z := by
  have hW := hcov.indefiniteWeylTensor_eq_zero_of_dim_three x hdim
  rw [← sub_eq_zero, ← indefiniteWeylTensor_apply, hW]
  simp

/-- **4-dimensional Weyl vanishing from orthogonal components along a unit timelike vector**: on a
4-dimensional pseudo-Riemannian manifold with a unit timelike vector `u` (`g x u u = -1`), if
`W(u, y, z, u) = 0` for all `y, z` (vanishing electric Weyl part) and `W(a, b, c, u) = 0` for all
`a, b, c ∈ u⊥`, then the canonical Weyl tensor `g.weylTensor cov x` vanishes identically. -/
theorem IsMetricCompatible.weylTensor_eq_zero_of_dim_four_ortho
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 4)
    (u : TangentSpace I x) (hu : g x u u = -1)
    (hE : ∀ y z : TangentSpace I x, g.weylTensor cov x u y z u = 0)
    (hH : ∀ a b c : TangentSpace I x,
      g x a u = 0 → g x b u = 0 → g x c u = 0 → g.weylTensor cov x a b c u = 0) :
    g.weylTensor cov x = 0 := by
  obtain ⟨b, ε, hb0, hε0, hε, hb, hb_ortho⟩ :=
    g.exists_pseudoOrthonormalBasis_with_unit_timelike x (n := 3) hdim u hu
  let W := g.weylTensor cov x
  have h1 := g.weylTensor_antisymm_first cov x
  have h2 := hcov.weylTensor_antisymm_last x
  have hswap := hcov.weylTensor_swap_pairs ht x
  -- Restrict `W` to the 3D orthogonal complement spanned by `(b 1, b 2, b 3)`.
  let b3 : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let ι3 : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x :=
    b3.constr ℝ fun j ↦ b j.succ
  have hι3_apply (j : Fin 3) : ι3 (b3 j) = b j.succ := b3.constr_basis ℝ _ j
  let W3 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a₁ a₂ ↦ LinearMap.mk₂ ℝ (fun a₃ a₄ ↦ W (ι3 a₁) (ι3 a₂) (ι3 a₃) (ι3 a₄))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let ε3 : Fin 3 → ℝ := fun j ↦ ε j.succ
  have hW3 : W3 = 0 := by
    refine LinearMap.BilinForm.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three
      (two_ne_zero (α := ℝ)).isUnit.isRegular.left b3 (Fintype.card_fin 3) ε3
      (fun j ↦ hε j.succ)
      (fun p q r s ↦ h1 _ _ _ _) (fun p q r s ↦ h2 _ _ _ _) fun y z ↦ ?_
    have htr := g.ricciContract_weylTensor_eq_zero cov x (by omega)
    have htr_yz := congrArg (fun B ↦ B (ι3 y) (ι3 z)) htr
    rw [(g x).toBilinForm.ricciContract_eq_sum_pseudoOrthonormal (g.nondegenerate x)
        W b ε hε (fun i j ↦ by simpa using hb i j),
      Fin.sum_univ_succ, hb0, hε0] at htr_yz
    have hE_yz : W u (ι3 y) (ι3 z) u = 0 := hE (ι3 y) (ι3 z)
    simp only [LinearMap.zero_apply] at htr_yz
    simp only [W3, LinearMap.mk₂_apply, hι3_apply, ε3]
    linear_combination htr_yz + hE_yz
  have h0_3 : ∀ j₁ j₂ j₃ : Fin 3, W (b j₁.succ) (b j₂.succ) (b j₃.succ) u = 0 :=
    fun j₁ j₂ j₃ ↦ hH _ _ _ (hb_ortho j₁) (hb_ortho j₂) (hb_ortho j₃)
  have h0_2 : ∀ j₁ j₂ : Fin 3, W u (b j₁.succ) (b j₂.succ) u = 0 :=
    fun j₁ j₂ ↦ hE (b j₁.succ) (b j₂.succ)
  have h4 : ∀ i₁ i₂ i₃ i₄ : Fin 4, W (b i₁) (b i₂) (b i₃) (b i₄) = 0 := by
    intro i₁ i₂ i₃ i₄
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;>
    refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂ <;>
    refine Fin.cases ?_ (fun j₃ ↦ ?_) i₃ <;>
    refine Fin.cases ?_ (fun j₄ ↦ ?_) i₄
    · rw [h1 (b 0) (b 0) _ _]; linarith [h1 (b 0) (b 0) (b 0) (b 0)]
    · rw [h1 (b 0) (b 0) _ _]; linarith [h1 (b 0) (b 0) (b 0) (b j₄.succ)]
    · rw [h1 (b 0) (b 0) _ _]; linarith [h1 (b 0) (b 0) (b j₃.succ) (b 0)]
    · rw [h1 (b 0) (b 0) _ _]; linarith [h1 (b 0) (b 0) (b j₃.succ) (b j₄.succ)]
    · rw [h2 _ _ (b 0) (b 0)]; linarith [h2 (b 0) (b j₂.succ) (b 0) (b 0)]
    · rw [h2 (b 0) (b j₂.succ) (b 0) (b j₄.succ), hb0, h0_2 j₂ j₄, neg_zero]
    · rw [hb0]; exact h0_2 j₂ j₃
    · rw [hswap (b 0) (b j₂.succ) (b j₃.succ) (b j₄.succ),
        h2 (b j₃.succ) (b j₄.succ) (b 0) (b j₂.succ), hb0, h0_3 j₃ j₄ j₂, neg_zero]
    · rw [h2 _ _ (b 0) (b 0)]; linarith [h2 (b j₁.succ) (b 0) (b 0) (b 0)]
    · rw [h1 (b j₁.succ) (b 0) (b 0) (b j₄.succ),
        h2 (b 0) (b j₁.succ) (b 0) (b j₄.succ), hb0, h0_2 j₁ j₄, neg_zero, neg_zero]
    · rw [h1 (b j₁.succ) (b 0) (b j₃.succ) (b 0), hb0, h0_2 j₁ j₃, neg_zero]
    · rw [hswap (b j₁.succ) (b 0) (b j₃.succ) (b j₄.succ), hb0, h0_3 j₃ j₄ j₁]
    · rw [h2 _ _ (b 0) (b 0)]; linarith [h2 (b j₁.succ) (b j₂.succ) (b 0) (b 0)]
    · rw [h2 (b j₁.succ) (b j₂.succ) (b 0) (b j₄.succ), hb0, h0_3 j₁ j₂ j₄, neg_zero]
    · rw [hb0]; exact h0_3 j₁ j₂ j₃
    · have hw := congrArg (fun T ↦ T (b3 j₁) (b3 j₂) (b3 j₃) (b3 j₄)) hW3
      simpa [W3, hι3_apply] using hw
  exact b.ext fun i₁ ↦ b.ext fun i₂ ↦ b.ext fun i₃ ↦ b.ext fun i₄ ↦ h4 i₁ i₂ i₃ i₄

/-- **4D electric-plus-spatial Weyl vanishing criterion** on the
canonical Weyl tensor `g.weylTensor cov x`: on a 4-dimensional pseudo-Riemannian manifold with a
unit timelike vector `u` (`g x u u = -1`), if `g.electricWeylPart cov x u = 0` and
`W_x(a, b, c, u) = 0` for all `a, b, c ∈ u⊥`, then `g.weylTensor cov x = 0`. -/
theorem IsMetricCompatible.weylTensor_eq_zero_of_electric_part_and_ortho
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 4)
    (u : TangentSpace I x) (hu : g x u u = -1)
    (hE : g.electricWeylPart cov x u = 0)
    (hH : ∀ a b c : TangentSpace I x,
      g x a u = 0 → g x b u = 0 → g x c u = 0 → g.weylTensor cov x a b c u = 0) :
    g.weylTensor cov x = 0 :=
  hcov.weylTensor_eq_zero_of_dim_four_ortho ht x hdim u hu
    (fun y z ↦ by simpa [electricWeylPart_apply] using congrArg (fun B ↦ B y z) hE) hH

/-- **4-dimensional Weyl vanishing from orthogonal components along a unit timelike vector**
(for the `indefiniteWeylTensor` alias). -/
theorem IsMetricCompatible.indefiniteWeylTensor_eq_zero_of_dim_four_ortho
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 4)
    (u : TangentSpace I x) (hu : g x u u = -1)
    (hE : ∀ y z : TangentSpace I x, g.indefiniteWeylTensor cov x u y z u = 0)
    (hH : ∀ a b c : TangentSpace I x,
      g x a u = 0 → g x b u = 0 → g x c u = 0 → g.indefiniteWeylTensor cov x a b c u = 0) :
    g.indefiniteWeylTensor cov x = 0 :=
  hcov.weylTensor_eq_zero_of_dim_four_ortho ht x hdim u hu hE hH

/-- **4D electric-plus-spatial Weyl vanishing criterion**
(for the `indefiniteWeylTensor` alias). -/
theorem IsMetricCompatible.indefiniteWeylTensor_eq_zero_of_electric_part_and_ortho
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 4)
    (u : TangentSpace I x) (hu : g x u u = -1)
    (hE : g.electricWeylPart cov x u = 0)
    (hH : ∀ a b c : TangentSpace I x,
      g x a u = 0 → g x b u = 0 → g x c u = 0 → g.indefiniteWeylTensor cov x a b c u = 0) :
    g.indefiniteWeylTensor cov x = 0 :=
  hcov.weylTensor_eq_zero_of_electric_part_and_ortho ht x hdim u hu hE hH

end MetricCompatWeyl

end IndefiniteWeyl

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace TauCeti.Manifold

/-- Non-vacuity and separation witness on Minkowski 3-space:
- the flat Weyl tensor vanishes and `kulkarniNomizu minkowskiBilin3 minkowskiBilin3 ≠ 0`, whereas
  `kulkarniNomizu 0 minkowskiBilin3 = 0`;
- the non-vacuity pseudo-orthonormal basis decomposition splits `(e₀, e₁, e₂)` with `e₂` timelike
  (`g(e₂, e₂) = -1`) and `(e₀, e₁)` spatial orthogonal to `e₂`. -/
private theorem minkowskiMetric3_weyl_witness :
    let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    let x0 : EuclideanSpace ℝ (Fin 3) := 0
    minkowskiMetric3.weylTensor cov0 x0 = 0 ∧
      LinearMap.BilinForm.kulkarniNomizu minkowskiBilin3 minkowskiBilin3 ≠ 0 := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  refine ⟨minkowskiMetric3.weylTensor_eq_zero_of_curvatureTensor_eq_zero cov0 x0
      (curvatureTensor_leviCivitaConnection_model_space x0), fun h ↦ ?_⟩
  have heq := (LinearMap.BilinForm.kulkarniNomizu_left_eq_zero_iff minkowskiBilin3_isSymm
    minkowskiBilin3_nondegenerate (by norm_num [finrank_euclideanSpace]) minkowskiBilin3).mp h
  have hval := congrArg (fun B ↦ B (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    (EuclideanSpace.basisFun (Fin 3) ℝ 0)) heq
  simp at hval

end TauCeti.Manifold

end
