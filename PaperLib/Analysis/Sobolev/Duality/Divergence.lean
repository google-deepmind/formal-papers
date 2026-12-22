module

public import PaperLib.Analysis.Sobolev.Duality.Basic

import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Brezis Divergence Representation of Negative-Order Sobolev Spaces

Norm-preserving Hahn–Banach extension along the Dirichlet jet isometry `W1p0.jetₗᵢ` combined with
finite-dimensional Hilbert-fiber Bochner `L^p` duality yields Brezis's exact isometric divergence
representation of `StrongDual ℝ (W1p0 mu Omega p)` for `1 < p < ∞` on arbitrary open sets and for
`p = 1, q = ∞` on finite-measure open sets, together with pure gradient representation on domains
satisfying a Poincaré inequality (in particular, slab-bounded open sets in `ℝ^{d+1}`).

## Main declarations

- `TauCeti.W1p0.norm_divergencePairing_apply_le`, `TauCeti.W1p0.norm_divergencePairing_le`,
  `TauCeti.W1p0.norm_divergencePairing_le_add_norm`: pointwise and operator-norm bounds on the
  divergence pairing `W1p0.divergencePairing`.
- `TauCeti.W1p0.exists_divergencePairing_eq`, `TauCeti.W1p0.exists_divergencePairing_eq_one`:
  Brezis's exact isometric divergence representations for `1 < p < ∞` on arbitrary open sets and
  for `p = 1, q = ∞` on finite-measure open sets.
- `TauCeti.W1p0.exists_pure_divergence_eq_of_poincare`,
  `TauCeti.W1p0.exists_pure_divergence_eq_of_subset_slab`: pure divergence representation under an
  abstract Poincaré inequality and on slab-bounded domains in `ℝ^{d+1}`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Brezis divergence representation of `W^{-1,q}(Ω, μ)` -/

section DivergenceRepresentation

attribute [local instance] W1p0.instNormedAddCommGroup

section HilbertFiberDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Riesz–Lebesgue representation on `L^p(ν; H)` for `1 ≤ p < ∞` and a real Hilbert fiber `H`,
with exact equality of norms `‖H_fn‖ = ‖Λ‖`. -/
private lemma exists_lp_inner_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [SigmaFinite ν] (hp_top : p ≠ ∞)
    (Λ : StrongDual ℝ (Lp H p ν)) :
    ∃ H_fn : Lp H q ν,
      (∀ W : Lp H p ν, Λ W = ∫ x, ⟪H_fn x, W x⟫_ℝ ∂ν) ∧ ‖H_fn‖ = ‖Λ‖ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  obtain ⟨G, rfl⟩ := TauCeti.bochnerDualMap_surjective (𝕜 := ℝ) (H := H) (p := q) (q := p) hp_top Λ
  let e := (InnerProductSpace.toDual ℝ H).symm
  let eL : StrongDual ℝ H →L[ℝ] H := e.toContinuousLinearEquiv.toContinuousLinearMap
  let H_fn : Lp H q ν := eL.compLp G
  refine ⟨H_fn, fun W ↦ ?_, ?_⟩
  · rw [TauCeti.bochnerDualMap_apply]
    refine integral_congr_ae ?_
    filter_upwards [eL.coeFn_compLp' G] with x hx
    rw [hx]
    exact InnerProductSpace.toDual_symm_apply.symm
  · rw [TauCeti.norm_bochnerDualMap, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable H_fn) (Lp.aestronglyMeasurable G) ?_
    filter_upwards [eL.coeFn_compLp' G] with x hx
    rw [hx]
    exact e.norm_map (G x)

end HilbertFiberDuality

section GeneralDomain

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Pointwise evaluation bound for `W1p0.divergencePairing` in terms of the assembled Euclidean
jet norm `‖assembleJetLp mu Omega q (f₀, F)‖`. -/
theorem W1p0.norm_divergencePairing_apply_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega))
    (v : W1p0 mu Omega p) :
    ‖W1p0.divergencePairing p q (f₀, F) v‖ ≤ ‖assembleJetLp mu Omega q (f₀, F)‖ * ‖v‖ := by
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let H := assembleJetLp mu Omega q (f₀, F)
  let V := W1p0.jetₗᵢ v
  have heq : W1p0.divergencePairing p q (f₀, F) v = ∫ x in Omega, ⟪H x, V x⟫_ℝ ∂mu := by
    rw [W1p0.divergencePairing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_comm]
    rfl
  rw [heq, ← toReal_eNorm, ← W1p0.norm_jetₗᵢ v, Lp.norm_def H, Lp.norm_def V, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top H).ne (Lp.eLpNorm_lt_top V).ne)
    (TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (p := q) (q := p))

/-- Dual operator-norm bound `‖𝒫_{p,q}(f₀, F)‖_{W^{-1,q}} ≤ ‖Φ(f₀, F)‖_{L^q(Ω; ℝ ⊕_2 E)}`. -/
theorem W1p0.norm_divergencePairing_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ‖W1p0.divergencePairing p q (f₀, F)‖ ≤ ‖assembleJetLp mu Omega q (f₀, F)‖ :=
  (W1p0.divergencePairing p q (f₀, F)).opNorm_le_bound
    (norm_nonneg (assembleJetLp mu Omega q (f₀, F)))
    (W1p0.norm_divergencePairing_apply_le p q f₀ F)

/-- Componentwise dual operator-norm bound
`‖𝒫_{p,q}(f₀, F)‖_{W^{-1,q}} ≤ ‖f₀‖_{L^q} + ‖F‖_{L^q}`. -/
theorem W1p0.norm_divergencePairing_le_add_norm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ‖W1p0.divergencePairing p q (f₀, F)‖ ≤ ‖f₀‖ + ‖F‖ :=
  (W1p0.norm_divergencePairing_le p q f₀ F).trans (norm_assembleJetLp_le q f₀ F)

/-- Split an ambient `L^q` jet representing an extension of `T` into `(f₀, F)` with exact jet norm
`‖T‖`. -/
private lemma divergencePairing_of_jet_extension {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (T : StrongDual ℝ (W1p0 mu Omega p))
    (Λ : StrongDual ℝ (Sobolev1JetLp mu Omega p))
    (hΛ_comp : Λ.comp (W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p)).toContinuousLinearMap = T)
    (hΛ_norm : ‖Λ‖ = ‖T‖)
    (H : Sobolev1JetLp mu Omega q)
    (hH_repr : ∀ W : Sobolev1JetLp mu Omega p, Λ W = ∫ x in Omega, ⟪H x, W x⟫_ℝ ∂mu)
    (hH_norm : ‖H‖ = ‖Λ‖) :
    ∃ (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)),
      W1p0.divergencePairing p q (f₀, F) = T ∧
        ‖assembleJetLp mu Omega q (f₀, F)‖ = ‖T‖ ∧
        ‖f₀‖ ≤ ‖T‖ ∧ ‖F‖ ≤ ‖T‖ := by
  let f₀ := Sobolev1JetLp.value H
  let F := Sobolev1JetLp.gradient H
  have h_assem : assembleJetLp mu Omega q (f₀, F) = H := assembleJetLp_value_gradient q H
  have h_pair : W1p0.divergencePairing p q (f₀, F) = T := by
    ext v
    have hv : T v = Λ (W1p0.jetₗᵢ v) := by rw [← hΛ_comp]; rfl
    rw [hv, hH_repr (W1p0.jetₗᵢ v)]
    rw [W1p0.divergencePairing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral, h_assem]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_comm]
    rfl
  exact ⟨f₀, F, h_pair, (congrArg norm h_assem).trans (hH_norm.trans hΛ_norm),
    (Sobolev1JetLp.norm_value_le H).trans_eq (hH_norm.trans hΛ_norm),
    (Sobolev1JetLp.norm_gradient_le H).trans_eq (hH_norm.trans hΛ_norm)⟩

/-- **Brezis exact isometric divergence representation (`1 < p < ∞`).** On an arbitrary open set
`Ω ⊆ E` with additive Haar measure `μ`, every continuous linear functional
`T ∈ StrongDual ℝ (W^{1,p}_0(Ω, μ))` is represented by a pair `(f₀, F) ∈ L^q(Ω) × L^q(Ω; E)` with
exact Euclidean jet norm `‖assembleJetLp (f₀, F)‖ = ‖T‖` and component bounds `‖f₀‖ ≤ ‖T‖`,
`‖F‖ ≤ ‖T‖`. -/
theorem W1p0.exists_divergencePairing_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞)
    (T : StrongDual ℝ (W1p0 mu Omega p)) :
    ∃ (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)),
      W1p0.divergencePairing p q (f₀, F) = T ∧
        ‖assembleJetLp mu Omega q (f₀, F)‖ = ‖T‖ ∧
        ‖f₀‖ ≤ ‖T‖ ∧ ‖F‖ ≤ ‖T‖ := by
  have _ := hp
  obtain ⟨Λ, hΛ_comp, hΛ_norm⟩ :=
    (W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p)).exists_extension_norm_eq T
  obtain ⟨H, hH_repr, hH_norm⟩ := exists_lp_inner_eq (q := q) hp_top Λ
  exact divergencePairing_of_jet_extension T Λ hΛ_comp hΛ_norm H hH_repr hH_norm

/-- **Brezis exact isometric divergence representation (`p = 1, q = ∞`).** On an open set `Ω ⊆ E`
of finite Haar measure (`IsFiniteMeasure (mu.restrict Omega)`), every continuous linear functional
`T ∈ StrongDual ℝ (W^{1,1}_0(Ω, μ))` is represented by `(f₀, F) ∈ L^∞(Ω) × L^∞(Ω; E)` with exact
Euclidean jet norm `‖assembleJetLp (f₀, F)‖ = ‖T‖` and component bounds `‖f₀‖ ≤ ‖T‖`,
`‖F‖ ≤ ‖T‖`. -/
theorem W1p0.exists_divergencePairing_eq_one [IsFiniteMeasure (mu.restrict Omega)]
    (T : StrongDual ℝ (W1p0 mu Omega 1)) :
    ∃ (f₀ : Lp ℝ ∞ (mu.restrict Omega)) (F : Lp E ∞ (mu.restrict Omega)),
      W1p0.divergencePairing 1 ∞ (f₀, F) = T ∧
        ‖assembleJetLp mu Omega ∞ (f₀, F)‖ = ‖T‖ ∧
        ‖f₀‖ ≤ ‖T‖ ∧ ‖F‖ ≤ ‖T‖ := by
  obtain ⟨Λ, hΛ_comp, hΛ_norm⟩ :=
    (W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := 1)).exists_extension_norm_eq T
  obtain ⟨H, hH_repr, hH_norm⟩ := exists_lp_inner_eq (p := 1) (q := ∞) ENNReal.one_ne_top Λ
  exact divergencePairing_of_jet_extension T Λ hΛ_comp hΛ_norm H hH_repr hH_norm

end GeneralDomain

section SlabPureDivergence

/-- Hahn–Banach lifting of a continuous linear functional along a continuous linear map bounded
below in seminorm (`‖v‖ ≤ C * ‖D v‖`). -/
private lemma exists_dual_comp_eq_of_norm_le {V W : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : V →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C) (hD : ∀ v : V, ‖v‖ ≤ C * ‖D v‖)
    (T : StrongDual ℝ V) :
    ∃ Λ : StrongDual ℝ W, (∀ v : V, Λ (D v) = T v) ∧ ‖Λ‖ ≤ C * ‖T‖ := by
  have hker : LinearMap.ker D.toLinearMap ≤ LinearMap.ker T.toLinearMap := by
    intro v hv
    have hv0 : ‖v‖ ≤ 0 := by
      have h := hD v
      have hDv : D v = 0 := hv
      simpa [hDv] using h
    have hTv0 : ‖T v‖ ≤ 0 :=
      (T.le_opNorm v).trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg T) hv0)
    exact norm_le_zero_iff.mp hTv0
  let f₀_lin : D.toLinearMap.range →ₗ[ℝ] ℝ :=
    ((LinearMap.ker D.toLinearMap).liftQ T.toLinearMap hker).comp
      D.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf₀_apply : ∀ v : V, f₀_lin ⟨D.toLinearMap v, v, rfl⟩ = T v := by
    intro v
    have hq : D.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk v) =
        ⟨D.toLinearMap v, v, rfl⟩ := rfl
    change ((LinearMap.ker D.toLinearMap).liftQ T.toLinearMap hker)
      (D.toLinearMap.quotKerEquivRange.symm ⟨D.toLinearMap v, v, rfl⟩) = T v
    rw [← hq, LinearEquiv.symm_apply_apply]
    rfl
  have hf₀_bound : ∀ y : D.toLinearMap.range, ‖f₀_lin y‖ ≤ (C * ‖T‖) * ‖y‖ := by
    rintro ⟨_, v, rfl⟩
    have hy_norm : ‖(⟨D.toLinearMap v, v, rfl⟩ : D.toLinearMap.range)‖ = ‖D v‖ := rfl
    rw [hf₀_apply v, hy_norm]
    calc ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
      _ ≤ ‖T‖ * (C * ‖D v‖) := mul_le_mul_of_nonneg_left (hD v) (norm_nonneg T)
      _ = (C * ‖T‖) * ‖D v‖ := by ring
  let f₀ : StrongDual ℝ D.toLinearMap.range :=
    f₀_lin.mkContinuous (C * ‖T‖) hf₀_bound
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq D.toLinearMap.range f₀
  refine ⟨Λ, fun v ↦ ?_, hΛ_norm.le.trans
    (f₀_lin.mkContinuous_norm_le (mul_nonneg hC (norm_nonneg T)) hf₀_bound)⟩
  have hv : Λ (D v) = f₀_lin ⟨D.toLinearMap v, v, rfl⟩ := hΛ_ext ⟨D.toLinearMap v, v, rfl⟩
  exact hv.trans (hf₀_apply v)

private lemma real_add_le_one_add_mul {x y A : ℝ} (hxy : x ≤ A * y) :
    x + y ≤ (1 + A) * y := by
  linarith

/-- **Pure divergence representation under a Poincaré inequality.** Whenever `W^{1,p}_0(Ω, μ)`
(`1 < p < ∞`) satisfies `‖v‖_{L^p} ≤ P ‖∇v‖_{L^p}` (`0 ≤ P`), every
`T ∈ StrongDual ℝ (W^{1,p}_0(Ω, μ))` admits `G ∈ L^q(Ω, μ; E)` such that
`T v = ∫_Ω ⟪G(x), ∇v(x)⟫ dμ(x)` for all `v ∈ W^{1,p}_0(Ω, μ)` and `‖G‖_{L^q} ≤ (1 + P) ‖T‖`. -/
theorem W1p0.exists_pure_divergence_eq_of_poincare
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ v : W1p0 mu Omega p,
      ‖W1p.value (v : W1p mu Omega p)‖ ≤ P * ‖W1p.gradient (v : W1p mu Omega p)‖)
    (T : StrongDual ℝ (W1p0 mu Omega p)) :
    ∃ G : Lp E q (mu.restrict Omega),
      (∀ v : W1p0 mu Omega p,
        T v = ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) ∧
        ‖G‖ ≤ (1 + P) * ‖T‖ := by
  have hgrad_bound : ∀ v : W1p0 mu Omega p,
      ‖v‖ ≤ (1 + P) * ‖W1p0.gradientL v‖ := by
    intro v
    rw [W1p0.gradientL_apply, ← Submodule.norm_coe]
    exact (W1p.norm_le_norm_value_add_norm_gradient _).trans (real_add_le_one_add_mul (hpoinc v))
  have _ := hp
  obtain ⟨Λ, hΛ_app, hΛ_norm⟩ :=
    exists_dual_comp_eq_of_norm_le W1p0.gradientL (add_nonneg zero_le_one hP) hgrad_bound T
  obtain ⟨G, hG_repr, hG_norm⟩ := exists_lp_inner_eq (q := q) hp_top Λ
  refine ⟨G, fun v ↦ ?_, hG_norm.le.trans hΛ_norm⟩
  rw [← hΛ_app v, W1p0.gradientL_apply]
  exact hG_repr (W1p.gradient (v : W1p mu Omega p))

/-- **Pure divergence representation on slab-bounded domains.** For `1 < p < ∞` with Hölder
conjugate `q` and an open set `Ω ⊆ ℝ^{d+1}` contained in a slab `{x | x i ∈ [a, b]}` (for any
`a, b ∈ ℝ`), every `T ∈ StrongDual ℝ (W^{1,p}_0(Ω))` admits `G ∈ L^q(Ω; ℝ^{d+1})` satisfying
`T v = ∫_Ω ⟪G(x), ∇v(x)⟫ dx` for all `v ∈ W^{1,p}_0(Ω)` and `‖G‖_{L^q} ≤ (1 + max(b - a, 0)) ‖T‖`.
When `a ≤ b`, this equals `(1 + (b - a)) ‖T‖`. -/
theorem W1p0.exists_pure_divergence_eq_of_subset_slab {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (T : StrongDual ℝ (W1p0 volume Omega p)) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin (d + 1))) q (volume.restrict Omega),
      (∀ v : W1p0 volume Omega p,
        T v = ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega p) x⟫_ℝ ∂volume) ∧
        ‖G‖ ≤ (1 + max (b - a) 0) * ‖T‖ :=
  W1p0.exists_pure_divergence_eq_of_poincare hp hp_top (le_max_right _ _)
    (fun v ↦ (W1p.norm_value_le_mul_norm_gradient_of_subset_slab hOmega v.property).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    T

end SlabPureDivergence

end DivergenceRepresentation

end TauCeti
