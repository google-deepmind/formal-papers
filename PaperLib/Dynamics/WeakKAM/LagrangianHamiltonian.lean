module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Fiberwise Convex Superlinear Lagrangians and Hamiltonians on Bundles

This module develops continuous fiberwise convex superlinear Lagrangians on `TangentBundle I M`
and Hamiltonians on `CotangentBundle I M` over a finite-dimensional Riemannian manifold `M`,
together with their Fenchel conjugates, Young–Fenchel duality, continuity, preservation of
convexity and superlinearity, Fenchel–Moreau biconjugation via Hahn–Banach epigraph separation,
and sublevel coercivity bounds.

## Main declarations

- `Dynamics.IsFiberConvexLagrangian`, `Dynamics.IsFiberSuperlinearLagrangian`,
  `Dynamics.IsFiberConvexHamiltonian`, `Dynamics.IsFiberSuperlinearHamiltonian`: fiberwise
  convexity and uniform superlinearity predicates with affine lower-bound characterizations.
- `Dynamics.fenchelHamiltonian`, `Dynamics.fenchelLagrangianBundle`: fiberwise Legendre–Fenchel
  conjugates between `TangentBundle I M` and `CotangentBundle I M`.
- `Dynamics.apply_le_fenchelHamiltonian_add`, `Dynamics.apply_le_fenchelLagrangianBundle_add`,
  `Dynamics.exists_eq_add_fenchelHamiltonian`, `Dynamics.exists_eq_add_fenchelLagrangianBundle`:
  Young–Fenchel inequalities and coercive fiber attainment.
- `Dynamics.continuous_fenchelHamiltonian`, `Dynamics.continuous_fenchelLagrangianBundle`,
  `Dynamics.isFiberConvexHamiltonian_fenchelHamiltonian`,
  `Dynamics.isFiberSuperlinearHamiltonian_fenchelHamiltonian`,
  `Dynamics.isFiberConvexLagrangian_fenchelLagrangianBundle`,
  `Dynamics.isFiberSuperlinearLagrangian_fenchelLagrangianBundle`: continuity and preservation.
- `Dynamics.fenchelLagrangianBundle_fenchelHamiltonian`,
  `Dynamics.fenchelHamiltonian_fenchelLagrangianBundle`: Fenchel–Moreau biconjugation.
- `Dynamics.coercivityBound`, `Dynamics.bddAbove_norm_setOf_le`,
  `Dynamics.norm_le_coercivityBound`: sublevel coercivity bounds on `CotangentBundle I M`.
-/

@[expose] public section

namespace Dynamics

open Bundle Set Filter TauCeti
open scoped Manifold Topology

/-! ### Helper lemmas on bundle compactness and convexity -/

section Helpers

private lemma convexOn_half_norm_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ConvexOn ℝ Set.univ (fun v : F ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  have hconv : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      rw [← one_mul (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2), ← hab]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma not_convexOn_neg_norm_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] : ¬ ConvexOn ℝ Set.univ (fun v : F ↦ -(‖v‖ ^ 2)) := fun hconv ↦ by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have h := hconv.2 (Set.mem_univ v₀) (Set.mem_univ (-v₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • (-v₀) = 0 by rw [smul_neg, add_neg_cancel]] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    norm_neg, smul_eq_mul] at h
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv₀)]

private lemma isCompact_cotangentBundle_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] (r : ℝ) :
    IsCompact {z : CotangentBundle I M | ‖z.snd‖ ≤ r} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  convert (isCompact_univ (X := M)).norm_le_bundle_of_continuous (F := E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) TauCeti.CotangentBundle.continuous_norm_snd
    (fun x ↦ ?_) r using 1
  · ext; simp
  · set e := trivializationAt E (TangentSpace I) x
    obtain ⟨C, -, hC⟩ :=
      eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x
    refine ⟨C, ?_⟩
    filter_upwards [hC, e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)]
      with y hy hyb p
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simpa [e] using hyb),
      mul_comm]
    simp only [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))

private lemma isCompact_tangentBundle_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] (r : ℝ) :
    IsCompact {z : TangentBundle I M | ‖z.snd‖ ≤ r} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  convert (isCompact_univ (X := M)).norm_le_bundle (F := E)
    (E := fun x : M ↦ TangentSpace I x) r using 1
  ext; simp

end Helpers

/-! ### Fiberwise convexity and superlinearity predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- A Lagrangian `L : TangentBundle I M → ℝ` is **fiberwise convex** if on every tangent fiber
`TangentSpace I x`, `v ↦ L (TotalSpace.mk' E x v)` is convex on `Set.univ`. -/
def IsFiberConvexLagrangian (L : TangentBundle I M → ℝ) : Prop :=
  ∀ x : M, ConvexOn ℝ Set.univ (fun v : TangentSpace I x ↦ L (TotalSpace.mk' E x v))

/-- Definitional equality for `Dynamics.IsFiberConvexLagrangian`. -/
lemma isFiberConvexLagrangian_def (L : TangentBundle I M → ℝ) :
    IsFiberConvexLagrangian I L =
      (∀ x : M, ConvexOn ℝ Set.univ (fun v : TangentSpace I x ↦ L (TotalSpace.mk' E x v))) := rfl

/-- Unfolding characterization of `Dynamics.IsFiberConvexLagrangian`. -/
@[simp, grind =]
lemma isFiberConvexLagrangian_iff {L : TangentBundle I M → ℝ} :
    IsFiberConvexLagrangian I L ↔
      ∀ x : M, ConvexOn ℝ Set.univ (fun v : TangentSpace I x ↦ L (TotalSpace.mk' E x v)) :=
  Iff.rfl

/-- A Hamiltonian `H : CotangentBundle I M → ℝ` is **fiberwise convex** if on every cotangent fiber
`TangentSpace I x →L[ℝ] ℝ`, `p ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x p)` is convex on `Set.univ`. -/
def IsFiberConvexHamiltonian (H : CotangentBundle I M → ℝ) : Prop :=
  ∀ x : M, ConvexOn ℝ Set.univ
    (fun p : TangentSpace I x →L[ℝ] ℝ ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x p))

/-- Definitional equality for `Dynamics.IsFiberConvexHamiltonian`. -/
lemma isFiberConvexHamiltonian_def (H : CotangentBundle I M → ℝ) :
    IsFiberConvexHamiltonian I H =
      (∀ x : M, ConvexOn ℝ Set.univ
        (fun p : TangentSpace I x →L[ℝ] ℝ ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x p))) := rfl

/-- Unfolding characterization of `Dynamics.IsFiberConvexHamiltonian`. -/
@[simp, grind =]
lemma isFiberConvexHamiltonian_iff {H : CotangentBundle I M → ℝ} :
    IsFiberConvexHamiltonian I H ↔
      ∀ x : M, ConvexOn ℝ Set.univ
        (fun p : TangentSpace I x →L[ℝ] ℝ ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x p)) := Iff.rfl

end Predicates

section RiemannianPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Lagrangian `L : TangentBundle I M → ℝ` is **fiberwise superlinear** if for every slope
`K : ℝ` there exists `R > 0` such that `K * ‖z.2‖ ≤ L z` whenever `R ≤ ‖z.2‖`. -/
def IsFiberSuperlinearLagrangian (L : TangentBundle I M → ℝ) : Prop :=
  ∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : TangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ L z

/-- Definitional equality for `Dynamics.IsFiberSuperlinearLagrangian`. -/
lemma isFiberSuperlinearLagrangian_def (L : TangentBundle I M → ℝ) :
    IsFiberSuperlinearLagrangian I L =
      (∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : TangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ L z) := rfl

/-- Unfolding characterization of `Dynamics.IsFiberSuperlinearLagrangian`. -/
@[simp, grind =]
lemma isFiberSuperlinearLagrangian_iff {L : TangentBundle I M → ℝ} :
    IsFiberSuperlinearLagrangian I L ↔
      ∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : TangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ L z := Iff.rfl

/-- A Hamiltonian `H : CotangentBundle I M → ℝ` is **fiberwise superlinear** if for every slope
`K : ℝ` there exists `R > 0` such that `K * ‖z.2‖ ≤ H z` whenever `R ≤ ‖z.2‖`. -/
def IsFiberSuperlinearHamiltonian (H : CotangentBundle I M → ℝ) : Prop :=
  ∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : CotangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ H z

/-- Definitional equality for `Dynamics.IsFiberSuperlinearHamiltonian`. -/
lemma isFiberSuperlinearHamiltonian_def (H : CotangentBundle I M → ℝ) :
    IsFiberSuperlinearHamiltonian I H =
      (∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : CotangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ H z) := rfl

/-- Unfolding characterization of `Dynamics.IsFiberSuperlinearHamiltonian`. -/
@[simp, grind =]
lemma isFiberSuperlinearHamiltonian_iff {H : CotangentBundle I M → ℝ} :
    IsFiberSuperlinearHamiltonian I H ↔
      ∀ K : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : CotangentBundle I M, R ≤ ‖z.snd‖ → K * ‖z.snd‖ ≤ H z :=
        Iff.rfl

variable {I}

/-- Global affine lower bounds of all nonnegative slopes imply fiberwise superlinearity of a
Lagrangian. -/
theorem IsFiberSuperlinearLagrangian.of_exists_bound {L : TangentBundle I M → ℝ}
    (h : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ z : TangentBundle I M, K * ‖z.snd‖ - C ≤ L z) :
    IsFiberSuperlinearLagrangian I L := fun K ↦ by
  obtain ⟨C, hC⟩ := h (max K 0 + 1) (by linarith [le_max_right K 0])
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ ?_⟩
  nlinarith [hC z, (le_max_left 1 C).trans hz, (le_max_right 1 C).trans hz, le_max_left K 0]

/-- Global affine lower bounds of all nonnegative slopes imply fiberwise superlinearity of a
Hamiltonian. -/
theorem IsFiberSuperlinearHamiltonian.of_exists_bound {H : CotangentBundle I M → ℝ}
    (h : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ z : CotangentBundle I M, K * ‖z.snd‖ - C ≤ H z) :
    IsFiberSuperlinearHamiltonian I H := fun K ↦ by
  obtain ⟨C, hC⟩ := h (max K 0 + 1) (by linarith [le_max_right K 0])
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ ?_⟩
  nlinarith [hC z, (le_max_left 1 C).trans hz, (le_max_right 1 C).trans hz, le_max_left K 0]

section CompactBounds

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- A continuous fiberwise superlinear Lagrangian on a compact manifold admits a global affine
lower bound for every slope `K : ℝ`. -/
theorem IsFiberSuperlinearLagrangian.exists_bound {L : TangentBundle I M → ℝ}
    (hL_sup : IsFiberSuperlinearLagrangian I L) (hL_cont : Continuous L) (K : ℝ) :
    ∃ C : ℝ, ∀ z : TangentBundle I M, K * ‖z.snd‖ - C ≤ L z := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun z ↦ (hM.false z.proj).elim⟩
  · obtain ⟨R, hR, htail⟩ := hL_sup K
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
    have hcont : Continuous (fun z : TangentBundle I M ↦ K * ‖z.snd‖ - L z) :=
      (continuous_const.mul (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))).sub
        hL_cont
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_tangentBundle_norm_le (I := I) (M := M) R).exists_isMaxOn
      ⟨TotalSpace.mk' E x₀ 0, by simp [hR.le]⟩ hcont.continuousOn
    refine ⟨max 0 (K * ‖z₀.snd‖ - L z₀), fun z ↦ ?_⟩
    by_cases hz : ‖z.snd‖ ≤ R
    · have hle : K * ‖z.snd‖ - L z ≤ K * ‖z₀.snd‖ - L z₀ := hz₀ (by simpa using hz)
      linarith [le_max_right (0 : ℝ) (K * ‖z₀.snd‖ - L z₀)]
    · linarith [htail z (le_of_not_ge hz), le_max_left (0 : ℝ) (K * ‖z₀.snd‖ - L z₀)]

/-- Characterization of fiberwise superlinearity for a continuous Lagrangian on a compact manifold
by global affine lower bounds of every nonnegative slope. -/
theorem isFiberSuperlinearLagrangian_iff_exists_bound {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) :
    IsFiberSuperlinearLagrangian I L ↔
      ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ z : TangentBundle I M, K * ‖z.snd‖ - C ≤ L z :=
  ⟨fun hL_sup K _ ↦ hL_sup.exists_bound hL_cont K, IsFiberSuperlinearLagrangian.of_exists_bound⟩

/-- A continuous fiberwise superlinear Lagrangian on a compact manifold is globally bounded
below. -/
theorem IsFiberSuperlinearLagrangian.exists_lower_bound {L : TangentBundle I M → ℝ}
    (hL_sup : IsFiberSuperlinearLagrangian I L) (hL_cont : Continuous L) :
    ∃ C : ℝ, ∀ z : TangentBundle I M, C ≤ L z := by
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont 0
  exact ⟨-C, fun z ↦ by simpa using hC z⟩

/-- A continuous fiberwise superlinear Hamiltonian on a compact manifold admits a global affine
lower bound for every slope `K : ℝ`. -/
theorem IsFiberSuperlinearHamiltonian.exists_bound {H : CotangentBundle I M → ℝ}
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (hH_cont : Continuous H) (K : ℝ) :
    ∃ C : ℝ, ∀ z : CotangentBundle I M, K * ‖z.snd‖ - C ≤ H z := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun z ↦ (hM.false z.proj).elim⟩
  · obtain ⟨R, hR, htail⟩ := hH_sup K
    have hcont : Continuous (fun z : CotangentBundle I M ↦ K * ‖z.snd‖ - H z) :=
      (continuous_const.mul (TauCeti.CotangentBundle.continuous_norm_snd (I := I) (M := M))).sub
        hH_cont
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_cotangentBundle_norm_le (I := I) (M := M) R).exists_isMaxOn
      ⟨TotalSpace.mk' (E →L[ℝ] ℝ) x₀ 0, by simp [hR.le]⟩ hcont.continuousOn
    refine ⟨max 0 (K * ‖z₀.snd‖ - H z₀), fun z ↦ ?_⟩
    by_cases hz : ‖z.snd‖ ≤ R
    · have hle : K * ‖z.snd‖ - H z ≤ K * ‖z₀.snd‖ - H z₀ := hz₀ (by simpa using hz)
      linarith [le_max_right (0 : ℝ) (K * ‖z₀.snd‖ - H z₀)]
    · linarith [htail z (le_of_not_ge hz), le_max_left (0 : ℝ) (K * ‖z₀.snd‖ - H z₀)]

/-- Characterization of fiberwise superlinearity for a continuous Hamiltonian on a compact manifold
by global affine lower bounds of every nonnegative slope. -/
theorem isFiberSuperlinearHamiltonian_iff_exists_bound {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) :
    IsFiberSuperlinearHamiltonian I H ↔
      ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ z : CotangentBundle I M, K * ‖z.snd‖ - C ≤ H z :=
  ⟨fun hH_sup K _ ↦ hH_sup.exists_bound hH_cont K, IsFiberSuperlinearHamiltonian.of_exists_bound⟩

/-- A continuous fiberwise superlinear Hamiltonian on a compact manifold is globally bounded
below. -/
theorem IsFiberSuperlinearHamiltonian.exists_lower_bound {H : CotangentBundle I M → ℝ}
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (hH_cont : Continuous H) :
    ∃ C : ℝ, ∀ z : CotangentBundle I M, C ≤ H z := by
  obtain ⟨C, hC⟩ := hH_sup.exists_bound hH_cont 0
  exact ⟨-C, fun z ↦ by simpa using hC z⟩

end CompactBounds

variable (I)

/-- Positive witness: `z ↦ (1 / 2) * ‖z.2‖ ^ 2` is fiberwise convex on `TangentBundle I M`. -/
theorem isFiberConvexLagrangian_half_norm_sq :
    IsFiberConvexLagrangian I (fun z : TangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :=
  fun _ ↦ convexOn_half_norm_sq

/-- Negative witness: on any nonempty manifold of positive dimension, `z ↦ -‖z.2‖ ^ 2` is not
fiberwise convex on `TangentBundle I M`. -/
theorem not_isFiberConvexLagrangian_neg_norm_sq [Nonempty M] [Nontrivial E] :
    ¬ IsFiberConvexLagrangian I (fun z : TangentBundle I M ↦ -(‖z.snd‖ ^ 2)) := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  have _ : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  exact not_convexOn_neg_norm_sq (h x)

/-- Positive witness: `z ↦ (1 / 2) * ‖z.2‖ ^ 2` is fiberwise superlinear on
`TangentBundle I M`. -/
theorem isFiberSuperlinearLagrangian_half_norm_sq :
    IsFiberSuperlinearLagrangian I (fun z : TangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :=
  fun K ↦ ⟨max 1 (2 * K), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ by
    nlinarith [norm_nonneg z.snd, le_trans (le_max_right 1 (2 * K)) hz]⟩

/-- Negative witness: on any nonempty manifold of positive dimension, the zero Lagrangian is not
fiberwise superlinear. -/
theorem not_isFiberSuperlinearLagrangian_zero [Nonempty M] [Nontrivial E] :
    ¬ IsFiberSuperlinearLagrangian I (fun _ : TangentBundle I M ↦ (0 : ℝ)) := fun hsup ↦ by
  obtain ⟨R, hR, htail⟩ := hsup 1
  obtain ⟨x⟩ := ‹Nonempty M›
  have _ : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I x)
  have hv_norm : ‖(R / ‖v₀‖) • v₀‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg v₀)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
  have hle := htail (TotalSpace.mk' E x ((R / ‖v₀‖) • v₀)) hv_norm.ge
  dsimp only at hle; rw [hv_norm, one_mul] at hle; linarith

/-- Positive witness: `z ↦ (1 / 2) * ‖z.2‖ ^ 2` is fiberwise convex on `CotangentBundle I M`. -/
theorem isFiberConvexHamiltonian_half_norm_sq :
    IsFiberConvexHamiltonian I (fun z : CotangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :=
  fun _ ↦ convexOn_half_norm_sq

/-- Negative witness: on any nonempty manifold of positive dimension, `z ↦ -‖z.2‖ ^ 2` is not
fiberwise convex on `CotangentBundle I M`. -/
theorem not_isFiberConvexHamiltonian_neg_norm_sq [Nonempty M] [Nontrivial E] :
    ¬ IsFiberConvexHamiltonian I (fun z : CotangentBundle I M ↦ -(‖z.snd‖ ^ 2)) := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  have _ : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨p₀, hp₀, _⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
  have _ : Nontrivial (TangentSpace I x →L[ℝ] ℝ) :=
    ⟨⟨p₀, 0, fun h0 ↦ by rw [h0, norm_zero] at hp₀; exact zero_ne_one hp₀⟩⟩
  exact not_convexOn_neg_norm_sq (h x)

/-- Positive witness: `z ↦ (1 / 2) * ‖z.2‖ ^ 2` is fiberwise superlinear on
`CotangentBundle I M`. -/
theorem isFiberSuperlinearHamiltonian_half_norm_sq :
    IsFiberSuperlinearHamiltonian I (fun z : CotangentBundle I M ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2) :=
  fun K ↦ ⟨max 1 (2 * K), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ by
    nlinarith [norm_nonneg z.snd, le_trans (le_max_right 1 (2 * K)) hz]⟩

/-- Negative witness: on any nonempty manifold of positive dimension, the zero Hamiltonian is not
fiberwise superlinear. -/
theorem not_isFiberSuperlinearHamiltonian_zero [Nonempty M] [Nontrivial E] :
    ¬ IsFiberSuperlinearHamiltonian I (fun _ : CotangentBundle I M ↦ (0 : ℝ)) := fun hsup ↦ by
  obtain ⟨R, hR, htail⟩ := hsup 1
  obtain ⟨x⟩ := ‹Nonempty M›
  have _ : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨p₀, hp₀, _⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
  have hp_norm : ‖R • p₀‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hp₀, mul_one]
  have hle := htail (TotalSpace.mk' (E →L[ℝ] ℝ) x (R • p₀)) hp_norm.ge
  dsimp only at hle; rw [hp_norm, one_mul] at hle; linarith

end RiemannianPredicates

section EuclideanWitnesses

/-- Concrete positive and negative witnesses for `Dynamics.IsFiberConvexLagrangian` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isFiberConvexLagrangian_and_not_euclidean :
    ∃ L₁ L₂ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ,
      IsFiberConvexLagrangian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L₁ ∧
        ¬ IsFiberConvexLagrangian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L₂ :=
  ⟨fun z ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2, fun z ↦ -(‖z.snd‖ ^ 2),
    isFiberConvexLagrangian_half_norm_sq _, not_isFiberConvexLagrangian_neg_norm_sq _⟩

/-- Concrete positive and negative witnesses for `Dynamics.IsFiberSuperlinearLagrangian` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isFiberSuperlinearLagrangian_and_not_euclidean :
    ∃ L₁ L₂ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ,
      IsFiberSuperlinearLagrangian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L₁ ∧
        ¬ IsFiberSuperlinearLagrangian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) L₂ :=
  ⟨fun z ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2, fun _ ↦ 0,
    isFiberSuperlinearLagrangian_half_norm_sq _, not_isFiberSuperlinearLagrangian_zero _⟩

/-- Concrete positive and negative witnesses for `Dynamics.IsFiberConvexHamiltonian` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isFiberConvexHamiltonian_and_not_euclidean :
    ∃ H₁ H₂ : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ,
      IsFiberConvexHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) H₁ ∧
        ¬ IsFiberConvexHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) H₂ :=
  ⟨fun z ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2, fun z ↦ -(‖z.snd‖ ^ 2),
    isFiberConvexHamiltonian_half_norm_sq _, not_isFiberConvexHamiltonian_neg_norm_sq _⟩

/-- Concrete positive and negative witnesses for `Dynamics.IsFiberSuperlinearHamiltonian` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isFiberSuperlinearHamiltonian_and_not_euclidean :
    ∃ H₁ H₂ : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ,
      IsFiberSuperlinearHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) H₁ ∧
        ¬ IsFiberSuperlinearHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) H₂ :=
  ⟨fun z ↦ (1 / 2 : ℝ) * ‖z.snd‖ ^ 2, fun _ ↦ 0,
    isFiberSuperlinearHamiltonian_half_norm_sq _, not_isFiberSuperlinearHamiltonian_zero _⟩

end EuclideanWitnesses

/-! ### Fenchel conjugates and Young–Fenchel duality -/

section FenchelConjugates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- The **Fenchel Hamiltonian** associated to a Lagrangian `L : TangentBundle I M → ℝ`:
`H*(x, p) = sup_{v ∈ T_x M} (p v - L (x, v))`. -/
noncomputable def fenchelHamiltonian (L : TangentBundle I M → ℝ) (z : CotangentBundle I M) : ℝ :=
  sSup (Set.range fun v : TangentSpace I z.proj ↦ z.snd v - L (TotalSpace.mk' E z.proj v))

/-- Definitional equality for `Dynamics.fenchelHamiltonian`. -/
lemma fenchelHamiltonian_def (L : TangentBundle I M → ℝ) :
    fenchelHamiltonian I L = fun z ↦
      sSup (Set.range fun v : TangentSpace I z.proj ↦ z.snd v - L (TotalSpace.mk' E z.proj v)) :=
        rfl

/-- Pointwise evaluation of `Dynamics.fenchelHamiltonian`. -/
@[simp, grind =]
lemma fenchelHamiltonian_apply (L : TangentBundle I M → ℝ) (z : CotangentBundle I M) :
    fenchelHamiltonian I L z =
      sSup (Set.range fun v : TangentSpace I z.proj ↦ z.snd v - L (TotalSpace.mk' E z.proj v)) :=
        rfl

/-- The **Fenchel Lagrangian** associated to a Hamiltonian `H : CotangentBundle I M → ℝ`:
`L*(x, v) = sup_{p ∈ T*_x M} (p v - H (x, p))`. -/
noncomputable def fenchelLagrangianBundle (H : CotangentBundle I M → ℝ)
    (z : TangentBundle I M) : ℝ :=
  sSup (Set.range fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
    p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p))

/-- Definitional equality for `Dynamics.fenchelLagrangianBundle`. -/
lemma fenchelLagrangianBundle_def (H : CotangentBundle I M → ℝ) :
    fenchelLagrangianBundle I H = fun z ↦
      sSup (Set.range fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
        p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p)) := rfl

/-- Pointwise evaluation of `Dynamics.fenchelLagrangianBundle`. -/
@[simp, grind =]
lemma fenchelLagrangianBundle_apply (H : CotangentBundle I M → ℝ) (z : TangentBundle I M) :
    fenchelLagrangianBundle I H z =
      sSup (Set.range fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
        p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p)) := rfl

end FenchelConjugates

section YoungFenchel

private lemma exists_max_of_coercive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : F → ℝ} (hg : Continuous g)
    {R : ℝ} (hR : 0 < R) (htail : ∀ w : F, R ≤ ‖w‖ → g w ≤ -‖w‖) :
    ∃ w₀ : F, ∀ w : F, g w ≤ g w₀ := by
  let _ : ProperSpace F := FiniteDimensional.proper ℝ F
  set R' : ℝ := max R (|g 0| + 1)
  have hR' : 0 < R' := lt_of_lt_of_le hR (le_max_left _ _)
  obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : F) R').exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR'.le⟩ hg.continuousOn
  refine ⟨w₀, fun w ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ R'
  · exact hw₀ (by simpa [Metric.mem_closedBall] using hw)
  · have hlt : R < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hw)
    have hR'2 : |g 0| + 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hw)
    have h0 : g 0 ≤ g w₀ := hw₀ (Metric.mem_closedBall_self hR'.le)
    linarith [htail w hlt.le, neg_abs_le (g 0)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma exists_fiber_max_lagrangian {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    (z : CotangentBundle I M) :
    ∃ v₀ : TangentSpace I z.proj, ∀ v : TangentSpace I z.proj,
      z.snd v - L (TotalSpace.mk' E z.proj v) ≤ z.snd v₀ - L (TotalSpace.mk' E z.proj v₀) := by
  let _ : FiniteDimensional ℝ (TangentSpace I z.proj) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) z.proj
  obtain ⟨R, hR, htail⟩ := hL_sup (‖z.snd‖ + 1)
  refine exists_max_of_coercive (z.snd.continuous.sub
    (hL_cont.comp (FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace I) z.proj).continuous)) hR
    fun v hv ↦ ?_
  have h1 := htail (TotalSpace.mk' E z.proj v) hv
  have h2 : z.snd v ≤ ‖z.snd‖ * ‖v‖ := (Real.le_norm_self _).trans (z.snd.le_opNorm v)
  dsimp only at h1; linarith

/-- For a continuous fiberwise superlinear Lagrangian `L`, the Fenchel range
`v ↦ z.2 v - L (z.proj, v)` is bounded above on each fiber. -/
theorem bddAbove_fenchelHamiltonian_range {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    (z : CotangentBundle I M) :
    BddAbove (Set.range fun v : TangentSpace I z.proj ↦ z.snd v -
      L (TotalSpace.mk' E z.proj v)) := by
  obtain ⟨v₀, hv₀⟩ := exists_fiber_max_lagrangian hL_cont hL_sup z
  exact ⟨_, by rintro _ ⟨v, rfl⟩; exact hv₀ v⟩

/-- **Young–Fenchel inequality** for `Dynamics.fenchelHamiltonian`:
`z.2 v ≤ L (TotalSpace.mk' E z.proj v) + fenchelHamiltonian I L z`. -/
theorem apply_le_fenchelHamiltonian_add {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    (z : CotangentBundle I M) (v : TangentSpace I z.proj) :
    z.snd v ≤ L (TotalSpace.mk' E z.proj v) + fenchelHamiltonian I L z := by
  have hle : z.snd v - L (TotalSpace.mk' E z.proj v) ≤ fenchelHamiltonian I L z :=
    le_csSup (bddAbove_fenchelHamiltonian_range hL_cont hL_sup z) (Set.mem_range_self v)
  linarith

/-- **Fiberwise attainment** for `Dynamics.fenchelHamiltonian`: for a continuous fiberwise
superlinear Lagrangian `L`, at every `z : CotangentBundle I M` the Fenchel supremum is attained
at some `v : TangentSpace I z.proj`. -/
theorem exists_eq_add_fenchelHamiltonian {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    (z : CotangentBundle I M) :
    ∃ v : TangentSpace I z.proj,
      z.snd v = L (TotalSpace.mk' E z.proj v) + fenchelHamiltonian I L z := by
  obtain ⟨v₀, hv₀⟩ := exists_fiber_max_lagrangian hL_cont hL_sup z
  refine ⟨v₀, ?_⟩
  have hsup : fenchelHamiltonian I L z = z.snd v₀ - L (TotalSpace.mk' E z.proj v₀) :=
    le_antisymm (csSup_le ⟨_, ⟨v₀, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact hv₀ v))
      (le_csSup (bddAbove_fenchelHamiltonian_range hL_cont hL_sup z) ⟨v₀, rfl⟩)
  linarith

private lemma exists_fiber_max_hamiltonian {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (z : TangentBundle I M) :
    ∃ p₀ : TangentSpace I z.proj →L[ℝ] ℝ, ∀ p : TangentSpace I z.proj →L[ℝ] ℝ,
      p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) ≤
        p₀ z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p₀) := by
  let _ : FiniteDimensional ℝ (TangentSpace I z.proj) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) z.proj
  obtain ⟨R, hR, htail⟩ := hH_sup (‖z.snd‖ + 1)
  have hmk : Continuous (fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p : CotangentBundle I M)) :=
    (FiberBundle.totalSpaceMk_isEmbedding (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).continuous
  refine exists_max_of_coercive
    ((ContinuousLinearMap.apply ℝ ℝ z.snd).continuous.sub (hH_cont.comp hmk)) hR fun p hp ↦ ?_
  have h1 := htail (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) hp
  have h2 : p z.snd ≤ ‖p‖ * ‖z.snd‖ := (Real.le_norm_self _).trans (p.le_opNorm z.snd)
  dsimp only at h1; linarith

/-- For a continuous fiberwise superlinear Hamiltonian `H`, the Fenchel range
`p ↦ p z.2 - H (z.proj, p)` is bounded above on each fiber. -/
theorem bddAbove_fenchelLagrangianBundle_range {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (z : TangentBundle I M) :
    BddAbove (Set.range fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
      p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p)) := by
  obtain ⟨p₀, hp₀⟩ := exists_fiber_max_hamiltonian hH_cont hH_sup z
  exact ⟨_, by rintro _ ⟨p, rfl⟩; exact hp₀ p⟩

/-- **Young–Fenchel inequality** for `Dynamics.fenchelLagrangianBundle`:
`p z.2 ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) + fenchelLagrangianBundle I H z`. -/
theorem apply_le_fenchelLagrangianBundle_add {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (z : TangentBundle I M) (p : TangentSpace I z.proj →L[ℝ] ℝ) :
    p z.snd ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) + fenchelLagrangianBundle I H z := by
  have hle : p z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) ≤ fenchelLagrangianBundle I H z :=
    le_csSup (bddAbove_fenchelLagrangianBundle_range hH_cont hH_sup z) (Set.mem_range_self p)
  linarith

/-- **Fiberwise attainment** for `Dynamics.fenchelLagrangianBundle`: for a continuous fiberwise
superlinear Hamiltonian `H`, at every `z : TangentBundle I M` the Fenchel supremum is attained
at some `p : TangentSpace I z.proj →L[ℝ] ℝ`. -/
theorem exists_eq_add_fenchelLagrangianBundle {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (z : TangentBundle I M) :
    ∃ p : TangentSpace I z.proj →L[ℝ] ℝ,
      p z.snd = H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) + fenchelLagrangianBundle I H z := by
  obtain ⟨p₀, hp₀⟩ := exists_fiber_max_hamiltonian hH_cont hH_sup z
  refine ⟨p₀, ?_⟩
  have hsup : fenchelLagrangianBundle I H z = p₀ z.snd - H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p₀) :=
    le_antisymm (csSup_le ⟨_, ⟨p₀, rfl⟩⟩ (by rintro _ ⟨p, rfl⟩; exact hp₀ p))
      (le_csSup (bddAbove_fenchelLagrangianBundle_range hH_cont hH_sup z) ⟨p₀, rfl⟩)
  linarith

end YoungFenchel

/-! ### Continuity and preservation of convexity and superlinearity -/

section ContinuityAndPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Preservation of fiberwise convexity** for `Dynamics.fenchelHamiltonian`. -/
theorem isFiberConvexHamiltonian_fenchelHamiltonian {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) :
    IsFiberConvexHamiltonian I (fenchelHamiltonian I L) := by
  refine fun x ↦ ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [fenchelHamiltonian_apply]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨v, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left
    (apply_le_fenchelHamiltonian_add hL_cont hL_sup (TotalSpace.mk' (E →L[ℝ] ℝ) x p₁) v) ha
  have h2 := mul_le_mul_of_nonneg_left
    (apply_le_fenchelHamiltonian_add hL_cont hL_sup (TotalSpace.mk' (E →L[ℝ] ℝ) x p₂) v) hb
  have hsum : (a + b) * L (TotalSpace.mk' E x v) = L (TotalSpace.mk' E x v) := by rw [hab, one_mul]
  dsimp only at h1 h2 ⊢; simp only [add_apply, smul_apply, smul_eq_mul]; linarith

/-- **Preservation of fiberwise convexity** for `Dynamics.fenchelLagrangianBundle`. -/
theorem isFiberConvexLagrangian_fenchelLagrangianBundle {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsFiberConvexLagrangian I (fenchelLagrangianBundle I H) := by
  refine fun x ↦ ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [fenchelLagrangianBundle_apply]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨p, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left
    (apply_le_fenchelLagrangianBundle_add hH_cont hH_sup (TotalSpace.mk' E x v₁) p) ha
  have h2 := mul_le_mul_of_nonneg_left
    (apply_le_fenchelLagrangianBundle_add hH_cont hH_sup (TotalSpace.mk' E x v₂) p) hb
  have hsum : (a + b) * H (TotalSpace.mk' (E →L[ℝ] ℝ) x p) = H (TotalSpace.mk' (E →L[ℝ] ℝ) x p) :=
    by rw [hab, one_mul]
  dsimp only at h1 h2 ⊢; simp only [map_add, map_smul, smul_eq_mul]; linarith

section CompactManifold

variable [CompactSpace M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- **Continuity of the Fenchel Hamiltonian** `Dynamics.fenchelHamiltonian` on
`CotangentBundle I M` when `M` is compact and `L` is continuous and fiberwise superlinear. -/
theorem continuous_fenchelHamiltonian {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) :
    Continuous (fenchelHamiltonian I L) := by
  rw [continuous_iff_continuousAt]; intro z₀
  set x₀ : M := z₀.proj
  set e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨x₀, Set.mem_univ x₀⟩
    (hL_cont.comp (Trivialization.continuous_zeroSection ℝ (F := E)
      (E := TangentSpace I))).continuousOn
  set C₀ : ℝ := L (TotalSpace.mk' E x_max 0)
  have hC₀ : ∀ x : M, L (TotalSpace.mk' E x 0) ≤ C₀ := fun x ↦ hx_max (Set.mem_univ x)
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont (‖z₀.snd‖ + 2)
  set R : ℝ := max 1 (C + |C₀| + 1)
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  have hnorm_nhds : {z : CotangentBundle I M | ‖z.snd‖ < ‖z₀.snd‖ + 1} ∈ 𝓝 z₀ :=
    (TauCeti.CotangentBundle.continuous_norm_snd (I := I) (M := M)).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by linarith))
  have hproj_nhds :
      {z : CotangentBundle I M | z.proj ∈ e.baseSet ∧
        ‖e.continuousLinearMapAt ℝ z.proj‖ < C₁} ∈ 𝓝 z₀ :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).continuousAt.preimage_mem_nhds
      (inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)) hC₁)
  obtain ⟨U, hU_sub, hU_open, hz₀U⟩ := mem_nhds_iff.mp (inter_mem hnorm_nhds hproj_nhds)
  let R_E : ℝ := C₁ * R
  let F : U → E → ℝ := fun z u ↦
    z.val.snd (e.symmL ℝ z.val.proj u) - L (TotalSpace.mk' E z.val.proj (e.symmL ℝ z.val.proj u))
  have hF_cont : Continuous ↿F := by
    have hproj_cont : Continuous (fun p : U × E ↦ p.1.val.proj) :=
      (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).comp
        (continuous_subtypeVal.comp continuous_fst)
    have hsymm_cont : Continuous (fun p : U × E ↦
        (TotalSpace.mk' E p.1.val.proj (e.symmL ℝ p.1.val.proj p.2) : TangentBundle I M)) :=
      (e.continuousOn_symm.comp_continuous (hproj_cont.prodMk continuous_snd)
        fun p ↦ e.mem_target.mpr (hU_sub p.1.property).2.1).congr fun ⟨⟨z, hz⟩, u⟩ ↦
          congrArg (TotalSpace.mk' E z.proj) (e.symmL_apply (hU_sub hz).2.1 u).symm
    have hpair_cont : Continuous (fun p : U × E ↦ p.1.val.snd (e.symmL ℝ p.1.val.proj p.2)) := by
      set ec := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀
      have hcoord : ∀ p : U × E, p.1.val.snd (e.symmL ℝ p.1.val.proj p.2) = (ec p.1.val).2 p.2 :=
        fun p ↦ by
        simp [ec, e, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
          Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
      simp_rw [hcoord]
      have hec_cont : Continuous (fun z : U ↦ (ec z.val).2) :=
        continuous_snd.comp (ec.continuousOn.comp_continuous continuous_subtypeVal fun z ↦
          ec.mem_source.mpr (by simpa [ec, e] using (hU_sub z.property).2.1))
      exact (hec_cont.comp continuous_fst).clm_apply continuous_snd
    exact hpair_cont.sub (hL_cont.comp hsymm_cont)
  have hsup_eq : ∀ z : U,
      fenchelHamiltonian I L z.val = sSup (F z '' Metric.closedBall (0 : E) R_E) := fun z ↦ by
    have hne_ball : (Metric.closedBall (0 : E) R_E).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (mul_nonneg hC₁_pos.le hR.le)⟩
    refine le_antisymm ?_ (csSup_le (hne_ball.image (F z)) ?_)
    · obtain ⟨v₀, hv₀⟩ := exists_eq_add_fenchelHamiltonian hL_cont hL_sup z.val
      have hv₀_norm : ‖v₀‖ ≤ R := by
        by_contra hgt
        have hlt : R < ‖v₀‖ := lt_of_not_ge hgt
        have hL_low := hC (TotalSpace.mk' E z.val.proj v₀)
        have h0 := apply_le_fenchelHamiltonian_add hL_cont hL_sup z.val 0
        simp only [map_zero] at h0; dsimp only at hL_low
        have hz_norm : ‖z.val.snd‖ < ‖z₀.snd‖ + 1 := (hU_sub z.property).1
        have hpv : z.val.snd v₀ ≤ ‖z.val.snd‖ * ‖v₀‖ :=
          (Real.le_norm_self _).trans (z.val.snd.le_opNorm v₀)
        have hgap : ‖v₀‖ ≤ (‖z₀.snd‖ + 2) * ‖v₀‖ - ‖z.val.snd‖ * ‖v₀‖ := by
          nlinarith [norm_nonneg v₀]
        linarith [hC₀ z.val.proj, le_max_right 1 (C + |C₀| + 1), le_abs_self C₀]
      set u₀ : E := e.continuousLinearMapAt ℝ z.val.proj v₀
      have hu₀_mem : u₀ ∈ Metric.closedBall (0 : E) R_E := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (e.continuousLinearMapAt ℝ z.val.proj).le_opNorm v₀ |>.trans
          (mul_le_mul (hU_sub z.property).2.2.le hv₀_norm (norm_nonneg v₀) hC₁_pos.le)
      have hF_eq : F z u₀ = fenchelHamiltonian I L z.val := by
        dsimp only [F]; rw [e.symmL_continuousLinearMapAt (hU_sub z.property).2.1 v₀]; linarith
      rw [← hF_eq]
      exact le_csSup ((isCompact_closedBall (0 : E) R_E).bddAbove_image
        ((hF_cont.comp (Continuous.prodMk_right z)).continuousOn)) (Set.mem_image_of_mem _ hu₀_mem)
    · rintro _ ⟨u, -, rfl⟩
      have hle := apply_le_fenchelHamiltonian_add hL_cont hL_sup z.val (e.symmL ℝ z.val.proj u)
      dsimp only [F]; linarith
  have hcont_U : Continuous (fun z : U ↦ fenchelHamiltonian I L z.val) := by
    simp_rw [hsup_eq]; exact (isCompact_closedBall (0 : E) R_E).continuous_sSup hF_cont
  exact (hU_open.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z₀, hz₀U⟩)).mp
    hcont_U.continuousAt

/-- **Continuity of the Fenchel Lagrangian** `Dynamics.fenchelLagrangianBundle` on
`TangentBundle I M` when `M` is compact and `H` is continuous and fiberwise superlinear. -/
theorem continuous_fenchelLagrangianBundle {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (fenchelLagrangianBundle I H) := by
  rw [continuous_iff_continuousAt]; intro z₀
  set x₀ : M := z₀.proj
  set e := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨x₀, Set.mem_univ x₀⟩
    (hH_cont.comp (Trivialization.continuous_zeroSection ℝ (F := E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))).continuousOn
  set C₀ : ℝ := H (TotalSpace.mk' (E →L[ℝ] ℝ) x_max 0)
  have hC₀ : ∀ x : M, H (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) ≤ C₀ := fun x ↦ hx_max (Set.mem_univ x)
  obtain ⟨C, hC⟩ := hH_sup.exists_bound hH_cont (‖z₀.snd‖ + 2)
  set R : ℝ := max 1 (C + |C₀| + 1)
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  have hnorm_nhds : {z : TangentBundle I M | ‖z.snd‖ < ‖z₀.snd‖ + 1} ∈ 𝓝 z₀ :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by linarith))
  have hproj_nhds :
      {z : TangentBundle I M | z.proj ∈ e.baseSet ∧ ‖e.symmL ℝ z.proj‖ < C₁} ∈ 𝓝 z₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
      (inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)) hC₁)
  obtain ⟨U, hU_sub, hU_open, hz₀U⟩ := mem_nhds_iff.mp (inter_mem hnorm_nhds hproj_nhds)
  let R_E : ℝ := C₁ * R
  let F : U → (E →L[ℝ] ℝ) → ℝ := fun z q ↦
    (ec.symmL ℝ z.val.proj q) z.val.snd -
      H (TotalSpace.mk' (E →L[ℝ] ℝ) z.val.proj (ec.symmL ℝ z.val.proj q))
  have hF_cont : Continuous ↿F := by
    have hproj_cont : Continuous (fun p : U × (E →L[ℝ] ℝ) ↦ p.1.val.proj) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp
        (continuous_subtypeVal.comp continuous_fst)
    have hsymm_cont : Continuous (fun p : U × (E →L[ℝ] ℝ) ↦
        (TotalSpace.mk' (E →L[ℝ] ℝ) p.1.val.proj (ec.symmL ℝ p.1.val.proj p.2) :
          CotangentBundle I M)) :=
      (ec.continuousOn_symm.comp_continuous (hproj_cont.prodMk continuous_snd) fun p ↦
        ec.mem_target.mpr (by simpa [ec, e] using (hU_sub p.1.property).2.1)).congr fun ⟨⟨z, hz⟩,
          q⟩ ↦
          congrArg (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj)
            (ec.symmL_apply (by simpa [ec, e] using (hU_sub hz).2.1) q).symm
    have hpair_cont : Continuous (fun p : U × (E →L[ℝ] ℝ) ↦
        (ec.symmL ℝ p.1.val.proj p.2) p.1.val.snd) := by
      have hcoord : ∀ p : U × (E →L[ℝ] ℝ),
          (ec.symmL ℝ p.1.val.proj p.2) p.1.val.snd = p.2 (e p.1.val).2 := fun p ↦ by
        have hxb : p.1.val.proj ∈ e.baseSet := (hU_sub p.1.property).2.1
        have hxb_ec : p.1.val.proj ∈ ec.baseSet := by simpa [ec, e] using hxb
        have he_z : e.symmL ℝ p.1.val.proj (e p.1.val).2 = p.1.val.snd := by
          rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hxb]
          exact e.symmL_continuousLinearMapAt hxb p.1.val.snd
        have heval : (ec.continuousLinearMapAt ℝ p.1.val.proj (ec.symmL ℝ p.1.val.proj p.2))
            (e p.1.val).2 =
            (ec.symmL ℝ p.1.val.proj p.2) (e.symmL ℝ p.1.val.proj (e p.1.val).2) := by
          rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) ec hxb_ec]
          simp [ec, e, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
            Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
        rw [← he_z, ← heval, ec.continuousLinearMapAt_symmL hxb_ec p.2]
      simp_rw [hcoord]
      have he_cont : Continuous (fun z : U ↦ (e z.val).2) :=
        continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtypeVal
          fun z ↦ e.mem_source.mpr (hU_sub z.property).2.1)
      exact continuous_snd.clm_apply (he_cont.comp continuous_fst)
    exact hpair_cont.sub (hH_cont.comp hsymm_cont)
  have hsup_eq : ∀ z : U,
      fenchelLagrangianBundle I H z.val =
        sSup (F z '' Metric.closedBall (0 : E →L[ℝ] ℝ) R_E) := fun z ↦ by
    have hne_ball : (Metric.closedBall (0 : E →L[ℝ] ℝ) R_E).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (mul_nonneg hC₁_pos.le hR.le)⟩
    refine le_antisymm ?_ (csSup_le (hne_ball.image (F z)) ?_)
    · obtain ⟨p₀, hp₀⟩ := exists_eq_add_fenchelLagrangianBundle hH_cont hH_sup z.val
      have hp₀_norm : ‖p₀‖ ≤ R := by
        by_contra hgt
        have hlt : R < ‖p₀‖ := lt_of_not_ge hgt
        have hz_norm : ‖z.val.snd‖ < ‖z₀.snd‖ + 1 := (hU_sub z.property).1
        have hH_low := hC (TotalSpace.mk' (E →L[ℝ] ℝ) z.val.proj p₀)
        have h0 := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z.val 0
        simp only [zero_apply] at h0; dsimp only at hH_low
        have hpv : p₀ z.val.snd ≤ ‖p₀‖ * ‖z.val.snd‖ :=
          (Real.le_norm_self _).trans (p₀.le_opNorm z.val.snd)
        have hgap : ‖p₀‖ ≤ (‖z₀.snd‖ + 2) * ‖p₀‖ - ‖p₀‖ * ‖z.val.snd‖ := by
          nlinarith [norm_nonneg p₀]
        linarith [hC₀ z.val.proj, le_max_right 1 (C + |C₀| + 1), le_abs_self C₀]
      have hxb_ec : z.val.proj ∈ ec.baseSet := by simpa [ec, e] using (hU_sub z.property).2.1
      set q₀ : E →L[ℝ] ℝ := ec.continuousLinearMapAt ℝ z.val.proj p₀
      have hq₀_eq : q₀ = p₀ ∘L e.symmL ℝ z.val.proj := by
        ext u
        rw [show q₀ = ec.continuousLinearMapAt ℝ z.val.proj p₀ from rfl,
          Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) ec hxb_ec]
        simp [ec, e, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
          Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
      have hq₀_mem : q₀ ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) R_E := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hq₀_norm : ‖q₀‖ ≤ C₁ * ‖p₀‖ := by
          rw [hq₀_eq, mul_comm C₁ ‖p₀‖]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hU_sub z.property).2.2.le (norm_nonneg _))
        exact hq₀_norm.trans (mul_le_mul_of_nonneg_left hp₀_norm hC₁_pos.le)
      have hF_eq : F z q₀ = fenchelLagrangianBundle I H z.val := by
        dsimp only [F]; rw [ec.symmL_continuousLinearMapAt hxb_ec p₀]; linarith
      rw [← hF_eq]
      exact le_csSup ((isCompact_closedBall (0 : E →L[ℝ] ℝ) R_E).bddAbove_image
        ((hF_cont.comp (Continuous.prodMk_right z)).continuousOn)) (Set.mem_image_of_mem _ hq₀_mem)
    · rintro _ ⟨q, -, rfl⟩
      have hle :=
        apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z.val (ec.symmL ℝ z.val.proj q)
      dsimp only [F]; linarith
  have hcont_U : Continuous (fun z : U ↦ fenchelLagrangianBundle I H z.val) := by
    simp_rw [hsup_eq]; exact (isCompact_closedBall (0 : E →L[ℝ] ℝ) R_E).continuous_sSup hF_cont
  exact (hU_open.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z₀, hz₀U⟩)).mp
    hcont_U.continuousAt

/-- **Preservation of fiberwise superlinearity** for `Dynamics.fenchelHamiltonian` over a
compact manifold. -/
theorem isFiberSuperlinearHamiltonian_fenchelHamiltonian {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) :
    IsFiberSuperlinearHamiltonian I (fenchelHamiltonian I L) := fun K ↦ by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun z ↦ (hM.false z.proj).elim⟩
  · set K' : ℝ := max K 0 + 1
    set K₁ : ℝ := K' + 1
    have hK₁_pos : 0 < K₁ := by dsimp [K₁, K']; linarith [le_max_right K 0]
    obtain ⟨w₀, _, hw₀⟩ := (isCompact_tangentBundle_norm_le (I := I) (M := M) K₁).exists_isMaxOn
      ⟨TotalSpace.mk' E x₀ 0, by simp [hK₁_pos.le]⟩ hL_cont.continuousOn
    refine ⟨max 1 (L w₀), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z.snd‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hz
    have hratio : (K' / K₁) * ‖z.snd‖ < ‖z.snd‖ := by
      nlinarith [(div_lt_one hK₁_pos).mpr (by dsimp [K₁]; linarith : K' < K₁)]
    obtain ⟨u, hu_norm, hu_apply⟩ := z.snd.exists_lt_apply_of_lt_opNorm hratio
    let u' : TangentSpace I z.proj := if 0 ≤ z.snd u then u else -u
    have hu'_norm : ‖u'‖ < 1 := by
      by_cases hsign : 0 ≤ z.snd u <;> simpa [u', hsign, norm_neg] using hu_norm
    have hu'_apply : (K' / K₁) * ‖z.snd‖ < z.snd u' := by
      by_cases hsign : 0 ≤ z.snd u
      · simpa [u', hsign, Real.norm_of_nonneg hsign] using hu_apply
      · simpa [u', hsign, map_neg, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hsign)] using hu_apply
    set v : TangentSpace I z.proj := K₁ • u'
    have hv_norm : ‖v‖ ≤ K₁ := by
      rw [norm_smul, Real.norm_of_nonneg hK₁_pos.le]
      exact mul_le_of_le_one_right hK₁_pos.le hu'_norm.le
    have hLv : L (TotalSpace.mk' E z.proj v) ≤ L w₀ := hw₀ (by simpa using hv_norm)
    have hzv : K' * ‖z.snd‖ < z.snd v := by
      rw [map_smul, smul_eq_mul]
      calc K' * ‖z.snd‖ = K₁ * ((K' / K₁) * ‖z.snd‖) := by field_simp [hK₁_pos.ne']
        _ < K₁ * z.snd u' := mul_lt_mul_of_pos_left hu'_apply hK₁_pos
    have hYF := apply_le_fenchelHamiltonian_add hL_cont hL_sup z v
    have hK' : 1 ≤ K' - K := by dsimp [K']; linarith [le_max_left K 0]
    nlinarith [(le_max_right 1 (L w₀)).trans hz]

/-- **Preservation of fiberwise superlinearity** for `Dynamics.fenchelLagrangianBundle` over a
compact manifold. -/
theorem isFiberSuperlinearLagrangian_fenchelLagrangianBundle {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsFiberSuperlinearLagrangian I (fenchelLagrangianBundle I H) := fun K ↦ by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun z ↦ (hM.false z.proj).elim⟩
  · set K₁ : ℝ := max K 0 + 1
    have hK₁_pos : 0 < K₁ := by dsimp [K₁]; linarith [le_max_right K 0]
    obtain ⟨w₀, _, hw₀⟩ := (isCompact_cotangentBundle_norm_le (I := I) (M := M) K₁).exists_isMaxOn
      ⟨TotalSpace.mk' (E →L[ℝ] ℝ) x₀ 0, by simp [hK₁_pos.le]⟩ hH_cont.continuousOn
    refine ⟨max 1 (H w₀), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z.snd‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hz
    obtain ⟨q, hq_norm, hq_apply⟩ := exists_dual_vector ℝ z.snd hz_pos.ne'
    set p : TangentSpace I z.proj →L[ℝ] ℝ := K₁ • q
    have hp_norm : ‖p‖ ≤ K₁ := by rw [norm_smul, Real.norm_of_nonneg hK₁_pos.le, hq_norm, mul_one]
    have hHp : H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) ≤ H w₀ := hw₀ (by simpa using hp_norm)
    have hpz : p z.snd = K₁ * ‖z.snd‖ := by
      change (K₁ • q) z.snd = K₁ * ‖z.snd‖
      rw [smul_apply, smul_eq_mul, hq_apply, RCLike.ofReal_real_eq_id, id_eq]
    have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p
    have hK₁ : 1 ≤ K₁ - K := by dsimp [K₁]; linarith [le_max_left K 0]
    nlinarith [(le_max_right 1 (H w₀)).trans hz]

end CompactManifold

end ContinuityAndPreservation

/-! ### Fenchel–Moreau biconjugation -/

section Biconjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise **Fenchel–Moreau biconjugation** for a continuous fiberwise convex superlinear
Lagrangian: `fenchelLagrangianBundle I (fenchelHamiltonian I L) z = L z`. -/
theorem fenchelLagrangianBundle_fenchelHamiltonian_apply {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) (z : TangentBundle I M) :
    fenchelLagrangianBundle I (fenchelHamiltonian I L) z = L z := by
  let f : TangentSpace I z.proj → ℝ := fun v ↦ L (TotalSpace.mk' E z.proj v)
  have hf_cont : Continuous f :=
    hL_cont.comp (FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace I) z.proj).continuous
  have hupper : ∀ p : TangentSpace I z.proj →L[ℝ] ℝ,
      p z.snd - fenchelHamiltonian I L (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) ≤ L z := fun p ↦ by
    have hYF :=
      apply_le_fenchelHamiltonian_add hL_cont hL_sup (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) z.snd
    dsimp only at hYF; linarith
  have hbdd : BddAbove (Set.range fun p : TangentSpace I z.proj →L[ℝ] ℝ ↦
      p z.snd - fenchelHamiltonian I L (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p)) :=
    ⟨L z, by rintro _ ⟨p, rfl⟩; exact hupper p⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨p, rfl⟩; exact hupper p))
    (le_of_forall_lt fun b hb ↦ ?_)
  set a : ℝ := (b + L z) / 2
  obtain ⟨p, c, hpc_le, hpc_eq⟩ := (hL_conv z.proj).exists_affine_le_of_lt (𝕜 := ℝ)
    (Set.mem_univ z.snd) (by dsimp [a]; linarith : a < L z) isClosed_univ
    (hf_cont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
  have hH_le : fenchelHamiltonian I L (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) ≤ -c := by
    rw [fenchelHamiltonian_apply]
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨v, rfl⟩
    have hle := hpc_le ⟨v, Set.mem_univ v⟩
    simp only [Set.domRestrict_apply, Function.comp_apply, Pi.add_apply,
      Function.const_apply, RCLike.re_to_real] at hle
    dsimp only; linarith
  simp only [RCLike.re_to_real] at hpc_eq
  have ha_le : a ≤ p z.snd - fenchelHamiltonian I L (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p) := by
    linarith
  exact (show b < a by dsimp [a]; linarith).trans_le (ha_le.trans (le_csSup hbdd ⟨p, rfl⟩))

/-- **Fenchel–Moreau biconjugation** for a continuous fiberwise convex superlinear Lagrangian:
`fenchelLagrangianBundle I (fenchelHamiltonian I L) = L`. -/
theorem fenchelLagrangianBundle_fenchelHamiltonian {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) :
    fenchelLagrangianBundle I (fenchelHamiltonian I L) = L :=
  funext (fenchelLagrangianBundle_fenchelHamiltonian_apply hL_conv hL_cont hL_sup)

/-- Pointwise **Fenchel–Moreau biconjugation** for a continuous fiberwise convex superlinear
Hamiltonian: `fenchelHamiltonian I (fenchelLagrangianBundle I H) z = H z`. -/
theorem fenchelHamiltonian_fenchelLagrangianBundle_apply {H : CotangentBundle I M → ℝ}
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (z : CotangentBundle I M) :
    fenchelHamiltonian I (fenchelLagrangianBundle I H) z = H z := by
  let _ : FiniteDimensional ℝ (TangentSpace I z.proj) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) z.proj
  let g : (TangentSpace I z.proj →L[ℝ] ℝ) → ℝ :=
    fun p ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj p)
  have hg_cont : Continuous g := hH_cont.comp
    (FiberBundle.totalSpaceMk_isEmbedding (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).continuous
  have hupper : ∀ v : TangentSpace I z.proj,
      z.snd v - fenchelLagrangianBundle I H (TotalSpace.mk' E z.proj v) ≤ H z := fun v ↦ by
    have hYF :=
      apply_le_fenchelLagrangianBundle_add hH_cont hH_sup (TotalSpace.mk' E z.proj v) z.snd
    dsimp only at hYF; linarith
  have hbdd : BddAbove (Set.range fun v : TangentSpace I z.proj ↦
      z.snd v - fenchelLagrangianBundle I H (TotalSpace.mk' E z.proj v)) :=
    ⟨H z, by rintro _ ⟨v, rfl⟩; exact hupper v⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact hupper v))
    (le_of_forall_lt fun b hb ↦ ?_)
  set a : ℝ := (b + H z) / 2
  obtain ⟨Λ, c, hΛc_le, hΛc_eq⟩ := (hH_conv z.proj).exists_affine_le_of_lt (𝕜 := ℝ)
    (Set.mem_univ z.snd) (by dsimp [a]; linarith : a < H z) isClosed_univ
    (hg_cont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
  let Λ' : Module.Dual ℝ (Module.Dual ℝ (TangentSpace I z.proj)) :=
    Λ.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  set v : TangentSpace I z.proj := (Module.evalEquiv ℝ (TangentSpace I z.proj)).symm Λ'
  have hv_apply : ∀ q : TangentSpace I z.proj →L[ℝ] ℝ, q v = Λ q := fun q ↦ by
    change q.toLinearMap ((Module.evalEquiv ℝ (TangentSpace I z.proj)).symm Λ') = Λ q
    rw [Module.apply_evalEquiv_symm_apply]; rfl
  have hL_le : fenchelLagrangianBundle I H (TotalSpace.mk' E z.proj v) ≤ -c := by
    rw [fenchelLagrangianBundle_apply]
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨q, rfl⟩
    have hle := hΛc_le ⟨q, Set.mem_univ q⟩
    simp only [Set.domRestrict_apply, Function.comp_apply, Pi.add_apply,
      Function.const_apply, RCLike.re_to_real] at hle
    dsimp only; rw [hv_apply q]; linarith
  simp only [RCLike.re_to_real] at hΛc_eq
  have ha_le : a ≤ z.snd v - fenchelLagrangianBundle I H (TotalSpace.mk' E z.proj v) := by
    rw [hv_apply z.snd]; linarith
  exact (show b < a by dsimp [a]; linarith).trans_le (ha_le.trans (le_csSup hbdd ⟨v, rfl⟩))

/-- **Fenchel–Moreau biconjugation** for a continuous fiberwise convex superlinear Hamiltonian:
`fenchelHamiltonian I (fenchelLagrangianBundle I H) = H`. -/
theorem fenchelHamiltonian_fenchelLagrangianBundle {H : CotangentBundle I M → ℝ}
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    fenchelHamiltonian I (fenchelLagrangianBundle I H) = H :=
  funext (fenchelHamiltonian_fenchelLagrangianBundle_apply hH_conv hH_cont hH_sup)

end Biconjugation

/-! ### Sublevel coercivity bounds -/

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **sublevel coercivity bound** `sup {‖z.2‖ | H z ≤ c}` of a Hamiltonian `H` at energy
level `c : ℝ`. -/
noncomputable def coercivityBound (H : CotangentBundle I M → ℝ) (c : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ z : CotangentBundle I M, H z ≤ c ∧ ‖z.snd‖ = r}

/-- Definitional equality for `Dynamics.coercivityBound`. -/
lemma coercivityBound_def (H : CotangentBundle I M → ℝ) (c : ℝ) :
    coercivityBound I H c = sSup {r : ℝ | ∃ z : CotangentBundle I M, H z ≤ c ∧ ‖z.snd‖ = r} := rfl

/-- Unfolding equality for `Dynamics.coercivityBound`. -/
@[simp, grind =]
lemma coercivityBound_apply (H : CotangentBundle I M → ℝ) (c : ℝ) :
    coercivityBound I H c = sSup {r : ℝ | ∃ z : CotangentBundle I M, H z ≤ c ∧ ‖z.snd‖ = r} := rfl

variable {I}

/-- For a fiberwise superlinear Hamiltonian `H`, the norms on any sublevel set `{z | H z ≤ c}`
are bounded above. -/
theorem bddAbove_norm_setOf_le {H : CotangentBundle I M → ℝ}
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (c : ℝ) :
    BddAbove {r : ℝ | ∃ z : CotangentBundle I M, H z ≤ c ∧ ‖z.snd‖ = r} := by
  obtain ⟨R, _, htail⟩ := hH_sup 1
  refine ⟨max R c, ?_⟩
  rintro r ⟨z, hzc, rfl⟩
  by_contra hgt
  have hlt : max R c < ‖z.snd‖ := lt_of_not_ge hgt
  linarith [htail z ((le_max_left R c).trans hlt.le), (le_max_right R c).trans_lt hlt]

/-- Every covector `z` in the `c`-sublevel set `{z | H z ≤ c}` of a fiberwise superlinear
Hamiltonian satisfies `‖z.2‖ ≤ coercivityBound I H c`. -/
theorem norm_le_coercivityBound {H : CotangentBundle I M → ℝ}
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {c : ℝ} {z : CotangentBundle I M}
    (hz : H z ≤ c) :
    ‖z.snd‖ ≤ coercivityBound I H c :=
  le_csSup (bddAbove_norm_setOf_le hH_sup c) ⟨z, hz, rfl⟩

/-- When the `c`-sublevel set `{z | H z ≤ c}` is nonempty, `0 ≤ coercivityBound I H c`. -/
theorem coercivityBound_nonneg {H : CotangentBundle I M → ℝ}
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {c : ℝ}
    (hne : ∃ z : CotangentBundle I M, H z ≤ c) :
    0 ≤ coercivityBound I H c := by
  obtain ⟨z, hz⟩ := hne
  exact (norm_nonneg z.snd).trans (norm_le_coercivityBound hH_sup hz)

/-- Sublevel sets `{z : CotangentBundle I M | H z ≤ c}` of a continuous fiberwise superlinear
Hamiltonian over a compact manifold are compact. -/
theorem isCompact_cotangent_setOf_le [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) (c : ℝ) :
    IsCompact {z : CotangentBundle I M | H z ≤ c} :=
  (isCompact_cotangentBundle_norm_le (I := I) (M := M) (coercivityBound I H c)).of_isClosed_subset
    (isClosed_le hH_cont continuous_const) fun _ hz ↦ norm_le_coercivityBound hH_sup hz

end Coercivity

end Dynamics
