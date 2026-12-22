module

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Dynamics.BirkhoffSum.IrregularSet
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Continuous Invertible Linear Cocycles, Scaling Actions, and Minimal Lyapunov Dichotomy

This module develops continuous invertible linear cocycles `A : C(X, Rˣ)` over compact
dynamical systems `(X, T)` taking values in the group of units `Rˣ` of a normed or Banach algebra
`R` (in particular, `Matrix (Fin d) (Fin d) ℝ` under `Matrix.Norms.L2Operator`), their complete
metric geometry, cocycle iterates, scalar exponential scaling actions, top Lyapunov log-norms,
and the Hou–Lin–Tian minimal Lyapunov-irregularity dichotomy (`minimal_lyapunov_dichotomy`):

1. **Matrix $L^2$-operator unit norm**: `Matrix.l2OpNormOneClass` supplying `NormOneClass`
   under `open scoped Matrix.Norms.L2Operator` from `Matrix.l2_opNorm_one` (imported from
   `PaperLib.Analysis.Matrix.OperatorNormFrobenius`).
2. **Metric, closed embedding, completeness, and Baire property on `C(X, Rˣ)`**:
   `Dynamics.cocycleDist`, `Dynamics.cocycleEmbed`, `Dynamics.isClosedEmbedding_cocycleEmbed`,
   `Dynamics.tendsto_iff_cocycleDist_tendsto`, `Dynamics.exists_tendsto_of_cauchy_cocycleDist`, and
   `Dynamics.baireSpace_continuousMap_units`.
3. **Cocycle iterates and log-norm subadditivity**: `Dynamics.cocycleIter`,
   `Dynamics.cocycleIter_add`, `Dynamics.continuous_cocycleIter`, `Dynamics.norm_cocycleIter_pos`,
   `Dynamics.inv_norm_inv_cocycleIter_le`, `Dynamics.cocycleLogNorm`,
   `Dynamics.cocycleLogNorm_add_le`, uniform linear and coboundary-shift bounds, and joint
   continuity `Dynamics.continuous_cocycleLogNorm` in `A`.
4. **Scalar exponential scaling and diagonal scalar cocycles**: `Dynamics.expUnit`, the scaling
   homeomorphism `Dynamics.cocycleScale`, exact additive Birkhoff-sum shift
   `Dynamics.cocycleLogNorm_cocycleScale`, continuity
   `Dynamics.tendsto_cocycleScale_smul_nhds_zero`, and `Dynamics.scalarCocycle`.
5. **Lyapunov-irregular set and Hou–Lin–Tian minimal dichotomy**: `Dynamics.lyapunovIrregularSet`,
   `Dynamics.residualLyapunovIrregularCocycles`, and `Dynamics.minimal_lyapunov_dichotomy`.
6. **`[Nontrivial]` witnesses**: concrete witnesses on `ℝ` and `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

- `Matrix.l2OpNormOneClass`: `NormOneClass` instance for square matrices under
  `Matrix.Norms.L2Operator` (via `Matrix.l2_opNorm_one` from
  `PaperLib.Analysis.Matrix.OperatorNormFrobenius`).
- `Dynamics.cocycleDist`, `Dynamics.cocycleEmbed`, `Dynamics.isClosedEmbedding_cocycleEmbed`,
  `Dynamics.tendsto_iff_cocycleDist_tendsto`, `Dynamics.exists_tendsto_of_cauchy_cocycleDist`,
  `Dynamics.baireSpace_continuousMap_units`: complete metric geometry and Baire property on
  `C(X, Rˣ)`.
- `Dynamics.cocycleIter`, `Dynamics.cocycleIter_add`, `Dynamics.continuous_cocycleIter`,
  `Dynamics.norm_cocycleIter_pos`, `Dynamics.inv_norm_inv_cocycleIter_le`,
  `Dynamics.cocycleLogNorm`, `Dynamics.cocycleLogNorm_add_le`,
  `Dynamics.exists_abs_cocycleLogNorm_comp_sub_le`, `Dynamics.continuous_cocycleLogNorm`:
  cocycle iterates, subadditive log-norms, uniform bounds, and continuity in the cocycle.
- `Dynamics.expUnit`, `Dynamics.cocycleScale`, `Dynamics.cocycleLogNorm_cocycleScale`,
  `Dynamics.tendsto_cocycleScale_smul_nhds_zero`, `Dynamics.scalarCocycle`,
  `Dynamics.cocycleLogNorm_scalarCocycle`: exponential scaling homeomorphisms and scalar cocycles.
- `Dynamics.lyapunovIrregularSet`, `Dynamics.residualLyapunovIrregularCocycles`,
  `Dynamics.minimal_lyapunov_dichotomy`: Lyapunov-irregular locus and minimal dichotomy.

## References

* Wanshan Lin, Xueting Tian, *Uniqueness Of Ergodic Optimization Of Top Lyapunov Exponent For
  Typical Matrix Cocycles*, arXiv:2112.12451 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Matrix $L^2$-operator identity norm -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, square matrices over a nonempty finite index type satisfy
`NormOneClass`. -/
theorem l2OpNormOneClass {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n] :
    NormOneClass (Matrix n n 𝕜) :=
  ⟨l2_opNorm_one⟩

scoped[Matrix.Norms.L2Operator] attribute [instance] Matrix.l2OpNormOneClass

end Matrix

namespace Dynamics

/-! ### 2. Metric, closed embedding, completeness, and Baire property on `C(X, Rˣ)` -/

section CocycleMetric

variable {X R : Type*} [TopologicalSpace X]

/-- The uniform-plus-inverse distance between two continuous invertible cocycles `A, B : C(X, Rˣ)`
defined by `⨆ x, (‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖)`. -/
noncomputable def cocycleDist [NormedRing R] (A B : C(X, Rˣ)) : ℝ :=
  ⨆ x : X, (‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖)

/-- Definitional unfolding of `Dynamics.cocycleDist`. -/
lemma cocycleDist_def [NormedRing R] (A B : C(X, Rˣ)) :
    cocycleDist A B = ⨆ x : X, (‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖) :=
  rfl

private lemma bddAbove_cocycleDist_range [CompactSpace X] [NormedRing R] (A B : C(X, Rˣ)) :
    BddAbove (Set.range fun x : X ↦
      ‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖) := by
  have hc : Continuous fun x : X ↦
      ‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ :=
    ((Units.continuous_val.comp A.continuous).sub
      (Units.continuous_val.comp B.continuous)).norm.add
      ((Units.continuous_coe_inv.comp A.continuous).sub
        (Units.continuous_coe_inv.comp B.continuous)).norm
  simpa only [← Set.image_univ] using isCompact_univ.bddAbove_image hc.continuousOn

/-- Symmetry of `Dynamics.cocycleDist`. -/
theorem cocycleDist_comm [NormedRing R] (A B : C(X, Rˣ)) : cocycleDist A B = cocycleDist B A := by
  simp only [cocycleDist, norm_sub_rev]

/-- Self-distance vanishes for `Dynamics.cocycleDist`. -/
@[simp]
theorem cocycleDist_self [NormedRing R] (A : C(X, Rˣ)) : cocycleDist A A = 0 := by
  simp [cocycleDist]

section CompactNonempty

variable [CompactSpace X] [Nonempty X] [NormedRing R]

/-- Nonnegativity of `Dynamics.cocycleDist`. -/
theorem cocycleDist_nonneg (A B : C(X, Rˣ)) : 0 ≤ cocycleDist A B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h0 : 0 ≤ ‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ := by positivity
  exact h0.trans (le_ciSup (bddAbove_cocycleDist_range A B) x)

/-- Upper-bound characterization of `Dynamics.cocycleDist`. -/
theorem cocycleDist_le_iff {A B : C(X, Rˣ)} {r : ℝ} :
    cocycleDist A B ≤ r ↔
      ∀ x : X, ‖(A x : R) - (B x : R)‖ + ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ ≤ r :=
  ⟨fun h x ↦ (le_ciSup (bddAbove_cocycleDist_range A B) x).trans h, fun h ↦ ciSup_le h⟩

omit [Nonempty X] in
/-- Pointwise forward norm difference bounded by `Dynamics.cocycleDist`. -/
theorem norm_sub_le_cocycleDist (A B : C(X, Rˣ)) (x : X) :
    ‖(A x : R) - (B x : R)‖ ≤ cocycleDist A B :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_ciSup (bddAbove_cocycleDist_range A B) x)

omit [Nonempty X] in
/-- Pointwise inverse norm difference bounded by `Dynamics.cocycleDist`. -/
theorem norm_inv_sub_le_cocycleDist (A B : C(X, Rˣ)) (x : X) :
    ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ ≤ cocycleDist A B :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (le_ciSup (bddAbove_cocycleDist_range A B) x)

/-- Triangle inequality for `Dynamics.cocycleDist`. -/
theorem cocycleDist_triangle (A B C : C(X, Rˣ)) :
    cocycleDist A C ≤ cocycleDist A B + cocycleDist B C := by
  refine cocycleDist_le_iff.mpr fun x ↦ ?_
  have h1 : ‖(A x : R) - (C x : R)‖ ≤ ‖(A x : R) - (B x : R)‖ + ‖(B x : R) - (C x : R)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖(↑(A x)⁻¹ : R) - (↑(C x)⁻¹ : R)‖ ≤
      ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ + ‖(↑(B x)⁻¹ : R) - (↑(C x)⁻¹ : R)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hab := cocycleDist_le_iff.mp (le_refl (cocycleDist A B)) x
  have hbc := cocycleDist_le_iff.mp (le_refl (cocycleDist B C)) x
  linarith

/-- Separation characterization of `Dynamics.cocycleDist`. -/
@[simp]
theorem cocycleDist_eq_zero_iff {A B : C(X, Rˣ)} : cocycleDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ContinuousMap.ext fun x ↦ Units.val_inj.mp ?_, fun h ↦ h ▸ cocycleDist_self B⟩
  have hx := (cocycleDist_le_iff.mp h.le) x
  have hnorm : ‖(A x : R) - (B x : R)‖ = 0 := by
    have ha : 0 ≤ ‖(A x : R) - (B x : R)‖ := norm_nonneg _
    have hb : 0 ≤ ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ := norm_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end CompactNonempty

/-- Embedding of `C(X, Rˣ)` into `C(X, R) × C(X, R)` sending a continuous invertible cocycle `A`
to its forward and pointwise-inverse continuous maps. -/
def cocycleEmbed [Monoid R] [TopologicalSpace R] (A : C(X, Rˣ)) : C(X, R) × C(X, R) :=
  (⟨fun x ↦ (A x : R), Units.continuous_val.comp A.continuous⟩,
    ⟨fun x ↦ (↑(A x)⁻¹ : R), Units.continuous_coe_inv.comp A.continuous⟩)

@[simp, grind =]
lemma cocycleEmbed_fst_apply [Monoid R] [TopologicalSpace R] (A : C(X, Rˣ)) (x : X) :
    (cocycleEmbed A).1 x = (A x : R) :=
  rfl

@[simp, grind =]
lemma cocycleEmbed_snd_apply [Monoid R] [TopologicalSpace R] (A : C(X, Rˣ)) (x : X) :
    (cocycleEmbed A).2 x = (↑(A x)⁻¹ : R) :=
  rfl

/-- Injectivity of `Dynamics.cocycleEmbed`. -/
theorem cocycleEmbed_injective [Monoid R] [TopologicalSpace R] :
    Function.Injective (cocycleEmbed (X := X) (R := R)) := by
  intro A B hAB
  ext x
  exact DFunLike.congr_fun (congrArg Prod.fst hAB) x

private noncomputable def continuousMapProdHomeomorph {Y Z : Type*} [CompactSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] :
    C(X, Y × Z) ≃ₜ C(X, Y) × C(X, Z) where
  toFun h := (ContinuousMap.fst.comp h, ContinuousMap.snd.comp h)
  invFun p := ContinuousMap.prodMk p.1 p.2
  left_inv h := by ext x <;> rfl
  right_inv p := by ext x <;> rfl
  continuous_toFun :=
    (ContinuousMap.continuous_postcomp _).prodMk (ContinuousMap.continuous_postcomp _)
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro x
    rw [Prod.dist_eq] at hq ⊢
    exact max_lt_iff.mpr
      ⟨(ContinuousMap.dist_apply_le_dist x).trans_lt (lt_of_le_of_lt (le_max_left _ _) hq),
        (ContinuousMap.dist_apply_le_dist x).trans_lt (lt_of_le_of_lt (le_max_right _ _) hq)⟩

/-- `Dynamics.cocycleEmbed` is a closed topological embedding of `C(X, Rˣ)` into the product
`C(X, R) × C(X, R)`. -/
theorem isClosedEmbedding_cocycleEmbed [CompactSpace X] [NormedRing R] :
    Topology.IsClosedEmbedding (cocycleEmbed (X := X) (R := R)) := by
  let e₀ : C(Rˣ, R × R) :=
    ⟨fun u ↦ ((u : R), (↑u⁻¹ : R)), Units.continuous_val.prodMk Units.continuous_coe_inv⟩
  have he₀_emb : Topology.IsEmbedding e₀ := by
    let φ : R × R ≃ₜ R × Rᵐᵒᵖ := Homeomorph.prodCongr (Homeomorph.refl R) MulOpposite.opHomeomorph
    refine .of_comp e₀.continuous φ.continuous ?_
    have heq : (φ ∘ e₀) = Units.embedProduct R := rfl
    rw [heq]
    exact Units.isEmbedding_embedProduct (M := R)
  have hcocycle_emb : Topology.IsEmbedding (cocycleEmbed (X := X) (R := R)) := by
    have heq : cocycleEmbed (X := X) (R := R) = continuousMapProdHomeomorph ∘ e₀.comp := by
      ext A x <;> rfl
    rw [heq]
    exact continuousMapProdHomeomorph.isEmbedding.comp
      (ContinuousMap.isEmbedding_postcomp e₀ he₀_emb)
  refine ⟨hcocycle_emb, ?_⟩
  have hrange : Set.range (cocycleEmbed (X := X) (R := R)) =
      (⋂ x : X, {p : C(X, R) × C(X, R) | p.1 x * p.2 x = 1}) ∩
        (⋂ x : X, {p : C(X, R) × C(X, R) | p.2 x * p.1 x = 1}) := by
    ext ⟨f, g⟩
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA⟩
      have hf : f = (cocycleEmbed A).1 := (congrArg Prod.fst hA).symm
      have hg : g = (cocycleEmbed A).2 := (congrArg Prod.snd hA).symm
      rw [hf, hg]
      exact ⟨fun x ↦ (A x).mul_inv, fun x ↦ (A x).inv_mul⟩
    · rintro ⟨hfg, hgf⟩
      refine ⟨⟨fun x ↦ ⟨f x, g x, hfg x, hgf x⟩, Units.continuous_iff.mpr ⟨f.continuous, ?_⟩⟩, ?_⟩
      · simpa only [Units.inv_mk] using g.continuous
      · ext x <;> rfl
  rw [hrange]
  refine (isClosed_iInter fun x ↦ ?_).inter (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_singleton.preimage
      (((continuous_eval_const x).comp continuous_fst).mul
        ((continuous_eval_const x).comp continuous_snd))
  · exact isClosed_singleton.preimage
      (((continuous_eval_const x).comp continuous_snd).mul
        ((continuous_eval_const x).comp continuous_fst))

section ComparisonAndCompleteness

variable [CompactSpace X] [Nonempty X] [NormedRing R]

/-- The uniform product distance between `cocycleEmbed A` and `cocycleEmbed B` is bounded above by
`cocycleDist A B`. -/
theorem dist_cocycleEmbed_le_cocycleDist (A B : C(X, Rˣ)) :
    dist (cocycleEmbed A) (cocycleEmbed B) ≤ cocycleDist A B := by
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨(ContinuousMap.dist_le (cocycleDist_nonneg A B)).mpr fun x ↦ ?_,
    (ContinuousMap.dist_le (cocycleDist_nonneg A B)).mpr fun x ↦ ?_⟩
  · simpa only [dist_eq_norm, cocycleEmbed_fst_apply] using norm_sub_le_cocycleDist A B x
  · simpa only [dist_eq_norm, cocycleEmbed_snd_apply] using norm_inv_sub_le_cocycleDist A B x

/-- `cocycleDist A B` is bounded above by `2 * dist (cocycleEmbed A) (cocycleEmbed B)`. -/
theorem cocycleDist_le_two_mul_dist_cocycleEmbed (A B : C(X, Rˣ)) :
    cocycleDist A B ≤ 2 * dist (cocycleEmbed A) (cocycleEmbed B) := by
  refine cocycleDist_le_iff.mpr fun x ↦ ?_
  have h1 : ‖(A x : R) - (B x : R)‖ ≤ dist (cocycleEmbed A) (cocycleEmbed B) := by
    have hle : dist ((cocycleEmbed A).1 x) ((cocycleEmbed B).1 x) ≤
        dist (cocycleEmbed A).1 (cocycleEmbed B).1 :=
      ContinuousMap.dist_apply_le_dist x
    rw [cocycleEmbed_fst_apply, cocycleEmbed_fst_apply, dist_eq_norm] at hle
    exact hle.trans (le_max_left _ _)
  have h2 : ‖(↑(A x)⁻¹ : R) - (↑(B x)⁻¹ : R)‖ ≤ dist (cocycleEmbed A) (cocycleEmbed B) := by
    have hle : dist ((cocycleEmbed A).2 x) ((cocycleEmbed B).2 x) ≤
        dist (cocycleEmbed A).2 (cocycleEmbed B).2 :=
      ContinuousMap.dist_apply_le_dist x
    rw [cocycleEmbed_snd_apply, cocycleEmbed_snd_apply, dist_eq_norm] at hle
    exact hle.trans (le_max_right _ _)
  linarith

/-- Convergence in the compact-open topology on `C(X, Rˣ)` is equivalent to convergence to `0`
in `Dynamics.cocycleDist`. -/
theorem tendsto_iff_cocycleDist_tendsto {ι : Type*} {l : Filter ι} {F : ι → C(X, Rˣ)}
    {A : C(X, Rˣ)} :
    Tendsto F l (𝓝 A) ↔ Tendsto (fun i ↦ cocycleDist (F i) A) l (𝓝 0) := by
  rw [(isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isInducing.tendsto_nhds_iff,
    tendsto_iff_dist_tendsto_zero]
  refine ⟨fun h ↦ squeeze_zero (fun i ↦ cocycleDist_nonneg (F i) A)
    (fun i ↦ cocycleDist_le_two_mul_dist_cocycleEmbed (F i) A) ?_,
    fun h ↦ squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ dist_cocycleEmbed_le_cocycleDist (F i) A)
      h⟩
  simpa only [Function.comp_def, mul_zero] using h.const_mul 2

/-- Completeness of `C(X, Rˣ)` with respect to `Dynamics.cocycleDist` when `R` is complete. -/
theorem exists_tendsto_of_cauchy_cocycleDist [CompleteSpace R] {F : ℕ → C(X, Rˣ)}
    (hF : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, cocycleDist (F m) (F n) < ε) :
    ∃ A : C(X, Rˣ), Tendsto F atTop (𝓝 A) ∧ Tendsto (fun n ↦ cocycleDist (F n) A) atTop (𝓝 0) := by
  have hcauchy : CauchySeq (fun n ↦ cocycleEmbed (F n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hF ε hε
    exact ⟨N, fun m hm n hn ↦
      (dist_cocycleEmbed_le_cocycleDist (F m) (F n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_range : p ∈ Set.range (cocycleEmbed (X := X) (R := R)) :=
    (isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isClosed_range.mem_of_tendsto hp
      (Eventually.of_forall fun n ↦ ⟨F n, rfl⟩)
  obtain ⟨A, rfl⟩ := hp_range
  have hconv : Tendsto F atTop (𝓝 A) :=
    (isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isInducing.tendsto_nhds_iff.mpr hp
  exact ⟨A, hconv, tendsto_iff_cocycleDist_tendsto.mp hconv⟩

end ComparisonAndCompleteness

/-- For a compact space `X` and a complete normed ring `R`, `C(X, Rˣ)` is a `BaireSpace`
(since `Dynamics.cocycleEmbed` embeds it as a closed subspace of the complete metric space
`C(X, R) × C(X, R)`). -/
theorem baireSpace_continuousMap_units [CompactSpace X] [NormedRing R] [CompleteSpace R] :
    BaireSpace C(X, Rˣ) := by
  have hcm : IsCompletelyMetrizableSpace C(X, Rˣ) :=
    (isClosedEmbedding_cocycleEmbed (X := X) (R := R)).IsCompletelyMetrizableSpace
  exact BaireSpace.of_completelyPseudoMetrizable

end CocycleMetric

/-! ### 3. Cocycle iterates and log-norm subadditivity -/

section CocycleIterates

variable {X R : Type*} [TopologicalSpace X]

/-- The `n`-step forward cocycle iterate `A(n, x) = A(T^{n-1} x) * ⋯ * A(x)` associated with
`T : X → X` and `A : C(X, Rˣ)`. -/
def cocycleIter [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ)) : ℕ → X → Rˣ
  | 0, _ => 1
  | n + 1, x => A (T^[n] x) * cocycleIter T A n x

@[simp, grind =]
lemma cocycleIter_zero [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ)) (x : X) :
    cocycleIter T A 0 x = 1 :=
  rfl

@[simp, grind =]
lemma cocycleIter_succ [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ)) (n : ℕ)
    (x : X) :
    cocycleIter T A (n + 1) x = A (T^[n] x) * cocycleIter T A n x :=
  rfl

lemma cocycleIter_one [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ)) (x : X) :
    cocycleIter T A 1 x = A x := by
  simp

/-- Iterates of the identity cocycle `1 : C(X, Rˣ)` are identically `1`. -/
@[simp]
theorem cocycleIter_one_cocycle [TopologicalSpace R] [Monoid R]
    (T : X → X) (n : ℕ) (x : X) :
    cocycleIter T (1 : C(X, Rˣ)) n x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Multiplicative cocycle property `A(m + n, x) = A(m, T^[n] x) * A(n, x)`. -/
theorem cocycleIter_add [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ))
    (m n : ℕ) (x : X) :
    cocycleIter T A (m + n) x = cocycleIter T A m (T^[n] x) * cocycleIter T A n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, cocycleIter_succ, ih, ← mul_assoc, Function.iterate_add_apply,
      ← cocycleIter_succ]

/-- One-step shifted cocycle factorization `A(n + 1, x) = A(n, T x) * A x`. -/
theorem cocycleIter_succ' [TopologicalSpace R] [Monoid R] (T : X → X) (A : C(X, Rˣ))
    (n : ℕ) (x : X) :
    cocycleIter T A (n + 1) x = cocycleIter T A n (T x) * A x := by
  simpa only [Function.iterate_one, cocycleIter_one] using cocycleIter_add T A n 1 x

/-- Continuity of `x ↦ cocycleIter T A n x` when `T` is continuous. -/
@[continuity, fun_prop]
theorem continuous_cocycleIter [TopologicalSpace R] [Monoid R] [ContinuousMul R]
    {T : X → X} (hT : Continuous T) (A : C(X, Rˣ)) (n : ℕ) :
    Continuous (cocycleIter T A n) := by
  induction n with
  | zero =>
    change Continuous (fun _ : X ↦ (1 : Rˣ))
    exact continuous_const
  | succ n ih => exact (A.continuous.comp (hT.iterate n)).mul ih

section LogNorm

variable [NormedRing R] [NormOneClass R]

/-- Positivity of the norm of every cocycle iterate in a normed ring with `NormOneClass`. -/
theorem norm_cocycleIter_pos (T : X → X) (A : C(X, Rˣ)) (n : ℕ) (x : X) :
    0 < ‖(cocycleIter T A n x : R)‖ :=
  let _ : Nontrivial R := NormOneClass.nontrivial
  Units.norm_pos (cocycleIter T A n x)

/-- Two-sided inverse norm lower bound `‖↑(cocycleIter T A n x)⁻¹‖⁻¹ ≤ ‖cocycleIter T A n x‖`. -/
theorem inv_norm_inv_cocycleIter_le (T : X → X) (A : C(X, Rˣ)) (n : ℕ) (x : X) :
    ‖(↑(cocycleIter T A n x)⁻¹ : R)‖⁻¹ ≤ ‖(cocycleIter T A n x : R)‖ := by
  let _ : Nontrivial R := NormOneClass.nontrivial
  refine inv_le_of_inv_le₀ (norm_cocycleIter_pos T A n x) ?_
  rw [inv_le_iff_one_le_mul₀ (norm_cocycleIter_pos T A n x), mul_comm]
  calc
    1 = ‖(1 : R)‖ := norm_one.symm
    _ = ‖((cocycleIter T A n x : R) * (↑(cocycleIter T A n x)⁻¹ : R))‖ := by simp
    _ ≤ ‖(cocycleIter T A n x : R)‖ * ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ := norm_mul_le _ _

/-- The continuous `n`-step cocycle log-norm observable `x ↦ Real.log ‖(cocycleIter T A n x : R)‖`.
-/
noncomputable def cocycleLogNorm (T : X → X) (hT : Continuous T) (A : C(X, Rˣ)) (n : ℕ) :
    C(X, ℝ) where
  toFun x := Real.log ‖(cocycleIter T A n x : R)‖
  continuous_toFun :=
    ((Units.continuous_val.comp (continuous_cocycleIter hT A n)).norm).log
      fun x ↦ (norm_cocycleIter_pos T A n x).ne'

/-- Definitional unfolding of `Dynamics.cocycleLogNorm`. -/
lemma cocycleLogNorm_def (T : X → X) (hT : Continuous T) (A : C(X, Rˣ)) (n : ℕ) :
    cocycleLogNorm T hT A n =
      ⟨fun x ↦ Real.log ‖(cocycleIter T A n x : R)‖,
        ((Units.continuous_val.comp (continuous_cocycleIter hT A n)).norm).log
          fun x ↦ (norm_cocycleIter_pos T A n x).ne'⟩ :=
  rfl

@[simp, grind =]
lemma cocycleLogNorm_apply (T : X → X) (hT : Continuous T) (A : C(X, Rˣ)) (n : ℕ) (x : X) :
    cocycleLogNorm T hT A n x = Real.log ‖(cocycleIter T A n x : R)‖ :=
  rfl

/-- The `0`-step cocycle log-norm vanishes identically. -/
@[simp, grind =]
theorem cocycleLogNorm_zero (T : X → X) (hT : Continuous T) (A : C(X, Rˣ)) :
    cocycleLogNorm T hT A 0 = 0 := by
  ext x
  simp

/-- The cocycle log-norm of the constant identity cocycle `1` vanishes identically. -/
@[simp]
theorem cocycleLogNorm_one (T : X → X) (hT : Continuous T) (n : ℕ) :
    cocycleLogNorm T hT (1 : C(X, Rˣ)) n = 0 := by
  ext x
  simp

/-- Subadditivity of `Dynamics.cocycleLogNorm`:
`cocycleLogNorm T hT A (m + n) x ≤ cocycleLogNorm T hT A m (T^[n] x) + cocycleLogNorm T hT A n x`.
-/
theorem cocycleLogNorm_add_le (T : X → X) (hT : Continuous T) (A : C(X, Rˣ))
    (m n : ℕ) (x : X) :
    cocycleLogNorm T hT A (m + n) x ≤
      cocycleLogNorm T hT A m (T^[n] x) + cocycleLogNorm T hT A n x := by
  have hm := norm_cocycleIter_pos T A m (T^[n] x)
  have hn := norm_cocycleIter_pos T A n x
  have hmn := norm_cocycleIter_pos T A (m + n) x
  have hnorm : ‖(cocycleIter T A (m + n) x : R)‖ ≤
      ‖(cocycleIter T A m (T^[n] x) : R)‖ * ‖(cocycleIter T A n x : R)‖ := by
    rw [cocycleIter_add, Units.val_mul]
    exact norm_mul_le _ _
  calc
    cocycleLogNorm T hT A (m + n) x = Real.log ‖(cocycleIter T A (m + n) x : R)‖ := rfl
    _ ≤ Real.log (‖(cocycleIter T A m (T^[n] x) : R)‖ * ‖(cocycleIter T A n x : R)‖) :=
      Real.log_le_log hmn hnorm
    _ = cocycleLogNorm T hT A m (T^[n] x) + cocycleLogNorm T hT A n x :=
      Real.log_mul hm.ne' hn.ne'

/-- Uniform linear growth bound and coboundary-shift bound for `Dynamics.cocycleLogNorm` on a
compact space. -/
theorem exists_abs_cocycleLogNorm_comp_sub_le [CompactSpace X] {T : X → X} (hT : Continuous T)
    (A : C(X, Rˣ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ (n : ℕ) (x : X), |cocycleLogNorm T hT A n x| ≤ n * M) ∧
      (∀ (n : ℕ) (x : X), |cocycleLogNorm T hT A n (T x) - cocycleLogNorm T hT A n x| ≤ 2 * M) := by
  by_cases hX : IsEmpty X
  · exact ⟨0, le_rfl, fun _ x ↦ (hX.elim x), fun _ x ↦ (hX.elim x)⟩
  rw [not_isEmpty_iff] at hX
  let _ : Nontrivial R := NormOneClass.nontrivial
  have h1 : Continuous fun x : X ↦ |Real.log ‖(A x : R)‖| :=
    ((Units.continuous_val.comp A.continuous).norm.log
      fun x ↦ (Units.norm_pos (A x)).ne').abs
  have h2 : Continuous fun x : X ↦ |Real.log ‖(↑(A x)⁻¹ : R)‖| :=
    ((Units.continuous_coe_inv.comp A.continuous).norm.log
      fun x ↦ (Units.norm_pos (A x)⁻¹).ne').abs
  obtain ⟨x₁, _, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h1.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h2.continuousOn
  set M : ℝ := max |Real.log ‖(A x₁ : R)‖| |Real.log ‖(↑(A x₂)⁻¹ : R)‖|
  have hA_le : ∀ x : X, Real.log ‖(A x : R)‖ ≤ M := fun x ↦
    (le_abs_self _).trans ((hx₁ (mem_univ x)).trans (le_max_left _ _))
  have hAinv_le : ∀ x : X, Real.log ‖(↑(A x)⁻¹ : R)‖ ≤ M := fun x ↦
    (le_abs_self _).trans ((hx₂ (mem_univ x)).trans (le_max_right _ _))
  refine ⟨M, by positivity, ?_, ?_⟩
  · have hstep_upper : ∀ (n : ℕ) (x : X), cocycleLogNorm T hT A n x ≤ n * M := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        calc
          cocycleLogNorm T hT A (n + 1) x = cocycleLogNorm T hT A (1 + n) x := by rw [Nat.add_comm]
          _ ≤ cocycleLogNorm T hT A 1 (T^[n] x) + cocycleLogNorm T hT A n x :=
            cocycleLogNorm_add_le T hT A 1 n x
          _ ≤ M + n * M :=
            add_le_add (by simpa only [cocycleLogNorm_apply, cocycleIter_one] using hA_le (T^[n] x))
              (ih x)
          _ = ((n + 1 : ℕ) : ℝ) * M := by push_cast; ring
    have hstep_inv_upper : ∀ (n : ℕ) (x : X),
        Real.log ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ ≤ n * M := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have hpos1 : 0 < ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ := Units.norm_pos _
        have hpos2 : 0 < ‖(↑(A (T^[n] x))⁻¹ : R)‖ := Units.norm_pos _
        have hpos12 : 0 < ‖(↑(cocycleIter T A (n + 1) x)⁻¹ : R)‖ := Units.norm_pos _
        have hnorm : ‖(↑(cocycleIter T A (n + 1) x)⁻¹ : R)‖ ≤
            ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ * ‖(↑(A (T^[n] x))⁻¹ : R)‖ := by
          rw [cocycleIter_succ, mul_inv_rev, Units.val_mul]
          exact norm_mul_le _ _
        calc
          Real.log ‖(↑(cocycleIter T A (n + 1) x)⁻¹ : R)‖
              ≤ Real.log (‖(↑(cocycleIter T A n x)⁻¹ : R)‖ * ‖(↑(A (T^[n] x))⁻¹ : R)‖) :=
            Real.log_le_log hpos12 hnorm
          _ = Real.log ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ + Real.log ‖(↑(A (T^[n] x))⁻¹ : R)‖ :=
            Real.log_mul hpos1.ne' hpos2.ne'
          _ ≤ n * M + M := add_le_add (ih x) (hAinv_le (T^[n] x))
          _ = ((n + 1 : ℕ) : ℝ) * M := by push_cast; ring
    intro n x
    rw [abs_le]
    refine ⟨?_, hstep_upper n x⟩
    have hinv_le : -(n * M) ≤ -Real.log ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ :=
      neg_le_neg (hstep_inv_upper n x)
    have hlog_inv : -Real.log ‖(↑(cocycleIter T A n x)⁻¹ : R)‖ ≤ cocycleLogNorm T hT A n x := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr (Units.norm_pos _)) (inv_norm_inv_cocycleIter_le T A n x)
    linarith
  · intro n x
    have h1_le : cocycleLogNorm T hT A (n + 1) x ≤ M + cocycleLogNorm T hT A n x := by
      rw [Nat.add_comm]
      exact (cocycleLogNorm_add_le T hT A 1 n x).trans
        (add_le_add (by simpa only [cocycleLogNorm_apply, cocycleIter_one] using hA_le (T^[n] x))
          le_rfl)
    have h2_le : cocycleLogNorm T hT A n x ≤ M + cocycleLogNorm T hT A (n + 1) x := by
      have hposA : 0 < ‖(↑(A (T^[n] x))⁻¹ : R)‖ := Units.norm_pos _
      have hposN : 0 < ‖(cocycleIter T A (n + 1) x : R)‖ := norm_cocycleIter_pos T A (n + 1) x
      have hmul : cocycleIter T A n x = (A (T^[n] x))⁻¹ * cocycleIter T A (n + 1) x := by
        rw [cocycleIter_succ, inv_mul_cancel_left]
      have hle : ‖(cocycleIter T A n x : R)‖ ≤
          ‖(↑(A (T^[n] x))⁻¹ : R)‖ * ‖(cocycleIter T A (n + 1) x : R)‖ := by
        rw [hmul, Units.val_mul]
        exact norm_mul_le _ _
      calc
        cocycleLogNorm T hT A n x
            ≤ Real.log (‖(↑(A (T^[n] x))⁻¹ : R)‖ * ‖(cocycleIter T A (n + 1) x : R)‖) :=
          Real.log_le_log (norm_cocycleIter_pos T A n x) hle
        _ = Real.log ‖(↑(A (T^[n] x))⁻¹ : R)‖ + cocycleLogNorm T hT A (n + 1) x :=
          Real.log_mul hposA.ne' hposN.ne'
        _ ≤ M + cocycleLogNorm T hT A (n + 1) x := add_le_add (hAinv_le (T^[n] x)) le_rfl
    have h3_le : cocycleLogNorm T hT A (n + 1) x ≤ cocycleLogNorm T hT A n (T x) + M := by
      refine (cocycleLogNorm_add_le T hT A n 1 x).trans ?_
      simpa only [Function.iterate_one, cocycleLogNorm_apply, cocycleIter_one] using
        add_le_add (le_rfl (a := cocycleLogNorm T hT A n (T x))) (hA_le x)
    have h4_le : cocycleLogNorm T hT A n (T x) ≤ cocycleLogNorm T hT A (n + 1) x + M := by
      have hposA : 0 < ‖(↑(A x)⁻¹ : R)‖ := Units.norm_pos _
      have hposN : 0 < ‖(cocycleIter T A (n + 1) x : R)‖ := norm_cocycleIter_pos T A (n + 1) x
      have hmul : cocycleIter T A n (T x) = cocycleIter T A (n + 1) x * (A x)⁻¹ := by
        rw [cocycleIter_succ', mul_inv_cancel_right]
      have hle : ‖(cocycleIter T A n (T x) : R)‖ ≤
          ‖(cocycleIter T A (n + 1) x : R)‖ * ‖(↑(A x)⁻¹ : R)‖ := by
        rw [hmul, Units.val_mul]
        exact norm_mul_le _ _
      calc
        cocycleLogNorm T hT A n (T x)
            ≤ Real.log (‖(cocycleIter T A (n + 1) x : R)‖ * ‖(↑(A x)⁻¹ : R)‖) :=
          Real.log_le_log (norm_cocycleIter_pos T A n (T x)) hle
        _ = cocycleLogNorm T hT A (n + 1) x + Real.log ‖(↑(A x)⁻¹ : R)‖ :=
          Real.log_mul hposN.ne' hposA.ne'
        _ ≤ cocycleLogNorm T hT A (n + 1) x + M := add_le_add le_rfl (hAinv_le x)
    rw [abs_le]
    constructor <;> linarith

/-- Uniform linear growth bound for `Dynamics.cocycleLogNorm` on a compact space. -/
theorem exists_abs_cocycleLogNorm_le [CompactSpace X] {T : X → X} (hT : Continuous T)
    (A : C(X, Rˣ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (x : X), |cocycleLogNorm T hT A n x| ≤ n * M :=
  let ⟨M, hM0, hM1, _⟩ := exists_abs_cocycleLogNorm_comp_sub_le hT A
  ⟨M, hM0, hM1⟩

private lemma abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha : 0 < a := hc.trans_le hca
  have hb : 0 < b := hc.trans_le hcb
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hc hcb hca hb ha (le_of_not_ge hab)
  have hdiff : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
  rw [abs_sub_comm, abs_of_nonneg hdiff, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab),
    ← Real.log_div hb.ne' ha.ne']
  calc
    Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = (b - a) / a := by field_simp
    _ ≤ (b - a) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hc hca

private def cocycleIterMap (T : X → X) (hT : Continuous T) (n : ℕ) (A : C(X, Rˣ)) : C(X, R) :=
  ⟨fun x ↦ (cocycleIter T A n x : R), Units.continuous_val.comp (continuous_cocycleIter hT A n)⟩

omit [NormOneClass R] in
private lemma continuous_cocycleIterMap [CompactSpace X] (T : X → X) (hT : Continuous T) (n : ℕ) :
    Continuous (cocycleIterMap (R := R) T hT n) := by
  induction n with
  | zero =>
    have hconst : cocycleIterMap (R := R) T hT 0 = fun _ ↦ 1 := by ext A x; rfl
    rw [hconst]
    exact continuous_const
  | succ n ih =>
    have heq : cocycleIterMap (R := R) T hT (n + 1) =
        fun A ↦ ((cocycleEmbed A).1.comp ⟨T^[n], hT.iterate n⟩) * cocycleIterMap T hT n A := by
      ext A x
      simp [cocycleIterMap]
    rw [heq]
    have hfirst : Continuous fun A : C(X, Rˣ) ↦
        (cocycleEmbed A).1.comp ⟨T^[n], hT.iterate n⟩ :=
      (ContinuousMap.continuous_precomp ⟨T^[n], hT.iterate n⟩).comp
        (continuous_fst.comp isClosedEmbedding_cocycleEmbed.continuous)
    exact hfirst.mul ih

/-- Joint continuity of `A ↦ cocycleLogNorm T hT A n : C(X, Rˣ) → C(X, ℝ)` in the uniform norm on
`C(X, ℝ)`. -/
theorem continuous_cocycleLogNorm [CompactSpace X] (T : X → X) (hT : Continuous T) (n : ℕ) :
    Continuous (fun A : C(X, Rˣ) ↦ cocycleLogNorm T hT A n) := by
  by_cases hX : IsEmpty X
  · exact continuous_of_discreteTopology
  rw [not_isEmpty_iff] at hX
  rw [continuous_iff_continuousAt]
  intro A₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_norm : Continuous fun x : X ↦ ‖(cocycleIter T A₀ n x : R)‖ :=
    (Units.continuous_val.comp (continuous_cocycleIter hT A₀ n)).norm
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_norm.continuousOn
  set m : ℝ := ‖(cocycleIter T A₀ n x₀ : R)‖
  have hm_pos : 0 < m := norm_cocycleIter_pos T A₀ n x₀
  set δ : ℝ := min (m / 2) (ε * (m / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (mul_pos hε (half_pos hm_pos))
  filter_upwards [(continuous_cocycleIterMap (R := R) T hT n).continuousAt.eventually
    (Metric.ball_mem_nhds _ hδ_pos)] with A hdist_iter
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  have hx_diff : ‖(cocycleIter T A n x : R) - (cocycleIter T A₀ n x : R)‖ < δ := by
    simpa [cocycleIterMap, dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f := cocycleIterMap (R := R) T hT n A)
        (g := cocycleIterMap (R := R) T hT n A₀) x).trans_lt hdist_iter
  have hx_norm_diff : |‖(cocycleIter T A n x : R)‖ - ‖(cocycleIter T A₀ n x : R)‖| < δ :=
    (abs_norm_sub_norm_le _ _).trans_lt hx_diff
  have hx_A₀ : m ≤ ‖(cocycleIter T A₀ n x : R)‖ := hx₀ (mem_univ x)
  have hx_A : m / 2 ≤ ‖(cocycleIter T A n x : R)‖ := by
    have hlt : ‖(cocycleIter T A₀ n x : R)‖ - ‖(cocycleIter T A n x : R)‖ < m / 2 := by
      rw [abs_sub_comm] at hx_norm_diff
      exact (le_abs_self _).trans_lt (hx_norm_diff.trans_le (min_le_left _ _))
    linarith
  have hlog : |Real.log ‖(cocycleIter T A n x : R)‖ - Real.log ‖(cocycleIter T A₀ n x : R)‖| ≤
      |‖(cocycleIter T A n x : R)‖ - ‖(cocycleIter T A₀ n x : R)‖| / (m / 2) :=
    abs_log_sub_log_le (half_pos hm_pos) hx_A (by linarith)
  rw [Real.dist_eq, cocycleLogNorm_apply, cocycleLogNorm_apply]
  refine hlog.trans_lt ?_
  rw [div_lt_iff₀ (half_pos hm_pos)]
  exact hx_norm_diff.trans_le (min_le_right _ _)

end LogNorm

end CocycleIterates

/-! ### 4. Scalar exponential scaling `expUnit`, `cocycleScale`, and `scalarCocycle` -/

section ScalarScaling

/-- The scalar exponential unit `Real.exp r • (1 : R)` in `Rˣ` with explicit inverse
`Real.exp (-r) • (1 : R)`. -/
noncomputable def expUnit {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) : Rˣ where
  val := Real.exp r • (1 : R)
  inv := Real.exp (-r) • (1 : R)
  val_inv := by
    rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

@[simp, grind =]
lemma expUnit_val {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    (expUnit (R := R) r : R) = Real.exp r • (1 : R) :=
  rfl

@[simp, grind =]
lemma expUnit_inv_val {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    (↑(expUnit (R := R) r)⁻¹ : R) = Real.exp (-r) • (1 : R) :=
  rfl

@[simp]
lemma expUnit_zero {R : Type*} [Ring R] [Algebra ℝ R] :
    expUnit (R := R) 0 = 1 := by
  ext
  simp

@[simp]
lemma expUnit_add {R : Type*} [Ring R] [Algebra ℝ R] (r s : ℝ) :
    expUnit (R := R) (r + s) = expUnit r * expUnit s := by
  ext
  simp only [Units.val_mul, expUnit_val, smul_mul_smul_comm, mul_one, Real.exp_add]

@[simp]
lemma expUnit_inv {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) :
    (expUnit (R := R) r)⁻¹ = expUnit (-r) := by
  ext
  simp

/-- Scalar exponential units commute with every unit of `R`. -/
lemma expUnit_mul_comm {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) (u : Rˣ) :
    expUnit r * u = u * expUnit r := by
  ext
  simp [Algebra.smul_def, Algebra.commutes]

/-- Norm of a scalar exponential unit in a normed `ℝ`-algebra with `NormOneClass`. -/
lemma norm_expUnit {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] (r : ℝ) :
    ‖(expUnit (R := R) r : R)‖ = Real.exp r := by
  simp [norm_smul]

/-- Continuity of `Dynamics.expUnit`. -/
@[continuity, fun_prop]
lemma continuous_expUnit {R : Type*} [TopologicalSpace R] [Ring R] [Algebra ℝ R]
    [ContinuousSMul ℝ R] :
    Continuous (expUnit (R := R)) :=
  Units.continuous_iff.mpr
    ⟨Real.continuous_exp.smul continuous_const,
      (Real.continuous_exp.comp continuous_neg).smul continuous_const⟩

section CocycleScale

variable {X R : Type*} [TopologicalSpace X] [CompactSpace X] [NormedRing R] [NormedAlgebra ℝ R]

/-- Scalar exponential scaling homeomorphism `Γ(f)(A) = (x ↦ expUnit (f x) * A x)` on
`C(X, Rˣ)`. -/
noncomputable def cocycleScale (f : C(X, ℝ)) : C(X, Rˣ) ≃ₜ C(X, Rˣ) where
  toFun A := ⟨fun x ↦ expUnit (f x) * A x, (continuous_expUnit.comp f.continuous).mul A.continuous⟩
  invFun A :=
    ⟨fun x ↦ expUnit ((-f) x) * A x, (continuous_expUnit.comp (-f).continuous).mul A.continuous⟩
  left_inv A := by ext x; simp [← mul_assoc, ← expUnit_add]
  right_inv A := by ext x; simp [← mul_assoc, ← expUnit_add]
  continuous_toFun := by
    rw [(isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isInducing.continuous_iff]
    let g₁ : C(X, R) := ⟨fun x ↦ Real.exp (f x) • (1 : R),
      (Real.continuous_exp.comp f.continuous).smul continuous_const⟩
    let g₂ : C(X, R) := ⟨fun x ↦ Real.exp (-f x) • (1 : R),
      ((Real.continuous_exp.comp continuous_neg).comp f.continuous).smul continuous_const⟩
    have hemb := (isClosedEmbedding_cocycleEmbed (X := X) (R := R)).continuous
    have heq : (cocycleEmbed ∘ fun A : C(X, Rˣ) ↦
        (⟨fun x ↦ expUnit (f x) * A x,
          (continuous_expUnit.comp f.continuous).mul A.continuous⟩ : C(X, Rˣ))) =
        fun A ↦ (g₁ * (cocycleEmbed A).1, g₂ * (cocycleEmbed A).2) := by
      ext A x <;> simp [g₁, g₂, mul_inv_rev, expUnit_mul_comm]
    rw [heq]
    exact (continuous_const.mul (continuous_fst.comp hemb)).prodMk
      (continuous_const.mul (continuous_snd.comp hemb))
  continuous_invFun := by
    rw [(isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isInducing.continuous_iff]
    let g₁ : C(X, R) := ⟨fun x ↦ Real.exp ((-f) x) • (1 : R),
      (Real.continuous_exp.comp (-f).continuous).smul continuous_const⟩
    let g₂ : C(X, R) := ⟨fun x ↦ Real.exp (-(-f) x) • (1 : R),
      ((Real.continuous_exp.comp continuous_neg).comp (-f).continuous).smul continuous_const⟩
    have hemb := (isClosedEmbedding_cocycleEmbed (X := X) (R := R)).continuous
    have heq : (cocycleEmbed ∘ fun A : C(X, Rˣ) ↦
        (⟨fun x ↦ expUnit ((-f) x) * A x,
          (continuous_expUnit.comp (-f).continuous).mul A.continuous⟩ : C(X, Rˣ))) =
        fun A ↦ (g₁ * (cocycleEmbed A).1, g₂ * (cocycleEmbed A).2) := by
      ext A x <;> simp [g₁, g₂, mul_inv_rev, expUnit_mul_comm]
    rw [heq]
    exact (continuous_const.mul (continuous_fst.comp hemb)).prodMk
      (continuous_const.mul (continuous_snd.comp hemb))

@[simp, grind =]
lemma cocycleScale_apply (f : C(X, ℝ)) (A : C(X, Rˣ)) (x : X) :
    cocycleScale (R := R) f A x = expUnit (f x) * A x :=
  rfl

/-- Inverse of `Dynamics.cocycleScale f` is `Dynamics.cocycleScale (-f)`. -/
@[simp]
theorem cocycleScale_symm (f : C(X, ℝ)) :
    (cocycleScale (R := R) f).symm = cocycleScale (-f) := by
  ext A x
  rfl

/-- Application of `(Dynamics.cocycleScale f).symm`. -/
@[simp]
theorem cocycleScale_symm_apply (f : C(X, ℝ)) (A : C(X, Rˣ)) :
    (cocycleScale (R := R) f).symm A = cocycleScale (-f) A :=
  rfl

/-- Scaling by the zero function is the identity homeomorphism. -/
@[simp]
theorem cocycleScale_zero :
    cocycleScale (X := X) (R := R) 0 = Homeomorph.refl C(X, Rˣ) := by
  ext A x
  simp

/-- Additive group action law for `Dynamics.cocycleScale`. -/
theorem cocycleScale_add (f g : C(X, ℝ)) (A : C(X, Rˣ)) :
    cocycleScale (R := R) (f + g) A = cocycleScale f (cocycleScale g A) := by
  ext x
  simp [mul_assoc]

/-- Natural-number iteration law for `Dynamics.cocycleScale`. -/
theorem cocycleScale_iterate (f : C(X, ℝ)) (n : ℕ) :
    (cocycleScale (R := R) f)^[n] = cocycleScale (n • f) := by
  ext A x
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, ← cocycleScale_add, add_nsmul, one_nsmul]

/-- Integer power law for `Dynamics.cocycleScale` as a permutation of `C(X, Rˣ)`. -/
theorem cocycleScale_zpow (f : C(X, ℝ)) (k : ℤ) :
    ((cocycleScale (R := R) f).toEquiv : Equiv.Perm C(X, Rˣ)) ^ k =
      (cocycleScale ((k : ℝ) • f)).toEquiv := by
  have hperm : ∀ (m : ℤ) (A : C(X, Rˣ)),
      (((cocycleScale (R := R) f).toEquiv : Equiv.Perm C(X, Rˣ)) ^ m) A =
        cocycleScale ((m : ℝ) • f) A := by
    intro m
    induction m using Int.induction_on with
    | zero => intro A; simp
    | succ m ih =>
      intro A
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
      have hcoe : (cocycleScale (R := R) f).toEquiv A = cocycleScale f A := rfl
      rw [hcoe, ← cocycleScale_add]
      ext x
      simp only [cocycleScale_apply, add_apply, smul_apply, smul_eq_mul]
      congr 3
      push_cast
      ring
    | pred m ih =>
      intro A
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      have hsymm : (cocycleScale (R := R) f).toEquiv⁻¹ A = cocycleScale (-f) A := rfl
      rw [hsymm, ← cocycleScale_add]
      ext x
      simp only [cocycleScale_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
      congr 3
      push_cast
      ring
  ext A x
  exact congrArg (fun g : C(X, Rˣ) ↦ (g x : R)) (hperm k A)

/-- Exact factorization of cocycle iterates under scalar exponential scaling. -/
theorem cocycleIter_cocycleScale (T : X → X) (f : C(X, ℝ)) (A : C(X, Rˣ)) (n : ℕ) (x : X) :
    cocycleIter T (cocycleScale (R := R) f A) n x =
      expUnit (birkhoffSum T f n x) * cocycleIter T A n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycleIter_succ, ih, cocycleScale_apply, birkhoffSum_succ_apply, add_comm, expUnit_add,
      mul_assoc, ← mul_assoc (A (T^[n] x)),
      ← expUnit_mul_comm (birkhoffSum T f n x) (A (T^[n] x)),
      mul_assoc, ← mul_assoc, ← cocycleIter_succ]

/-- Exact additive shift of the cocycle log-norm by `birkhoffSum` under scalar exponential
scaling. -/
theorem cocycleLogNorm_cocycleScale [NormOneClass R] (T : X → X) (hT : Continuous T)
    (f : C(X, ℝ)) (A : C(X, Rˣ)) (n : ℕ) (x : X) :
    cocycleLogNorm T hT (cocycleScale (R := R) f A) n x =
      birkhoffSum T f n x + cocycleLogNorm T hT A n x := by
  rw [cocycleLogNorm_apply, cocycleLogNorm_apply, cocycleIter_cocycleScale]
  have hnorm : ‖((expUnit (birkhoffSum T f n x) * cocycleIter T A n x : Rˣ) : R)‖ =
      Real.exp (birkhoffSum T f n x) * ‖(cocycleIter T A n x : R)‖ := by
    rw [Units.val_mul, expUnit_val, smul_mul_assoc, one_mul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm, Real.log_mul (Real.exp_ne_zero _) (norm_cocycleIter_pos T A n x).ne', Real.log_exp]

/-- Continuity of `ε ↦ cocycleScale (ε • f) A` at `ε = 0`. -/
theorem tendsto_cocycleScale_smul_nhds_zero (f : C(X, ℝ)) (A : C(X, Rˣ)) :
    Tendsto (fun ε : ℝ ↦ cocycleScale (R := R) (ε • f) A) (𝓝 0) (𝓝 A) := by
  rw [(isClosedEmbedding_cocycleEmbed (X := X) (R := R)).isInducing.tendsto_nhds_iff,
    tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]
  intro δ hδ
  set C₁ : ℝ := ‖(cocycleEmbed (X := X) (R := R) A).1‖ + 1
  set C₂ : ℝ := ‖(cocycleEmbed (X := X) (R := R) A).2‖ + 1
  set Mf : ℝ := ‖f‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hMf : 0 < Mf := by positivity
  set m_min : ℝ := min (δ / (2 * C₁)) (δ / (2 * C₂))
  have hm_min : 0 < m_min := lt_min (by positivity) (by positivity)
  set η : ℝ := Real.log (1 + m_min)
  have hη_pos : 0 < η := Real.log_pos (by linarith)
  rw [Metric.eventually_nhds_iff]
  refine ⟨η / Mf, div_pos hη_pos hMf, fun ε hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  have hbd : ∀ x : X, |ε * f x| < η := fun x ↦ by
    rw [abs_mul]
    have hfx : |f x| < Mf := by
      have := Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x
      linarith
    calc
      |ε| * |f x| < (η / Mf) * Mf := by nlinarith [abs_nonneg ε, abs_nonneg (f x), hε, hfx]
      _ = η := div_mul_cancel₀ _ hMf.ne'
  have hexp_bound : ∀ t : ℝ, |t| < η → |Real.exp t - 1| ≤ m_min := fun t ht ↦ by
    have hexp_eta : Real.exp η = 1 + m_min := Real.exp_log (by linarith)
    have hupper : Real.exp t - 1 ≤ m_min := by
      linarith [Real.exp_le_exp.mpr ((le_abs_self t).trans ht.le)]
    have hlower : -m_min ≤ Real.exp t - 1 := by
      have h1 : Real.exp (-η) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [neg_abs_le t])
      have h3 : (1 + m_min)⁻¹ = Real.exp (-η) := by rw [Real.exp_neg, hexp_eta]
      have h4 : 1 - m_min ≤ (1 + m_min)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg m_min]
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Function.comp_apply,
    Prod.dist_eq, max_lt_iff]
  constructor
  · rw [ContinuousMap.dist_lt_iff hδ]
    intro x
    rw [cocycleEmbed_fst_apply, cocycleEmbed_fst_apply, cocycleScale_apply, Units.val_mul,
      expUnit_val, smul_mul_assoc, one_mul, dist_eq_norm]
    have hsub : Real.exp ((ε • f) x) • (A x : R) - (A x : R) =
        (Real.exp (ε * f x) - 1) • (A x : R) := by simp [sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |Real.exp (ε * f x) - 1| ≤ δ / (2 * C₁) :=
      (hexp_bound _ (hbd x)).trans (min_le_left _ _)
    have h2 : ‖(A x : R)‖ < C₁ := by
      have := (cocycleEmbed (X := X) (R := R) A).1.norm_coe_le_norm x
      simpa only [cocycleEmbed_fst_apply] using lt_of_le_of_lt this (lt_add_one _)
    calc
      |Real.exp (ε * f x) - 1| * ‖(A x : R)‖ ≤ (δ / (2 * C₁)) * C₁ :=
        mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  · rw [ContinuousMap.dist_lt_iff hδ]
    intro x
    rw [cocycleEmbed_snd_apply, cocycleEmbed_snd_apply, cocycleScale_apply, mul_inv_rev,
      Units.val_mul, expUnit_inv_val, mul_smul_comm, mul_one, dist_eq_norm]
    have hsub : Real.exp (-((ε • f) x)) • (↑(A x)⁻¹ : R) - (↑(A x)⁻¹ : R) =
        (Real.exp (-(ε * f x)) - 1) • (↑(A x)⁻¹ : R) := by simp [sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |Real.exp (-(ε * f x)) - 1| ≤ δ / (2 * C₂) :=
      (hexp_bound _ (by simpa only [abs_neg] using hbd x)).trans (min_le_right _ _)
    have h2 : ‖(↑(A x)⁻¹ : R)‖ < C₂ := by
      have := (cocycleEmbed (X := X) (R := R) A).2.norm_coe_le_norm x
      simpa only [cocycleEmbed_snd_apply] using lt_of_le_of_lt this (lt_add_one _)
    calc
      |Real.exp (-(ε * f x)) - 1| * ‖(↑(A x)⁻¹ : R)‖ ≤ (δ / (2 * C₂)) * C₂ :=
        mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ

/-- The diagonal scalar exponential cocycle `x ↦ Real.exp (f x) • (1 : R)` in `C(X, Rˣ)`. -/
noncomputable def scalarCocycle (f : C(X, ℝ)) : C(X, Rˣ) :=
  cocycleScale f 1

@[simp, grind =]
lemma scalarCocycle_apply (f : C(X, ℝ)) (x : X) :
    scalarCocycle (R := R) f x = expUnit (f x) := by
  simp [scalarCocycle]

/-- Exact equality between the cocycle log-norm of `Dynamics.scalarCocycle f` and `birkhoffSum`. -/
theorem cocycleLogNorm_scalarCocycle [NormOneClass R] (T : X → X) (hT : Continuous T)
    (f : C(X, ℝ)) (n : ℕ) (x : X) :
    cocycleLogNorm T hT (scalarCocycle (R := R) f) n x = birkhoffSum T f n x := by
  rw [scalarCocycle, cocycleLogNorm_cocycleScale, cocycleLogNorm_one, zero_apply,
    add_zero]

end CocycleScale

end ScalarScaling

/-! ### 5. Lyapunov-irregular set and Hou–Lin–Tian minimal dichotomy -/

section LyapunovDichotomy

variable {X R : Type*} [TopologicalSpace X] [NormedRing R]

/-- The Lyapunov-irregular set of a cocycle `A : C(X, Rˣ)` under `T : X → X`: the set of points
`x : X` where the top Lyapunov exponent limit `lim_{n → ∞} n⁻¹ log ‖A(n, x)‖` fails to exist. -/
def lyapunovIrregularSet (T : X → X) (A : C(X, Rˣ)) : Set X :=
  {x : X | ¬ ∃ c : ℝ,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n x : R)‖) atTop (𝓝 c)}

/-- Definitional unfolding of `Dynamics.lyapunovIrregularSet`. -/
lemma lyapunovIrregularSet_def (T : X → X) (A : C(X, Rˣ)) :
    lyapunovIrregularSet T A = {x : X | ¬ ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n x : R)‖) atTop (𝓝 c)} :=
  rfl

/-- Membership characterization of `Dynamics.lyapunovIrregularSet`. -/
@[simp, grind =]
lemma mem_lyapunovIrregularSet_iff {T : X → X} {A : C(X, Rˣ)} {x : X} :
    x ∈ lyapunovIrregularSet T A ↔
      ¬ ∃ c : ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n x : R)‖) atTop (𝓝 c) :=
  Iff.rfl

/-- Forward invariance of `Dynamics.lyapunovIrregularSet` under `T` on a compact space. -/
theorem preimage_lyapunovIrregularSet [CompactSpace X] [NormOneClass R]
    {T : X → X} (hT : Continuous T) (A : C(X, Rˣ)) :
    T ⁻¹' lyapunovIrregularSet T A = lyapunovIrregularSet T A := by
  obtain ⟨M, _, _, hshift⟩ := exists_abs_cocycleLogNorm_comp_sub_le hT A
  have hdiff : ∀ x : X,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n (T x) : R)‖ -
        (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n x : R)‖) atTop (𝓝 0) := by
    intro x
    refine squeeze_zero_norm ?_ (by
      simpa only [mul_zero] using
        ((tendsto_const_nhds (x := 2 * M)).mul tendsto_inv_atTop_zero).comp
          tendsto_natCast_atTop_atTop)
    intro n
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
    calc
      (n : ℝ)⁻¹ * |Real.log ‖(cocycleIter T A n (T x) : R)‖ -
          Real.log ‖(cocycleIter T A n x : R)‖|
          ≤ (n : ℝ)⁻¹ * (2 * M) :=
        mul_le_mul_of_nonneg_left (hshift n x) (by positivity)
      _ = 2 * M * (n : ℝ)⁻¹ := mul_comm _ _
  ext x
  simp only [mem_preimage, mem_lyapunovIrregularSet_iff]
  refine not_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · have h := hc.sub (hdiff x)
    rw [sub_zero] at h
    simpa only [sub_sub_cancel] using h
  · have h := (hdiff x).add hc
    rw [zero_add] at h
    simpa only [sub_add_cancel] using h

/-- Identification of the Lyapunov-irregular set of `Dynamics.scalarCocycle f` with the Birkhoff
irregular set of `f`. -/
theorem lyapunovIrregularSet_scalarCocycle [CompactSpace X] [NormOneClass R] [NormedAlgebra ℝ R]
    (T : X → X) (hT : Continuous T) (f : C(X, ℝ)) :
    lyapunovIrregularSet T (scalarCocycle (R := R) f) =
      {x : X | ¬ ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * birkhoffSum T f n x) atTop (𝓝 c)} := by
  ext x
  simp only [mem_lyapunovIrregularSet_iff, mem_ofPred_eq]
  simp_rw [← cocycleLogNorm_apply T hT (scalarCocycle (R := R) f),
    cocycleLogNorm_scalarCocycle]

/-- The set of cocycles `A : C(X, Rˣ)` whose Lyapunov-irregular set is residual in `X`. -/
def residualLyapunovIrregularCocycles (T : X → X) : Set C(X, Rˣ) :=
  {A : C(X, Rˣ) | lyapunovIrregularSet T A ∈ residual X}

/-- Definitional unfolding of `Dynamics.residualLyapunovIrregularCocycles`. -/
lemma residualLyapunovIrregularCocycles_def (T : X → X) :
    residualLyapunovIrregularCocycles (R := R) T =
      {A : C(X, Rˣ) | lyapunovIrregularSet T A ∈ residual X} :=
  rfl

/-- Membership characterization of `Dynamics.residualLyapunovIrregularCocycles`. -/
@[simp, grind =]
lemma mem_residualLyapunovIrregularCocycles_iff {T : X → X} {A : C(X, Rˣ)} :
    A ∈ residualLyapunovIrregularCocycles (R := R) T ↔ lyapunovIrregularSet T A ∈ residual X :=
  Iff.rfl

/-- **Hou–Lin–Tian Minimal Lyapunov-Irregularity Dichotomy**: for a continuous minimal
transformation `T` on a nonempty compact topological space `X` and any continuous cocycle
`A : C(X, Rˣ)`, either the top Lyapunov exponent `n⁻¹ log ‖A(n, x)‖` converges to a common
constant `c : ℝ` at every point `x : X`, or the Lyapunov-irregular set of `A` is residual in `X`.
-/
theorem minimal_lyapunov_dichotomy [CompactSpace X] [Nonempty X] [NormOneClass R]
    {T : X → X} (hT : Continuous T) (hmin : IsMinimalSubset T Set.univ) (A : C(X, Rˣ)) :
    (∃ c : ℝ, ∀ x : X,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycleIter T A n x : R)‖) atTop (𝓝 c)) ∨
      A ∈ residualLyapunovIrregularCocycles T := by
  obtain ⟨M, _, hlin, hshift⟩ := exists_abs_cocycleLogNorm_comp_sub_le hT A
  let a : ℕ → X → ℝ := fun n x ↦ cocycleLogNorm T hT A n x
  have ha_bdd : ∀ n : ℕ, BddAbove (Set.range (a n)) := fun n ↦ by
    simpa only [← Set.image_univ] using
      isCompact_univ.bddAbove_image (cocycleLogNorm T hT A n).continuous.continuousOn
  let S : ℕ → ℝ := fun n ↦ ⨆ x : X, a n x
  have hS_sub : Subadditive S := fun m n ↦ ciSup_le fun x ↦
    (cocycleLogNorm_add_le T hT A m n x).trans
      (add_le_add (le_ciSup (ha_bdd m) (T^[n] x)) (le_ciSup (ha_bdd n) x))
  have hS_bdd : BddBelow (Set.range fun n : ℕ ↦ S n / n) := by
    refine ⟨min (-M) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.bot_lt
      refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ hn_pos]
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hx₀ : -((n : ℝ) * M) ≤ a n x₀ := (abs_le.mp (hlin n x₀)).1
      linarith [le_ciSup (ha_bdd n) x₀]
  let β : ℝ := hS_sub.lim
  have hS_lim : Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 β) := hS_sub.tendsto_lim hS_bdd
  by_cases hlow : ∀ (x : X) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, β - ε ≤ (n : ℝ)⁻¹ * a n x
  · refine Or.inl ⟨β, fun x ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (hlow x (ε / 2) (half_pos hε)).and
      ((hS_lim.eventually (Metric.ball_mem_nhds β (half_pos hε))).and (eventually_ge_atTop 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h1
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hl, hu, hn1⟩ := hN n hn
    have hupper : (n : ℝ)⁻¹ * a n x ≤ S n / n := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (ha_bdd n) x) (by positivity)
    have hu' : S n / n - β < ε / 2 := (abs_lt.mp (Real.dist_eq (S n / n) β ▸ hu)).2
    dsimp only [a, cocycleLogNorm_apply] at hl hupper
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine Or.inr ?_
    rw [mem_residualLyapunovIrregularCocycles_iff]
    push Not at hlow
    obtain ⟨x₀, δ, hδ, hfreq⟩ := hlow
    have hfreq' : ∀ N : ℕ, ∃ n ≥ N, (n : ℝ)⁻¹ * a n x₀ < β - δ :=
      Filter.frequently_atTop.mp hfreq
    let V : ℕ → ℕ → Set X := fun N m ↦
      ⋃ n ∈ Set.Ici (max N 1), {y : X | β - (1 : ℝ) / (m + 1) < (n : ℝ)⁻¹ * a n y}
    have hV_open : ∀ N m, IsOpen (V N m) := fun N m ↦
      isOpen_biUnion fun n _ ↦
        isOpen_lt continuous_const (continuous_const.mul (cocycleLogNorm T hT A n).continuous)
    have hV_dense : ∀ N m, Dense (V N m) := by
      intro N m
      rw [dense_iff_inter_open]
      intro U hU_open hU_ne
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hcov : Set.univ ⊆ ⋃ k : ℕ, T^[k] ⁻¹' U := by
        intro x _
        obtain ⟨y, hyU⟩ := hU_ne
        have hycl : y ∈ closure (Set.range fun k : ℕ ↦ T^[k] x) := by
          rw [hmin.closure_orbit_eq hT (mem_univ x)]
          exact mem_univ y
        obtain ⟨_, ⟨hyU', k, rfl⟩⟩ := mem_closure_iff.mp hycl U hU_open hyU
        exact mem_iUnion.mpr ⟨k, hyU'⟩
      obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun k : ℕ ↦ T^[k] ⁻¹' U)
        (fun k ↦ hU_open.preimage (hT.iterate k)) hcov
      let K : ℕ := F.sup id
      have hreach : ∀ x : X, ∃ k ≤ K, T^[k] x ∈ U := fun x ↦ by
        obtain ⟨k, hkF, hkx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
        exact ⟨k, Finset.le_sup (f := id) hkF, hkx⟩
      let C : ℝ := (K : ℝ) * (M + |β| + 1)
      have hSn_bound : ∀ n ≥ max N 1 + K, S n / n ≤ β - 1 / (m + 1) + C / n := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := by
          have : 1 ≤ n := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn_pos]
        refine (ciSup_le fun x ↦ ?_).trans_eq (by rw [add_mul, div_mul_cancel₀ _ hn_pos.ne'])
        obtain ⟨k, hkK, hkxU⟩ := hreach x
        have hnk : max N 1 ≤ n - k := by omega
        have hnotV : T^[k] x ∉ V N m := fun hmem ↦ by
          have : T^[k] x ∈ U ∩ V N m := ⟨hkxU, hmem⟩
          rwa [hdisj] at this
        have hnk_le : ((n - k : ℕ) : ℝ)⁻¹ * a (n - k) (T^[k] x) ≤ β - 1 / (m + 1) := by
          by_contra hlt
          rw [not_le] at hlt
          exact hnotV (mem_biUnion hnk hlt)
        have hnk_pos : (0 : ℝ) < (n - k : ℕ) := by
          have : 1 ≤ n - k := (le_max_right N 1).trans hnk
          exact_mod_cast this
        have hnk_mul : a (n - k) (T^[k] x) ≤ ((n - k : ℕ) : ℝ) * (β - 1 / (m + 1)) := by
          rwa [inv_mul_le_iff₀ hnk_pos] at hnk_le
        have hsub_add : a n x ≤ a (n - k) (T^[k] x) + a k x := by
          have := cocycleLogNorm_add_le T hT A (n - k) k x
          rwa [Nat.sub_add_cancel (by omega)] at this
        have hak : a k x ≤ k * M := (abs_le.mp (hlin k x)).2
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega)
        have h_diff : -(β - 1 / (m + 1)) + M ≤ M + |β| + 1 := by
          have hm1 : (1 : ℝ) / (m + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          linarith [neg_abs_le β]
        have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc
          a n x ≤ ((n - k : ℕ) : ℝ) * (β - 1 / (m + 1)) + k * M := by linarith
          _ = (n : ℝ) * (β - 1 / (m + 1)) + k * (-(β - 1 / (m + 1)) + M) := by
            rw [hcast]; ring
          _ ≤ (n : ℝ) * (β - 1 / (m + 1)) + k * (M + |β| + 1) := by gcongr
          _ ≤ (β - 1 / (m + 1)) * n + C := by
            have hk_le_K : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
            have hnonneg : 0 ≤ M + |β| + 1 := by positivity
            linarith [mul_le_mul_of_nonneg_right hk_le_K hnonneg]
      have hlim_rhs : Tendsto (fun n : ℕ ↦ β - 1 / ((m : ℝ) + 1) + C / n) atTop
          (𝓝 (β - 1 / ((m : ℝ) + 1))) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := β - 1 / ((m : ℝ) + 1))).add
            ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      have hle_lim : β ≤ β - 1 / ((m : ℝ) + 1) :=
        le_of_tendsto_of_tendsto hS_lim hlim_rhs
          (eventually_atTop.mpr ⟨max N 1 + K, hSn_bound⟩)
      have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    let W : ℕ → Set X := fun N ↦
      ⋃ n ∈ Set.Ici (max N 1), {y : X | (n : ℝ)⁻¹ * a n y < β - δ / 2}
    have hW_open : ∀ N, IsOpen (W N) := fun N ↦
      isOpen_biUnion fun n _ ↦
        isOpen_lt (continuous_const.mul (cocycleLogNorm T hT A n).continuous) continuous_const
    have hW_dense : ∀ N, Dense (W N) := by
      intro N
      rw [dense_iff_inter_open]
      intro U hU_open hU_ne
      obtain ⟨y₀, hy₀U⟩ := hU_ne
      have hy₀_cl : y₀ ∈ closure (Set.range fun k : ℕ ↦ T^[k] x₀) := by
        rw [hmin.closure_orbit_eq hT (mem_univ x₀)]
        exact mem_univ y₀
      obtain ⟨_, ⟨hkU, k, rfl⟩⟩ := mem_closure_iff.mp hy₀_cl U hU_open hy₀U
      have hiter_shift : ∀ m n : ℕ, |a n (T^[m] x₀) - a n x₀| ≤ 2 * m * M := by
        intro m n
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have h1 := hshift n (T^[m] x₀)
          have htri := abs_sub_le (a n (T (T^[m] x₀))) (a n (T^[m] x₀)) (a n x₀)
          push_cast
          linarith
      obtain ⟨n, hn, hnx₀⟩ := hfreq' (max (max N 1) (Nat.ceil (4 * k * M / δ) + 1))
      have hn_pos : (0 : ℝ) < n := by
        have : 1 ≤ n := (le_max_right N 1).trans ((le_max_left _ _).trans hn)
        exact_mod_cast this
      have hn_large : 4 * (k : ℝ) * M / δ < n := by
        have h1 : (Nat.ceil (4 * k * M / δ) : ℝ) + 1 ≤ n := by
          exact_mod_cast ((le_max_right _ _).trans hn)
        linarith [Nat.le_ceil (4 * (k : ℝ) * M / δ)]
      have hshift_n : (n : ℝ)⁻¹ * |a n (T^[k] x₀) - a n x₀| < δ / 2 := by
        have hle1 : (n : ℝ)⁻¹ * |a n (T^[k] x₀) - a n x₀| ≤ (n : ℝ)⁻¹ * (2 * k * M) :=
          mul_le_mul_of_nonneg_left (hiter_shift k n) (by positivity)
        have hlt2 : (n : ℝ)⁻¹ * (2 * k * M) < δ / 2 := by
          rw [inv_mul_lt_iff₀ hn_pos]
          have hmul : 4 * (k : ℝ) * M < δ * n := (div_lt_iff₀' hδ).mp hn_large
          linarith
        exact hle1.trans_lt hlt2
      have hmemW : T^[k] x₀ ∈ W N := by
        refine mem_biUnion ((le_max_left _ _).trans hn) ?_
        have hle_abs : a n (T^[k] x₀) - a n x₀ ≤ |a n (T^[k] x₀) - a n x₀| := le_abs_self _
        have hmul_le : (n : ℝ)⁻¹ * (a n (T^[k] x₀) - a n x₀) ≤
            (n : ℝ)⁻¹ * |a n (T^[k] x₀) - a n x₀| :=
          mul_le_mul_of_nonneg_left hle_abs (by positivity)
        rw [mem_ofPred_eq]
        linarith
      exact ⟨T^[k] x₀, hkU, hmemW⟩
    have hG_mem : ((⋂ N, ⋂ m, V N m) ∩ (⋂ N, W N)) ∈ residual X := by
      refine inter_mem (countable_iInter_mem.mpr fun N ↦ countable_iInter_mem.mpr fun m ↦ ?_)
        (countable_iInter_mem.mpr fun N ↦ ?_)
      · exact residual_of_dense_open (hV_open N m) (hV_dense N m)
      · exact residual_of_dense_open (hW_open N) (hW_dense N)
    refine mem_of_superset hG_mem fun x hx ↦ ?_
    rw [mem_lyapunovIrregularSet_iff]
    rintro ⟨c, hc⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < δ / 4)
    have hfreq_hi : ∀ N : ℕ, ∃ n ≥ N, β - δ / 4 < (n : ℝ)⁻¹ * a n x := fun N ↦ by
      obtain ⟨n, hn, hlt⟩ := mem_iUnion₂.mp (mem_iInter.mp (mem_iInter.mp hx.1 N) m)
      refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
      have hlt' : β - 1 / ((m : ℝ) + 1) < (n : ℝ)⁻¹ * a n x := by simpa [one_div] using hlt
      have h1 : 1 / ((m : ℝ) + 1) < δ / 4 := by simpa [one_div] using hm
      linarith
    have hfreq_lo : ∀ N : ℕ, ∃ n ≥ N, (n : ℝ)⁻¹ * a n x < β - δ / 2 := fun N ↦ by
      obtain ⟨n, hn, hlt⟩ := mem_iUnion₂.mp (mem_iInter.mp hx.2 N)
      exact ⟨n, (le_max_left N 1).trans hn, hlt⟩
    have hc_hi : β - δ / 4 ≤ c := by
      refine ge_of_tendsto_of_frequently hc (Filter.frequently_atTop.mpr fun N ↦ ?_)
      obtain ⟨n, hn, hlt⟩ := hfreq_hi N
      exact ⟨n, hn, hlt.le⟩
    have hc_lo : c ≤ β - δ / 2 := by
      refine le_of_tendsto_of_frequently hc (Filter.frequently_atTop.mpr fun N ↦ ?_)
      obtain ⟨n, hn, hlt⟩ := hfreq_lo N
      exact ⟨n, hn, hlt.le⟩
    linarith

end LyapunovDichotomy

/-! ### 6. `[Nontrivial]` witnesses on `ℝ` and `Matrix (Fin 2) (Fin 2) ℝ` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private noncomputable def shearMatrixUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma shearMatrixUnit_pow_zero_one (n : ℕ) :
    ((shearMatrixUnit ^ n : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : (shearMatrixUnit : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp [shearMatrixUnit]
    have h01 : (shearMatrixUnit : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by simp [shearMatrixUnit]
    have h10 : (shearMatrixUnit : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp [shearMatrixUnit]
    have h11 : (shearMatrixUnit : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp [shearMatrixUnit]
    have hpow11 : ∀ m : ℕ,
        ((shearMatrixUnit ^ m : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, h11, ihm]
          simp
    rw [h00, h01, ih, hpow11 n]
    push_cast
    ring

/-- Nontrivial distance and scaling witnesses for `Dynamics.cocycleDist`, `Dynamics.cocycleScale`,
`Dynamics.scalarCocycle`, and `Dynamics.cocycleIter` on `R = ℝ` and `R = Matrix (Fin 2) (Fin 2) ℝ`
over `Bool`. -/
theorem exists_nontrivial_cocycle_scale_and_iter_witnesses :
    (0 < cocycleDist (X := Bool) (R := ℝ) 1 (scalarCocycle (ContinuousMap.const Bool 1))) ∧
    (∃ A : C(Bool, (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      0 < cocycleDist (X := Bool) (R := Matrix (Fin 2) (Fin 2) ℝ) 1 A ∧
      cocycleIter (X := Bool) (R := Matrix (Fin 2) (Fin 2) ℝ) id A 2 true ≠ 1) ∧
    (cocycleLogNorm (X := Bool) (R := Matrix (Fin 2) (Fin 2) ℝ) id continuous_id
      (scalarCocycle (ContinuousMap.const Bool 1)) 1 true = 1) := by
  refine ⟨?_, ⟨ContinuousMap.const Bool shearMatrixUnit, ?_, ?_⟩, ?_⟩
  · refine (cocycleDist_nonneg _ _).lt_of_ne' ?_
    intro h0
    have heq := cocycleDist_eq_zero_iff.mp h0
    have hval := DFunLike.congr_fun heq true
    rw [one_apply, scalarCocycle_apply, ContinuousMap.const_apply] at hval
    have h1 : (1 : ℝ) = Real.exp 1 := by simpa using congrArg Units.val hval.symm
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  · refine (cocycleDist_nonneg _ _).lt_of_ne' ?_
    intro h0
    have heq := cocycleDist_eq_zero_iff.mp h0
    have hval := DFunLike.congr_fun heq true
    rw [one_apply, ContinuousMap.const_apply] at hval
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (congrArg Units.val hval)
    simp [shearMatrixUnit] at h01
  · intro h1
    have hpow : cocycleIter (X := Bool) (R := Matrix (Fin 2) (Fin 2) ℝ) id
        (ContinuousMap.const Bool shearMatrixUnit) 2 true = shearMatrixUnit ^ 2 := by
      simp [pow_two]
    rw [hpow] at h1
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (congrArg Units.val h1)
    rw [shearMatrixUnit_pow_zero_one 2] at h01
    norm_num at h01
  · simp

/-- Positive and negative witnesses for `Dynamics.lyapunovIrregularSet` on `ℝ` and
`Matrix (Fin 2) (Fin 2) ℝ` over the one-sided binary full shift `ℕ → Bool`, together with an
active minimal-dichotomy witness on `ZMod 2`. -/
theorem exists_nontrivial_lyapunovIrregularSet_witnesses :
    (∃ A : C(ℕ → Bool, (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      (lyapunovIrregularSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) A).Nonempty ∧
      (fun _ : ℕ ↦ false) ∉ lyapunovIrregularSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) A) ∧
    (lyapunovIrregularSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1))
      (1 : C(ℕ → Bool, ℝˣ)) = ∅) ∧
    (∃ c : ℝ, ∀ x : ZMod 2,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log ‖(cocycleIter (· + 1)
          (scalarCocycle (R := Matrix (Fin 2) (Fin 2) ℝ) (ContinuousMap.const (ZMod 2) 1)) n x :
          Matrix (Fin 2) (Fin 2) ℝ)‖) atTop (𝓝 c)) := by
  let T : (ℕ → Bool) → (ℕ → Bool) := fun x k ↦ x (k + 1)
  have hT : Continuous T := continuous_pi fun k ↦ continuous_apply (k + 1)
  let f : C(ℕ → Bool, ℝ) := ⟨fun x ↦ if x 0 then 1 else 0,
    Continuous.comp (g := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (f := fun x : ℕ → Bool ↦ x 0) continuous_of_discreteTopology (continuous_apply 0)⟩
  refine ⟨⟨scalarCocycle f, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_mem_birkhoffIrregularSet_shift_bool
    refine ⟨s, ?_⟩
    rw [lyapunovIrregularSet_scalarCocycle T hT f]
    rw [mem_birkhoffIrregularSet] at hs
    simpa only [T, f, ContinuousMap.coe_mk, mem_ofPred_eq, birkhoffAverage, smul_eq_mul,
      not_exists] using hs
  · rw [lyapunovIrregularSet_scalarCocycle T hT f]
    have hnot := notMem_birkhoffIrregularSet_const_false
    rw [mem_birkhoffIrregularSet] at hnot
    simpa only [T, f, ContinuousMap.coe_mk, mem_ofPred_eq, birkhoffAverage, smul_eq_mul,
      not_exists] using hnot
  · ext x
    simp only [mem_lyapunovIrregularSet_iff, cocycleIter_one_cocycle, Units.val_one, norm_one,
      Real.log_one, mul_zero, mem_empty_iff_false, iff_false, not_not]
    exact ⟨0, tendsto_const_nhds⟩
  · refine ⟨1, fun x ↦ ?_⟩
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log ‖(cocycleIter (· + 1)
          (scalarCocycle (R := Matrix (Fin 2) (Fin 2) ℝ) (ContinuousMap.const (ZMod 2) 1)) n x :
          Matrix (Fin 2) (Fin 2) ℝ)‖) = fun n : ℕ ↦ (n : ℝ)⁻¹ * n := by
      ext n
      rw [← cocycleLogNorm_apply (· + 1) (continuous_of_discreteTopology (α := ZMod 2)),
        cocycleLogNorm_scalarCocycle, birkhoffSum]
      simp [Finset.sum_const]
    rw [heq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [hn']

end Witnesses

end Dynamics
