module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.SimplexCovering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Small-Ball Lower Bounds for Convex Combinations of Polytope Vertices under Dirichlet Weights

Quantitative non-asymptotic lower bounds for the probability that a Dirichlet-weighted convex
combination `∑ k, β k • θ k` of `K` points `θ : Fin K → E` in a finite-dimensional real normed
space falls in an `ε`-ball around `η ∈ S := convexHull ℝ (Set.range θ)`, under standard Lean
axioms. The sharp exponent is `p + α * (K - p - 1)` for `α ≤ 1` (via Carathéodory's theorem on
`p := Convex.affineDim S`) and `α * K - 1` for `α > 1`.

## Main declarations

- `ProbabilityTheory.dirichletBallExponent`: sharp exponent, monotonicity, worst-case bound.
- `ProbabilityTheory.affineDim_convexHull_range_le`,
  `ProbabilityTheory.exists_caratheodory_weights_mem_convexHull`: Carathéodory decomposition.
- `ProbabilityTheory.dirichletLinearMap`, `ProbabilityTheory.dirichletSmallBallConst`: evaluation
  map `β ↦ ∑ k, β k • θ k` and explicit positive prefactor.
- `ProbabilityTheory.map_dirichletLinearMap_ball_inter_ge` and variants: open/closed ball,
  worst-case, `Metric.euclideanStdSimplex V` (`R = 1`), and compact-interval uniform bounds.
- `ProbabilityTheory.exists_dirichletSmallBall_fin_two_witness`,
  `ProbabilityTheory.exists_dirichletBallExponent_collinear_fin_three_sharp`: sharpness witnesses.

## References

* Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen, *Learning topic hierarchies by
  tree-directed latent variable models*, arXiv:2408.14327 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Dirichlet small-ball exponent -/

section Exponent

/-- Sharp small-ball exponent for symmetric `Dirichlet(α, ..., α)` weights on `K` vertices
whose convex hull has affine dimension `p`: equals `p + α * (K - p - 1)` for `α ≤ 1` and
`α * K - 1` for `α > 1`. -/
def dirichletBallExponent (K p : ℕ) (α : ℝ) : ℝ :=
  if α ≤ 1 then (p : ℝ) + α * ((K : ℝ) - p - 1) else α * K - 1

/-- Definitional unfolding of `dirichletBallExponent`. -/
theorem dirichletBallExponent_def (K p : ℕ) (α : ℝ) : dirichletBallExponent K p α =
    if α ≤ 1 then (p : ℝ) + α * ((K : ℝ) - p - 1) else α * K - 1 := by rfl

/-- Evaluation of `dirichletBallExponent` for concentration `α ≤ 1`. -/
@[simp]
theorem dirichletBallExponent_of_le_one (K p : ℕ) {α : ℝ} (hα : α ≤ 1) :
    dirichletBallExponent K p α = (p : ℝ) + α * ((K : ℝ) - p - 1) := by
  rw [dirichletBallExponent_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- Evaluation of `dirichletBallExponent` for concentration `α > 1`. -/
@[simp]
theorem dirichletBallExponent_of_one_lt (K p : ℕ) {α : ℝ} (hα : 1 < α) :
    dirichletBallExponent K p α = α * K - 1 := by
  rw [dirichletBallExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hα)]

/-- At `K = 1` and `p = 0`, the small-ball exponent equals `max 0 (α - 1)`. -/
@[simp]
theorem dirichletBallExponent_one_zero (α : ℝ) : dirichletBallExponent 1 0 α = max 0 (α - 1) := by
  by_cases hα : α ≤ 1; · simp [hα]
  · have hlt := lt_of_not_ge hα; simp [hlt, (sub_pos.mpr hlt).le]

/-- At `p = K - 1` with `1 ≤ K`, the small-ball exponent equals `max 1 α * K - 1`. -/
@[simp]
theorem dirichletBallExponent_sub_one_eq_worst {K : ℕ} (hK : 1 ≤ K) (α : ℝ) :
    dirichletBallExponent K (K - 1) α = max 1 α * K - 1 := by
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
  by_cases hα : α ≤ 1
  · rw [dirichletBallExponent_of_le_one _ _ hα, hcast, max_eq_left hα]; ring
  · have hlt := lt_of_not_ge hα; rw [dirichletBallExponent_of_one_lt _ _ hlt, max_eq_right hlt.le]

/-- For `1 ≤ K`, `p ≤ K - 1`, and `0 ≤ α`, `dirichletBallExponent K p α` is nonnegative. -/
theorem dirichletBallExponent_nonneg {K p : ℕ} {α : ℝ} (hK : 1 ≤ K) (hp : p ≤ K - 1)
    (hα : 0 ≤ α) : 0 ≤ dirichletBallExponent K p α := by
  by_cases hα1 : α ≤ 1
  · rw [dirichletBallExponent_of_le_one _ _ hα1]
    have hp1 : (p : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : p + 1 ≤ K)
    exact add_nonneg (Nat.cast_nonneg p) (mul_nonneg hα (by linarith))
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlt := lt_of_not_ge hα1; rw [dirichletBallExponent_of_one_lt _ _ hlt]; nlinarith

/-- Monotonicity of `dirichletBallExponent K p α` with respect to the affine dimension `p`. -/
theorem dirichletBallExponent_mono_affineDim {K p q : ℕ} {α : ℝ} (hpq : p ≤ q) :
    dirichletBallExponent K p α ≤ dirichletBallExponent K q α := by
  by_cases hα : α ≤ 1
  · rw [dirichletBallExponent_of_le_one _ _ hα, dirichletBallExponent_of_le_one _ _ hα]
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
    nlinarith
  · have hlt := lt_of_not_ge hα
    rw [dirichletBallExponent_of_one_lt _ _ hlt, dirichletBallExponent_of_one_lt _ _ hlt]

/-- Comparison against the worst-case full-simplex exponent `max 1 α * K - 1`. -/
theorem dirichletBallExponent_le_worst {K p : ℕ} {α : ℝ} (hK : 1 ≤ K) (hp : p ≤ K - 1) :
    dirichletBallExponent K p α ≤ max 1 α * K - 1 := by
  rw [← dirichletBallExponent_sub_one_eq_worst hK α]
  exact dirichletBallExponent_mono_affineDim hp

end Exponent

/-! ### 2. Barycentric Carathéodory decomposition -/

section Caratheodory

private lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl (fun i : ι ↦ i = i₀), Fintype.card_subtype_eq]

/-- The affine dimension of `convexHull ℝ (Set.range θ)` for a family `θ : ι → E` on a nonempty
finite index type is at most `Fintype.card ι - 1`. -/
theorem affineDim_convexHull_range_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (θ : ι → E) :
    Convex.affineDim (convexHull ℝ (Set.range θ)) ≤ Fintype.card ι - 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  let f : {i : ι // i ≠ i₀} → E := fun j ↦ θ j.val - θ i₀
  have hle : vectorSpan ℝ (Set.range θ) ≤ Submodule.span ℝ (Set.range f) := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hmem : ∀ k : ι, θ k - θ i₀ ∈ Submodule.span ℝ (Set.range f) := fun k ↦ by
      by_cases hk : k = i₀; · subst hk; simp
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    change θ i - θ j ∈ Submodule.span ℝ (Set.range f)
    rw [show θ i - θ j = (θ i - θ i₀) - (θ j - θ i₀) by abel]
    exact (Submodule.span ℝ (Set.range f)).sub_mem (hmem i) (hmem j)
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range f)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range f)
  exact ((Submodule.finrank_mono hle).trans (finrank_range_le_card f)).trans_eq
    (card_subtype_ne i₀)

/-- **Barycentric Carathéodory decomposition**: every point `η` in the convex hull of a finite
family `θ : ι → E` admits nonnegative weights totaling `1` supported on a nonempty subset
`T : Finset ι` of size at most `Convex.affineDim (convexHull ℝ (Set.range θ)) + 1`. -/
theorem exists_caratheodory_weights_mem_convexHull {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (θ : ι → E) {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ Convex.affineDim (convexHull ℝ (Set.range θ)) + 1 ∧
      ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k ∉ T, w k = 0) ∧
        ∑ k, w k = 1 ∧ ∑ k, w k • θ k = η := by
  classical
  rw [convexHull_eq_union] at hη; simp only [Set.mem_iUnion, exists_prop] at hη
  obtain ⟨t, ht_sub, ht_ind, hη_t⟩ := hη
  have ht_ne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hη_t
  rw [t.convexHull_eq] at hη_t; simp only [Set.mem_ofPred_eq] at hη_t
  obtain ⟨f, hf_nn, hf_sum, hf_comb⟩ := hη_t
  choose kOf hkOf using (fun y : t ↦ ht_sub
      (Finset.mem_coe.mpr y.property) : ∀ y : t, ∃ k, θ k = y.val)
  have hkOf_inj : Function.Injective kOf :=
    fun y₁ y₂ heq ↦ Subtype.ext (by rw [← hkOf y₁, ← hkOf y₂, heq])
  let T : Finset ι := Finset.univ.image kOf
  have hT_ne : T.Nonempty :=
    ⟨kOf ⟨ht_ne.choose, ht_ne.choose_spec⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hT_card : T.card = t.card := by
    rw [Finset.card_image_of_injective _ hkOf_inj, Finset.card_univ, Fintype.card_coe]
  have ht_dim : t.card ≤ Convex.affineDim (convexHull ℝ (Set.range θ)) + 1 := by
    have hne : Nonempty t := ⟨⟨ht_ne.choose, ht_ne.choose_spec⟩⟩
    have hcard := ht_ind.finrank_vectorSpan_add_one; rw [Fintype.card_coe] at hcard
    have hsub : Set.range ((↑) : t → E) ⊆ convexHull ℝ (Set.range θ) :=
      (Subtype.range_coe (s := (t : Set E))).symm ▸
        ht_sub.trans (subset_convexHull ℝ (Set.range θ))
    rw [← hcard, ← Convex.affineDim_def]
    exact Nat.add_le_add_right (Convex.affineDim_mono hsub) 1
  let w : ι → ℝ := fun k ↦ if hk : ∃ y : t, kOf y = k then f hk.choose.val else 0
  have hw_nmem : ∀ k ∉ T, w k = 0 := fun k hkT ↦ dite_eq_right_iff.mpr fun ⟨y, hy⟩ ↦
    absurd (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩) hkT
  have hw_eval : ∀ y : t, w (kOf y) = f y.val := fun y ↦ by
    dsimp [w]; split_ifs with h
    · exact congrArg (fun z : t ↦ f z.val) (hkOf_inj h.choose_spec)
    · exact absurd ⟨y, rfl⟩ h
  refine ⟨T, hT_ne, hT_card ▸ ht_dim, w, fun k ↦ ?_, hw_nmem, ?_, ?_⟩
  · dsimp [w]; split_ifs with hk
    · exact hf_nn _ hk.choose.property
    · exact le_rfl
  · calc ∑ k : ι, w k = ∑ k ∈ T, w k :=
          (Finset.sum_subset (Finset.subset_univ T) fun k _ hk ↦ hw_nmem k hk).symm
      _ = ∑ y : t, w (kOf y) := Finset.sum_image fun a _ b _ h ↦ hkOf_inj h
      _ = ∑ y ∈ t, f y :=
          (Finset.sum_congr rfl fun y _ ↦ hw_eval y).trans (Finset.sum_coe_sort t f)
      _ = 1 := hf_sum
  · calc ∑ k : ι, w k • θ k = ∑ k ∈ T, w k • θ k := (Finset.sum_subset (Finset.subset_univ T)
          fun k _ hk ↦ by rw [hw_nmem k hk, zero_smul]).symm
      _ = ∑ y : t, w (kOf y) • θ (kOf y) := Finset.sum_image fun a _ b _ h ↦ hkOf_inj h
      _ = ∑ y ∈ t, f y • y := (Finset.sum_congr rfl fun y _ ↦ by rw [hw_eval y, hkOf y]).trans
          (Finset.sum_coe_sort t fun y ↦ f y • y)
      _ = η := by simpa [Finset.centerMass_eq_of_sum_1 _ id hf_sum] using hf_comb

end Caratheodory

/-! ### 3. Linear convex-combination map and small-ball prefactor -/

section LinearMapAndConst

/-- Convex-combination evaluation map `β ↦ ∑ k, β k • θ k` on `EuclideanSpace ℝ ι`. -/
def dirichletLinearMap {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (θ : ι → E) (β : EuclideanSpace ℝ ι) : E := ∑ k, β k • θ k

/-- Definitional unfolding of `dirichletLinearMap`. -/
theorem dirichletLinearMap_def {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (θ : ι → E) : dirichletLinearMap θ = fun β ↦ ∑ k, β k • θ k := by rfl

/-- Coordinatewise evaluation of `dirichletLinearMap`. -/
@[simp, grind =]
theorem dirichletLinearMap_apply {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (θ : ι → E) (β : EuclideanSpace ℝ ι) : dirichletLinearMap θ β = ∑ k, β k • θ k := by rfl

/-- Continuity of `dirichletLinearMap θ` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_dirichletLinearMap {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (θ : ι → E) :
    Continuous (dirichletLinearMap θ) := by
  change Continuous (fun β : EuclideanSpace ℝ ι ↦ ∑ k, β k • θ k)
  exact continuous_finsetSum _ fun k _ ↦
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).smul continuous_const

/-- Measurability of `dirichletLinearMap θ` into any Borel measurable space. -/
@[fun_prop]
theorem measurable_dirichletLinearMap {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [MeasurableSpace E] [BorelSpace E] (θ : ι → E) : Measurable (dirichletLinearMap θ) :=
  (continuous_dirichletLinearMap θ).measurable

/-- Explicit positive prefactor for the Dirichlet small-ball lower bound on `K` vertices of
norm at most `R`, concentration `α`, and affine dimension `p`. -/
def dirichletSmallBallConst (K p : ℕ) (α R : ℝ) : ℝ :=
  (Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K) *
    (if α ≤ 1 then (1 / 2 : ℝ) ^ (K - 1) else (2 / (3 * (K : ℝ))) ^ (α - 1)) *
    (6 * (K : ℝ) * max 1 R) ^ (-(dirichletBallExponent K p α))

/-- Definitional unfolding of `dirichletSmallBallConst`. -/
theorem dirichletSmallBallConst_def (K p : ℕ) (α R : ℝ) : dirichletSmallBallConst K p α R =
    (Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K) *
      (if α ≤ 1 then (1 / 2 : ℝ) ^ (K - 1) else (2 / (3 * (K : ℝ))) ^ (α - 1)) *
      (6 * (K : ℝ) * max 1 R) ^ (-(dirichletBallExponent K p α)) := by rfl

/-- Positivity of `dirichletSmallBallConst K p α R` for `1 ≤ K` and `0 < α`. -/
theorem dirichletSmallBallConst_pos {K : ℕ} (hK : 1 ≤ K) (p : ℕ) {α : ℝ}
    (hα : 0 < α) (R : ℝ) : 0 < dirichletSmallBallConst K p α R := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmid : 0 < if α ≤ 1 then (1 / 2 : ℝ) ^ (K - 1) else (2 / (3 * (K : ℝ))) ^ (α - 1) := by
    split_ifs
    · positivity
    · exact Real.rpow_pos_of_pos (by positivity) _
  rw [dirichletSmallBallConst_def]
  exact mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (mul_pos hK_pos hα))
    (pow_pos (Real.Gamma_pos_of_pos hα) K)) hmid) (Real.rpow_pos_of_pos (by positivity) _)

/-- At `K = 1` and `p = 0`, `dirichletSmallBallConst 1 0 α R ≤ 1` for `0 < α`. -/
theorem dirichletSmallBallConst_le_one_of_one {α : ℝ} (hα : 0 < α) (R : ℝ) :
    dirichletSmallBallConst 1 0 α R ≤ 1 := by
  rw [dirichletSmallBallConst_def]
  have hΓ : Real.Gamma (((1 : ℕ) : ℝ) * α) / (Real.Gamma α) ^ 1 = 1 := by
    simp [div_self (Real.Gamma_pos_of_pos hα).ne']
  have hbase : (1 : ℝ) ≤ 6 * ((1 : ℕ) : ℝ) * max 1 R := by
    have hR1 := le_max_left 1 R; norm_num; linarith
  rw [hΓ, one_mul]; by_cases hα1 : α ≤ 1; · simp [hα1]
  · have hlt := lt_of_not_ge hα1; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα1]
    have h1 : ((2 : ℝ) / (3 * ((1 : ℕ) : ℝ))) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (sub_pos.mpr hlt).le
    have h2 : (6 * ((1 : ℕ) : ℝ) * max 1 R) ^ (-(dirichletBallExponent 1 0 α)) ≤ 1 := by
      rw [dirichletBallExponent_of_one_lt _ _ hlt]
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num; linarith)
    simpa only [one_mul] using mul_le_mul h1 h2 (by positivity) (by norm_num)

/-- Monotonicity of `dirichletSmallBallConst` with respect to replacing `p` by `K - 1`. -/
theorem dirichletSmallBallConst_worst_le {K p : ℕ} (hK : 1 ≤ K) (hp : p ≤ K - 1)
    {α : ℝ} (hα : 0 < α) (R : ℝ) :
    dirichletSmallBallConst K (K - 1) α R ≤ dirichletSmallBallConst K p α R := by
  rw [dirichletSmallBallConst_def, dirichletSmallBallConst_def]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hΓ_nn : 0 ≤ Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K :=
    div_nonneg (Real.Gamma_pos_of_pos (mul_pos (by positivity) hα)).le
      (pow_nonneg (Real.Gamma_pos_of_pos hα).le _)
  have hbase : 1 ≤ 6 * (K : ℝ) * max 1 R := by have hR1 := le_max_left 1 R; nlinarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase
    (neg_le_neg (dirichletBallExponent_mono_affineDim hp)))
    (mul_nonneg hΓ_nn (by split_ifs <;> positivity))

end LinearMapAndConst

/-! ### 4. Small-ball lower bound theorems -/

section SmallBallTheorems

private def smallBallDelta (K : ℕ) (R ε : ℝ) : ℝ := ε / (6 * (K : ℝ) * max 1 R)

private def smallBallBox {K : ℕ} (T : Finset (Fin K)) (i₀ : Fin K) (w : Fin K → ℝ)
    (δ₀ : ℝ) (j : {i : Fin K // i ≠ i₀}) : Set ℝ :=
  if j.val ∈ T ∧ 2 * δ₀ < w j.val then Set.Icc (w j.val - δ₀) (w j.val) else Set.Icc δ₀ (2 * δ₀)

private def smallBallChartConst (K tCard : ℕ) (α δ₀ : ℝ) : ℝ :=
  (Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K) *
    (if α ≤ 1 then (1 / 2 : ℝ) ^ (K - 1) * δ₀ ^ ((α - 1) * ((K - tCard : ℕ) : ℝ))
     else (2 / (3 * (K : ℝ))) ^ (α - 1) * δ₀ ^ ((α - 1) * ((K - 1 : ℕ) : ℝ)))

private lemma smallBall_box_containment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (θ : Fin K → E) {R : ℝ} (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R)
    {T : Finset (Fin K)} {i₀ : Fin K} {w : Fin K → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_nmem : ∀ k ∉ T, w k = 0) (hw_sum : ∑ k, w k = 1)
    (hw_max : ∀ k ∈ T, w k ≤ w i₀) {η : E} (hη : ∑ k, w k • θ k = η)
    {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    let δ₀ := smallBallDelta K R ε
    ∀ x ∈ Set.pi Set.univ (smallBallBox T i₀ w δ₀),
      (∀ j, δ₀ ≤ x j) ∧ (∀ j, x j ≤ 1) ∧ (∀ j, j.val ∉ T → x j ≤ 2 * δ₀) ∧
      (2 / (3 * (K : ℝ)) ≤ 1 - ∑ j, x j ∧ 1 - ∑ j, x j ≤ 1) ∧
      x ∈ TauCeti.Probability.dirichletChartRegion i₀ ∧
      dirichletLinearMap θ (TauCeti.Probability.dirichletChart i₀ x) ∈
        Metric.ball η ε ∩ convexHull ℝ (Set.range θ) := by
  intro δ₀ x hx
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr i₀.pos
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀, smallBallDelta]; positivity
  have hw_i₀_lb : 1 / (K : ℝ) ≤ w i₀ := by
    have hsumT : ∑ k ∈ T, w k = 1 :=
      (Finset.sum_subset (Finset.subset_univ T) fun k _ hk ↦ hw_nmem k hk).trans hw_sum
    have hT_le : (T.card : ℝ) ≤ K := by
      exact_mod_cast T.card_le_univ.trans_eq (Fintype.card_fin K)
    have h1 : 1 ≤ (T.card : ℝ) * w i₀ := by
      simpa [Finset.sum_const, nsmul_eq_mul, hsumT] using
        Finset.sum_le_sum (f := w) (g := fun _ ↦ w i₀) hw_max
    exact (div_le_iff₀ hK_pos).mpr (by nlinarith [hw_nn i₀])
  have h2Kδ : 2 * (K : ℝ) * δ₀ ≤ w i₀ / 3 := by
    have hcalc : 2 * (K : ℝ) * δ₀ = ε / (3 * max 1 R) := by
      dsimp [δ₀, smallBallDelta]; field_simp; ring
    have hR1 := le_max_left 1 R
    have h1 : ε / (3 * max 1 R) ≤ (1 / (K : ℝ)) / 3 :=
      (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right hεK (by norm_num))
    linarith
  have hm : ∀ j : {i : Fin K // i ≠ i₀}, x j ∈ smallBallBox T i₀ w δ₀ j :=
    fun j ↦ hx j (Set.mem_univ j)
  have hxj_lb : ∀ j, δ₀ ≤ x j := fun j ↦ by
    have h := hm j; dsimp [smallBallBox] at h
    split_ifs at h with hc
    · linarith [h.1, hc.2]
    · exact h.1
  have hxj_pos : ∀ j, 0 < x j := fun j ↦ lt_of_lt_of_le hδ₀_pos (hxj_lb j)
  have hxj_le_sum : ∀ j, x j ≤ w j.val + 2 * δ₀ := fun j ↦ by
    have h := hm j; dsimp [smallBallBox] at h
    split_ifs at h
    · linarith [h.2]
    · linarith [h.2, hw_nn j.val]
  have hxj_abs : ∀ j, |x j - w j.val| ≤ 2 * δ₀ := fun j ↦ by
    have h := hm j; dsimp [smallBallBox] at h; split_ifs at h with hc
    · rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · have hwj : w j.val ≤ 2 * δ₀ :=
        (not_and_or.mp hc).elim (fun hn ↦ by rw [hw_nmem j.val hn]; linarith) not_lt.mp
      rw [abs_le]; constructor <;> linarith [h.1, h.2, hw_nn j.val]
  have hxj_notT : ∀ j : {i : Fin K // i ≠ i₀}, j.val ∉ T → x j ≤ 2 * δ₀ := fun j hj ↦ by
    have h := hm j; dsimp [smallBallBox] at h
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hj] at h; exact h.2
  have hsum_w_sub : ∑ j : {i : Fin K // i ≠ i₀}, w j.val = 1 - w i₀ := by
    have hsp := Fintype.sum_eq_add_sum_subtype_ne w i₀; linarith
  have hcard_ne : (Fintype.card {i : Fin K // i ≠ i₀} : ℝ) ≤ K := by
    rw [card_subtype_ne i₀, Fintype.card_fin]; exact_mod_cast Nat.sub_le K 1
  have hsum_x_le : ∑ j : {i : Fin K // i ≠ i₀}, x j ≤ 1 - (2 / 3 : ℝ) * w i₀ := by
    have h1 : ∑ j : {i : Fin K // i ≠ i₀}, x j ≤
        (1 - w i₀) + (Fintype.card {i : Fin K // i ≠ i₀} : ℝ) * (2 * δ₀) :=
      (Finset.sum_le_sum fun j _ ↦ hxj_le_sum j).trans_eq <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_w_sub]
    nlinarith [mul_le_mul_of_nonneg_right hcard_ne (by linarith : 0 ≤ 2 * δ₀)]
  have hrem_lb : 2 / (3 * (K : ℝ)) ≤ 1 - ∑ j : {i : Fin K // i ≠ i₀}, x j := by
    have h2 : 2 / (3 * (K : ℝ)) ≤ (2 / 3 : ℝ) * w i₀ := by
      rw [show 2 / (3 * (K : ℝ)) = (2 / 3 : ℝ) * (1 / (K : ℝ)) by ring]; gcongr
    linarith
  have hsum_x_lt : ∑ j : {i : Fin K // i ≠ i₀}, x j < 1 := by
    linarith [show (0 : ℝ) < 2 / (3 * (K : ℝ)) by positivity]
  have hx_reg : x ∈ TauCeti.Probability.dirichletChartRegion i₀ :=
    TauCeti.Probability.mem_dirichletChartRegion_iff.mpr ⟨hxj_pos, hsum_x_lt⟩
  let β := TauCeti.Probability.dirichletChart i₀ x
  have hmem_S : dirichletLinearMap θ β ∈ convexHull ℝ (Set.range θ) := by
    rw [dirichletLinearMap_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ (TauCeti.Probability.dirichletChart_pos
      hx_reg k).le) (TauCeti.Probability.sum_dirichletChart i₀ x)
      fun k _ ↦ subset_convexHull ℝ (Set.range θ) (Set.mem_range_self k)
  have hsum_abs_sub : ∑ j : {i : Fin K // i ≠ i₀}, |x j - w j.val| ≤ 2 * (K : ℝ) * δ₀ :=
    ((Finset.sum_le_sum fun j _ ↦ hxj_abs j).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hcard_ne (by linarith : 0 ≤ 2 * δ₀)])
  have hL1 : ∑ k : Fin K, |β k - w k| ≤ 4 * (K : ℝ) * δ₀ := by
    have hβ_i₀ : |β i₀ - w i₀| ≤ ∑ j : {i : Fin K // i ≠ i₀}, |x j - w j.val| := by
      have hdiff : β i₀ - w i₀ = ∑ j : {i : Fin K // i ≠ i₀}, (w j.val - x j) := by
        rw [TauCeti.Probability.dirichletChart_apply_self, Finset.sum_sub_distrib]; linarith
      rw [hdiff]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by rw [abs_sub_comm])
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun k ↦ |β k - w k|) i₀]
    have htail : ∑ j : {i : Fin K // i ≠ i₀}, |β j.val - w j.val| =
        ∑ j : {i : Fin K // i ≠ i₀}, |x j - w j.val| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.Probability.dirichletChart_apply_coe]
    linarith
  have hdist : dist (dirichletLinearMap θ β) η < ε := by
    rw [dist_eq_norm, dirichletLinearMap_apply, ← hη, ← Finset.sum_sub_distrib]
    have hsub : ∑ k : Fin K, (β k • θ k - w k • θ k) = ∑ k : Fin K, (β k - w k) • θ k :=
      Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
    have hnorm : ‖∑ k : Fin K, (β k - w k) • θ k‖ ≤ (4 * (K : ℝ) * δ₀) * R :=
      (norm_sum_le _ _).trans <| ((Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hθ k)
          (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hL1 hR.le)
    have hcalc : (4 * (K : ℝ) * δ₀) * R = (2 / 3 : ℝ) * (R / max 1 R) * ε := by
      dsimp [δ₀, smallBallDelta]; field_simp; ring
    have hRdiv : R / max 1 R ≤ 1 := (div_le_one (by positivity)).mpr (le_max_right 1 R)
    rw [hsub]; nlinarith
  exact ⟨hxj_lb, fun j ↦ (Finset.single_le_sum (fun i _ ↦ (hxj_pos i).le)
    (Finset.mem_univ j)).trans hsum_x_lt.le, hxj_notT,
    ⟨hrem_lb, sub_le_self 1 (Finset.sum_nonneg fun j _ ↦ (hxj_pos j).le)⟩,
    hx_reg, ⟨hdist, hmem_S⟩⟩

private lemma smallBall_chart_pdf_lower_bound
    {K p : ℕ} (hK : 1 ≤ K) {T : Finset (Fin K)} {i₀ : Fin K} (hi₀ : i₀ ∈ T)
    (hT_le : T.card ≤ p + 1) (α R : ℝ) (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    let δ₀ := smallBallDelta K R ε
    let C_pdf := smallBallChartConst K T.card α δ₀
    (0 ≤ C_pdf) ∧
    (∀ x : {i : Fin K // i ≠ i₀} → ℝ,
      (∀ j, δ₀ ≤ x j) → (∀ j, x j ≤ 1) → (∀ j, j.val ∉ T → x j ≤ 2 * δ₀) →
      (2 / (3 * (K : ℝ)) ≤ 1 - ∑ j, x j ∧ 1 - ∑ j, x j ≤ 1) →
      x ∈ TauCeti.Probability.dirichletChartRegion i₀ →
      C_pdf ≤ TauCeti.Probability.dirichletChartPDFReal (fun _ : Fin K ↦ α) i₀ x) ∧
    (dirichletSmallBallConst K p α R * ε ^ dirichletBallExponent K p α ≤
      C_pdf * δ₀ ^ (K - 1)) := by
  intro δ₀ C_pdf
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1R : (1 : ℝ) ≤ max 1 R := le_max_left 1 R
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀, smallBallDelta]; positivity
  have hδ₀_le1 : δ₀ ≤ 1 := by
    dsimp [δ₀, smallBallDelta]; rw [div_le_one (by positivity)]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hε1 : ε ≤ 1 := hεK.trans ((div_le_one hK_pos).mpr hK1); nlinarith
  have hΓ_pos : 0 < Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K :=
    div_pos (Real.Gamma_pos_of_pos (mul_pos hK_pos hα)) (pow_pos (Real.Gamma_pos_of_pos hα) K)
  have hC_nn : 0 ≤ C_pdf := by
    dsimp [C_pdf, smallBallChartConst]; refine mul_nonneg hΓ_pos.le ?_; split_ifs <;> positivity
  have hT_card_ge1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hT_card_leK : T.card ≤ K := T.card_le_univ.trans_eq (Fintype.card_fin K)
  refine ⟨hC_nn, ?_, ?_⟩
  · intro x hlb hub hnotT hrem hx_reg
    rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx_reg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.prod_const]
    have hrem_pos : 0 < 1 - ∑ j, x j :=
      sub_pos.mpr (TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx_reg).2
    by_cases hα1 : α ≤ 1
    · have hexp_nonpos : α - 1 ≤ 0 := sub_nonpos.mpr hα1
      have hrem_ge1 : 1 ≤ (1 - ∑ j, x j) ^ (α - 1) := by
        simpa using Real.rpow_le_rpow_of_nonpos hrem_pos hrem.2 hexp_nonpos
      let S₀ : Finset {i : Fin K // i ≠ i₀} := Finset.univ.filter fun j ↦ j.val ∈ T
      have hS₀_img : S₀.image Subtype.val = T.erase i₀ := by
        ext k; simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        exact ⟨fun ⟨j, hjT, hj⟩ ↦ hj ▸ ⟨j.property, hjT⟩, fun ⟨hne, hkT⟩ ↦ ⟨⟨k, hne⟩, hkT, rfl⟩⟩
      have hS₀c_card : S₀ᶜ.card = K - T.card := by
        have hS₀_card : S₀.card = T.card - 1 := by
          rw [← Finset.card_image_of_injective S₀ Subtype.val_injective, hS₀_img,
            Finset.card_erase_of_mem hi₀]
        have hadd := Finset.card_add_card_compl S₀
        rw [card_subtype_ne i₀, Fintype.card_fin, hS₀_card] at hadd; omega
      have hprod_S₀ : 1 ≤ ∏ j ∈ S₀, x j ^ (α - 1) := by
        rw [← Finset.prod_const_one]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
          simpa using Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hδ₀_pos (hlb j)) (hub j)
            hexp_nonpos
      have hprod_S₀c : ((2 * δ₀) ^ (α - 1)) ^ (K - T.card) ≤ ∏ j ∈ S₀ᶜ, x j ^ (α - 1) := by
        rw [← hS₀c_card, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun j hj ↦
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hδ₀_pos (hlb j))
            (hnotT j (by simpa [S₀] using hj)) hexp_nonpos
      have h2_lb : (1 / 2 : ℝ) ^ (K - 1) ≤ (2 ^ (α - 1)) ^ (K - T.card) := by
        have h2a : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (α - 1) := by
          simpa [Real.rpow_neg_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : (-1 : ℝ) ≤ α - 1)
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans
          (pow_le_pow_left₀ (by norm_num) h2a _)
      have h2_prod : (1 / 2 : ℝ) ^ (K - 1) * δ₀ ^ ((α - 1) * ((K - T.card : ℕ) : ℝ)) ≤
          ((2 * δ₀) ^ (α - 1)) ^ (K - T.card) := by
        rw [Real.mul_rpow (by norm_num) hδ₀_pos.le, mul_pow,
          ← Real.rpow_natCast (δ₀ ^ (α - 1)) (K - T.card), ← Real.rpow_mul hδ₀_pos.le]
        exact mul_le_mul_of_nonneg_right h2_lb (Real.rpow_nonneg hδ₀_pos.le _)
      dsimp [C_pdf, smallBallChartConst]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hα1 h, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2_prod.trans ?_) hΓ_pos.le
      have hmul : ((2 * δ₀) ^ (α - 1)) ^ (K - T.card) ≤
          (∏ j ∈ S₀, x j ^ (α - 1)) * (∏ j ∈ S₀ᶜ, x j ^ (α - 1)) := by
        simpa using mul_le_mul hprod_S₀ hprod_S₀c (by positivity) (by positivity)
      rw [Finset.prod_mul_prod_compl] at hmul
      exact hmul.trans (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg
        (lt_of_lt_of_le hδ₀_pos (hlb j)).le _) hrem_ge1)
    · have hexp_nn : 0 ≤ α - 1 := (sub_pos.mpr (lt_of_not_ge hα1)).le
      have hrem_lb : (2 / (3 * (K : ℝ))) ^ (α - 1) ≤ (1 - ∑ j, x j) ^ (α - 1) :=
        Real.rpow_le_rpow (by positivity) hrem.1 hexp_nn
      have hprod_lb : δ₀ ^ ((α - 1) * ((K - 1 : ℕ) : ℝ)) ≤
          ∏ j : {i : Fin K // i ≠ i₀}, x j ^ (α - 1) :=
        (by rw [Finset.prod_const, Finset.card_univ, card_subtype_ne i₀, Fintype.card_fin,
            Real.rpow_mul hδ₀_pos.le, Real.rpow_natCast] :
          δ₀ ^ ((α - 1) * ((K - 1 : ℕ) : ℝ)) = ∏ _ : {i : Fin K // i ≠ i₀}, δ₀ ^ (α - 1)).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hδ₀_pos.le _)
            fun j _ ↦ Real.rpow_le_rpow hδ₀_pos.le (hlb j) hexp_nn)
      dsimp [C_pdf, smallBallChartConst]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα1, mul_assoc (Real.Gamma ((K : ℝ) * α) / _)]
      refine mul_le_mul_of_nonneg_left ?_ hΓ_pos.le
      rw [mul_comm ((2 / (3 * (K : ℝ))) ^ (α - 1))]
      exact mul_le_mul hprod_lb hrem_lb (by positivity)
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (lt_of_lt_of_le hδ₀_pos (hlb j)).le _)
  · have hbase_pos : 0 < 6 * (K : ℝ) * max 1 R := by positivity
    have hδ₀_rpow : ∀ e : ℝ, (6 * (K : ℝ) * max 1 R) ^ (-e) * ε ^ e = δ₀ ^ e := fun e ↦ by
      dsimp [δ₀, smallBallDelta]
      rw [Real.div_rpow hε.le hbase_pos.le, Real.rpow_neg hbase_pos.le, div_eq_mul_inv, mul_comm]
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
    rw [dirichletSmallBallConst_def, mul_assoc, hδ₀_rpow]; dsimp [C_pdf, smallBallChartConst]
    by_cases hα1 : α ≤ 1
    · have hc1 : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
        rw [Nat.cast_sub hT_card_ge1, Nat.cast_one]
      have hc2 : ((K - T.card : ℕ) : ℝ) = (K : ℝ) - T.card := Nat.cast_sub hT_card_leK
      have hpow : δ₀ ^ dirichletBallExponent K (T.card - 1) α =
          δ₀ ^ ((α - 1) * ((K - T.card : ℕ) : ℝ)) * δ₀ ^ (K - 1) := by
        rw [← Real.rpow_natCast δ₀ (K - 1), ← Real.rpow_add hδ₀_pos]; congr 1
        rw [dirichletBallExponent_of_le_one _ _ hα1, hc1, hc2, hK_cast]; ring
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd hα1 h, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow ▸
        Real.rpow_le_rpow_of_exponent_ge hδ₀_pos hδ₀_le1
          (dirichletBallExponent_mono_affineDim (by omega))) (by positivity)) hΓ_pos.le
    · have hα_gt := lt_of_not_ge hα1
      have hpow : δ₀ ^ (α * ((K : ℝ) - 1)) =
          δ₀ ^ ((α - 1) * ((K - 1 : ℕ) : ℝ)) * δ₀ ^ (K - 1) := by
        rw [← Real.rpow_natCast δ₀ (K - 1), ← Real.rpow_add hδ₀_pos, hK_cast]; congr 1; ring
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hα1, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow ▸
        Real.rpow_le_rpow_of_exponent_ge hδ₀_pos hδ₀_le1
          (by rw [dirichletBallExponent_of_one_lt _ _ hα_gt]; linarith))
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / (3 * (K : ℝ))) (α - 1))) hΓ_pos.le

section PolytopeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Affine-dimension-sensitive Dirichlet small-ball lower bound on `Metric.ball η ε ∩ S` for
`S := convexHull ℝ (Set.range θ)` (`K ≥ 1`, `‖θ k‖ ≤ R`, `α > 0`, `η ∈ S`, `0 < ε ≤ 1 / K`),
with exponent `dirichletBallExponent K (Convex.affineDim S) α`. -/
theorem map_dirichletLinearMap_ball_inter_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E) {R : ℝ}
    (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α)
    {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α R
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := by
  classical
  have hA_meas : MeasurableSet (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) :=
    Metric.isOpen_ball.measurableSet.inter
      ((Set.finite_range θ).isClosed_convexHull ℝ).measurableSet
  by_cases hK1 : K = 1
  · subst hK1
    have hS_eq : convexHull ℝ (Set.range θ) = {θ 0} := by
      rw [show Set.range θ = {θ 0} from Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨0, rfl⟩, fun x ⟨k, hk⟩ ↦ by fin_cases k; exact hk.symm⟩, convexHull_singleton]
    have hη_eq : η = θ 0 := by simpa [hS_eq] using hη
    have hp_eq : Convex.affineDim (convexHull ℝ (Set.range θ)) = 0 := by
      rw [hS_eq, Convex.affineDim_singleton]
    have hexp_le : ε ^ (dirichletBallExponent 1 0 α) ≤ 1 := by
      by_cases hα1 : α ≤ 1; · simp [hα1]
      · have hlt := lt_of_not_ge hα1; rw [dirichletBallExponent_of_one_lt _ _ hlt]
        exact Real.rpow_le_one hε.le (by simpa using hεK)
          (by simp only [Nat.cast_one, mul_one]; linarith)
    have hconst_le : dirichletSmallBallConst 1 0 α R * ε ^ (dirichletBallExponent 1 0 α) ≤ 1 :=
      (mul_le_of_le_one_right (dirichletSmallBallConst_pos (by omega) 0 hα R).le hexp_le).trans
        (dirichletSmallBallConst_le_one_of_one hα R)
    have hmap_dirac : ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 1 ↦ α)).map
        (dirichletLinearMap θ)) = Measure.dirac (θ 0) := by
      rw [TauCeti.Probability.dirichletMeasure_eq_dirac_of_card_eq_one
        (a := fun _ : Fin 1 ↦ α) (fun _ ↦ hα) (Fintype.card_fin 1),
        Measure.map_dirac' (measurable_dirichletLinearMap θ)]
      congr 1; simp [dirichletLinearMap_apply]
    have hmem0 : θ 0 ∈ Metric.ball η ε ∩ convexHull ℝ (Set.range θ) :=
      ⟨hη_eq ▸ Metric.mem_ball_self hε, hS_eq ▸ Set.mem_singleton _⟩
    rw [hp_eq, hmap_dirac, Measure.dirac_apply' _ hA_meas, Set.indicator_of_mem hmem0,
      Pi.one_apply]
    exact ENNReal.ofReal_le_one.mpr hconst_le
  · set p : ℕ := Convex.affineDim (convexHull ℝ (Set.range θ))
    obtain ⟨T, hT_ne, hT_le, w, hw_nn, hw_nmem, hw_sum, hw_comb⟩ :=
      exists_caratheodory_weights_mem_convexHull θ hη
    obtain ⟨i₀, hi₀, hw_max⟩ := T.exists_max_image w hT_ne
    let δ₀ := smallBallDelta K R ε
    let box := smallBallBox T i₀ w δ₀
    let B : Set ({i : Fin K // i ≠ i₀} → ℝ) := Set.pi Set.univ box
    have hbox := smallBall_box_containment θ hR hθ hw_nn hw_nmem hw_sum hw_max hw_comb hε hεK
    have hpdf := smallBall_chart_pdf_lower_bound hK hi₀ hT_le α R hα hε hεK
    let C_pdf := smallBallChartConst K T.card α δ₀
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ by
      dsimp [box, smallBallBox]; split_ifs <;> exact measurableSet_Icc
    have hB_sub : B ⊆ (dirichletLinearMap θ ∘ TauCeti.Probability.dirichletChart i₀) ⁻¹'
        (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := fun x hx ↦ (hbox x hx).2.2.2.2.2
    have hB_vol : volume B = ENNReal.ofReal (δ₀ ^ (K - 1)) := by
      have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀, smallBallDelta]; positivity
      have hv : ∀ j : {i : Fin K // i ≠ i₀}, volume (box j) = ENNReal.ofReal δ₀ := fun j ↦ by
        dsimp [box, smallBallBox]; split_ifs <;> rw [Real.volume_Icc] <;> ring_nf
      rw [MeasureTheory.volume_pi_pi box]
      simp [hv, card_subtype_ne i₀, ENNReal.ofReal_pow hδ₀_pos.le]
    calc ENNReal.ofReal (dirichletSmallBallConst K p α R * ε ^ (dirichletBallExponent K p α))
        ≤ ENNReal.ofReal (C_pdf * δ₀ ^ (K - 1)) := ENNReal.ofReal_le_ofReal hpdf.2.2
      _ = ENNReal.ofReal C_pdf * volume B := by rw [ENNReal.ofReal_mul hpdf.1, hB_vol]
      _ = ∫⁻ _ in B, ENNReal.ofReal C_pdf := (setLIntegral_const B (ENNReal.ofReal C_pdf)).symm
      _ ≤ ∫⁻ x in B, TauCeti.Probability.dirichletChartPDF (fun _ : Fin K ↦ α) i₀ x := by
          refine setLIntegral_mono' hB_meas fun x hx ↦ ?_
          have hx' := hbox x hx; rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
          exact ENNReal.ofReal_le_ofReal
            (hpdf.2.1 x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2.1 hx'.2.2.2.2.1)
      _ ≤ ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
            (TauCeti.Probability.dirichletChartPDF (fun _ : Fin K ↦ α) i₀))
            ((dirichletLinearMap θ ∘ TauCeti.Probability.dirichletChart i₀) ⁻¹'
              (Metric.ball η ε ∩ convexHull ℝ (Set.range θ))) := by
          rw [← withDensity_apply _ hB_meas]; exact measure_mono hB_sub
      _ = ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
            (dirichletLinearMap θ)) (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := by
          rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
              (a := fun _ : Fin K ↦ α) (fun _ ↦ hα) i₀, Measure.map_map
              (measurable_dirichletLinearMap θ) TauCeti.Probability.measurable_dirichletChart,
            Measure.map_apply ((measurable_dirichletLinearMap θ).comp
              TauCeti.Probability.measurable_dirichletChart) hA_meas]

/-- Affine-dimension-sensitive Dirichlet small-ball lower bound (closed ball ∩ convex hull). -/
theorem map_dirichletLinearMap_closedBall_inter_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E) {R : ℝ}
    (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α)
    {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α R
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.closedBall η ε ∩ convexHull ℝ (Set.range θ)) :=
  (map_dirichletLinearMap_ball_inter_ge hK θ hR hθ hα hη hε hεK).trans
    (measure_mono (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall))

/-- **Affine-dimension-sensitive Dirichlet small-ball lower bound (open ball)**. -/
theorem map_dirichletLinearMap_ball_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E) {R : ℝ} (hR : 0 < R)
    (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α) {η : E} (hη : η ∈ convexHull ℝ (Set.range θ))
    {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α R
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.ball η ε) :=
  (map_dirichletLinearMap_ball_inter_ge hK θ hR hθ hα hη hε hεK).trans
    (measure_mono Set.inter_subset_left)

/-- **Affine-dimension-sensitive Dirichlet small-ball lower bound (closed ball)**. -/
theorem map_dirichletLinearMap_closedBall_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E) {R : ℝ}
    (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α)
    {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α R
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.closedBall η ε) :=
  (map_dirichletLinearMap_closedBall_inter_ge hK θ hR hθ hα hη hε hεK).trans
    (measure_mono Set.inter_subset_left)

/-- **Worst-case exponent corollary (open ball intersected with convex hull)**: replaces the
affine-dimension exponent by `max 1 α * K - 1` using `dirichletSmallBallConst K (K - 1) α R`. -/
theorem map_dirichletLinearMap_ball_inter_worst_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E) {R : ℝ}
    (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α)
    {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (K - 1) α R * ε ^ (max 1 α * K - 1)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hp_le : Convex.affineDim (convexHull ℝ (Set.range θ)) ≤ K - 1 := by
    simpa [Fintype.card_fin] using affineDim_convexHull_range_le θ
  have hε1 : ε ≤ 1 := hεK.trans ((div_le_one (Nat.cast_pos.mpr hK)).mpr (by exact_mod_cast hK))
  have hc_le := dirichletSmallBallConst_worst_le hK hp_le hα R
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul hc_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε1 (dirichletBallExponent_le_worst hK hp_le))
    (Real.rpow_nonneg hε.le _) (dirichletSmallBallConst_pos hK _ hα R).le)).trans
    (map_dirichletLinearMap_ball_inter_ge hK θ hR hθ hα hη hε hεK)

/-- **Worst-case exponent corollary (closed ball intersected with convex hull)**. -/
theorem map_dirichletLinearMap_closedBall_inter_worst_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E)
    {R : ℝ} (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α : ℝ} (hα : 0 < α)
    {η : E} (hη : η ∈ convexHull ℝ (Set.range θ)) {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (K - 1) α R * ε ^ (max 1 α * K - 1)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.closedBall η ε ∩ convexHull ℝ (Set.range θ)) :=
  (map_dirichletLinearMap_ball_inter_worst_ge hK θ hR hθ hα hη hε hεK).trans
    (measure_mono (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall))

/-- **Uniform-in-concentration small-ball lower bound** on a compact interval `[α₁, α₂] ⊂ (0, ∞)`:
there exists `c > 0` (independent of `α, η, ε`) satisfying the affine-dimension lower bound. -/
theorem map_dirichletLinearMap_ball_inter_uniform_ge {K : ℕ} (hK : 1 ≤ K) (θ : Fin K → E)
    {R : ℝ} (hR : 0 < R) (hθ : ∀ k, ‖θ k‖ ≤ R) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) :
    ∃ c > 0, ∀ (α : ℝ), α ∈ Set.Icc α₁ α₂ →
      ∀ {η : E}, η ∈ convexHull ℝ (Set.range θ) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / (K : ℝ) →
        ENNReal.ofReal (c * ε ^ dirichletBallExponent K
          (Convex.affineDim (convexHull ℝ (Set.range θ))) α) ≤
          ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
            (dirichletLinearMap θ)) (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := by
  set p : ℕ := Convex.affineDim (convexHull ℝ (Set.range θ))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let g : ℝ → ℝ := fun α ↦ Real.Gamma ((K : ℝ) * α) / (Real.Gamma α) ^ K
  have hg_cont : ContinuousOn g (Set.Icc α₁ α₂) := fun α hα ↦ by
    have hα_pos : 0 < α := lt_of_lt_of_le hα₁ hα.1
    have hc1 := (Real.differentiableAt_Gamma (s := (K : ℝ) * α) fun m hm ↦ by
      linarith [mul_pos hK_pos hα_pos]).continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt
    have hc2 := (Real.differentiableAt_Gamma (s := α) fun m hm ↦ by linarith).continuousAt.pow K
    exact (hc1.div hc2 (pow_ne_zero K (Real.Gamma_pos_of_pos hα_pos).ne')).continuousWithinAt
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hα₁₂) hg_cont
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hα₁ hα₀_mem.1
  have hg₀_pos : 0 < g α₀ := div_pos (Real.Gamma_pos_of_pos (mul_pos hK_pos hα₀_pos))
    (pow_pos (Real.Gamma_pos_of_pos hα₀_pos) K)
  let c₂ : ℝ := min ((1 / 2 : ℝ) ^ (K - 1)) ((2 / (3 * (K : ℝ))) ^ (max α₂ 1 - 1))
  let c₃ : ℝ := (6 * (K : ℝ) * max 1 R) ^ (-(max 1 α₂ * K - 1))
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hc₃_pos : 0 < c₃ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨g α₀ * c₂ * c₃, mul_pos (mul_pos hg₀_pos hc₂_pos) hc₃_pos,
    fun α hα {η} hη {ε} hε hεK ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₁ hα.1
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hp_le : p ≤ K - 1 := by simpa [p, Fintype.card_fin] using affineDim_convexHull_range_le θ
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc₂_le : c₂ ≤ if α ≤ 1 then (1 / 2 : ℝ) ^ (K - 1) else (2 / (3 * (K : ℝ))) ^ (α - 1) := by
    split_ifs with hα1; · exact min_le_left _ _
    · have hbase_le : 2 / (3 * (K : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le
        (sub_le_sub_right (hα.2.trans (le_max_left _ _)) 1))
  have hc₃_le : c₃ ≤ (6 * (K : ℝ) * max 1 R) ^ (-dirichletBallExponent K p α) := by
    have hR1 := le_max_left 1 R; have hexp1 := dirichletBallExponent_le_worst (α := α) hK hp_le
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith)
      (neg_le_neg (hexp1.trans (by nlinarith [max_le_max_left 1 hα.2])))
  have hconst_le : g α₀ * c₂ * c₃ ≤ dirichletSmallBallConst K p α R := by
    rw [dirichletSmallBallConst_def]
    exact mul_le_mul (mul_le_mul (hα₀_min hα) hc₂_le hc₂_pos.le (hg₀_pos.le.trans (hα₀_min hα)))
      hc₃_le hc₃_pos.le (mul_nonneg (hg₀_pos.le.trans (hα₀_min hα)) (hc₂_pos.le.trans hc₂_le))
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst_le
    (Real.rpow_nonneg hε.le _))).trans
    (map_dirichletLinearMap_ball_inter_ge hK θ hR hθ hα_pos hη hε hεK)

end PolytopeBounds

/-- **Standard Euclidean simplex specialization (`R = 1`, open ball)**: when all vertices `θ k`
lie in `Metric.euclideanStdSimplex V`, we have `‖θ k‖ ≤ 1`, so `R = 1` applies directly. -/
theorem map_dirichletLinearMap_ball_inter_stdSimplex_ge
    {V K : ℕ} (hK : 1 ≤ K) (θ : Fin K → EuclideanSpace ℝ (Fin V))
    (hθ : ∀ k, θ k ∈ Metric.euclideanStdSimplex V) {α : ℝ} (hα : 0 < α)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ convexHull ℝ (Set.range θ))
    {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α 1
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.ball η ε ∩ convexHull ℝ (Set.range θ)) := by
  have hnorm : ∀ k, ‖θ k‖ ≤ 1 := fun k ↦ by
    obtain ⟨hnn, hsum⟩ := Metric.mem_euclideanStdSimplex_iff.mp (hθ k)
    exact (Metric.norm_le_sum_abs (θ k)).trans_eq <|
      (Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hnn v)).trans hsum
  exact map_dirichletLinearMap_ball_inter_ge hK θ zero_lt_one hnorm hα hη hε hεK

/-- **Standard Euclidean simplex specialization (`R = 1`, closed ball)**. -/
theorem map_dirichletLinearMap_closedBall_inter_stdSimplex_ge
    {V K : ℕ} (hK : 1 ≤ K) (θ : Fin K → EuclideanSpace ℝ (Fin V))
    (hθ : ∀ k, θ k ∈ Metric.euclideanStdSimplex V) {α : ℝ} (hα : 0 < α)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ convexHull ℝ (Set.range θ))
    {ε : ℝ} (hε : 0 < ε) (hεK : ε ≤ 1 / (K : ℝ)) :
    ENNReal.ofReal (dirichletSmallBallConst K (Convex.affineDim (convexHull ℝ (Set.range θ))) α 1
        * ε ^ (dirichletBallExponent K (Convex.affineDim (convexHull ℝ (Set.range θ))) α)) ≤
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ α)).map
        (dirichletLinearMap θ)) (Metric.closedBall η ε ∩ convexHull ℝ (Set.range θ)) :=
  (map_dirichletLinearMap_ball_inter_stdSimplex_ge hK θ hθ hα hη hε hεK).trans
    (measure_mono (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall))

end SmallBallTheorems

/-! ### 5. Non-vacuity and degenerate-rank sharpness witnesses -/

section Witnesses

private lemma affineDim_convexHull_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (hab : a ≠ b) : Convex.affineDim (convexHull ℝ ({a, b} : Set E)) = 1 := by
  have hpair : ({a, b} : Set E) = Set.range (![a, b] : Fin 2 → E) := by ext x; simp; tauto
  have hind : AffineIndependent ℝ (![a, b] : Fin 2 → E) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (![a, b] : Fin 2 → E) 0]
    let huniq : Unique {i : Fin 2 // i ≠ 0} :=
      ⟨⟨⟨1, by decide⟩⟩, fun i ↦ Subtype.ext (by fin_cases i; simp)⟩
    rw [linearIndependent_unique_iff]; exact vsub_ne_zero.mpr hab.symm
  have hfin := hind.finrank_vectorSpan_add_one; rw [Fintype.card_fin] at hfin
  rw [Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
    hpair]; omega

private lemma single_mem_euclideanStdSimplex {V : ℕ} (k : Fin V) :
    EuclideanSpace.single k (1 : ℝ) ∈ Metric.euclideanStdSimplex V := by
  rw [Metric.mem_euclideanStdSimplex_iff]
  exact ⟨fun i ↦ by by_cases hik : i = k <;> simp [hik], by simp⟩

/-- **Witness 1 (symmetric `Fin 2` non-vacuity)**: standard simplex vertices with `α = 1`,
`p = 1`, and `ε = 1 / 4` satisfy prefactor positivity and the exact open-ball lower bound. -/
theorem exists_dirichletSmallBall_fin_two_witness :
    ∃ (θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 2)),
      (∀ k, θ k ∈ Metric.euclideanStdSimplex 2) ∧ η ∈ convexHull ℝ (Set.range θ) ∧
      Convex.affineDim (convexHull ℝ (Set.range θ)) = 1 ∧ dirichletBallExponent 2 1 1 = 1 ∧
      0 < dirichletSmallBallConst 2 1 1 1 * (1 / 4 : ℝ) ∧
      ENNReal.ofReal (dirichletSmallBallConst 2 1 1 1 * (1 / 4 : ℝ)) ≤
        ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map
          (dirichletLinearMap θ)) (Metric.ball η (1 / 4) ∩ convexHull ℝ (Set.range θ)) := by
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let η : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • θ 0 + (1 / 2 : ℝ) • θ 1
  have hθ_mem : ∀ k, θ k ∈ Metric.euclideanStdSimplex 2 := single_mem_euclideanStdSimplex
  have hη_mem : η ∈ convexHull ℝ (Set.range θ) := (convex_convexHull ℝ (Set.range θ))
    (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩)
    (by norm_num) (by norm_num) (by norm_num)
  have hne : θ 0 ≠ θ 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [θ] at h0
  have hrange : Set.range θ = {θ 0, θ 1} := by ext x; simp [Fin.exists_fin_two]; tauto
  have hdim : Convex.affineDim (convexHull ℝ (Set.range θ)) = 1 :=
    hrange ▸ affineDim_convexHull_pair hne
  have hexp : dirichletBallExponent 2 1 1 = 1 := by simp; norm_num
  have hpos : 0 < dirichletSmallBallConst 2 1 1 1 * (1 / 4 : ℝ) :=
    mul_pos (dirichletSmallBallConst_pos (by omega) 1 zero_lt_one 1) (by norm_num)
  have hbound := map_dirichletLinearMap_ball_inter_stdSimplex_ge (by omega : 1 ≤ 2) θ hθ_mem
    zero_lt_one hη_mem (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / (2 : ℕ))
  rw [hdim, hexp, Real.rpow_one] at hbound
  exact ⟨θ, η, hθ_mem, hη_mem, hdim, hexp, hpos, hbound⟩

/-- **Witness 2 (degenerate collinear `Fin 3` sharpness)**: placing `θ 2` at the midpoint of
`e₀, e₁` yields `p = 1 < K - 1 = 2` and exponent `3 / 2 < 2` while satisfying the bound. -/
theorem exists_dirichletBallExponent_collinear_fin_three_sharp :
    ∃ (θ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 2)),
      (∀ k, θ k ∈ Metric.euclideanStdSimplex 2) ∧ η ∈ convexHull ℝ (Set.range θ) ∧
      Convex.affineDim (convexHull ℝ (Set.range θ)) = 1 ∧
      Convex.affineDim (convexHull ℝ (Set.range θ)) < 3 - 1 ∧
      dirichletBallExponent 3 1 (1 / 2) = 3 / 2 ∧
      dirichletBallExponent 3 1 (1 / 2) < max 1 (1 / 2 : ℝ) * 3 - 1 ∧
      0 < dirichletSmallBallConst 3 1 (1 / 2) 1 * (1 / 6 : ℝ) ^ (3 / 2 : ℝ) ∧
      ENNReal.ofReal (dirichletSmallBallConst 3 1 (1 / 2) 1 * (1 / 6 : ℝ) ^ (3 / 2 : ℝ)) ≤
        ((TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).map
          (dirichletLinearMap θ)) (Metric.ball η (1 / 6) ∩ convexHull ℝ (Set.range θ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁]
  have he₀ := single_mem_euclideanStdSimplex (V := 2) 0
  have he₁ := single_mem_euclideanStdSimplex (V := 2) 1
  have hθ_mem : ∀ k, θ k ∈ Metric.euclideanStdSimplex 2 := fun k ↦ by
    fin_cases k
    · exact he₀
    · exact he₁
    · exact Metric.convex_euclideanStdSimplex 2 he₀ he₁ (by norm_num) (by norm_num) (by norm_num)
  have hhull_eq : convexHull ℝ (Set.range θ) = convexHull ℝ ({e₀, e₁} : Set _) := by
    refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono (Set.insert_subset ⟨0, rfl⟩ (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)))
    have h0 : e₀ ∈ convexHull ℝ ({e₀, e₁} : Set _) := subset_convexHull ℝ _ (by simp)
    have h1 : e₁ ∈ convexHull ℝ ({e₀, e₁} : Set _) := subset_convexHull ℝ _ (by simp)
    rintro _ ⟨k, rfl⟩; fin_cases k
    · exact h0
    · exact h1
    · exact (convex_convexHull ℝ _) h0 h1 (by norm_num) (by norm_num) (by norm_num)
  have he_ne : e₀ ≠ e₁ := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [e₀, e₁] at h0
  have hdim : Convex.affineDim (convexHull ℝ (Set.range θ)) = 1 :=
    hhull_eq ▸ affineDim_convexHull_pair he_ne
  have hexp : dirichletBallExponent 3 1 (1 / 2) = 3 / 2 := by
    rw [dirichletBallExponent_of_le_one _ _ (by norm_num)]; norm_num
  have hlt : dirichletBallExponent 3 1 (1 / 2) < max 1 (1 / 2 : ℝ) * 3 - 1 := by
    rw [hexp]; norm_num
  have hη_mem : θ 2 ∈ convexHull ℝ (Set.range θ) := subset_convexHull ℝ (Set.range θ) ⟨2, rfl⟩
  have hpos : 0 < dirichletSmallBallConst 3 1 (1 / 2) 1 * (1 / 6 : ℝ) ^ (3 / 2 : ℝ) :=
    mul_pos (dirichletSmallBallConst_pos (by omega) 1 (by norm_num) 1) (by positivity)
  have hbound := map_dirichletLinearMap_ball_inter_stdSimplex_ge (by omega : 1 ≤ 3) θ hθ_mem
    (by norm_num : (0 : ℝ) < 1 / 2) hη_mem (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 / 6 : ℝ) ≤ 1 / (3 : ℕ))
  rw [hdim, hexp] at hbound
  exact ⟨θ, θ 2, hθ_mem, hη_mem, hdim, by omega, hexp, hlt, hpos, hbound⟩

end Witnesses

end ProbabilityTheory
