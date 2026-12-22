module

public import PaperLib.GroupTheory.Amenable.MarkovOperator
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.RepresentationTheory.Continuous.SpectralGap

import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Foelner

/-!
# Hulanicki–Reiter Weak Containment, Spectral Gap, and Kesten's Criterion

This module develops the $\ell^2$ representation-theoretic and random-walk characterizations of
Følner sets and discrete amenability on arbitrary groups $G$:

1. **Hulanicki–Reiter $\ell^2$ equivalence and spectral-gap dichotomy**:
   The counting-measure left regular representation $\lambda_G$ on $\ell^2(G, \mathbb{K})$ admits
   almost-invariant unit vectors iff $G$ admits Følner sets (`TauCeti.HasFoelnerSets G`), and has
   spectral gap iff $G$ is finite or $G$ does not admit Følner sets.
2. **Kesten's spectral-radius and generating return-probability theorem**:
   Unconditionally, $(p_\mu^{(2n)})^{1/(2n)} \to \lVert M_\mu \rVert$ for every finitely supported
   symmetric probability distribution $\mu \in \mathbb{R}[G]$, and Følner sets imply
   $\lVert M_\mu \rVert = 1$. When $\mathrm{supp}(\mu)$ generates $G$, admitting Følner sets,
   $\lVert M_\mu \rVert = 1$, and $(p_\mu^{(2n)})^{1/(2n)} \to 1$ are equivalent; hence the uniform
   symmetric random walk `MonoidAlgebra.uniformFreeWalk` on any finite nontrivial alphabet satisfies
   $\lVert M_\mu \rVert < 1$.

## Main declarations

- `MeasureTheory.Measure.hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular`,
  `MeasureTheory.Measure.hasAlmostInvariantVectors_count_leftRegular_iff`,
  `MeasureTheory.Measure.hasAlmostInvariantVectors_count_leftRegular_real_iff_complex`,
  `MeasureTheory.Measure.hasSpectralGap_count_leftRegular_iff`,
  `MeasureTheory.Measure.hasSpectralGap_count_leftRegular_iff_of_infinite`:
  Hulanicki–Reiter $\ell^2$ almost-invariant vector equivalence and left-regular spectral-gap
  dichotomy.
- `MonoidAlgebra.IsSymmetricProb.tendsto_returnProb_two_mul_rpow`,
  `MonoidAlgebra.IsSymmetricProb.norm_markovAlgHom_eq_one_of_hasFoelnerSets`,
  `MonoidAlgebra.IsSymmetricProb.hasFoelnerSets_of_norm_markovAlgHom_eq_one`,
  `MonoidAlgebra.IsSymmetricProb.kesten_tfae`,
  `MonoidAlgebra.IsSymmetricProb.hasFoelnerSets_iff_norm_markovAlgHom_eq_one`,
  `MonoidAlgebra.IsSymmetricProb.hasFoelnerSets_iff_tendsto_returnProb`,
  `MonoidAlgebra.uniformFreeWalk`,
  `MonoidAlgebra.isSymmetricProb_uniformFreeWalk`,
  `MonoidAlgebra.closure_support_uniformFreeWalk`,
  `MonoidAlgebra.norm_markovAlgHom_uniformFreeWalk_lt_one`:
  Kesten's unconditional return-probability limit, generating three-way amenability equivalence, and
  free-group strict contraction.
-/

public section

open Filter Finset Function MeasureTheory
open scoped ENNReal InnerProductSpace MonoidAlgebra Pointwise Topology

namespace MeasureTheory.Measure

section CountHelpers

variable {α 𝕜 : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [RCLike 𝕜]

private lemma hasSum_inner_count (ξ η : Lp 𝕜 2 (count : Measure α)) :
    HasSum (fun x : α ↦ ⟪(ξ : α → 𝕜) x, (η : α → 𝕜) x⟫_𝕜) ⟪ξ, η⟫_𝕜 := by
  set f : α → 𝕜 := fun x ↦ ⟪(ξ : α → 𝕜) x, (η : α → 𝕜) x⟫_𝕜
  have hf : Integrable f (Measure.sum (dirac : α → Measure α)) := L2.integrable_inner (𝕜 := 𝕜) ξ η
  have h := hasSum_integral_measure hf
  simp only [integral_dirac] at h
  exact Tendsto.congr (fun _ ↦ rfl) h

private lemma hasSum_norm_sq_count (ξ : Lp 𝕜 2 (count : Measure α)) :
    HasSum (fun x : α ↦ ‖(ξ : α → 𝕜) x‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h := (hasSum_inner_count ξ ξ).map (RCLike.re : 𝕜 →+ ℝ) RCLike.continuous_re
  have hfn : ((RCLike.re : 𝕜 →+ ℝ) ∘ fun x : α ↦ ⟪(ξ : α → 𝕜) x, (ξ : α → 𝕜) x⟫_𝕜) =
      fun x : α ↦ ‖(ξ : α → 𝕜) x‖ ^ 2 :=
    funext fun x ↦ (norm_sq_eq_re_inner (𝕜 := 𝕜) ((ξ : α → 𝕜) x)).symm
  rwa [hfn, ← norm_sq_eq_re_inner (𝕜 := 𝕜) ξ] at h

private noncomputable def truncCountLp (S : Finset α) (ξ : Lp 𝕜 2 (count : Measure α)) :
    Lp 𝕜 2 (count : Measure α) :=
  ∑ x ∈ S, (ξ : α → 𝕜) x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : 𝕜)

private lemma coeFn_truncCountLp [DecidableEq α] (S : Finset α)
    (ξ : Lp 𝕜 2 (count : Measure α)) (y : α) :
    (truncCountLp S ξ : α → 𝕜) y = if y ∈ S then (ξ : α → 𝕜) y else 0 := by
  rw [truncCountLp, ae_count_iff.mp (Lp.coeFn_finsetSum S fun x ↦
    (ξ : α → 𝕜) x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : 𝕜)) y,
    Finset.sum_apply]
  have hterm (x : α) : (((ξ : α → 𝕜) x • indicatorConstLp 2 (measurableSet_singleton x) (by simp)
      (1 : 𝕜) : Lp 𝕜 2 (count : Measure α)) : α → 𝕜) y = if y = x then (ξ : α → 𝕜) x else 0 := by
    rw [ae_count_iff.mp (Lp.coeFn_smul ((ξ : α → 𝕜) x)
        (indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : 𝕜))) y, Pi.smul_apply,
      ae_count_iff.mp (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure α))
        (s := ({x} : Set α)) (hs := measurableSet_singleton x) (hμs := by simp) (c := (1 : 𝕜))) y]
    by_cases hyx : y = x <;> simp [hyx]
  simp_rw [hterm]; simp

private lemma exists_finset_truncCountLp_unit_approx {ξ : Lp 𝕜 2 (count : Measure α)}
    (hξ : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset α) (η : Lp 𝕜 2 (count : Measure α)),
      ‖η‖ = 1 ∧ (∀ y ∉ S, (η : α → 𝕜) y = 0) ∧ ‖η - ξ‖ < δ ∧
      ∃ w : α → 𝕜, η = ∑ x ∈ S,
        w x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : 𝕜) := by
  classical
  set r : ℝ := min (1 / 2) (δ / 3)
  have hr : 0 < r := by positivity
  obtain ⟨S, hS⟩ := ((hasSum_norm_sq_count ξ).eventually
    (Metric.ball_mem_nhds (‖ξ‖ ^ 2) (sq_pos_of_pos hr))).exists
  rw [show ‖ξ‖ ^ 2 = 1 by rw [hξ, one_pow], Real.dist_eq] at hS
  set ζ := truncCountLp S ξ
  have hζ_norm_sub : ‖ξ - ζ‖ ^ 2 = 1 - ∑ x ∈ S, ‖(ξ : α → 𝕜) x‖ ^ 2 := by
    have h2 : HasSum (fun y : α ↦ ‖(ζ : α → 𝕜) y‖ ^ 2) (∑ x ∈ S, ‖(ξ : α → 𝕜) x‖ ^ 2) := by
      have hsum_eq : ∑ x ∈ S, ‖(ζ : α → 𝕜) x‖ ^ 2 = ∑ x ∈ S, ‖(ξ : α → 𝕜) x‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx ↦ by simp [ζ, coeFn_truncCountLp, hx]
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by simp [ζ, coeFn_truncCountLp, hy]
    set d := ξ - ζ
    have hpt : (fun y : α ↦ ‖(d : α → 𝕜) y‖ ^ 2 + ‖(ζ : α → 𝕜) y‖ ^ 2) =
        fun y : α ↦ ‖(ξ : α → 𝕜) y‖ ^ 2 := funext fun y ↦ by
      rw [(ae_count_iff.mp (Lp.coeFn_sub ξ ζ) y).trans (Pi.sub_apply _ _ y)]
      by_cases hy : y ∈ S <;> simp [ζ, coeFn_truncCountLp, hy]
    have hsum := (hasSum_norm_sq_count d).add h2
    rw [hpt] at hsum
    have heq := hsum.unique (hasSum_norm_sq_count ξ)
    rw [hξ, one_pow] at heq
    linarith
  have hζ_dist : ‖ξ - ζ‖ < r :=
    (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (by rw [hζ_norm_sub]; linarith [abs_lt.mp hS])
  have hζ_pos : 0 < ‖ζ‖ := by linarith [norm_sub_norm_le ξ ζ, show r ≤ 1 / 2 from min_le_left _ _]
  set η : Lp 𝕜 2 (count : Measure α) := (‖ζ‖⁻¹ : 𝕜) • ζ
  refine ⟨S, η, norm_smul_inv_norm (norm_pos_iff.mp hζ_pos),
    fun y hy ↦ by
      simp [η, ζ, ae_count_iff.mp (Lp.coeFn_smul (‖ζ‖⁻¹ : 𝕜) ζ) y, coeFn_truncCountLp, hy],
    ?_, ⟨fun x ↦ (‖ζ‖⁻¹ : 𝕜) * (ξ : α → 𝕜) x, by
      simp only [η, ζ, truncCountLp, smul_sum, mul_smul]⟩⟩
  have hηζ : ‖η - ζ‖ = |1 - ‖ζ‖| := by
    have hsub : η - ζ = (((‖ζ‖⁻¹ - 1 : ℝ) : 𝕜)) • ζ := by
      rw [RCLike.ofReal_sub, RCLike.ofReal_inv, RCLike.ofReal_one, sub_smul, one_smul]
    have hnorm : ‖(((‖ζ‖⁻¹ - 1 : ℝ) : 𝕜))‖ = |‖ζ‖⁻¹ - 1| := by
      simpa only [Real.norm_eq_abs] using RCLike.norm_ofReal (K := 𝕜) (‖ζ‖⁻¹ - 1)
    calc ‖η - ζ‖ = |‖ζ‖⁻¹ - 1| * ‖ζ‖ := by rw [hsub, norm_smul, hnorm]
      _ = |‖ζ‖⁻¹ - 1| * |‖ζ‖| := by rw [abs_of_pos hζ_pos]
      _ = |(‖ζ‖⁻¹ - 1) * ‖ζ‖| := (abs_mul _ _).symm
      _ = |1 - ‖ζ‖| := by rw [sub_mul, inv_mul_cancel₀ hζ_pos.ne', one_mul]
  calc ‖η - ξ‖ = ‖(η - ζ) + (ζ - ξ)‖ := by abel_nf
    _ ≤ ‖η - ζ‖ + ‖ζ - ξ‖ := norm_add_le _ _
    _ = |1 - ‖ζ‖| + ‖ξ - ζ‖ := by rw [hηζ, norm_sub_rev]
    _ ≤ 2 * ‖ξ - ζ‖ := by linarith [hξ ▸ abs_norm_sub_norm_le ξ ζ]
    _ < δ := by linarith [show r ≤ δ / 3 from min_le_right _ _]

end CountHelpers

section HulanickiReiter

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- If the counting-measure left regular representation on $\ell^2(G, \mathbb{K})$ has
almost-invariant unit vectors, then $G$ admits Følner sets. -/
theorem hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular [RCLike 𝕜]
    (hG : ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors) :
    TauCeti.HasFoelnerSets G := by
  classical
  refine TauCeti.hasFoelnerSets_of_forall_exists_sum_tsum_abs_sub_lt fun K ε hε ↦ ?_
  set δ : ℝ := ε / (4 * ((#K : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨ξ, hξ1, hξK⟩ := (ContRepresentation.hasAlmostInvariantVectors_def _).mp hG K δ hδ
  obtain ⟨S, η, hη1, hηS, hηξ, -⟩ := exists_finset_truncCountLp_unit_approx hξ1 (half_pos hδ)
  have hηK (g : G) (hg : g ∈ K) : ‖(count : Measure G).leftRegular 𝕜 𝕜 2 g η - η‖ < 2 * δ := by
    set ρ := (count : Measure G).leftRegular 𝕜 𝕜 2
    have hsplit : ρ g η - η = ρ g (η - ξ) + (ρ g ξ - ξ) + (ξ - η) := by rw [map_sub]; abel
    calc ‖ρ g η - η‖ ≤ ‖ρ g (η - ξ)‖ + ‖ρ g ξ - ξ‖ + ‖ξ - η‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = 2 * ‖η - ξ‖ + ‖ρ g ξ - ξ‖ := by rw [norm_leftRegular_apply, norm_sub_rev]; ring
      _ < 2 * δ := by linarith [hξK g hg]
  set p : G → ℝ := fun x ↦ ‖(η : G → 𝕜) x‖ ^ 2
  refine ⟨p, fun _ ↦ sq_nonneg _,
    S.finite_toSet.subset fun x hx ↦ by by_contra hxS; exact hx (by simp [p, hηS x hxS]),
    by simpa [p, hη1] using (hasSum_norm_sq_count η).tsum_eq, ?_⟩
  have hterm_bound (g : G) :
      ∑' x, |p (g⁻¹ * x) - p x| ≤ 2 * ‖(count : Measure G).leftRegular 𝕜 𝕜 2 g η - η‖ := by
    set ρgη := (count : Measure G).leftRegular 𝕜 𝕜 2 g η
    set d := ρgη - η
    have hρ_apply (x : G) : (ρgη : G → 𝕜) x = (η : G → 𝕜) (g⁻¹ * x) :=
      ae_count_iff.mp (coeFn_leftRegular count 2 g η) x
    have hd_apply (x : G) : (d : G → 𝕜) x = (ρgη : G → 𝕜) x - (η : G → 𝕜) x :=
      (ae_count_iff.mp (Lp.coeFn_sub ρgη η) x).trans (Pi.sub_apply _ _ x)
    set T : Finset G := S ∪ (g • S)
    rw [tsum_eq_sum (s := T) fun x hxT ↦ by
      simp [p, hηS x fun h ↦ hxT (mem_union_left _ h),
        hηS (g⁻¹ * x) fun h ↦ hxT (mem_union_right _ (Finset.inv_smul_mem_iff.mp h))]]
    have hpt (x : G) : |p (g⁻¹ * x) - p x| ≤
        ‖(d : G → 𝕜) x‖ * (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) := by
      have hnn : 0 ≤ ‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖ := by positivity
      have heq : p (g⁻¹ * x) - p x =
          (‖(ρgη : G → 𝕜) x‖ - ‖(η : G → 𝕜) x‖) * (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) := by
        simp only [p, hρ_apply]; ring
      rw [heq, abs_mul, abs_of_nonneg hnn, hd_apply]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hnn
    have hsq1 : ∑ x ∈ T, ‖(d : G → 𝕜) x‖ ^ 2 ≤ ‖d‖ ^ 2 :=
      sum_le_hasSum T (fun x _ ↦ sq_nonneg ‖(d : G → 𝕜) x‖) (hasSum_norm_sq_count d)
    have hsq2 : ∑ x ∈ T, (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) ^ 2 ≤ 4 := by
      have hpt_sq (x : G) :
          (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) ^ 2 ≤
            2 * ‖(ρgη : G → 𝕜) x‖ ^ 2 + 2 * ‖(η : G → 𝕜) x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(ρgη : G → 𝕜) x‖ - ‖(η : G → 𝕜) x‖)]
      have hle : ∑ x ∈ T, (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) ^ 2 ≤
          2 * (∑ x ∈ T, ‖(ρgη : G → 𝕜) x‖ ^ 2) + 2 * (∑ x ∈ T, ‖(η : G → 𝕜) x‖ ^ 2) := by
        refine (Finset.sum_le_sum fun x _ ↦ hpt_sq x).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have ha : ∑ x ∈ T, ‖(ρgη : G → 𝕜) x‖ ^ 2 ≤ 1 := by
        simpa [ρgη, hη1] using sum_le_hasSum T (fun x _ ↦ sq_nonneg ‖(ρgη : G → 𝕜) x‖)
          (hasSum_norm_sq_count ρgη)
      have hb : ∑ x ∈ T, ‖(η : G → 𝕜) x‖ ^ 2 ≤ 1 := by
        simpa [hη1] using sum_le_hasSum T (fun x _ ↦ sq_nonneg ‖(η : G → 𝕜) x‖)
          (hasSum_norm_sq_count η)
      linarith
    calc ∑ x ∈ T, |p (g⁻¹ * x) - p x|
        ≤ √(∑ x ∈ T, ‖(d : G → 𝕜) x‖ ^ 2) *
            √(∑ x ∈ T, (‖(ρgη : G → 𝕜) x‖ + ‖(η : G → 𝕜) x‖) ^ 2) :=
          (Finset.sum_le_sum fun x _ ↦ hpt x).trans (Real.sum_mul_le_sqrt_mul_sqrt T _ _)
      _ ≤ √(‖d‖ ^ 2) * √(4 : ℝ) := by gcongr
      _ = 2 * ‖d‖ := by
          rw [Real.sqrt_sq (norm_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two, mul_comm]
  calc ∑ g ∈ K, ∑' x, |p (g⁻¹ * x) - p x|
      ≤ ∑ _ ∈ K, (4 * δ) :=
        Finset.sum_le_sum fun g hg ↦ (hterm_bound g).trans (by linarith [hηK g hg])
    _ = (#K : ℝ) * (ε / ((#K : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [δ]; field_simp
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

/-- **Hulanicki–Reiter $\ell^2$ Equivalence**: the counting-measure left regular representation of
$G$ on $\ell^2(G, \mathbb{K})$ has almost-invariant unit vectors iff $G$ admits Følner sets. -/
theorem hasAlmostInvariantVectors_count_leftRegular_iff [RCLike 𝕜] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors ↔
      TauCeti.HasFoelnerSets G :=
  ⟨hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular,
    hasAlmostInvariantVectors_count_leftRegular⟩

/-- Scalar-field independence of almost-invariant vectors for $\lambda_G$ across `RCLike` fields. -/
theorem hasAlmostInvariantVectors_count_leftRegular_iff_of_rclike (𝕜₁ 𝕜₂ : Type*)
    [RCLike 𝕜₁] [RCLike 𝕜₂] :
    ((count : Measure G).leftRegular 𝕜₁ 𝕜₁ 2).HasAlmostInvariantVectors ↔
      ((count : Measure G).leftRegular 𝕜₂ 𝕜₂ 2).HasAlmostInvariantVectors := by
  rw [hasAlmostInvariantVectors_count_leftRegular_iff,
    hasAlmostInvariantVectors_count_leftRegular_iff]

/-- The counting-measure left regular representation of $G$ has almost-invariant vectors over
$\mathbb{R}$ if and only if it has almost-invariant vectors over $\mathbb{C}$. -/
theorem hasAlmostInvariantVectors_count_leftRegular_real_iff_complex :
    ((count : Measure G).leftRegular ℝ ℝ 2).HasAlmostInvariantVectors ↔
      ((count : Measure G).leftRegular ℂ ℂ 2).HasAlmostInvariantVectors :=
  hasAlmostInvariantVectors_count_leftRegular_iff_of_rclike ℝ ℂ

/-- For a discrete topological group $G$, $\lambda_G$ on $\ell^2(G, \mathbb{K})$ has
almost-invariant vectors if and only if $G$ is amenable. -/
theorem hasAlmostInvariantVectors_count_leftRegular_iff_amenable
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [RCLike 𝕜] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors ↔ TauCeti.Amenable G := by
  rw [hasAlmostInvariantVectors_count_leftRegular_iff, TauCeti.amenable_iff_hasFoelnerSets]

/-- For an infinite group $G$, $\lambda_G$ on $\ell^2(G, \mathbb{K})$ has spectral gap if and only
if $G$ does not admit Følner sets. -/
theorem hasSpectralGap_count_leftRegular_iff_of_infinite [Infinite G] [RCLike 𝕜] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasSpectralGap ↔ ¬ TauCeti.HasFoelnerSets G := by
  set ρ := (count : Measure G).leftRegular 𝕜 𝕜 2
  have hρ : ρ.IsUnitary := isUnitary_leftRegular count
  rw [ContRepresentation.hasSpectralGap_iff_not_hasAlmostInvariantVectors ρ hρ,
    ← hasAlmostInvariantVectors_count_leftRegular_iff (G := G) (𝕜 := 𝕜)]
  refine not_congr ?_
  rw [ContRepresentation.hasAlmostInvariantVectors_def,
    ContRepresentation.hasAlmostInvariantVectors_def]
  have hinv : ρ.invariants = ⊥ :=
    invariants_count_leftRegular (G := G) (𝕜 := 𝕜) (E := 𝕜) (p := 2) (by simp)
  exact ⟨fun h F ε hε ↦ let ⟨v, hv1, hvF⟩ := h F ε hε
      ⟨v, by simpa using hv1, fun g hg ↦ by simpa [← Submodule.norm_coe] using hvF g hg⟩,
    fun h F ε hε ↦ let ⟨v, hv1, hvF⟩ := h F ε hε
      ⟨⟨v, by simp [hinv]⟩, by simpa [← Submodule.norm_coe] using hv1,
        fun g hg ↦ by simpa [← Submodule.norm_coe] using hvF g hg⟩⟩

/-- **Left-Regular Spectral Gap Dichotomy**: $\lambda_G$ on $\ell^2(G, \mathbb{K})$ has spectral
gap if and only if $G$ is finite or $G$ does not admit Følner sets. -/
theorem hasSpectralGap_count_leftRegular_iff [RCLike 𝕜] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasSpectralGap ↔
      Finite G ∨ ¬ TauCeti.HasFoelnerSets G := by
  rcases finite_or_infinite G with hfin | hinf
  · exact ⟨fun _ ↦ Or.inl hfin, fun _ ↦ ContRepresentation.hasSpectralGap_of_finite _⟩
  · simpa [not_finite_iff_infinite.mpr hinf] using
      hasSpectralGap_count_leftRegular_iff_of_infinite (G := G) (𝕜 := 𝕜)

/-- For an infinite discrete topological group $G$, $\lambda_G$ on $\ell^2(G, \mathbb{K})$ has
spectral gap if and only if $G$ is non-amenable. -/
theorem hasSpectralGap_count_leftRegular_iff_not_amenable [Infinite G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [RCLike 𝕜] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasSpectralGap ↔ ¬ TauCeti.Amenable G := by
  rw [hasSpectralGap_count_leftRegular_iff_of_infinite, TauCeti.amenable_iff_hasFoelnerSets]

end HulanickiReiter

end MeasureTheory.Measure

namespace MonoidAlgebra

open MeasureTheory.Measure

section Kesten

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

private lemma exists_unit_lt_norm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖T‖) :
    ∃ ξ : E, ‖ξ‖ = 1 ∧ r < ‖T ξ‖ := by
  obtain ⟨ξ₀, hξ₀⟩ := T.exists_mul_lt_of_lt_opNorm hr0 hr
  have hne : ξ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hξ₀
  refine ⟨‖ξ₀‖⁻¹ • ξ₀, norm_smul_inv_norm hne, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  rwa [lt_inv_mul_iff₀ (norm_pos_iff.mpr hne), mul_comm]

private noncomputable def rightTranslateCount (y : G) :
    Lp ℝ 2 (count : Measure G) →L[ℝ] Lp ℝ 2 (count : Measure G) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (· * y) (measurePreserving_mul_right count y)).toContinuousLinearMap

private lemma norm_rightTranslateCount (y : G) (f : Lp ℝ 2 (count : Measure G)) :
    ‖rightTranslateCount y f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_right count y)

private lemma rightTranslateCount_inv_unitMassOne (x : G) :
    rightTranslateCount x⁻¹ (unitMassOne G) =
      indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ) := by
  classical
  refine Lp.ext (ae_count_iff.mpr fun z ↦ ?_)
  have h1 := ae_count_iff.mp
    (Lp.coeFn_compMeasurePreserving (unitMassOne G) (measurePreserving_mul_right count x⁻¹)) z
  have h2 := ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure G))
      (s := ({x} : Set G)) (hs := measurableSet_singleton x) (hμs := by simp) (c := (1 : ℝ))) z
  change (Lp.compMeasurePreserving (· * x⁻¹) (measurePreserving_mul_right count x⁻¹)
    (unitMassOne G) : G → ℝ) z = _
  rw [h1, h2]
  simp [Function.comp_apply, coeFn_unitMassOne_apply, Set.indicator_apply, mul_inv_eq_one]

private lemma leftRegular_rightTranslateCount_comm (g y : G) (f : Lp ℝ 2 (count : Measure G)) :
    (count : Measure G).leftRegular ℝ ℝ 2 g (rightTranslateCount y f) =
      rightTranslateCount y ((count : Measure G).leftRegular ℝ ℝ 2 g f) := by
  refine Lp.ext (ae_count_iff.mpr fun z ↦ ?_)
  have hl1 := ae_count_iff.mp (coeFn_leftRegular (𝕜 := ℝ) count 2 g (rightTranslateCount y f)) z
  have hr1 := ae_count_iff.mp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right count y)) (g⁻¹ * z)
  have hr2 := ae_count_iff.mp
    (Lp.coeFn_compMeasurePreserving ((count : Measure G).leftRegular ℝ ℝ 2 g f)
      (measurePreserving_mul_right count y)) z
  have hl2 := ae_count_iff.mp (coeFn_leftRegular (𝕜 := ℝ) count 2 g f) (z * y)
  change ((count : Measure G).leftRegular ℝ ℝ 2 g (rightTranslateCount y f) : G → ℝ) z =
    (Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right count y)
      ((count : Measure G).leftRegular ℝ ℝ 2 g f) : G → ℝ) z
  rw [hl1, hr2]
  change (Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right count y) f : G → ℝ)
      (g⁻¹ * z) = ((count : Measure G).leftRegular ℝ ℝ 2 g f : G → ℝ) (z * y)
  rw [hr1, hl2]; simp [Function.comp_apply, mul_assoc]

private lemma markovAlgHom_pow_rightTranslateCount_comm (μ : ℝ[G]) (y : G) :
    ∀ (n : ℕ) (f : Lp ℝ 2 (count : Measure G)),
      (markovAlgHom μ ^ n) (rightTranslateCount y f) =
        rightTranslateCount y ((markovAlgHom μ ^ n) f)
  | 0, f => by simp
  | n + 1, f => by
      have h1 (h : Lp ℝ 2 (count : Measure G)) :
          markovAlgHom μ (rightTranslateCount y h) = rightTranslateCount y (markovAlgHom μ h) := by
        rw [markovAlgHom_apply_eq_sum, markovAlgHom_apply_eq_sum, _root_.map_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul, leftRegular_rightTranslateCount_comm]
      have hpow_apply (n : ℕ) (x : Lp ℝ 2 (count : Measure G)) :
          (markovAlgHom μ ^ (n + 1)) x = markovAlgHom μ ((markovAlgHom μ ^ n) x) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hpow_apply, markovAlgHom_pow_rightTranslateCount_comm μ y n f, h1, hpow_apply]

private lemma norm_leftRegular_list_prod_sub_le (u : Lp ℝ 2 (count : Measure G)) {c : ℝ}
    (hc : 0 ≤ c) : ∀ (l : List G),
      (∀ s ∈ l, ‖(count : Measure G).leftRegular ℝ ℝ 2 s u - u‖ ≤ c) →
      ‖(count : Measure G).leftRegular ℝ ℝ 2 l.prod u - u‖ ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | s :: t, hl => by
      set ρ := (count : Measure G).leftRegular ℝ ℝ 2
      have hsplit : ρ (s * t.prod) u - u = ρ s (ρ t.prod u - u) + (ρ s u - u) := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]; abel
      calc ‖ρ (s :: t).prod u - u‖ ≤ ‖ρ s (ρ t.prod u - u)‖ + ‖ρ s u - u‖ := by
            rw [List.prod_cons, hsplit]; exact norm_add_le _ _
        _ ≤ (t.length : ℝ) * c + c := by
            rw [norm_leftRegular_apply]
            exact add_le_add (norm_leftRegular_list_prod_sub_le u hc t fun x hx ↦
              hl x (List.mem_cons_of_mem s hx)) (hl s List.mem_cons_self)
        _ = ((s :: t).length : ℝ) * c := by simp [add_mul]

namespace IsSymmetricProb

variable {μ : ℝ[G]}

/-- **Kesten's Spectral Radius Identity** (unconditional): for any finitely supported symmetric
probability distribution $\mu \in \mathbb{R}[G]$ (without assuming $\mathrm{supp}(\mu)$ generates
$G$), $(p_\mu^{(2n)})^{1/(2n)} \to \lVert M_\mu \rVert$ as $n \to \infty$. -/
theorem tendsto_returnProb_two_mul_rpow (hμ : μ.IsSymmetricProb) :
    Tendsto (fun n : ℕ ↦ (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop
      (𝓝 ‖markovAlgHom μ‖) := by
  set M := markovAlgHom μ
  have hpow_bound (n : ℕ) (ξ : Lp ℝ 2 (count : Measure G)) : ‖(M ^ n) ξ‖ ≤ ‖M‖ ^ n * ‖ξ‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ',
          mul_assoc]
        exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg M))
  have hupper (n : ℕ) (hn : 1 ≤ n) : (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹) ≤ ‖M‖ := by
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hret_le : μ.returnProb (2 * n) ≤ ‖M‖ ^ (2 * n) := by
      rw [hμ.returnProb_two_mul n]
      have hb := hpow_bound n (unitMassOne G); rw [norm_unitMassOne, mul_one] at hb
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [← pow_mul, mul_comm])
    exact (Real.rpow_le_rpow (hμ.returnProb_nonneg (2 * n)) hret_le (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast ‖M‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat,
        ← Real.rpow_mul (norm_nonneg M), mul_inv_cancel₀ h2n_pos.ne', Real.rpow_one])
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hc0 : c < 0
    · exact Eventually.of_forall fun n ↦
        lt_of_lt_of_le hc0 (Real.rpow_nonneg (hμ.returnProb_nonneg (2 * n)) _)
    push Not at hc0
    obtain ⟨c', hcc', hc'M⟩ := exists_between hc
    have hc'0 : 0 < c' := lt_of_le_of_lt hc0 hcc'
    obtain ⟨ξ, hξ1, hMξ⟩ := exists_unit_lt_norm_apply M hc'0.le hc'M
    set δ : ℝ := (‖M ξ‖ - c') / (‖M‖ + 1)
    obtain ⟨S, ψ, hψ1, -, hψξ, w, hw⟩ :=
      MeasureTheory.Measure.exists_finset_truncCountLp_unit_approx hξ1
        (div_pos (sub_pos.mpr hMξ) (by positivity) : 0 < δ)
    have hMψ : c' < ‖M ψ‖ := by
      have hdiff : ‖M ξ - M ψ‖ < ‖M ξ‖ - c' :=
        calc ‖M ξ - M ψ‖ ≤ ‖M‖ * ‖ψ - ξ‖ := by rw [← map_sub, norm_sub_rev]; exact M.le_opNorm _
          _ ≤ ‖M‖ * δ := mul_le_mul_of_nonneg_left hψξ.le (norm_nonneg M)
          _ < ‖M ξ‖ - c' := by
              dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              linarith [sub_pos.mpr hMξ]
      linarith [norm_sub_norm_le (M ξ) (M ψ)]
    set a : ℕ → ℝ := fun k ↦ ‖(M ^ k) ψ‖
    have ha0 : a 0 = 1 := by simp [a, hψ1]
    have ha1_pos : 0 < a 1 := by simpa [a] using hc'0.trans hMψ
    have hlogconv (k : ℕ) : a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
      have hinner : a (k + 1) ^ 2 = ⟪(M ^ k) ψ, (M ^ (k + 2)) ψ⟫_ℝ := by
        simp only [a, ← real_inner_self_eq_norm_sq]
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ' M (k + 1),
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ← hμ.inner_markovAlgHom_left, pow_succ' M k,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hinner ▸ real_inner_le_norm _ _
    have hstep : ∀ k : ℕ, 0 < a k ∧ a 1 * a k ≤ a (k + 1) := fun k ↦ by
      induction k with
      | zero => exact ⟨by rw [ha0]; exact zero_lt_one, by rw [ha0, mul_one]⟩
      | succ k ih =>
          have hak1_pos : 0 < a (k + 1) := lt_of_lt_of_le (mul_pos ha1_pos ih.1) ih.2
          refine ⟨hak1_pos, le_of_mul_le_mul_left ?_ ih.1⟩
          calc a k * (a 1 * a (k + 1)) = (a 1 * a k) * a (k + 1) := by ring
            _ ≤ a (k + 1) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hak1_pos.le
            _ ≤ a k * a (k + 2) := hlogconv k
    have ha_pow : ∀ n : ℕ, c' ^ n ≤ a n := fun n ↦ by
      induction n with
      | zero => simp [ha0]
      | succ n ih =>
          exact (pow_succ' c' n ▸ mul_le_mul (by simpa [a] using hMψ.le) ih
            (pow_nonneg hc'0.le n) ha1_pos.le).trans (hstep n).2
    set L : ℝ := max 1 (∑ x ∈ S, |w x|)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_le_ret (n : ℕ) : a n ≤ L * ‖(M ^ n) (unitMassOne G)‖ := by
      have hMnψ : (M ^ n) ψ =
          ∑ x ∈ S, w x • rightTranslateCount x⁻¹ ((M ^ n) (unitMassOne G)) := by
        rw [hw, _root_.map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← rightTranslateCount_inv_unitMassOne, map_smul,
          markovAlgHom_pow_rightTranslateCount_comm]
      calc a n ≤ ∑ x ∈ S, ‖w x • rightTranslateCount x⁻¹ ((M ^ n) (unitMassOne G))‖ := by
            simp only [a, hMnψ]; exact norm_sum_le _ _
        _ = (∑ x ∈ S, |w x|) * ‖(M ^ n) (unitMassOne G)‖ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, norm_rightTranslateCount]
        _ ≤ L * ‖(M ^ n) (unitMassOne G)‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have htend_L : Tendsto (fun n : ℕ ↦ c' * (L ^ 2) ^ (-(2 * n : ℝ)⁻¹)) atTop (𝓝 c') := by
      have hcont : Continuous fun t : ℝ ↦ c' * (L ^ 2) ^ (-t) :=
        continuous_const.mul ((Real.continuous_const_rpow (pow_ne_zero 2 hL_pos.ne')).comp
          continuous_neg)
      simpa [Function.comp_def] using (hcont.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp
          (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1, htend_L.eventually (lt_mem_nhds hcc')] with n hn hLn
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hsq_le : c' ^ (2 * n) * (L ^ 2)⁻¹ ≤ μ.returnProb (2 * n) := by
      have h1 : c' ^ n / L ≤ ‖(M ^ n) (unitMassOne G)‖ :=
        (div_le_iff₀ hL_pos).mpr (by linarith [ha_pow n, ha_le_ret n])
      rw [hμ.returnProb_two_mul n]
      exact (show c' ^ (2 * n) * (L ^ 2)⁻¹ = (c' ^ n / L) ^ 2 by
        rw [div_pow, ← pow_mul, mul_comm 2 n, div_eq_mul_inv]).trans_le
        (pow_le_pow_left₀ (by positivity) h1 2)
    have hrpow_le : c' * (L ^ 2) ^ (-(2 * n : ℝ)⁻¹) ≤
        (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹) := by
      have hL2_nn : 0 ≤ L ^ 2 := by positivity
      have h := Real.rpow_le_rpow (by positivity) hsq_le (inv_pos.mpr h2n_pos).le
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c' (2 * n),
        Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_mul hc'0.le, mul_inv_cancel₀ h2n_pos.ne',
        Real.rpow_one, Real.inv_rpow hL2_nn, ← Real.rpow_neg hL2_nn] at h
    exact lt_of_lt_of_le hLn hrpow_le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact lt_of_le_of_lt (hupper n hn) hc

/-- If $G$ admits Følner sets, every finitely supported symmetric probability distribution $\mu$
on $G$ has Markov operator norm $\lVert M_\mu \rVert = 1$. -/
theorem norm_markovAlgHom_eq_one_of_hasFoelnerSets (hμ : μ.IsSymmetricProb)
    (hG : TauCeti.HasFoelnerSets G) : ‖markovAlgHom μ‖ = 1 := by
  refine le_antisymm hμ.norm_markovAlgHom_le_one (le_of_forall_sub_le fun ε hε ↦ ?_)
  obtain ⟨ξ, hξ1, hξF⟩ := (ContRepresentation.hasAlmostInvariantVectors_def _).mp
    (hasAlmostInvariantVectors_count_leftRegular (G := G) (𝕜 := ℝ) hG)
    μ.coeff.support (Real.sqrt (2 * ε)) (Real.sqrt_pos.mpr (by positivity))
  have hsum : ∑ g ∈ μ.coeff.support,
      μ.coeff g * ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖ ^ 2 ≤ 2 * ε := by
    calc ∑ g ∈ μ.coeff.support, μ.coeff g * ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖ ^ 2
        ≤ ∑ g ∈ μ.coeff.support, μ.coeff g * (2 * ε) := by
          refine Finset.sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_left ?_ (hμ.coeff_nonneg g)
          have hlt := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (hξF g hg)
          rw [Real.sq_sqrt (by positivity)] at hlt; exact hlt.le
      _ = 2 * ε := by rw [← Finset.sum_mul, hμ.sum_support_coeff, one_mul]
  have hdir : 1 - ⟪markovAlgHom μ ξ, ξ⟫_ℝ = (1 / 2 : ℝ) * ∑ g ∈ μ.coeff.support,
      μ.coeff g * ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖ ^ 2 := by
    rw [← hμ.inner_sub_markovAlgHom_self ξ, inner_sub_left, real_inner_self_eq_norm_sq, hξ1,
      one_pow]
  have hcs : ⟪markovAlgHom μ ξ, ξ⟫_ℝ ≤ ‖markovAlgHom μ‖ :=
    (real_inner_le_norm _ _).trans (by simpa [hξ1] using (markovAlgHom μ).le_opNorm ξ)
  linarith

/-- If $\mathrm{supp}(\mu)$ generates $G$ as a subgroup and $\lVert M_\mu \rVert = 1$, then $G$
admits Følner sets. -/
theorem hasFoelnerSets_of_norm_markovAlgHom_eq_one (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    (hM1 : ‖markovAlgHom μ‖ = 1) : TauCeti.HasFoelnerSets G := by
  classical
  rw [← hasAlmostInvariantVectors_count_leftRegular_iff (G := G) (𝕜 := ℝ),
    ContRepresentation.hasAlmostInvariantVectors_def]
  set M := markovAlgHom μ
  have hwords : ∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ μ.coeff.support) ∧ l.prod = g := fun g ↦ by
    refine Subgroup.closure_induction
      (p := fun x _ ↦ ∃ l : List G, (∀ s ∈ l, s ∈ μ.coeff.support) ∧ l.prod = x)
      (fun s hs ↦ ⟨[s], List.forall_mem_singleton.mpr (Finset.mem_coe.mp hs), List.prod_singleton⟩)
      ⟨[], by simp, by simp⟩
      (fun _ _ _ _ ⟨lx, hlx, hpx⟩ ⟨ly, hly, hpy⟩ ↦
        ⟨lx ++ ly, fun s hs ↦ (List.mem_append.mp hs).elim (hlx s) (hly s),
          by rw [List.prod_append, hpx, hpy]⟩)
      (fun _ _ ⟨lx, hlx, hpx⟩ ↦ ⟨(lx.map Inv.inv).reverse, fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
        exact hμ.inv_mem_support_iff.mpr (hlx t ht),
        by rw [← hpx, List.prod_inv_reverse]⟩) (by simp [hgen] : g ∈ Subgroup.closure _)
  choose l hl_mem hl_prod using hwords
  intro K ε hε
  set R : ℕ := K.sup (fun g ↦ (l g).length) + 1
  have hR_pos : (0 : ℝ) < R := by positivity
  set c : ℝ := ε / (2 * (R : ℝ))
  have hc_pos : 0 < c := by positivity
  set μ_min : ℝ := μ.coeff.support.inf' hμ.support_nonempty μ.coeff
  have hμ_min_pos : 0 < μ_min :=
    (Finset.lt_inf'_iff hμ.support_nonempty).mpr fun _ hs ↦ hμ.coeff_pos_of_mem_support hs
  set δ : ℝ := min (1 / 2) (μ_min * c ^ 2 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hrad_pos : 0 < 1 - δ ^ 2 / 4 := by nlinarith [show δ ≤ 1 / 2 from min_le_left _ _]
  obtain ⟨ξ, hξ1, hMξ⟩ := exists_unit_lt_norm_apply M (Real.sqrt_nonneg _)
    (hM1 ▸ (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      (by rw [Real.sq_sqrt hrad_pos.le]; nlinarith [sq_pos_of_pos hδ_pos]))
  set η : Lp ℝ 2 (count : Measure G) := |ξ|
  have hη_apply (x : G) : (η : G → ℝ) x = |(ξ : G → ℝ) x| := ae_count_iff.mp (Lp.coeFn_abs ξ) x
  have hη1 : ‖η‖ = 1 := by
    have hfn : (fun x : G ↦ ‖(η : G → ℝ) x‖ ^ 2) = fun x : G ↦ ‖(ξ : G → ℝ) x‖ ^ 2 :=
      funext fun x ↦ by simp [hη_apply x]
    have hsq := (MeasureTheory.Measure.hasSum_norm_sq_count η).unique
      (hfn ▸ MeasureTheory.Measure.hasSum_norm_sq_count ξ)
    rw [hξ1, one_pow] at hsq; nlinarith [norm_nonneg η]
  have hMη_nonneg (x : G) : 0 ≤ (M η : G → ℝ) x := by
    rw [coeFn_markovAlgHom_apply]
    exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (hμ.coeff_nonneg g) (hη_apply _ ▸ abs_nonneg _)
  have hMξ_le_Mη : ‖M ξ‖ ^ 2 ≤ ‖M η‖ ^ 2 := by
    refine hasSum_le (fun x ↦ ?_) (MeasureTheory.Measure.hasSum_norm_sq_count (M ξ))
      (MeasureTheory.Measure.hasSum_norm_sq_count (M η))
    have habs_le : |(M ξ : G → ℝ) x| ≤ (M η : G → ℝ) x := by
      rw [coeFn_markovAlgHom_apply, coeFn_markovAlgHom_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun g _ ↦ by
        rw [abs_mul, abs_of_nonneg (hμ.coeff_nonneg g), hη_apply])
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hMη_sq : 1 - δ ^ 2 / 4 < ‖M η‖ ^ 2 := by
    have hr_sq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr hMξ
    rw [Real.sq_sqrt hrad_pos.le] at hr_sq; linarith
  have hinner_nonneg : 0 ≤ ⟪η, M η⟫_ℝ :=
    hasSum_le (fun x ↦ mul_nonneg (hMη_nonneg x) (hη_apply x ▸ abs_nonneg _))
      hasSum_zero (MeasureTheory.Measure.hasSum_inner_count η (M η))
  set ζ : Lp ℝ 2 (count : Measure G) := η + M η
  have hζ_ge_one : 1 ≤ ‖ζ‖ := by
    have hsq : 1 ≤ ‖ζ‖ ^ 2 := by rw [norm_add_sq_real, hη1]; nlinarith [sq_nonneg ‖M η‖]
    nlinarith [norm_nonneg ζ]
  have hζ_disp : ‖ζ - M ζ‖ < δ := by
    have heq : ζ - M ζ = η - (M ^ 2) η := by
      simp only [ζ, map_add, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; abel
    have hcontr := hμ.norm_sub_markovAlgHom_sq_apply_sq_le η
    rw [hη1, one_pow] at hcontr
    have hsq : ‖ζ - M ζ‖ ^ 2 < (δ / 2) ^ 2 := by rw [heq]; nlinarith
    linarith [(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq]
  set u : Lp ℝ 2 (count : Measure G) := ‖ζ‖⁻¹ • ζ
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hζ_ge_one))
  have hu_dir : ⟪u - M u, u⟫_ℝ < δ := by
    have hu_sub : u - M u = ‖ζ‖⁻¹ • (ζ - M ζ) := by simp only [u, map_smul, smul_sub]
    calc ⟪u - M u, u⟫_ℝ ≤ ‖u - M u‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖ζ‖⁻¹ * ‖ζ - M ζ‖ := by
          rw [hu1, mul_one, hu_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ζ))]
      _ ≤ 1 * ‖ζ - M ζ‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hζ_ge_one) (norm_nonneg _)
      _ < δ := by linarith
  have hu_supp (s : G) (hs : s ∈ μ.coeff.support) :
      ‖(count : Measure G).leftRegular ℝ ℝ 2 s u - u‖ ≤ c := by
    have hsingle : (1 / 2 : ℝ) * (μ.coeff s *
        ‖(count : Measure G).leftRegular ℝ ℝ 2 s u - u‖ ^ 2) ≤ ⟪u - M u, u⟫_ℝ := by
      rw [hμ.inner_sub_markovAlgHom_self u]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun g ↦ μ.coeff g * ‖(count : Measure G).leftRegular ℝ ℝ 2 g u - u‖ ^ 2)
        (fun g _ ↦ mul_nonneg (hμ.coeff_nonneg g) (sq_nonneg _)) hs) (by positivity)
    have hmul_lt : μ_min * ‖(count : Measure G).leftRegular ℝ ℝ 2 s u - u‖ ^ 2 < μ_min * c ^ 2 := by
      have hle := mul_le_mul_of_nonneg_right (Finset.inf'_le μ.coeff hs)
        (sq_nonneg ‖(count : Measure G).leftRegular ℝ ℝ 2 s u - u‖)
      linarith [show δ ≤ μ_min * c ^ 2 / 2 from min_le_right _ _]
    exact ((sq_lt_sq₀ (norm_nonneg _) hc_pos.le).mp
      (lt_of_mul_lt_mul_left hmul_lt hμ_min_pos.le)).le
  refine ⟨u, hu1, fun g hg ↦ ?_⟩
  have hlen_le : ((l g).length : ℝ) ≤ R := by
    exact_mod_cast Nat.le_succ_of_le (Finset.le_sup (f := fun k ↦ (l k).length) hg)
  calc ‖(count : Measure G).leftRegular ℝ ℝ 2 g u - u‖
      = ‖(count : Measure G).leftRegular ℝ ℝ 2 (l g).prod u - u‖ := by rw [hl_prod g]
    _ ≤ ((l g).length : ℝ) * c :=
        norm_leftRegular_list_prod_sub_le u hc_pos.le (l g) fun s hs ↦ hu_supp s (hl_mem g s hs)
    _ ≤ (R : ℝ) * c := mul_le_mul_of_nonneg_right hlen_le hc_pos.le
    _ = ε / 2 := by dsimp only [c]; field_simp
    _ < ε := half_lt_self hε

/-- **Kesten's Generating Equivalence** (`List.TFAE` form): if $\mathrm{supp}(\mu)$ generates $G$
as a subgroup, then admitting Følner sets, having Markov operator norm $1$, and having
$(p_\mu^{(2n)})^{1/(2n)} \to 1$ are equivalent. -/
theorem kesten_tfae (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    List.TFAE [TauCeti.HasFoelnerSets G, ‖markovAlgHom μ‖ = 1,
      Tendsto (fun n : ℕ ↦ (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop (𝓝 1)] := by
  tfae_have 1 → 2 := hμ.norm_markovAlgHom_eq_one_of_hasFoelnerSets
  tfae_have 2 → 3 := fun hM1 ↦ hM1 ▸ hμ.tendsto_returnProb_two_mul_rpow
  tfae_have 3 → 2 := fun htend ↦ tendsto_nhds_unique hμ.tendsto_returnProb_two_mul_rpow htend
  tfae_have 2 → 1 := hμ.hasFoelnerSets_of_norm_markovAlgHom_eq_one hgen
  tfae_finish

/-- **Kesten's Operator-Norm Criterion**: when $\mathrm{supp}(\mu)$ generates $G$, $G$ admits
Følner sets if and only if $\lVert M_\mu \rVert = 1$. -/
theorem hasFoelnerSets_iff_norm_markovAlgHom_eq_one (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    TauCeti.HasFoelnerSets G ↔ ‖markovAlgHom μ‖ = 1 := (hμ.kesten_tfae hgen).out 1 2

/-- Unconditionally, $\lVert M_\mu \rVert = 1$ if and only if $(p_\mu^{(2n)})^{1/(2n)} \to 1$. -/
theorem norm_markovAlgHom_eq_one_iff_tendsto_returnProb (hμ : μ.IsSymmetricProb) :
    ‖markovAlgHom μ‖ = 1 ↔
      Tendsto (fun n : ℕ ↦ (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop (𝓝 1) :=
  ⟨fun hM1 ↦ hM1 ▸ hμ.tendsto_returnProb_two_mul_rpow,
    fun htend ↦ tendsto_nhds_unique hμ.tendsto_returnProb_two_mul_rpow htend⟩

/-- For a discrete topological group $G$, when $\mathrm{supp}(\mu)$ generates $G$, $G$ is amenable
if and only if $\lVert M_\mu \rVert = 1$. -/
theorem amenable_iff_norm_markovAlgHom_eq_one
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    (hμ : μ.IsSymmetricProb) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    TauCeti.Amenable G ↔ ‖markovAlgHom μ‖ = 1 := by
  rw [TauCeti.amenable_iff_hasFoelnerSets, hμ.hasFoelnerSets_iff_norm_markovAlgHom_eq_one hgen]

end IsSymmetricProb

end Kesten

section ReturnProbMeasurableFree

/-- **Kesten's Return-Probability Criterion** (measurable-space-free form): when
$\mathrm{supp}(\mu)$ generates $G$, $G$ admits Følner sets iff $(p_\mu^{(2n)})^{1/(2n)} \to 1$. -/
theorem IsSymmetricProb.hasFoelnerSets_iff_tendsto_returnProb {G : Type*} [Group G] {μ : ℝ[G]}
    (hμ : μ.IsSymmetricProb) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    TauCeti.HasFoelnerSets G ↔
      Tendsto (fun n : ℕ ↦ (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop (𝓝 1) := by
  let : MeasurableSpace G := ⊤; exact (hμ.kesten_tfae hgen).out 1 3

/-- Discrete-group amenability form of Kesten's return-probability criterion. -/
theorem IsSymmetricProb.amenable_iff_tendsto_returnProb {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] {μ : ℝ[G]}
    (hμ : μ.IsSymmetricProb) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    TauCeti.Amenable G ↔
      Tendsto (fun n : ℕ ↦ (μ.returnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop (𝓝 1) := by
  rw [TauCeti.amenable_iff_hasFoelnerSets, hμ.hasFoelnerSets_iff_tendsto_returnProb hgen]

end ReturnProbMeasurableFree

section UniformFreeWalk

/-- The **uniform symmetric random walk** on the free group $F(\alpha)$ over a finite alphabet
$\alpha$, assigning weight $(2 \lvert \alpha \rvert)^{-1}$ to each $a$ and $a^{-1}$. -/
noncomputable def uniformFreeWalk (α : Type*) [Fintype α] : ℝ[FreeGroup α] :=
  (2 * (Fintype.card α : ℝ))⁻¹ •
    ∑ a : α, (MonoidAlgebra.single (FreeGroup.of a) (1 : ℝ) +
      MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : ℝ))

/-- Definitional expansion of `MonoidAlgebra.uniformFreeWalk`. -/
theorem uniformFreeWalk_def (α : Type*) [Fintype α] :
    uniformFreeWalk α = (2 * (Fintype.card α : ℝ))⁻¹ •
      ∑ a : α, (MonoidAlgebra.single (FreeGroup.of a) (1 : ℝ) +
        MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : ℝ)) := (rfl)

private lemma freeGroup_of_ne_inv_of {α : Type*} (a b : α) :
    FreeGroup.of a ≠ (FreeGroup.of b)⁻¹ := by
  intro heq
  let φ : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hφ := congrArg (fun x ↦ Multiplicative.toAdd (φ x)) heq; simp [φ] at hφ

/-- Exact coefficient formula for `MonoidAlgebra.uniformFreeWalk` on a finite alphabet. -/
theorem coeff_uniformFreeWalk {α : Type*} [Fintype α] [DecidableEq (FreeGroup α)]
    (g : FreeGroup α) :
    (uniformFreeWalk α).coeff g =
      if ∃ a : α, g = FreeGroup.of a ∨ g = (FreeGroup.of a)⁻¹ then
        (2 * (Fintype.card α : ℝ))⁻¹
      else 0 := by
  rw [uniformFreeWalk_def, coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum, sum_apply]
  have hterm (a : α) : (MonoidAlgebra.single (FreeGroup.of a) (1 : ℝ) +
      MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : ℝ)).coeff g =
        (if g = FreeGroup.of a then (1 : ℝ) else 0) + if g = (FreeGroup.of a)⁻¹ then 1 else 0 := by
    simp [Finsupp.single_apply]
  simp_rw [hterm]
  split_ifs with hex
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · rcases ha₀ with rfl | rfl
      · simp [freeGroup_of_ne_inv_of a₀ a₀]
      · simp [(freeGroup_of_ne_inv_of a₀ a₀).symm]
    · intro b _ hb
      rcases ha₀ with rfl | rfl
      · simp [show FreeGroup.of a₀ ≠ FreeGroup.of b from fun h ↦ hb (FreeGroup.of_injective h).symm,
          freeGroup_of_ne_inv_of a₀ b]
      · simp [(freeGroup_of_ne_inv_of b a₀).symm,
          show (FreeGroup.of a₀)⁻¹ ≠ (FreeGroup.of b)⁻¹ from
            fun h ↦ hb (FreeGroup.of_injective (inv_inj.mp h)).symm]
    · intro ha₀_mem; exact False.elim (ha₀_mem (Finset.mem_univ a₀))
  · push Not at hex
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [(hex a).1, (hex a).2], mul_zero]

/-- Support of `MonoidAlgebra.uniformFreeWalk` equals $\{a, a^{-1} \mid a \in \alpha\}$. -/
@[grind =]
theorem mem_support_uniformFreeWalk_iff {α : Type*} [Fintype α] [Nonempty α] (g : FreeGroup α) :
    g ∈ (uniformFreeWalk α).coeff.support ↔
      ∃ a : α, g = FreeGroup.of a ∨ g = (FreeGroup.of a)⁻¹ := by
  classical
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finsupp.mem_support_iff, coeff_uniformFreeWalk]
  split_ifs with hex
  · simp [hex, hcard.ne']
  · simp [hex]

/-- On any finite nonempty alphabet, `uniformFreeWalk` is a symmetric probability distribution. -/
theorem isSymmetricProb_uniformFreeWalk (α : Type*) [Fintype α] [Nonempty α] :
    (uniformFreeWalk α).IsSymmetricProb := by
  classical
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [isSymmetricProb_iff]
  refine ⟨fun g ↦ by rw [coeff_uniformFreeWalk]; split_ifs <;> positivity, ?_, fun g ↦ ?_⟩
  · have haug : MonoidAlgebra.augmentation ℝ (FreeGroup α) (uniformFreeWalk α) = 1 := by
      rw [uniformFreeWalk_def, ← MonoidAlgebra.augmentationLinearMap_apply, map_smul,
        _root_.map_sum]
      simp only [MonoidAlgebra.augmentationLinearMap_apply, map_add,
        MonoidAlgebra.augmentation_single, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp; ring
    conv_lhs at haug => rw [← MonoidAlgebra.sum_coeff_single (uniformFreeWalk α)]
    rw [Finsupp.sum, _root_.map_sum] at haug; simpa [Finsupp.sum] using haug
  · rw [coeff_uniformFreeWalk, coeff_uniformFreeWalk]
    exact if_congr (exists_congr fun _ ↦ by rw [inv_eq_iff_eq_inv, inv_inj, or_comm]) rfl rfl

/-- On any finite nonempty alphabet, the support of `uniformFreeWalk` generates $F(\alpha)$. -/
theorem closure_support_uniformFreeWalk (α : Type*) [Fintype α] [Nonempty α] :
    Subgroup.closure ((uniformFreeWalk α).coeff.support : Set (FreeGroup α)) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of α]
  refine Subgroup.closure_mono ?_
  rintro g ⟨a, rfl⟩
  rw [Finset.mem_coe, mem_support_uniformFreeWalk_iff]
  exact ⟨a, Or.inl rfl⟩

/-- **Free-Group Strict Contraction**: for any finite nontrivial alphabet $\alpha$
($2 \le \lvert \alpha \rvert < \infty$), $\lVert M_{\mathrm{unif}} \rVert < 1$ on $F(\alpha)$. -/
theorem norm_markovAlgHom_uniformFreeWalk_lt_one (α : Type*) [Fintype α] [Nontrivial α]
    [MeasurableSpace (FreeGroup α)] [DiscreteMeasurableSpace (FreeGroup α)] :
    ‖markovAlgHom (uniformFreeWalk α)‖ < 1 := by
  have hsymm := isSymmetricProb_uniformFreeWalk α
  refine lt_of_le_of_ne hsymm.norm_markovAlgHom_le_one fun h1 ↦ ?_
  have hfoelner :=
    hsymm.hasFoelnerSets_of_norm_markovAlgHom_eq_one (closure_support_uniformFreeWalk α) h1
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := ⟨rfl⟩
  have : IsTopologicalGroup (FreeGroup α) := {}
  exact TauCeti.not_amenable_freeGroup (TauCeti.amenable_iff_hasFoelnerSets.mpr hfoelner)

/-- Explicit cardinality form ($2 \le \lvert \alpha \rvert$) of strict contraction on
$F(\alpha)$. -/
theorem norm_markovAlgHom_uniformFreeWalk_lt_one_of_two_le_card {α : Type*} [Fintype α]
    [MeasurableSpace (FreeGroup α)] [DiscreteMeasurableSpace (FreeGroup α)]
    (hcard : 2 ≤ Fintype.card α) : ‖markovAlgHom (uniformFreeWalk α)‖ < 1 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact norm_markovAlgHom_uniformFreeWalk_lt_one α

end UniformFreeWalk

end MonoidAlgebra
