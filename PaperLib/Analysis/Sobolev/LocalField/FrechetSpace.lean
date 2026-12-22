module

public import PaperLib.Analysis.Sobolev.LocalField.WeightedHilbert

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth Sobolev Fréchet Space and Schwartz--Bruhat Density on Local Fields

This module constructs the smooth Zúñiga-Galindo Fréchet space $\mathcal{H}_\infty(K^n) =
\bigcap_{\ell=0}^\infty \mathcal{H}_\ell(K^n)$ (`LocalFieldAnalysis.LocalVecSmoothSobolev`) over
any nonarchimedean local field $K$ equipped with a rank-zero additive character $\chi$ and
normalized product Haar measure `LocalFieldAnalysis.localVecHaar`.

It defines the intersection submodule `LocalFieldAnalysis.localVecSmoothSobolevSubmodule`, the
wrapper type `LocalFieldAnalysis.LocalVecSmoothSobolev`, the canonical linear projections
`LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolev` and continuous projections
`LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolevCLM`, the translation-invariant Fréchet metric
`LocalFieldAnalysis.localVecSmoothDist`, topological vector space and completeness instances on
`LocalFieldAnalysis.LocalVecSmoothSobolev`, and the Schwartz--Bruhat embeddings
`LocalFieldAnalysis.LocalVecSobolevSpace.ofLocalSchwartz` and
`LocalFieldAnalysis.LocalVecSmoothSobolev.ofLocalSchwartz` together with density of
$\mathcal{D}(K^n)$ in every $\mathcal{H}_\ell(K^n)$ and in $\mathcal{H}_\infty(K^n)$. All
declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.localVecSmoothSobolevSubmodule`,
  `LocalFieldAnalysis.localVecSmoothSobolevSubmodule_def`,
  `LocalFieldAnalysis.mem_localVecSmoothSobolevSubmodule_iff`: projective intersection
  $\bigcap_{\ell=0}^\infty \mathcal{H}_\ell(K^n)$ inside $L^2(K^n)$.
* `LocalFieldAnalysis.LocalVecSmoothSobolev`, `LocalFieldAnalysis.LocalVecSmoothSobolev.ofMem`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toL2`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toL2_ofMem`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.mem_sobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.ext_toL2`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toL2_toSobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolev_ofMem`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.cast_toSobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.norm_toSobolev_mono`: smooth Sobolev Fréchet space
  and compatible projections to $\mathcal{H}_\ell(K^n)$.
* `LocalFieldAnalysis.localVecSmoothDist`, `LocalFieldAnalysis.localVecSmoothDist_def`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.dist_eq_localVecSmoothDist`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.dist_eq_dist_sub_zero`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.dist_lt_of_norm_toSobolev_lt`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.tendsto_iff_forall_tendsto_toSobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.continuous_toSobolev`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolevCLM`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolevCLM_apply`: Fréchet metric, convergence
  criterion, continuous projections, topological vector space structure, and completeness.
* `LocalFieldAnalysis.LocalVecSobolevSpace.ofLocalSchwartz`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toL2_ofLocalSchwartz`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.ofLocalSchwartz`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toL2_ofLocalSchwartz`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toSobolev_ofLocalSchwartz`,
  `LocalFieldAnalysis.denseRange_ofLocalSchwartz`,
  `LocalFieldAnalysis.denseRange_smoothOfLocalSchwartz`: Schwartz--Bruhat embeddings and density
  in $\mathcal{H}_\ell(K^n)$ and $\mathcal{H}_\infty(K^n)$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace NNRat NNReal Pointwise

/-! ### Smooth Sobolev Fréchet Space $\mathcal{H}_\infty(K^n)$ -/

section SmoothSobolev

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The $\mathbb{C}$-linear intersection $\mathcal{H}_\infty(K^n) = \bigcap_{\ell=0}^\infty
\mathcal{H}_\ell(K^n)$ inside $L^2(K^n)$. -/
noncomputable def localVecSmoothSobolevSubmodule (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Submodule ℂ (Lp ℂ 2 (localVecHaar K n)) :=
  ⨅ ℓ : ℕ, localVecSobolevSubmodule K n χ hχ ℓ

/-- Defining formula for `localVecSmoothSobolevSubmodule`. -/
theorem localVecSmoothSobolevSubmodule_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    localVecSmoothSobolevSubmodule K n χ hχ =
      ⨅ ℓ : ℕ, localVecSobolevSubmodule K n χ hχ ℓ := by
  rfl

/-- Membership characterization for `localVecSmoothSobolevSubmodule`. -/
@[simp, grind =]
theorem mem_localVecSmoothSobolevSubmodule_iff {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)} :
    u ∈ localVecSmoothSobolevSubmodule K n χ hχ ↔
      ∀ ℓ : ℕ, u ∈ localVecSobolevSubmodule K n χ hχ ℓ := by
  rw [localVecSmoothSobolevSubmodule_def, Submodule.mem_iInf]

variable (K) in
/-- The smooth Zúñiga-Galindo Fréchet space $\mathcal{H}_\infty(K^n) = \bigcap_{\ell=0}^\infty
\mathcal{H}_\ell(K^n)$ equipped with its projective metric topology. -/
@[ext]
structure LocalVecSmoothSobolev (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) where
  /-- The underlying `L^2(K^n)` element lying in every Sobolev space
  $\mathcal{H}_\ell(K^n)$. -/
  val : ↥(localVecSmoothSobolevSubmodule K n χ hχ)

namespace LocalVecSmoothSobolev

section MetricAndTopology

variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
  {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}

/-- Construct an element of `LocalVecSmoothSobolev K n χ hχ` from an element of
`localVecSmoothSobolevSubmodule K n χ hχ`. -/
noncomputable def ofMem (u : Lp ℂ 2 (localVecHaar K n))
    (hu : u ∈ localVecSmoothSobolevSubmodule K n χ hχ) : LocalVecSmoothSobolev K n χ hχ :=
  ⟨⟨u, hu⟩⟩

/-- The underlying element of `Lp ℂ 2 (localVecHaar K n)`. -/
noncomputable def toL2 (u : LocalVecSmoothSobolev K n χ hχ) : Lp ℂ 2 (localVecHaar K n) :=
  u.val.val

/-- `toL2` recovers the input element from `ofMem`. -/
@[simp, grind =]
theorem toL2_ofMem (u : Lp ℂ 2 (localVecHaar K n))
    (hu : u ∈ localVecSmoothSobolevSubmodule K n χ hχ) : (ofMem u hu).toL2 = u := by
  rfl

/-- Membership of `u.toL2` in `localVecSobolevSubmodule K n χ hχ ℓ` for every
$\ell \in \mathbb{N}$. -/
theorem mem_sobolev (u : LocalVecSmoothSobolev K n χ hχ) (ℓ : ℕ) :
    u.toL2 ∈ localVecSobolevSubmodule K n χ hχ ℓ :=
  (mem_localVecSmoothSobolevSubmodule_iff hχ).mp u.val.property ℓ

/-- Extensionality via `toL2`. -/
@[ext]
theorem ext_toL2 {u v : LocalVecSmoothSobolev K n χ hχ} (h : u.toL2 = v.toL2) : u = v :=
  LocalVecSmoothSobolev.ext (Subtype.ext h)

/-- Additive commutative group structure on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (LocalVecSmoothSobolev K n χ hχ) :=
  fast_instance% Equiv.addCommGroup
    { toFun := fun u ↦ u.val
      invFun := fun v ↦ ⟨v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Complex vector space structure on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instModule : Module ℂ (LocalVecSmoothSobolev K n χ hχ) :=
  fast_instance% AddEquiv.module ℂ
    { toFun := fun u ↦ u.val
      invFun := fun v ↦ ⟨v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Coercion `toL2` maps `0` to `0`. -/
@[simp, grind =]
theorem toL2_zero : (0 : LocalVecSmoothSobolev K n χ hχ).toL2 = 0 := by rfl

/-- Coercion `toL2` preserves addition. -/
@[simp, grind =]
theorem toL2_add (u v : LocalVecSmoothSobolev K n χ hχ) :
    (u + v).toL2 = u.toL2 + v.toL2 := by rfl

/-- Coercion `toL2` preserves negation. -/
@[simp, grind =]
theorem toL2_neg (u : LocalVecSmoothSobolev K n χ hχ) : (-u).toL2 = -u.toL2 := by rfl

/-- Coercion `toL2` preserves subtraction. -/
@[simp, grind =]
theorem toL2_sub (u v : LocalVecSmoothSobolev K n χ hχ) :
    (u - v).toL2 = u.toL2 - v.toL2 := by rfl

/-- Coercion `toL2` preserves complex scalar multiplication. -/
@[simp, grind =]
theorem toL2_smul (c : ℂ) (u : LocalVecSmoothSobolev K n χ hχ) :
    (c • u).toL2 = c • u.toL2 := by rfl

/-- Canonical $\mathbb{C}$-linear projection
`LocalVecSmoothSobolev K n χ hχ →ₗ[ℂ] LocalVecSobolevSpace K n χ hχ ℓ`. -/
noncomputable def toSobolev (ℓ : ℕ) :
    LocalVecSmoothSobolev K n χ hχ →ₗ[ℂ] LocalVecSobolevSpace K n χ hχ ℓ where
  toFun u := LocalVecSobolevSpace.ofMem u.toL2 (u.mem_sobolev ℓ)
  map_add' _ _ := LocalVecSobolevSpace.ext_toL2 (by simp)
  map_smul' _ _ := LocalVecSobolevSpace.ext_toL2 (by simp)

/-- `toL2` commutes with `toSobolev`. -/
@[simp, grind =]
theorem toL2_toSobolev (ℓ : ℕ) (u : LocalVecSmoothSobolev K n χ hχ) :
    (u.toSobolev ℓ).toL2 = u.toL2 :=
  LocalVecSobolevSpace.toL2_ofMem u.toL2 (u.mem_sobolev ℓ)

/-- `toSobolev ℓ` on `ofMem u hu` recovers `LocalVecSobolevSpace.ofMem`. -/
@[simp, grind =]
theorem toSobolev_ofMem (u : Lp ℂ 2 (localVecHaar K n))
    (hu : u ∈ localVecSmoothSobolevSubmodule K n χ hχ) (ℓ : ℕ) :
    (ofMem u hu).toSobolev ℓ =
      LocalVecSobolevSpace.ofMem u ((mem_localVecSmoothSobolevSubmodule_iff hχ).mp hu ℓ) :=
  LocalVecSobolevSpace.ext_toL2 (by simp)

/-- Compatibility of `toSobolev` with the Sobolev inclusion `LocalVecSobolevSpace.cast`. -/
theorem cast_toSobolev {m ℓ : ℕ} (h : ℓ ≤ m) (u : LocalVecSmoothSobolev K n χ hχ) :
    LocalVecSobolevSpace.cast h (u.toSobolev m) = u.toSobolev ℓ :=
  LocalVecSobolevSpace.ext_toL2 (by simp)

/-- Monotonicity of Sobolev norms `‖u.toSobolev ℓ‖` in the order `ℓ`. -/
theorem norm_toSobolev_mono {m ℓ : ℕ} (h : ℓ ≤ m) (u : LocalVecSmoothSobolev K n χ hχ) :
    ‖u.toSobolev ℓ‖ ≤ ‖u.toSobolev m‖ := by
  simpa only [cast_toSobolev h u] using LocalVecSobolevSpace.norm_cast_le h (u.toSobolev m)

end MetricAndTopology

end LocalVecSmoothSobolev

/-- Translation-invariant Fréchet metric on $\mathcal{H}_\infty(K^n)$:
$d_\infty(u, v) = \sum_{\ell=0}^\infty 2^{-\ell} \frac{\|u - v\|_\ell}{1 + \|u - v\|_\ell}$. -/
noncomputable def localVecSmoothDist {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u v : LocalVecSmoothSobolev K n χ hχ) : ℝ :=
  ∑' ℓ : ℕ, (2 : ℝ)⁻¹ ^ ℓ * (‖u.toSobolev ℓ - v.toSobolev ℓ‖ /
    (1 + ‖u.toSobolev ℓ - v.toSobolev ℓ‖))

/-- Defining formula for `localVecSmoothDist`. -/
theorem localVecSmoothDist_def {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} (u v : LocalVecSmoothSobolev K n χ hχ) :
    localVecSmoothDist u v = ∑' ℓ : ℕ, (2 : ℝ)⁻¹ ^ ℓ * (‖u.toSobolev ℓ - v.toSobolev ℓ‖ /
      (1 + ‖u.toSobolev ℓ - v.toSobolev ℓ‖)) := by
  rfl

namespace LocalVecSmoothSobolev

section MetricSpaceInstance

variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
  {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}

private lemma summable_smoothDist_terms (u v : LocalVecSmoothSobolev K n χ hχ) :
    Summable fun ℓ : ℕ ↦ (2 : ℝ)⁻¹ ^ ℓ *
      (‖u.toSobolev ℓ - v.toSobolev ℓ‖ / (1 + ‖u.toSobolev ℓ - v.toSobolev ℓ‖)) := by
  refine Summable.of_nonneg_of_le (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_)
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have hx : 0 ≤ ‖u.toSobolev ℓ - v.toSobolev ℓ‖ := norm_nonneg _
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith))

private lemma div_one_add_le_div_one_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma div_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : (a + b) / (1 + (a + b)) ≤ a / (1 + (a + b)) + b / (1 + (a + b)) := by
    rw [add_div]
  exact h1.trans (add_le_add
    (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hb (by linarith) (by linarith)))

/-- The Fréchet metric space instance on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instMetricSpace : MetricSpace (LocalVecSmoothSobolev K n χ hχ) where
  dist := localVecSmoothDist
  dist_self u := by simp [localVecSmoothDist_def]
  dist_comm u v := by simp only [localVecSmoothDist_def, norm_sub_rev]
  dist_triangle u v w := by
    simp only [localVecSmoothDist_def]
    have hterm (ℓ : ℕ) : (2 : ℝ)⁻¹ ^ ℓ * (‖u.toSobolev ℓ - w.toSobolev ℓ‖ /
        (1 + ‖u.toSobolev ℓ - w.toSobolev ℓ‖)) ≤
        (2 : ℝ)⁻¹ ^ ℓ * (‖u.toSobolev ℓ - v.toSobolev ℓ‖ /
          (1 + ‖u.toSobolev ℓ - v.toSobolev ℓ‖)) +
        (2 : ℝ)⁻¹ ^ ℓ * (‖v.toSobolev ℓ - w.toSobolev ℓ‖ /
          (1 + ‖v.toSobolev ℓ - w.toSobolev ℓ‖)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri :=
        norm_sub_le_norm_sub_add_norm_sub (u.toSobolev ℓ) (v.toSobolev ℓ) (w.toSobolev ℓ)
      exact (div_one_add_le_div_one_add (norm_nonneg _) (by positivity) htri).trans
        (div_one_add_add_le (norm_nonneg _) (norm_nonneg _))
    exact ((summable_smoothDist_terms u w).tsum_le_tsum hterm
      ((summable_smoothDist_terms u v).add (summable_smoothDist_terms v w))).trans_eq
      ((summable_smoothDist_terms u v).tsum_add (summable_smoothDist_terms v w))
  eq_of_dist_eq_zero {u v} h0 := by
    rw [localVecSmoothDist_def] at h0
    have hterm0 : (2 : ℝ)⁻¹ ^ 0 * (‖u.toSobolev 0 - v.toSobolev 0‖ /
        (1 + ‖u.toSobolev 0 - v.toSobolev 0‖)) = 0 := by
      have hle := (summable_smoothDist_terms u v).le_tsum (0 : ℕ) fun ℓ _ ↦ by positivity
      exact le_antisymm (hle.trans_eq h0) (by positivity)
    rw [pow_zero, one_mul, div_eq_zero_iff] at hterm0
    rcases hterm0 with hnum | hden
    · have huv : u.toSobolev 0 = v.toSobolev 0 := sub_eq_zero.mp (norm_eq_zero.mp hnum)
      exact ext_toL2 (by simpa only [toL2_toSobolev] using congrArg LocalVecSobolevSpace.toL2 huv)
    · linarith [norm_nonneg (u.toSobolev 0 - v.toSobolev 0)]

/-- Distance equals `localVecSmoothDist u v`. -/
theorem dist_eq_localVecSmoothDist (u v : LocalVecSmoothSobolev K n χ hχ) :
    dist u v = localVecSmoothDist u v := by
  rfl

/-- Translation invariance of `dist` on `LocalVecSmoothSobolev K n χ hχ`. -/
theorem dist_eq_dist_sub_zero (u v : LocalVecSmoothSobolev K n χ hχ) :
    dist u v = dist (u - v) 0 := by
  simp only [dist_eq_localVecSmoothDist, localVecSmoothDist_def, map_sub, map_zero, sub_zero]

private lemma term_le_dist (u v : LocalVecSmoothSobolev K n χ hχ) (ℓ : ℕ) :
    (2 : ℝ)⁻¹ ^ ℓ * (‖u.toSobolev ℓ - v.toSobolev ℓ‖ /
      (1 + ‖u.toSobolev ℓ - v.toSobolev ℓ‖)) ≤ dist u v :=
  (summable_smoothDist_terms u v).le_tsum ℓ fun _ _ ↦ by positivity

/-- Bound on `dist w 0` from a tail cutoff `L` and a single Sobolev norm `‖w.toSobolev L‖`. -/
theorem dist_lt_of_norm_toSobolev_lt {w : LocalVecSmoothSobolev K n χ hχ} {ε : ℝ}
    (hε : 0 < ε) (L : ℕ) (hL : (2 : ℝ)⁻¹ ^ L * 2 < ε / 2)
    (hw : ‖w.toSobolev L‖ < ε / 4) : dist w 0 < ε := by
  rw [dist_eq_localVecSmoothDist, localVecSmoothDist_def]
  have hts : Summable fun ℓ : ℕ ↦ (2 : ℝ)⁻¹ ^ ℓ *
      (‖w.toSobolev ℓ - 0‖ / (1 + ‖w.toSobolev ℓ - 0‖)) := by
    simpa only [map_zero] using summable_smoothDist_terms w 0
  have hsplit := hts.sum_add_tsum_nat_add (k := L + 1)
  have htsum2 : ∑' ℓ : ℕ, (2 : ℝ)⁻¹ ^ ℓ = 2 := by
    simpa only [one_div] using tsum_geometric_two
  have hhead : ∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ *
      (‖w.toSobolev ℓ - 0‖ / (1 + ‖w.toSobolev ℓ - 0‖)) < ε / 2 := by
    have hterm_le (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range (L + 1)) :
        (2 : ℝ)⁻¹ ^ ℓ * (‖w.toSobolev ℓ - 0‖ / (1 + ‖w.toSobolev ℓ - 0‖)) ≤
          (2 : ℝ)⁻¹ ^ ℓ * ‖w.toSobolev L‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sub_zero]
      have hx : 0 ≤ ‖w.toSobolev ℓ‖ := norm_nonneg _
      have hdiv : ‖w.toSobolev ℓ‖ / (1 + ‖w.toSobolev ℓ‖) ≤ ‖w.toSobolev ℓ‖ :=
        div_le_self hx (by linarith)
      exact hdiv.trans (norm_toSobolev_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) w)
    have hsum_le : ∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ *
        (‖w.toSobolev ℓ - 0‖ / (1 + ‖w.toSobolev ℓ - 0‖)) ≤
        (∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ) * ‖w.toSobolev L‖ := by
      simpa only [Finset.sum_mul] using Finset.sum_le_sum hterm_le
    have hgeom : ∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ ≤ 2 := by
      have hpart := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).sum_le_tsum (Finset.range (L + 1)) fun _ _ ↦ by positivity
      rwa [htsum2] at hpart
    calc ∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ *
          (‖w.toSobolev ℓ - 0‖ / (1 + ‖w.toSobolev ℓ - 0‖))
      _ ≤ (∑ ℓ ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ ℓ) * ‖w.toSobolev L‖ := hsum_le
      _ ≤ 2 * ‖w.toSobolev L‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
      _ < 2 * (ε / 4) := by linarith
      _ = ε / 2 := by ring
  have htail : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + (L + 1)) *
      (‖w.toSobolev (i + (L + 1)) - 0‖ / (1 + ‖w.toSobolev (i + (L + 1)) - 0‖)) < ε / 2 := by
    have hsum_tail : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + (L + 1)) *
        (‖w.toSobolev (i + (L + 1)) - 0‖ / (1 + ‖w.toSobolev (i + (L + 1)) - 0‖)) :=
      (summable_nat_add_iff (L + 1)).mpr hts
    have hsum_geom : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i :=
      summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hsum_bd : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (L + 1) * (2 : ℝ)⁻¹ ^ i :=
      hsum_geom.mul_left _
    have hle := hsum_tail.tsum_le_tsum (fun i ↦ by
      rw [pow_add, mul_comm ((2 : ℝ)⁻¹ ^ i)]
      have hx : 0 ≤ ‖w.toSobolev (i + (L + 1)) - 0‖ := norm_nonneg _
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith)))
      hsum_bd
    rw [hsum_geom.tsum_mul_left ((2 : ℝ)⁻¹ ^ (L + 1)), htsum2, pow_succ] at hle
    linarith
  simp only [map_zero]
  rw [← hsplit]
  exact (add_lt_add hhead htail).trans_eq (add_halves ε)

/-- Characterization of filter convergence in `LocalVecSmoothSobolev`: convergence holds in the
Fréchet metric iff it holds in every $\mathcal{H}_\ell(K^n)$. -/
theorem tendsto_iff_forall_tendsto_toSobolev {α : Type*} {F : Filter α}
    {f : α → LocalVecSmoothSobolev K n χ hχ} {u : LocalVecSmoothSobolev K n χ hχ} :
    Tendsto f F (𝓝 u) ↔
      ∀ ℓ : ℕ, Tendsto (fun a ↦ (f a).toSobolev ℓ) F (𝓝 (u.toSobolev ℓ)) := by
  constructor
  · intro hf ℓ
    rw [Metric.tendsto_nhds] at hf ⊢
    intro ε hε
    let δ : ℝ := (2 : ℝ)⁻¹ ^ ℓ * (ε / (1 + ε))
    have hδ : 0 < δ := by positivity
    filter_upwards [hf δ hδ] with a ha
    have hle := (term_le_dist (f a) u ℓ).trans_lt ha
    rw [← dist_eq_norm] at hle
    have hlt_frac : dist ((f a).toSobolev ℓ) (u.toSobolev ℓ) /
        (1 + dist ((f a).toSobolev ℓ) (u.toSobolev ℓ)) < ε / (1 + ε) :=
      lt_of_mul_lt_mul_left hle (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_frac
    nlinarith
  · intro hℓ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) zero_lt_two)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have hL' : (2 : ℝ)⁻¹ ^ L * 2 < ε / 2 := (lt_div_iff₀ zero_lt_two).mp hL
    filter_upwards [(Metric.tendsto_nhds.mp (hℓ L)) (ε / 4) (by positivity)] with a ha
    rw [dist_eq_dist_sub_zero]
    exact dist_lt_of_norm_toSobolev_lt hε L hL' (by simpa [dist_eq_norm] using ha)

/-- Continuity of the canonical projection `toSobolev ℓ`. -/
@[fun_prop]
theorem continuous_toSobolev (ℓ : ℕ) :
    Continuous (toSobolev (K := K) (n := n) (χ := χ) (hχ := hχ) ℓ) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (tendsto_iff_forall_tendsto_toSobolev.mp tendsto_id) ℓ

/-- Continuous $\mathbb{C}$-linear projection
$\mathcal{H}_\infty(K^n) \to \mathcal{H}_\ell(K^n)$. -/
noncomputable def toSobolevCLM (ℓ : ℕ) :
    LocalVecSmoothSobolev K n χ hχ →L[ℂ] LocalVecSobolevSpace K n χ hχ ℓ :=
  ContinuousLinearMap.mk (toSobolev ℓ) (continuous_toSobolev ℓ)

/-- Evaluation formula for `toSobolevCLM`. -/
@[simp, grind =]
theorem toSobolevCLM_apply (ℓ : ℕ) (u : LocalVecSmoothSobolev K n χ hχ) :
    toSobolevCLM ℓ u = u.toSobolev ℓ := by
  rfl

/-- Continuous addition on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instContinuousAdd : ContinuousAdd (LocalVecSmoothSobolev K n χ hχ) where
  continuous_add := by
    rw [continuous_iff_continuousAt]; rintro ⟨u, v⟩
    change Tendsto _ (𝓝 (u, v)) (𝓝 (u + v))
    rw [tendsto_iff_forall_tendsto_toSobolev]; intro ℓ
    simpa only [map_add, Function.comp_apply] using
      ((continuous_toSobolev ℓ).continuousAt.comp continuousAt_fst).tendsto.add
        ((continuous_toSobolev ℓ).continuousAt.comp continuousAt_snd).tendsto

/-- Continuous negation on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instContinuousNeg : ContinuousNeg (LocalVecSmoothSobolev K n χ hχ) where
  continuous_neg := by
    rw [continuous_iff_continuousAt]; intro u
    change Tendsto _ (𝓝 u) (𝓝 (-u))
    rw [tendsto_iff_forall_tendsto_toSobolev]; intro ℓ
    simpa only [map_neg] using (continuous_toSobolev ℓ).continuousAt.tendsto.neg

/-- Continuous scalar multiplication on `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instContinuousSMul :
    ContinuousSMul ℂ (LocalVecSmoothSobolev K n χ hχ) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]; rintro ⟨c, u⟩
    change Tendsto _ (𝓝 (c, u)) (𝓝 (c • u))
    rw [tendsto_iff_forall_tendsto_toSobolev]; intro ℓ
    simpa only [map_smul, Function.comp_apply] using continuousAt_fst.tendsto.smul
      ((continuous_toSobolev ℓ).continuousAt.comp continuousAt_snd).tendsto

/-- Completeness of the Fréchet space `LocalVecSmoothSobolev K n χ hχ`. -/
noncomputable instance instCompleteSpace : CompleteSpace (LocalVecSmoothSobolev K n χ hχ) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcau (ℓ : ℕ) : CauchySeq fun k ↦ (u k).toSobolev ℓ := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    let δ : ℝ := (2 : ℝ)⁻¹ ^ ℓ * (ε / (1 + ε))
    obtain ⟨N, hN⟩ := hu δ (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hle := (term_le_dist (u m) (u k) ℓ).trans_lt (hN m hm k hk)
    rw [← dist_eq_norm] at hle
    have hlt_frac : dist ((u m).toSobolev ℓ) ((u k).toSobolev ℓ) /
        (1 + dist ((u m).toSobolev ℓ) ((u k).toSobolev ℓ)) < ε / (1 + ε) :=
      lt_of_mul_lt_mul_left hle (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_frac
    nlinarith
  choose v hv using fun ℓ : ℕ ↦ cauchySeq_tendsto_of_complete (hcau ℓ)
  have hv_toL2 (ℓ : ℕ) : (v ℓ).toL2 = (v 0).toL2 := by
    have ht1 : Tendsto (fun k ↦ (u k).toL2) atTop (𝓝 (v ℓ).toL2) := by
      have hc : Continuous (fun w : LocalVecSobolevSpace K n χ hχ ℓ ↦ w.toL2) := by
        have hcomp : Continuous (fun w : LocalVecSobolevSpace K n χ hχ ℓ ↦
            LocalVecSobolevSpace.zeroEquivL2
              (LocalVecSobolevSpace.cast (Nat.zero_le ℓ) w)) :=
          LocalVecSobolevSpace.zeroEquivL2.continuous.comp
            (LocalVecSobolevSpace.cast (Nat.zero_le ℓ)).continuous
        simpa only [LocalVecSobolevSpace.zeroEquivL2_apply,
          LocalVecSobolevSpace.toL2_cast] using hcomp
      simpa only [Function.comp_def, toL2_toSobolev] using hc.continuousAt.tendsto.comp (hv ℓ)
    have ht0 : Tendsto (fun k ↦ (u k).toL2) atTop (𝓝 (v 0).toL2) := by
      simpa only [Function.comp_def, LocalVecSobolevSpace.zeroEquivL2_apply,
        toL2_toSobolev] using
        LocalVecSobolevSpace.zeroEquivL2.continuous.continuousAt.tendsto.comp (hv 0)
    exact tendsto_nhds_unique ht1 ht0
  have hv0_mem : (v 0).toL2 ∈ localVecSmoothSobolevSubmodule K n χ hχ := by
    rw [mem_localVecSmoothSobolevSubmodule_iff]
    intro ℓ
    rw [← hv_toL2 ℓ, mem_localVecSobolevSubmodule_iff]
    exact (v ℓ).mem_sobolev
  refine ⟨ofMem (v 0).toL2 hv0_mem, tendsto_iff_forall_tendsto_toSobolev.mpr fun ℓ ↦ ?_⟩
  have hveq : (ofMem (v 0).toL2 hv0_mem).toSobolev ℓ = v ℓ :=
    LocalVecSobolevSpace.ext_toL2 (by simp [hv_toL2 ℓ])
  rw [hveq]; exact hv ℓ

end MetricSpaceInstance

end LocalVecSmoothSobolev

end SmoothSobolev

/-! ### Schwartz--Bruhat Density in $\mathcal{H}_\ell(K^n)$ and $\mathcal{H}_\infty(K^n)$ -/

section SchwartzDensity

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma localSchwartz_mem_localVecSobolevSubmodule {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) (ℓ : ℕ) :
    localSchwartzToLp K n ⟨φ, hφ⟩ ∈ localVecSobolevSubmodule K n χ hχ ℓ := by
  rw [mem_localVecSobolevSubmodule_iff]
  have hf_sch : localVecFourier K n χ φ ∈ localSchwartz (Fin n → K) :=
    localVecFourier_mem_localSchwartz hχ hφ
  have hf_supp := hf_sch.2
  have hf_cont := hf_sch.1.continuous
  have hmem_w : MemLp (localVecFourier K n χ φ) 2 (localVecSobolevMeasure K n ℓ) := by
    rw [memLp_two_iff_integrable_sq_norm
      (hf_cont.aestronglyMeasurable.mono_ac
        (localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ))]
    have hprod : Continuous (fun ξ : Fin n → K ↦
        (localVecBracket K ξ ^ ℓ) * ‖localVecFourier K n χ φ ξ‖ ^ 2) :=
      ((continuous_localVecBracket K n).pow ℓ).mul (hf_cont.norm.pow 2)
    have hsupp : HasCompactSupport (fun ξ : Fin n → K ↦
        (localVecBracket K ξ ^ ℓ) * ‖localVecFourier K n χ φ ξ‖ ^ 2) :=
      (hf_supp.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)).mul_left
    rw [localVecSobolevMeasure_def,
      integrable_withDensity_iff_integrable_smul (measurable_localVecBracketWeight n ℓ)]
    simp_rw [NNReal.smul_def, smul_eq_mul, coe_localVecBracketWeight]
    exact hprod.integrable_of_hasCompactSupport hsupp
  have hae : (localVecFourierLp K n χ hχ (localSchwartzToLp K n ⟨φ, hφ⟩) :
      (Fin n → K) → ℂ) =ᵐ[localVecSobolevMeasure K n ℓ] localVecFourier K n χ φ := by
    refine localVecSobolevMeasure_absolutelyContinuous_localVecHaar n ℓ ?_
    rw [localSchwartzToLp_apply, localVecFourierLp_of_mem_localSchwartz hχ hφ]
    exact (localSchwartz_memLp (localVecHaar K n) hf_sch).coeFn_toLp
  exact hmem_w.ae_eq hae.symm

variable (K) in
/-- Canonical linear embedding $\mathcal{D}(K^n) \to \mathcal{H}_\ell(K^n)$. -/
noncomputable def LocalVecSobolevSpace.ofLocalSchwartz (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) :
    localSchwartz (Fin n → K) →ₗ[ℂ] LocalVecSobolevSpace K n χ hχ ℓ where
  toFun φ := LocalVecSobolevSpace.ofMem (localSchwartzToLp K n φ)
    (localSchwartz_mem_localVecSobolevSubmodule hχ φ.property ℓ)
  map_add' _ _ := LocalVecSobolevSpace.ext_toL2
    (by simp only [LocalVecSobolevSpace.toL2_add, LocalVecSobolevSpace.toL2_ofMem, map_add])
  map_smul' _ _ := LocalVecSobolevSpace.ext_toL2
    (by simp only [RingHom.id_apply, LocalVecSobolevSpace.toL2_smul,
      LocalVecSobolevSpace.toL2_ofMem, map_smul])

/-- `toL2` recovers `localSchwartzToLp` on `LocalVecSobolevSpace.ofLocalSchwartz`. -/
@[simp, grind =]
theorem LocalVecSobolevSpace.toL2_ofLocalSchwartz {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (φ : localSchwartz (Fin n → K)) :
    (LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ φ).toL2 = localSchwartzToLp K n φ :=
  LocalVecSobolevSpace.toL2_ofMem _ _

variable (K) in
/-- Canonical linear embedding $\mathcal{D}(K^n) \to \mathcal{H}_\infty(K^n)$. -/
noncomputable def LocalVecSmoothSobolev.ofLocalSchwartz (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    localSchwartz (Fin n → K) →ₗ[ℂ] LocalVecSmoothSobolev K n χ hχ where
  toFun φ := LocalVecSmoothSobolev.ofMem (localSchwartzToLp K n φ)
    ((mem_localVecSmoothSobolevSubmodule_iff hχ).mpr fun ℓ ↦
      localSchwartz_mem_localVecSobolevSubmodule hχ φ.property ℓ)
  map_add' _ _ := LocalVecSmoothSobolev.ext_toL2
    (by simp only [toL2_add, toL2_ofMem, map_add])
  map_smul' _ _ := LocalVecSmoothSobolev.ext_toL2
    (by simp only [RingHom.id_apply, toL2_smul, toL2_ofMem, map_smul])

/-- `toL2` recovers `localSchwartzToLp` on `LocalVecSmoothSobolev.ofLocalSchwartz`. -/
@[simp, grind =]
theorem LocalVecSmoothSobolev.toL2_ofLocalSchwartz {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (φ : localSchwartz (Fin n → K)) :
    (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ φ).toL2 = localSchwartzToLp K n φ := by
  rfl

/-- `toSobolev ℓ` on `LocalVecSmoothSobolev.ofLocalSchwartz` equals
`LocalVecSobolevSpace.ofLocalSchwartz`. -/
@[simp, grind =]
theorem LocalVecSmoothSobolev.toSobolev_ofLocalSchwartz {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (φ : localSchwartz (Fin n → K)) (ℓ : ℕ) :
    (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ φ).toSobolev ℓ =
      LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ φ :=
  LocalVecSobolevSpace.ext_toL2 (by simp)

private lemma exists_localSchwartz_norm_sub_lt {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (u : LocalVecSobolevSpace K n χ hχ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : localSchwartz (Fin n → K),
      ‖LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ φ - u‖ < ε := by
  classical
  let μ := localVecHaar K n
  let g : Lp ℂ 2 μ := localVecFourierLp K n χ hχ u.toL2
  have hL1 : Integrable (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) μ :=
    (mem_localVecSobolevSubmodule_iff_integrable hχ).mp
      ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev)
  have hB_meas (R : ℕ) : MeasurableSet (localLatticeBox K n (-(R : ℤ)) : Set (Fin n → K)) :=
    (isOpen_localLatticeBox n _).measurableSet
  have h_nonneg (ξ : Fin n → K) : 0 ≤ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 :=
    mul_nonneg (pow_nonneg (localVecBracket_pos ξ).le _) (sq_nonneg _)
  have h_tend : Tendsto (fun R : ℕ ↦ ∫ ξ,
      (localLatticeBox K n (-(R : ℤ)) : Set (Fin n → K)).indicator
        (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ ∂μ)
      atTop (𝓝 (∫ ξ, (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun R ↦ ?_) hL1 (fun R ↦ ?_) ?_
    · exact hL1.1.indicator (hB_meas R)
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ h_nonneg y) _)]
      by_cases hξ : ξ ∈ (localLatticeBox K n (-(R : ℤ)) : Set (Fin n → K))
      · rw [Set.indicator_of_mem hξ]
      · rw [Set.indicator_of_notMem hξ]; exact h_nonneg ξ
    · filter_upwards with ξ
      obtain ⟨m, hm⟩ := exists_mem_localLatticeBox ξ
      have h_ev : ∀ᶠ R : ℕ in atTop,
          (localLatticeBox K n (-(R : ℤ)) : Set (Fin n → K)).indicator
            (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ =
          (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 := by
        filter_upwards [eventually_ge_atTop (-m).toNat] with R hR
        exact Set.indicator_of_mem (localLatticeBox_antitone n (by omega) hm) _
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  obtain ⟨R, hR⟩ := ((Metric.tendsto_nhds.mp h_tend) (ε ^ 2 / 4) (by positivity)).exists
  let U : Set (Fin n → K) := localLatticeBox K n (-(R : ℤ))
  have hUo : IsOpen U := isOpen_localLatticeBox n (-(R : ℤ))
  have hUc : IsCompact U := isCompact_localLatticeBox n (-(R : ℤ))
  have hUm : MeasurableSet U := hUo.measurableSet
  let qR : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (R * ℓ)
  have hqR_pos : 0 < qR := pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  let g_R : Lp ℂ 2 μ := ((Lp.memLp g).indicator hUm.nullMeasurableSet).toLp (U.indicator g)
  have hg_R_ae : (g_R : (Fin n → K) → ℂ) =ᵐ[μ] U.indicator g :=
    ((Lp.memLp g).indicator hUm.nullMeasurableSet).coeFn_toLp
  obtain ⟨⟨ψ, hψ⟩, hdist⟩ := Metric.denseRange_iff.mp
    (denseRange_localSchwartzToLp (n := n) hχ) g_R (ε / (2 * Real.sqrt qR))
    (div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr hqR_pos)))
  have hψ_tilde : U.indicator ψ ∈ localSchwartz (Fin n → K) := by
    have hind := localSchwartz_indicator_isCompact_isOpen hUc hUo (1 : ℂ)
    have heq : U.indicator ψ = (U.indicator fun _ ↦ (1 : ℂ)) * ψ := by
      ext ξ; by_cases hξ : ξ ∈ U <;> simp [hξ]
    rw [heq, mem_localSchwartz_iff]; exact ⟨hind.1.mul hψ.1, hψ.2.mul_left⟩
  let φ : (Fin n → K) → ℂ := localVecFourierInv K n χ (U.indicator ψ)
  have hφ : φ ∈ localSchwartz (Fin n → K) := localVecFourierInv_mem_localSchwartz hχ hψ_tilde
  refine ⟨⟨φ, hφ⟩, ?_⟩
  let w : LocalVecSobolevSpace K n χ hχ ℓ :=
    LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ ⟨φ, hφ⟩ - u
  have hw_sq : ‖w‖ ^ 2 = ∫ ξ, (localVecBracket K ξ ^ ℓ) *
      ‖(localVecFourierLp K n χ hχ w.toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2 ∂μ :=
    localVecSobolevSpace_norm_sq_eq_integral w
  have hfour_φ : (localVecFourierLp K n χ hχ (localSchwartzToLp K n ⟨φ, hφ⟩) :
      (Fin n → K) → ℂ) =ᵐ[μ] U.indicator ψ := by
    rw [localSchwartzToLp_apply, localVecFourierLp_of_mem_localSchwartz hχ hφ]
    filter_upwards
      [(localSchwartz_memLp μ (localVecFourier_mem_localSchwartz hχ hφ)).coeFn_toLp] with ξ hξ
    rw [hξ, localVecFourier_localVecFourierInv hχ hψ_tilde]
  have hfour_w : (localVecFourierLp K n χ hχ w.toL2 : (Fin n → K) → ℂ) =ᵐ[μ]
      fun ξ ↦ U.indicator ψ ξ - g ξ := by
    have hsub : w.toL2 = localSchwartzToLp K n ⟨φ, hφ⟩ - u.toL2 := by simp [w]
    rw [hsub, map_sub]
    filter_upwards
      [Lp.coeFn_sub (localVecFourierLp K n χ hχ (localSchwartzToLp K n ⟨φ, hφ⟩)) g,
        hfour_φ] with ξ hξs hξφ
    rw [hξs, Pi.sub_apply, hξφ]
  have hsplit_fn (ξ : Fin n → K) :
      (localVecBracket K ξ ^ ℓ) * ‖U.indicator ψ ξ - g ξ‖ ^ 2 =
        U.indicator (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖ψ ξ - g ξ‖ ^ 2) ξ +
        (Uᶜ : Set (Fin n → K)).indicator
          (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ := by
    by_cases hξ : ξ ∈ U
    · simp [hξ]
    · simp [hξ]
  have hU_brack : ∀ ξ ∈ U, localVecBracket K ξ ^ ℓ ≤ qR := fun ξ hξ ↦ by
    have hnorm := mem_localLatticeBox_iff_localVecNorm_le.mp hξ
    rw [neg_neg, zpow_natCast] at hnorm
    have hbr : localVecBracket K ξ ≤ (Nat.card 𝓀[K] : ℝ) ^ R := by
      rw [localVecBracket_def, max_le_iff]
      refine ⟨one_le_pow₀ (by exact_mod_cast Nat.card_pos), by exact_mod_cast hnorm⟩
    calc localVecBracket K ξ ^ ℓ ≤ ((Nat.card 𝓀[K] : ℝ) ^ R) ^ ℓ :=
          pow_le_pow_left₀ (localVecBracket_pos ξ).le hbr ℓ
      _ = qR := by dsimp only [qR]; rw [← pow_mul]
  have hcoe_ψ : (localSchwartzToLp K n ⟨ψ, hψ⟩ : (Fin n → K) → ℂ) =ᵐ[μ] ψ := by
    rw [localSchwartzToLp_apply]
    exact (localSchwartz_memLp μ hψ).coeFn_toLp
  have hpart1_int : Integrable
      (U.indicator fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖ψ ξ - g ξ‖ ^ 2) μ := by
    have hintψg : Integrable (fun ξ ↦ ‖ψ ξ - g ξ‖ ^ 2) μ := by
      have hae : (fun ξ ↦ ‖((localSchwartzToLp K n ⟨ψ, hψ⟩ - g : Lp ℂ 2 μ) :
          (Fin n → K) → ℂ) ξ‖ ^ 2) =ᵐ[μ] fun ξ ↦ ‖ψ ξ - g ξ‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (localSchwartzToLp K n ⟨ψ, hψ⟩) g, hcoe_ψ] with ξ h1 h2
        rw [h1, Pi.sub_apply, h2]
      exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp (localSchwartzToLp K n ⟨ψ, hψ⟩ - g)) |>.congr hae
    refine (hintψg.const_mul qR).mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact (((continuous_localVecBracket K n).pow ℓ).aestronglyMeasurable.mul
        (((localSchwartz_memLp μ hψ).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable g)).norm.pow 2)).indicator hUm
    · have h_nn : ∀ y ∈ U, 0 ≤ (localVecBracket K y ^ ℓ) * ‖ψ y - g y‖ ^ 2 :=
        fun y _ ↦ mul_nonneg (pow_nonneg (localVecBracket_pos y).le _) (sq_nonneg _)
      rw [Real.norm_of_nonneg (Set.indicator_nonneg h_nn _)]
      by_cases hξ : ξ ∈ U
      · rw [Set.indicator_of_mem hξ]
        exact mul_le_mul_of_nonneg_right (hU_brack ξ hξ) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hξ]
        exact mul_nonneg hqR_pos.le (sq_nonneg _)
  have hpart2_int : Integrable
      ((Uᶜ : Set (Fin n → K)).indicator fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) μ :=
    hL1.indicator hUm.compl
  have hpart1_le : ∫ ξ, U.indicator (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖ψ ξ - g ξ‖ ^ 2) ξ ∂μ ≤
      qR * ‖localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R‖ ^ 2 := by
    have hbound :
        ∫ ξ, U.indicator (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖ψ ξ - g ξ‖ ^ 2) ξ ∂μ ≤
        ∫ ξ, qR * ‖(localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R : Lp ℂ 2 μ) ξ‖ ^ 2 ∂μ := by
      refine integral_mono_ae hpart1_int ?_ ?_
      · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp _)).const_mul qR
      · filter_upwards [Lp.coeFn_sub (localSchwartzToLp K n ⟨ψ, hψ⟩) g_R,
          hcoe_ψ, hg_R_ae] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        by_cases hξ : ξ ∈ U
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
          exact mul_le_mul_of_nonneg_right (hU_brack ξ hξ) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hξ]
          exact mul_nonneg hqR_pos.le (sq_nonneg _)
    rw [integral_const_mul] at hbound
    refine hbound.trans_eq ?_
    congr 1
    have hae : (fun ξ ↦ inner ℂ ((localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R : Lp ℂ 2 μ) ξ)
        ((localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R : Lp ℂ 2 μ) ξ)) =
        fun ξ ↦ ((‖(localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R : Lp ℂ 2 μ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ; rw [RCLike.inner_apply', Complex.conj_mul']; simp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R),
      L2.inner_def, hae, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hpart1_strict : qR * ‖localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R‖ ^ 2 < ε ^ 2 / 4 := by
    have hnorm_lt : ‖localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R‖ < ε / (2 * Real.sqrt qR) := by
      rw [← dist_eq_norm, dist_comm]; exact hdist
    have hsq : ‖localSchwartzToLp K n ⟨ψ, hψ⟩ - g_R‖ ^ 2 < (ε / (2 * Real.sqrt qR)) ^ 2 :=
      pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
    have heq_rhs : qR * (ε / (2 * Real.sqrt qR)) ^ 2 = ε ^ 2 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hqR_pos.le]
      field_simp [hqR_pos.ne']
      norm_num
    exact (mul_lt_mul_of_pos_left hsq hqR_pos).trans_eq heq_rhs
  have hpart2_strict :
      ∫ ξ, (Uᶜ : Set (Fin n → K)).indicator
          (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ ∂μ <
        ε ^ 2 / 4 := by
    have hdiff :
        ∫ ξ, (Uᶜ : Set (Fin n → K)).indicator
            (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ ∂μ =
          ∫ ξ, (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 ∂μ -
          ∫ ξ, U.indicator (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ ∂μ := by
      rw [eq_sub_iff_add_eq, ← integral_add hpart2_int (hL1.indicator hUm)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ U <;> simp [hξ]
    rw [Real.dist_eq, abs_sub_comm, ← hdiff] at hR
    have hge0 : 0 ≤ ∫ ξ, (Uᶜ : Set (Fin n → K)).indicator
        (fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2) ξ ∂μ :=
      integral_nonneg fun ξ ↦ Set.indicator_nonneg (fun y _ ↦ h_nonneg y) _
    rwa [abs_of_nonneg hge0] at hR
  have hw_strict : ‖w‖ ^ 2 < ε ^ 2 := by
    have hint_eq : ∫ ξ, (localVecBracket K ξ ^ ℓ) *
        ‖(localVecFourierLp K n χ hχ w.toL2 : (Fin n → K) → ℂ) ξ‖ ^ 2 ∂μ =
        ∫ ξ, (localVecBracket K ξ ^ ℓ) * ‖U.indicator ψ ξ - g ξ‖ ^ 2 ∂μ :=
      integral_congr_ae (hfour_w.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [hw_sq, hint_eq]
    simp_rw [hsplit_fn]
    rw [integral_add hpart1_int hpart2_int]
    linarith [hpart1_le, hpart1_strict, hpart2_strict, sq_pos_of_pos hε]
  nlinarith [norm_nonneg w]

variable (K) in
/-- Density of $\mathcal{D}(K^n)$ inside each Zúñiga-Galindo Hilbert--Sobolev space
$\mathcal{H}_\ell(K^n)$. -/
theorem denseRange_ofLocalSchwartz (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) :
    DenseRange (LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨φ, hφ⟩ := exists_localSchwartz_norm_sub_lt hχ u hε
  exact ⟨φ, by simpa [dist_eq_norm, norm_sub_rev] using hφ⟩

variable (K) in
/-- Density of $\mathcal{D}(K^n)$ inside the smooth Sobolev Fréchet space
$\mathcal{H}_\infty(K^n)$. -/
theorem denseRange_smoothOfLocalSchwartz (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    DenseRange (LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) zero_lt_two)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hL' : (2 : ℝ)⁻¹ ^ L * 2 < ε / 2 := (lt_div_iff₀ zero_lt_two).mp hL
  obtain ⟨φ, hφ⟩ :=
    exists_localSchwartz_norm_sub_lt hχ (u.toSobolev L) (by positivity : 0 < ε / 4)
  refine ⟨φ, ?_⟩
  rw [dist_comm, LocalVecSmoothSobolev.dist_eq_dist_sub_zero]
  refine LocalVecSmoothSobolev.dist_lt_of_norm_toSobolev_lt hε L hL' ?_
  simpa [map_sub, LocalVecSmoothSobolev.toSobolev_ofLocalSchwartz] using hφ

end SchwartzDensity

end LocalFieldAnalysis
