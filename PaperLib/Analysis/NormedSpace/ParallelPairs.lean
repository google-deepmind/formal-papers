module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.NormedSpace.BirkhoffClique
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Parallel and Triangle Equality Attaining Pairs in Normed Spaces

This module develops triangle equality attaining (TEA) pairs, parallel pairs, and linear maps
preserving them in normed spaces over `𝕜 ∈ {ℝ, ℂ}`, together with the smooth-vector dimension
lemma (`NormedSpace.rank_le_one_of_forall_isParallelPair_of_smooth`) and characterizations on
`WithLp 1`, `lp`, `PiLp`, and discrete `C₀` spaces.

## Main declarations

* `NormedSpace.IsTEAPair`, `NormedSpace.IsParallelPair`: triangle-equality attaining and parallel
  pairs of vectors.
* `NormedSpace.PreservesTEAPairs`, `NormedSpace.PreservesParallelPairs`: maps preserving TEA and
  parallel pairs.
* `NormedSpace.isTEAPair_iff_exists_norm_le_one_apply_eq`: Hahn--Banach norming-functional
  characterization of TEA pairs.
* `NormedSpace.isParallelPair_iff_not_linearIndependent`: equivalence of parallelism and linear
  dependence in strictly convex spaces.
* `NormedSpace.rank_le_one_of_forall_isParallelPair_of_smooth`,
  `NormedSpace.rank_le_one_of_forall_isParallelPair`: rank-at-most-one criteria when all pairs
  are parallel.

## References

* Arpita Mal, *Linear maps in $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving
  parallel and TEA pairs*, arXiv:2606.03281 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace NormedSpace

/-! ### TEA and parallel pairs -/

section BasicPairs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Two vectors `x, y : E` form a **triangle equality attaining (TEA) pair** if
`‖x + y‖ = ‖x‖ + ‖y‖`. -/
def IsTEAPair (x y : E) : Prop :=
  ‖x + y‖ = ‖x‖ + ‖y‖

/-- Defining equation for `IsTEAPair`. -/
theorem isTEAPair_def {x y : E} : IsTEAPair x y ↔ ‖x + y‖ = ‖x‖ + ‖y‖ :=
  Iff.rfl

/-- TEA pair symmetry. -/
theorem IsTEAPair.symm {x y : E} (h : IsTEAPair x y) : IsTEAPair y x := by
  rwa [IsTEAPair, add_comm, add_comm ‖y‖]

/-- Symmetry equivalence for `IsTEAPair`. -/
theorem isTEAPair_comm {x y : E} : IsTEAPair x y ↔ IsTEAPair y x :=
  ⟨IsTEAPair.symm, IsTEAPair.symm⟩

/-- Zero on the left is always a TEA pair. -/
@[simp]
theorem isTEAPair_zero_left (y : E) : IsTEAPair (0 : E) y := by
  simp [IsTEAPair]

/-- Zero on the right is always a TEA pair. -/
@[simp]
theorem isTEAPair_zero_right (x : E) : IsTEAPair x (0 : E) := by
  simp [IsTEAPair]

/-- Every vector forms a TEA pair with itself in a real normed space. -/
@[simp]
theorem isTEAPair_self [NormedSpace ℝ E] (x : E) : IsTEAPair x x := by
  rw [IsTEAPair, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by positivity), two_mul]

/-- If `(x, -x)` is a TEA pair, then `‖x‖ = 0`. -/
theorem norm_eq_zero_of_isTEAPair_neg {x : E} (h : IsTEAPair x (-x)) : ‖x‖ = 0 := by
  have h1 : 0 = 2 * ‖x‖ := by simpa [IsTEAPair, two_mul] using h
  linarith

/-- Nonnegative real scaling preserves TEA pairs. -/
theorem IsTEAPair.smul_of_nonneg [NormedSpace ℝ E] {x y : E} (h : IsTEAPair x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IsTEAPair (a • x) (b • y) := by
  wlog hab : a ≤ b generalizing x y a b
  · exact (this h.symm hb ha (le_of_not_ge hab)).symm
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  have hpos : 0 < b := ha_pos.trans_le hab
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have htri : b * ‖x + y‖ ≤ ‖a • x + b • y‖ + (b - a) * ‖x‖ := by
    have h1 : b • (x + y) = (a • x + b • y) + (b - a) • x := by
      rw [smul_add, sub_smul]
      abel
    calc
      b * ‖x + y‖ = ‖b • (x + y)‖ := by rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ = ‖(a • x + b • y) + (b - a) • x‖ := by rw [h1]
      _ ≤ ‖a • x + b • y‖ + ‖(b - a) • x‖ := norm_add_le _ _
      _ = ‖a • x + b • y‖ + (b - a) * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hba]
  rw [isTEAPair_def] at h ⊢
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hpos.le]
  refine le_antisymm ?_ (by nlinarith)
  calc
    ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hpos.le]

/-- Positive real scaling preserves and reflects TEA pairs. -/
theorem isTEAPair_smul_iff_of_pos [NormedSpace ℝ E] {x y : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IsTEAPair (a • x) (b • y) ↔ IsTEAPair x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_of_nonneg ha.le hb.le⟩
  have h1 := h.smul_of_nonneg (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le)
  simpa [smul_smul, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne'] using h1

end BasicPairs

section ParallelDef

variable (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Two vectors `x, y : E` form a **parallel pair** over `𝕜` if `‖x + μ • y‖ = ‖x‖ + ‖y‖`
for some unit-norm scalar `μ : 𝕜`. -/
def IsParallelPair (x y : E) : Prop :=
  ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖

variable {𝕜}

/-- Defining characterization of `IsParallelPair`. -/
theorem isParallelPair_def {x y : E} :
    IsParallelPair 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖ :=
  Iff.rfl

/-- Every TEA pair is a parallel pair (`μ = 1`). -/
theorem IsTEAPair.isParallelPair {x y : E} (h : IsTEAPair x y) : IsParallelPair 𝕜 x y :=
  ⟨1, norm_one, by simpa [isTEAPair_def] using h⟩

/-- Symmetry of parallel pairs. -/
theorem IsParallelPair.symm {x y : E} (h : IsParallelPair 𝕜 x y) : IsParallelPair 𝕜 y x := by
  rcases h with ⟨μ, hμ, heq⟩
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
  refine ⟨μ⁻¹, by simp [hμ], ?_⟩
  have hmul := congrArg (fun r : ℝ ↦ ‖μ⁻¹‖ * r) heq
  have hlhs : ‖μ⁻¹‖ * ‖x + μ • y‖ = ‖y + μ⁻¹ • x‖ := by
    rw [← norm_smul, smul_add, smul_smul, inv_mul_cancel₀ hμ0, one_smul, add_comm]
  rw [hlhs, norm_inv, hμ, inv_one, one_mul, add_comm ‖x‖ ‖y‖] at hmul
  exact hmul

/-- Symmetry equivalence for `IsParallelPair`. -/
theorem isParallelPair_comm {x y : E} : IsParallelPair 𝕜 x y ↔ IsParallelPair 𝕜 y x :=
  ⟨IsParallelPair.symm, IsParallelPair.symm⟩

/-- Zero on the left is always a parallel pair. -/
@[simp]
theorem isParallelPair_zero_left (y : E) : IsParallelPair 𝕜 (0 : E) y :=
  (isTEAPair_zero_left y).isParallelPair

/-- Zero on the right is always a parallel pair. -/
@[simp]
theorem isParallelPair_zero_right (x : E) : IsParallelPair 𝕜 x (0 : E) :=
  (isTEAPair_zero_right x).isParallelPair

end ParallelDef

section RCLikePairs

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every vector is parallel to itself over `𝕜 ∈ {ℝ, ℂ}`. -/
@[simp]
theorem isParallelPair_self (x : E) : IsParallelPair 𝕜 x x := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact (isTEAPair_self x).isParallelPair

/-- Scaling the right vector preserves parallel pairs over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem IsParallelPair.smul_right {x y : E} (h : IsParallelPair 𝕜 x y) (c : 𝕜) :
    IsParallelPair 𝕜 x (c • y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases h with ⟨μ, hμ, heq⟩
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  let u : 𝕜 := (‖c‖ : 𝕜) / c
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self hcn]
  refine ⟨μ * u, by rw [norm_mul, hμ, hu, mul_one], ?_⟩
  have htea : IsTEAPair x (μ • y) := by
    rw [isTEAPair_def, norm_smul, hμ, one_mul]
    exact heq
  have hteas : IsTEAPair x (‖c‖ • (μ • y)) := by
    have := htea.smul_of_nonneg zero_le_one (norm_nonneg c)
    simpa [one_smul] using this
  have hvec : (μ * u) • (c • y) = ‖c‖ • (μ • y) := by
    have huc : (μ * u) * c = (‖c‖ : 𝕜) * μ := by
      dsimp [u]
      rw [mul_assoc, div_mul_cancel₀ _ hc, mul_comm]
    rw [smul_smul, huc, ← RCLike.real_smul_eq_coe_mul, smul_assoc]
  rw [hvec]
  simpa [isTEAPair_def, norm_smul, hμ] using hteas

/-- Scaling the left vector preserves parallel pairs over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem IsParallelPair.smul_left {x y : E} (h : IsParallelPair 𝕜 x y) (c : 𝕜) :
    IsParallelPair 𝕜 (c • x) y :=
  (h.symm.smul_right c).symm

/-- Scaling the right vector by a nonzero scalar preserves and reflects parallel pairs. -/
theorem isParallelPair_smul_right_iff {x y : E} {c : 𝕜} (hc : c ≠ 0) :
    IsParallelPair 𝕜 x (c • y) ↔ IsParallelPair 𝕜 x y :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_right c⁻¹,
    fun h ↦ h.smul_right c⟩

/-- Scaling the left vector by a nonzero scalar preserves and reflects parallel pairs. -/
theorem isParallelPair_smul_left_iff {x y : E} {c : 𝕜} (hc : c ≠ 0) :
    IsParallelPair 𝕜 (c • x) y ↔ IsParallelPair 𝕜 x y :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul_left c⁻¹,
    fun h ↦ h.smul_left c⟩

/-- Any two linearly dependent vectors form a parallel pair. -/
theorem isParallelPair_of_linearDependent {x y : E}
    (h : ¬ LinearIndependent 𝕜 ![x, y]) : IsParallelPair 𝕜 x y := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg0, i, hi⟩ := h
  have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg0
  rcases eq_or_ne (g 0) 0 with hg0z | hg0nz
  · have hg1nz : g 1 ≠ 0 := by
      fin_cases i
      · exact (hi hg0z).elim
      · exact hi
    have hy : y = (- (g 0 / g 1)) • x := by
      have h1 : g 1 • y = (-g 0) • x := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_right hsum
      have h2 := congrArg ((g 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hg1nz, one_smul, smul_smul, mul_neg, inv_mul_eq_div] at h2
      exact h2
    rw [hy]
    exact (isParallelPair_self x).smul_right _
  · have hx : x = (- (g 1 / g 0)) • y := by
      have h1 : g 0 • x = (-g 1) • y := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_left hsum
      have h2 := congrArg ((g 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hg0nz, one_smul, smul_smul, mul_neg, inv_mul_eq_div] at h2
      exact h2
    rw [hx]
    exact (isParallelPair_self y).smul_left _

/-- Parallelism is closed under joint convergence over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem isClosed_isParallelPair {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → E} {x y : E} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (hpar : ∀ᶠ n in l, IsParallelPair 𝕜 (u n) (v n)) :
    IsParallelPair 𝕜 x y := by
  have hbot : Filter.NeBot (l ⊓ 𝓟 {n | IsParallelPair 𝕜 (u n) (v n)}) :=
    Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
      rcases (hpar.and hs).exists with ⟨n, hn1, hn2⟩
      exact ⟨n, ⟨hn2, hn1⟩⟩
  let l' := l ⊓ 𝓟 {n | IsParallelPair 𝕜 (u n) (v n)}
  choose μ hμ_norm hμ_eq using fun n (hn : IsParallelPair 𝕜 (u n) (v n)) ↦ hn
  classical
  let φ : ι → 𝕜 := fun n ↦ if hn : IsParallelPair 𝕜 (u n) (v n) then μ n hn else 1
  have hφ_mem : ∀ᶠ n in l', φ n ∈ Metric.sphere (0 : 𝕜) 1 := by
    refine Filter.mem_inf_of_right ?_
    filter_upwards [Filter.mem_principal_self _] with n hn
    simp [φ, hn, hμ_norm]
  have hcpt : IsCompact (Metric.sphere (0 : 𝕜) 1) := isCompact_sphere (0 : 𝕜) 1
  obtain ⟨μ₀, hμ₀_mem, hμ₀_cl⟩ := hcpt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hφ_mem))
  refine ⟨μ₀, by simpa using hμ₀_mem, ?_⟩
  let l'' := Filter.comap φ (𝓝 μ₀) ⊓ l'
  have hl'' : l''.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hμ₀_cl.neBot
  have htend_u : Tendsto u l'' (𝓝 x) := (hu.mono_left inf_le_left).mono_left inf_le_right
  have htend_v : Tendsto v l'' (𝓝 y) := (hv.mono_left inf_le_left).mono_left inf_le_right
  have htend_φ : Tendsto φ l'' (𝓝 μ₀) := tendsto_comap.mono_left inf_le_left
  have htend_eq :
      Tendsto (fun n ↦ ‖u n + φ n • v n‖ - (‖u n‖ + ‖v n‖)) l''
        (𝓝 (‖x + μ₀ • y‖ - (‖x‖ + ‖y‖))) :=
    ((htend_u.add (htend_φ.smul htend_v)).norm).sub (htend_u.norm.add htend_v.norm)
  have hev_zero : ∀ᶠ n in l'', 0 = ‖u n + φ n • v n‖ - (‖u n‖ + ‖v n‖) := by
    refine Filter.mem_inf_of_right (Filter.mem_inf_of_right ?_)
    filter_upwards [Filter.mem_principal_self _] with n hn
    simp [φ, hn, hμ_eq n hn]
  exact sub_eq_zero.mp (tendsto_nhds_unique htend_eq (tendsto_const_nhds.congr' hev_zero))

end RCLikePairs

section Preservers

/-- A map `f : E → F` **preserves TEA pairs** if `IsTEAPair x y → IsTEAPair (f x) (f y)`. -/
def PreservesTEAPairs {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) : Prop :=
  ∀ x y : E, IsTEAPair x y → IsTEAPair (f x) (f y)

/-- Defining equivalence for `PreservesTEAPairs`. -/
theorem preservesTEAPairs_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : E → F} : PreservesTEAPairs f ↔ ∀ x y : E, IsTEAPair x y → IsTEAPair (f x) (f y) :=
  Iff.rfl

/-- A map `f : E → F` **preserves parallel pairs** over `𝕜` if
`IsParallelPair 𝕜 x y → IsParallelPair 𝕜 (f x) (f y)`. -/
def PreservesParallelPairs (𝕜 : Type*) {E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) : Prop :=
  ∀ x y : E, IsParallelPair 𝕜 x y → IsParallelPair 𝕜 (f x) (f y)

/-- Defining equivalence for `PreservesParallelPairs`. -/
theorem preservesParallelPairs_def (𝕜 : Type*) {E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} :
    PreservesParallelPairs 𝕜 f ↔ ∀ x y : E, IsParallelPair 𝕜 x y → IsParallelPair 𝕜 (f x) (f y) :=
  Iff.rfl

/-- Every `𝕜`-linear map preserving TEA pairs also preserves parallel pairs. -/
theorem PreservesTEAPairs.preservesParallelPairs {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) (hT : PreservesTEAPairs T) : PreservesParallelPairs 𝕜 T := by
  intro x y ⟨μ, hμ, heq⟩
  refine ⟨μ, hμ, ?_⟩
  have htea : IsTEAPair (T x) (T (μ • y)) := hT x (μ • y) (by simpa [isTEAPair_def, norm_smul, hμ]
    using heq)
  simpa [isTEAPair_def, map_smul, norm_smul, hμ] using htea

/-- Composition preserves `PreservesTEAPairs`. -/
theorem PreservesTEAPairs.comp {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {f : E → F} {g : F → G}
    (hg : PreservesTEAPairs g) (hf : PreservesTEAPairs f) : PreservesTEAPairs (g ∘ f) :=
  fun x y h ↦ hg _ _ (hf x y h)

/-- Composition preserves `PreservesParallelPairs`. -/
theorem PreservesParallelPairs.comp {𝕜 E F G : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E → F} {g : F → G}
    (hg : PreservesParallelPairs 𝕜 g) (hf : PreservesParallelPairs 𝕜 f) :
    PreservesParallelPairs 𝕜 (g ∘ f) :=
  fun x y h ↦ hg _ _ (hf x y h)

/-- Every linear map of rank at most `1` over `𝕜 ∈ {ℝ, ℂ}` preserves parallel pairs. -/
theorem preservesParallelPairs_of_rank_le_one {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hrank : T.rank ≤ 1) : PreservesParallelPairs 𝕜 T := by
  intro x y _
  apply isParallelPair_of_linearDependent
  intro hli
  let v : Fin 2 → LinearMap.range T := fun i ↦ ⟨![T x, T y] i, by fin_cases i <;> simp⟩
  have hcomp : LinearIndependent 𝕜 (Submodule.subtype (LinearMap.range T) ∘ v) := by
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  have hsub : LinearIndependent 𝕜 v := hcomp.of_comp (Submodule.subtype (LinearMap.range T))
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range T) := by
    simpa using hsub.cardinal_lift_le_rank
  have hlt : (1 : Cardinal) < (2 : Cardinal) := by norm_num
  exact not_le_of_gt (hlt.trans_le hle) hrank

end Preservers

section DualityAndStrictConvex

private lemma rclike_eq_ofReal_of_norm_le_of_sum {𝕜 : Type*} [RCLike 𝕜] {z₁ z₂ : 𝕜}
    {r₁ r₂ : ℝ} (h₁ : ‖z₁‖ ≤ r₁) (h₂ : ‖z₂‖ ≤ r₂)
    (hsum : z₁ + z₂ = ((r₁ + r₂ : ℝ) : 𝕜)) : z₁ = (r₁ : 𝕜) ∧ z₂ = (r₂ : 𝕜) := by
  have hre : RCLike.re z₁ + RCLike.re z₂ = r₁ + r₂ := by
    simpa [map_add] using congrArg RCLike.re hsum
  have hre₁ : RCLike.re z₁ ≤ r₁ := (RCLike.re_le_norm z₁).trans h₁
  have hre₂ : RCLike.re z₂ ≤ r₂ := (RCLike.re_le_norm z₂).trans h₂
  have hre₁_eq : RCLike.re z₁ = r₁ := by linarith
  have hre₂_eq : RCLike.re z₂ = r₂ := by linarith
  have him₁ : RCLike.im z₁ = 0 := by
    have hsq : ‖z₁‖ ^ 2 = r₁ ^ 2 + RCLike.im z₁ ^ 2 := by
      simpa [sq, hre₁_eq] using (RCLike.norm_sq_eq_def : ‖z₁‖ ^ 2 = _)
    have hnorm_sq : ‖z₁‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg z₁]
    have hsq0 : RCLike.im z₁ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have him₂ : RCLike.im z₂ = 0 := by
    have hsq : ‖z₂‖ ^ 2 = r₂ ^ 2 + RCLike.im z₂ ^ 2 := by
      simpa [sq, hre₂_eq] using (RCLike.norm_sq_eq_def : ‖z₂‖ ^ 2 = _)
    have hnorm_sq : ‖z₂‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg z₂]
    have hsq0 : RCLike.im z₂ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact ⟨RCLike.ext (by simp [hre₁_eq]) (by simp [him₁]),
    RCLike.ext (by simp [hre₂_eq]) (by simp [him₂])⟩

/-- Hahn--Banach norming-functional characterization of TEA pairs over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem isTEAPair_iff_exists_norm_le_one_apply_eq {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {x y : E} :
    IsTEAPair x y ↔ ∃ f : StrongDual 𝕜 E, ‖f‖ ≤ 1 ∧ f x = (‖x‖ : 𝕜) ∧ f y = (‖y‖ : 𝕜) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, hfx, hfy⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hxy⟩ := exists_dual_vector'' 𝕜 (x + y)
    rw [isTEAPair_def] at h
    have hsum : f x + f y = ((‖x‖ + ‖y‖ : ℝ) : 𝕜) := by
      rw [← map_add, hxy, h, RCLike.ofReal_add]
    have hfx_le : ‖f x‖ ≤ ‖x‖ := (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hf)
    have hfy_le : ‖f y‖ ≤ ‖y‖ := (f.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hf)
    obtain ⟨hfx, hfy⟩ := rclike_eq_ofReal_of_norm_le_of_sum hfx_le hfy_le hsum
    exact ⟨f, hf, hfx, hfy⟩
  · refine le_antisymm (norm_add_le x y) ?_
    calc
      ‖x‖ + ‖y‖ = ‖((‖x‖ + ‖y‖ : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      _ = ‖f (x + y)‖ := by rw [map_add, hfx, hfy, RCLike.ofReal_add]
      _ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm _
      _ ≤ 1 * ‖x + y‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ = ‖x + y‖ := one_mul _

/-- Hahn--Banach norming-functional characterization of parallel pairs over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem isParallelPair_iff_exists_norm_le_one_apply_eq {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {x y : E} :
    IsParallelPair 𝕜 x y ↔
      ∃ f : StrongDual 𝕜 E, ‖f‖ ≤ 1 ∧ f x = (‖x‖ : 𝕜) ∧ ‖f y‖ = ‖y‖ := by
  refine ⟨fun ⟨μ, hμ, heq⟩ ↦ ?_, fun ⟨f, hf, hfx, hfy⟩ ↦ ?_⟩
  · have htea : IsTEAPair x (μ • y) := by
      rw [isTEAPair_def, norm_smul, hμ, one_mul]
      exact heq
    obtain ⟨f, hf, hfx, hfy⟩ := (isTEAPair_iff_exists_norm_le_one_apply_eq (𝕜 := 𝕜)).mp htea
    refine ⟨f, hf, hfx, ?_⟩
    have hfy' : ‖f (μ • y)‖ = ‖μ • y‖ := by rw [hfy, RCLike.norm_ofReal, abs_norm]
    rwa [map_smul, norm_smul, norm_smul, hμ, one_mul, one_mul] at hfy'
  · rcases eq_or_ne (f y) 0 with hfy0 | hfy0
    · have hy0 : ‖y‖ = 0 := by rw [← hfy, hfy0, norm_zero]
      have h1 : ‖x + (1 : 𝕜) • y‖ = ‖x‖ + ‖y‖ := by
        refine le_antisymm (by simpa using norm_add_le x y) ?_
        calc
          ‖x‖ + ‖y‖ = ‖x‖ := by rw [hy0, add_zero]
          _ = ‖(x + y) - y‖ := by simp
          _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
          _ = ‖x + (1 : 𝕜) • y‖ := by simp [hy0]
      exact ⟨1, norm_one, h1⟩
    · let μ : 𝕜 := (‖y‖ : 𝕜) / f y
      have hynz : ‖y‖ ≠ 0 := by rwa [← hfy, norm_ne_zero_iff]
      have hμ : ‖μ‖ = 1 := by
        dsimp [μ]
        rw [norm_div, RCLike.norm_ofReal, abs_norm, hfy, div_self hynz]
      have htea : IsTEAPair x (μ • y) :=
        (isTEAPair_iff_exists_norm_le_one_apply_eq (𝕜 := 𝕜)).mpr ⟨f, hf, hfx, by
          rw [map_smul, smul_eq_mul, norm_smul, hμ, one_mul]
          simp [μ, div_mul_cancel₀ _ hfy0]⟩
      refine ⟨μ, hμ, ?_⟩
      simpa [isTEAPair_def, norm_smul, hμ] using htea

/-- In a strictly convex normed space over `𝕜 ∈ {ℝ, ℂ}`, two vectors form a parallel pair if and
only if they are linearly dependent over `𝕜`. -/
theorem isParallelPair_iff_not_linearIndependent {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [StrictConvexSpace ℝ E] {x y : E} :
    IsParallelPair 𝕜 x y ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  refine ⟨fun ⟨μ, hμ, heq⟩ hli ↦ ?_, isParallelPair_of_linearDependent⟩
  have hnorm : ‖x + μ • y‖ = ‖x‖ + ‖μ • y‖ := by simpa [norm_smul, hμ] using heq
  have hsr : SameRay ℝ x (μ • y) := sameRay_iff_norm_add.mpr hnorm
  rcases hsr with rfl | h0 | ⟨a, b, ha, hb, hzero⟩
  · exact hli.ne_zero 0 rfl
  · have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
    exact hli.ne_zero 1 ((smul_eq_zero.mp h0).resolve_left hμ0)
  · have hμ_zero : (a : 𝕜) • x + (-((b : 𝕜) * μ)) • y = 0 := by
      have h1 : (a : 𝕜) • x - ((b : 𝕜) * μ) • y = 0 := by
        simpa [← smul_smul, ← RCLike.real_smul_eq_coe_mul, sub_eq_zero] using hzero
      simpa [sub_eq_add_neg, neg_smul] using h1
    rw [Fintype.linearIndependent_iff] at hli
    have hcoeff := hli ![(a : 𝕜), -((b : 𝕜) * μ)] (by simpa [Fin.sum_univ_two] using hμ_zero)
    have ha0 : a = 0 := by simpa [RCLike.ofReal_eq_zero] using hcoeff 0
    exact ha.ne' ha0

/-- **Smooth-vector parallel dimension bound**: If `E` contains a smooth nonzero vector and
every pair of vectors in `E` is parallel, then `Module.rank 𝕜 E ≤ 1`. -/
theorem rank_le_one_of_forall_isParallelPair_of_smooth {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsmooth : ∃ x : E, x ≠ 0 ∧ (TauCeti.dualitySet 𝕜 x).Subsingleton)
    (hpar : ∀ y z : E, IsParallelPair 𝕜 y z) :
    Module.rank 𝕜 E ≤ 1 := by
  rcases hsmooth with ⟨x, hx0, hsub⟩
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  have hfx_norm : ‖f‖ = ‖x‖ := (TauCeti.mem_dualitySet_iff.mp hf).2
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfy : ∀ y : E, ‖f y‖ = ‖x‖ * ‖y‖ := by
    intro y
    obtain ⟨g, hg, hgx, hgy⟩ := isParallelPair_iff_exists_norm_le_one_apply_eq.mp (hpar x y)
    have hmem : (‖x‖ : 𝕜) • g ∈ TauCeti.dualitySet 𝕜 x := TauCeti.smul_mem_dualitySet hg hgx
    have heq : (‖x‖ : 𝕜) • g = f := hsub hmem hf
    rw [← heq, smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_norm, hgy]
  have hinj : Function.Injective (f : E →ₗ[𝕜] 𝕜) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have h0 : ‖x‖ * ‖y‖ = 0 := by
      have hfy0 : f y = 0 := LinearMap.mem_ker.mp hy
      rw [← hfy y, hfy0, norm_zero]
    exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnorm_pos.ne')
  have hle : Cardinal.lift.{u_1} (Module.rank 𝕜 E) =
      Cardinal.lift.{u_2} (Module.rank 𝕜 f.toLinearMap.range) :=
    (LinearEquiv.ofInjective f.toLinearMap hinj).lift_rank_eq
  have h1 : Module.rank 𝕜 f.toLinearMap.range ≤ 1 :=
    (Submodule.rank_le f.toLinearMap.range).trans (by simp)
  have h2 : Cardinal.lift.{u_1} (Module.rank 𝕜 E) ≤ 1 := by
    simpa [hle] using Cardinal.lift_le.{u_2}.mpr h1
  exact Cardinal.lift_le_one_iff.mp h2

/-- In any normed space over `𝕜 ∈ {ℝ, ℂ}`, if every pair of vectors is parallel, then
`Module.rank 𝕜 E ≤ 1`. -/
theorem rank_le_one_of_forall_isParallelPair {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hpar : ∀ y z : E, IsParallelPair 𝕜 y z) :
    Module.rank 𝕜 E ≤ 1 := by
  by_contra hlt
  have hnt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hlt (by simp)
  obtain ⟨u, hu0⟩ := exists_ne (0 : E)
  have hnot_top : ¬ (⊤ ≤ Submodule.span 𝕜 ({u} : Set E)) := by
    intro hle
    have hrank : Module.rank 𝕜 E ≤ 1 := by
      calc
        Module.rank 𝕜 E = Module.rank 𝕜 (⊤ : Submodule 𝕜 E) := (rank_top 𝕜 E).symm
        _ ≤ Module.rank 𝕜 (Submodule.span 𝕜 ({u} : Set E)) := Submodule.rank_mono hle
        _ ≤ 1 := by simpa using rank_span_le (R := 𝕜) ({u} : Set E)
    exact hlt hrank
  obtain ⟨v, _, hv_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
  let S : Submodule 𝕜 E := Submodule.span 𝕜 {u, v}
  have hfin_set : ({u, v} : Set E).Finite := (Set.finite_singleton v).insert u
  let : Finite ({u, v} : Set E) := hfin_set.to_subtype
  have hS_fin : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 hfin_set
  have huS : u ∈ S := Submodule.subset_span (by simp)
  have hvS : v ∈ S := Submodule.subset_span (by simp)
  have hS_nt : Nontrivial S := ⟨⟨⟨u, huS⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨s, hs1, hs_sub⟩ := exists_dualitySet_subsingleton_of_finiteDimensional (𝕜 := 𝕜) (E := S)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by rw [hs1]; exact one_pos)
  have hS_par : ∀ a b : S, IsParallelPair 𝕜 a b := fun a b ↦ by
    obtain ⟨μ, hμ, heq⟩ := hpar a.val b.val
    exact ⟨μ, hμ, heq⟩
  have hrank : Module.rank 𝕜 S ≤ 1 :=
    rank_le_one_of_forall_isParallelPair_of_smooth ⟨s, hs0, hs_sub⟩ hS_par
  let f : Fin 2 → S := ![⟨u, huS⟩, ⟨v, hvS⟩]
  have hli_S : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hsum : g 0 • u + g 1 • v = 0 := by
      have := congrArg Subtype.val hg
      simpa [f, Fin.sum_univ_two] using this
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hv_eq : v = (- (g 0 / g 1)) • u := by
        have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul,
          inv_mul_eq_div] at h2
        exact h2
      exact hv_not (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hu0
    fin_cases k <;> assumption
  have hle2 : (2 : Cardinal) ≤ Module.rank 𝕜 S := by
    simpa using hli_S.cardinal_lift_le_rank
  have h2lt : (1 : Cardinal) < (2 : Cardinal) := by norm_num
  exact not_le_of_gt (h2lt.trans_le hle2) hrank

end DualityAndStrictConvex

end NormedSpace

section LinearIsometry

open NormedSpace

/-- Linear isometries preserve and reflect TEA pairs. -/
theorem LinearIsometry.isTEAPair_iff {E : Type*} [SeminormedAddCommGroup E] {R F : Type*}
    [Semiring R] [Module R E] [SeminormedAddCommGroup F] [Module R F] (f : E →ₗᵢ[R] F)
    {x y : E} : IsTEAPair (f x) (f y) ↔ IsTEAPair x y := by
  simp [IsTEAPair, ← map_add]

/-- Linear isometric equivalences preserve and reflect TEA pairs. -/
theorem LinearIsometryEquiv.isTEAPair_iff {E : Type*} [SeminormedAddCommGroup E] {R F : Type*}
    [Semiring R] [Module R E] [SeminormedAddCommGroup F] [Module R F] (f : E ≃ₗᵢ[R] F)
    {x y : E} : IsTEAPair (f x) (f y) ↔ IsTEAPair x y :=
  f.toLinearIsometry.isTEAPair_iff

/-- Linear isometries preserve and reflect parallel pairs. -/
theorem LinearIsometry.isParallelPair_iff {𝕜 : Type*} {E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F) {x y : E} :
    IsParallelPair 𝕜 (f x) (f y) ↔ IsParallelPair 𝕜 x y := by
  simp [IsParallelPair, ← map_smul, ← map_add]

/-- Linear isometric equivalences preserve and reflect parallel pairs. -/
theorem LinearIsometryEquiv.isParallelPair_iff {𝕜 : Type*} {E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (f : E ≃ₗᵢ[𝕜] F) {x y : E} :
    IsParallelPair 𝕜 (f x) (f y) ↔ IsParallelPair 𝕜 x y :=
  f.toLinearIsometry.isParallelPair_iff

/-- Linear isometries preserve TEA pairs. -/
theorem LinearIsometry.preservesTEAPairs {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    (f : E →ₗᵢ[R] F) : PreservesTEAPairs f :=
  fun _ _ h ↦ f.isTEAPair_iff.mpr h

/-- Linear isometries preserve parallel pairs. -/
theorem LinearIsometry.preservesParallelPairs {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →ₗᵢ[𝕜] F) : PreservesParallelPairs 𝕜 f :=
  fun _ _ h ↦ f.isParallelPair_iff.mpr h

end LinearIsometry

section SequenceSpaces

open NormedSpace

section WithLpProd

variable {𝕜 E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A pair in `WithLp 1 (E × F)` is TEA iff both components are TEA. -/
theorem WithLp.isTEAPair_one_iff {x y : WithLp 1 (E × F)} :
    IsTEAPair x y ↔ IsTEAPair x.fst y.fst ∧ IsTEAPair x.snd y.snd := by
  simp only [IsTEAPair, WithLp.prod_norm_eq_of_L1, WithLp.add_fst, WithLp.add_snd]
  have h1 := norm_add_le x.fst y.fst
  have h2 := norm_add_le x.snd y.snd
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    linarith

/-- Parallel pair characterization in `WithLp 1 (E × F)`. -/
theorem WithLp.isParallelPair_one_iff [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {x y : WithLp 1 (E × F)} :
    IsParallelPair 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧
      ‖x.fst + μ • y.fst‖ = ‖x.fst‖ + ‖y.fst‖ ∧
      ‖x.snd + μ • y.snd‖ = ‖x.snd‖ + ‖y.snd‖ := by
  refine ⟨fun ⟨μ, hμ, heq⟩ ↦ ?_, fun ⟨μ, hμ, h₁, h₂⟩ ↦ ⟨μ, hμ, ?_⟩⟩
  · have htea : IsTEAPair x (μ • y) := by simpa [isTEAPair_def, norm_smul, hμ] using heq
    rw [WithLp.isTEAPair_one_iff] at htea
    exact ⟨μ, hμ, by simpa [isTEAPair_def, norm_smul, hμ] using htea.1,
      by simpa [isTEAPair_def, norm_smul, hμ] using htea.2⟩
  · have htea : IsTEAPair x (μ • y) :=
      WithLp.isTEAPair_one_iff.mpr ⟨by simpa [isTEAPair_def, norm_smul, hμ] using h₁,
        by simpa [isTEAPair_def, norm_smul, hμ] using h₂⟩
    simpa [isTEAPair_def, norm_smul, hμ] using htea

end WithLpProd

section ScalarTEA

/-- Two scalars `a, b : 𝕜` (`𝕜 ∈ {ℝ, ℂ}`) form a TEA pair iff `star a * b = ‖a‖ * ‖b‖`. -/
theorem NormedSpace.isTEAPair_rclike_iff {𝕜 : Type*} [RCLike 𝕜] {a b : 𝕜} :
    IsTEAPair a b ↔ star a * b = ((‖a‖ * ‖b‖ : ℝ) : 𝕜) := by
  have hsq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (star a * b) + ‖b‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
    simp [map_add, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    ring
  have hre : RCLike.re (star a * b) ≤ ‖a‖ * ‖b‖ :=
    (RCLike.re_le_norm (star a * b)).trans (by rw [norm_mul, norm_star])
  constructor
  · intro h
    rw [isTEAPair_def] at h
    have heq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [h]
    have hreq : RCLike.re (star a * b) = ‖a‖ * ‖b‖ := by linarith
    have him : RCLike.im (star a * b) = 0 := by
      have hnorm : ‖star a * b‖ ^ 2 = RCLike.re (star a * b) ^ 2 + RCLike.im (star a * b) ^ 2 := by
        simpa [sq] using (RCLike.norm_sq_eq_def : ‖star a * b‖ ^ 2 = _)
      have hnorm_eq : ‖star a * b‖ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_star]
      rw [hreq, hnorm_eq] at hnorm
      have hsq0 : RCLike.im (star a * b) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    exact RCLike.ext (by simp only [hreq, RCLike.ofReal_re])
      (by simp only [him, RCLike.ofReal_im])
  · intro h
    have hreq : RCLike.re (star a * b) = ‖a‖ * ‖b‖ := by
      simpa using congrArg RCLike.re h
    have heq2 : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by linarith
    rw [isTEAPair_def]
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

end ScalarTEA

section PiLpChar

variable {𝕜 ι : Type*}

/-- A pair in `PiLp 1 E` is TEA iff every coordinate pair is TEA. -/
theorem PiLp.isTEAPair_one_iff [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {x y : PiLp 1 E} :
    IsTEAPair x y ↔ ∀ i, IsTEAPair (x i) (y i) := by
  simp only [IsTEAPair, PiLp.norm_eq_of_L1, PiLp.add_apply]
  have hle : ∀ i, ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := fun i ↦ norm_add_le _ _
  constructor
  · intro h i
    by_contra hne
    have hlt : ‖x i + y i‖ < ‖x i‖ + ‖y i‖ := lt_of_le_of_ne (hle i) hne
    have hsum_lt : ∑ j : ι, ‖x j + y j‖ < ∑ j : ι, (‖x j‖ + ‖y j‖) :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_add_distrib] at hsum_lt
    linarith
  · intro h
    rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib]

/-- Scalar coordinate characterization of TEA pairs in `ℓ₁^ι` (`PiLp 1`). -/
theorem PiLp.isTEAPair_one_rclike_iff [Fintype ι] [RCLike 𝕜]
    {x y : PiLp 1 (fun _ : ι ↦ 𝕜)} :
    IsTEAPair x y ↔ ∀ i, star (x i) * y i = ((‖x i‖ * ‖y i‖ : ℝ) : 𝕜) := by
  simp [PiLp.isTEAPair_one_iff, isTEAPair_rclike_iff]

/-- Scalar coordinate characterization of parallel pairs in `ℓ₁^ι` (`PiLp 1`). -/
theorem PiLp.isParallelPair_one_rclike_iff [Fintype ι] [RCLike 𝕜]
    {x y : PiLp 1 (fun _ : ι ↦ 𝕜)} :
    IsParallelPair 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧
      ∀ i, μ * (star (x i) * y i) = ((‖x i‖ * ‖y i‖ : ℝ) : 𝕜) := by
  refine ⟨fun ⟨μ, hμ, heq⟩ ↦ ⟨μ, hμ, fun i ↦ ?_⟩, fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, ?_⟩⟩
  · have htea : IsTEAPair x (μ • y) := by simpa [isTEAPair_def, norm_smul, hμ] using heq
    have hi := (PiLp.isTEAPair_one_rclike_iff.mp htea) i
    simpa [PiLp.smul_apply, smul_eq_mul, norm_mul, hμ, mul_left_comm] using hi
  · have htea : IsTEAPair x (μ • y) := PiLp.isTEAPair_one_rclike_iff.mpr fun i ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul, norm_mul, hμ, mul_left_comm] using h i
    simpa [isTEAPair_def, norm_smul, hμ] using htea

/-- Coordinate characterization of TEA pairs in `PiLp ∞`. -/
theorem PiLp.isTEAPair_top_iff [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {x y : PiLp ∞ E} :
    IsTEAPair x y ↔ ∃ i : ι, ‖x i‖ = ‖x‖ ∧ ‖y i‖ = ‖y‖ ∧ IsTEAPair (x i) (y i) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j ↦ ‖(x + y) j‖)
    have hnorm : ‖(x + y) i‖ = ‖x + y‖ :=
      le_antisymm (PiLp.norm_apply_le (x + y) i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)
    have hle : ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
    have hxle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hyle : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
    rw [isTEAPair_def] at h
    have hi_eq : ‖x i + y i‖ = ‖x‖ + ‖y‖ := by simpa [PiLp.add_apply] using hnorm.trans h
    exact ⟨i, by linarith, by linarith, by rw [isTEAPair_def]; linarith⟩
  · rintro ⟨i, hxi, hyi, htea⟩
    refine le_antisymm (norm_add_le x y) ?_
    calc
      ‖x‖ + ‖y‖ = ‖x i‖ + ‖y i‖ := by rw [hxi, hyi]
      _ = ‖(x + y) i‖ := by simpa [PiLp.add_apply] using (isTEAPair_def.mp htea).symm
      _ ≤ ‖x + y‖ := PiLp.norm_apply_le (x + y) i

/-- Coordinate characterization of parallel pairs in `ℓ_∞^ι` (`PiLp ∞`). -/
theorem PiLp.isParallelPair_top_rclike_iff [Fintype ι] [Nonempty ι] [RCLike 𝕜]
    {x y : PiLp ∞ (fun _ : ι ↦ 𝕜)} :
    IsParallelPair 𝕜 x y ↔ ∃ i : ι, ‖x i‖ = ‖x‖ ∧ ‖y i‖ = ‖y‖ := by
  constructor
  · rintro ⟨μ, hμ, heq⟩
    have htea : IsTEAPair x (μ • y) := by simpa [isTEAPair_def, norm_smul, hμ] using heq
    obtain ⟨i, hxi, hyi, _⟩ := PiLp.isTEAPair_top_iff.mp htea
    exact ⟨i, hxi, by simpa [norm_smul, hμ] using hyi⟩
  · rintro ⟨i, hxi, hyi⟩
    have hpar : IsParallelPair 𝕜 (x i) (y i) :=
      isParallelPair_of_linearDependent (𝕜 := 𝕜) fun hli ↦ by
        have hle : (2 : Cardinal) ≤ Module.rank 𝕜 𝕜 := by
          simpa using hli.cardinal_lift_le_rank
        have h1 : Module.rank 𝕜 𝕜 = 1 := CommSemiring.rank_self 𝕜
        rw [h1] at hle
        norm_num at hle
    obtain ⟨μ, hμ, heq⟩ := hpar
    refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
    · simpa [norm_smul, hμ] using norm_add_le x (μ • y)
    · calc
        ‖x‖ + ‖y‖ = ‖x i‖ + ‖y i‖ := by rw [hxi, hyi]
        _ = ‖(x + μ • y) i‖ := by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq.symm
        _ ≤ ‖x + μ • y‖ := PiLp.norm_apply_le _ i

end PiLpChar

section LpChar

variable {𝕜 ι : Type*}

/-- A pair in `lp E 1` is TEA iff every coordinate pair is TEA. -/
theorem lp.isTEAPair_one_iff {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {x y : lp E 1} : IsTEAPair x y ↔ ∀ i, IsTEAPair (x i) (y i) := by
  have hx : HasSum (fun i ↦ ‖x i‖) ‖x‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) x
  have hy : HasSum (fun i ↦ ‖y i‖) ‖y‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) y
  have hxy : HasSum (fun i ↦ ‖x i + y i‖) ‖x + y‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) (x + y)
  have hle : ∀ i, ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := fun i ↦ norm_add_le _ _
  constructor
  · intro h i
    by_contra hne
    have hlt : ‖x i + y i‖ < ‖x i‖ + ‖y i‖ := lt_of_le_of_ne (hle i) hne
    have hsum_lt := Summable.tsum_lt_tsum hle hlt hxy.summable (hx.add hy).summable
    rw [hxy.tsum_eq, (hx.add hy).tsum_eq, isTEAPair_def.mp h] at hsum_lt
    linarith
  · intro h
    have hsum : HasSum (fun i ↦ ‖x i + y i‖) (‖x‖ + ‖y‖) := by
      simpa [fun i ↦ (isTEAPair_def.mp (h i)).symm] using hx.add hy
    exact hxy.unique hsum

/-- Scalar coordinate characterization of TEA pairs in `ℓ₁(ι, 𝕜)`. -/
theorem lp.isTEAPair_one_rclike_iff [RCLike 𝕜] {x y : lp (fun _ : ι ↦ 𝕜) 1} :
    IsTEAPair x y ↔ ∀ i, star (x i) * y i = ((‖x i‖ * ‖y i‖ : ℝ) : 𝕜) := by
  simp [lp.isTEAPair_one_iff, isTEAPair_rclike_iff]

/-- Scalar coordinate characterization of parallel pairs in `ℓ₁(ι, 𝕜)`. -/
theorem lp.isParallelPair_one_rclike_iff [RCLike 𝕜] {x y : lp (fun _ : ι ↦ 𝕜) 1} :
    IsParallelPair 𝕜 x y ↔ ∃ μ : 𝕜, ‖μ‖ = 1 ∧
      ∀ i, μ * (star (x i) * y i) = ((‖x i‖ * ‖y i‖ : ℝ) : 𝕜) := by
  refine ⟨fun ⟨μ, hμ, heq⟩ ↦ ⟨μ, hμ, fun i ↦ ?_⟩, fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, ?_⟩⟩
  · have htea : IsTEAPair x (μ • y) := by simpa [isTEAPair_def, norm_smul, hμ] using heq
    have hi := (lp.isTEAPair_one_rclike_iff.mp htea) i
    simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hμ, mul_left_comm] using hi
  · have htea : IsTEAPair x (μ • y) := lp.isTEAPair_one_rclike_iff.mpr fun i ↦ by
      simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hμ, mul_left_comm] using h i
    simpa [isTEAPair_def, norm_smul, hμ] using htea

/-- Every extreme point of the closed unit ball of `ℓ_∞(ι, 𝕜)` (every coordinate of norm `1`)
is parallel to every element of `ℓ_∞(ι, 𝕜)`. -/
theorem lp.isParallelPair_top_of_forall_norm_eq_one [Nonempty ι] [RCLike 𝕜]
    {x : lp (fun _ : ι ↦ 𝕜) ∞} (hx : ∀ i, ‖x i‖ = 1) (y : lp (fun _ : ι ↦ 𝕜) ∞) :
    IsParallelPair 𝕜 x y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hxnorm : ‖x‖ = 1 := by
    rw [lp.norm_eq_ciSup]
    simp [hx]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hseq : ∀ n : ℕ, ∃ i : ι, ‖y‖ - 1 / ((n : ℝ) + 1) < ‖y i‖ := by
    intro n
    have hlt : ‖y‖ - 1 / ((n : ℝ) + 1) < ‖y‖ := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [lp.norm_eq_ciSup] at hlt
    exact exists_lt_of_lt_ciSup hlt
  choose idx hidx using hseq
  let p : ℕ → 𝕜 × 𝕜 := fun n ↦ (x (idx n), y (idx n))
  let K : Set (𝕜 × 𝕜) := Metric.sphere (0 : 𝕜) 1 ×ˢ Metric.closedBall (0 : 𝕜) ‖y‖
  have hK : IsCompact K := (isCompact_sphere (0 : 𝕜) 1).prod (isCompact_closedBall (0 : 𝕜) ‖y‖)
  have hp_mem : ∀ n, p n ∈ K := fun n ↦
    ⟨by simp [p, hx], by simpa [p] using lp.norm_apply_le_norm ENNReal.top_ne_zero y (idx n)⟩
  obtain ⟨⟨x₀, y₀⟩, hx₀y₀_mem, hcl⟩ :=
    hK (f := Filter.map p atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hp_mem)))
  have hx₀ : ‖x₀‖ = 1 := by simpa [K] using hx₀y₀_mem.1
  have hy₀ : ‖y₀‖ = ‖y‖ := by
    have htend_y : Tendsto (fun n : ℕ ↦ ‖y (idx n)‖) atTop (𝓝 ‖y‖) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (hidx n).le) (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero y (idx n))
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let l'' := Filter.comap p (𝓝 (x₀, y₀)) ⊓ atTop
    have hl'' : l''.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hcl.neBot
    have ht1 : Tendsto (fun n ↦ ‖(p n).2‖) l'' (𝓝 ‖y₀‖) :=
      (continuous_snd.norm.continuousAt.tendsto.comp tendsto_comap).mono_left inf_le_left
    have ht2 : Tendsto (fun n ↦ ‖y (idx n)‖) l'' (𝓝 ‖y‖) := htend_y.mono_left inf_le_right
    exact tendsto_nhds_unique ht1 ht2
  have hpar0 : IsParallelPair 𝕜 x₀ y₀ := isParallelPair_of_linearDependent (𝕜 := 𝕜) fun hli ↦ by
    have hle : (2 : Cardinal) ≤ Module.rank 𝕜 𝕜 := by simpa using hli.cardinal_lift_le_rank
    have h1 : Module.rank 𝕜 𝕜 = 1 := CommSemiring.rank_self 𝕜
    rw [h1] at hle
    norm_num at hle
  obtain ⟨μ, hμ, heq0⟩ := hpar0
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · simpa [norm_smul, hμ] using norm_add_le x (μ • y)
  · let l'' := Filter.comap p (𝓝 (x₀, y₀)) ⊓ atTop
    have hl'' : l''.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hcl.neBot
    have ht_sum : Tendsto (fun n ↦ ‖(p n).1 + μ • (p n).2‖) l'' (𝓝 ‖x₀ + μ • y₀‖) := by
      have hcont : Continuous (fun q : 𝕜 × 𝕜 ↦ ‖q.1 + μ • q.2‖) := by fun_prop
      exact (hcont.continuousAt.tendsto.comp tendsto_comap).mono_left inf_le_left
    have hle_sum : ∀ n, ‖(p n).1 + μ • (p n).2‖ ≤ ‖x + μ • y‖ := fun n ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero (x + μ • y) (idx n)
    have hlim : ‖x₀ + μ • y₀‖ ≤ ‖x + μ • y‖ :=
      le_of_tendsto ht_sum (Filter.Eventually.of_forall hle_sum)
    rw [heq0, hx₀, hy₀] at hlim
    rw [hxnorm]
    exact hlim

end LpChar

section C0Char

variable {𝕜 ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

/-- Coordinate characterization of TEA pairs in `C₀(ι, E)`. -/
theorem ZeroAtInftyContinuousMap.isTEAPair_iff [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] {x y : C₀(ι, E)} :
    IsTEAPair x y ↔ ∃ i : ι, ‖x i‖ = ‖x‖ ∧ ‖y i‖ = ‖y‖ ∧ IsTEAPair (x i) (y i) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (x + y).exists_norm_coe_eq_norm
    rw [isTEAPair_def] at h
    have hxle : ‖x i‖ ≤ ‖x‖ := x.norm_coe_le_norm i
    have hyle : ‖y i‖ ≤ ‖y‖ := y.norm_coe_le_norm i
    have htri : ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
    have hi_eq : ‖x i + y i‖ = ‖x‖ + ‖y‖ := by
      exact hi.trans h
    exact ⟨i, by linarith, by linarith, by rw [isTEAPair_def]; linarith⟩
  · rintro ⟨i, hxi, hyi, htea⟩
    refine le_antisymm (norm_add_le x y) ?_
    calc
      ‖x‖ + ‖y‖ = ‖x i‖ + ‖y i‖ := by rw [hxi, hyi]
      _ = ‖(x + y) i‖ := (isTEAPair_def.mp htea).symm
      _ ≤ ‖x + y‖ := (x + y).norm_coe_le_norm i

/-- Coordinate characterization of parallel pairs in `C₀(ι, 𝕜)`. -/
theorem ZeroAtInftyContinuousMap.isParallelPair_iff [Nonempty ι] [RCLike 𝕜]
    {x y : C₀(ι, 𝕜)} :
    IsParallelPair 𝕜 x y ↔ ∃ i : ι, ‖x i‖ = ‖x‖ ∧ ‖y i‖ = ‖y‖ := by
  constructor
  · rintro ⟨μ, hμ, heq⟩
    have htea : IsTEAPair x (μ • y) := by simpa [isTEAPair_def, norm_smul, hμ] using heq
    obtain ⟨i, hxi, hyi, _⟩ := ZeroAtInftyContinuousMap.isTEAPair_iff.mp htea
    exact ⟨i, hxi, by simpa [norm_smul, hμ] using hyi⟩
  · rintro ⟨i, hxi, hyi⟩
    have hpar : IsParallelPair 𝕜 (x i) (y i) :=
      isParallelPair_of_linearDependent (𝕜 := 𝕜) fun hli ↦ by
        have hle : (2 : Cardinal) ≤ Module.rank 𝕜 𝕜 := by
          simpa using hli.cardinal_lift_le_rank
        have h1 : Module.rank 𝕜 𝕜 = 1 := CommSemiring.rank_self 𝕜
        rw [h1] at hle
        norm_num at hle
    obtain ⟨μ, hμ, heq⟩ := hpar
    refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
    · simpa [norm_smul, hμ] using norm_add_le x (μ • y)
    · calc
        ‖x‖ + ‖y‖ = ‖x i‖ + ‖y i‖ := by rw [hxi, hyi]
        _ = ‖(x + μ • y) i‖ := heq.symm
        _ ≤ ‖x + μ • y‖ := (x + μ • y).norm_coe_le_norm i

end C0Char

end SequenceSpaces
