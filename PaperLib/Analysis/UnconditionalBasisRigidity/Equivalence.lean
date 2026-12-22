module

public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Module.Bases.Map
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Equivalence, Normalization, Symmetry, and Direct Sums of Unconditional Schauder Bases

This module develops the structural calculus of generalized, classical, and unconditional Schauder
bases in normed and Banach spaces:
1. **Non-degeneracy and singleton projections**: `b i ≠ 0`, `b.coord i ≠ 0`, and
   `1 ≤ ‖b.coord i‖ * ‖b i‖ = ‖b.proj {i}‖ ≤ b.nnnormProjBound`.
2. **Normalization, diagonal rescaling, and canonical normalization**: `IsNormalized`,
   `IsSeminormalized`, `scale`, and `normalize` over `ℝ` or `ℂ`.
3. **Equivalence of bases**: `IsEquivalent`, unique isomorphism `IsEquivalent.equiv` along
   `[L.NeBot]`, preservation of `IsBoundedlyComplete` and `IsShrinking`, finite-sum norm-sandwich
   equivalence `isEquivalent_iff_exists_norm_sum_bounds`, and multiplier normalization equivalence
   `isEquivalent_normalize_iff_isSeminormalized`.
4. **Permutative equivalence, symmetry, direct sums, and uniqueness**: `IsPermutativelyEquivalent`,
   `IsSymmetric`, `prod`, `interleave`, canonical sequence-space instances on `ℓ^p(ι, 𝕜)` and
   `C₀(ι, 𝕜)` with positive/negative witnesses on `ℓ^2(ℕ, ℝ)`, and Banach-isomorphism invariance of
   `NormedSpace.HasUniqueUnconditionalBasis` and
   `NormedSpace.HasPermutativelyUniqueUnconditionalBasis`.

## Main declarations

- `GeneralSchauderBasis.ne_zero`, `GeneralSchauderBasis.coord_ne_zero`,
  `GeneralSchauderBasis.norm_pos`, `GeneralSchauderBasis.norm_coord_pos`,
  `GeneralSchauderBasis.one_le_norm_coord_mul_norm`,
  `GeneralSchauderBasis.nontrivial_of_nonempty`, `GeneralSchauderBasis.proj_singleton`,
  `GeneralSchauderBasis.norm_proj_singleton`,
  `UnconditionalSchauderBasis.norm_coord_mul_norm_le_nnnormProjBound`
- `GeneralSchauderBasis.IsNormalized`, `GeneralSchauderBasis.IsSeminormalized`,
  `GeneralSchauderBasis.scale`, `GeneralSchauderBasis.normalize`
- `GeneralSchauderBasis.IsEquivalent`, `GeneralSchauderBasis.IsEquivalent.equiv`,
  `SchauderBasis.IsEquivalent.isBoundedlyComplete_iff`,
  `SchauderBasis.IsEquivalent.isShrinking_iff`,
  `UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds`,
  `UnconditionalSchauderBasis.isEquivalent_normalize_iff_isSeminormalized`
- `UnconditionalSchauderBasis.IsPermutativelyEquivalent`,
  `UnconditionalSchauderBasis.IsSymmetric`, `UnconditionalSchauderBasis.prod`,
  `UnconditionalSchauderBasis.interleave`
- `lp.isNormalized_unconditionalBasis`, `lp.isSymmetric_unconditionalBasis`,
  `ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis`,
  `ZeroAtInftyContinuousMap.isSymmetric_unconditionalBasis`,
  `exists_isNormalized_unconditionalBasis_lp_two`,
  `exists_not_isNormalized_unconditionalBasis_lp_two`,
  `exists_not_isSeminormalized_unconditionalBasis_lp_two`
- `NormedSpace.HasUniqueUnconditionalBasis`,
  `NormedSpace.HasPermutativelyUniqueUnconditionalBasis`,
  `UnconditionalSchauderBasis.IsSymmetric.hasUniqueUnconditionalBasis_iff`,
  `NormedSpace.hasUniqueUnconditionalBasis_congr`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_congr`
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace GeneralSchauderBasis

section Nondegeneracy

variable {β 𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {L : SummationFilter β}

/-- Every basis vector of a generalized Schauder basis is nonzero. -/
theorem ne_zero (b : GeneralSchauderBasis β 𝕜 X L) (i : β) : b i ≠ 0 := fun h ↦ by
  have ho := b.ortho i i; simp [h] at ho

/-- Every coordinate functional of a generalized Schauder basis is nonzero. -/
theorem coord_ne_zero (b : GeneralSchauderBasis β 𝕜 X L) (i : β) : b.coord i ≠ 0 := fun h ↦ by
  have ho := b.ortho i i; simp [h] at ho

/-- Every basis vector of a generalized Schauder basis has strictly positive norm. -/
theorem norm_pos (b : GeneralSchauderBasis β 𝕜 X L) (i : β) : 0 < ‖b i‖ :=
  norm_pos_iff.mpr (b.ne_zero i)

/-- Every coordinate functional of a generalized Schauder basis has strictly positive norm. -/
theorem norm_coord_pos (b : GeneralSchauderBasis β 𝕜 X L) (i : β) : 0 < ‖b.coord i‖ :=
  norm_pos_iff.mpr (b.coord_ne_zero i)

/-- Biorthogonality forces `1 ≤ ‖b.coord i‖ * ‖b i‖` for every index `i`. -/
theorem one_le_norm_coord_mul_norm (b : GeneralSchauderBasis β 𝕜 X L) (i : β) :
    1 ≤ ‖b.coord i‖ * ‖b i‖ := by
  have ho : b.coord i (b i) = 1 := by simp [b.ortho]
  calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖b.coord i (b i)‖ := by rw [ho]
    _ ≤ ‖b.coord i‖ * ‖b i‖ := (b.coord i).le_opNorm (b i)

/-- Any normed space admitting a generalized Schauder basis over `[Nonempty β]` is nontrivial. -/
theorem nontrivial_of_nonempty [Nonempty β] (b : GeneralSchauderBasis β 𝕜 X L) : Nontrivial X :=
  let ⟨i⟩ := ‹Nonempty β›; ⟨⟨b i, 0, b.ne_zero i⟩⟩

/-- The finite coordinate projection onto `{i}` is `(b.coord i).smulRight (b i)`. -/
@[simp, grind =] theorem proj_singleton (b : GeneralSchauderBasis β 𝕜 X L) (i : β) :
    b.proj {i} = (b.coord i).smulRight (b i) := by ext x; simp

/-- The operator norm of `b.proj {i}` equals `‖b.coord i‖ * ‖b i‖`. -/
theorem norm_proj_singleton (b : GeneralSchauderBasis β 𝕜 X L) (i : β) :
    ‖b.proj {i}‖ = ‖b.coord i‖ * ‖b i‖ := by
  rw [b.proj_singleton i, ContinuousLinearMap.norm_smulRight_apply]

/-- A generalized Schauder basis is **normalized** if every basis vector has norm `1`. -/
def IsNormalized (b : GeneralSchauderBasis β 𝕜 X L) : Prop := ∀ i, ‖b i‖ = 1

/-- Characterization of `IsNormalized`: every basis vector has norm `1`. -/
@[simp, grind =] theorem isNormalized_iff {b : GeneralSchauderBasis β 𝕜 X L} :
    b.IsNormalized ↔ ∀ i, ‖b i‖ = 1 := Iff.rfl

/-- A generalized Schauder basis is **semi-normalized** if its basis vectors are uniformly bounded
away from zero and infinity in norm. -/
def IsSeminormalized (b : GeneralSchauderBasis β 𝕜 X L) : Prop :=
  (∃ δ > 0, ∀ i, δ ≤ ‖b i‖) ∧ ∃ M, ∀ i, ‖b i‖ ≤ M

/-- Characterization of `IsSeminormalized`: basis vector norms are uniformly bounded below by a
positive constant and above. -/
@[simp, grind =] theorem isSeminormalized_iff {b : GeneralSchauderBasis β 𝕜 X L} :
    b.IsSeminormalized ↔ (∃ δ > 0, ∀ i, δ ≤ ‖b i‖) ∧ ∃ M, ∀ i, ‖b i‖ ≤ M := Iff.rfl

/-- Every normalized generalized Schauder basis is semi-normalized (with constants `δ = M = 1`). -/
theorem IsNormalized.isSeminormalized {b : GeneralSchauderBasis β 𝕜 X L} (hb : b.IsNormalized) :
    b.IsSeminormalized :=
  ⟨⟨1, zero_lt_one, fun i ↦ (hb i).symm.le⟩, ⟨1, fun i ↦ (hb i).le⟩⟩

/-- Transporting a semi-normalized basis along a topological linear isomorphism preserves
semi-normalization. -/
theorem IsSeminormalized.map {b : GeneralSchauderBasis β 𝕜 X L} (hb : b.IsSeminormalized)
    (e : X ≃L[𝕜] Y) : (b.map e).IsSeminormalized := by
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := hb
  set K := max ‖(e.symm : Y →L[𝕜] X)‖ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨⟨δ / K, div_pos hδ hK, fun i ↦ ?_⟩, ⟨‖(e : X →L[𝕜] Y)‖ * M, fun i ↦ ?_⟩⟩
  · rw [div_le_iff₀ hK, mul_comm]
    calc δ ≤ ‖b i‖ := hlow i
      _ = ‖e.symm (e (b i))‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : Y →L[𝕜] X)‖ * ‖e (b i)‖ := (e.symm : Y →L[𝕜] X).le_opNorm _
      _ ≤ K * ‖(b.map e) i‖ := by
        rw [map_apply]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [map_apply]
    exact ((e : X →L[𝕜] Y).le_opNorm (b i)).trans
      (mul_le_mul_of_nonneg_left (hupp i) (norm_nonneg (e : X →L[𝕜] Y)))

/-- Diagonal rescaling of a generalized Schauder basis by nonzero scalars `c`, multiplying `b i` by
`c i` and `b.coord i` by `(c i)⁻¹`. -/
def scale (b : GeneralSchauderBasis β 𝕜 X L) {c : β → 𝕜} (hc : ∀ i, c i ≠ 0) :
    GeneralSchauderBasis β 𝕜 X L where
  basis i := c i • b i
  coord i := (c i)⁻¹ • b.coord i
  ortho i j := by
    classical
    simp only [smul_apply, map_smul, b.ortho, smul_eq_mul, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simpa using mul_inv_cancel₀ (hc i)
    · simp [hij]
  expansion x := by
    have hterm : (fun i ↦ (((c i)⁻¹ • b.coord i) x) • (c i • b i)) = fun i ↦ b.coord i x • b i := by
      ext i; simp only [smul_apply, smul_eq_mul, smul_smul]
      rw [mul_right_comm, inv_mul_cancel₀ (hc i), one_mul]
    rw [hterm]; exact b.expansion x

/-- Evaluating `b.scale hc` at index `i` gives `c i • b i`. -/
@[simp, grind =] theorem scale_apply (b : GeneralSchauderBasis β 𝕜 X L) {c : β → 𝕜}
    (hc : ∀ i, c i ≠ 0) (i : β) : b.scale hc i = c i • b i := (rfl)

/-- Evaluating the `i`-th coordinate functional of `b.scale hc` at `x` gives
`(c i)⁻¹ * b.coord i x`. -/
@[simp, grind =] theorem scale_coord_apply (b : GeneralSchauderBasis β 𝕜 X L) {c : β → 𝕜}
    (hc : ∀ i, c i ≠ 0) (i : β) (x : X) : (b.scale hc).coord i x = (c i)⁻¹ * b.coord i x := (rfl)

/-- Diagonal scalar rescaling leaves every finite coordinate projection unchanged. -/
@[simp, grind =] theorem scale_proj (b : GeneralSchauderBasis β 𝕜 X L) {c : β → 𝕜}
    (hc : ∀ i, c i ≠ 0)
    (A : Finset β) : (b.scale hc).proj A = b.proj A := by
  ext x; simp only [proj_apply, scale_apply, scale_coord_apply, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_right_comm, inv_mul_cancel₀ (hc i), one_mul]

/-- Two generalized Schauder bases indexed by `β` along `L` are **equivalent** if a topological
linear isomorphism `T : X ≃L[𝕜] Y` maps `b₁ i` to `b₂ i` for every `i`. -/
def IsEquivalent (b₁ : GeneralSchauderBasis β 𝕜 X L) (b₂ : GeneralSchauderBasis β 𝕜 Y L) : Prop :=
  ∃ T : X ≃L[𝕜] Y, ∀ i, T (b₁ i) = b₂ i

/-- Unfolding characterization of `IsEquivalent` via a topological linear isomorphism
`T : X ≃L[𝕜] Y` mapping `b₁ i` to `b₂ i`. -/
theorem isEquivalent_def (b₁ : GeneralSchauderBasis β 𝕜 X L) (b₂ : GeneralSchauderBasis β 𝕜 Y L) :
    b₁.IsEquivalent b₂ ↔ ∃ T : X ≃L[𝕜] Y, ∀ i, T (b₁ i) = b₂ i := Iff.rfl

/-- Basis equivalence is reflexive. -/
@[refl] theorem IsEquivalent.refl (b : GeneralSchauderBasis β 𝕜 X L) : b.IsEquivalent b :=
  ⟨ContinuousLinearEquiv.refl 𝕜 X, fun _ ↦ rfl⟩

/-- Basis equivalence is symmetric. -/
@[symm] theorem IsEquivalent.symm {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) : b₂.IsEquivalent b₁ :=
  let ⟨T, hT⟩ := h; ⟨T.symm, fun i ↦ T.symm_apply_eq.mpr (hT i).symm⟩

/-- Basis equivalence is transitive. -/
@[trans] theorem IsEquivalent.trans {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L}
    {b₃ : GeneralSchauderBasis β 𝕜 Z L} (h₁₂ : b₁.IsEquivalent b₂) (h₂₃ : b₂.IsEquivalent b₃) :
    b₁.IsEquivalent b₃ := by
  obtain ⟨T₁, hT₁⟩ := h₁₂; obtain ⟨T₂, hT₂⟩ := h₂₃
  exact ⟨T₁.trans T₂, fun i ↦ by simp [hT₁ i, hT₂ i]⟩

/-- Every generalized Schauder basis `b` is equivalent to its image `b.map e` under `e`. -/
theorem isEquivalent_map_right (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) :
    b.IsEquivalent (b.map e) := ⟨e, fun i ↦ (b.map_apply e i).symm⟩

/-- The image `b.map e` of a generalized Schauder basis under `e` is equivalent to `b`. -/
theorem isEquivalent_map_left (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) :
    (b.map e).IsEquivalent b := (b.isEquivalent_map_right e).symm

/-- The topological linear isomorphism `X ≃L[𝕜] Y` witnessing `b₁.IsEquivalent b₂`. -/
noncomputable def IsEquivalent.equiv {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) : X ≃L[𝕜] Y := h.choose

/-- The witnessing isomorphism `h.equiv` maps each basis vector `b₁ i` to `b₂ i`. -/
@[simp, grind =] theorem IsEquivalent.equiv_apply_basis {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) (i : β) :
    h.equiv (b₁ i) = b₂ i := h.choose_spec i

/-- Equivalent bases have identical convergent coordinate series along `L`. -/
theorem IsEquivalent.hasSum_iff {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) {a : β → 𝕜} {x : X} :
    HasSum (fun i ↦ a i • b₁ i) x L ↔ HasSum (fun i ↦ a i • b₂ i) (h.equiv x) L := by
  constructor
  · intro hx
    simpa only [ContinuousLinearEquiv.coe_coe, map_smul, h.equiv_apply_basis] using
      (h.equiv : X →L[𝕜] Y).hasSum hx
  · intro hy
    have hx := (h.equiv.symm : Y →L[𝕜] X).hasSum hy
    have hsymm : ∀ i, h.equiv.symm (b₂ i) = b₁ i := fun i ↦
      h.equiv.symm_apply_eq.mpr (h.equiv_apply_basis i).symm
    simpa only [ContinuousLinearEquiv.coe_coe, map_smul, hsymm, h.equiv.symm_apply_apply] using hx

/-- Equivalent bases admit the same `L`-summable scalar coefficient families. -/
theorem IsEquivalent.summable_iff {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) {a : β → 𝕜} :
    Summable (fun i ↦ a i • b₁ i) L ↔ Summable (fun i ↦ a i • b₂ i) L :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨h.equiv x, h.hasSum_iff.mp hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨h.equiv.symm y, h.hasSum_iff.mpr (by simpa using hy)⟩⟩

section NeBot

variable [L.NeBot]

/-- Along a nontrivial summation filter `L`, the isomorphism sending `b₁ i` to `b₂ i` is unique. -/
theorem IsEquivalent.equiv_unique {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) {S : X ≃L[𝕜] Y}
    (hS : ∀ i, S (b₁ i) = b₂ i) : S = h.equiv := by
  have heq : (S : X →L[𝕜] Y) = (h.equiv : X →L[𝕜] Y) :=
    ContinuousLinearMap.ext_on b₁.dense_span (by rintro _ ⟨i, rfl⟩; simp [hS i])
  ext x; exact DFunLike.congr_fun heq x

/-- `h.equiv` intertwines coordinate functionals: `b₂.coord i (h.equiv x) = b₁.coord i x`. -/
@[simp, grind =] theorem IsEquivalent.coord_equiv {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) (i : β) (x : X) :
    b₂.coord i (h.equiv x) = b₁.coord i x := by
  have h1 : Tendsto (fun A ↦ b₂.coord i (h.equiv (b₁.proj A x))) L.filter
      (𝓝 (b₂.coord i (h.equiv x))) :=
    ((b₂.coord i).continuous.comp h.equiv.continuous).continuousAt.tendsto.comp (b₁.tendsto_proj x)
  have h2 : ∀ᶠ A in L.filter, b₂.coord i (h.equiv (b₁.proj A x)) = b₁.coord i (b₁.proj A x) :=
    Eventually.of_forall fun A ↦ by simp [proj_apply, map_sum, map_smul, b₁.ortho, b₂.ortho]
  have h3 : Tendsto (fun A ↦ b₁.coord i (b₁.proj A x)) L.filter (𝓝 (b₁.coord i x)) :=
    (b₁.coord i).continuous.continuousAt.tendsto.comp (b₁.tendsto_proj x)
  exact tendsto_nhds_unique (h1.congr' h2) h3

/-- Transporting `b₁` along `h.equiv` recovers `b₂` identically. -/
theorem IsEquivalent.map_equiv_eq {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} (h : b₁.IsEquivalent b₂) : b₁.map h.equiv = b₂ := by
  ext i y
  · rw [map_apply, h.equiv_apply_basis]
  · rw [map_coord_apply, ← h.coord_equiv, h.equiv.apply_symm_apply]

/-- Along a nontrivial summation filter `L`, two generalized Schauder bases `b₁` and `b₂` are
equivalent if and only if `b₂ = b₁.map e` for some `e : X ≃L[𝕜] Y`. -/
theorem isEquivalent_iff_exists_map_eq {b₁ : GeneralSchauderBasis β 𝕜 X L}
    {b₂ : GeneralSchauderBasis β 𝕜 Y L} :
    b₁.IsEquivalent b₂ ↔ ∃ e : X ≃L[𝕜] Y, b₁.map e = b₂ :=
  ⟨fun h ↦ ⟨h.equiv, h.map_equiv_eq⟩, fun ⟨e, he⟩ ↦ he ▸ b₁.isEquivalent_map_right e⟩

end NeBot

end Nondegeneracy

section Normalize

variable {β 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {L : SummationFilter β}

/-- Canonical unit normalization of a generalized Schauder basis over `ℝ` or `ℂ`. -/
noncomputable def normalize (b : GeneralSchauderBasis β 𝕜 X L) : GeneralSchauderBasis β 𝕜 X L :=
  b.scale (c := fun i ↦ ((‖b i‖ : ℝ) : 𝕜)⁻¹) fun i ↦
    inv_ne_zero (RCLike.ofReal_ne_zero.mpr (b.norm_pos i).ne')

/-- Evaluating `b.normalize` at index `i` gives `((‖b i‖ : ℝ) : 𝕜)⁻¹ • b i`. -/
@[simp, grind =] theorem normalize_apply (b : GeneralSchauderBasis β 𝕜 X L) (i : β) :
    b.normalize i = ((‖b i‖ : ℝ) : 𝕜)⁻¹ • b i := (rfl)

/-- Evaluating the `i`-th coordinate functional of `b.normalize` at `x` gives
`((‖b i‖ : ℝ) : 𝕜) * b.coord i x`. -/
@[simp, grind =] theorem normalize_coord_apply (b : GeneralSchauderBasis β 𝕜 X L) (i : β) (x : X) :
    b.normalize.coord i x = ((‖b i‖ : ℝ) : 𝕜) * b.coord i x := by
  simp [normalize, scale_coord_apply]

/-- Canonical normalization leaves every finite coordinate projection unchanged. -/
@[simp, grind =] theorem normalize_proj (b : GeneralSchauderBasis β 𝕜 X L) (A : Finset β) :
    b.normalize.proj A = b.proj A := b.scale_proj _ A

/-- The canonical normalization `b.normalize` of any generalized Schauder basis is normalized. -/
theorem isNormalized_normalize (b : GeneralSchauderBasis β 𝕜 X L) : b.normalize.IsNormalized :=
  fun i ↦ by
    rw [normalize_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (b.norm_pos i),
      inv_mul_cancel₀ (b.norm_pos i).ne']

end Normalize

end GeneralSchauderBasis

namespace SchauderBasis

section EquivalenceInvariants

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma isBoundedlyComplete_of_isEquivalent {b₁ : SchauderBasis 𝕜 X}
    {b₂ : SchauderBasis 𝕜 Y} (h : b₁.IsEquivalent b₂) (hb₁ : b₁.IsBoundedlyComplete) :
    b₂.IsBoundedlyComplete := by
  rw [SchauderBasis.isBoundedlyComplete_iff] at hb₁ ⊢
  intro a ⟨C, hC⟩
  have hb : BddAbove (range fun n ↦ ‖∑ i ∈ Finset.range n, a i • b₁ i‖) := by
    refine ⟨‖(h.equiv.symm : Y →L[𝕜] X)‖ * max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    have heq : ∑ i ∈ Finset.range n, a i • b₁ i =
        h.equiv.symm (∑ i ∈ Finset.range n, a i • b₂ i) := by
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [h.equiv.symm_apply_eq.mpr (h.equiv_apply_basis i).symm]
    rw [heq]
    exact ((h.equiv.symm : Y →L[𝕜] X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hC (mem_range_self n)).trans (le_max_left C 0)) (norm_nonneg _))
  obtain ⟨x, hx⟩ := hb₁ a hb
  exact ⟨h.equiv x, fun i ↦ by rw [h.coord_equiv, hx]⟩

/-- Equivalence of classical `ℕ`-indexed Schauder bases preserves bounded completeness. -/
theorem IsEquivalent.isBoundedlyComplete_iff {b₁ : SchauderBasis 𝕜 X} {b₂ : SchauderBasis 𝕜 Y}
    (h : b₁.IsEquivalent b₂) : b₁.IsBoundedlyComplete ↔ b₂.IsBoundedlyComplete :=
  ⟨isBoundedlyComplete_of_isEquivalent h, isBoundedlyComplete_of_isEquivalent h.symm⟩

private lemma isShrinking_of_isEquivalent {b₁ : SchauderBasis 𝕜 X} {b₂ : SchauderBasis 𝕜 Y}
    (h : b₁.IsEquivalent b₂) (hb₁ : b₁.IsShrinking) : b₂.IsShrinking := by
  rw [SchauderBasis.isShrinking_iff, ← Submodule.dense_iff_topologicalClosure_eq_top] at hb₁ ⊢
  let eDual : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 Y :=
    h.equiv.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)
  have hfg : ∀ i, eDual (b₁.coord i) = b₂.coord i := fun i ↦ by
    ext y; change b₁.coord i (h.equiv.symm y) = b₂.coord i y
    have hc := h.coord_equiv i (h.equiv.symm y); rw [h.equiv.apply_symm_apply] at hc; exact hc.symm
  have hrange : eDual '' range b₁.coord = range b₂.coord := by
    ext g; simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hg⟩ ↦ ⟨i, (hfg i).symm.trans hg⟩,
      fun ⟨i, hg⟩ ↦ ⟨b₁.coord i, ⟨i, rfl⟩, (hfg i).trans hg⟩⟩
  have himg : eDual '' (Submodule.span 𝕜 (range b₁.coord) : Set (StrongDual 𝕜 X)) =
      (Submodule.span 𝕜 (range b₂.coord) : Set (StrongDual 𝕜 Y)) := by
    change ((Submodule.span 𝕜 (range b₁.coord)).map eDual.toLinearMap : Set (StrongDual 𝕜 Y)) =
      (Submodule.span 𝕜 (range b₂.coord) : Set (StrongDual 𝕜 Y))
    rw [LinearMap.map_span]
    exact congrArg SetLike.coe (congrArg (Submodule.span 𝕜) hrange)
  rw [← himg]
  exact eDual.surjective.denseRange.dense_image eDual.continuous hb₁

/-- Equivalence of classical `ℕ`-indexed Schauder bases preserves the shrinking property. -/
theorem IsEquivalent.isShrinking_iff {b₁ : SchauderBasis 𝕜 X} {b₂ : SchauderBasis 𝕜 Y}
    (h : b₁.IsEquivalent b₂) : b₁.IsShrinking ↔ b₂.IsShrinking :=
  ⟨isShrinking_of_isEquivalent h, isShrinking_of_isEquivalent h.symm⟩

end EquivalenceInvariants

end SchauderBasis

namespace UnconditionalSchauderBasis

section GeneralField

variable {β γ δ 𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- In a Banach space, `‖b.coord i‖ * ‖b i‖ ≤ b.nnnormProjBound` for every index `i`. -/
theorem norm_coord_mul_norm_le_nnnormProjBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) (i : β) :
    ‖b.coord i‖ * ‖b i‖ ≤ b.nnNormProjBound := by
  rw [← b.norm_proj_singleton i]; exact b.norm_proj_le_nnNormProjBound {i}

/-- Diagonal scalar rescaling preserves `nnnormProjBound`. -/
@[simp, grind =] theorem nnnormProjBound_scale (b : UnconditionalSchauderBasis β 𝕜 X) {c : β → 𝕜}
    (hc : ∀ i, c i ≠ 0) : nnNormProjBound (b.scale hc) = b.nnNormProjBound := by
  simp [nnNormProjBound]

/-- Reindexing a normalized unconditional Schauder basis preserves normalization. -/
theorem IsNormalized.reindex {b : UnconditionalSchauderBasis β 𝕜 X} (hb : b.IsNormalized)
    (e : β ≃ γ) : (b.reindex e).IsNormalized := fun j ↦ by simpa using hb (e.symm j)

/-- Reindexing a semi-normalized unconditional Schauder basis preserves semi-normalization. -/
theorem IsSeminormalized.reindex {b : UnconditionalSchauderBasis β 𝕜 X} (hb : b.IsSeminormalized)
    (e : β ≃ γ) : (b.reindex e).IsSeminormalized := by
  obtain ⟨⟨δ₀, hδ₀, hlow⟩, ⟨M, hupp⟩⟩ := hb
  exact ⟨⟨δ₀, hδ₀, fun j ↦ by simpa using hlow (e.symm j)⟩,
    ⟨M, fun j ↦ by simpa using hupp (e.symm j)⟩⟩

private lemma summable_coord_smul_of_norm_sum_le [CompleteSpace X] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis β 𝕜 Y) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ (A : Finset β) (a : β → 𝕜),
      ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖) (x : X) :
    Summable fun i ↦ b₁.coord i x • b₂ i := by
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨A₀, hA₀⟩ :=
    summable_iff_vanishing_norm.mp (b₁.expansion x).summable (ε / C) (div_pos hε hC)
  refine ⟨A₀, fun B hB ↦ ?_⟩
  calc ‖∑ i ∈ B, b₁.coord i x • b₂ i‖ ≤ C * ‖∑ i ∈ B, b₁.coord i x • b₁ i‖ :=
        hbound B (fun i ↦ b₁.coord i x)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hA₀ B hB) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private noncomputable def mapOfNormSumLe [CompleteSpace X] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis β 𝕜 Y) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ (A : Finset β) (a : β → 𝕜),
      ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖) : X →L[𝕜] Y :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i, b₁.coord i x • b₂ i
      map_add' := fun x y ↦ by
        simp only [map_add, add_smul]
        exact (summable_coord_smul_of_norm_sum_le b₁ b₂ hC hbound x).tsum_add
          (summable_coord_smul_of_norm_sum_le b₁ b₂ hC hbound y)
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]
        exact (summable_coord_smul_of_norm_sum_le b₁ b₂ hC hbound x).tsum_const_smul c }
    C fun x ↦ le_of_tendsto_of_tendsto
      (summable_coord_smul_of_norm_sum_le b₁ b₂ hC hbound x).hasSum.norm
      ((b₁.expansion x).norm.const_mul C)
      (Eventually.of_forall fun A ↦ hbound A (fun i ↦ b₁.coord i x))

private lemma mapOfNormSumLe_apply_basis [CompleteSpace X] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis β 𝕜 Y) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ (A : Finset β) (a : β → 𝕜),
      ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖) (j : β) :
    mapOfNormSumLe b₁ b₂ hC hbound (b₁ j) = b₂ j := by
  classical
  simp only [mapOfNormSumLe, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [tsum_eq_single j]
  · simp [b₁.ortho]
  · intro i hij; simp [b₁.ortho, hij]

/-- Two unconditional Schauder bases `b₁` and `b₂` of Banach spaces `X` and `Y` are equivalent if
and only if finite linear combinations satisfy a uniform two-sided norm sandwich. -/
theorem isEquivalent_iff_exists_norm_sum_bounds [CompleteSpace X] [CompleteSpace Y]
    (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis β 𝕜 Y) :
    b₁.IsEquivalent b₂ ↔
      ∃ c > 0, ∃ C > 0, ∀ (A : Finset β) (a : β → 𝕜),
        c * ‖∑ i ∈ A, a i • b₁ i‖ ≤ ‖∑ i ∈ A, a i • b₂ i‖ ∧
          ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖ := by
  constructor
  · rintro ⟨T, hT⟩
    set C := max ‖(T : X →L[𝕜] Y)‖ 1; set K := max ‖(T.symm : Y →L[𝕜] X)‖ 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨K⁻¹, inv_pos.mpr hK, C, hC, fun A a ↦ ?_⟩
    have hmap : T (∑ i ∈ A, a i • b₁ i) = ∑ i ∈ A, a i • b₂ i := by simp [map_sum, map_smul, hT]
    constructor
    · rw [inv_mul_le_iff₀ hK]
      calc ‖∑ i ∈ A, a i • b₁ i‖ = ‖T.symm (∑ i ∈ A, a i • b₂ i)‖ := by
            rw [← hmap, T.symm_apply_apply]
        _ ≤ ‖(T.symm : Y →L[𝕜] X)‖ * ‖∑ i ∈ A, a i • b₂ i‖ := (T.symm : Y →L[𝕜] X).le_opNorm _
        _ ≤ K * ‖∑ i ∈ A, a i • b₂ i‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [← hmap]
      exact ((T : X →L[𝕜] Y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rintro ⟨c, hc, C, hC, hbounds⟩
    have hupp : ∀ (A : Finset β) (a : β → 𝕜), ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖ :=
      fun A a ↦ (hbounds A a).2
    have hlow : ∀ (A : Finset β) (a : β → 𝕜),
        ‖∑ i ∈ A, a i • b₁ i‖ ≤ c⁻¹ * ‖∑ i ∈ A, a i • b₂ i‖ := fun A a ↦ by
      rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]; exact (hbounds A a).1
    let T := mapOfNormSumLe b₁ b₂ hC hupp; let S := mapOfNormSumLe b₂ b₁ (inv_pos.mpr hc) hlow
    have hST : S.comp T = ContinuousLinearMap.id 𝕜 X :=
      ContinuousLinearMap.ext_on b₁.dense_span
        (by rintro _ ⟨i, rfl⟩; simp [T, S, mapOfNormSumLe_apply_basis])
    have hTS : T.comp S = ContinuousLinearMap.id 𝕜 Y :=
      ContinuousLinearMap.ext_on b₂.dense_span
        (by rintro _ ⟨i, rfl⟩; simp [T, S, mapOfNormSumLe_apply_basis])
    exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap T S hTS hST,
      fun i ↦ mapOfNormSumLe_apply_basis b₁ b₂ hC hupp i⟩

/-- Two unconditional Schauder bases `b₁` (indexed by `β`) and `b₂` (indexed by `γ`) are
**permutatively equivalent** if `(b₁.reindex e).IsEquivalent b₂` for some `e : β ≃ γ`. -/
def IsPermutativelyEquivalent (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) : Prop :=
  ∃ e : β ≃ γ, (b₁.reindex e).IsEquivalent b₂

/-- Unfolding characterization of `IsPermutativelyEquivalent` via a bijection `e : β ≃ γ` with
`(b₁.reindex e).IsEquivalent b₂`. -/
theorem isPermutativelyEquivalent_def (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) :
    b₁.IsPermutativelyEquivalent b₂ ↔ ∃ e : β ≃ γ, (b₁.reindex e).IsEquivalent b₂ := Iff.rfl

/-- Every equivalent pair of unconditional Schauder bases is permutatively equivalent. -/
theorem IsEquivalent.isPermutativelyEquivalent {b₁ : UnconditionalSchauderBasis β 𝕜 X}
    {b₂ : UnconditionalSchauderBasis β 𝕜 Y} (h : b₁.IsEquivalent b₂) :
    b₁.IsPermutativelyEquivalent b₂ :=
  let ⟨T, hT⟩ := h; ⟨Equiv.refl β, T, fun i ↦ by simpa using hT i⟩

/-- Permutative equivalence of unconditional Schauder bases is reflexive. -/
@[refl] theorem IsPermutativelyEquivalent.refl (b : UnconditionalSchauderBasis β 𝕜 X) :
    b.IsPermutativelyEquivalent b :=
  IsEquivalent.isPermutativelyEquivalent (GeneralSchauderBasis.IsEquivalent.refl b)

/-- Permutative equivalence of unconditional Schauder bases is symmetric. -/
@[symm] theorem IsPermutativelyEquivalent.symm {b₁ : UnconditionalSchauderBasis β 𝕜 X}
    {b₂ : UnconditionalSchauderBasis γ 𝕜 Y} (h : b₁.IsPermutativelyEquivalent b₂) :
    b₂.IsPermutativelyEquivalent b₁ := by
  obtain ⟨e, T, hT⟩ := h; refine ⟨e.symm, T.symm, fun i ↦ ?_⟩
  have hi := hT (e i); simp only [coe_reindex, Function.comp_apply, Equiv.symm_apply_apply] at hi
  simpa using T.symm_apply_eq.mpr hi.symm

/-- Permutative equivalence of unconditional Schauder bases is transitive. -/
@[trans] theorem IsPermutativelyEquivalent.trans {b₁ : UnconditionalSchauderBasis β 𝕜 X}
    {b₂ : UnconditionalSchauderBasis γ 𝕜 Y} {b₃ : UnconditionalSchauderBasis δ 𝕜 Z}
    (h₁₂ : b₁.IsPermutativelyEquivalent b₂) (h₂₃ : b₂.IsPermutativelyEquivalent b₃) :
    b₁.IsPermutativelyEquivalent b₃ := by
  obtain ⟨e₁, T₁, hT₁⟩ := h₁₂; obtain ⟨e₂, T₂, hT₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, T₁.trans T₂, fun k ↦ ?_⟩
  have h1 := hT₁ (e₂.symm k); have h2 := hT₂ k
  simp only [coe_reindex, Function.comp_apply] at h1 h2 ⊢; simp [h1, h2]

/-- An unconditional Schauder basis `b` is **symmetric** if `(b.reindex e).IsEquivalent b` for
every self-bijection `e : β ≃ β`. -/
def IsSymmetric (b : UnconditionalSchauderBasis β 𝕜 X) : Prop :=
  ∀ e : β ≃ β, (b.reindex e).IsEquivalent b

/-- Unfolding characterization of `IsSymmetric`: every reindexing `b.reindex e` along `e : β ≃ β`
is equivalent to `b`. -/
theorem isSymmetric_def (b : UnconditionalSchauderBasis β 𝕜 X) :
    b.IsSymmetric ↔ ∀ e : β ≃ β, (b.reindex e).IsEquivalent b := Iff.rfl

/-- If `b₁` is symmetric, equivalence and permutative equivalence with `b₁` coincide. -/
theorem IsSymmetric.isEquivalent_iff_isPermutativelyEquivalent
    {b₁ : UnconditionalSchauderBasis β 𝕜 X} {b₂ : UnconditionalSchauderBasis β 𝕜 Y}
    (hb : b₁.IsSymmetric) : b₁.IsEquivalent b₂ ↔ b₁.IsPermutativelyEquivalent b₂ := by
  refine ⟨IsEquivalent.isPermutativelyEquivalent, fun ⟨e, T, hT⟩ ↦ ?_⟩
  obtain ⟨S, hS⟩ := hb e
  refine ⟨S.symm.trans T, fun i ↦ ?_⟩
  have hSi : S.symm (b₁ i) = (b₁.reindex e) i := S.symm_apply_eq.mpr (hS i).symm
  rw [ContinuousLinearEquiv.trans_apply, hSi, hT i]

/-- The **direct-sum unconditional Schauder basis** `b₁.prod b₂` of `X × Y` indexed by `β ⊕ γ`. -/
def prod (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) :
    UnconditionalSchauderBasis (β ⊕ γ) 𝕜 (X × Y) where
  basis := Sum.elim (fun i ↦ (b₁ i, 0)) (fun j ↦ (0, b₂ j))
  coord := Sum.elim
    (fun i ↦ (b₁.coord i).comp (ContinuousLinearMap.fst 𝕜 X Y))
    (fun j ↦ (b₂.coord j).comp (ContinuousLinearMap.snd 𝕜 X Y))
  ortho p q := by classical cases p <;> cases q <;> simp [b₁.ortho, b₂.ortho, Pi.single_apply]
  expansion z := by
    have h₁ : HasSum (fun i : β ↦ (b₁.coord i z.1 • b₁ i, (0 : Y))) (z.1, 0) := by
      simpa using (b₁.expansion z.1).prodMk (hasSum_zero (α := Y))
    have h₂ : HasSum (fun j : γ ↦ ((0 : X), b₂.coord j z.2 • b₂ j)) (0, z.2) := by
      simpa using (hasSum_zero (α := X)).prodMk (b₂.expansion z.2)
    have hsum := HasSum.sum
      (f := fun p : β ⊕ γ ↦
        (Sum.elim (fun i ↦ (b₁.coord i).comp (ContinuousLinearMap.fst 𝕜 X Y))
          (fun j ↦ (b₂.coord j).comp (ContinuousLinearMap.snd 𝕜 X Y)) p z) •
          Sum.elim (fun i ↦ (b₁ i, (0 : Y))) (fun j ↦ ((0 : X), b₂ j)) p)
      (by simpa [Function.comp_def, Prod.smul_mk] using h₁)
      (by simpa [Function.comp_def, Prod.smul_mk] using h₂)
    have hz : ((z.1, (0 : Y)) + ((0 : X), z.2)) = z := by ext <;> simp
    rwa [hz] at hsum

/-- Evaluation formula for the direct-sum basis `b₁.prod b₂` via `Sum.elim`. -/
theorem prod_def (b₁ : UnconditionalSchauderBasis β 𝕜 X) (b₂ : UnconditionalSchauderBasis γ 𝕜 Y)
    (p : β ⊕ γ) : b₁.prod b₂ p = Sum.elim (fun i ↦ (b₁ i, 0)) (fun j ↦ (0, b₂ j)) p := (rfl)

/-- On left indices `Sum.inl i`, `b₁.prod b₂` evaluates to `(b₁ i, 0)`. -/
@[simp, grind =] theorem prod_inl (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) (i : β) : b₁.prod b₂ (Sum.inl i) = (b₁ i, 0) := (rfl)

/-- On right indices `Sum.inr j`, `b₁.prod b₂` evaluates to `(0, b₂ j)`. -/
@[simp, grind =] theorem prod_inr (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) (j : γ) : b₁.prod b₂ (Sum.inr j) = (0, b₂ j) := (rfl)

/-- On left indices `Sum.inl i`, the coordinate functional of `b₁.prod b₂` evaluates `b₁.coord i`
on the first component. -/
@[simp, grind =] theorem prod_coord_inl (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) (i : β) (z : X × Y) :
    (b₁.prod b₂).coord (Sum.inl i) z = b₁.coord i z.1 := (rfl)

/-- On right indices `Sum.inr j`, the coordinate functional of `b₁.prod b₂` evaluates `b₂.coord j`
on the second component. -/
@[simp, grind =] theorem prod_coord_inr (b₁ : UnconditionalSchauderBasis β 𝕜 X)
    (b₂ : UnconditionalSchauderBasis γ 𝕜 Y) (j : γ) (z : X × Y) :
    (b₁.prod b₂).coord (Sum.inr j) z = b₂.coord j z.2 := (rfl)

/-- The direct sum `b₁.prod b₂` of normalized unconditional Schauder bases is normalized. -/
theorem IsNormalized.prod {b₁ : UnconditionalSchauderBasis β 𝕜 X}
    {b₂ : UnconditionalSchauderBasis γ 𝕜 Y} (hb₁ : b₁.IsNormalized) (hb₂ : b₂.IsNormalized) :
    (b₁.prod b₂).IsNormalized := by
  rintro (i | j)
  · simp [Prod.norm_def, hb₁ i]
  · simp [Prod.norm_def, hb₂ j]

/-- The direct sum `b₁.prod b₂` of semi-normalized unconditional Schauder bases is
semi-normalized. -/
theorem IsSeminormalized.prod {b₁ : UnconditionalSchauderBasis β 𝕜 X}
    {b₂ : UnconditionalSchauderBasis γ 𝕜 Y} (hb₁ : b₁.IsSeminormalized)
    (hb₂ : b₂.IsSeminormalized) : (b₁.prod b₂).IsSeminormalized := by
  obtain ⟨⟨δ₁, hδ₁, hlow₁⟩, ⟨M₁, hupp₁⟩⟩ := hb₁
  obtain ⟨⟨δ₂, hδ₂, hlow₂⟩, ⟨M₂, hupp₂⟩⟩ := hb₂
  refine ⟨⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩, ⟨max M₁ M₂, ?_⟩⟩
  · rintro (i | j)
    · simpa [Prod.norm_def] using (min_le_left δ₁ δ₂).trans (hlow₁ i)
    · simpa [Prod.norm_def] using (min_le_right δ₁ δ₂).trans (hlow₂ j)
  · rintro (i | j)
    · simpa [Prod.norm_def] using (hupp₁ i).trans (le_max_left M₁ M₂)
    · simpa [Prod.norm_def] using (hupp₂ j).trans (le_max_right M₁ M₂)

/-- The **interleaved unconditional Schauder basis** of `X × Y` indexed by `ℕ`, reindexing
`b₁.prod b₂` along `Equiv.natSumNatEquivNat`. -/
def interleave (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) :
    UnconditionalSchauderBasis ℕ 𝕜 (X × Y) :=
  (b₁.prod b₂).reindex Equiv.natSumNatEquivNat

/-- Definitional identity expressing `b₁.interleave b₂` as
`(b₁.prod b₂).reindex Equiv.natSumNatEquivNat`. -/
theorem interleave_def (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X)
    (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) :
    b₁.interleave b₂ = (b₁.prod b₂).reindex Equiv.natSumNatEquivNat := (rfl)

/-- At even indices `2 * n`, `b₁.interleave b₂` evaluates to `(b₁ n, 0)`. -/
@[simp, grind =] theorem interleave_two_mul (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X)
    (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) (n : ℕ) :
    b₁.interleave b₂ (2 * n) = (b₁ n, 0) := by
  simp [interleave]

/-- At odd indices `2 * n + 1`, `b₁.interleave b₂` evaluates to `(0, b₂ n)`. -/
@[simp, grind =] theorem interleave_two_mul_add_one (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X)
    (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y) (n : ℕ) :
    b₁.interleave b₂ (2 * n + 1) = (0, b₂ n) := by
  simp [interleave]

/-- Interleaving two normalized `ℕ`-indexed unconditional Schauder bases yields a normalized
unconditional Schauder basis of `X × Y`. -/
theorem IsNormalized.interleave {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X}
    {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y} (hb₁ : b₁.IsNormalized) (hb₂ : b₂.IsNormalized) :
    (b₁.interleave b₂).IsNormalized :=
  IsNormalized.reindex (IsNormalized.prod hb₁ hb₂) Equiv.natSumNatEquivNat

end GeneralField

section RCLike

variable {β 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Canonical normalization preserves `nnnormProjBound`. -/
@[simp, grind =] theorem nnnormProjBound_normalize (b : UnconditionalSchauderBasis β 𝕜 X) :
    nnNormProjBound b.normalize = b.nnNormProjBound := b.nnnormProjBound_scale _

/-- Over `ℝ` or `ℂ`, an unconditional Schauder basis `b` of a Banach space `X` is equivalent to
its canonical normalization `b.normalize` if and only if `b` is semi-normalized. -/
theorem isEquivalent_normalize_iff_isSeminormalized [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) : b.IsEquivalent b.normalize ↔ b.IsSeminormalized := by
  constructor
  · intro h
    simpa [h.symm.map_equiv_eq] using b.isNormalized_normalize.isSeminormalized.map h.symm.equiv
  · rintro ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩
    have hu_mem : Memℓp (fun i : β ↦ ((‖b i‖ : ℝ) : 𝕜)⁻¹) ∞ := by
      refine memℓp_infty ⟨δ⁻¹, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
      rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (b.norm_pos i)]; exact inv_anti₀ hδ (hlow i)
    have hv_mem : Memℓp (fun i : β ↦ ((‖b i‖ : ℝ) : 𝕜)) ∞ := by
      refine memℓp_infty ⟨M, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
      rw [RCLike.norm_ofReal, abs_of_pos (b.norm_pos i)]; exact hupp i
    let u : ℓ^∞(β, 𝕜) := ⟨fun i ↦ ((‖b i‖ : ℝ) : 𝕜)⁻¹, hu_mem⟩
    let v : ℓ^∞(β, 𝕜) := ⟨fun i ↦ ((‖b i‖ : ℝ) : 𝕜), hv_mem⟩
    have huv : u * v = 1 := by
      ext i; exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (b.norm_pos i).ne')
    have hvu : v * u = 1 := by
      ext i; exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (b.norm_pos i).ne')
    have hcomp_vu : (b.unconditional_toProjectionFamily.multiplier v).comp
        (b.unconditional_toProjectionFamily.multiplier u) = ContinuousLinearMap.id 𝕜 X := by
      rw [← b.unconditional_toProjectionFamily.multiplier_mul, hvu,
        b.unconditional_toProjectionFamily.multiplier_one]
    have hcomp_uv : (b.unconditional_toProjectionFamily.multiplier u).comp
        (b.unconditional_toProjectionFamily.multiplier v) = ContinuousLinearMap.id 𝕜 X := by
      rw [← b.unconditional_toProjectionFamily.multiplier_mul, huv,
        b.unconditional_toProjectionFamily.multiplier_one]
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
      (b.unconditional_toProjectionFamily.multiplier u)
      (b.unconditional_toProjectionFamily.multiplier v) hcomp_uv hcomp_vu, fun i ↦ ?_⟩
    rw [ContinuousLinearEquiv.coe_ofContinuousLinearMap, b.multiplier_apply_basis,
      GeneralSchauderBasis.normalize_apply]
    rfl

end RCLike

end UnconditionalSchauderBasis

namespace lp

variable {ι 𝕜 : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The canonical unit coordinate basis of `ℓ^p(ι, 𝕜)` (`1 ≤ p < ∞`) is normalized. -/
theorem isNormalized_unconditionalBasis (hp : p ≠ ⊤) :
    (lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).IsNormalized := fun i ↦ by
  simp [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]

/-- The canonical unit coordinate basis of `ℓ^p(ι, 𝕜)` (`1 ≤ p < ∞`) is symmetric. -/
theorem isSymmetric_unconditionalBasis (hp : p ≠ ⊤) :
    (lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).IsSymmetric := by
  intro e
  have hinj1 : (Set.univ : Set ι).InjOn e.symm := fun _ _ _ _ h ↦ e.symm.injective h
  have hinj2 : (Set.univ : Set ι).InjOn e := fun _ _ _ _ h ↦ e.injective h
  have hm1 : ∀ f : ℓ^p(ι, 𝕜), Memℓp (f ∘ e.symm) p := fun f ↦ by
    simpa [Set.indicator_univ] using (lp.memℓp f).indicator_comp hinj1
  have hm2 : ∀ g : ℓ^p(ι, 𝕜), Memℓp (g ∘ e) p := fun g ↦ by
    simpa [Set.indicator_univ] using (lp.memℓp g).indicator_comp hinj2
  let U : ℓ^p(ι, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ι, 𝕜) :=
    { toFun := fun f ↦ ⟨f ∘ e.symm, hm1 f⟩, invFun := fun g ↦ ⟨g ∘ e, hm2 g⟩
      left_inv := fun f ↦ by ext i; simp, right_inv := fun g ↦ by ext j; simp
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl
      norm_map' := fun f ↦ le_antisymm
        (lp.norm_le_of_forall_eq_indicator_comp hinj1 fun j ↦ by simp)
        (lp.norm_le_of_forall_eq_indicator_comp hinj2 fun i ↦ by simp) }
  refine ⟨U.toContinuousLinearEquiv, fun i ↦ ?_⟩
  ext j
  have hU : ∀ (f : ℓ^p(ι, 𝕜)) (k : ι), U.toContinuousLinearEquiv f k = f (e.symm k) :=
    fun _ _ ↦ rfl
  rw [hU]; simp [lp.single_apply, Pi.single_apply, e.symm.injective.eq_iff]

end lp

namespace ZeroAtInftyContinuousMap

variable {ι 𝕜 : Type*} [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [NontriviallyNormedField 𝕜]

/-- The canonical unit coordinate basis of `C₀(ι, 𝕜)` on a discrete index type is normalized. -/
theorem isNormalized_unconditionalBasis :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜)).IsNormalized := fun i ↦ by simp

/-- The canonical unit coordinate basis of `C₀(ι, 𝕜)` on a discrete index type is symmetric. -/
theorem isSymmetric_unconditionalBasis :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜)).IsSymmetric := by
  intro e
  refine ⟨(congrLeft 𝕜 𝕜 e.toHomeomorphOfDiscrete).toContinuousLinearEquiv, fun i ↦ ?_⟩
  simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply, unconditionalBasis_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, congrLeft_single]
  exact congrArg (fun k ↦ single k (1 : 𝕜)) (e.apply_symm_apply i)

end ZeroAtInftyContinuousMap

section Witnesses

/-- **Positive non-vacuity witness.** `ℓ^2(ℕ, ℝ)` admits a normalized unconditional basis. -/
theorem exists_isNormalized_unconditionalBasis_lp_two :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ), b.IsNormalized :=
  ⟨lp.unconditionalBasis ENNReal.ofNat_ne_top,
    lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top⟩

/-- **Negative non-tautology witness.** `ℓ^2(ℕ, ℝ)` admits a non-normalized unconditional basis. -/
theorem exists_not_isNormalized_unconditionalBasis_lp_two :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ), ¬ b.IsNormalized := by
  let e := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  refine ⟨e.scale (c := fun _ ↦ (2 : ℝ)) (fun _ ↦ two_ne_zero), fun hb ↦ ?_⟩
  have h0 := hb 0
  have he0 : ‖e 0‖ = 1 := lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top 0
  rw [GeneralSchauderBasis.scale_apply, norm_smul, Real.norm_ofNat, he0, mul_one] at h0
  norm_num at h0

/-- **Negative non-tautology witness.** `ℓ^2(ℕ, ℝ)` admits a non-semi-normalized unconditional
basis (scaling the `n`-th canonical basis vector by `n + 1`). -/
theorem exists_not_isSeminormalized_unconditionalBasis_lp_two :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ), ¬ b.IsSeminormalized := by
  let e := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top
  have hc : ∀ n : ℕ, ((n : ℝ) + 1) ≠ 0 := fun n ↦ by positivity
  refine ⟨e.scale hc, ?_⟩
  rintro ⟨_, ⟨M, hM⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := hM n
  have hen : ‖e n‖ = 1 := lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top n
  rw [GeneralSchauderBasis.scale_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    hen, mul_one] at hle
  linarith

end Witnesses

namespace NormedSpace

/-- A normed `𝕜`-vector space `X` **has a unique normalized unconditional basis indexed by `β`** if
any two normalized unconditional Schauder bases of `X` indexed by `β` are equivalent. -/
def HasUniqueUnconditionalBasis (β 𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X,
    b₁.IsNormalized → b₂.IsNormalized → b₁.IsEquivalent b₂

/-- A normed `𝕜`-vector space `X` **has a permutatively unique normalized unconditional basis
indexed by `β`** if any two normalized unconditional Schauder bases of `X` indexed by `β` are
permutatively equivalent. -/
def HasPermutativelyUniqueUnconditionalBasis (β 𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X,
    b₁.IsNormalized → b₂.IsNormalized → b₁.IsPermutativelyEquivalent b₂

section GeneralField

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Unfolding characterization of `HasUniqueUnconditionalBasis`: any two normalized unconditional
Schauder bases indexed by `β` are equivalent. -/
theorem hasUniqueUnconditionalBasis_def :
    HasUniqueUnconditionalBasis β 𝕜 X ↔ ∀ b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X,
      b₁.IsNormalized → b₂.IsNormalized → b₁.IsEquivalent b₂ := Iff.rfl

/-- Unfolding characterization of `HasPermutativelyUniqueUnconditionalBasis`: any two normalized
unconditional Schauder bases indexed by `β` are permutatively equivalent. -/
theorem hasPermutativelyUniqueUnconditionalBasis_def :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 X ↔ ∀ b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X,
      b₁.IsNormalized → b₂.IsNormalized → b₁.IsPermutativelyEquivalent b₂ := Iff.rfl

/-- Direct uniqueness of normalized unconditional bases implies permutative uniqueness. -/
theorem HasUniqueUnconditionalBasis.hasPermutativelyUniqueUnconditionalBasis
    (h : HasUniqueUnconditionalBasis β 𝕜 X) : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X :=
  fun b₁ b₂ hb₁ hb₂ ↦ UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
    (h b₁ b₂ hb₁ hb₂)

/-- When `X` admits a normalized symmetric unconditional Schauder basis `u` indexed by `β`, direct
uniqueness and permutative uniqueness of normalized unconditional bases on `X` are equivalent. -/
theorem _root_.UnconditionalSchauderBasis.IsSymmetric.hasUniqueUnconditionalBasis_iff
    {u : UnconditionalSchauderBasis β 𝕜 X} (hu_symm : u.IsSymmetric) (hu_norm : u.IsNormalized) :
    HasUniqueUnconditionalBasis β 𝕜 X ↔ HasPermutativelyUniqueUnconditionalBasis β 𝕜 X := by
  refine ⟨HasUniqueUnconditionalBasis.hasPermutativelyUniqueUnconditionalBasis, fun hperm ↦ ?_⟩
  intro b₁ b₂ hb₁ hb₂
  have h₁ := hu_symm.isEquivalent_iff_isPermutativelyEquivalent.mpr (hperm u b₁ hu_norm hb₁)
  have h₂ := hu_symm.isEquivalent_iff_isPermutativelyEquivalent.mpr (hperm u b₂ hu_norm hb₂)
  exact h₁.symm.trans h₂

end GeneralField

section RCLikeSingle

variable {β 𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over `ℝ` or `ℂ`, in a Banach space with a unique normalized unconditional basis, any two
semi-normalized unconditional Schauder bases are equivalent. -/
theorem HasUniqueUnconditionalBasis.isEquivalent_of_isSeminormalized
    (hX : HasUniqueUnconditionalBasis β 𝕜 X) {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ := by
  have hn₁ := b₁.isEquivalent_normalize_iff_isSeminormalized.mpr hb₁
  have hn₂ := b₂.isEquivalent_normalize_iff_isSeminormalized.mpr hb₂
  exact hn₁.trans ((hX b₁.normalize b₂.normalize
    b₁.isNormalized_normalize b₂.isNormalized_normalize).trans hn₂.symm)

/-- Over `ℝ` or `ℂ`, in a Banach space with a permutatively unique normalized unconditional basis,
any two semi-normalized unconditional Schauder bases are permutatively equivalent. -/
theorem HasPermutativelyUniqueUnconditionalBasis.isPermutativelyEquivalent_of_isSeminormalized
    (hX : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X)
    {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 X}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) :
    b₁.IsPermutativelyEquivalent b₂ := by
  have hn₁ := UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
    (b₁.isEquivalent_normalize_iff_isSeminormalized.mpr hb₁)
  have hn₂ := UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
    (b₂.isEquivalent_normalize_iff_isSeminormalized.mpr hb₂).symm
  exact hn₁.trans ((hX b₁.normalize b₂.normalize
    b₁.isNormalized_normalize b₂.isNormalized_normalize).trans hn₂)

/-- Uniqueness of normalized unconditional bases transfers along any topological linear isomorphism
`e : X ≃L[𝕜] Y` from a Banach space `X` over `ℝ` or `ℂ`. -/
theorem HasUniqueUnconditionalBasis.of_continuousLinearEquiv
    (hX : HasUniqueUnconditionalBasis β 𝕜 X) (e : X ≃L[𝕜] Y) :
    HasUniqueUnconditionalBasis β 𝕜 Y := fun b₁ b₂ hb₁ hb₂ ↦
  (b₁.isEquivalent_map_right e.symm).trans
    ((hX.isEquivalent_of_isSeminormalized
      (hb₁.isSeminormalized.map e.symm) (hb₂.isSeminormalized.map e.symm)).trans
      (b₂.isEquivalent_map_left e.symm))

/-- Permutative uniqueness of normalized unconditional bases transfers along any topological linear
isomorphism `e : X ≃L[𝕜] Y` from a Banach space `X` over `ℝ` or `ℂ`. -/
theorem HasPermutativelyUniqueUnconditionalBasis.of_continuousLinearEquiv
    (hX : HasPermutativelyUniqueUnconditionalBasis β 𝕜 X) (e : X ≃L[𝕜] Y) :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 Y := fun b₁ b₂ hb₁ hb₂ ↦
  (UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
    (b₁.isEquivalent_map_right e.symm)).trans
    ((hX.isPermutativelyEquivalent_of_isSeminormalized
      (hb₁.isSeminormalized.map e.symm) (hb₂.isSeminormalized.map e.symm)).trans
      (UnconditionalSchauderBasis.IsEquivalent.isPermutativelyEquivalent
        (b₂.isEquivalent_map_left e.symm)))

end RCLikeSingle

section RCLikeBoth

variable {β 𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Topological linear isomorphism invariance of `HasUniqueUnconditionalBasis` between Banach
spaces over `ℝ` or `ℂ`. -/
theorem hasUniqueUnconditionalBasis_congr (e : X ≃L[𝕜] Y) :
    HasUniqueUnconditionalBasis β 𝕜 X ↔ HasUniqueUnconditionalBasis β 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Topological linear isomorphism invariance of `HasPermutativelyUniqueUnconditionalBasis`
between Banach spaces over `ℝ` or `ℂ`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_congr (e : X ≃L[𝕜] Y) :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 X ↔
      HasPermutativelyUniqueUnconditionalBasis β 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

end RCLikeBoth

end NormedSpace
