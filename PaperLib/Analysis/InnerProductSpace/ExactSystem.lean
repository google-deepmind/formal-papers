module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Exact Systems, Biorthogonal Duals, and Conditional Hilbert Schauder Bases

Hilbert-space theory of complete families, exact (complete and minimal) families, biorthogonal
pairs, Markushevich bases, generalized and conditional Hilbert Schauder bases along a
`SummationFilter`, dual Schauder basis theorems on `ℕ`, `ℤ`, and unconditional filters, Bari–Riesz
operator characterizations and norm bounds for Riesz bases, and the classical shifted-augment
counterexample in `ℓ²(ℕ, ℂ)` separating exact systems from Markushevich and conditional Schauder
bases over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- Completeness, exactness, biorthogonality, and Markushevich bases (`InnerProductSpace`):
  `IsCompleteFamily`, `isCompleteFamily_def`, `isCompleteFamily_iff`,
  `isCompleteFamily_iff_topologicalClosure_eq_top`, `isCompleteFamily_comp_equiv_iff`,
  `IsCompleteFamily.map_continuousLinearEquiv`, `isCompleteFamily_map_continuousLinearEquiv_iff`,
  `IsCompleteFamily.of_subset`, `isCompleteFamily_iff_forall_inner_eq_zero`,
  `isCompleteFamily_iff_forall_inner_right_eq_zero`, `IsMinimalFamily.map_continuousLinearEquiv`,
  `isMinimalFamily_map_continuousLinearEquiv_iff`, `IsExactFamily`, `isExactFamily_def`,
  `isExactFamily_iff`, `IsExactFamily.isCompleteFamily`, `IsExactFamily.isMinimalFamily`,
  `isExactFamily_comp_equiv_iff`, `IsExactFamily.map_continuousLinearEquiv`,
  `isExactFamily_map_continuousLinearEquiv_iff`, `IsBiorthogonal`, `isBiorthogonal_def`,
  `isBiorthogonal_iff`, `isBiorthogonal_iff_ite`, `IsBiorthogonal.symm`,
  `IsBiorthogonal.inner_self`, `IsBiorthogonal.inner_ne`, `IsBiorthogonal.one_le_norm_mul_norm`,
  `IsBiorthogonal.isMinimalFamily`, `isMinimalFamily_iff_exists_isBiorthogonal`,
  `IsCompleteFamily.eq_of_isBiorthogonal`, `IsExactFamily.existsUnique_isBiorthogonal`,
  `IsExactFamily.biorthogonalDual`, `IsExactFamily.isBiorthogonal_biorthogonalDual`,
  `IsExactFamily.eq_biorthogonalDual_of_isBiorthogonal`, `IsMarkushevichBasis`,
  `isMarkushevichBasis_def`, `isMarkushevichBasis_iff`,
  `IsExactFamily.isMarkushevichBasis_iff_isExactFamily_biorthogonalDual`,
  `IsExactFamily.isMarkushevichBasis_iff_isCompleteFamily_biorthogonalDual`.
- Generalized Hilbert Schauder bases, dual Schauder bases, bridges, and term decay
  (`InnerProductSpace`, `HilbertBasis`):
  `IsHilbertSchauderBasis`, `isHilbertSchauderBasis_def`, `isHilbertSchauderBasis_iff`,
  `IsHilbertSchauderBasis.isExactFamily`, `IsHilbertSchauderBasis.existsUnique_hasSum`,
  `IsBiorthogonal.eq_inner_of_hasSum`, `IsHilbertSchauderBasis.hasSum_inner_biorthogonal`,
  `IsHilbertSchauderBasis.hasSum_inner_biorthogonalDual`,
  `IsHilbertSchauderBasis.isMarkushevichBasis`,
  `isHilbertSchauderBasis_iff_exists_generalSchauderBasis`, `IsDualHilbertSchauderBasis`,
  `isDualHilbertSchauderBasis_def`, `isDualHilbertSchauderBasis_iff`,
  `IsDualHilbertSchauderBasis.isBiorthogonal`,
  `IsDualHilbertSchauderBasis.isHilbertSchauderBasis`,
  `IsDualHilbertSchauderBasis.hasSum_inner`,
  `IsHilbertSchauderBasis.isDualHilbertSchauderBasis_nat`,
  `IsHilbertSchauderBasis.hasSum_dual_nat`,
  `IsHilbertSchauderBasis.isDualHilbertSchauderBasis_int`,
  `IsHilbertSchauderBasis.hasSum_dual_int`,
  `IsHilbertSchauderBasis.isDualHilbertSchauderBasis_unconditional`,
  `Orthonormal.isBiorthogonal_self`, `HilbertBasis.isHilbertSchauderBasis`,
  `HilbertBasis.isDualHilbertSchauderBasis_self`, `IsRieszBasis.isBiorthogonal_dualFamily`,
  `IsRieszBasis.isRieszBasis_dualFamily`, `IsRieszBasis.isHilbertSchauderBasis`,
  `IsRieszBasis.isDualHilbertSchauderBasis_dualFamily`,
  `IsHilbertSchauderBasis.tendsto_norm_inner_mul_norm_nat`,
  `IsHilbertSchauderBasis.tendsto_norm_inner_mul_norm_comap_int`.
- Riesz basis operator characterization and norm bounds (`InnerProductSpace`):
  `IsRieszBasis.map_continuousLinearEquiv`, `exists_isRieszBasis_iff_exists_hilbertBasis_equiv`,
  `exists_isRieszBasis_iff_exists_hilbertBasis_bijective`, `IsRieszSequence.sqrt_le_norm`,
  `IsRieszSequence.norm_le_sqrt`, `IsRieszBasis.exists_pos_lt_norm_lt`,
  `IsRieszBasis.tendsto_norm_inner_mul_norm_cofinite`.
- Benchmark witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` (`InnerProductSpace`):
  `shiftedAugmentFamily`, `shiftedAugmentFamily_def`, `shiftedAugmentFamily_apply`,
  `shiftedDualFamily`, `shiftedDualFamily_def`, `shiftedDualFamily_apply`,
  `isBiorthogonal_shiftedAugmentFamily`, `isCompleteFamily_shiftedAugmentFamily`,
  `isExactFamily_shiftedAugmentFamily`, `not_isCompleteFamily_shiftedDualFamily`,
  `not_isMarkushevichBasis_shiftedAugmentFamily`,
  `not_isHilbertSchauderBasis_shiftedAugmentFamily`.

## References

* Elias Zikkos, *On exact systems $\{t^{\alpha}\cdot e^{2\pi i nt}\}_{n\in\mathbb{Z}\setminus
  A}$ in $L^2 (0,1)$ which are not Schauder Bases and their generalizations*, arXiv:2406.14260
  (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Completeness, exactness, biorthogonality, and Markushevich bases -/

section CompleteExactBiorthogonal

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is complete (fundamental) if its `𝕜`-linear span is
norm-dense in `H`. -/
def IsCompleteFamily (v : ι → H) : Prop :=
  Dense (Submodule.span 𝕜 (Set.range v) : Set H)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsCompleteFamily`. -/
theorem isCompleteFamily_def (v : ι → H) :
    IsCompleteFamily 𝕜 v = Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by rfl

/-- Characterization of `InnerProductSpace.IsCompleteFamily` via norm density of the span. -/
@[simp, grind =]
theorem isCompleteFamily_iff {v : ι → H} :
    IsCompleteFamily 𝕜 v ↔ Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by rfl

/-- A family `v : ι → H` is complete if and only if the topological closure of its `𝕜`-linear span
is `⊤`. -/
theorem isCompleteFamily_iff_topologicalClosure_eq_top {v : ι → H} :
    IsCompleteFamily 𝕜 v ↔ (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top

/-- Equivalence of `IsCompleteFamily` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isCompleteFamily_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsCompleteFamily 𝕜 (v ∘ σ) ↔ IsCompleteFamily 𝕜 v := by
  rw [isCompleteFamily_iff, isCompleteFamily_iff, σ.surjective.range_comp]

/-- Transport of `IsCompleteFamily` along a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem IsCompleteFamily.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (hv : IsCompleteFamily 𝕜 v) (e : H ≃L[𝕜] H') :
    IsCompleteFamily 𝕜 (fun i ↦ e (v i)) := by
  rw [isCompleteFamily_iff] at hv ⊢
  have himg : (Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) : Set H') =
      e.toHomeomorph '' (Submodule.span 𝕜 (Set.range v) : Set H) := by
    have hmap : Submodule.map e.toLinearEquiv.toLinearMap (Submodule.span 𝕜 (Set.range v)) =
        Submodule.span 𝕜 (Set.range fun i ↦ e (v i)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]; rfl
  rw [himg]
  exact e.toHomeomorph.surjective.denseRange.dense_image e.continuous hv

/-- Invariance of `IsCompleteFamily` under a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem isCompleteFamily_map_continuousLinearEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃L[𝕜] H') :
    IsCompleteFamily 𝕜 (fun i ↦ e (v i)) ↔ IsCompleteFamily 𝕜 v :=
  ⟨fun h ↦ by simpa using h.map_continuousLinearEquiv e.symm,
    fun h ↦ h.map_continuousLinearEquiv e⟩

/-- Subset monotonicity of `IsCompleteFamily`: enlarging the index subset `s ⊆ t` preserves
completeness of the restricted family. -/
theorem IsCompleteFamily.of_subset {α : Type*} {f : α → H} {s t : Set α}
    (hs : IsCompleteFamily 𝕜 (fun i : ↥s ↦ f i.val)) (hst : s ⊆ t) :
    IsCompleteFamily 𝕜 (fun i : ↥t ↦ f i.val) := by
  rw [isCompleteFamily_iff] at hs ⊢
  have hsub : Set.range (fun i : ↥s ↦ f i.val) ⊆ Set.range (fun i : ↥t ↦ f i.val) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, hst i.property⟩, rfl⟩
  exact hs.mono (Submodule.span_mono hsub)

/-- Transport of `IsMinimalFamily` along a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem IsMinimalFamily.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (hm : IsMinimalFamily 𝕜 v) (e : H ≃L[𝕜] H') :
    IsMinimalFamily 𝕜 (fun i ↦ e (v i)) := by
  rw [isMinimalFamily_iff] at hm ⊢
  intro i hmem
  have hpre : e.toHomeomorph ⁻¹'
      (Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j : ι | j ≠ i}) : Set H') =
      (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe, ContinuousLinearEquiv.coe_toHomeomorph]
    have hmap : Submodule.map e.toLinearEquiv.toLinearMap (Submodule.span 𝕜 (v '' {j | j ≠ i})) =
        Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j | j ≠ i}) := by
      rw [Submodule.map_span, ← Set.image_comp]; rfl
    rw [← hmap, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hcl : e.toHomeomorph ⁻¹'
      closure (Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j : ι | j ≠ i}) : Set H') =
      closure (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) := by
    rw [e.toHomeomorph.preimage_closure, hpre]
  have hvi : v i ∈ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, ← hcl]
    simpa only [mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] using hmem
  exact hm i hvi

/-- Invariance of `IsMinimalFamily` under a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem isMinimalFamily_map_continuousLinearEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃L[𝕜] H') :
    IsMinimalFamily 𝕜 (fun i ↦ e (v i)) ↔ IsMinimalFamily 𝕜 v :=
  ⟨fun h ↦ by simpa using h.map_continuousLinearEquiv e.symm,
    fun h ↦ h.map_continuousLinearEquiv e⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is exact if it is both complete and minimal in `H`. -/
def IsExactFamily (v : ι → H) : Prop :=
  IsCompleteFamily 𝕜 v ∧ IsMinimalFamily 𝕜 v

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsExactFamily`. -/
theorem isExactFamily_def (v : ι → H) :
    IsExactFamily 𝕜 v = (IsCompleteFamily 𝕜 v ∧ IsMinimalFamily 𝕜 v) := by rfl

/-- Characterization of `InnerProductSpace.IsExactFamily`. -/
@[simp, grind =]
theorem isExactFamily_iff {v : ι → H} :
    IsExactFamily 𝕜 v ↔ IsCompleteFamily 𝕜 v ∧ IsMinimalFamily 𝕜 v := by rfl

/-- Completeness projection for `InnerProductSpace.IsExactFamily`. -/
theorem IsExactFamily.isCompleteFamily {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    IsCompleteFamily 𝕜 v := hv.1

/-- Minimality projection for `InnerProductSpace.IsExactFamily`. -/
theorem IsExactFamily.isMinimalFamily {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    IsMinimalFamily 𝕜 v := hv.2

/-- Equivalence of `IsExactFamily` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isExactFamily_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsExactFamily 𝕜 (v ∘ σ) ↔ IsExactFamily 𝕜 v := by
  rw [isExactFamily_iff, isExactFamily_iff, isCompleteFamily_comp_equiv_iff,
    isMinimalFamily_comp_equiv_iff]

/-- Transport of `IsExactFamily` along a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem IsExactFamily.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (hv : IsExactFamily 𝕜 v) (e : H ≃L[𝕜] H') :
    IsExactFamily 𝕜 (fun i ↦ e (v i)) :=
  ⟨hv.1.map_continuousLinearEquiv e, hv.2.map_continuousLinearEquiv e⟩

/-- Invariance of `IsExactFamily` under a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem isExactFamily_map_continuousLinearEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃L[𝕜] H') :
    IsExactFamily 𝕜 (fun i ↦ e (v i)) ↔ IsExactFamily 𝕜 v :=
  ⟨fun h ↦ by simpa using h.map_continuousLinearEquiv e.symm,
    fun h ↦ h.map_continuousLinearEquiv e⟩

variable (𝕜) in
/-- Indexed families `v, g : ι → H` over `𝕜` are biorthogonal if `⟪v i, g j⟫_𝕜 = 1` when `i = j`
and `⟪v i, g j⟫_𝕜 = 0` when `i ≠ j`. -/
def IsBiorthogonal (v g : ι → H) : Prop :=
  ∀ i j : ι, ⟪v i, g j⟫_𝕜 = @ite _ (i = j) (Classical.propDecidable _) 1 0

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsBiorthogonal`. -/
theorem isBiorthogonal_def (v g : ι → H) :
    IsBiorthogonal 𝕜 v g =
      ∀ i j : ι, ⟪v i, g j⟫_𝕜 = @ite _ (i = j) (Classical.propDecidable _) 1 0 := by rfl

/-- Characterization of `InnerProductSpace.IsBiorthogonal`. -/
@[simp, grind =]
theorem isBiorthogonal_iff {v g : ι → H} :
    IsBiorthogonal 𝕜 v g ↔
      ∀ i j : ι, ⟪v i, g j⟫_𝕜 = @ite _ (i = j) (Classical.propDecidable _) 1 0 := by rfl

/-- Characterization of `InnerProductSpace.IsBiorthogonal` using a `[DecidableEq ι]` instance. -/
theorem isBiorthogonal_iff_ite [DecidableEq ι] {v g : ι → H} :
    IsBiorthogonal 𝕜 v g ↔ ∀ i j : ι, ⟪v i, g j⟫_𝕜 = if i = j then 1 else 0 := by
  rw [isBiorthogonal_iff]
  refine forall₂_congr fun i j ↦ ?_
  split_ifs <;> rfl

/-- Diagonal pairing `⟪v i, g i⟫_𝕜 = 1` of a biorthogonal pair. -/
theorem IsBiorthogonal.inner_self {v g : ι → H} (h : IsBiorthogonal 𝕜 v g) (i : ι) :
    ⟪v i, g i⟫_𝕜 = 1 := by
  simpa using isBiorthogonal_iff.mp h i i

/-- Off-diagonal pairing `⟪v i, g j⟫_𝕜 = 0` (`i ≠ j`) of a biorthogonal pair. -/
theorem IsBiorthogonal.inner_ne {v g : ι → H} (h : IsBiorthogonal 𝕜 v g) {i j : ι}
    (hij : i ≠ j) : ⟪v i, g j⟫_𝕜 = 0 := by
  have hval := isBiorthogonal_iff.mp h i j
  split_ifs at hval with h'
  · exact (hij h').elim
  · exact hval

/-- Symmetry of Hilbert-space biorthogonality: if `(v, g)` is biorthogonal, so is `(g, v)`. -/
theorem IsBiorthogonal.symm {v g : ι → H} (h : IsBiorthogonal 𝕜 v g) :
    IsBiorthogonal 𝕜 g v := by
  rw [isBiorthogonal_iff]
  intro i j
  rw [← inner_conj_symm]
  split_ifs with hij
  · subst hij; rw [h.inner_self, map_one]
  · rw [h.inner_ne (Ne.symm hij), map_zero]

/-- Cauchy–Schwarz lower product bound `1 ≤ ‖v i‖ * ‖g i‖` for a biorthogonal pair. -/
theorem IsBiorthogonal.one_le_norm_mul_norm {v g : ι → H} (h : IsBiorthogonal 𝕜 v g) (i : ι) :
    1 ≤ ‖v i‖ * ‖g i‖ := by
  calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖⟪v i, g i⟫_𝕜‖ := by rw [h.inner_self]
    _ ≤ ‖v i‖ * ‖g i‖ := norm_inner_le_norm (v i) (g i)

/-- Every family admitting a biorthogonal partner in an inner product space is minimal. -/
theorem IsBiorthogonal.isMinimalFamily {v g : ι → H} (h : IsBiorthogonal 𝕜 v g) :
    IsMinimalFamily 𝕜 v := by
  rw [isMinimalFamily_iff]
  intro i hmem
  have hclosed : IsClosed {x : H | ⟪x, g i⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) ⊆ {x : H | ⟪x, g i⟫_𝕜 = 0} := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change ⟪a, g i⟫_𝕜 = 0 at ha; change ⟪b, g i⟫_𝕜 = 0 at hb
        change ⟪a + b, g i⟫_𝕜 = 0; rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        change ⟪a, g i⟫_𝕜 = 0 at ha; change ⟪c • a, g i⟫_𝕜 = 0
        rw [inner_smul_left, ha, mul_zero]) hx
    rintro _ ⟨j, hj, rfl⟩
    exact h.inner_ne hj
  exact one_ne_zero ((h.inner_self i).symm.trans (closure_minimal hsub hclosed hmem))

/-- Every orthonormal family in an inner product space is biorthogonal to itself. -/
theorem _root_.Orthonormal.isBiorthogonal_self {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsBiorthogonal 𝕜 v v := by
  classical
  rw [isBiorthogonal_iff_ite]
  exact orthonormal_iff_ite.mp hv

variable (𝕜) in
/-- An indexed family `v : ι → H` is a Markushevich basis of `H` if `v` is exact and admits a
biorthogonal dual family `g : ι → H` that is also exact in `H`. -/
def IsMarkushevichBasis (v : ι → H) : Prop :=
  IsExactFamily 𝕜 v ∧ ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ IsExactFamily 𝕜 g

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsMarkushevichBasis`. -/
theorem isMarkushevichBasis_def (v : ι → H) :
    IsMarkushevichBasis 𝕜 v =
      (IsExactFamily 𝕜 v ∧ ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ IsExactFamily 𝕜 g) := by rfl

/-- Characterization of `InnerProductSpace.IsMarkushevichBasis`. -/
@[simp, grind =]
theorem isMarkushevichBasis_iff {v : ι → H} :
    IsMarkushevichBasis 𝕜 v ↔
      IsExactFamily 𝕜 v ∧ ∃ g : ι → H, IsBiorthogonal 𝕜 v g ∧ IsExactFamily 𝕜 g := by rfl

private lemma mem_topologicalClosure_span_range_orthogonal_iff {v : ι → H} {x : H} :
    x ∈ ((Submodule.span 𝕜 (Set.range v)).topologicalClosure)ᗮ ↔ ∀ i : ι, ⟪v i, x⟫_𝕜 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx i ↦ hx (v i) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)),
    fun hx y hy ↦ ?_⟩
  have hclosed : IsClosed {z : H | ⟪z, x⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (Submodule.span 𝕜 (Set.range v) : Set H) ⊆ {z : H | ⟪z, x⟫_𝕜 = 0} := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change ⟪a, x⟫_𝕜 = 0 at ha; change ⟪b, x⟫_𝕜 = 0 at hb
        change ⟪a + b, x⟫_𝕜 = 0; rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        change ⟪a, x⟫_𝕜 = 0 at ha; change ⟪c • a, x⟫_𝕜 = 0
        rw [inner_smul_left, ha, mul_zero]) hz
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact closure_minimal hsub hclosed hy

end CompleteExactBiorthogonal

/-! ### Orthogonal-annihilator completeness, biorthogonal existence, and dual uniqueness -/

section CompleteSpaceBiorthogonal

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- In a complete Hilbert space, a family `v : ι → H` is complete if and only if every vector
orthogonal on the right to all `v i` vanishes. -/
theorem isCompleteFamily_iff_forall_inner_eq_zero {v : ι → H} :
    IsCompleteFamily 𝕜 v ↔ ∀ x : H, (∀ i : ι, ⟪v i, x⟫_𝕜 = 0) → x = 0 := by
  rw [isCompleteFamily_iff_topologicalClosure_eq_top]
  set V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨fun htop x hx ↦ ?_, fun hzero ↦ ?_⟩
  · have hmem : x ∈ Vᗮ := mem_topologicalClosure_span_range_orthogonal_iff.mpr hx
    rw [htop, Submodule.top_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mp hmem
  · have hbot : Vᗮ = ⊥ := eq_bot_iff.mpr fun x hx ↦
      (Submodule.mem_bot 𝕜).mpr (hzero x (mem_topologicalClosure_span_range_orthogonal_iff.mp hx))
    calc V = Vᗮᗮ := V.orthogonal_orthogonal.symm
      _ = (⊥ : Submodule 𝕜 H)ᗮ := by rw [hbot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- In a complete Hilbert space, a family `v : ι → H` is complete if and only if every vector
orthogonal on the left to all `v i` vanishes. -/
theorem isCompleteFamily_iff_forall_inner_right_eq_zero {v : ι → H} :
    IsCompleteFamily 𝕜 v ↔ ∀ x : H, (∀ i : ι, ⟪x, v i⟫_𝕜 = 0) → x = 0 := by
  rw [isCompleteFamily_iff_forall_inner_eq_zero]
  exact forall_congr' fun x ↦ imp_congr_left (forall_congr' fun i ↦ inner_eq_zero_symm)

/-- In a complete Hilbert space, a family `v : ι → H` is minimal if and only if it admits a
biorthogonal family `g : ι → H`. -/
theorem isMinimalFamily_iff_exists_isBiorthogonal {v : ι → H} :
    IsMinimalFamily 𝕜 v ↔ ∃ g : ι → H, IsBiorthogonal 𝕜 v g := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hg⟩ ↦ hg.isMinimalFamily⟩
  let K : ι → Submodule 𝕜 H :=
    fun i ↦ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure
  have : ∀ i : ι, CompleteSpace (K i) := fun i ↦
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : ι → H := fun i ↦ v i - (K i).starProjection (v i)
  refine ⟨fun i ↦ (⟪v i, w i⟫_𝕜)⁻¹ • w i, isBiorthogonal_iff.mpr fun j i ↦ ?_⟩
  have hw_orth : w i ∈ (K i)ᗮ := (K i).sub_starProjection_mem_orthogonal (v i)
  split_ifs with hji
  · subst hji
    have hw_ne : w j ≠ 0 := fun h0 ↦
      (isMinimalFamily_iff.mp hm) j (sub_eq_zero.mp h0 ▸ (K j).starProjection_apply_mem (v j))
    have hvw : ⟪v j, w j⟫_𝕜 = ⟪w j, w j⟫_𝕜 := by
      have hp : ⟪(K j).starProjection (v j), w j⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal (K j) (w j)).mp hw_orth _ ((K j).starProjection_apply_mem (v j))
      calc ⟪v j, w j⟫_𝕜 = ⟪(K j).starProjection (v j) + w j, w j⟫_𝕜 := by simp [w]
        _ = ⟪(K j).starProjection (v j), w j⟫_𝕜 + ⟪w j, w j⟫_𝕜 := inner_add_left _ _ _
        _ = ⟪w j, w j⟫_𝕜 := by rw [hp, zero_add]
    have hne : ⟪v j, w j⟫_𝕜 ≠ 0 := hvw ▸ inner_self_ne_zero.mpr hw_ne
    rw [inner_smul_right, inv_mul_cancel₀ hne]
  · have hvj : v j ∈ K i := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hji, rfl⟩)
    have h0 : ⟪v j, w i⟫_𝕜 = 0 := (Submodule.mem_orthogonal (K i) (w i)).mp hw_orth (v j) hvj
    rw [inner_smul_right, h0, mul_zero]

/-- Uniqueness of the biorthogonal partner of a complete family in a complete Hilbert space. -/
theorem IsCompleteFamily.eq_of_isBiorthogonal {v g₁ g₂ : ι → H} (hc : IsCompleteFamily 𝕜 v)
    (hg₁ : IsBiorthogonal 𝕜 v g₁) (hg₂ : IsBiorthogonal 𝕜 v g₂) : g₁ = g₂ := by
  funext j
  refine sub_eq_zero.mp (isCompleteFamily_iff_forall_inner_eq_zero.mp hc (g₁ j - g₂ j) fun i ↦ ?_)
  rw [inner_sub_right, isBiorthogonal_iff.mp hg₁ i j, isBiorthogonal_iff.mp hg₂ i j, sub_self]

/-- Every exact family in a complete Hilbert space admits a unique biorthogonal dual family. -/
theorem IsExactFamily.existsUnique_isBiorthogonal {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    ∃! g : ι → H, IsBiorthogonal 𝕜 v g := by
  obtain ⟨g, hg⟩ := isMinimalFamily_iff_exists_isBiorthogonal.mp hv.2
  exact ⟨g, hg, fun g' hg' ↦ hv.1.eq_of_isBiorthogonal hg' hg⟩

/-- The unique biorthogonal dual family `v^* : ι → H` of an exact family `v` in a complete Hilbert
space. -/
def IsExactFamily.biorthogonalDual {v : ι → H} (hv : IsExactFamily 𝕜 v) : ι → H :=
  hv.existsUnique_isBiorthogonal.choose

/-- Biorthogonality of an exact family `v` and its canonical biorthogonal dual
`hv.biorthogonalDual`. -/
theorem IsExactFamily.isBiorthogonal_biorthogonalDual {v : ι → H} (hv : IsExactFamily 𝕜 v) :
    IsBiorthogonal 𝕜 v hv.biorthogonalDual :=
  hv.existsUnique_isBiorthogonal.choose_spec.1

/-- Any family biorthogonal to an exact family `v` in a complete Hilbert space coincides with
`hv.biorthogonalDual`. -/
theorem IsExactFamily.eq_biorthogonalDual_of_isBiorthogonal {v g : ι → H}
    (hv : IsExactFamily 𝕜 v) (hg : IsBiorthogonal 𝕜 v g) : g = hv.biorthogonalDual :=
  hv.existsUnique_isBiorthogonal.choose_spec.2 g hg

/-- In a complete Hilbert space, an exact family `v` is a Markushevich basis if and only if its
unique biorthogonal dual `hv.biorthogonalDual` is an exact family. -/
theorem IsExactFamily.isMarkushevichBasis_iff_isExactFamily_biorthogonalDual {v : ι → H}
    (hv : IsExactFamily 𝕜 v) :
    IsMarkushevichBasis 𝕜 v ↔ IsExactFamily 𝕜 hv.biorthogonalDual :=
  ⟨fun ⟨_, _, hbio, hg⟩ ↦ hv.eq_biorthogonalDual_of_isBiorthogonal hbio ▸ hg,
    fun hdual ↦ ⟨hv, hv.biorthogonalDual, hv.isBiorthogonal_biorthogonalDual, hdual⟩⟩

/-- In a complete Hilbert space, an exact family `v` is a Markushevich basis if and only if its
unique biorthogonal dual `hv.biorthogonalDual` is complete in `H`. -/
theorem IsExactFamily.isMarkushevichBasis_iff_isCompleteFamily_biorthogonalDual {v : ι → H}
    (hv : IsExactFamily 𝕜 v) :
    IsMarkushevichBasis 𝕜 v ↔ IsCompleteFamily 𝕜 hv.biorthogonalDual := by
  rw [hv.isMarkushevichBasis_iff_isExactFamily_biorthogonalDual, isExactFamily_iff,
    and_iff_left hv.isBiorthogonal_biorthogonalDual.symm.isMinimalFamily]

end CompleteSpaceBiorthogonal

/-! ### Hilbert Schauder bases and dual Schauder bases along `SummationFilter` -/

section HilbertSchauderBasisDefs

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` is a Hilbert Schauder basis of `H` along `L : SummationFilter ι`
if `v` is exact and every `x : H` admits a unique scalar family `d : ι → 𝕜` such that
`HasSum (fun i ↦ d i • v i) x L`. -/
def IsHilbertSchauderBasis (L : SummationFilter ι) (v : ι → H) : Prop :=
  IsExactFamily 𝕜 v ∧ ∀ x : H, ∃! d : ι → 𝕜, HasSum (fun i ↦ d i • v i) x L

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsHilbertSchauderBasis`. -/
theorem isHilbertSchauderBasis_def (L : SummationFilter ι) (v : ι → H) :
    IsHilbertSchauderBasis 𝕜 L v =
      (IsExactFamily 𝕜 v ∧ ∀ x : H, ∃! d : ι → 𝕜, HasSum (fun i ↦ d i • v i) x L) := by rfl

/-- Characterization of `InnerProductSpace.IsHilbertSchauderBasis`. -/
@[simp, grind =]
theorem isHilbertSchauderBasis_iff {L : SummationFilter ι} {v : ι → H} :
    IsHilbertSchauderBasis 𝕜 L v ↔
      IsExactFamily 𝕜 v ∧ ∀ x : H, ∃! d : ι → 𝕜, HasSum (fun i ↦ d i • v i) x L := by rfl

/-- Exactness projection for `InnerProductSpace.IsHilbertSchauderBasis`. -/
theorem IsHilbertSchauderBasis.isExactFamily {L : SummationFilter ι} {v : ι → H}
    (hb : IsHilbertSchauderBasis 𝕜 L v) : IsExactFamily 𝕜 v := hb.1

/-- Unique-expansion projection for `InnerProductSpace.IsHilbertSchauderBasis`. -/
theorem IsHilbertSchauderBasis.existsUnique_hasSum {L : SummationFilter ι} {v : ι → H}
    (hb : IsHilbertSchauderBasis 𝕜 L v) (x : H) :
    ∃! d : ι → 𝕜, HasSum (fun i ↦ d i • v i) x L := hb.2 x

variable (𝕜) in
/-- Families `v, g : ι → H` form a dual Hilbert Schauder basis pair along `L : SummationFilter ι`
if `(v, g)` is biorthogonal and `g` is a Hilbert Schauder basis of `H` along `L`. -/
def IsDualHilbertSchauderBasis (L : SummationFilter ι) (v g : ι → H) : Prop :=
  IsBiorthogonal 𝕜 v g ∧ IsHilbertSchauderBasis 𝕜 L g

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsDualHilbertSchauderBasis`. -/
theorem isDualHilbertSchauderBasis_def (L : SummationFilter ι) (v g : ι → H) :
    IsDualHilbertSchauderBasis 𝕜 L v g =
      (IsBiorthogonal 𝕜 v g ∧ IsHilbertSchauderBasis 𝕜 L g) := by rfl

/-- Characterization of `InnerProductSpace.IsDualHilbertSchauderBasis`. -/
@[simp, grind =]
theorem isDualHilbertSchauderBasis_iff {L : SummationFilter ι} {v g : ι → H} :
    IsDualHilbertSchauderBasis 𝕜 L v g ↔
      IsBiorthogonal 𝕜 v g ∧ IsHilbertSchauderBasis 𝕜 L g := by rfl

/-- Biorthogonality projection for `InnerProductSpace.IsDualHilbertSchauderBasis`. -/
theorem IsDualHilbertSchauderBasis.isBiorthogonal {L : SummationFilter ι} {v g : ι → H}
    (hd : IsDualHilbertSchauderBasis 𝕜 L v g) : IsBiorthogonal 𝕜 v g := hd.1

/-- Dual Schauder basis projection for `InnerProductSpace.IsDualHilbertSchauderBasis`. -/
theorem IsDualHilbertSchauderBasis.isHilbertSchauderBasis {L : SummationFilter ι} {v g : ι → H}
    (hd : IsDualHilbertSchauderBasis 𝕜 L v g) : IsHilbertSchauderBasis 𝕜 L g := hd.2

/-- Biorthogonal coefficient recovery along any nontrivial `SummationFilter` below `atTop`: if
`(v, g)` is biorthogonal and `HasSum (fun j ↦ d j • v j) x L`, then `d i = ⟪g i, x⟫_𝕜`. -/
theorem IsBiorthogonal.eq_inner_of_hasSum {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    {v g : ι → H} (hbio : IsBiorthogonal 𝕜 v g) {d : ι → 𝕜} {x : H}
    (hd : HasSum (fun j ↦ d j • v j) x L) (i : ι) : d i = ⟪g i, x⟫_𝕜 := by
  classical
  have hmap : HasSum (fun j ↦ innerSL 𝕜 (g i) (d j • v j)) ⟪g i, x⟫_𝕜 L :=
    hd.mapL (innerSL 𝕜 (g i))
  have hsingle : (fun j ↦ innerSL 𝕜 (g i) (d j • v j)) = Pi.single i (d i) := by
    ext j
    simp only [innerSL_apply_apply, inner_smul_right, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp [hbio.symm.inner_self]
    · simp [hbio.symm.inner_ne (Ne.symm hji), hji]
  rw [hsingle] at hmap
  have hpi : HasSum (Pi.single i (d i)) (d i) L :=
    (hasSum_pi_single i (d i)).mono_left SummationFilter.le_atTop
  exact hpi.unique hmap

/-- Canonical series expansion `HasSum (fun i ↦ ⟪g i, x⟫_𝕜 • v i) x L` for a Hilbert Schauder
basis `v` along `L` with biorthogonal family `g`. -/
theorem IsHilbertSchauderBasis.hasSum_inner_biorthogonal {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] {v g : ι → H} (hb : IsHilbertSchauderBasis 𝕜 L v) (hbio : IsBiorthogonal 𝕜 v g)
    (x : H) : HasSum (fun i ↦ ⟪g i, x⟫_𝕜 • v i) x L := by
  obtain ⟨d, hd, _⟩ := hb.2 x
  have hcoeff : d = fun i ↦ ⟪g i, x⟫_𝕜 := funext (hbio.eq_inner_of_hasSum hd)
  rwa [hcoeff] at hd

/-- Dual expansion `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x L` for a dual Hilbert Schauder basis
pair `(v, g)`. -/
theorem IsDualHilbertSchauderBasis.hasSum_inner {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    {v g : ι → H} (hd : IsDualHilbertSchauderBasis 𝕜 L v g) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x L :=
  hd.2.hasSum_inner_biorthogonal hd.1.symm x

/-- Every `HilbertBasis` is a Hilbert Schauder basis along any nontrivial summation filter below
`atTop`. -/
theorem _root_.HilbertBasis.isHilbertSchauderBasis {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    (b : HilbertBasis ι 𝕜 H) : IsHilbertSchauderBasis 𝕜 L b := by
  have hbio : IsBiorthogonal 𝕜 b b := b.orthonormal.isBiorthogonal_self
  refine ⟨⟨isCompleteFamily_iff_topologicalClosure_eq_top.mpr b.dense_span,
    b.orthonormal.isMinimalFamily⟩, fun x ↦ ?_⟩
  have hexp : HasSum (fun i ↦ b.repr x i • b i) x L :=
    (b.hasSum_repr x).mono_left SummationFilter.le_atTop
  refine ⟨fun i ↦ ⟪b i, x⟫_𝕜, ?_, fun d hd ↦ funext (hbio.eq_inner_of_hasSum hd)⟩
  simpa only [b.repr_apply_apply] using hexp

/-- Every `HilbertBasis` forms a self-dual Hilbert Schauder basis pair `(b, b)` along any
nontrivial summation filter below `atTop`. -/
theorem _root_.HilbertBasis.isDualHilbertSchauderBasis_self {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] (b : HilbertBasis ι 𝕜 H) : IsDualHilbertSchauderBasis 𝕜 L b b :=
  ⟨b.orthonormal.isBiorthogonal_self, b.isHilbertSchauderBasis⟩

/-- General-term norm decay `‖⟪g k, x⟫_𝕜‖ * ‖v k‖ → 0` as `k → ∞` for a conditional Hilbert
Schauder basis `v : ℕ → H` and biorthogonal partner `g`. -/
theorem IsHilbertSchauderBasis.tendsto_norm_inner_mul_norm_nat {v g : ℕ → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v)
    (hbio : IsBiorthogonal 𝕜 v g) (x : H) :
    Tendsto (fun k : ℕ ↦ ‖⟪g k, x⟫_𝕜‖ * ‖v k‖) atTop (𝓝 0) := by
  have hsum : HasSum (fun k : ℕ ↦ ⟪g k, x⟫_𝕜 • v k) x (SummationFilter.conditional ℕ) :=
    hb.hasSum_inner_biorthogonal hbio x
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hsum
  have hdiff : Tendsto (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), ⟪g i, x⟫_𝕜 • v i) -
        ∑ i ∈ Finset.range k, ⟪g i, x⟫_𝕜 • v i) atTop (𝓝 (x - x)) :=
    (hsum.comp (tendsto_add_atTop_nat 1)).sub hsum
  have hterm : Tendsto (fun k : ℕ ↦ ⟪g k, x⟫_𝕜 • v k) atTop (𝓝 0) := by
    simpa only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hdiff
  simpa only [norm_smul, norm_zero] using hterm.norm

/-- General-term norm decay `‖⟪g i, x⟫_𝕜‖ * ‖v i‖ → 0` along `Filter.comap Subtype.val atTop` for
a Hilbert Schauder basis indexed by a cofinite subset `J ⊆ ℤ` under the pullback conditional
filter. -/
theorem IsHilbertSchauderBasis.tendsto_norm_inner_mul_norm_comap_int {J : Set ℤ} {v g : ↥J → H}
    (hb : IsHilbertSchauderBasis 𝕜
      ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ J))) v)
    (hbio : IsBiorthogonal 𝕜 v g) (hJ : Jᶜ.Finite) (x : H) :
    Tendsto (fun i : ↥J ↦ ‖⟪g i, x⟫_𝕜‖ * ‖v i‖) (Filter.comap Subtype.val atTop) (𝓝 0) := by
  set L_J := (SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ J))
  have _ : L_J.NeBot := ⟨by rw [SummationFilter.comap_filter]; infer_instance⟩
  have hsum : HasSum (fun i : ↥J ↦ ⟪g i, x⟫_𝕜 • v i) x L_J :=
    hb.hasSum_inner_biorthogonal hbio x
  set e : ↥J ↪ ℤ := Function.Embedding.subtype (· ∈ J)
  set S : ℤ → ℤ → H := fun a b ↦
    ∑ i ∈ (Finset.Icc a b).preimage e e.injective.injOn, ⟪g i, x⟫_𝕜 • v i
  have htend : Tendsto (fun p : ℤ × ℤ ↦ S p.1 p.2) (atBot ×ˢ atTop) (𝓝 x) := by
    simpa only [L_J, HasSum, SummationFilter.comap_filter, SummationFilter.conditional_filter,
      tendsto_map'_iff, Function.comp_def, S] using hsum
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℤ, ∀ n : ℤ, N₀ ≤ n → n ∈ J := by
    have hmem : J ∈ (cofinite : Filter ℤ) := hJ
    exact eventually_atTop.mp (atTop_le_cofinite hmem)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ p : ℤ × ℤ in atBot ×ˢ atTop, dist (S p.1 p.2) x < ε / 2 :=
    (Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hev
  obtain ⟨A, hA⟩ := eventually_atBot.mp hpa
  obtain ⟨B, hB⟩ := eventually_atTop.mp hpb
  set a₀ : ℤ := min A (N₀ - 1)
  set M : ℤ := max (B + 1) N₀
  refine ⟨Ici M, mem_atTop M, fun i hi ↦ ?_⟩
  change dist (‖⟪g i, x⟫_𝕜‖ * ‖v i‖) 0 < ε
  have hiM : M ≤ (i : ℤ) := hi
  have hiN₀ : N₀ ≤ (i : ℤ) := (le_max_right _ _).trans hiM
  have hiB1 : B + 1 ≤ (i : ℤ) := (le_max_left _ _).trans hiM
  have ha₀A : a₀ ≤ A := min_le_left _ _
  have ha₀N : a₀ ≤ N₀ - 1 := min_le_right _ _
  have h1 : dist (S a₀ (i : ℤ)) x < ε / 2 := hpab (hA a₀ ha₀A) (hB (i : ℤ) (by omega))
  have h2 : dist (S a₀ ((i : ℤ) - 1)) x < ε / 2 := hpab (hA a₀ ha₀A) (hB ((i : ℤ) - 1) (by omega))
  have hpre : (Finset.Icc a₀ (i : ℤ)).preimage e e.injective.injOn =
      insert (⟨(i : ℤ), hN₀ (i : ℤ) hiN₀⟩ : ↥J)
        ((Finset.Icc a₀ ((i : ℤ) - 1)).preimage e e.injective.injOn) := by
    ext j
    simp only [Finset.mem_preimage, Finset.mem_Icc, Finset.mem_insert, e,
      Function.Embedding.coe_subtype, Subtype.ext_iff]
    omega
  have hnotmem : (⟨(i : ℤ), hN₀ (i : ℤ) hiN₀⟩ : ↥J) ∉
      (Finset.Icc a₀ ((i : ℤ) - 1)).preimage e e.injective.injOn := by simp [e]
  have hdiff : S a₀ (i : ℤ) - S a₀ ((i : ℤ) - 1) = ⟪g i, x⟫_𝕜 • v i := by
    have hi_eq : (⟨(i : ℤ), hN₀ (i : ℤ) hiN₀⟩ : ↥J) = i := Subtype.ext rfl
    simp only [S, hpre, Finset.sum_insert hnotmem, hi_eq, add_sub_cancel_right]
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ← norm_smul, ← hdiff, ← dist_eq_norm]
  calc dist (S a₀ (i : ℤ)) (S a₀ ((i : ℤ) - 1))
      ≤ dist (S a₀ (i : ℤ)) x + dist x (S a₀ ((i : ℤ) - 1)) := dist_triangle _ x _
    _ = dist (S a₀ (i : ℤ)) x + dist (S a₀ ((i : ℤ) - 1)) x := by rw [dist_comm x]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

variable (𝕜) in
private def biorthogonalPartialSumCLM (v g : ι → H) (S : Finset ι) : H →L[𝕜] H :=
  ∑ i ∈ S, (innerSL 𝕜 (g i)).smulRight (v i)

variable (𝕜) in
private lemma biorthogonalPartialSumCLM_apply (v g : ι → H) (S : Finset ι) (x : H) :
    biorthogonalPartialSumCLM 𝕜 v g S x = ∑ i ∈ S, ⟪g i, x⟫_𝕜 • v i := by
  simp [biorthogonalPartialSumCLM, ContinuousLinearMap.smulRight_apply]

private lemma biorthogonalPartialSumCLM_apply_dual_of_mem {v g : ι → H}
    (hbio : IsBiorthogonal 𝕜 v g) {S : Finset ι} {j : ι} (hj : j ∈ S) :
    biorthogonalPartialSumCLM 𝕜 g v S (g j) = g j := by
  classical
  rw [biorthogonalPartialSumCLM_apply]
  have hsum : ∑ i ∈ S, ⟪v i, g j⟫_𝕜 • g i = ∑ i ∈ S, if i = j then g j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hbio.inner_self]
    · simp [hbio.inner_ne hij, hij]
  rw [hsum, Finset.sum_ite_eq' S j (fun _ ↦ g j)]
  simp [hj]

end HilbertSchauderBasisDefs

/-! ### Equivalence with `GeneralSchauderBasis` and the Hilbert Dual Schauder Basis Theorem -/

section HilbertDualSchauderBasis

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Canonical expansion `HasSum (fun i ↦ ⟪hb.isExactFamily.biorthogonalDual i, x⟫_𝕜 • v i) x L`
using the unique biorthogonal dual of a Hilbert Schauder basis in a complete Hilbert space. -/
theorem IsHilbertSchauderBasis.hasSum_inner_biorthogonalDual {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] {v : ι → H} (hb : IsHilbertSchauderBasis 𝕜 L v) (x : H) :
    HasSum (fun i ↦ ⟪hb.isExactFamily.biorthogonalDual i, x⟫_𝕜 • v i) x L :=
  hb.hasSum_inner_biorthogonal hb.isExactFamily.isBiorthogonal_biorthogonalDual x

/-- Every Hilbert Schauder basis along a nontrivial summation filter below `atTop` in a complete
Hilbert space is a Markushevich basis. -/
theorem IsHilbertSchauderBasis.isMarkushevichBasis {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    {v : ι → H} (hb : IsHilbertSchauderBasis 𝕜 L v) : IsMarkushevichBasis 𝕜 v := by
  rw [hb.isExactFamily.isMarkushevichBasis_iff_isCompleteFamily_biorthogonalDual,
    isCompleteFamily_iff_forall_inner_eq_zero]
  intro x hx
  have hsum := hb.hasSum_inner_biorthogonalDual x
  have hzero : (fun i ↦ ⟪hb.isExactFamily.biorthogonalDual i, x⟫_𝕜 • v i) = fun _ ↦ 0 := by
    ext i; rw [hx i, zero_smul]
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- In a complete Hilbert space, `IsHilbertSchauderBasis 𝕜 L v` is equivalent to the existence of
a Banach `GeneralSchauderBasis ι 𝕜 H L` with underlying family `v`. -/
theorem isHilbertSchauderBasis_iff_exists_generalSchauderBasis {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] {v : ι → H} :
    IsHilbertSchauderBasis 𝕜 L v ↔ ∃ b : GeneralSchauderBasis ι 𝕜 H L, ⇑b = v := by
  classical
  refine ⟨fun hb ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · let g := hb.isExactFamily.biorthogonalDual
    have hbio : IsBiorthogonal 𝕜 v g := hb.isExactFamily.isBiorthogonal_biorthogonalDual
    refine ⟨{
      basis := v
      coord := fun i ↦ innerSL 𝕜 (g i)
      ortho := fun i j ↦ by
        simp only [innerSL_apply_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp [hbio.symm.inner_self]
        · simp [hbio.symm.inner_ne hij, hij]
      expansion := fun x ↦ hb.hasSum_inner_biorthogonal hbio x
    }, rfl⟩
  · subst hb
    have hmin : IsMinimalFamily 𝕜 b := by
      rw [isMinimalFamily_iff]
      intro i hmem
      have hclosed : IsClosed {y : H | b.coord i y = 0} :=
        isClosed_eq (b.coord i).continuous continuous_const
      have hsub : (Submodule.span 𝕜 ((⇑b) '' {j : ι | j ≠ i}) : Set H) ⊆
          {y : H | b.coord i y = 0} := by
        intro y hy
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by
            change b.coord i x₁ = 0 at hx₁; change b.coord i x₂ = 0 at hx₂
            change b.coord i (x₁ + x₂) = 0; rw [map_add, hx₁, hx₂, add_zero])
          (fun c x₁ _ hx₁ ↦ by
            change b.coord i x₁ = 0 at hx₁; change b.coord i (c • x₁) = 0
            rw [map_smul, hx₁, smul_zero]) hy
        rintro _ ⟨j, hj, rfl⟩
        simp [b.ortho, Ne.symm hj]
      have hzero : b.coord i (b i) = 0 := closure_minimal hsub hclosed hmem
      have hone : b.coord i (b i) = 1 := by simp [b.ortho]
      exact one_ne_zero (hone.symm.trans hzero)
    refine ⟨⟨b.dense_span, hmin⟩, fun x ↦ ⟨fun i ↦ b.coord i x, b.expansion x, fun d hd ↦ ?_⟩⟩
    funext i
    exact (b.coord_eq_of_hasSum hd i (L.support_eq_univ.symm ▸ Set.mem_univ i)).symm

variable (𝕜) in
private lemma adjoint_biorthogonalPartialSumCLM (v g : ι → H) (S : Finset ι) :
    (biorthogonalPartialSumCLM 𝕜 v g S).adjoint = biorthogonalPartialSumCLM 𝕜 g v S := by
  ext y
  refine ext_inner_left 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, biorthogonalPartialSumCLM_apply,
    biorthogonalPartialSumCLM_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma isDualHilbertSchauderBasis_of_eventually_opNorm_le {L : SummationFilter ι}
    [L.NeBot] [L.LeAtTop] {v g : ι → H} (hb : IsHilbertSchauderBasis 𝕜 L v)
    (hbio : IsBiorthogonal 𝕜 v g)
    (hbound : ∃ C : ℝ, ∀ᶠ S in L.filter, ‖biorthogonalPartialSumCLM 𝕜 v g S‖ ≤ C) :
    IsDualHilbertSchauderBasis 𝕜 L v g := by
  have hg_eq : g = hb.isExactFamily.biorthogonalDual :=
    hb.isExactFamily.eq_biorthogonalDual_of_isBiorthogonal hbio
  have hg_exact : IsExactFamily 𝕜 g := hg_eq ▸
    (hb.isExactFamily.isMarkushevichBasis_iff_isExactFamily_biorthogonalDual.mp
      hb.isMarkushevichBasis)
  obtain ⟨C, hC⟩ := hbound
  have hQ_bound : ∀ᶠ S in L.filter, ‖biorthogonalPartialSumCLM 𝕜 g v S‖ ≤ max C 1 := by
    refine hC.mono fun S hS ↦ ?_
    rw [← adjoint_biorthogonalPartialSumCLM, LinearIsometryEquiv.norm_map]
    exact hS.trans (le_max_left C 1)
  have hQ_span : ∀ y ∈ Submodule.span 𝕜 (Set.range g),
      Tendsto (fun S ↦ biorthogonalPartialSumCLM 𝕜 g v S y) L.filter (𝓝 y) := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simpa only [map_add] using ha.add hb)
      (fun c a _ ha ↦ by simpa only [map_smul] using ha.const_smul c) hy
    rintro _ ⟨j, rfl⟩
    have hj_ev : ∀ᶠ S in L.filter, j ∈ S :=
      L.le_atTop ((eventually_ge_atTop {j}).mono fun S hS ↦ hS (Finset.mem_singleton_self j))
    exact tendsto_const_nhds.congr'
      (hj_ev.mono fun S hS ↦ (biorthogonalPartialSumCLM_apply_dual_of_mem hbio hS).symm)
  have hhasSum_g : ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x L := by
    intro x
    rw [HasSum, Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := max C 1
    have hM_pos : 0 < 1 + M := by linarith [le_max_right C 1]
    have hδ : 0 < ε / (2 * (1 + M)) := div_pos hε (mul_pos zero_lt_two hM_pos)
    obtain ⟨y, hxy, hy_span⟩ := Metric.dense_iff.mp hg_exact.1 x (ε / (2 * (1 + M))) hδ
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hxy
    have hy_ev : ∀ᶠ S in L.filter, ‖biorthogonalPartialSumCLM 𝕜 g v S y - y‖ < ε / 2 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hQ_span y hy_span) (ε / 2) (half_pos hε)
    refine (hQ_bound.and hy_ev).mono fun S ⟨hS_norm, hS_y⟩ ↦ ?_
    rw [← biorthogonalPartialSumCLM_apply, dist_eq_norm]
    have hsplit : biorthogonalPartialSumCLM 𝕜 g v S x - x =
        biorthogonalPartialSumCLM 𝕜 g v S (x - y) +
          (biorthogonalPartialSumCLM 𝕜 g v S y - y) - (x - y) := by rw [map_sub]; abel
    have h1 : ‖biorthogonalPartialSumCLM 𝕜 g v S (x - y)‖ ≤ M * ‖x - y‖ :=
      ((biorthogonalPartialSumCLM 𝕜 g v S).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))
    have htri : ‖biorthogonalPartialSumCLM 𝕜 g v S x - x‖ ≤
        (1 + M) * ‖x - y‖ + ‖biorthogonalPartialSumCLM 𝕜 g v S y - y‖ := by
      rw [hsplit]
      linarith [norm_sub_le (biorthogonalPartialSumCLM 𝕜 g v S (x - y) +
          (biorthogonalPartialSumCLM 𝕜 g v S y - y)) (x - y),
        norm_add_le (biorthogonalPartialSumCLM 𝕜 g v S (x - y))
          (biorthogonalPartialSumCLM 𝕜 g v S y - y)]
    have hprod : (1 + M) * ‖x - y‖ < ε / 2 := by
      calc (1 + M) * ‖x - y‖ < (1 + M) * (ε / (2 * (1 + M))) := mul_lt_mul_of_pos_left hxy hM_pos
        _ = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  exact ⟨hbio, hg_exact, fun x ↦
    ⟨fun i ↦ ⟪v i, x⟫_𝕜, hhasSum_g x, fun d hd ↦ funext (hbio.symm.eq_inner_of_hasSum hd)⟩⟩

/-- **Hilbert Dual Schauder Basis Theorem (`ℕ`-conditional)**: if `v : ℕ → H` is a conditional
Hilbert Schauder basis of a complete Hilbert space `H` and `(v, g)` is biorthogonal, then `(v, g)`
is a dual Hilbert Schauder basis pair along `SummationFilter.conditional ℕ`. -/
theorem IsHilbertSchauderBasis.isDualHilbertSchauderBasis_nat {v g : ℕ → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v)
    (hbio : IsBiorthogonal 𝕜 v g) :
    IsDualHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v g := by
  refine isDualHilbertSchauderBasis_of_eventually_opNorm_le hb hbio ?_
  have hpt : ∀ x : H, ∃ M : ℝ, ∀ n : ℕ,
      ‖biorthogonalPartialSumCLM 𝕜 v g (Finset.range n) x‖ ≤ M := fun x ↦ by
    have ht : Tendsto (fun n : ℕ ↦ biorthogonalPartialSumCLM 𝕜 v g (Finset.range n) x)
        atTop (𝓝 x) := by
      simpa only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
        Function.comp_def, biorthogonalPartialSumCLM_apply] using
        hb.hasSum_inner_biorthogonal hbio x
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨M, Set.forall_mem_range.mp hM⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, ?_⟩
  rw [SummationFilter.conditional_filter_eq_map_range, eventually_map]
  exact Eventually.of_forall hC

/-- Dual series expansion `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x (SummationFilter.conditional ℕ)`
for a conditional Hilbert Schauder basis `v : ℕ → H` and biorthogonal partner `g`. -/
theorem IsHilbertSchauderBasis.hasSum_dual_nat {v g : ℕ → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v)
    (hbio : IsBiorthogonal 𝕜 v g) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x (SummationFilter.conditional ℕ) :=
  (hb.isDualHilbertSchauderBasis_nat hbio).hasSum_inner x

/-- **Hilbert Dual Schauder Basis Theorem (`ℤ`-conditional)**: if `v : ℤ → H` is a two-sided
conditional Hilbert Schauder basis of a complete Hilbert space `H` along
`SummationFilter.conditional ℤ` and `(v, g)` is biorthogonal, then `(v, g)` is a dual Hilbert
Schauder basis pair along `SummationFilter.conditional ℤ`. -/
theorem IsHilbertSchauderBasis.isDualHilbertSchauderBasis_int {v g : ℤ → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℤ) v)
    (hbio : IsBiorthogonal 𝕜 v g) :
    IsDualHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℤ) v g := by
  refine isDualHilbertSchauderBasis_of_eventually_opNorm_le hb hbio ?_
  let T : ℕ × ℕ → H →L[𝕜] H :=
    fun p ↦ biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc (-(p.1 : ℤ)) (p.2 : ℤ))
  have hpt : ∀ x : H, ∃ M : ℝ, ∀ p : ℕ × ℕ, ‖T p x‖ ≤ M := fun x ↦ by
    have ht : Tendsto (fun p : ℤ × ℤ ↦ biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc p.1 p.2) x)
        (atBot ×ˢ atTop) (𝓝 x) := by
      simpa only [HasSum, SummationFilter.conditional_filter, tendsto_map'_iff, Function.comp_def,
        biorthogonalPartialSumCLM_apply] using hb.hasSum_inner_biorthogonal hbio x
    have hev := Filter.eventually_prod_iff.mp ((Metric.tendsto_nhds.mp ht) 1 zero_lt_one)
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hev
    obtain ⟨A, hA⟩ := eventually_atBot.mp hpa
    obtain ⟨B, hB⟩ := eventually_atTop.mp hpb
    set a₀ : ℤ := min A (-1)
    set b₀ : ℤ := max B 0
    have htail : ∀ a b : ℤ, a ≤ a₀ → b₀ ≤ b →
        ‖biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a b) x‖ ≤ ‖x‖ + 1 := fun a b ha hb' ↦ by
      have hd := hpab (hA a (ha.trans (min_le_left _ _))) (hB b ((le_max_left _ _).trans hb'))
      rw [dist_eq_norm] at hd
      linarith [norm_sub_norm_le (biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a b) x) x]
    set M₀ : ℝ := ∑ k ∈ Finset.Icc a₀ b₀, ‖⟪g k, x⟫_𝕜 • v k‖
    refine ⟨(2 * ‖x‖ + 2) + M₀ + (2 * ‖x‖ + 2), fun p ↦ ?_⟩
    set a : ℤ := -(p.1 : ℤ); set b : ℤ := (p.2 : ℤ)
    set S₁ := Finset.Icc a (a₀ - 1)
    set S₂ := Finset.Icc a b ∩ Finset.Icc a₀ b₀
    set S₃ := Finset.Icc (b₀ + 1) b
    have ha₀_neg : a₀ ≤ -1 := min_le_right _ _
    have hb₀_nonneg : 0 ≤ b₀ := le_max_right _ _
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [S₁, S₂, Finset.mem_Icc, Finset.mem_inter] at hk1 hk2; omega
    have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun k hk12 hk3 ↦ by
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_Icc, Finset.mem_inter] at hk12 hk3; omega
    have hunion : Finset.Icc a b = (S₁ ∪ S₂) ∪ S₃ := by
      ext k; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_Icc, Finset.mem_inter]; omega
    have hT_split : T p x = biorthogonalPartialSumCLM 𝕜 v g S₁ x +
        biorthogonalPartialSumCLM 𝕜 v g S₂ x + biorthogonalPartialSumCLM 𝕜 v g S₃ x := by
      change biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a b) x = _
      simp only [biorthogonalPartialSumCLM_apply, hunion, Finset.sum_union hdisj12_3,
        Finset.sum_union hdisj12]
    have hS₁_le : ‖biorthogonalPartialSumCLM 𝕜 v g S₁ x‖ ≤ 2 * ‖x‖ + 2 := by
      by_cases ha_le : a ≤ a₀
      · have hsp : Finset.Icc a b₀ = S₁ ∪ Finset.Icc a₀ b₀ := by
          ext k; simp only [S₁, Finset.mem_union, Finset.mem_Icc]; omega
        have hdj : Disjoint S₁ (Finset.Icc a₀ b₀) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [S₁, Finset.mem_Icc] at hk1 hk2; omega
        have hdf : biorthogonalPartialSumCLM 𝕜 v g S₁ x =
            biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a b₀) x -
              biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b₀) x := by
          simp only [biorthogonalPartialSumCLM_apply, hsp, Finset.sum_union hdj,
            add_sub_cancel_right]
        rw [hdf]
        linarith [norm_sub_le (biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a b₀) x)
          (biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b₀) x),
          htail a b₀ ha_le le_rfl, htail a₀ b₀ le_rfl le_rfl]
      · have hemp : S₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
          simp only [S₁, Finset.mem_Icc] at hk; omega
        simp only [hemp, biorthogonalPartialSumCLM_apply, Finset.sum_empty, norm_zero]; positivity
    have hS₂_le : ‖biorthogonalPartialSumCLM 𝕜 v g S₂ x‖ ≤ M₀ :=
      (biorthogonalPartialSumCLM_apply 𝕜 v g S₂ x).symm ▸ (norm_sum_le S₂ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
    have hS₃_le : ‖biorthogonalPartialSumCLM 𝕜 v g S₃ x‖ ≤ 2 * ‖x‖ + 2 := by
      by_cases hb_ge : b₀ ≤ b
      · have hsp : Finset.Icc a₀ b = Finset.Icc a₀ b₀ ∪ S₃ := by
          ext k; simp only [S₃, Finset.mem_union, Finset.mem_Icc]; omega
        have hdj : Disjoint (Finset.Icc a₀ b₀) S₃ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [S₃, Finset.mem_Icc] at hk1 hk2; omega
        have hdf : biorthogonalPartialSumCLM 𝕜 v g S₃ x =
            biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b) x -
              biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b₀) x := by
          simp only [biorthogonalPartialSumCLM_apply, hsp, Finset.sum_union hdj,
            add_sub_cancel_left]
        rw [hdf]
        linarith [norm_sub_le (biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b) x)
          (biorthogonalPartialSumCLM 𝕜 v g (Finset.Icc a₀ b₀) x),
          htail a₀ b le_rfl hb_ge, htail a₀ b₀ le_rfl le_rfl]
      · have hemp : S₃ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
          simp only [S₃, Finset.mem_Icc] at hk; omega
        simp only [hemp, biorthogonalPartialSumCLM_apply, Finset.sum_empty, norm_zero]; positivity
    rw [hT_split]
    linarith [norm_add_le (biorthogonalPartialSumCLM 𝕜 v g S₁ x +
        biorthogonalPartialSumCLM 𝕜 v g S₂ x) (biorthogonalPartialSumCLM 𝕜 v g S₃ x),
      norm_add_le (biorthogonalPartialSumCLM 𝕜 v g S₁ x) (biorthogonalPartialSumCLM 𝕜 v g S₂ x)]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, ?_⟩
  rw [SummationFilter.conditional_filter, eventually_map]
  refine ((eventually_le_atBot (0 : ℤ)).prod_mk (eventually_ge_atTop (0 : ℤ))).mono
    fun p ⟨hp1, hp2⟩ ↦ ?_
  have hp_eq : Finset.Icc p.1 p.2 = Finset.Icc (-((-p.1).toNat : ℤ)) ((p.2.toNat : ℤ)) := by
    congr 1 <;> omega
  rw [hp_eq]
  exact hC ((-p.1).toNat, p.2.toNat)

/-- Dual series expansion `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x (SummationFilter.conditional ℤ)`
for a two-sided conditional Hilbert Schauder basis `v : ℤ → H` and biorthogonal partner `g`. -/
theorem IsHilbertSchauderBasis.hasSum_dual_int {v g : ℤ → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℤ) v)
    (hbio : IsBiorthogonal 𝕜 v g) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x (SummationFilter.conditional ℤ) :=
  (hb.isDualHilbertSchauderBasis_int hbio).hasSum_inner x

/-- **Hilbert Dual Schauder Basis Theorem (unconditional)**: if `v : ι → H` is an unconditional
Hilbert Schauder basis of a complete Hilbert space `H` and `(v, g)` is biorthogonal, then `(v, g)`
is a dual Hilbert Schauder basis pair along `SummationFilter.unconditional ι`. -/
theorem IsHilbertSchauderBasis.isDualHilbertSchauderBasis_unconditional {v g : ι → H}
    (hb : IsHilbertSchauderBasis 𝕜 (SummationFilter.unconditional ι) v)
    (hbio : IsBiorthogonal 𝕜 v g) :
    IsDualHilbertSchauderBasis 𝕜 (SummationFilter.unconditional ι) v g := by
  obtain ⟨b, hb_eq⟩ := isHilbertSchauderBasis_iff_exists_generalSchauderBasis.mp hb
  obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
  refine isDualHilbertSchauderBasis_of_eventually_opNorm_le hb hbio ⟨C, Eventually.of_forall ?_⟩
  intro S
  have hproj_eq : biorthogonalPartialSumCLM 𝕜 v g S = b.proj S := by
    ext x
    rw [biorthogonalPartialSumCLM_apply, GeneralSchauderBasis.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : HasSum (fun j ↦ b.coord j x • v j) x (SummationFilter.unconditional ι) :=
      hb_eq ▸ b.expansion x
    rw [← hb_eq, hbio.eq_inner_of_hasSum hexp i]
  rw [hproj_eq]
  exact hC S

/-- Biorthogonality of a Riesz basis `v` and its canonical dual frame `hb.isHilbertFrame.dualFamily`
without decidable equality hypotheses on `ι`. -/
theorem IsRieszBasis.isBiorthogonal_dualFamily {v : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) : IsBiorthogonal 𝕜 v hb.isHilbertFrame.dualFamily := by
  classical
  rw [isBiorthogonal_iff_ite]
  exact hb.inner_dualFamily_eq_ite

/-- The canonical dual family of an `(A, B)`-Riesz basis in a complete Hilbert space is a
`(B⁻¹, A⁻¹)`-Riesz basis. -/
theorem IsRieszBasis.isRieszBasis_dualFamily {v : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) : IsRieszBasis 𝕜 hb.isHilbertFrame.dualFamily B⁻¹ A⁻¹ :=
  hb.isHilbertFrame.isHilbertFrame_dualFamily.isRieszBasis_of_isMinimalFamily
    hb.isBiorthogonal_dualFamily.symm.isMinimalFamily

/-- Every `(A, B)`-Riesz basis in a complete Hilbert space is a Hilbert Schauder basis along any
nontrivial summation filter below `atTop`. -/
theorem IsRieszBasis.isHilbertSchauderBasis {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) : IsHilbertSchauderBasis 𝕜 L v := by
  have hexact : IsExactFamily 𝕜 v :=
    ⟨(isRieszBasis_iff.mp hb).2, (isRieszBasis_iff.mp hb).1.isMinimalFamily⟩
  have hbio := hb.isBiorthogonal_dualFamily
  refine ⟨hexact, fun x ↦ ?_⟩
  have hexp : HasSum (fun i ↦ ⟪hb.isHilbertFrame.dualFamily i, x⟫_𝕜 • v i) x L :=
    (hb.isHilbertFrame.hasSum_dualFamily_inner x).mono_left SummationFilter.le_atTop
  exact ⟨fun i ↦ ⟪hb.isHilbertFrame.dualFamily i, x⟫_𝕜, hexp,
    fun d hd ↦ funext (hbio.eq_inner_of_hasSum hd)⟩

/-- Every `(A, B)`-Riesz basis `v` and its canonical dual family `hb.isHilbertFrame.dualFamily`
form a dual Hilbert Schauder basis pair along any nontrivial summation filter below `atTop`. -/
theorem IsRieszBasis.isDualHilbertSchauderBasis_dualFamily {L : SummationFilter ι} [L.NeBot]
    [L.LeAtTop] {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) :
    IsDualHilbertSchauderBasis 𝕜 L v hb.isHilbertFrame.dualFamily :=
  ⟨hb.isBiorthogonal_dualFamily, hb.isRieszBasis_dualFamily.isHilbertSchauderBasis⟩

end HilbertDualSchauderBasis

/-! ### Riesz basis operator characterization and norm bounds -/

section RieszSequenceNormBounds

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Lower norm bound `√A ≤ ‖v i‖` on every vector of an `(A, B)`-Riesz sequence. -/
theorem IsRieszSequence.sqrt_le_norm {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (i : ι) : √A ≤ ‖v i‖ := by
  have hsq : A ≤ ‖v i‖ ^ 2 := by simpa using hr.le_norm_sum_sq {i} (fun _ ↦ (1 : 𝕜))
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt hsq

/-- Upper norm bound `‖v i‖ ≤ √B` on every vector of an `(A, B)`-Riesz sequence. -/
theorem IsRieszSequence.norm_le_sqrt {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (i : ι) : ‖v i‖ ≤ √B := by
  have hsq : ‖v i‖ ^ 2 ≤ B := by simpa using hr.norm_sum_sq_le {i} (fun _ ↦ (1 : 𝕜))
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt hsq

/-- Every `(A, B)`-Riesz basis admits strict uniform positive lower and upper vector norm bounds
`0 < p < q` with `p < ‖v i‖ < q` for all `i : ι`. -/
theorem IsRieszBasis.exists_pos_lt_norm_lt {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ ∀ i : ι, p < ‖v i‖ ∧ ‖v i‖ < q := by
  have hr : IsRieszSequence 𝕜 v A B := (isRieszBasis_iff.mp hb).1
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hr
  have hrtA : 0 < √A := Real.sqrt_pos.mpr hA
  have hrtAB : √A ≤ √B := Real.sqrt_le_sqrt hAB
  refine ⟨√A / 2, √B + 1, half_pos hrtA, by linarith, fun i ↦ ?_⟩
  exact ⟨by linarith [hr.sqrt_le_norm i], by linarith [hr.norm_le_sqrt i]⟩

/-- Transport of an `(A, B)`-Riesz basis along a topological linear isomorphism `V : H ≃L[𝕜] H'`. -/
theorem IsRieszBasis.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B)
    (V : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ V (v i))
      (A * (max ‖(V.symm : H' →L[𝕜] H)‖ 1 ^ 2)⁻¹)
      (B * max ‖(V : H →L[𝕜] H')‖ 1 ^ 2) := by
  obtain ⟨hr, hdense⟩ := isRieszBasis_iff.mp hb
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hr
  set M₁ : ℝ := max ‖(V : H →L[𝕜] H')‖ 1
  set M₂ : ℝ := max ‖(V.symm : H' →L[𝕜] H)‖ 1
  have hM₁_one : 1 ≤ M₁ := le_max_right _ _
  have hM₂_one : 1 ≤ M₂ := le_max_right _ _
  have hM₂_sq_pos : 0 < M₂ ^ 2 := by positivity
  have hA' : 0 < A * (M₂ ^ 2)⁻¹ := mul_pos hA (inv_pos.mpr hM₂_sq_pos)
  have hAB' : A * (M₂ ^ 2)⁻¹ ≤ B * M₁ ^ 2 := by
    have hinv_le : (M₂ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hsq_ge : 1 ≤ M₁ ^ 2 := by nlinarith
    calc A * (M₂ ^ 2)⁻¹ ≤ A * 1 := mul_le_mul_of_nonneg_left hinv_le hA.le
      _ = A := mul_one A
      _ ≤ B := hAB
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * M₁ ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (hA.trans_le hAB).le
  refine isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr ⟨hA', hAB', fun s c ↦ ?_⟩,
    (isCompleteFamily_iff.mpr hdense).map_continuousLinearEquiv V⟩
  set u : H := ∑ i ∈ s, c i • v i
  have hmap_sum : (∑ i ∈ s, c i • V (v i)) = V u := by simp only [u, map_sum, map_smul]
  rw [hmap_sum]
  refine ⟨?_, ?_⟩
  · have hu_le : ‖u‖ ≤ M₂ * ‖V u‖ := by
      calc ‖u‖ = ‖V.symm (V u)‖ := by rw [V.symm_apply_apply]
        _ ≤ ‖(V.symm : H' →L[𝕜] H)‖ * ‖V u‖ := (V.symm : H' →L[𝕜] H).le_opNorm (V u)
        _ ≤ M₂ * ‖V u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hu_sq : ‖u‖ ^ 2 ≤ M₂ ^ 2 * ‖V u‖ ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (M₂ * ‖V u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
        _ = M₂ ^ 2 * ‖V u‖ ^ 2 := mul_pow _ _ 2
    have hlow := (mul_le_mul_of_nonneg_left (hr.le_norm_sum_sq s c)
      (inv_nonneg.mpr hM₂_sq_pos.le)).trans
      (mul_le_mul_of_nonneg_left hu_sq (inv_nonneg.mpr hM₂_sq_pos.le))
    calc A * (M₂ ^ 2)⁻¹ * ∑ i ∈ s, ‖c i‖ ^ 2
        = (M₂ ^ 2)⁻¹ * (A * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
      _ ≤ (M₂ ^ 2)⁻¹ * (M₂ ^ 2 * ‖V u‖ ^ 2) := hlow
      _ = ‖V u‖ ^ 2 := inv_mul_cancel_left₀ hM₂_sq_pos.ne' _
  · have hVu_le : ‖V u‖ ≤ M₁ * ‖u‖ :=
      ((V : H →L[𝕜] H').le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
    calc ‖V u‖ ^ 2 ≤ (M₁ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVu_le 2
      _ = M₁ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
      _ ≤ M₁ ^ 2 * (B * ∑ i ∈ s, ‖c i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hr.norm_sum_sq_le s c) (sq_nonneg M₁)
      _ = B * M₁ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring

end RieszSequenceNormBounds

section RieszBasisOperatorCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Bari–Riesz operator characterization of Riesz bases (`ContinuousLinearEquiv` form)**: in a
complete Hilbert space `H`, `v : ι → H` is a Riesz basis for some bounds `A, B` if and only if it
is the image of a `HilbertBasis` under a topological linear automorphism `V : H ≃L[𝕜] H`. -/
theorem exists_isRieszBasis_iff_exists_hilbertBasis_equiv {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      ∃ (e : HilbertBasis ι 𝕜 H) (V : H ≃L[𝕜] H), ∀ i : ι, v i = V (e i) := by
  classical
  refine ⟨fun ⟨A, B, hb⟩ ↦ ?_, fun ⟨e, V, hv⟩ ↦ ?_⟩
  · let hf := hb.isHilbertFrame
    let T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := hf.isBesselFamily.synthesisCLM
    let S : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
    have hST : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, S (T c) = c :=
      fun c ↦ DFunLike.congr_fun hb.dualFamily_analysisCLM_comp_synthesisCLM c
    have hTS : ∀ x : H, T (S x) = x := hf.synthesisCLM_dualFamily_analysisCLM
    have hT_inj : Function.Injective T := Function.LeftInverse.injective hST
    let Tequiv : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H :=
      ContinuousLinearEquiv.ofContinuousLinearMap T S
        (ContinuousLinearMap.ext hTS) (ContinuousLinearMap.ext hST)
    let U₀ : lp (fun _ : ι ↦ 𝕜) 2 →ₗᵢ[𝕜] H :=
      { T.polarFactor.toLinearMap with
        norm_map' := T.norm_polarFactor_apply_of_injective hT_inj }
    have hU₀_surj : Function.Surjective U₀ := fun y ↦ by
      have hy_range : y ∈ T.polarFactor.range := by
        rw [T.range_polarFactor]
        exact Submodule.le_topologicalClosure _ ⟨S y, hTS y⟩
      exact hy_range
    let U : lp (fun _ : ι ↦ 𝕜) 2 ≃ₗᵢ[𝕜] H := LinearIsometryEquiv.ofSurjective U₀ hU₀_surj
    let e : HilbertBasis ι 𝕜 H := HilbertBasis.ofRepr U.symm
    let V : H ≃L[𝕜] H := U.symm.toContinuousLinearEquiv.trans Tequiv
    refine ⟨e, V, fun i ↦ ?_⟩
    have hei : e i = U (lp.single 2 i (1 : 𝕜)) := by simpa [e] using (e.repr_symm_single i).symm
    calc v i = (1 : 𝕜) • v i := (one_smul 𝕜 (v i)).symm
      _ = T (lp.single 2 i (1 : 𝕜)) := (hf.isBesselFamily.synthesisCLM_single i (1 : 𝕜)).symm
      _ = Tequiv (U.symm (U (lp.single 2 i (1 : 𝕜)))) := by simp [Tequiv, T]
      _ = V (e i) := by rw [hei]; rfl
  · rw [funext hv]
    exact ⟨_, _, e.isRieszBasis.map_continuousLinearEquiv V⟩

/-- **Bari–Riesz operator characterization of Riesz bases (bijective bounded operator form)**: in
a complete Hilbert space `H`, `v : ι → H` is a Riesz basis for some bounds `A, B` if and only if
it is the image of a `HilbertBasis` under a bijective bounded linear operator `V : H →L[𝕜] H`. -/
theorem exists_isRieszBasis_iff_exists_hilbertBasis_bijective {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      ∃ (e : HilbertBasis ι 𝕜 H) (V : H →L[𝕜] H),
        Function.Bijective V ∧ ∀ i : ι, v i = V (e i) := by
  rw [exists_isRieszBasis_iff_exists_hilbertBasis_equiv]
  refine ⟨fun ⟨e, V, hv⟩ ↦ ⟨e, (V : H →L[𝕜] H), V.bijective, hv⟩,
    fun ⟨e, V, hbij, hv⟩ ↦ ⟨e, ContinuousLinearEquiv.ofBijective V
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), hv⟩⟩

/-- Cofinite general-term decay `‖⟪g i, x⟫_𝕜‖ * ‖v i‖ → 0` along `Filter.cofinite` for an
`(A, B)`-Riesz basis `v` and biorthogonal partner `g` in a complete Hilbert space. -/
theorem IsRieszBasis.tendsto_norm_inner_mul_norm_cofinite {v g : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) (hbio : IsBiorthogonal 𝕜 v g) (x : H) :
    Tendsto (fun i : ι ↦ ‖⟪g i, x⟫_𝕜‖ * ‖v i‖) cofinite (𝓝 0) := by
  have hcomp : IsCompleteFamily 𝕜 v := (isRieszBasis_iff.mp hb).2
  have hg_eq : g = hb.isHilbertFrame.dualFamily :=
    hcomp.eq_of_isBiorthogonal hbio hb.isBiorthogonal_dualFamily
  have hs : Summable (fun i : ι ↦ ⟪g i, x⟫_𝕜 • v i) :=
    hg_eq ▸ (hb.isHilbertFrame.hasSum_dualFamily_inner x).summable
  simpa only [norm_smul, norm_zero] using hs.tendsto_cofinite_zero.norm

end RieszBasisOperatorCharacterization

/-! ### Benchmark witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section ShiftedAugmentWitness

/-- Shifted-augment family `n ↦ e₀ + e_{n + 1}` in `ℓ²(ℕ, ℂ)`, providing a canonical exact system
whose unique biorthogonal dual fails to be complete. -/
def shiftedAugmentFamily (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single 2 0 (1 : ℂ) + lp.single 2 (n + 1) (1 : ℂ)

/-- Definitional equation for `InnerProductSpace.shiftedAugmentFamily`. -/
theorem shiftedAugmentFamily_def :
    shiftedAugmentFamily =
      fun n : ℕ ↦ lp.single 2 0 (1 : ℂ) + lp.single 2 (n + 1) (1 : ℂ) := by rfl

/-- Evaluation of `InnerProductSpace.shiftedAugmentFamily` at `n : ℕ`. -/
@[simp, grind =]
theorem shiftedAugmentFamily_apply (n : ℕ) :
    shiftedAugmentFamily n = lp.single 2 0 (1 : ℂ) + lp.single 2 (n + 1) (1 : ℂ) := by rfl

/-- Shifted orthonormal sequence `n ↦ e_{n + 1}` in `ℓ²(ℕ, ℂ)`, forming the unique biorthogonal
dual of `shiftedAugmentFamily`. -/
def shiftedDualFamily (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single 2 (n + 1) (1 : ℂ)

/-- Definitional equation for `InnerProductSpace.shiftedDualFamily`. -/
theorem shiftedDualFamily_def :
    shiftedDualFamily = fun n : ℕ ↦ lp.single 2 (n + 1) (1 : ℂ) := by rfl

/-- Evaluation of `InnerProductSpace.shiftedDualFamily` at `n : ℕ`. -/
@[simp, grind =]
theorem shiftedDualFamily_apply (n : ℕ) :
    shiftedDualFamily n = lp.single 2 (n + 1) (1 : ℂ) := by rfl

/-- The pair `(shiftedAugmentFamily, shiftedDualFamily)` is biorthogonal in `ℓ²(ℕ, ℂ)`. -/
theorem isBiorthogonal_shiftedAugmentFamily :
    IsBiorthogonal ℂ shiftedAugmentFamily shiftedDualFamily := by
  rw [isBiorthogonal_iff_ite]
  intro n m
  rw [shiftedAugmentFamily_apply, shiftedDualFamily_apply, inner_add_left, lp.inner_single_left,
    lp.inner_single_left, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  have hm0 : (0 : ℕ) ≠ m + 1 := Nat.zero_ne_add_one m
  simp only [hm0, ↓reduceIte, inner_zero_right, zero_add, add_left_inj]
  split_ifs with hnm <;> simp

/-- The shifted-augment family `n ↦ e₀ + e_{n + 1}` is complete in `ℓ²(ℕ, ℂ)`. -/
theorem isCompleteFamily_shiftedAugmentFamily :
    IsCompleteFamily ℂ shiftedAugmentFamily := by
  rw [isCompleteFamily_iff_forall_inner_eq_zero]
  intro x hx
  have hshift : ∀ n : ℕ, (x : ℕ → ℂ) (n + 1) = -(x : ℕ → ℂ) 0 := fun n ↦ by
    have hn := hx n
    rw [shiftedAugmentFamily_apply, inner_add_left, lp.inner_single_left, lp.inner_single_left,
      RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one] at hn
    exact eq_neg_of_add_eq_zero_right hn
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun k : ℕ ↦ ‖(x : ℕ → ℂ) k‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hsum_shift : Summable (fun n : ℕ ↦ ‖(x : ℕ → ℂ) (n + 1)‖ ^ 2) :=
    hsum.comp_injective (add_left_injective 1)
  have hconst : (fun n : ℕ ↦ ‖(x : ℕ → ℂ) (n + 1)‖ ^ 2) = fun _ : ℕ ↦ ‖(x : ℕ → ℂ) 0‖ ^ 2 := by
    ext n; rw [hshift n, norm_neg]
  rw [hconst] at hsum_shift
  have h0_sq : ‖(x : ℕ → ℂ) 0‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum_shift.tendsto_atTop_zero
  have hx0 : (x : ℕ → ℂ) 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0_sq)
  ext k
  cases k with
  | zero => exact hx0
  | succ n => simp [hshift n, hx0]

/-- The shifted-augment family `n ↦ e₀ + e_{n + 1}` is an exact (complete and minimal) family in
`ℓ²(ℕ, ℂ)`. -/
theorem isExactFamily_shiftedAugmentFamily :
    IsExactFamily ℂ shiftedAugmentFamily :=
  ⟨isCompleteFamily_shiftedAugmentFamily, isBiorthogonal_shiftedAugmentFamily.isMinimalFamily⟩

/-- The biorthogonal dual `shiftedDualFamily` (`n ↦ e_{n + 1}`) is not complete in `ℓ²(ℕ, ℂ)`
because `e₀` is orthogonal to its range. -/
theorem not_isCompleteFamily_shiftedDualFamily :
    ¬ IsCompleteFamily ℂ shiftedDualFamily := by
  rw [isCompleteFamily_iff_forall_inner_eq_zero]
  intro hc
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he₀ : e₀ = 0 := hc e₀ fun n ↦ by
    rw [shiftedDualFamily_apply, lp.inner_single_left]
    simp [e₀, lp.single_apply]
  have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) he₀
  simp [e₀, lp.single_apply] at hval

/-- Although `shiftedAugmentFamily` is exact in `ℓ²(ℕ, ℂ)`, it is not a Markushevich basis. -/
theorem not_isMarkushevichBasis_shiftedAugmentFamily :
    ¬ IsMarkushevichBasis ℂ shiftedAugmentFamily := by
  rintro ⟨_, g, hbio, hg_exact⟩
  have hg_eq : g = shiftedDualFamily :=
    isCompleteFamily_shiftedAugmentFamily.eq_of_isBiorthogonal hbio
      isBiorthogonal_shiftedAugmentFamily
  exact not_isCompleteFamily_shiftedDualFamily (hg_eq ▸ hg_exact.1)

/-- Although `shiftedAugmentFamily` is exact in `ℓ²(ℕ, ℂ)`, it is not a conditional Hilbert
Schauder basis along `SummationFilter.conditional ℕ`. -/
theorem not_isHilbertSchauderBasis_shiftedAugmentFamily :
    ¬ IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℕ) shiftedAugmentFamily :=
  fun hb ↦ not_isMarkushevichBasis_shiftedAugmentFamily hb.isMarkushevichBasis

end ShiftedAugmentWitness

end InnerProductSpace
