module

public import PaperLib.Geometry.Manifold.WhitneyTopology.Stability
public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Mather's Proper-Stability Density Theorems

This module states Mather's 1971 and 1973 proper-stability density theorems in the strong Whitney
$C^\infty$-topology (`PaperLib.Geometry.Manifold.WhitneyTopology.Basic` and
`PaperLib.Geometry.Manifold.WhitneyTopology.Stability`) as atomic peer-reviewed published
`megatheorem` pillars, derives the compact-source corollaries under `@[megatheorem_corollary]`, and
proves unconditional base cases and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- `PaperLib.Manifold.mather_1971_proper_smooth_stability_dense`: Mather's 1971 nice-dimensions
  theorem characterizing when proper $C^\infty$-stable maps are dense in
  $C^\infty_{\mathrm{pr}}(M, N)$.
- `PaperLib.Manifold.mather_1973_proper_topological_stability_dense`: Mather's 1973
  topological-stability density theorem for proper smooth maps in $C^\infty_{\mathrm{pr}}(M, N)$.
- `PaperLib.Manifold.mather_1971_smooth_stability_dense_of_compactSpace`,
  `PaperLib.Manifold.mather_1973_topological_stability_dense_of_compactSpace`: compact-source
  corollaries for $C^\infty(M, N)$.
- Unconditional base cases, nice-dimension regime witnesses, and sharpness counterexamples under
  standard Lean axioms:
  `PaperLib.Manifold.dense_properSmoothMap_isSmoothlyStable_of_finrank_target_eq_zero`,
  `PaperLib.Manifold.dense_properSmoothMap_isTopologicallyStable_of_finrank_target_eq_zero`,
  `PaperLib.Manifold.dense_properSmoothMap_isSmoothlyStable_of_isEmpty_source`,
  `PaperLib.Manifold.dense_properSmoothMap_isTopologicallyStable_of_isEmpty_source`,
  `PaperLib.Manifold.isSmoothlyStable_euclideanSpace_fin_zero`,
  `PaperLib.Manifold.dense_properSmoothMap_isSmoothlyStable_euclideanSpace_fin_zero`,
  `PaperLib.Manifold.exists_niceDimension_regime1_dense_isSmoothlyStable`,
  `PaperLib.Manifold.exists_niceDimension_regime2_dense_isSmoothlyStable`,
  `PaperLib.Manifold.exists_niceDimension_regime3_dense_isSmoothlyStable`,
  `PaperLib.Manifold.exists_niceDimension_regime4_dense_isSmoothlyStable`,
  `PaperLib.Manifold.exists_niceDimension_regime5_dense_isSmoothlyStable`,
  `PaperLib.Manifold.not_mather_smooth_stability_biconditional_of_isEmpty`,
  `PaperLib.Manifold.not_mather_smooth_stability_biconditional_of_noncompact_to_compact`.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff EuclideanSpace Manifold Manifold.WhitneyCInf Topology

namespace PaperLib.Manifold

/-! ### Mather's 1971 and 1973 proper-stability density theorems -/

section MatherPillars

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- **Mather's Nice Dimensions Theorem (Mather 1971).** Let `M` and `N` be finite-dimensional,
boundaryless, Hausdorff, second-countable smooth manifolds with `M` nonempty and admitting at least
one proper smooth map `M → N`. Then the set of proper $C^\infty$-stable maps is dense in
`ProperSmoothMap IM IN M N` (under the subspace topology of the strong Whitney $C^\infty$-topology)
if and only if `(dim M, dim N)` is a nice dimension pair (`Manifold.IsNiceDimension`).

Citation: J. N. Mather, *Stability of $C^\infty$ mappings. VI. The nice dimensions*,
Proceedings of Liverpool Singularities-Symposium, I, Lecture Notes in Math. 192, Springer,
1971, pp. 207–253 (Main Theorem, p. 208). -/
megatheorem mather_1971_proper_smooth_stability_dense
    [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    [SecondCountableTopology N] (hne : Nonempty (ProperSmoothMap IM IN M N)) :
    Dense { f : ProperSmoothMap IM IN M N | IsSmoothlyStable IM IN f.val } ↔
      IsNiceDimension (Module.finrank ℝ E) (Module.finrank ℝ F)

/-- **Mather's Topological Stability Density Theorem (Mather 1973).** Let `M` and `N` be
finite-dimensional, boundaryless, Hausdorff, second-countable smooth manifolds. Then the set of
proper $C^0$-stable maps is dense in `ProperSmoothMap IM IN M N` (under the subspace topology of
the strong Whitney $C^\infty$-topology).

Citation: J. N. Mather, *Stratifications and mappings*, Dynamical Systems (Proc. Sympos.,
Univ. Bahia, Salvador, 1971), Academic Press, New York, 1973, pp. 195–232. -/
megatheorem mather_1973_proper_topological_stability_dense
    [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M] [SecondCountableTopology N] :
    Dense { f : ProperSmoothMap IM IN M N | IsTopologicallyStable IM IN f.val }

end MatherPillars

/-! ### Compact-source corollaries -/

section CompactSourceCorollaries

private theorem dense_properSmoothMap_iff_dense_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    (Q : C^∞⟮IM, M; IN, N⟯ → Prop) :
    Dense { f : ProperSmoothMap IM IN M N | Q f.val } ↔ Dense { f : C^∞⟮IM, M; IN, N⟯ | Q f } := by
  let e := properSmoothMapHomeomorphOfCompact (IM := IM) (IN := IN) (M := M) (N := N)
  constructor
  · intro h
    rw [dense_iff_inter_open] at h ⊢
    intro U hU hUne
    obtain ⟨f, hfU⟩ := hUne
    obtain ⟨g, hgU, hgQ⟩ := h (e ⁻¹' U) (hU.preimage e.continuous)
      ⟨e.symm f, by simpa using hfU⟩
    exact ⟨e g, hgU, by simpa [e] using hgQ⟩
  · intro h
    rw [dense_iff_inter_open] at h ⊢
    intro U hU hUne
    obtain ⟨f, hfU⟩ := hUne
    obtain ⟨g, hgU, hgQ⟩ := h (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
      ⟨e f, by simpa using hfU⟩
    exact ⟨e.symm g, hgU, by simpa [e] using hgQ⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- Compact-source corollary of Mather's 1971 theorem: when `M` is a compact nonempty manifold and
`N` is nonempty, $C^\infty$-stable maps are dense in `C^∞⟮IM, M; IN, N⟯` if and only if
`(dim M, dim N)` is a nice dimension pair. -/
@[megatheorem_corollary]
theorem mather_1971_smooth_stability_dense_of_compactSpace
    [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    [SecondCountableTopology N] [Nonempty N] :
    Dense { f : C^∞⟮IM, M; IN, N⟯ | IsSmoothlyStable IM IN f } ↔
      IsNiceDimension (Module.finrank ℝ E) (Module.finrank ℝ F) := by
  have hne : Nonempty (ProperSmoothMap IM IN M N) :=
    ⟨⟨ContMDiffMap.const (Classical.arbitrary N), isProperMap_of_compactSpace _⟩⟩
  exact (dense_properSmoothMap_iff_dense_of_compactSpace (IM := IM) (IN := IN)
    (IsSmoothlyStable IM IN)).symm.trans (mather_1971_proper_smooth_stability_dense hne)

/-- Compact-source corollary of Mather's 1973 theorem: when `M` is a compact manifold, $C^0$-stable
maps are dense in `C^∞⟮IM, M; IN, N⟯`. -/
@[megatheorem_corollary]
theorem mather_1973_topological_stability_dense_of_compactSpace
    [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M] [SecondCountableTopology N] :
    Dense { f : C^∞⟮IM, M; IN, N⟯ | IsTopologicallyStable IM IN f } :=
  (dense_properSmoothMap_iff_dense_of_compactSpace (IM := IM) (IN := IN)
    (IsTopologicallyStable IM IN)).mp mather_1973_proper_topological_stability_dense

end CompactSourceCorollaries

/-! ### Unconditional base cases and sharpness counterexamples under standard Lean axioms -/

section BaseCasesAndSharpness

section UnconditionalBaseCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- Unconditional base case for $0$-dimensional targets: every proper smooth map into a
$0$-dimensional manifold is smoothly stable, so the proper $C^\infty$-stable maps are dense in
`ProperSmoothMap IM IN M N`. -/
theorem dense_properSmoothMap_isSmoothlyStable_of_finrank_target_eq_zero
    [IsManifold IM ∞ M] (hdim : Module.finrank ℝ F = 0) :
    Dense { f : ProperSmoothMap IM IN M N | IsSmoothlyStable IM IN f.val } := by
  have huniv :
      { f : ProperSmoothMap IM IN M N | IsSmoothlyStable IM IN f.val } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ isSmoothlyStable_of_finrank_target_eq_zero hdim f.val
  rw [huniv]
  exact dense_univ

/-- Unconditional base case for $0$-dimensional targets: proper $C^0$-stable maps are dense in
`ProperSmoothMap IM IN M N`. -/
theorem dense_properSmoothMap_isTopologicallyStable_of_finrank_target_eq_zero
    [IsManifold IM ∞ M] (hdim : Module.finrank ℝ F = 0) :
    Dense { f : ProperSmoothMap IM IN M N | IsTopologicallyStable IM IN f.val } := by
  have huniv :
      { f : ProperSmoothMap IM IN M N | IsTopologicallyStable IM IN f.val } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ isTopologicallyStable_of_finrank_target_eq_zero hdim f.val
  rw [huniv]
  exact dense_univ

/-- Unconditional base case for empty source manifolds: proper $C^\infty$-stable maps are dense in
`ProperSmoothMap IM IN M N`. -/
theorem dense_properSmoothMap_isSmoothlyStable_of_isEmpty_source [IsEmpty M] :
    Dense { f : ProperSmoothMap IM IN M N | IsSmoothlyStable IM IN f.val } := by
  have huniv :
      { f : ProperSmoothMap IM IN M N | IsSmoothlyStable IM IN f.val } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ isSmoothlyStable_of_isEmpty_source f.val
  rw [huniv]
  exact dense_univ

/-- Unconditional base case for empty source manifolds: proper $C^0$-stable maps are dense in
`ProperSmoothMap IM IN M N`. -/
theorem dense_properSmoothMap_isTopologicallyStable_of_isEmpty_source [IsEmpty M] :
    Dense { f : ProperSmoothMap IM IN M N | IsTopologicallyStable IM IN f.val } := by
  have huniv :
      { f : ProperSmoothMap IM IN M N | IsTopologicallyStable IM IN f.val } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ isTopologicallyStable_of_isEmpty_source f.val
  rw [huniv]
  exact dense_univ

end UnconditionalBaseCases

/-- Every smooth map from the $0$-dimensional Euclidean space `ℝ⁰` into `ℝᵖ` is smoothly stable:
`ℝ⁰` is a single point, so any two smooth maps `ℝ⁰ → ℝᵖ` are $C^\infty$-equivalent via a
translation of `ℝᵖ`. -/
theorem isSmoothlyStable_euclideanSpace_fin_zero (p : ℕ)
    (f : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓡 p, EuclideanSpace ℝ (Fin p)⟯) :
    IsSmoothlyStable (𝓡 0) (𝓡 p) f := by
  rw [isSmoothlyStable_def]
  let _ := whitneyCInfTopology (IM := 𝓡 0) (IN := 𝓡 p)
    (M := EuclideanSpace ℝ (Fin 0)) (N := EuclideanSpace ℝ (Fin p))
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ f, fun g _ ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin p) := g 0 - f 0
  let Ψ : EuclideanSpace ℝ (Fin p) ≃ₘ^∞⟮𝓡 p, 𝓡 p⟯ EuclideanSpace ℝ (Fin p) :=
    { toEquiv := Equiv.addRight c
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  rw [areSmoothlyEquivalent_def]
  refine ⟨Diffeomorph.refl (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞, Ψ, ?_⟩
  funext x
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  change g 0 = f 0 + (g 0 - f 0)
  abel

/-- Unconditional base case for `ℝ⁰ → ℝᵖ`: every proper smooth map `ℝ⁰ → ℝᵖ` is smoothly stable,
so proper $C^\infty$-stable maps are dense in `ProperSmoothMap (𝓡 0) (𝓡 p) ℝ⁰ ℝᵖ`. -/
theorem dense_properSmoothMap_isSmoothlyStable_euclideanSpace_fin_zero (p : ℕ) :
    Dense { f : ProperSmoothMap (𝓡 0) (𝓡 p) (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 0) (𝓡 p) f.val } := by
  have huniv :
      { f : ProperSmoothMap (𝓡 0) (𝓡 p) (EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 0) (𝓡 p) f.val } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ isSmoothlyStable_euclideanSpace_fin_zero p f.val
  rw [huniv]
  exact dense_univ

/-- Zero-axiom witness for the first nice-dimension regime `7n < 6p + 8 ∧ n + 4 ≤ p`:
for `(n, p) = (0, 4)`, `ProperSmoothMap (𝓡 0) (𝓡 4) ℝ⁰ ℝ⁴` is nonempty and proper $C^\infty$-stable
maps are dense in it. -/
theorem exists_niceDimension_regime1_dense_isSmoothlyStable :
    ∃ n p : ℕ, (7 * n < 6 * p + 8 ∧ n + 4 ≤ p) ∧
      Nonempty (ProperSmoothMap (𝓡 n) (𝓡 p) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin p))) ∧
      Dense { f : ProperSmoothMap (𝓡 n) (𝓡 p) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 n) (𝓡 p) f.val } :=
  ⟨0, 4, by omega,
    ⟨⟨ContMDiffMap.const (0 : EuclideanSpace ℝ (Fin 4)), isProperMap_of_compactSpace _⟩⟩,
    dense_properSmoothMap_isSmoothlyStable_euclideanSpace_fin_zero 4⟩

/-- Zero-axiom witness for the second nice-dimension regime `7n < 6p + 9 ∧ n ≤ p ∧ p ≤ n + 3`:
for `(n, p) = (0, 1)`, `ProperSmoothMap (𝓡 0) (𝓡 1) ℝ⁰ ℝ¹` is nonempty and proper $C^\infty$-stable
maps are dense in it. -/
theorem exists_niceDimension_regime2_dense_isSmoothlyStable :
    ∃ n p : ℕ, (7 * n < 6 * p + 9 ∧ n ≤ p ∧ p ≤ n + 3) ∧
      Nonempty (ProperSmoothMap (𝓡 n) (𝓡 p) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin p))) ∧
      Dense { f : ProperSmoothMap (𝓡 n) (𝓡 p) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 n) (𝓡 p) f.val } :=
  ⟨0, 1, by omega,
    ⟨⟨ContMDiffMap.const (0 : EuclideanSpace ℝ (Fin 1)), isProperMap_of_compactSpace _⟩⟩,
    dense_properSmoothMap_isSmoothlyStable_euclideanSpace_fin_zero 1⟩

/-- Zero-axiom witness for the third nice-dimension regime `p < 8 ∧ n = p + 1`:
for `(n, p) = (1, 0)`, `ProperSmoothMap (𝓡 1) (𝓡 0) S¹ ℝ⁰` is nonempty and proper $C^\infty$-stable
maps are dense in it. -/
theorem exists_niceDimension_regime3_dense_isSmoothlyStable :
    ∃ n p : ℕ, (p < 8 ∧ n = p + 1) ∧
      Nonempty (ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p))) ∧
      Dense { f : ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 n) (𝓡 p) f.val } :=
  ⟨1, 0, by omega,
    ⟨⟨ContMDiffMap.const (0 : EuclideanSpace ℝ (Fin 0)), isProperMap_of_compactSpace _⟩⟩,
    dense_properSmoothMap_isSmoothlyStable_of_finrank_target_eq_zero (by simp)⟩

/-- Zero-axiom witness for the fourth nice-dimension regime `p < 6 ∧ n = p + 2`:
for `(n, p) = (2, 0)`, `ProperSmoothMap (𝓡 2) (𝓡 0) S² ℝ⁰` is nonempty and proper $C^\infty$-stable
maps are dense in it. -/
theorem exists_niceDimension_regime4_dense_isSmoothlyStable :
    ∃ n p : ℕ, (p < 6 ∧ n = p + 2) ∧
      Nonempty (ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p))) ∧
      Dense { f : ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 n) (𝓡 p) f.val } :=
  ⟨2, 0, by omega,
    ⟨⟨ContMDiffMap.const (0 : EuclideanSpace ℝ (Fin 0)), isProperMap_of_compactSpace _⟩⟩,
    dense_properSmoothMap_isSmoothlyStable_of_finrank_target_eq_zero (by simp)⟩

/-- Zero-axiom witness for the fifth nice-dimension regime `p < 7 ∧ p + 3 ≤ n`:
for `(n, p) = (3, 0)`, `ProperSmoothMap (𝓡 3) (𝓡 0) S³ ℝ⁰` is nonempty and proper $C^\infty$-stable
maps are dense in it. -/
theorem exists_niceDimension_regime5_dense_isSmoothlyStable :
    ∃ n p : ℕ, (p < 7 ∧ p + 3 ≤ n) ∧
      Nonempty (ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p))) ∧
      Dense { f : ProperSmoothMap (𝓡 n) (𝓡 p)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin p)) | IsSmoothlyStable (𝓡 n) (𝓡 p) f.val } :=
  ⟨3, 0, by omega,
    ⟨⟨ContMDiffMap.const (0 : EuclideanSpace ℝ (Fin 0)), isProperMap_of_compactSpace _⟩⟩,
    dense_properSmoothMap_isSmoothlyStable_of_finrank_target_eq_zero (by simp)⟩

/-- Hypothesis-sharpness witness for `PaperLib.Manifold.mather_1971_proper_smooth_stability_dense`:
the nonemptiness assumption `Nonempty M` cannot be omitted. For the empty $9$-manifold `M = Empty`
mapped into `EuclideanSpace ℝ (Fin 9)`, every proper map is smoothly stable so density holds,
whereas `(9, 9)` is outside the nice dimensions. -/
theorem not_mather_smooth_stability_biconditional_of_isEmpty :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 9)) Empty :=
      ChartedSpace.empty (EuclideanSpace ℝ (Fin 9)) Empty
    ¬ (Dense { f : ProperSmoothMap (𝓡 9) (𝓡 9) Empty (EuclideanSpace ℝ (Fin 9)) |
          IsSmoothlyStable (𝓡 9) (𝓡 9) f.val } ↔
        IsNiceDimension (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))) := by
  intro _ hiff
  have hdense :
      Dense { f : ProperSmoothMap (𝓡 9) (𝓡 9) Empty (EuclideanSpace ℝ (Fin 9)) |
        IsSmoothlyStable (𝓡 9) (𝓡 9) f.val } :=
    dense_properSmoothMap_isSmoothlyStable_of_isEmpty_source
  have hnice : IsNiceDimension 9 9 := by
    simpa [finrank_euclideanSpace_fin] using hiff.mp hdense
  exact not_isNiceDimension_9_9 hnice

/-- Hypothesis-sharpness witness for `PaperLib.Manifold.mather_1971_proper_smooth_stability_dense`:
the existence assumption `Nonempty (ProperSmoothMap IM IN M N)` cannot be omitted even when both `M`
and `N` are nonempty second-countable Hausdorff manifolds. For `M = ℝ⁹` and the compact unit
$9$-sphere `N = S⁹`, there is no proper smooth map `M → N`, so density holds vacuously in the
empty space `ProperSmoothMap`, whereas `(9, 9)` is outside the nice dimensions. -/
theorem not_mather_smooth_stability_biconditional_of_noncompact_to_compact :
    ¬ (Dense { f : ProperSmoothMap (𝓡 9) (𝓡 9) (EuclideanSpace ℝ (Fin 9))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 10)) 1) |
          IsSmoothlyStable (𝓡 9) (𝓡 9) f.val } ↔
        IsNiceDimension (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))) := by
  intro hiff
  have hEmpty : IsEmpty (ProperSmoothMap (𝓡 9) (𝓡 9) (EuclideanSpace ℝ (Fin 9))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 10)) 1)) := by
    refine ⟨fun f ↦ ?_⟩
    have hcomp_univ : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 9))) := by
      have hK : IsCompact (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 10)) 1)) :=
        isCompact_univ
      have hpre := f.property.isCompact_preimage hK
      simpa using hpre
    exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hcomp_univ)
  have hdense : Dense { f : ProperSmoothMap (𝓡 9) (𝓡 9) (EuclideanSpace ℝ (Fin 9))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 10)) 1) |
      IsSmoothlyStable (𝓡 9) (𝓡 9) f.val } := by
    rw [dense_iff_inter_open]
    intro U _ ⟨f, _⟩
    exact hEmpty.elim f
  have hnice : IsNiceDimension 9 9 := by
    simpa [finrank_euclideanSpace_fin] using hiff.mp hdense
  exact not_isNiceDimension_9_9 hnice

end BaseCasesAndSharpness

end PaperLib.Manifold
