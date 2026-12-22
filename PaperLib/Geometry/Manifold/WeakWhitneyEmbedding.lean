module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean

/-!
# Weak Whitney Embedding Theorem

This module proves the classical weak Whitney embedding theorem for compact Hausdorff smooth
boundaryless manifolds: every compact Hausdorff smooth boundaryless manifold `M` modelled on a
finite-dimensional real normed space `E` of dimension `n = Module.finrank ℝ E` admits a smooth
embedding into `EuclideanSpace ℝ (Fin (2 * n + 1))`.

The entire proof is formalized under standard Lean axioms.

## Proof outline

1. Starting from a smooth embedding of `M` into some high-dimensional Euclidean space
   `EuclideanSpace ℝ (Fin N)` (provided by
   `TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`), we treat the two regimes
   `N ≤ 2 * n + 1` and `N > 2 * n + 1`:
   - If `N ≤ 2 * n + 1`, we compose with the coordinate-padding continuous linear inclusion
     `EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1))`.
   - If `k + 1 > 2 * n + 1`, we reduce the ambient dimension by one
     (`Manifold.exists_smoothEmbedding_euclidean_pred`): consider the smooth secant cone map
     `Σ : ℝ × (M × M) → ℝ^(k+1)`, `(t, x, y) ↦ t • (e x - e y)`, and the smooth tangent image map
     `T : TangentBundle I M → ℝ^(k+1)`, `p ↦ (tangentMap I 𝓘(ℝ, ℝ^(k+1)) e p).2`.
     Both domain manifolds are Lindelöf and have model dimensions `2 * n + 1 < k + 1` and
     `2 * n < k + 1`, respectively. By the low-dimensional case of Sard's theorem
     (`MDifferentiable.isNullSet_range_of_finrank_lt_finrank`), `Set.range Σ ∪ Set.range T` is a
     null set in `ℝ^(k+1)`, hence has dense complement. Choosing a nonzero vector `v` outside
     `Set.range Σ ∪ Set.range T` and projecting orthogonally onto `(Submodule.span ℝ {v})ᗮ ≃ ℝ^k`
     yields an injective proper smooth immersion, hence a smooth embedding into `ℝ^k`.
2. Inducting on `N` down to `2 * n + 1` yields the weak Whitney embedding theorem
   (`Manifold.exists_smoothEmbedding_euclidean_two_mul_add_one`) and its unbundled counterpart
   (`Manifold.exists_isSmoothEmbedding_euclidean_two_mul_add_one`).

## Main results

* `Manifold.exists_smoothEmbedding_euclidean_pred`: dimension reduction by generic orthogonal
  projection from `ℝ^(k+1)` to `ℝ^k` whenever `2 * dim M + 1 < k + 1`.
* `Manifold.exists_smoothEmbedding_euclidean_two_mul_add_one`: every compact Hausdorff smooth
  boundaryless manifold of dimension `n` embeds smoothly into `ℝ^(2 * n + 1)`.
* `Manifold.exists_isSmoothEmbedding_euclidean_two_mul_add_one`: unbundled form yielding a smooth
  embedding that is a closed topological embedding with injective manifold differential at every
  point.
* `Manifold.exists_smoothEmbedding_euclidean_two_mul_add_one_sphere` and
  `Manifold.exists_smoothEmbedding_euclidean_two_mul_add_one_circle`: concrete instantiations on
  spheres `S^n` and the circle `S^1`.

## References

* H. Whitney, *Differentiable manifolds*, Ann. of Math. (2) **37** (1936), 645–680.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.15.
* Yiting Duan, Yi Guo, Jack Yang, Ming Yin, *Causal Discovery in Symmetric Dynamic Systems with
  Convergent Cross Mapping*, arXiv:2505.04815 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section PrivateHelpers

/-- The total space of the tangent bundle of a compact `C^1` manifold modelled on a
finite-dimensional real space is Lindelöf: finitely many chart sources cover `M`, and the preimage
of each chart source is homeomorphic to an open subset of the second-countable model space
`H × E`. -/
private theorem lindelofSpace_tangentBundle_of_compactSpace [IsManifold I 1 M] [CompactSpace M] :
    LindelofSpace (TangentBundle I M) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology (ModelProd H E) :=
    inferInstanceAs (SecondCountableTopology (H × E))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  refine isLindelof_univ_iff.1 ?_
  have hcover : (univ : Set (TangentBundle I M)) =
      ⋃ x ∈ s, (chartAt (ModelProd H E)
        (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M)).source := by
    ext p
    simp only [mem_univ, mem_iUnion, true_iff]
    have hp : p.proj ∈ ⋃ x ∈ s, (chartAt H x).source := hs (mem_univ p.proj)
    simp only [mem_iUnion] at hp
    obtain ⟨x, hxs, hpx⟩ := hp
    refine ⟨x, hxs, ?_⟩
    simpa using hpx
  rw [hcover]
  refine s.finite_toSet.isLindelof_biUnion fun x _ ↦ ?_
  let φ := chartAt (ModelProd H E) (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M)
  have htarget : IsLindelof φ.target := HereditarilyLindelofSpace.isLindelof φ.target
  rw [← φ.symm_image_target_eq_source]
  exact htarget.image_of_continuousOn φ.continuousOn_symm

/-- Given a nonzero vector `v` in `ℝ^(k+1)`, orthogonal projection onto `(span ℝ {v})ᗮ` composed
with an orthonormal basis identification `(span ℝ {v})ᗮ ≃ₗᵢ[ℝ] ℝ^k` gives a continuous linear map
`ℝ^(k+1) →L[ℝ] ℝ^k` whose kernel is precisely `span ℝ {v}`. -/
private theorem exists_clm_ker_eq_span_singleton {k : ℕ}
    {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : v ≠ 0) :
    ∃ π : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ w, π w = 0 ↔ w ∈ Submodule.span ℝ {v} := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 1))) := Submodule.span ℝ {v}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 1))) := Lᗮ
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hv
  have hW : Module.finrank ℝ W = k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [hL, finrank_euclideanSpace_fin] at hsum
    dsimp only [W]
    omega
  let b : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let π : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Submodule.orthogonalProjectionOnto W)
  refine ⟨π, fun w ↦ ?_⟩
  change b.repr (Submodule.orthogonalProjectionOnto W w) = 0 ↔ w ∈ L
  rw [LinearIsometryEquiv.map_eq_zero_iff, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  simp only [W, Submodule.orthogonal_orthogonal]

/-- Coordinate-padding continuous linear inclusion `ℝ^N →L[ℝ] ℝ^d` for `N ≤ d`, together with its
injectivity. -/
private theorem exists_injective_clm_euclidean_of_le {N d : ℕ} (hNd : N ≤ d) :
    ∃ ι : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin d), Function.Injective ι := by
  let f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin d ↦
        if hi : i.val < N then v ⟨i.val, hi⟩ else 0
      map_add' := fun v w ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  refine ⟨f.toContinuousLinearMap, fun v w hvw ↦ ?_⟩
  ext j
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u (Fin.castLE hNd j)) hvw
  simpa [f, j.isLt] using hj

omit [FiniteDimensional ℝ E] in
/-- Postcomposing a smooth embedding into a Euclidean space with a continuous linear map whose
composition with `e` is injective and preserves injectivity of `mfderiv` yields a smooth embedding
whenever `M` is compact. -/
private theorem smoothEmbedding_comp_clm_of_compact [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] {m l : ℕ}
    (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M
      (EuclideanSpace ℝ (Fin m)))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin l))
    (hinj : Function.Injective (L ∘ e))
    (hdiff : ∀ x : M, Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) (L ∘ e) x)) :
    Nonempty (TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞ M
      (EuclideanSpace ℝ (Fin l))) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞ (L ∘ e) :=
    L.contDiff.contMDiff.comp e.contMDiff
  have himm : Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) ∞ (L ∘ e) :=
    hsmooth.isImmersion_of_injective_mfderiv (by simp) hdiff
  have hproper : IsProperMap (L ∘ e) := hsmooth.continuous.isProperMap
  exact ⟨TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (L ∘ e)
    (himm.isSmoothEmbedding_of_isProperMap hinj hproper)⟩

end PrivateHelpers

/-- **Generic projection dimension reduction (Whitney projection step).**
Given a compact smooth boundaryless manifold `M` of dimension `n = Module.finrank ℝ E` and a
smooth embedding `e : M ↪ ℝ^(k+1)` with `2 * n + 1 < k + 1`, there exists a smooth embedding of
`M` into `ℝ^k`, obtained by projecting orthogonally along a direction outside the null union of
the secant cone and the tangent image of `e`. -/
theorem exists_smoothEmbedding_euclidean_pred [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    {k : ℕ}
    (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ M
      (EuclideanSpace ℝ (Fin (k + 1))))
    (hk : 2 * Module.finrank ℝ E + 1 < k + 1) :
    Nonempty (TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ M
      (EuclideanSpace ℝ (Fin k))) := by
  let F := EuclideanSpace ℝ (Fin (k + 1))
  let F' := EuclideanSpace ℝ (Fin k)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : LindelofSpace (TangentBundle I M) := lindelofSpace_tangentBundle_of_compactSpace (I := I)
  -- Step 1: The secant cone map `Σ : ℝ × (M × M) → F`, `(t, x, y) ↦ t • (e x - e y)`, has null
  -- range in `F` because `dim (ℝ × M × M) = 2 * dim M + 1 < k + 1`.
  let secant : ℝ × (M × M) → F := fun p ↦ p.1 • (e p.2.1 - e p.2.2)
  have hsecant_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, F) ∞ secant :=
    contMDiff_fst.smul
      ((e.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).sub
        (e.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
  have hsecant_dim : Module.finrank ℝ (ℝ × (E × E)) < Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hsecant_null : TauCeti.IsNullSet 𝓘(ℝ, F) (range secant) :=
    (hsecant_smooth.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank hsecant_dim
  -- Step 2: The tangent image map `T : TM → F`, `p ↦ (tangentMap e p).2`, has null range in `F`
  -- because `dim (TM) = 2 * dim M < k + 1`.
  let tangImg : TangentBundle I M → F := fun p ↦ (tangentMap I 𝓘(ℝ, F) e p).snd
  have htang_smooth : ContMDiff I.tangent 𝓘(ℝ, F) ∞ tangImg :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp
      (e.contMDiff.contMDiff_tangentMap le_rfl)
  have htang_dim : Module.finrank ℝ (E × E) < Module.finrank ℝ F := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  have htang_null : TauCeti.IsNullSet 𝓘(ℝ, F) (range tangImg) :=
    (htang_smooth.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank htang_dim
  -- Step 3: Pick a nonzero direction `v` outside the null union `range secant ∪ range tangImg`.
  have hunion_null : TauCeti.IsNullSet 𝓘(ℝ, F) (range secant ∪ range tangImg) :=
    hsecant_null.union htang_null
  have hopen : IsOpen ({(0 : F)}ᶜ : Set F) := isClosed_singleton.isOpen_compl
  have hne : ({(0 : F)}ᶜ : Set F).Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ), fun h ↦ ?_⟩
    have h0 := congrArg (fun u : F ↦ u (0 : Fin (k + 1))) (mem_singleton_iff.1 h)
    simp at h0
  obtain ⟨v, hv_ne, hv_not_mem⟩ := hunion_null.dense_compl.inter_open_nonempty _ hopen hne
  have hv_secant : v ∉ range secant := fun h ↦ hv_not_mem (Or.inl h)
  have hv_tang : v ∉ range tangImg := fun h ↦ hv_not_mem (Or.inr h)
  have hv0 : v ≠ 0 := by simpa using hv_ne
  -- Step 4: Project orthogonally onto `(span ℝ {v})ᗮ ≃ ℝ^k` and verify injectivity & immersion.
  obtain ⟨π, hπ_ker⟩ := exists_clm_ker_eq_span_singleton hv0
  refine smoothEmbedding_comp_clm_of_compact e π ?_ ?_
  · -- Injectivity of `π ∘ e`: if `π (e x) = π (e y)`, then `e x - e y ∈ span ℝ {v}`.
    intro x y hxy
    have hdiff0 : π (e x - e y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hπ_ker _).1 hdiff0)
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc
      exact e.isEmbedding.injective (sub_eq_zero.1 hc.symm)
    · exfalso
      refine hv_secant ⟨(c⁻¹, (x, y)), ?_⟩
      change c⁻¹ • (e x - e y) = v
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · -- Injectivity of `mfderiv (π ∘ e) x`: kernel vectors map into `span ℝ {v}`.
    intro x
    rw [← TauCeti.injective_mvfderiv_iff]
    refine (LinearMap.ker_eq_bot (f := (mvfderiv I (π ∘ e) x).toLinearMap)).1 ?_
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hπ0 : π (mvfderiv I e x u) = 0 := by
      rw [← π.mvfderiv_comp_apply (e.contMDiff.mdifferentiableAt (by simp)) u]
      exact hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hπ_ker _).1 hπ0)
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc
      have hinj := (TauCeti.injective_mvfderiv_iff (I := I) (g := e) (x := x)).2
        (e.isImmersion.mfderiv_injective (by simp) x)
      exact hinj (by rw [← hc, map_zero])
    · exfalso
      refine hv_tang ⟨⟨x, c⁻¹ • u⟩, ?_⟩
      change (tangentMap I 𝓘(ℝ, F) e ⟨x, c⁻¹ • u⟩).snd = v
      rw [tangentMap_snd, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
        map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul,
        NormedSpace.fromTangentSpace_symm_apply]

/-- **Weak Whitney Embedding Theorem (bundled form).**
Every compact Hausdorff smooth boundaryless manifold `M` modelled on a finite-dimensional real
normed space `E` of dimension `n = Module.finrank ℝ E` admits a smooth embedding into
`EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
theorem exists_smoothEmbedding_euclidean_two_mul_add_one [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] :
    Nonempty (TauCeti.SmoothEmbedding I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
      M (EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)))) := by
  let d := 2 * Module.finrank ℝ E + 1
  obtain ⟨N, ⟨e₀⟩⟩ :=
    TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := I) (M := M)
  rcases le_or_gt N d with hle | hgt
  · obtain ⟨ι, hι⟩ := exists_injective_clm_euclidean_of_le hle
    refine smoothEmbedding_comp_clm_of_compact e₀ ι (hι.comp e₀.isEmbedding.injective) fun x ↦ ?_
    rw [← TauCeti.injective_mvfderiv_iff]
    intro u v huv
    rw [ι.mvfderiv_comp_apply (e₀.contMDiff.mdifferentiableAt (by simp)),
      ι.mvfderiv_comp_apply (e₀.contMDiff.mdifferentiableAt (by simp))] at huv
    exact ((TauCeti.injective_mvfderiv_iff (I := I) (g := e₀) (x := x)).2
      (e₀.isImmersion.mfderiv_injective (by simp) x)) (hι huv)
  · have hreduce : ∀ m : ℕ, d ≤ m →
        Nonempty (TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M
          (EuclideanSpace ℝ (Fin m))) →
        Nonempty (TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M
          (EuclideanSpace ℝ (Fin d))) := by
      intro m
      induction m with
      | zero =>
        intro hm
        omega
      | succ k ih =>
        intro hm ⟨e⟩
        rcases eq_or_lt_of_le hm with heq | hlt
        · exact heq ▸ ⟨e⟩
        · exact ih (by omega) (exists_smoothEmbedding_euclidean_pred e hlt)
    exact hreduce N (le_of_lt hgt) ⟨e₀⟩

/-- **Weak Whitney Embedding Theorem (unbundled form).**
Every compact Hausdorff smooth boundaryless manifold `M` of dimension `n = Module.finrank ℝ E`
admits a smooth map `e : M → ℝ^(2 * n + 1)` that is a smooth embedding, a closed topological
embedding, and has injective manifold differential at every point. -/
theorem exists_isSmoothEmbedding_euclidean_two_mul_add_one [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] :
    ∃ e : M → EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞ e ∧
      Topology.IsClosedEmbedding e ∧
      ∀ x : M, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) e x) := by
  obtain ⟨e⟩ := exists_smoothEmbedding_euclidean_two_mul_add_one (I := I) (M := M)
  exact ⟨e, e.isSmoothEmbedding,
    e.contMDiff.continuous.isClosedEmbedding e.isEmbedding.injective,
    fun x ↦ e.isImmersion.mfderiv_injective (by simp) x⟩

/-- Concrete instantiation of the weak Whitney embedding theorem on the unit `n`-sphere `S^n`,
giving a smooth embedding `S^n ↪ ℝ^(2 * n + 1)`. -/
theorem exists_smoothEmbedding_euclidean_two_mul_add_one_sphere (n : ℕ) :
    Nonempty (TauCeti.SmoothEmbedding (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ∞
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin (2 * n + 1)))) := by
  have : IsManifold (𝓡 n) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    IsManifold.of_le (n := ω) le_top
  have h := exists_smoothEmbedding_euclidean_two_mul_add_one
    (I := 𝓡 n) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- Concrete instantiation of the weak Whitney embedding theorem on the circle `S^1`,
giving a smooth embedding `S^1 ↪ ℝ^3`. -/
theorem exists_smoothEmbedding_euclidean_two_mul_add_one_circle :
    Nonempty (TauCeti.SmoothEmbedding (𝓡 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      Circle (EuclideanSpace ℝ (Fin 3))) := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have h := exists_smoothEmbedding_euclidean_two_mul_add_one (I := 𝓡 1) (M := Circle)
  rw [finrank_euclideanSpace_fin] at h
  exact h

end Manifold
