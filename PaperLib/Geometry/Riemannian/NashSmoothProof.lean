/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import PaperLib.Geometry.Riemannian.NashChartFrame
import PaperLib.Geometry.Riemannian.NashColorCover
import PaperLib.Geometry.Riemannian.NashLocalSphere
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.Lindelof

/-!
# Proof of Nash's Smooth Isometric Embedding Theorem

Assembles Nash's global `C^∞` isometric embedding of any second-countable Hausdorff boundaryless
smooth Riemannian manifold `(M, g)` of dimension `n = Module.finrank ℝ E` into
`ℝ^(nashEmbeddingDim n)`:

* Zero-dimensional manifolds (`n = 0`) are discrete and countable, embedded directly into `ℝ¹`.
* Positive-dimensional manifolds (`n ≥ 1`) are covered by adapted Nash charts
  (`exists_nash_adapted_chart`), refined into `n + 1` pairwise-disjoint color classes
  (`exists_colorable_open_refinement`), endowed with a smooth square-sum partition of unity
  `∑ c, ∑ᶠ k, (η c k x) ^ 2 = 1`, and glued using rotated local spherical isometric embeddings
  (`exists_local_spherical_isometric_embedding`, `capRotation`) packed orthogonally across the
  `n + 1` color blocks.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold Real

namespace TauCeti

/-! ### Block Packing, Orthogonality, and Geometric Tail Helpers -/

section GlobalHelpers

private def inclBlock {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (nashLocalDim n)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (nashEmbeddingDim n)) :=
  let e : Fin (n + 1) × Fin (nashLocalDim n) ≃ Fin (nashEmbeddingDim n) :=
    finProdFinEquiv.trans (finCongr (nashLocalDim_mul_succ hn))
  { toFun := fun v ↦ WithLp.toLp 2 fun idx ↦ if (e.symm idx).1 = c then v (e.symm idx).2 else 0
    map_add' := fun v w ↦ by
      ext idx
      simp only [PiLp.add_apply]
      split_ifs <;> simp
    map_smul' := fun r v ↦ by
      ext idx
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    norm_map' := fun v ↦ by
      have hsq : ‖WithLp.toLp 2 (fun idx : Fin (nashEmbeddingDim n) ↦
          if (e.symm idx).1 = c then v (e.symm idx).2 else 0)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        simp
      change ‖WithLp.toLp 2 (fun idx : Fin (nashEmbeddingDim n) ↦
          if (e.symm idx).1 = c then v (e.symm idx).2 else 0)‖ = ‖v‖
      nlinarith [norm_nonneg v,
        norm_nonneg (WithLp.toLp 2 fun idx : Fin (nashEmbeddingDim n) ↦
          if (e.symm idx).1 = c then v (e.symm idx).2 else 0)] }

private theorem inner_inclBlock_inclBlock {n : ℕ} (hn : 1 ≤ n) (c₁ c₂ : Fin (n + 1))
    (v w : EuclideanSpace ℝ (Fin (nashLocalDim n))) :
    inner ℝ (inclBlock hn c₁ v) (inclBlock hn c₂ w) = if c₁ = c₂ then inner ℝ v w else 0 := by
  let e : Fin (n + 1) × Fin (nashLocalDim n) ≃ Fin (nashEmbeddingDim n) :=
    finProdFinEquiv.trans (finCongr (nashLocalDim_mul_succ hn))
  rw [PiLp.inner_apply]
  change ∑ idx : Fin (nashEmbeddingDim n),
      (if (e.symm idx).1 = c₂ then w (e.symm idx).2 else 0) *
        (if (e.symm idx).1 = c₁ then v (e.symm idx).2 else 0) = _
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hc2 : c' = c₂
    · have hc1 : c' ≠ c₁ := fun h1 ↦ h (h1.symm.trans hc2)
      simp [hc1]
    · simp [hc2]

private theorem inner_sum_inclBlock {n : ℕ} (hn : 1 ≤ n)
    (v w : Fin (n + 1) → EuclideanSpace ℝ (Fin (nashLocalDim n))) :
    inner ℝ (∑ c : Fin (n + 1), inclBlock hn c (v c))
      (∑ c : Fin (n + 1), inclBlock hn c (w c)) =
      ∑ c : Fin (n + 1), inner ℝ (v c) (w c) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [inner_sum]
  simp [inner_inclBlock_inclBlock hn c₁]

private theorem norm_le_norm_sum_inclBlock {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (nashLocalDim n))) (c : Fin (n + 1)) :
    ‖v c‖ ≤ ‖∑ c' : Fin (n + 1), inclBlock hn c' (v c')‖ := by
  have hsq : ‖∑ c' : Fin (n + 1), inclBlock hn c' (v c')‖ ^ 2 =
      ∑ c' : Fin (n + 1), ‖v c'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_inclBlock hn v v]
    exact Finset.sum_congr rfl fun c' _ ↦ real_inner_self_eq_norm_sq (v c')
  have hle : ‖v c‖ ^ 2 ≤ ‖∑ c' : Fin (n + 1), inclBlock hn c' (v c')‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum (f := fun c' ↦ ‖v c'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ c)
  nlinarith [norm_nonneg (v c), norm_nonneg (∑ c' : Fin (n + 1), inclBlock hn c' (v c'))]

private theorem inner_fderiv_self_eq_zero_of_norm_const {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hf : ContDiff ℝ ∞ f) (hnorm : ∀ z, ‖f z‖ = R)
    (z u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ f z u) (f z) = 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiable (by simp) z).hasFDerivAt
  have hinner := hd.inner ℝ hd
  have hconst : (fun y ↦ inner ℝ (f y) (f y)) = fun _ ↦ R ^ 2 := funext fun y ↦ by
    rw [real_inner_self_eq_norm_sq, hnorm y]
  have h0 : fderiv ℝ (fun y ↦ inner ℝ (f y) (f y)) z = 0 := by
    rw [hconst, fderiv_fun_const]
  have heq := congrArg (fun L ↦ L u) (hinner.fderiv.symm.trans h0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at heq
  have hcomm := real_inner_comm (f z) (fderiv ℝ f z u)
  linarith

private def encPair (n : ℕ) (p : Fin (n + 1) × ℕ) : ℕ :=
  p.2 * (n + 1) + p.1.val

private theorem encPair_injective (n : ℕ) : Function.Injective (encPair n) := by
  intro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
  dsimp only [encPair] at h
  have hc1 := c₁.isLt
  have hc2 := c₂.isLt
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hc : c₁.val = c₂.val := by subst hk; omega
  exact Prod.ext (Fin.ext hc) hk

private theorem sum_inv_two_pow_range (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem sum_inv_two_pow_encPair_le_one (n : ℕ) (F : Finset (Fin (n + 1) × ℕ)) :
    ∑ p ∈ F, (1 / 2 : ℝ) ^ (encPair n p + 1) ≤ 1 := by
  let G : Finset ℕ := F.image (encPair n)
  have hrew : ∑ p ∈ F, (1 / 2 : ℝ) ^ (encPair n p + 1) =
      ∑ m ∈ G, (1 / 2 : ℝ) ^ (m + 1) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ encPair_injective n h]
  let M : ℕ := G.sup id + 1
  have hsub : G ⊆ Finset.range M := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  rw [hrew]
  calc ∑ m ∈ G, (1 / 2 : ℝ) ^ (m + 1)
      ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1 - (1 / 2 : ℝ) ^ M := sum_inv_two_pow_range M
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

private theorem contMDiffAt_finset_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) {f : ι → M → F} {x : M}
    (hf : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ, F) ∞ (f i) x) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffAt_const (c := (0 : F))
  | insert a t ha ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a t, f i y) =
        fun y ↦ f a y + ∑ i ∈ t, f i y := funext fun y ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiff_finset_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) {f : ι → M → F}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, F) ∞ (f i)) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ ∑ i ∈ s, f i y) :=
  fun _ ↦ contMDiffAt_finset_sum s fun i hi ↦ (hf i hi).contMDiffAt

private theorem mvfderiv_finset_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) {f : ι → M → F} {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, mvfderiv I (f i) x v := by
  classical
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ ∑ i ∈ t, f i y) x ∧
      mvfderiv I (fun y ↦ ∑ i ∈ t, f i y) x v = ∑ i ∈ t, mvfderiv I (f i) x v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      refine ⟨mdifferentiableAt_const, ?_⟩
      have h0 : mvfderiv I (fun _ : M ↦ (0 : F)) x = 0 :=
        (hasMFDerivAt_const (I := I) (0 : F) x).mfderiv
      rw [h0, zero_apply]
    | insert a t ha ih =>
      intro hft
      obtain ⟨hmd_t, hval_t⟩ := ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)
      have hmd_a := hft a (Finset.mem_insert_self a t)
      have heq : (fun y ↦ ∑ i ∈ insert a t, f i y) =
          fun y ↦ f a y + ∑ i ∈ t, f i y := funext fun y ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      refine ⟨hmd_a.add hmd_t, ?_⟩
      rw [mvfderiv_fun_add hmd_a hmd_t, add_apply, hval_t]
  exact (hmain s hf).2

private theorem mvfderiv_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {η : M → ℝ} {x : M} (hx : x ∉ tsupport η) :
    mvfderiv I η x = 0 := by
  have hzero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact ((hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero).mfderiv

end GlobalHelpers

/-! ### Square-Sum Smooth Partition of Unity -/

section SquarePartition

private theorem exists_unit_sq_partition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    {n : ℕ} {U : Fin (n + 1) → ℕ → Set M}
    (hU_open : ∀ c k, IsOpen (U c k))
    (hU_cov : (⋃ c, ⋃ k, U c k) = Set.univ) :
    ∃ η : Fin (n + 1) → ℕ → M → ℝ,
      (∀ c k, ContMDiff I 𝓘(ℝ) ∞ (η c k)) ∧
      (∀ c k x, 0 ≤ η c k x) ∧
      (∀ c k, tsupport (η c k) ⊆ U c k) ∧
      LocallyFinite (fun p : Fin (n + 1) × ℕ ↦ tsupport (η p.1 p.2)) ∧
      (∀ x : M, ∑ c : Fin (n + 1), ∑ᶠ k : ℕ, (η c k x) ^ 2 = 1) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : SigmaCompactSpace M := inferInstance
  let U' : Fin (n + 1) × ℕ → Set M := fun p ↦ U p.1 p.2
  have hU'_cov : (Set.univ : Set M) ⊆ ⋃ p : Fin (n + 1) × ℕ, U' p := by
    intro x _
    have hx : x ∈ ⋃ c, ⋃ k, U c k := by rw [hU_cov]; exact mem_univ x
    rcases mem_iUnion.mp hx with ⟨c, hxc⟩
    rcases mem_iUnion.mp hxc with ⟨k, hxck⟩
    exact mem_iUnion.mpr ⟨(c, k), hxck⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U'
    (fun p ↦ hU_open p.1 p.2) hU'_cov
  let S : M → ℝ := fun x ↦ ∑ᶠ p : Fin (n + 1) × ℕ, (ρ p x) ^ 2
  have hS_pos : ∀ x : M, 0 < S x := fun x ↦ by
    have hfin := ρ.locallyFinite.point_finite x
    have hne : ∃ p : Fin (n + 1) × ℕ, ρ p x ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ᶠ p : Fin (n + 1) × ℕ, ρ p x = 0 := by simp [hall]
      linarith [ρ.sum_eq_one (mem_univ x)]
    obtain ⟨p₀, hp₀⟩ := hne
    have hsupp_sub : Function.support (fun p : Fin (n + 1) × ℕ ↦ (ρ p x) ^ 2) ⊆ hfin.toFinset := by
      intro p hp
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at hp
      exact hfin.mem_toFinset.mpr hp
    have hSx : S x = ∑ p ∈ hfin.toFinset, (ρ p x) ^ 2 :=
      finsum_eq_sum_of_support_subset _ hsupp_sub
    rw [hSx]
    have hmem : p₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hp₀
    have hle := Finset.single_le_sum (f := fun p ↦ (ρ p x) ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    have hpos : 0 < (ρ p₀ x) ^ 2 := sq_pos_of_ne_zero hp₀
    linarith
  have hS_cd : ContMDiff I 𝓘(ℝ) ∞ S := fun x₀ ↦ by
    obtain ⟨N, hN, hNfin⟩ := ρ.locallyFinite x₀
    have hev : S =ᶠ[𝓝 x₀] fun y ↦ ∑ p ∈ hNfin.toFinset, (ρ p y) ^ 2 := by
      filter_upwards [hN] with y hy
      refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at hp
      exact hNfin.mem_toFinset.mpr ⟨y, hp, hy⟩
    have hsum_cd : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ∑ p ∈ hNfin.toFinset, (ρ p y) ^ 2) x₀ :=
      contMDiffAt_finset_sum hNfin.toFinset fun p _ ↦ ((ρ p).contMDiff.pow 2).contMDiffAt
    exact hsum_cd.congr_of_eventuallyEq hev
  let η : Fin (n + 1) → ℕ → M → ℝ := fun c k x ↦ ρ (c, k) x / √(S x)
  have hsupp_eq : ∀ c k, tsupport (η c k) = tsupport (ρ (c, k)) := fun c k ↦ by
    change closure (Function.support (η c k)) = closure (Function.support (ρ (c, k)))
    congr 1
    ext x
    simp only [Function.mem_support, η, div_ne_zero_iff, Real.sqrt_ne_zero',
      hS_pos x, and_true]
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · intro c k x
    have hsqrt_cd : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ √(S y)) x :=
      ((Real.contDiffAt_sqrt (hS_pos x).ne').contMDiffAt).comp x (hS_cd.contMDiffAt)
    exact ((ρ (c, k)).contMDiff.contMDiffAt).div₀ hsqrt_cd (Real.sqrt_pos.mpr (hS_pos x)).ne'
  · intro c k x
    exact div_nonneg (ρ.nonneg (c, k) x) (Real.sqrt_nonneg _)
  · intro c k
    rw [hsupp_eq c k]
    exact hρ_sub (c, k)
  · have hlf : LocallyFinite (fun p : Fin (n + 1) × ℕ ↦ tsupport (ρ p)) :=
      ρ.toPartitionOfUnity.locallyFinite_tsupport
    refine hlf.subset fun p ↦ ?_
    rw [hsupp_eq p.1 p.2]
  · intro x
    have hfin := ρ.locallyFinite.point_finite x
    let K : Finset ℕ := hfin.toFinset.image Prod.snd
    have hinner_k : ∀ c : Fin (n + 1),
        (∑ᶠ k : ℕ, (η c k x) ^ 2) = (∑ k ∈ K, (ρ (c, k) x) ^ 2) / S x := fun c ↦ by
      have hsub : Function.support (fun k : ℕ ↦ (η c k x) ^ 2) ⊆ K := by
        intro k hk
        rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at hk
        have hne : ρ (c, k) x ≠ 0 := by
          intro h0; apply hk; simp [η, h0]
        exact Finset.mem_image.mpr ⟨(c, k), hfin.mem_toFinset.mpr hne, rfl⟩
      rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [η]
      rw [div_pow, Real.sq_sqrt (hS_pos x).le]
    simp_rw [hinner_k, ← Finset.sum_div]
    have hprod_eq : ∑ c : Fin (n + 1), ∑ k ∈ K, (ρ (c, k) x) ^ 2 = S x := by
      rw [← Finset.sum_product']
      have hsupp : Function.support (fun p : Fin (n + 1) × ℕ ↦ (ρ p x) ^ 2) ⊆
          (((Finset.univ : Finset (Fin (n + 1))) ×ˢ K : Finset (Fin (n + 1) × ℕ)) :
            Set (Fin (n + 1) × ℕ)) := by
        intro p hp
        rw [Function.mem_support, ne_eq, sq_eq_zero_iff] at hp
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_univ p.1, Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr hp, rfl⟩⟩)
      exact (finsum_eq_sum_of_support_subset _ hsupp).symm
    rw [hprod_eq, div_self (hS_pos x).ne']

end SquarePartition

/-! ### Per-Chart Local Spherical Isometric Embedding with Residual Metric -/

section ChartEmbedding

private theorem exists_local_chart_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hn : 1 ≤ Module.finrank ℝ E)
    {W : Set M} {φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M}
    {ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ}
    (hr : 0 < r) (hW_open : IsOpen W)
    (hφ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ φ (Metric.ball 0 1))
    (hψ_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ ψ W)
    (hψ_ball : ∀ x ∈ W, ψ x ∈ Metric.ball 0 (1 / 2))
    (hψφ : ∀ z ∈ Metric.ball 0 1, ψ (φ z) = z)
    (hφψ : ∀ x ∈ W, φ (ψ x) = x)
    (hg_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ inner ℝ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I φ z
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I φ z
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j))) (Metric.ball 0 1))
    (hg_close : ∀ z ∈ Metric.ball 0 1, ∀ i j : Fin (Module.finrank ℝ E),
      |r⁻¹ ^ 2 * inner ℝ
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I φ z
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I φ z
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)) -
        nashBaseMetric (Module.finrank ℝ E) i j| ≤ 1 / (8 * (Module.finrank ℝ E : ℝ)))
    {η : Fin (Module.finrank ℝ E + 1) → ℕ → M → ℝ}
    (hη_cd : ∀ c k, ContMDiff I 𝓘(ℝ) ∞ (η c k))
    (hη_lf : LocallyFinite (fun p : Fin (Module.finrank ℝ E + 1) × ℕ ↦ tsupport (η p.1 p.2)))
    {C R : Fin (Module.finrank ℝ E + 1) × ℕ → ℝ}
    (hC_nn : ∀ p, 0 ≤ C p)
    (hC_bd : ∀ p (x : M) (v : TangentSpace I x), |mvfderiv I (η p.1 p.2) x v| ≤ C p * ‖v‖)
    (hR_pos : ∀ p, 0 < R p)
    (hR_small : ∀ p, R p ^ 2 * C p ^ 2 * (2 * (Module.finrank ℝ E : ℝ)) ≤
      (1 / (8 * (Module.finrank ℝ E : ℝ))) * (1 / 2 : ℝ) ^ (encPair (Module.finrank ℝ E) p + 1))
    (c₀ : Fin (Module.finrank ℝ E + 1)) (k₀ : ℕ) :
    let n := Module.finrank ℝ E
    ∃ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (nashLocalDim n))) (c_lip : ℝ),
      0 < c_lip ∧
      ContDiff ℝ ∞ f ∧
      (∀ z, ‖f z‖ = R (c₀, k₀)) ∧
      (∀ z, ‖(R (c₀, k₀))⁻¹ • f z -
        capRotation (two_le_nashLocalDim hn) (capAngle k₀)
          (EuclideanSpace.basisFun (Fin (nashLocalDim n)) ℝ
            ⟨nashLocalDim n - 1, Nat.sub_lt (nashLocalDim_pos hn) zero_lt_one⟩)‖ <
        capRadius k₀) ∧
      (∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
       ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
         c_lip * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖) ∧
      (∀ x ∈ W, ∀ v : TangentSpace I x,
        inner ℝ (mvfderiv I (f ∘ ψ) x v) (f (ψ x)) = 0) ∧
      (∀ x ∈ W, ∀ v w : TangentSpace I x,
        inner ℝ (mvfderiv I (f ∘ ψ) x v) (mvfderiv I (f ∘ ψ) x w) =
          inner ℝ v w - ∑ᶠ p : Fin (n + 1) × ℕ,
            R p ^ 2 * mvfderiv I (η p.1 p.2) x v * mvfderiv I (η p.1 p.2) x w) := by
  intro n
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let gφ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j z ↦
    inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j))
  let Ssub : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j z ↦
    ∑ᶠ p : Fin (n + 1) × ℕ,
      R p ^ 2 *
        mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)) *
        mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j))
  let gres : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j z ↦
    r⁻¹ ^ 2 * (gφ i j z - Ssub i j z)
  have hchain_η : ∀ p : Fin (n + 1) × ℕ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ i : Fin n,
        mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)) =
          fderiv ℝ (η p.1 p.2 ∘ φ) z (b i) := fun p z hz i ↦ by
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z :=
      (hφ_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hmd_η : MDifferentiableAt I 𝓘(ℝ) (η p.1 p.2) (φ z) :=
      (hη_cd p.1 p.2).mdifferentiable (by simp) (φ z)
    have hmv := mvfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I := I)
      (g := η p.1 p.2) (f := φ) z hmd_η hmd_φ (b i)
    rw [mvfderiv_eq_fderiv] at hmv
    exact hmv.symm
  have hSsub_cd : ∀ i j, ContDiffOn ℝ ∞ (Ssub i j) (Metric.ball 0 1) := fun i j z₀ hz₀ ↦ by
    obtain ⟨N, hN, hNfin⟩ := hη_lf (φ z₀)
    have hφ_cont : ContinuousAt φ z₀ :=
      (hφ_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)).continuousAt
    have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ φ ⁻¹' N ∈ 𝓝 z₀ :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀) (hφ_cont.preimage_mem_nhds hN)
    have hev : Ssub i j =ᶠ[𝓝 z₀] fun z ↦ ∑ p ∈ hNfin.toFinset,
        R p ^ 2 * fderiv ℝ (η p.1 p.2 ∘ φ) z (b i) * fderiv ℝ (η p.1 p.2 ∘ φ) z (b j) := by
      filter_upwards [hmem] with z ⟨hz1, hzN⟩
      have hsupp : Function.support (fun p : Fin (n + 1) × ℕ ↦
          R p ^ 2 *
            mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)) *
            mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j))) ⊆
          hNfin.toFinset := by
        intro p hp
        rw [Function.mem_support] at hp
        have hmem_t : φ z ∈ tsupport (η p.1 p.2) := by
          by_contra hnot
          have h0 := mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot
          exact hp (by simp [h0])
        exact hNfin.mem_toFinset.mpr ⟨φ z, hmem_t, hzN⟩
      rw [show Ssub i j z = ∑ p ∈ hNfin.toFinset, _ from
        finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hchain_η p z hz1 i, hchain_η p z hz1 j]
    have hsum_cd : ContDiffAt ℝ ∞ (fun z ↦ ∑ p ∈ hNfin.toFinset,
        R p ^ 2 * fderiv ℝ (η p.1 p.2 ∘ φ) z (b i) * fderiv ℝ (η p.1 p.2 ∘ φ) z (b j)) z₀ := by
      refine ContDiffAt.sum fun p _ ↦ ?_
      have hcomp_at : ContDiffAt ℝ ∞ (η p.1 p.2 ∘ φ) z₀ :=
        ((hη_cd p.1 p.2).comp_contMDiffOn hφ_cd).contDiffOn.contDiffAt
          (Metric.isOpen_ball.mem_nhds hz₀)
      have hdi : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ (η p.1 p.2 ∘ φ) z (b i)) z₀ :=
        (hcomp_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hdj : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ (η p.1 p.2 ∘ φ) z (b j)) z₀ :=
        (hcomp_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact (contDiffAt_const.mul hdi).mul hdj
    exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgres_cd : ∀ i j, ContDiffOn ℝ ∞ (gres i j) (Metric.ball 0 1) := fun i j ↦
    contDiffOn_const.mul ((hg_cd i j).sub (hSsub_cd i j))
  have hgres_symm : ∀ i j, ∀ z ∈ Metric.ball 0 1, gres i j z = gres j i z := fun i j z _ ↦ by
    dsimp only [gres, gφ, Ssub]
    rw [real_inner_comm]
    congr 2
    refine finsum_congr fun p ↦ by ring
  have hgres_close : ∀ i j, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
      |gres i j z - nashBaseMetric n i j| ≤ 1 / (4 * (n : ℝ)) := fun i j z hz ↦ by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.closedBall_subset_ball (by norm_num) hz
    have hdiag_bd : ∀ l : Fin n,
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b l)‖ ^ 2 ≤ r ^ 2 * (2 * (n : ℝ)) := by
      intro l
      have hcl := (abs_le.mp (hg_close z hz1 l l)).2
      rw [nashBaseMetric_apply] at hcl
      simp only [↓reduceIte] at hcl
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hinv8 : 1 / (8 * (n : ℝ)) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hsq_le : r⁻¹ ^ 2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b l)‖ ^ 2 ≤
          2 * (n : ℝ) := by
        rw [← real_inner_self_eq_norm_sq]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg r)
      have hcancel : r ^ 2 * (r⁻¹ ^ 2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b l)‖ ^ 2) =
          ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b l)‖ ^ 2 := by
        field_simp [hr.ne']
      linarith
    have hprod_norm : r⁻¹ ^ 2 *
        (‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)‖ *
          ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)‖) ≤ 2 * (n : ℝ) := by
      have h2 := two_mul_le_add_sq
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)‖
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)‖
      have hle : ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)‖ *
          ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)‖ ≤ r ^ 2 * (2 * (n : ℝ)) := by
        linarith [hdiag_bd i, hdiag_bd j]
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg r⁻¹)
      have hcancel : r⁻¹ ^ 2 * (r ^ 2 * (2 * (n : ℝ))) = 2 * (n : ℝ) := by
        field_simp [hr.ne']
      linarith
    have hfin := hη_lf.point_finite (φ z)
    have hSsub_eq : Ssub i j z = ∑ p ∈ hfin.toFinset,
        R p ^ 2 *
          mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)) *
          mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)) := by
      refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      have hmem : φ z ∈ tsupport (η p.1 p.2) := by
        by_contra hnot
        exact hp (by simp [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot])
      exact hfin.mem_toFinset.mpr hmem
    have hSsub_bd : r⁻¹ ^ 2 * |Ssub i j z| ≤ 1 / (8 * (n : ℝ)) := by
      let vi := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)
      let vj := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)
      rw [hSsub_eq]
      calc r⁻¹ ^ 2 * |∑ p ∈ hfin.toFinset,
              R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) vi * mvfderiv I (η p.1 p.2) (φ z) vj|
          ≤ r⁻¹ ^ 2 * ∑ p ∈ hfin.toFinset,
              |R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) vi * mvfderiv I (η p.1 p.2) (φ z) vj| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg r⁻¹)
        _ = ∑ p ∈ hfin.toFinset,
              r⁻¹ ^ 2 * (R p ^ 2 *
                |mvfderiv I (η p.1 p.2) (φ z) vi| * |mvfderiv I (η p.1 p.2) (φ z) vj|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (R p))]
        _ ≤ ∑ p ∈ hfin.toFinset,
              (1 / (8 * (n : ℝ))) * (1 / 2 : ℝ) ^ (encPair n p + 1) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hbi := hC_bd p (φ z) vi
            have hbj := hC_bd p (φ z) vj
            have hmul_ij : |mvfderiv I (η p.1 p.2) (φ z) vi| *
                |mvfderiv I (η p.1 p.2) (φ z) vj| ≤ C p ^ 2 * (‖vi‖ * ‖vj‖) := by
              have h1 := mul_le_mul hbi hbj (abs_nonneg _)
                (mul_nonneg (hC_nn p) (norm_nonneg _))
              have hring : C p * ‖vi‖ * (C p * ‖vj‖) = C p ^ 2 * (‖vi‖ * ‖vj‖) := by ring
              linarith
            have h2 : r⁻¹ ^ 2 * (R p ^ 2 *
                |mvfderiv I (η p.1 p.2) (φ z) vi| * |mvfderiv I (η p.1 p.2) (φ z) vj|) ≤
                R p ^ 2 * C p ^ 2 * (2 * (n : ℝ)) := by
              have hstep1 : r⁻¹ ^ 2 * (R p ^ 2 *
                  (|mvfderiv I (η p.1 p.2) (φ z) vi| * |mvfderiv I (η p.1 p.2) (φ z) vj|)) ≤
                  R p ^ 2 * C p ^ 2 * (r⁻¹ ^ 2 * (‖vi‖ * ‖vj‖)) := by
                have := mul_le_mul_of_nonneg_left hmul_ij
                  (mul_nonneg (sq_nonneg r⁻¹) (sq_nonneg (R p)))
                linarith
              have hstep2 := mul_le_mul_of_nonneg_left hprod_norm
                (mul_nonneg (sq_nonneg (R p)) (sq_nonneg (C p)))
              linarith
            exact h2.trans (hR_small p)
        _ = (1 / (8 * (n : ℝ))) * ∑ p ∈ hfin.toFinset, (1 / 2 : ℝ) ^ (encPair n p + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / (8 * (n : ℝ))) * 1 := by
            have hnn : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_left (sum_inv_two_pow_encPair_le_one n hfin.toFinset) hnn
        _ = 1 / (8 * (n : ℝ)) := mul_one _
    have hsplit : gres i j z - nashBaseMetric n i j =
        (r⁻¹ ^ 2 * gφ i j z - nashBaseMetric n i j) - r⁻¹ ^ 2 * Ssub i j z := by
      dsimp only [gres]; ring
    rw [hsplit]
    calc |(r⁻¹ ^ 2 * gφ i j z - nashBaseMetric n i j) - r⁻¹ ^ 2 * Ssub i j z|
        ≤ |r⁻¹ ^ 2 * gφ i j z - nashBaseMetric n i j| + |r⁻¹ ^ 2 * Ssub i j z| := abs_sub _ _
      _ = |r⁻¹ ^ 2 * gφ i j z - nashBaseMetric n i j| + r⁻¹ ^ 2 * |Ssub i j z| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
      _ ≤ 1 / (8 * (n : ℝ)) + 1 / (8 * (n : ℝ)) := add_le_add (hg_close z hz1 i j) hSsub_bd
      _ = 1 / (4 * (n : ℝ)) := by ring
  -- Apply local spherical isometric embedding with radius `R(c₀,k₀) / r` and cap `capRadius k₀`
  obtain ⟨ftilde, c_tilde, hc_tilde_pos, hft_cd, hft_norm, hft_cap, hft_lip, hft_met⟩ :=
    exists_local_spherical_isometric_embedding hn hgres_cd hgres_symm hgres_close
      (div_pos (hR_pos (c₀, k₀)) hr) (capRadius_pos k₀)
  let O := capRotation (two_le_nashLocalDim hn) (capAngle k₀)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (nashLocalDim n)) :=
    fun z ↦ O (r • ftilde z)
  have hf_cd : ContDiff ℝ ∞ f :=
    O.toContinuousLinearMap.contDiff.comp (hft_cd.const_smul r)
  have hf_norm : ∀ z, ‖f z‖ = R (c₀, k₀) := fun z ↦ by
    dsimp only [f]
    rw [O.norm_map, norm_smul, Real.norm_of_nonneg hr.le, hft_norm z,
      mul_div_cancel₀ _ hr.ne']
  have hf_fderiv : ∀ z u, fderiv ℝ f z u = O (r • fderiv ℝ ftilde z u) := fun z u ↦ by
    have hd : HasFDerivAt f ((O.toContinuousLinearMap.comp (r • fderiv ℝ ftilde z))) z :=
      O.toContinuousLinearMap.hasFDerivAt.comp z
        ((hft_cd.differentiable (by simp) z).hasFDerivAt.const_smul r)
    rw [hd.fderiv]
    rfl
  refine ⟨f, r * c_tilde, mul_pos hr hc_tilde_pos, hf_cd, hf_norm, ?_, ?_, ?_, ?_⟩
  · intro z
    let eL := EuclideanSpace.basisFun (Fin (nashLocalDim n)) ℝ
      ⟨nashLocalDim n - 1, Nat.sub_lt (nashLocalDim_pos hn) zero_lt_one⟩
    have hsmul : (R (c₀, k₀))⁻¹ • f z = O ((R (c₀, k₀) / r)⁻¹ • ftilde z) := by
      dsimp only [f]
      rw [← map_smul, smul_smul]
      congr 2
      field_simp [hr.ne', (hR_pos (c₀, k₀)).ne']
    rw [hsmul, ← map_sub, O.norm_map]
    exact hft_cap z
  · intro z₁ hz₁ z₂ hz₂
    dsimp only [f]
    rw [← map_sub, O.norm_map, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hft_lip z₁ hz₁ z₂ hz₂) hr.le
  · intro x hxW v
    obtain ⟨z, hz_half, rfl⟩ :
        ∃ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), φ z = x :=
      ⟨ψ x, hψ_ball x hxW, hφψ x hxW⟩
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz_half
    have hψz : ψ (φ z) = z := hψφ z hz1
    have hmd_ψ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) :=
      (hψ_cd.contMDiffAt (hW_open.mem_nhds hxW)).mdifferentiableAt (by simp)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashLocalDim n))) f (ψ (φ z)) :=
      hf_cd.contMDiff.mdifferentiable (by simp) _
    have hmv := mvfderiv_comp_apply (I' := I) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (g := f) (f := ψ) (φ z) hmd_f hmd_ψ v
    rw [mvfderiv_eq_fderiv] at hmv
    change mvfderiv I (f ∘ ψ) (φ z) v =
      fderiv ℝ f (ψ (φ z)) (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) v) at hmv
    rw [hmv, hψz]
    exact inner_fderiv_self_eq_zero_of_norm_const hf_cd hf_norm z _
  · intro x hxW v w
    obtain ⟨z, hz_half, rfl⟩ :
        ∃ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), φ z = x :=
      ⟨ψ x, hψ_ball x hxW, hφψ x hxW⟩
    have hz_cl : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      Metric.ball_subset_closedBall hz_half
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz_half
    have hψz : ψ (φ z) = z := hψφ z hz1
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z :=
      (hφ_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hz1)).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) :=
      (hψ_cd.contMDiffAt (hW_open.mem_nhds hxW)).mdifferentiableAt (by simp)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashLocalDim n))) f (ψ (φ z)) :=
      hf_cd.contMDiff.mdifferentiable (by simp) _
    let uv : EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) v
    let uw : EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) w
    have hφψ_ev : (φ ∘ ψ) =ᶠ[𝓝 (φ z)] id :=
      Filter.eventuallyEq_of_mem (hW_open.mem_nhds hxW) fun y hy ↦ hφψ y hy
    have hmf_id : mfderiv I I (φ ∘ ψ) (φ z) = ContinuousLinearMap.id ℝ (TangentSpace I (φ z)) :=
      ((hasMFDerivAt_id (I := I) (x := φ z)).congr_of_eventuallyEq hφψ_ev).mfderiv
    have hdφ : ∀ t : TangentSpace I (φ z),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) t) = t := fun t ↦ by
      have hmd_φ' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (ψ (φ z)) := by
        rwa [hψz]
      have hcomp := mfderiv_comp (φ z) hmd_φ' hmd_ψ
      revert hcomp
      rw [hψz, hmf_id]
      intro hcomp
      exact (congrArg (fun L ↦ L t) hcomp).symm
    have hmv_eq : ∀ t : TangentSpace I (φ z),
        mvfderiv I (f ∘ ψ) (φ z) t =
          fderiv ℝ f z (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) t) := fun t ↦ by
      have hmv := mvfderiv_comp_apply (I' := I) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (g := f) (f := ψ) (φ z) hmd_f hmd_ψ t
      rw [mvfderiv_eq_fderiv] at hmv
      change mvfderiv I (f ∘ ψ) (φ z) t =
        fderiv ℝ f (ψ (φ z)) (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) t) at hmv
      rwa [hψz] at hmv
    have hbasis : ∀ i j : Fin n,
        inner ℝ (fderiv ℝ f z (b i)) (fderiv ℝ f z (b j)) = gφ i j z - Ssub i j z := fun i j ↦ by
      rw [hf_fderiv z (b i), hf_fderiv z (b j), O.inner_map_map,
        real_inner_smul_left, real_inner_smul_right, hft_met z hz_cl i j]
      dsimp only [gres]
      field_simp [hr.ne']
    have hexp : ∀ u : EuclideanSpace ℝ (Fin n), u = ∑ i : Fin n, u i • b i := fun u ↦ by
      ext j; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    let dφ : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (φ z) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z
    have hv_exp : v = ∑ i : Fin n, uv i • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i) := by
      have h1 : dφ uv = v := hdφ v
      rw [← h1]
      conv_lhs => rw [hexp uv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul dφ (uv i) (b i)
    have hw_exp : w = ∑ j : Fin n, uw j • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j) := by
      have h1 : dφ uw = w := hdφ w
      rw [← h1]
      conv_lhs => rw [hexp uw]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul dφ (uw j) (b j)
    have hlin_f : inner ℝ (mvfderiv I (f ∘ ψ) (φ z) v) (mvfderiv I (f ∘ ψ) (φ z) w) =
        ∑ i : Fin n, ∑ j : Fin n, uv i * uw j * (gφ i j z - Ssub i j z) := by
      rw [hmv_eq v, hmv_eq w]
      conv_lhs =>
        rw [hexp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) v),
          hexp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) w)]
      rw [map_sum, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hbasis i j]
      ring
    have hlin_g : inner ℝ v w = ∑ i : Fin n, ∑ j : Fin n, uv i * uw j * gφ i j z := by
      conv_lhs => rw [hv_exp, hw_exp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only [gφ]; ring
    have hfin := hη_lf.point_finite (φ z)
    have hlin_S : ∑ i : Fin n, ∑ j : Fin n, uv i * uw j * Ssub i j z =
        ∑ᶠ p : Fin (n + 1) × ℕ,
          R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) v * mvfderiv I (η p.1 p.2) (φ z) w := by
      have hSsub_fin : ∀ i j : Fin n, Ssub i j z = ∑ p ∈ hfin.toFinset,
          R p ^ 2 *
            mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i)) *
            mvfderiv I (η p.1 p.2) (φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)) :=
        fun i j ↦ finsum_eq_sum_of_support_subset _ fun p hp ↦ by
          rw [Function.mem_support] at hp
          exact hfin.mem_toFinset.mpr (by
            by_contra hnot
            exact hp (by simp [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot]))
      have hrhs_fin : (∑ᶠ p : Fin (n + 1) × ℕ,
          R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) v * mvfderiv I (η p.1 p.2) (φ z) w) =
          ∑ p ∈ hfin.toFinset,
            R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) v * mvfderiv I (η p.1 p.2) (φ z) w :=
        finsum_eq_sum_of_support_subset _ fun p hp ↦ by
          rw [Function.mem_support] at hp
          exact hfin.mem_toFinset.mpr (by
            by_contra hnot
            exact hp (by simp [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot]))
      rw [hrhs_fin]
      simp_rw [hSsub_fin, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ hfin.toFinset,
              uv i * uw j * (R p ^ 2 *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b i)) *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b j)))
          = ∑ i : Fin n, ∑ p ∈ hfin.toFinset, ∑ j : Fin n,
              uv i * uw j * (R p ^ 2 *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b i)) *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b j))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p ∈ hfin.toFinset, ∑ i : Fin n, ∑ j : Fin n,
              uv i * uw j * (R p ^ 2 *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b i)) *
                mvfderiv I (η p.1 p.2) (φ z) (dφ (b j))) :=
            Finset.sum_comm
        _ = ∑ p ∈ hfin.toFinset, ∑ i : Fin n, ∑ j : Fin n,
              R p ^ 2 *
                (uv i * mvfderiv I (η p.1 p.2) (φ z) (dφ (b i))) *
                (uw j * mvfderiv I (η p.1 p.2) (φ z) (dφ (b j))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ p ∈ hfin.toFinset,
              R p ^ 2 * mvfderiv I (η p.1 p.2) (φ z) v * mvfderiv I (η p.1 p.2) (φ z) w := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hdv : mvfderiv I (η p.1 p.2) (φ z) v = ∑ i : Fin n,
                uv i * mvfderiv I (η p.1 p.2) (φ z) (dφ (b i)) := by
              conv_lhs => rw [hv_exp]
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
            have hdw : mvfderiv I (η p.1 p.2) (φ z) w = ∑ j : Fin n,
                uw j * mvfderiv I (η p.1 p.2) (φ z) (dφ (b j)) := by
              conv_lhs => rw [hw_exp]
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl
            rw [hdv, hdw, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin_f, hlin_g, ← hlin_S]
    simp_rw [mul_sub, Finset.sum_sub_distrib]

end ChartEmbedding

/-! ### Zero-Dimensional and Global Smooth Isometric Embedding Assembly -/

section MainProof

private theorem exists_isIsometricEmbedding_euclideanSpace_nash_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hn0 : Module.finrank ℝ E = 0) :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      IsIsometricEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f := by
  let instSubE : Subsingleton E := Module.finrank_zero_iff.mp hn0
  let : Subsingleton H := ⟨fun x y ↦ I.injective (Subsingleton.elim (I x) (I y))⟩
  have hopen_sing : ∀ x : M, IsOpen ({x} : Set M) := fun x ↦ by
    have heq : ({x} : Set M) = (chartAt H x).source := by
      ext y
      constructor
      · rintro rfl; exact mem_chart_source H y
      · intro hy
        have hch : chartAt H x y = chartAt H x x := Subsingleton.elim _ _
        have := congrArg (chartAt H x).symm hch
        rwa [(chartAt H x).left_inv hy, (chartAt H x).left_inv (mem_chart_source H x)] at this
    rw [heq]
    exact (chartAt H x).open_source
  let : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr hopen_sing
  let : Countable M := countable_of_Lindelof_of_discrete
  obtain ⟨e, he⟩ := exists_injective_nat M
  let d : ℕ := nashEmbeddingDim (Module.finrank ℝ E)
  let k₀ : Fin d := ⟨0, nashEmbeddingDim_pos _⟩
  let f : M → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 (fun _ ↦ (e x : ℝ))
  have hf_cd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ f := fun x ↦ by
    have hev : f =ᶠ[𝓝 x] fun _ ↦ f x :=
      Filter.eventuallyEq_of_mem ((hopen_sing x).mem_nhds rfl) fun y hy ↦ by
        rw [mem_singleton_iff.mp hy]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hf_ind : IsInducing f := isInducing_iff_nhds.mpr fun x ↦ by
    refine le_antisymm hf_cd.continuous.continuousAt.tendsto.le_comap ?_
    have hnx : 𝓝 x = pure x := congrFun (nhds_discrete M) x
    rw [hnx]
    intro S hS
    refine Filter.mem_comap.mpr ⟨Metric.ball (f x) 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    intro y hy
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
    have hcoord := (PiLp.norm_apply_le (f y - f x) k₀).trans_lt hy
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
    have hnat : e y = e x := by
      have hlt : |(e y : ℝ) - (e x : ℝ)| < 1 := hcoord
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have : (e y : ℝ) + 1 ≤ (e x : ℝ) := by exact_mod_cast h1
        linarith [(abs_lt.mp hlt).1]
      · have : (e x : ℝ) + 1 ≤ (e y : ℝ) := by exact_mod_cast h2
        linarith [(abs_lt.mp hlt).2]
    rw [he hnat]
    exact hS
  refine ⟨f, ?_⟩
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨⟨hf_cd, fun x v w ↦ ?_⟩, ⟨hf_ind, hf_ind.injective⟩⟩
  let : Subsingleton (TangentSpace I x) := instSubE
  have hv : v = 0 := Subsingleton.elim v 0
  have hw : w = 0 := Subsingleton.elim w 0
  simp [hv, hw]

/-- **Proof of Nash's Smooth Isometric Embedding Theorem**: every second-countable Hausdorff
boundaryless smooth Riemannian manifold `(M, g)` of dimension `n = Module.finrank ℝ E` admits a
`C^∞` isometric embedding into `ℝ^(nashEmbeddingDim n)`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_nash_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      IsIsometricEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn0 | hn_pos_nat
  · exact exists_isIsometricEmbedding_euclideanSpace_nash_zero hn0
  have hn : 1 ≤ Module.finrank ℝ E := hn_pos_nat
  let n : ℕ := Module.finrank ℝ E
  let d : ℕ := nashLocalDim n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  -- Step 1: Adapted Nash charts around every point and `(n + 1)`-colorable refinement
  choose W₀ φ₀ ψ₀ r₀ hr₀_pos hW₀_open hx₀_W₀ hφ₀_cd hψ₀_cd hφ₀_W₀ hψ₀_ball hψ₀φ₀ hφ₀ψ₀
    hg₀_cd hg₀_close hcoerc₀ using fun x : M ↦ exists_nash_adapted_chart (I := I) hn x
  have hW₀_cov : (⋃ x : M, W₀ x) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨x, hx₀_W₀ x⟩
  obtain ⟨U, hU_open, _, hU_sub, hU_disj, _, hU_cov⟩ :=
    exists_colorable_open_refinement (I := I) hW₀_open hW₀_cov
  -- Step 2: Smooth square-sum partition of unity subordinate to `U`
  obtain ⟨η, hη_cd, hη_nn, hη_supp, hη_lf, hη_sq_sum⟩ :=
    exists_unit_sq_partition (I := I) hU_open hU_cov
  -- Step 3: Coordinate-free Riemannian gradient bounds `C p` and sphere radii `R p`
  have hC_ex : ∀ p : Fin (n + 1) × ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v : TangentSpace I x), |mvfderiv I (η p.1 p.2) x v| ≤ C * ‖v‖ := by
    intro ⟨c, k⟩
    by_cases hne : (U c k).Nonempty
    · obtain ⟨x₀, hcl_sub⟩ := hU_sub c k hne
      exact exists_riemannian_dual_norm_bound (hr₀_pos x₀) (hW₀_open x₀) (hφ₀_cd x₀)
        (hψ₀_cd x₀) (hψ₀_ball x₀) (hψ₀φ₀ x₀) (hφ₀ψ₀ x₀) (hcoerc₀ x₀) (hη_cd c k)
        ((hη_supp c k).trans (subset_closure.trans hcl_sub))
    · refine ⟨0, le_rfl, fun x v ↦ ?_⟩
      have hnot : x ∉ tsupport (η c k) := fun hx ↦ hne ⟨x, hη_supp c k hx⟩
      rw [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot, zero_apply, abs_zero, zero_mul]
  choose C hC_nn hC_bd using hC_ex
  let R : Fin (n + 1) × ℕ → ℝ := fun p ↦
    1 / (4 * (n : ℝ) * (C p + 1) * √((2 : ℝ) ^ (encPair n p + 1)))
  have hR_pos : ∀ p, 0 < R p := fun p ↦ by
    have hCp : 0 < C p + 1 := by linarith [hC_nn p]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (encPair n p + 1) := by positivity
    have hsq : 0 < √((2 : ℝ) ^ (encPair n p + 1)) := Real.sqrt_pos.mpr hpow
    dsimp only [R]; positivity
  have hR_small : ∀ p, R p ^ 2 * C p ^ 2 * (2 * (n : ℝ)) ≤
      (1 / (8 * (n : ℝ))) * (1 / 2 : ℝ) ^ (encPair n p + 1) := fun p ↦ by
    have hCp : 0 < C p + 1 := by linarith [hC_nn p]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (encPair n p + 1) := by positivity
    have hC_le : C p ^ 2 ≤ (C p + 1) ^ 2 := by nlinarith [hC_nn p]
    have hRsq : R p ^ 2 =
        1 / (16 * (n : ℝ) ^ 2 * (C p + 1) ^ 2 * (2 : ℝ) ^ (encPair n p + 1)) := by
      dsimp only [R]
      rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hpow.le]
      ring
    rw [hRsq, one_div_pow, one_div ((2 : ℝ) ^ (encPair n p + 1))]
    have h1 : (1 / (16 * (n : ℝ) ^ 2 * (C p + 1) ^ 2 * (2 : ℝ) ^ (encPair n p + 1))) *
        C p ^ 2 * (2 * (n : ℝ)) ≤
        (1 / (16 * (n : ℝ) ^ 2 * (C p + 1) ^ 2 * (2 : ℝ) ^ (encPair n p + 1))) *
        (C p + 1) ^ 2 * (2 * (n : ℝ)) := by
      gcongr
    have h2 : (1 / (16 * (n : ℝ) ^ 2 * (C p + 1) ^ 2 * (2 : ℝ) ^ (encPair n p + 1))) *
        (C p + 1) ^ 2 * (2 * (n : ℝ)) =
        (1 / (8 * (n : ℝ))) * ((2 : ℝ) ^ (encPair n p + 1))⁻¹ := by
      field_simp [hn_pos.ne', hCp.ne', hpow.ne']; ring
    linarith
  -- Step 4: Per-chart local spherical isometric embeddings rotated into disjoint caps
  let eL : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.basisFun (Fin d) ℝ ⟨d - 1, Nat.sub_lt (nashLocalDim_pos hn) zero_lt_one⟩
  have hchart_emb : ∀ (c : Fin (n + 1)) (k : ℕ), (U c k).Nonempty →
      ∃ (x₀ : M) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (c_lip : ℝ),
        U c k ⊆ W₀ x₀ ∧
        0 < c_lip ∧
        ContDiff ℝ ∞ f ∧
        (∀ z, ‖f z‖ = R (c, k)) ∧
        (∀ z, ‖(R (c, k))⁻¹ • f z -
          capRotation (two_le_nashLocalDim hn) (capAngle k) eL‖ < capRadius k) ∧
        (∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
         ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
           c_lip * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖) ∧
        (∀ x ∈ W₀ x₀, ∀ v : TangentSpace I x,
          inner ℝ (mvfderiv I (f ∘ ψ₀ x₀) x v) (f (ψ₀ x₀ x)) = 0) ∧
        (∀ x ∈ W₀ x₀, ∀ v w : TangentSpace I x,
          inner ℝ (mvfderiv I (f ∘ ψ₀ x₀) x v) (mvfderiv I (f ∘ ψ₀ x₀) x w) =
            inner ℝ v w - ∑ᶠ p : Fin (n + 1) × ℕ,
              R p ^ 2 * mvfderiv I (η p.1 p.2) x v * mvfderiv I (η p.1 p.2) x w) := by
    intro c k hne
    obtain ⟨x₀, hcl_sub⟩ := hU_sub c k hne
    obtain ⟨f, c_lip, hclip, hf_cd, hf_norm, hf_cap, hf_lip, hf_orth, hf_met⟩ :=
      exists_local_chart_embedding hn (hr₀_pos x₀) (hW₀_open x₀) (hφ₀_cd x₀) (hψ₀_cd x₀)
        (hψ₀_ball x₀) (hψ₀φ₀ x₀) (hφ₀ψ₀ x₀) (hg₀_cd x₀) (hg₀_close x₀)
        hη_cd hη_lf hC_nn hC_bd hR_pos hR_small c k
    exact ⟨x₀, f, c_lip, subset_closure.trans hcl_sub, hclip, hf_cd, hf_norm, hf_cap, hf_lip,
      hf_orth, hf_met⟩
  let gMap : Fin (n + 1) → ℕ → M → EuclideanSpace ℝ (Fin d) := fun c k x ↦
    if hne : (U c k).Nonempty then
      (hchart_emb c k hne).choose_spec.choose (ψ₀ (hchart_emb c k hne).choose x)
    else 0
  let Fc : Fin (n + 1) → M → EuclideanSpace ℝ (Fin d) := fun c x ↦
    ∑ᶠ k : ℕ, η c k x • gMap c k x
  let F : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim n)) := fun x ↦
    ∑ c : Fin (n + 1), inclBlock hn c (Fc c x)
  -- Local expression of `Fc c` near every point `x : M`
  have hFc_on_U : ∀ c k, ∀ y ∈ U c k, Fc c y = η c k y • gMap c k y := fun c k y hy ↦ by
    dsimp only [Fc]
    refine finsum_eq_single (fun k' ↦ η c k' y • gMap c k' y) k fun k' hk' ↦ ?_
    have hnotU : y ∉ U c k' := Set.disjoint_left.mp (hU_disj c hk'.symm) hy
    have hnotT : y ∉ tsupport (η c k') := fun ht ↦ hnotU (hη_supp c k' ht)
    rw [image_eq_zero_of_notMem_tsupport hnotT, zero_smul]
  have hη_lf_c : ∀ c : Fin (n + 1), LocallyFinite (fun k : ℕ ↦ tsupport (η c k)) := fun c x ↦ by
    obtain ⟨N, hN, hNfin⟩ := hη_lf x
    refine ⟨N, hN, (hNfin.image Prod.snd).subset fun k hk ↦ ?_⟩
    exact ⟨(c, k), hk, rfl⟩
  have hFc_cd : ∀ c : Fin (n + 1), ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (Fc c) := by
    intro c x
    by_cases hex : ∃ k : ℕ, x ∈ U c k
    · obtain ⟨k, hxk⟩ := hex
      have hne : (U c k).Nonempty := ⟨x, hxk⟩
      have hspec := (hchart_emb c k hne).choose_spec.choose_spec.choose_spec
      have hxW : x ∈ W₀ (hchart_emb c k hne).choose := hspec.1 hxk
      have hg_cd : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (gMap c k) x := by
        have heq : gMap c k = (hchart_emb c k hne).choose_spec.choose ∘
            ψ₀ (hchart_emb c k hne).choose := funext fun y ↦ dite_eq_left hne
        rw [heq]
        exact hspec.2.2.1.contMDiff.contMDiffAt.comp x
          ((hψ₀_cd _).contMDiffAt ((hW₀_open _).mem_nhds hxW))
      have hev : Fc c =ᶠ[𝓝 x] fun y ↦ η c k y • gMap c k y :=
        Filter.eventuallyEq_of_mem ((hU_open c k).mem_nhds hxk) fun y hy ↦ hFc_on_U c k y hy
      exact ((hη_cd c k).contMDiffAt.smul hg_cd).congr_of_eventuallyEq hev
    · push Not at hex
      have hclosed : IsClosed (⋃ k : ℕ, tsupport (η c k)) :=
        (hη_lf_c c).isClosed_iUnion fun k ↦ isClosed_tsupport (η c k)
      have hxnot : x ∉ ⋃ k : ℕ, tsupport (η c k) := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, hxk⟩
        exact hex k (hη_supp c k hxk)
      have hev : Fc c =ᶠ[𝓝 x] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hxnot] with y hy
        dsimp only [Fc]
        refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
        have hnot : y ∉ tsupport (η c k) := fun hyt ↦ hy (mem_iUnion.mpr ⟨k, hyt⟩)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hF_cd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim n))) ∞ F :=
    contMDiff_finset_sum Finset.univ fun c _ ↦
      (inclBlock hn c).toContinuousLinearMap.contDiff.contMDiff.comp (hFc_cd c)
  -- Step 5: Exact preservation of the Riemannian inner product
  have hFc_inner : ∀ (c : Fin (n + 1)) (x : M) (v w : TangentSpace I x),
      inner ℝ (mvfderiv I (Fc c) x v) (mvfderiv I (Fc c) x w) =
        (∑ᶠ k : ℕ, (η c k x) ^ 2) *
          (inner ℝ v w - ∑ᶠ p : Fin (n + 1) × ℕ,
            R p ^ 2 * mvfderiv I (η p.1 p.2) x v * mvfderiv I (η p.1 p.2) x w) +
        ∑ᶠ k : ℕ, R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w := by
    intro c x v w
    by_cases hex : ∃ k : ℕ, x ∈ U c k
    · obtain ⟨k, hxk⟩ := hex
      have hne : (U c k).Nonempty := ⟨x, hxk⟩
      let x₀ := (hchart_emb c k hne).choose
      let fck := (hchart_emb c k hne).choose_spec.choose
      have hspec := (hchart_emb c k hne).choose_spec.choose_spec.choose_spec
      have hxW : x ∈ W₀ x₀ := hspec.1 hxk
      have hg_eq : gMap c k = fck ∘ ψ₀ x₀ := funext fun y ↦ dite_eq_left hne
      have hmd_g : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fck ∘ ψ₀ x₀) x :=
        (hspec.2.2.1.contMDiff.contMDiffAt.comp x
          ((hψ₀_cd x₀).contMDiffAt ((hW₀_open x₀).mem_nhds hxW))).mdifferentiableAt (by simp)
      have hmd_η : MDifferentiableAt I 𝓘(ℝ) (η c k) x :=
        (hη_cd c k).mdifferentiable (by simp) x
      have hev : Fc c =ᶠ[𝓝 x] fun y ↦ η c k y • (fck ∘ ψ₀ x₀) y := by
        filter_upwards [(hU_open c k).mem_nhds hxk] with y hy
        rw [hFc_on_U c k y hy, hg_eq]
      have hmv_eq : mvfderiv I (Fc c) x =
          mvfderiv I (fun y ↦ η c k y • (fck ∘ ψ₀ x₀) y) x :=
        (((hmd_η.smul hmd_g).hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv
      have hprod : ∀ t : TangentSpace I x,
          mvfderiv I (Fc c) x t =
            η c k x • mvfderiv I (fck ∘ ψ₀ x₀) x t +
              mvfderiv I (η c k) x t • fck (ψ₀ x₀ x) := fun t ↦ by
        rw [hmv_eq, mvfderiv_fun_smul hmd_η hmd_g]
        simp
      have horth_v : inner ℝ (mvfderiv I (fck ∘ ψ₀ x₀) x v) (fck (ψ₀ x₀ x)) = 0 :=
        hspec.2.2.2.2.2.2.1 x hxW v
      have horth_w : inner ℝ (mvfderiv I (fck ∘ ψ₀ x₀) x w) (fck (ψ₀ x₀ x)) = 0 :=
        hspec.2.2.2.2.2.2.1 x hxW w
      have hnorm_sq : inner ℝ (fck (ψ₀ x₀ x)) (fck (ψ₀ x₀ x)) = R (c, k) ^ 2 := by
        rw [real_inner_self_eq_norm_sq, hspec.2.2.2.1]
      have hmet := hspec.2.2.2.2.2.2.2 x hxW v w
      have hη_single : (∑ᶠ k' : ℕ, (η c k' x) ^ 2) = (η c k x) ^ 2 :=
        finsum_eq_single (fun k' ↦ (η c k' x) ^ 2) k fun k' hk' ↦ by
          have hnot : x ∉ tsupport (η c k') :=
            fun ht ↦ Set.disjoint_left.mp (hU_disj c hk'.symm) hxk (hη_supp c k' ht)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_pow two_ne_zero]
      have hdη_single : (∑ᶠ k' : ℕ,
          R (c, k') ^ 2 * mvfderiv I (η c k') x v * mvfderiv I (η c k') x w) =
          R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w :=
        finsum_eq_single _ k fun k' hk' ↦ by
          have hnot : x ∉ tsupport (η c k') :=
            fun ht ↦ Set.disjoint_left.mp (hU_disj c hk'.symm) hxk (hη_supp c k' ht)
          rw [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot, zero_apply, mul_zero, zero_mul]
      rw [hprod v, hprod w, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        horth_v, real_inner_comm (mvfderiv I (fck ∘ ψ₀ x₀) x w) (fck (ψ₀ x₀ x)), horth_w,
        hnorm_sq, hmet, hη_single, hdη_single]
      ring
    · push Not at hex
      have hclosed : IsClosed (⋃ k : ℕ, tsupport (η c k)) :=
        (hη_lf_c c).isClosed_iUnion fun k ↦ isClosed_tsupport (η c k)
      have hxnot : x ∉ ⋃ k : ℕ, tsupport (η c k) := fun hmem ↦ by
        rcases mem_iUnion.mp hmem with ⟨k, hxk⟩
        exact hex k (hη_supp c k hxk)
      have hev : Fc c =ᶠ[𝓝 x] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hxnot] with y hy
        dsimp only [Fc]
        refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
        have hnot : y ∉ tsupport (η c k) := fun hyt ↦ hy (mem_iUnion.mpr ⟨k, hyt⟩)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      have hmv0 : mvfderiv I (Fc c) x = 0 :=
        ((hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) x).congr_of_eventuallyEq hev).mfderiv
      have hη0 : (∑ᶠ k : ℕ, (η c k x) ^ 2) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun k ↦ by
          have hnot : x ∉ tsupport (η c k) := fun ht ↦ hex k (hη_supp c k ht)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_pow two_ne_zero]
      have hdη0 : (∑ᶠ k : ℕ,
          R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun k ↦ by
          have hnot : x ∉ tsupport (η c k) := fun ht ↦ hex k (hη_supp c k ht)
          rw [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot, zero_apply, mul_zero, zero_mul]
      rw [hmv0, zero_apply, inner_zero_left, hη0, zero_mul, hdη0, add_zero]
  have hF_inner : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim n))) F x v)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim n))) F x w) = inner ℝ v w := by
    intro x v w
    rw [inner_mfderiv_eq_inner_mvfderiv]
    have hmvF : ∀ t : TangentSpace I x,
        mvfderiv I F x t = ∑ c : Fin (n + 1), inclBlock hn c (mvfderiv I (Fc c) x t) := fun t ↦ by
      dsimp only [F]
      rw [mvfderiv_finset_sum Finset.univ (f := fun c x ↦ inclBlock hn c (Fc c x))
        (fun c _ ↦ ((inclBlock hn c).toContinuousLinearMap.contDiff.contMDiff.comp
          (hFc_cd c)).mdifferentiable (by simp) x) t]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hmv := mvfderiv_comp_apply (I' := I) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        (g := (inclBlock hn c).toContinuousLinearMap) (f := Fc c) x
        (((inclBlock hn c).toContinuousLinearMap.contDiff (n := ∞)).contMDiff.mdifferentiable
          (by simp) _)
        ((hFc_cd c).mdifferentiable (by simp) x) t
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hmv
      exact hmv
    rw [hmvF v, hmvF w, inner_sum_inclBlock hn]
    simp_rw [hFc_inner _ x v w, Finset.sum_add_distrib, ← Finset.sum_mul, hη_sq_sum x, one_mul]
    have hfin := hη_lf.point_finite x
    let K : Finset ℕ := hfin.toFinset.image Prod.snd
    have hsum_pair :
        (∑ c : Fin (n + 1), ∑ᶠ k : ℕ,
          R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w) =
        ∑ᶠ p : Fin (n + 1) × ℕ,
          R p ^ 2 * mvfderiv I (η p.1 p.2) x v * mvfderiv I (η p.1 p.2) x w := by
      have hinner_c : ∀ c : Fin (n + 1),
          (∑ᶠ k : ℕ, R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w) =
            ∑ k ∈ K, R (c, k) ^ 2 * mvfderiv I (η c k) x v * mvfderiv I (η c k) x w := fun c ↦
        finsum_eq_sum_of_support_subset _ fun k hk ↦ by
          rw [Function.mem_support] at hk
          have hmem : x ∈ tsupport (η c k) := by
            by_contra hnot
            exact hk (by simp [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot])
          exact Finset.mem_image.mpr ⟨(c, k), hfin.mem_toFinset.mpr hmem, rfl⟩
      simp_rw [hinner_c]
      rw [← Finset.sum_product']
      exact (finsum_eq_sum_of_support_subset _ fun p hp ↦ by
        rw [Function.mem_support] at hp
        have hmem : x ∈ tsupport (η p.1 p.2) := by
          by_contra hnot
          exact hp (by simp [mvfderiv_eq_zero_of_notMem_tsupport (I := I) hnot])
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ p.1, Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr hmem, rfl⟩⟩).symm
    rw [hsum_pair, sub_add_cancel]
  -- Step 6: Global topological embedding (`IsInducing` + `[T2Space M]` ⇒ `IsEmbedding`)
  have hF_ind : IsInducing F := isInducing_iff_nhds.mpr fun x ↦ by
    refine le_antisymm hF_cd.continuous.continuousAt.tendsto.le_comap ?_
    intro S hS
    -- Pick a color `c₀` and chart index `k₀` where `η c₀ k₀ x > 0`
    have hex_ck : ∃ (c₀ : Fin (n + 1)) (k₀ : ℕ), 0 < η c₀ k₀ x := by
      by_contra hall
      push Not at hall
      have h0 : ∀ c k, η c k x = 0 := fun c k ↦ le_antisymm (hall c k) (hη_nn c k x)
      have hsum0 : ∑ c : Fin (n + 1), ∑ᶠ k : ℕ, (η c k x) ^ 2 = 0 := by simp [h0]
      linarith [hη_sq_sum x]
    obtain ⟨c₀, k₀, hη_pos⟩ := hex_ck
    have hxk₀ : x ∈ U c₀ k₀ := hη_supp c₀ k₀ (subset_closure hη_pos.ne')
    have hne₀ : (U c₀ k₀).Nonempty := ⟨x, hxk₀⟩
    let x₀ := (hchart_emb c₀ k₀ hne₀).choose
    let f₀ := (hchart_emb c₀ k₀ hne₀).choose_spec.choose
    let c_lip := (hchart_emb c₀ k₀ hne₀).choose_spec.choose_spec.choose
    have hspec₀ := (hchart_emb c₀ k₀ hne₀).choose_spec.choose_spec.choose_spec
    have hxW₀ : x ∈ W₀ x₀ := hspec₀.1 hxk₀
    have hclip_pos : 0 < c_lip := hspec₀.2.1
    have hFc₀_x : Fc c₀ x = η c₀ k₀ x • f₀ (ψ₀ x₀ x) := by
      rw [hFc_on_U c₀ k₀ x hxk₀]
      exact congrArg (η c₀ k₀ x • ·) (dite_eq_left hne₀)
    have hnorm_x : ‖Fc c₀ x‖ = η c₀ k₀ x * R (c₀, k₀) := by
      rw [hFc₀_x, norm_smul, Real.norm_of_nonneg hη_pos.le, hspec₀.2.2.2.1]
    have hFc₀_ne : Fc c₀ x ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm_x]
      exact (mul_pos hη_pos (hR_pos (c₀, k₀))).ne'
    let uMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ ‖w‖⁻¹ • w
    have huMap_x : uMap (Fc c₀ x) = (R (c₀, k₀))⁻¹ • f₀ (ψ₀ x₀ x) := by
      dsimp only [uMap]
      rw [hnorm_x, hFc₀_x, smul_smul]
      congr 1
      field_simp [hη_pos.ne', (hR_pos (c₀, k₀)).ne']
    have huMap_cont : ContinuousAt uMap (Fc c₀ x) :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hFc₀_ne)).smul continuousAt_id
    -- Shrink `ε_z > 0` around `ψ₀ x₀ x` so `φ₀ x₀` maps into `S`
    have hzx_half : ψ₀ x₀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      hψ₀_ball x₀ x hxW₀
    have hzx_one : ψ₀ x₀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hzx_half
    have hφ_cont : ContinuousAt (φ₀ x₀) (ψ₀ x₀ x) :=
      ((hφ₀_cd x₀).contMDiffAt (Metric.isOpen_ball.mem_nhds hzx_one)).continuousAt
    have hpreS : φ₀ x₀ ⁻¹' S ∈ 𝓝 (ψ₀ x₀ x) :=
      hφ_cont.preimage_mem_nhds (by rwa [hφ₀ψ₀ x₀ x hxW₀])
    obtain ⟨ε_z, hεz_pos, hεz_sub⟩ := Metric.mem_nhds_iff.mp hpreS
    -- Open neighborhood `V₀` of `Fc c₀ x` ensuring cap match (`k₁ = k₀`) and image closeness
    let O₀ := capRotation (two_le_nashLocalDim hn) (capAngle k₀)
    have hcap_x : ‖uMap (Fc c₀ x) - O₀ eL‖ < capRadius k₀ := by
      rw [huMap_x]; exact hspec₀.2.2.2.2.1 (ψ₀ x₀ x)
    have hR_uMap_x : R (c₀, k₀) • uMap (Fc c₀ x) = f₀ (ψ₀ x₀ x) := by
      rw [huMap_x, smul_inv_smul₀ (hR_pos (c₀, k₀)).ne']
    have hV1 : {w : EuclideanSpace ℝ (Fin d) | w ≠ 0} ∈ 𝓝 (Fc c₀ x) :=
      isOpen_ne.mem_nhds hFc₀_ne
    have hV2 : {w : EuclideanSpace ℝ (Fin d) | ‖uMap w - O₀ eL‖ < capRadius k₀} ∈ 𝓝 (Fc c₀ x) :=
      (huMap_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds hcap_x)
    have hV3 : {w : EuclideanSpace ℝ (Fin d) |
        ‖R (c₀, k₀) • uMap w - f₀ (ψ₀ x₀ x)‖ < c_lip * ε_z} ∈ 𝓝 (Fc c₀ x) := by
      have h0 : ‖R (c₀, k₀) • uMap (Fc c₀ x) - f₀ (ψ₀ x₀ x)‖ < c_lip * ε_z := by
        rw [hR_uMap_x, sub_self, norm_zero]
        exact mul_pos hclip_pos hεz_pos
      exact ((huMap_cont.const_smul (R (c₀, k₀))).sub continuousAt_const).norm.eventually
        (gt_mem_nhds h0)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hV1 (Filter.inter_mem hV2 hV3))
    refine Filter.mem_comap.mpr ⟨Metric.ball (F x) ρ, Metric.ball_mem_nhds _ hρ_pos, ?_⟩
    intro y hy
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
    have hdiff_c₀ : ‖Fc c₀ y - Fc c₀ x‖ < ρ := by
      have hsub : F y - F x = ∑ c : Fin (n + 1), inclBlock hn c (Fc c y - Fc c x) := by
        dsimp only [F]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ (map_sub (inclBlock hn c) _ _).symm
      have hle := norm_le_norm_sum_inclBlock hn (fun c ↦ Fc c y - Fc c x) c₀
      rw [← hsub] at hle
      exact hle.trans_lt hy
    have hyV := hρ_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hdiff_c₀))
    rcases hyV with ⟨hy_ne, hy_cap₀, hy_close⟩
    -- Since `Fc c₀ y ≠ 0`, `y ∈ U c₀ k₁` for some `k₁ : ℕ` with `η c₀ k₁ y > 0`
    have hex_k₁ : ∃ k₁ : ℕ, 0 < η c₀ k₁ y := by
      by_contra hall
      push Not at hall
      have h0 : ∀ k, η c₀ k y = 0 := fun k ↦ le_antisymm (hall k) (hη_nn c₀ k y)
      apply hy_ne
      dsimp only [Fc]
      exact finsum_eq_zero_of_forall_eq_zero fun k ↦ by rw [h0 k, zero_smul]
    obtain ⟨k₁, hη₁_pos⟩ := hex_k₁
    have hyk₁ : y ∈ U c₀ k₁ := hη_supp c₀ k₁ (subset_closure hη₁_pos.ne')
    have hne₁ : (U c₀ k₁).Nonempty := ⟨y, hyk₁⟩
    let x₁ := (hchart_emb c₀ k₁ hne₁).choose
    let f₁ := (hchart_emb c₀ k₁ hne₁).choose_spec.choose
    have hspec₁ := (hchart_emb c₀ k₁ hne₁).choose_spec.choose_spec.choose_spec
    have hFc₀_y : Fc c₀ y = η c₀ k₁ y • f₁ (ψ₀ x₁ y) := by
      rw [hFc_on_U c₀ k₁ y hyk₁]
      exact congrArg (η c₀ k₁ y • ·) (dite_eq_left hne₁)
    have hnorm_y : ‖Fc c₀ y‖ = η c₀ k₁ y * R (c₀, k₁) := by
      rw [hFc₀_y, norm_smul, Real.norm_of_nonneg hη₁_pos.le, hspec₁.2.2.2.1]
    have huMap_y : uMap (Fc c₀ y) = (R (c₀, k₁))⁻¹ • f₁ (ψ₀ x₁ y) := by
      dsimp only [uMap]
      rw [hnorm_y, hFc₀_y, smul_smul]
      congr 1
      field_simp [hη₁_pos.ne', (hR_pos (c₀, k₁)).ne']
    have hy_cap₁ : ‖uMap (Fc c₀ y) -
        capRotation (two_le_nashLocalDim hn) (capAngle k₁) eL‖ < capRadius k₁ := by
      rw [huMap_y]; exact hspec₁.2.2.2.2.1 (ψ₀ x₁ y)
    have hk_eq : k₁ = k₀ := by
      by_contra hkne
      exact capRotation_cap_disjoint (two_le_nashLocalDim hn) hkne hy_cap₁ hy_cap₀
    subst k₁
    have hyW₀ : y ∈ W₀ x₀ := hspec₀.1 hyk₁
    have hR_uMap_y : R (c₀, k₀) • uMap (Fc c₀ y) = f₀ (ψ₀ x₀ y) := by
      rw [huMap_y, smul_inv_smul₀ (hR_pos (c₀, k₀)).ne']
    change ‖R (c₀, k₀) • uMap (Fc c₀ y) - f₀ (ψ₀ x₀ x)‖ < c_lip * ε_z at hy_close
    rw [hR_uMap_y] at hy_close
    have hlip := hspec₀.2.2.2.2.2.1
      (ψ₀ x₀ y) (Metric.ball_subset_closedBall (hψ₀_ball x₀ y hyW₀))
      (ψ₀ x₀ x) (Metric.ball_subset_closedBall hzx_half)
    have hψ_lt : ‖ψ₀ x₀ y - ψ₀ x₀ x‖ < ε_z := by nlinarith
    have hy_pre : ψ₀ x₀ y ∈ Metric.ball (ψ₀ x₀ x) ε_z := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hψ_lt
    have hyS : φ₀ x₀ (ψ₀ x₀ y) ∈ S := hεz_sub hy_pre
    rwa [hφ₀ψ₀ x₀ y hyW₀] at hyS
  refine ⟨F, ?_⟩
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  exact ⟨⟨hF_cd, hF_inner⟩, ⟨hF_ind, hF_ind.injective⟩⟩

end MainProof

end TauCeti

end
