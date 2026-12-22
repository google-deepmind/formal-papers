module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.TubularNeighborhood
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of Definable Tubular Neighborhoods of Embedded Submanifolds

Proves that every `D`-definable `C^s` embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin n)` admits a
`D`-definable `C^q` closest-point tubular neighborhood `(U, Metric.nearestPointProj M)` whenever
`1 ≤ q` and `q + 1 ≤ s` (in particular, `C^{p-1}` for `C^p` with `2 ≤ p`, and `C^∞` for `C^∞`).

1. **Definability of `Metric.unpSet` and `Metric.nearestPointProj`**: If `M` is Euclidean
   `D`-definable, then the unique-nearest-point locus `Metric.unpSet M` is Euclidean `D`-definable
   (`Real.OMinimalStructure.isDefinableEuclidean_unpSet`), and `Metric.nearestPointProj M` is
   Euclidean `D`-definable on `Metric.unpSet M`
   (`Real.OMinimalStructure.isDefinableEuclideanMap_nearestPointProj`).
2. **Tubular neighborhood existence (`Real.OMinimalStructure.exists_definableTubularNhds`)**:
   - Let `U₁ := interior (Metric.unpSet M)` and shrink to the open `D`-definable locus `U` where
     all first partial derivatives of `Metric.nearestPointProj M` exist and are continuous (giving
     `ContDiffOn ℝ 1 (Metric.nearestPointProj M) U` via
     `Real.OMinimalStructure.contDiffOn_one_of_continuousOn_partialDeriv`).
   - Near each `y₀ ∈ M`, local compactness in a slice chart together with the implicit function
     theorem applied to the normal-orthogonality equation `⟪x - g u, Dg(u)(eᵢ)⟫ = 0` places a
     Euclidean ball around `y₀` inside `Metric.unpSet M` on which `Metric.nearestPointProj M` is
     `C^q`, yielding `M ⊆ U`.
   - At every `x₀ ∈ U`, orthogonality of `x - r x` to `T_{r x} M` and invertibility of the tangent
     Gram matrix imply invertibility of the parameter differential of the orthogonality system, so
     the implicit function theorem upgrades `Metric.nearestPointProj M` to `ContDiffOn ℝ q` on `U`.
3. **Concrete witnesses**: A nonconvex unbounded semialgebraic `C^∞` parabola admitting a definable
   `C^∞` tubular neighborhood (`exists_definableTubularNhds_parabola`), the `C^∞` discrete lattice
   `ℤ ⊆ ℝ` failing to admit any definable tubular neighborhood, and the definable corner
   `y = |x|` failing to admit any closest-point tubular neighborhood.

## Main declarations

- `Real.OMinimalStructure.isDefinableEuclidean_unpSet`
- `Real.OMinimalStructure.isDefinableEuclideanMap_nearestPointProj`
- `Real.OMinimalStructure.exists_definableTubularNhds`
- `Real.OMinimalStructure.exists_definableTubularNhds_parabola`,
  `Real.OMinimalStructure.isEmbeddedSubmanifold_intCast_and_not_definableTubularNhds`,
  `Real.OMinimalStructure.not_isDefinableTubularNhds_absCorner`

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace

namespace Real

namespace OMinimalStructure

/-! ### Definability of Unique Nearest Points and Nearest-Point Projection -/

section UnpDefinability

private lemma isDefinable_metricProjGraph {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : D.IsDefinableEuclidean M) :
    D.IsDefinable {z : Fin (n + n) → ℝ |
      WithLp.toLp 2 (splitRight z) ∈ Metric.metricProjSet M (WithLp.toLp 2 (splitLeft z))} := by
  let univ3 := IsDefinableEuclidean.univ D ((n + n) + n)
  let xMap : EuclideanSpace ℝ (Fin ((n + n) + n)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (splitLeft (splitLeft w.ofLp))
  let pMap : EuclideanSpace ℝ (Fin ((n + n) + n)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (splitRight (splitLeft w.ofLp))
  let yMap : EuclideanSpace ℝ (Fin ((n + n) + n)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 (splitRight w.ofLp)
  have hxMap : D.IsDefinableEuclideanMap Set.univ xMap :=
    IsDefinableEuclideanMap.of_coord univ3 fun i ↦
      (IsDefinableEuclideanFun.coord univ3 (Fin.castAdd n (Fin.castAdd n i))).congr
        fun _ _ ↦ rfl
  have hpMap : D.IsDefinableEuclideanMap Set.univ pMap :=
    IsDefinableEuclideanMap.of_coord univ3 fun i ↦
      (IsDefinableEuclideanFun.coord univ3 (Fin.castAdd n (Fin.natAdd n i))).congr
        fun _ _ ↦ rfl
  have hyMap : D.IsDefinableEuclideanMap Set.univ yMap :=
    IsDefinableEuclideanMap.of_coord univ3 fun i ↦
      (IsDefinableEuclideanFun.coord univ3 (Fin.natAdd (n + n) i)).congr
        fun _ _ ↦ rfl
  have hle : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin ((n + n) + n)) | ‖xMap w - pMap w‖ ≤ ‖xMap w - yMap w‖} :=
    (IsDefinableEuclidean.le_fun (hxMap.sub hpMap).norm (hxMap.sub hyMap).norm).of_eq
      (Set.ext fun _ ↦ by simp only [mem_ofPred_eq, mem_univ, true_and])
  have hyM : D.IsDefinableEuclidean
      {w : EuclideanSpace ℝ (Fin ((n + n) + n)) | yMap w ∈ M} :=
    (IsDefinableEuclidean.preimage hyMap hM).of_eq
      (Set.ext fun _ ↦ by simp only [mem_ofPred_eq, mem_univ, true_and])
  have hcond : D.IsDefinable {w : Fin ((n + n) + n) → ℝ |
      WithLp.toLp 2 (splitRight w) ∈ M →
        ‖WithLp.toLp 2 (splitLeft (splitLeft w)) - WithLp.toLp 2 (splitRight (splitLeft w))‖ ≤
          ‖WithLp.toLp 2 (splitLeft (splitLeft w)) - WithLp.toLp 2 (splitRight w)‖} := by
    refine (isDefinableEuclidean_iff.mp (hyM.compl.union hle)).of_eq (Set.ext fun _ ↦ ?_)
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
    rfl
  have hforall : D.IsDefinable {z : Fin (n + n) → ℝ |
      ∀ y : Fin n → ℝ, WithLp.toLp 2 y ∈ M →
        ‖WithLp.toLp 2 (splitLeft z) - WithLp.toLp 2 (splitRight z)‖ ≤
          ‖WithLp.toLp 2 (splitLeft z) - WithLp.toLp 2 y‖} :=
    (IsDefinable.forall_append hcond).of_eq (Set.ext fun _ ↦ by
      simp only [mem_ofPred_eq, splitLeft_append, splitRight_append])
  have hp2 : D.IsDefinable {z : Fin (n + n) → ℝ | WithLp.toLp 2 (splitRight z) ∈ M} :=
    IsDefinable.preimage_splitRight (isDefinableEuclidean_iff.mp hM)
  refine (hp2.inter hforall).of_eq (Set.ext fun _ ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_metricProjSet_iff_norm]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h y hy ↦ h (WithLp.toLp 2 y) hy⟩
  simpa only [WithLp.toLp_ofLp] using h q.ofLp (by simpa only [WithLp.toLp_ofLp] using hq)

/-- If `M ⊆ EuclideanSpace ℝ (Fin n)` is `D`-definable Euclidean, then its unique-nearest-point
locus `Metric.unpSet M` is `D`-definable Euclidean. -/
theorem isDefinableEuclidean_unpSet {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : D.IsDefinableEuclidean M) :
    D.IsDefinableEuclidean (Metric.unpSet M) := by
  have hG := isDefinable_metricProjGraph hM
  have hex : D.IsDefinable {x : Fin n → ℝ |
      ∃ p : Fin n → ℝ, WithLp.toLp 2 p ∈ Metric.metricProjSet M (WithLp.toLp 2 x)} :=
    hG.exists_append.of_eq (Set.ext fun _ ↦ by
      simp only [mem_ofPred_eq, splitLeft_append, splitRight_append])
  have hu3 := IsDefinable.univ D (n + (n + n))
  let map1 : (Fin (n + (n + n)) → ℝ) → (Fin (n + n) → ℝ) :=
    fun w ↦ Fin.append (splitLeft w) (splitLeft (splitRight w))
  let map2 : (Fin (n + (n + n)) → ℝ) → (Fin (n + n) → ℝ) :=
    fun w ↦ Fin.append (splitLeft w) (splitRight (splitRight w))
  have hmap1 : D.IsDefinableMap Set.univ map1 := by
    refine ⟨hu3, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · exact (IsDefinableFun.proj hu3 (Fin.castAdd (n + n) i)).congr fun w _ ↦ by
        change w (Fin.castAdd (n + n) i) = map1 w (Fin.castAdd n i)
        dsimp only [map1]
        rw [Fin.append_left]
        rfl
    · exact (IsDefinableFun.proj hu3 (Fin.natAdd n (Fin.castAdd n j))).congr fun w _ ↦ by
        change w (Fin.natAdd n (Fin.castAdd n j)) = map1 w (Fin.natAdd n j)
        dsimp only [map1]
        rw [Fin.append_right]
        rfl
  have hmap2 : D.IsDefinableMap Set.univ map2 := by
    refine ⟨hu3, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · exact (IsDefinableFun.proj hu3 (Fin.castAdd (n + n) i)).congr fun w _ ↦ by
        change w (Fin.castAdd (n + n) i) = map2 w (Fin.castAdd n i)
        dsimp only [map2]
        rw [Fin.append_left]
        rfl
    · exact (IsDefinableFun.proj hu3 (Fin.natAdd n (Fin.natAdd n j))).congr fun w _ ↦ by
        change w (Fin.natAdd n (Fin.natAdd n j)) = map2 w (Fin.natAdd n j)
        dsimp only [map2]
        rw [Fin.append_right]
        rfl
  have hG1 : D.IsDefinable {w : Fin (n + (n + n)) → ℝ |
      WithLp.toLp 2 (splitLeft (splitRight w)) ∈
        Metric.metricProjSet M (WithLp.toLp 2 (splitLeft w))} :=
    (hG.preimage_map hmap1).of_eq (Set.ext fun _ ↦ by
      simp [map1, splitLeft_append, splitRight_append])
  have hG2 : D.IsDefinable {w : Fin (n + (n + n)) → ℝ |
      WithLp.toLp 2 (splitRight (splitRight w)) ∈
        Metric.metricProjSet M (WithLp.toLp 2 (splitLeft w))} :=
    (hG.preimage_map hmap2).of_eq (Set.ext fun _ ↦ by
      simp [map2, splitLeft_append, splitRight_append])
  have heq12 : D.IsDefinable {w : Fin (n + (n + n)) → ℝ |
      splitLeft (splitRight w) = splitRight (splitRight w)} := by
    refine (IsDefinable.iInter_fin fun i : Fin n ↦
      IsDefinable.eq_coord D (Fin.natAdd n (Fin.castAdd n i))
        (Fin.natAdd n (Fin.natAdd n i))).of_eq (Set.ext fun _ ↦ ?_)
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have huniq : D.IsDefinable {x : Fin n → ℝ | ∀ p₁ p₂ : EuclideanSpace ℝ (Fin n),
      p₁ ∈ Metric.metricProjSet M (WithLp.toLp 2 x) →
        p₂ ∈ Metric.metricProjSet M (WithLp.toLp 2 x) → p₁ = p₂} := by
    have hbody : D.IsDefinable {w : Fin (n + (n + n)) → ℝ |
        (WithLp.toLp 2 (splitLeft (splitRight w)) ∈
            Metric.metricProjSet M (WithLp.toLp 2 (splitLeft w)) ∧
          WithLp.toLp 2 (splitRight (splitRight w)) ∈
            Metric.metricProjSet M (WithLp.toLp 2 (splitLeft w))) →
          splitLeft (splitRight w) = splitRight (splitRight w)} := by
      refine ((hG1.inter hG2).compl.union heq12).of_eq (Set.ext fun _ ↦ ?_)
      simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, imp_iff_not_or]
    refine (IsDefinable.forall_append hbody).of_eq (Set.ext fun _ ↦ ?_)
    simp only [mem_ofPred_eq, splitLeft_append, splitRight_append]
    constructor
    · intro h p₁ p₂ hp₁ hp₂
      have h12 := h (Fin.append p₁.ofLp p₂.ofLp) ⟨by simpa using hp₁, by simpa using hp₂⟩
      rw [splitLeft_append, splitRight_append] at h12
      exact WithLp.ofLp_injective 2 h12
    · intro h y ⟨hp₁, hp₂⟩
      have h12 := h (WithLp.toLp 2 (splitLeft y)) (WithLp.toLp 2 (splitRight y)) hp₁ hp₂
      exact congrArg WithLp.ofLp h12
  refine isDefinableEuclidean_iff.mpr ((hex.inter huniq).of_eq (Set.ext fun _ ↦ ?_))
  simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, hu⟩
    exact ⟨WithLp.toLp 2 p, hp, fun q hq ↦ hu q (WithLp.toLp 2 p) hq hp⟩
  · rintro ⟨p, hp, hu⟩
    exact ⟨⟨p.ofLp, by simpa only [WithLp.toLp_ofLp] using hp⟩,
      fun q₁ q₂ hq₁ hq₂ ↦ (hu q₁ hq₁).trans (hu q₂ hq₂).symm⟩

/-- If `M ⊆ EuclideanSpace ℝ (Fin n)` is `D`-definable Euclidean, then `Metric.nearestPointProj M`
is a `D`-definable Euclidean map on `Metric.unpSet M`. -/
theorem isDefinableEuclideanMap_nearestPointProj {D : OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : D.IsDefinableEuclidean M) :
    D.IsDefinableEuclideanMap (Metric.unpSet M) (Metric.nearestPointProj M) := by
  have hunp := isDefinableEuclidean_unpSet hM
  have hG := isDefinable_metricProjGraph hM
  have hR : D.IsDefinable {z : Fin (n + n) → ℝ |
      WithLp.toLp 2 (splitLeft z) ∈ Metric.unpSet M ∧
      WithLp.toLp 2 (splitRight z) ∈ Metric.metricProjSet M (WithLp.toLp 2 (splitLeft z))} :=
    (isDefinableEuclidean_iff.mp hunp).preimage_splitLeft.inter hG
  refine isDefinableEuclideanMap_of_unique_witness
    (R := fun x p ↦ p ∈ Metric.metricProjSet M x) hR fun x hx y ↦ ?_
  exact ⟨Metric.eq_nearestPointProj_of_mem_unpSet hx,
    fun h ↦ h ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx⟩

end UnpDefinability

/-! ### Normal Orthogonality System and Implicit-Function Helpers -/

section ImplicitHelpers

private noncomputable def orthogSystem {n d : ℕ}
    (g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × (Fin d → ℝ) → (Fin d → ℝ) :=
  fun p i ↦ ⟪p.1 - g p.2, fderiv ℝ g p.2 (Pi.single i (1 : ℝ))⟫_ℝ

private lemma contDiffAt_orthogSystem {n d : ℕ} {q s : ℕ∞ω} (hqs : q + 1 ≤ s)
    {g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : Fin d → ℝ} (hg : ContDiffAt ℝ s g u₀) :
    ContDiffAt ℝ q (orthogSystem g) (x₀, u₀) := by
  rw [contDiffAt_pi]
  intro i
  have hsub : ContDiffAt ℝ q (fun p : EuclideanSpace ℝ (Fin n) × (Fin d → ℝ) ↦ p.1 - g p.2)
      (x₀, u₀) :=
    contDiffAt_fst.sub ((hg.of_le (le_trans le_self_add hqs)).comp (x₀, u₀) contDiffAt_snd)
  have hfd : ContDiffAt ℝ q (fun u : Fin d → ℝ ↦ fderiv ℝ g u) u₀ := hg.fderiv_right hqs
  have htan : ContDiffAt ℝ q
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin d → ℝ) ↦
        fderiv ℝ g p.2 (Pi.single i (1 : ℝ))) (x₀, u₀) :=
    (hfd.comp (x₀, u₀) contDiffAt_snd).clm_apply contDiffAt_const
  exact hsub.inner ℝ htan

private noncomputable def tangentGramMap {n d : ℕ}
    (T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v i ↦ ⟪T v, T (Pi.single i (1 : ℝ))⟫_ℝ
       map_add' := fun _ _ ↦ by
         ext i; simp only [map_add, inner_add_left, Pi.add_apply]
       map_smul' := fun _ _ ↦ by
         ext i; simp only [map_smul, inner_smul_left, starRingEnd_apply, star_trivial,
           RingHom.id_apply, Pi.smul_apply, smul_eq_mul] } :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))

private lemma tangentGramMap_apply {n d : ℕ}
    (T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) (v : Fin d → ℝ) (i : Fin d) :
    tangentGramMap T v i = ⟪T v, T (Pi.single i (1 : ℝ))⟫_ℝ :=
  rfl

private lemma injective_tangentGramMap {n d : ℕ}
    {T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hT : Function.Injective T) :
    Function.Injective (tangentGramMap T) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    simp
  have hTv : T v = ∑ i : Fin d, v i • T (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul]
  have hsq : ⟪T v, T v⟫_ℝ = 0 := by
    calc
      ⟪T v, T v⟫_ℝ = ⟪T v, ∑ i : Fin d, v i • T (Pi.single i (1 : ℝ))⟫_ℝ := by
        nth_rw 2 [hTv]
      _ = ∑ i : Fin d, v i * ⟪T v, T (Pi.single i (1 : ℝ))⟫_ℝ := by
        simp only [inner_sum, inner_smul_right]
      _ = ∑ i : Fin d, v i * tangentGramMap T v i := rfl
      _ = 0 := by simp [hv]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact hT (hsq.trans (map_zero T).symm)

private lemma surjective_tangentGramMap {n d : ℕ}
    {T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hT : Function.Injective T) :
    Function.Surjective (tangentGramMap T) :=
  LinearMap.injective_iff_surjective.1 (injective_tangentGramMap hT)

private lemma isInvertible_neg_tangentGramMap {n d : ℕ}
    {T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hT : Function.Injective T) :
    (-tangentGramMap T).IsInvertible := by
  have hinj : Function.Injective (-tangentGramMap T) :=
    fun _ _ hv ↦ injective_tangentGramMap hT (neg_inj.mp hv)
  have hsurj : Function.Surjective (-tangentGramMap T) :=
    LinearMap.injective_iff_surjective.1 hinj
  exact ⟨(LinearEquiv.ofBijective (-tangentGramMap T).toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma fderiv_orthogSystem_snd_at_self {n d : ℕ} {q s : ℕ∞ω} (hq1 : 1 ≤ q) (hqs : q + 1 ≤ s)
    {g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {u₀ : Fin d → ℝ} (hg : ContDiffAt ℝ s g u₀) :
    fderiv ℝ (orthogSystem g) (g u₀, u₀) ∘L ContinuousLinearMap.inr ℝ _ _ =
      -tangentGramMap (fderiv ℝ g u₀) := by
  have hs0 : s ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp (le_trans hq1 (le_trans le_self_add hqs))
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq1
  have hg_diff : DifferentiableAt ℝ g u₀ := hg.differentiableAt hs0
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) u₀ := (hg.fderiv_right hqs).differentiableAt hq0
  have hF_diff : DifferentiableAt ℝ (orthogSystem g) (g u₀, u₀) :=
    (contDiffAt_orthogSystem hqs hg).differentiableAt hq0
  have hcomp : fderiv ℝ (fun u ↦ orthogSystem g (g u₀, u)) u₀ =
      fderiv ℝ (orthogSystem g) (g u₀, u₀) ∘L ContinuousLinearMap.inr ℝ _ _ :=
    (hF_diff.hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right (g u₀) u₀)).fderiv
  rw [← hcomp]
  have hpi : (-tangentGramMap (fderiv ℝ g u₀)) =
      ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj i).comp (-tangentGramMap (fderiv ℝ g u₀)) := by
    ext; rfl
  have hslice : HasFDerivAt (fun u ↦ orthogSystem g (g u₀, u))
      (-tangentGramMap (fderiv ℝ g u₀)) u₀ := by
    rw [hpi, hasFDerivAt_pi]
    intro i
    have ha : HasFDerivAt (fun u ↦ g u₀ - g u) (-fderiv ℝ g u₀) u₀ := by
      simpa only [zero_sub] using (hasFDerivAt_const (g u₀) u₀).fun_sub hg_diff.hasFDerivAt
    have hb := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) u₀)
    have hinner := ha.inner ℝ hb
    refine hinner.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, sub_self, inner_zero_left, neg_apply, Pi.neg_apply, zero_add,
      ContinuousLinearMap.proj_apply, tangentGramMap_apply, inner_neg_left]
  exact hslice.fderiv

private lemma hasFDerivAt_orthogSystem_fst {n d : ℕ}
    {g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : Fin d → ℝ} :
    HasFDerivAt (fun x ↦ orthogSystem g (x, u₀))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v i ↦ ⟪v, fderiv ℝ g u₀ (Pi.single i (1 : ℝ))⟫_ℝ
           map_add' := fun _ _ ↦ by ext i; simp only [inner_add_left, Pi.add_apply]
           map_smul' := fun _ _ ↦ by
             ext i; simp only [inner_smul_left, starRingEnd_apply, star_trivial,
               RingHom.id_apply, Pi.smul_apply, smul_eq_mul] } :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin d → ℝ)))
      x₀ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v i ↦ ⟪v, fderiv ℝ g u₀ (Pi.single i (1 : ℝ))⟫_ℝ
         map_add' := fun _ _ ↦ by ext i; simp only [inner_add_left, Pi.add_apply]
         map_smul' := fun _ _ ↦ by
           ext i; simp only [inner_smul_left, starRingEnd_apply, star_trivial,
             RingHom.id_apply, Pi.smul_apply, smul_eq_mul] } :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin d → ℝ))
  change HasFDerivAt (fun x ↦ orthogSystem g (x, u₀)) L x₀
  have hpi : L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp L := by
    ext; rfl
  rw [hpi, hasFDerivAt_pi]
  intro i
  have ha : HasFDerivAt (fun x ↦ x - g u₀) (ContinuousLinearMap.id ℝ _) x₀ :=
    hasFDerivAt_sub_const (g u₀)
  have hinner := ha.inner ℝ (hasFDerivAt_const (fderiv ℝ g u₀ (Pi.single i (1 : ℝ))) x₀)
  refine hinner.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.id_apply, zero_apply, inner_zero_right, zero_add,
    ContinuousLinearMap.proj_apply, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

private lemma isInvertible_fderiv_orthogSystem_snd {n d : ℕ} {q s : ℕ∞ω}
    (hq1 : 1 ≤ q) (hqs : q + 1 ≤ s)
    {g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₀ : Fin d → ℝ} (hg : ContDiffAt ℝ s g u₀)
    (hg_inj : Function.Injective (fderiv ℝ g u₀))
    {uMap : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hu0 : uMap x₀ = u₀)
    (hu_diff : DifferentiableAt ℝ uMap x₀)
    (hu_zero : ∀ᶠ x in 𝓝 x₀, orthogSystem g (x, uMap x) = 0) :
    (fderiv ℝ (orthogSystem g) (x₀, u₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq1
  have hF_diff : DifferentiableAt ℝ (orthogSystem g) (x₀, u₀) :=
    (contDiffAt_orthogSystem hqs hg).differentiableAt hq0
  have hF_has : HasFDerivAt (orthogSystem g) (fderiv ℝ (orthogSystem g) (x₀, u₀))
      (x₀, uMap x₀) := by
    rw [hu0]
    exact hF_diff.hasFDerivAt
  have hpair_diff : HasFDerivAt (fun x ↦ (x, uMap x))
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ uMap x₀)) x₀ :=
    (hasFDerivAt_id x₀).prodMk hu_diff.hasFDerivAt
  have hcomp_eq0 : (fderiv ℝ (orthogSystem g) (x₀, u₀)).comp
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ uMap x₀)) = 0 := by
    have h1 : HasFDerivAt (fun x ↦ orthogSystem g (x, uMap x))
        ((fderiv ℝ (orthogSystem g) (x₀, u₀)).comp
          ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ uMap x₀))) x₀ := by
      simpa only [Function.comp_def] using hF_has.comp x₀ hpair_diff
    have h2 : HasFDerivAt (fun x ↦ orthogSystem g (x, uMap x))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin d → ℝ)) x₀ :=
      (hasFDerivAt_const (0 : Fin d → ℝ) x₀).congr_of_eventuallyEq hu_zero
    exact h1.unique h2
  let Dx := fderiv ℝ (orthogSystem g) (x₀, u₀) ∘L ContinuousLinearMap.inl ℝ _ _
  let Du := fderiv ℝ (orthogSystem g) (x₀, u₀) ∘L ContinuousLinearMap.inr ℝ _ _
  have hDx_eq : Dx = fderiv ℝ (fun x ↦ orthogSystem g (x, u₀)) x₀ :=
    (hF_diff.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ u₀)).fderiv.symm
  have hsum : ∀ v : EuclideanSpace ℝ (Fin n), Dx v + Du (fderiv ℝ uMap x₀ v) = 0 := fun v ↦ by
    have h1 := DFunLike.congr_fun hcomp_eq0 v
    have hpair : ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ uMap x₀)) v =
        ContinuousLinearMap.inl ℝ _ _ v + ContinuousLinearMap.inr ℝ _ _ (fderiv ℝ uMap x₀ v) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
    rw [hpair, map_add] at h1
    exact h1
  have hGram : ∀ w : Fin d → ℝ,
      Dx (fderiv ℝ g u₀ w) = tangentGramMap (fderiv ℝ g u₀) w := fun w ↦ by
    rw [hDx_eq, (hasFDerivAt_orthogSystem_fst (n := n) (d := d)).fderiv]
    rfl
  have hDu_surj : Function.Surjective Du := by
    intro z
    obtain ⟨w, hw⟩ := surjective_tangentGramMap hg_inj (-z)
    refine ⟨fderiv ℝ uMap x₀ (fderiv ℝ g u₀ w), ?_⟩
    have hz := hsum (fderiv ℝ g u₀ w)
    rw [hGram w, hw] at hz
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, neg_neg, add_comm] using hz)
  have hDu_inj : Function.Injective Du := LinearMap.injective_iff_surjective.2 hDu_surj
  exact ⟨(LinearEquiv.ofBijective Du.toLinearMap ⟨hDu_inj, hDu_surj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

end ImplicitHelpers

/-! ### Local Smoothness Near `M` and Global Upgrade -/

section LocalAndGlobal

private lemma exists_ball_subset_unpSet_contDiffOn {n d : ℕ} {q s : ℕ∞ω}
    (hq1 : 1 ≤ q) (hqs : q + 1 ≤ s)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) s d M)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ M) :
    ∃ r₀ > 0, Metric.ball y₀ r₀ ⊆ Metric.unpSet M ∧
      ContDiffOn ℝ 1 (Metric.nearestPointProj M) (Metric.ball y₀ r₀) := by
  obtain ⟨e, hy₀src, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y₀ hy₀
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
  let u₀ : Fin d → ℝ := (e y₀).1
  have hey₀ : (u₀, (0 : Fin k → ℝ)) = e y₀ := hslice.mk_fst_zero_eq hy₀src hy₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hu₀V₁, h0V₂, hVsub⟩ :=
    isOpen_prod_iff.1 e.open_target _ _ (hey₀ ▸ e.map_source hy₀src)
  let g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u, 0)
  have hgu₀ : g u₀ = y₀ := by dsimp only [g, u₀]; rw [hey₀, e.left_inv hy₀src]
  let W : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ e ⁻¹' (V₁ ×ˢ V₂)
  have hW_open : IsOpen W := e.isOpen_inter_preimage (hV₁.prod hV₂)
  have hy₀W : y₀ ∈ W := ⟨hy₀src, by rw [mem_preimage, ← hey₀]; exact ⟨hu₀V₁, h0V₂⟩⟩
  obtain ⟨δW, hδW_pos, hδW_sub⟩ := Metric.isOpen_iff.1 hW_open y₀ hy₀W
  let ρ : ℝ := δW / 3
  have hρ_pos : 0 < ρ := by positivity
  have hcb_sub : Metric.closedBall y₀ (2 * ρ) ⊆ W := fun z hz ↦ by
    have hlt : 2 * ρ < δW := by dsimp only [ρ]; linarith
    exact hδW_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt hlt))
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall y₀ (2 * ρ) ∩ M
  have hK_closed : IsClosed K := by
    refine isSeqClosed_iff_isClosed.1 fun seq z hseq_mem hz_lim ↦ ?_
    have hz_cb : z ∈ Metric.closedBall y₀ (2 * ρ) :=
      Metric.isClosed_closedBall.mem_of_tendsto hz_lim (Eventually.of_forall fun m ↦ (hseq_mem m).1)
    have hz_src : z ∈ e.source := (hcb_sub hz_cb).1
    have he_lim : Tendsto (e ∘ seq) atTop (nhds (e z)) :=
      (e.continuousAt hz_src).tendsto.comp hz_lim
    have he2_lim : Tendsto (fun m ↦ (e (seq m)).2) atTop (nhds (e z).2) :=
      continuous_snd.continuousAt.tendsto.comp he_lim
    have he2_eq : ∀ m, (e (seq m)).2 = 0 := fun m ↦
      ((hslice.mem_iff (hcb_sub (hseq_mem m).1).1).1 (hseq_mem m).2).2
    have hz2 : (e z).2 = 0 := tendsto_nhds_unique he2_lim (by simp [he2_eq])
    exact ⟨hz_cb, (hslice.mem_iff hz_src).2 ⟨trivial, hz2⟩⟩
  have hK_compact : IsCompact K := (isCompact_closedBall y₀ (2 * ρ)).of_isClosed_subset hK_closed
    inter_subset_left
  have hproj_ne : ∀ x ∈ Metric.ball y₀ ρ, ∃ p ∈ K, p ∈ Metric.metricProjSet M x := by
    intro x hx
    have hK_ne : K.Nonempty := ⟨y₀, Metric.mem_closedBall_self (by positivity), hy₀⟩
    obtain ⟨p, hpK, hpmin⟩ :=
      hK_compact.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
    refine ⟨p, hpK, Metric.mem_metricProjSet_iff.2 ⟨hpK.2, fun q hqM ↦ ?_⟩⟩
    by_cases hqK : q ∈ K
    · exact hpmin hqK
    · have hq_nball : q ∉ Metric.closedBall y₀ (2 * ρ) := fun hcb ↦ hqK ⟨hcb, hqM⟩
      have hy₀_cb : dist x p ≤ dist x y₀ := hpmin ⟨Metric.mem_closedBall_self (by positivity), hy₀⟩
      have hxy₀ : dist x y₀ < ρ := Metric.mem_ball.1 hx
      have h2ρ : 2 * ρ < dist y₀ q := by
        rw [dist_comm]
        exact lt_of_not_ge (by simpa [Metric.mem_closedBall] using hq_nball)
      linarith [dist_triangle y₀ x q, dist_comm x y₀]
  have hs1 : 1 ≤ s := le_trans hq1 (le_trans le_self_add hqs)
  have hs0 : s ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hs1
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq1
  have hg_cd_V₁ : ContDiffOn ℝ s g V₁ :=
    (contMDiffOn_iff_contDiffOn.1 hesymm).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun u hu ↦ hVsub ⟨hu, h0V₂⟩
  have hg_cd : ContDiffAt ℝ s g u₀ := hg_cd_V₁.contDiffAt (hV₁.mem_nhds hu₀V₁)
  have hF_cd : ContDiffAt ℝ q (orthogSystem g) (y₀, u₀) := contDiffAt_orthogSystem hqs hg_cd
  have hg_inj : Function.Injective (fderiv ℝ g u₀) := by
    simpa only [u₀] using Manifold.injective_fderiv_sliceParam hs1 hy₀src hy₀ hslice he hesymm
  have hF_inv :
      (fderiv ℝ (orthogSystem g) (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    have h1 := fderiv_orthogSystem_snd_at_self hq1 hqs hg_cd
    rw [hgu₀] at h1
    rw [h1]
    exact isInvertible_neg_tangentGramMap hg_inj
  let ψ := hF_cd.implicitFunction hq0 hF_inv
  have hψ_self : ψ y₀ = u₀ := hF_cd.implicitFunction_apply_self hq0 hF_inv
  have hψ_cd : ContDiffAt ℝ q ψ y₀ := hF_cd.contDiffAt_implicitFunction hq0 hF_inv
  have hF_eq_iff := hF_cd.eventually_apply_eq_iff_implicitFunction hq0 hF_inv
  have hF0 : orthogSystem g (y₀, u₀) = 0 := by
    ext i
    simp [orthogSystem, hgu₀]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.mem_nhds_iff.1 hF_eq_iff
  obtain ⟨sψ, hsψ_nhds, hsψ_cd⟩ := (hψ_cd.of_le hq1).contDiffOn le_rfl (by simp)
  have hψ_V₁ : ∀ᶠ x in 𝓝 y₀, ψ x ∈ V₁ :=
    (hψ_cd.continuousAt.tendsto).eventually (hV₁.mem_nhds (hψ_self ▸ hu₀V₁))
  obtain ⟨δψ, hδψ_pos, hδψ⟩ := Metric.mem_nhds_iff.1 (Filter.Eventually.and hsψ_nhds hψ_V₁)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.mem_nhds_iff.1 (hV₁.mem_nhds hu₀V₁)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (hW_open.mem_nhds hy₀W)
      ((continuous_fst.continuousAt.comp (e.continuousAt hy₀src)).eventually
        (Metric.ball_mem_nhds u₀ (lt_min hη₁_pos hη₂_pos))))
  let r₀ : ℝ := min (min ρ δψ) (min (η₁ / 2) (δ₂ / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min hρ_pos hδψ_pos) (lt_min (by positivity) (by positivity))
  have hr_eq : ∀ x ∈ Metric.ball y₀ r₀,
      x ∈ Metric.unpSet M ∧ Metric.nearestPointProj M x = g (ψ x) := by
    intro x hx
    have hxρ : x ∈ Metric.ball y₀ ρ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hxη₁ : dist x y₀ < η₁ := by
      have h1 : dist x y₀ < η₁ / 2 := (Metric.mem_ball.1 hx).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hxδ₂ : dist x y₀ < δ₂ / 2 := (Metric.mem_ball.1 hx).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    have huniq_p : ∀ p ∈ Metric.metricProjSet M x, p = g (ψ x) := by
      intro p hp
      have hp_le : dist x p ≤ dist x y₀ := (Metric.mem_metricProjSet_iff.1 hp).2 y₀ hy₀
      have hp_y₀ : dist p y₀ < δ₂ := by
        have htri : dist p y₀ ≤ dist p x + dist x y₀ := dist_triangle p x y₀
        rw [dist_comm p x] at htri
        linarith
      obtain ⟨hpW, hp_u⟩ := hδ₂ hp_y₀
      let u := (e p).1
      have hpM : p ∈ M := (Metric.mem_metricProjSet_iff.1 hp).1
      have hp_eq : p = g u := by
        dsimp only [g, u]
        rw [hslice.mk_fst_zero_eq hpW.1 hpM, e.left_inv hpW.1]
      have hu_V₁ : u ∈ V₁ := hpW.2.1
      have hFu : orthogSystem g (x, u) = 0 := by
        ext i
        let w : ℝ → Fin d → ℝ := fun t ↦ u + t • Pi.single i (1 : ℝ)
        have hw_mem : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ V₁ := by
          have hcont : ContinuousAt w 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          exact hcont.tendsto.eventually (show V₁ ∈ 𝓝 (w 0) by simpa [w] using hV₁.mem_nhds hu_V₁)
        have hmin : IsLocalMin (fun t : ℝ ↦ ⟪x - g (w t), x - g (w t)⟫_ℝ) 0 := by
          filter_upwards [hw_mem] with t ht
          have hgtM : g (w t) ∈ M := hslice.symm_mk_zero_mem (hVsub ⟨ht, h0V₂⟩)
          have hle : ‖x - g u‖ ≤ ‖x - g (w t)‖ := by
            simpa only [dist_eq_norm, hp_eq] using (Metric.mem_metricProjSet_iff.1 hp).2 _ hgtM
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          simpa [w] using pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hg_diff : DifferentiableAt ℝ g u :=
          (hg_cd_V₁.contDiffAt (hV₁.mem_nhds hu_V₁)).differentiableAt hs0
        have hw_deriv : HasDerivAt w (Pi.single i (1 : ℝ)) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add u <;> simp
        have hgw_deriv : HasDerivAt (fun t ↦ g (w t)) (fderiv ℝ g u (Pi.single i (1 : ℝ))) 0 := by
          have hg_at : HasFDerivAt g (fderiv ℝ g u) (w 0) := by
            simpa [w] using hg_diff.hasFDerivAt
          convert hg_at.comp_hasDerivAt 0 hw_deriv; rfl
        have hdiff_deriv : HasDerivAt (fun t ↦ x - g (w t))
            (-fderiv ℝ g u (Pi.single i (1 : ℝ))) 0 := by
          convert (hasDerivAt_const (0 : ℝ) x).sub hgw_deriv using 1
          simp
        have hsq_deriv : HasDerivAt (fun t ↦ ⟪x - g (w t), x - g (w t)⟫_ℝ)
            (⟪x - g u, -fderiv ℝ g u (Pi.single i (1 : ℝ))⟫_ℝ +
              ⟪-fderiv ℝ g u (Pi.single i (1 : ℝ)), x - g u⟫_ℝ) 0 := by
          simpa [w] using hdiff_deriv.inner ℝ hdiff_deriv
        have hderiv0 := IsLocalMin.hasDerivAt_eq_zero hmin hsq_deriv
        rw [inner_neg_right, inner_neg_left, real_inner_comm (x - g u)] at hderiv0
        change ⟪x - g u, fderiv ℝ g u (Pi.single i (1 : ℝ))⟫_ℝ = 0
        linarith
      have hdist_xu : dist (x, u) (y₀, u₀) < η₁ := by
        rw [Prod.dist_eq]
        exact max_lt hxη₁ ((Metric.mem_ball.1 hp_u).trans_le (min_le_left _ _))
      have hψx : ψ x = u := (hη₁ hdist_xu).1 (hFu.trans hF0.symm)
      rw [hp_eq, hψx]
    obtain ⟨p₀, -, hp₀⟩ := hproj_ne x hxρ
    have hp₀_eq : p₀ = g (ψ x) := huniq_p p₀ hp₀
    have hgψ_mem : g (ψ x) ∈ Metric.metricProjSet M x := hp₀_eq ▸ hp₀
    have hx_unp : x ∈ Metric.unpSet M :=
      Metric.mem_unpSet_iff.2 (Metric.hasUniqueNearestPoint_iff.2 ⟨g (ψ x), hgψ_mem, huniq_p⟩)
    exact ⟨hx_unp, (Metric.eq_nearestPointProj_of_mem_unpSet hx_unp hgψ_mem).symm⟩
  refine ⟨r₀, hr₀_pos, fun x hx ↦ (hr_eq x hx).1, ?_⟩
  have hB_sψ : Metric.ball y₀ r₀ ⊆ sψ := fun x hx ↦
    (hδψ ((Metric.mem_ball.1 hx).trans_le ((min_le_left _ _).trans (min_le_right _ _)))).1
  have hB_V₁ : Set.MapsTo ψ (Metric.ball y₀ r₀) V₁ := fun x hx ↦
    (hδψ ((Metric.mem_ball.1 hx).trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2
  have hcomp_cd : ContDiffOn ℝ 1 (fun x ↦ g (ψ x)) (Metric.ball y₀ r₀) :=
    (hg_cd_V₁.of_le hs1).comp (hsψ_cd.mono hB_sψ) hB_V₁
  exact hcomp_cd.congr fun x hx ↦ (hr_eq x hx).2

private lemma exists_definable_c1_tubularNhds {D : OMinimalStructure} {n d : ℕ} {q s : ℕ∞ω}
    (hq1 : 1 ≤ q) (hqs : q + 1 ≤ s)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) s d M) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      D.IsDefinableTubularNhds 1 M U (Metric.nearestPointProj M) := by
  let r := Metric.nearestPointProj M
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := interior (Metric.unpSet M)
  have hU₁_open : IsOpen U₁ := isOpen_interior
  have hU₁_def : D.IsDefinableEuclidean U₁ := (isDefinableEuclidean_unpSet hM_def).interior
  have hr_def1 : D.IsDefinableEuclideanMap U₁ r :=
    (isDefinableEuclideanMap_nearestPointProj hM_def).mono hU₁_def interior_subset
  let eLp : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let V₁ : Set (Fin n → ℝ) := {x : Fin n → ℝ | WithLp.toLp 2 x ∈ U₁}
  have hV₁_def : D.IsDefinable V₁ := isDefinableEuclidean_iff.mp hU₁_def
  have hV₁_open : IsOpen V₁ := eLp.symm.continuous.isOpen_preimage U₁ hU₁_open
  let f : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ r (WithLp.toLp 2 x) i
  have hf_def : ∀ i : Fin n, D.IsDefinableFun V₁ (f i) := fun i ↦
    isDefinableEuclideanFun_iff.mp ((isDefinableEuclideanMap_iff_coord.mp hr_def1).2 i)
  let Dpart : Fin n → Fin n → Set (Fin n → ℝ) := fun i j ↦
    {x ∈ V₁ | DifferentiableAt ℝ (fun t : ℝ ↦ f i (Function.update x j t)) (x j)}
  have hDpart_def : ∀ i j : Fin n, D.IsDefinable (Dpart i j) :=
    fun i j ↦ IsDefinable.differentiableAt_partial hV₁_open (hf_def i) j
  let V₂ : Set (Fin n → ℝ) := V₁ ∩ interior (⋂ i : Fin n, ⋂ j : Fin n, Dpart i j)
  have hV₂_open : IsOpen V₂ := hV₁_open.inter isOpen_interior
  have hV₂_def : D.IsDefinable V₂ :=
    hV₁_def.inter (IsDefinable.iInter_fin fun i ↦ IsDefinable.iInter_fin (hDpart_def i)).interior
  have hV₂_sub_D : ∀ i j : Fin n, V₂ ⊆ Dpart i j := fun i j _ hx ↦
    Set.mem_iInter.1 (Set.mem_iInter.1 (interior_subset hx.2) i) j
  let g : Fin n → Fin n → (Fin n → ℝ) → ℝ := fun i j ↦ partialDeriv j (f i)
  have hg_def : ∀ i j : Fin n, D.IsDefinableFun V₂ (g i j) := fun i j ↦
    ((hf_def i).partialDeriv hV₁_open j).mono hV₂_def (hV₂_sub_D i j)
  let Cpart : Fin n → Fin n → Set (Fin n → ℝ) := fun i j ↦
    {x ∈ V₂ | ContinuousAt (g i j) x}
  have hCpart_def : ∀ i j : Fin n, D.IsDefinable (Cpart i j) :=
    fun i j ↦ IsDefinable.continuousAt_of_isOpen hV₂_open (hg_def i j)
  let V : Set (Fin n → ℝ) := V₂ ∩ interior (⋂ i : Fin n, ⋂ j : Fin n, Cpart i j)
  have hV_open : IsOpen V := hV₂_open.inter isOpen_interior
  have hV_def : D.IsDefinable V :=
    hV₂_def.inter (IsDefinable.iInter_fin fun i ↦ IsDefinable.iInter_fin (hCpart_def i)).interior
  have hV_sub_C : ∀ i j : Fin n, V ⊆ Cpart i j := fun i j _ hx ↦
    Set.mem_iInter.1 (Set.mem_iInter.1 (interior_subset hx.2) i) j
  have hf_cd1 : ∀ i : Fin n, ContDiffOn ℝ 1 (f i) V := fun i ↦ by
    refine contDiffOn_one_of_continuousOn_partialDeriv (g := fun j ↦ g i j)
      hV_open (fun y hy j ↦ ?_) (fun j ↦ ?_)
    · have hyD := hV₂_sub_D i j hy.1
      have hd : HasDerivAt (fun t : ℝ ↦ f i (Function.update y j t)) (g i j y) (y j) :=
        hyD.2.hasDerivAt
      exact hd
    · exact fun y hy ↦ (hV_sub_C i j hy).2.continuousWithinAt
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ V}
  have hU_open : IsOpen U := eLp.continuous.isOpen_preimage V hV_open
  have hU_def : D.IsDefinableEuclidean U :=
    isDefinableEuclidean_iff.mpr (hV_def.of_eq (Set.ext fun _ ↦ Iff.rfl))
  have hU_sub_unp : U ⊆ Metric.unpSet M := fun _ hx ↦ interior_subset hx.1.1
  have hMU : M ⊆ U := by
    intro y₀ hy₀
    obtain ⟨r₀, hr₀_pos, hball_unp, hball_cd1⟩ :=
      exists_ball_subset_unpSet_contDiffOn hq1 hqs hM hy₀
    let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | WithLp.toLp 2 x ∈ Metric.ball y₀ r₀}
    have hB_open : IsOpen B := eLp.symm.continuous.isOpen_preimage _ Metric.isOpen_ball
    have hy₀B : y₀.ofLp ∈ B := by
      simpa only [B, mem_ofPred_eq, WithLp.toLp_ofLp] using Metric.mem_ball_self hr₀_pos
    have hB_sub_V₁ : B ⊆ V₁ := fun _ hx ↦ interior_maximal hball_unp Metric.isOpen_ball hx
    have hfB_cd1 : ∀ i : Fin n, ContDiffOn ℝ 1 (f i) B := fun i ↦ by
      have hcoord : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ r x i)
          (Metric.ball y₀ r₀) :=
        (contDiffOn_piLp (𝕜 := ℝ) 2).1 hball_cd1 i
      exact hcoord.comp eLp.symm.contDiff.contDiffOn fun _ hx ↦ hx
    have hfB_diff : ∀ i : Fin n, ∀ x ∈ B, DifferentiableAt ℝ (f i) x := fun i x hx ↦
      ((hfB_cd1 i).contDiffAt (hB_open.mem_nhds hx)).differentiableAt one_ne_zero
    have hB_sub_D : ∀ i j : Fin n, B ⊆ Dpart i j := fun i j x hx ↦ by
      refine ⟨hB_sub_V₁ hx, ?_⟩
      have hupd : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) :=
        hasDerivAt_update x j (x j)
      have hfd : HasFDerivAt (f i) (fderiv ℝ (f i) x) (Function.update x j (x j)) := by
        simpa only [Function.update_eq_self] using (hfB_diff i x hx).hasFDerivAt
      exact (hfd.comp_hasDerivAt (x j) hupd).differentiableAt
    have hB_sub_V₂ : B ⊆ V₂ := fun x hx ↦
      ⟨hB_sub_V₁ hx, interior_maximal (Set.subset_iInter fun i ↦ Set.subset_iInter fun j ↦
        hB_sub_D i j) hB_open hx⟩
    have hB_sub_C : ∀ i j : Fin n, B ⊆ Cpart i j := fun i j x hx ↦ by
      refine ⟨hB_sub_V₂ hx, ?_⟩
      have hEq : ∀ y ∈ B, g i j y = fderiv ℝ (f i) y (Pi.single j (1 : ℝ)) := fun y hy ↦ by
        have hupd : HasDerivAt (Function.update y j) (Pi.single j (1 : ℝ)) (y j) :=
          hasDerivAt_update y j (y j)
        have hfd : HasFDerivAt (f i) (fderiv ℝ (f i) y) (Function.update y j (y j)) := by
          simpa only [Function.update_eq_self] using (hfB_diff i y hy).hasFDerivAt
        exact (hfd.comp_hasDerivAt (y j) hupd).deriv
      have hcont_fd : ContinuousAt (fun y ↦ fderiv ℝ (f i) y (Pi.single j (1 : ℝ))) x :=
        ((((hfB_cd1 i).contDiffAt (hB_open.mem_nhds hx)).continuousAt_fderiv one_ne_zero).clm_apply
          continuousAt_const)
      exact hcont_fd.congr (Eventually.mono (hB_open.mem_nhds hx) fun y hy ↦ (hEq y hy).symm)
    have hB_sub_V : B ⊆ V := fun x hx ↦
      ⟨hB_sub_V₂ hx, interior_maximal (Set.subset_iInter fun i ↦ Set.subset_iInter fun j ↦
        hB_sub_C i j) hB_open hx⟩
    exact hB_sub_V hy₀B
  have hr_cd1 : ContDiffOn ℝ 1 r U := by
    refine (contDiffOn_piLp (𝕜 := ℝ) 2).2 fun i ↦ ?_
    exact (hf_cd1 i).comp eLp.contDiff.contDiffOn fun _ hx ↦ hx
  refine ⟨U, isDefinableTubularNhds_iff.mpr ⟨hU_open, hMU, hU_def, ?_, hr_cd1, ?_, ?_, ?_⟩⟩
  · exact (isDefinableEuclideanMap_nearestPointProj hM_def).mono hU_def hU_sub_unp
  · exact fun x hx ↦ Metric.nearestPointProj_mem_of_mem_unpSet (hU_sub_unp hx)
  · exact fun x hxM ↦ Metric.nearestPointProj_of_mem hxM
  · intro x hx y hyM hne
    have hinf := Metric.dist_nearestPointProj_of_mem_unpSet (hU_sub_unp hx)
    have hle : dist x (r x) ≤ dist x y := by
      rw [hinf]
      exact Metric.infDist_le_dist_of_mem hyM
    rcases hle.lt_or_eq with hlt | heq
    · simpa only [dist_eq_norm] using hlt
    · exfalso
      have hy_proj : y ∈ Metric.metricProjSet M x :=
        Metric.mem_metricProjSet_iff_dist_eq_infDist.2 ⟨hyM, (heq.symm.trans hinf)⟩
      exact hne (Metric.eq_nearestPointProj_of_mem_unpSet (hU_sub_unp hx) hy_proj)

end LocalAndGlobal

/-! ### Main Existence Theorem -/

/-- **Existence of definable tubular neighborhoods**: every `D`-definable `C^s` embedded
submanifold `M ⊆ EuclideanSpace ℝ (Fin n)` admits a `D`-definable `C^q` closest-point tubular
neighborhood `(U, Metric.nearestPointProj M)` for any `1 ≤ q` with `q + 1 ≤ s` (in particular,
`C^{p-1}` when `M` is `C^p` with `p ≥ 2`, and `C^∞` when `M` is `C^∞`). -/
theorem exists_definableTubularNhds {D : OMinimalStructure} {n d : ℕ} {q s : ℕ∞ω}
    (hq1 : 1 ≤ q) (hqs : q + 1 ≤ s)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) s d M) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      D.IsDefinableTubularNhds q M U (Metric.nearestPointProj M) := by
  obtain ⟨U, hU1⟩ := exists_definable_c1_tubularNhds hq1 hqs hM_def hM
  let r := Metric.nearestPointProj M
  have hs1 : 1 ≤ s := le_trans hq1 (le_trans le_self_add hqs)
  have hs0 : s ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hs1
  have hq0 : q ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hq1
  have hqs_le : q ≤ s := le_trans le_self_add hqs
  have hr_cd_q : ContDiffOn ℝ q r U := by
    intro x₀ hx₀
    suffices h : ContDiffAt ℝ q r x₀ from h.contDiffWithinAt
    let y₀ := r x₀
    have hy₀M : y₀ ∈ M := hU1.mapsTo hx₀
    obtain ⟨e, hy₀src, hslice, he, hesymm⟩ :=
      ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y₀ hy₀M
    let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
    let u₀ : Fin d → ℝ := (e y₀).1
    have hey₀ : (u₀, (0 : Fin k → ℝ)) = e y₀ := hslice.mk_fst_zero_eq hy₀src hy₀M
    obtain ⟨V₁, V₂, hV₁, hV₂, hu₀V₁, h0V₂, hVsub⟩ :=
      isOpen_prod_iff.1 e.open_target _ _ (hey₀ ▸ e.map_source hy₀src)
    let g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u, 0)
    have hg_cd_V₁ : ContDiffOn ℝ s g V₁ :=
      (contMDiffOn_iff_contDiffOn.1 hesymm).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun u hu ↦ hVsub ⟨hu, h0V₂⟩
    have hg_cd : ContDiffAt ℝ s g u₀ := hg_cd_V₁.contDiffAt (hV₁.mem_nhds hu₀V₁)
    have hg_inj : Function.Injective (fderiv ℝ g u₀) := by
      simpa only [u₀] using Manifold.injective_fderiv_sliceParam hs1 hy₀src hy₀M hslice he hesymm
    let uMap : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ) := fun x ↦ (e (r x)).1
    have huMap_0 : uMap x₀ = u₀ := rfl
    have hr_diff_x₀ : DifferentiableAt ℝ r x₀ := hU1.differentiableAt le_rfl hx₀
    have he_diff_y₀ : DifferentiableAt ℝ e y₀ :=
      ((contMDiffOn_iff_contDiffOn.1 he).contDiffAt
        (e.open_source.mem_nhds hy₀src)).differentiableAt hs0
    have huMap_diff : DifferentiableAt ℝ uMap x₀ := he_diff_y₀.fst.comp x₀ hr_diff_x₀
    have h_near : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ r x ∈ e.source := by
      have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ U := hU1.isOpen.mem_nhds hx₀
      have h2 : ∀ᶠ x in 𝓝 x₀, r x ∈ e.source :=
        (hU1.continuousOn.continuousAt (hU1.isOpen.mem_nhds hx₀)).tendsto.eventually
          (e.open_source.mem_nhds hy₀src)
      exact h1.and h2
    have hu_zero : ∀ᶠ x in 𝓝 x₀, orthogSystem g (x, uMap x) = 0 := by
      filter_upwards [h_near] with x ⟨hxU, hrx_src⟩
      have hrxM : r x ∈ M := hU1.mapsTo hxU
      have hrx_eq : r x = g (uMap x) := by
        dsimp only [g, uMap]
        rw [hslice.mk_fst_zero_eq hrx_src hrxM, e.left_inv hrx_src]
      ext i
      have htan : fderiv ℝ g (uMap x) (Pi.single i (1 : ℝ)) ∈
          Manifold.euclideanTangentSubspace M (r x) := by
        simpa only [uMap] using Manifold.fderiv_sliceParam_mem_euclideanTangentSubspace
          hs1 hrx_src hrxM hslice he hesymm (Pi.single i (1 : ℝ))
      dsimp only [orthogSystem]
      rw [← hrx_eq]
      exact hU1.inner_sub_tangent_eq_zero hs1 hM hxU htan
    have hF_cd : ContDiffAt ℝ q (orthogSystem g) (x₀, u₀) := contDiffAt_orthogSystem hqs hg_cd
    have hF_inv := isInvertible_fderiv_orthogSystem_snd hq1 hqs hg_cd hg_inj huMap_0
      huMap_diff hu_zero
    let ψ := hF_cd.implicitFunction hq0 hF_inv
    have hψ_self : ψ x₀ = u₀ := hF_cd.implicitFunction_apply_self hq0 hF_inv
    have hψ_cd : ContDiffAt ℝ q ψ x₀ := hF_cd.contDiffAt_implicitFunction hq0 hF_inv
    have hF_eq_iff := hF_cd.eventually_apply_eq_iff_implicitFunction hq0 hF_inv
    have hpair_tend : Tendsto (fun x ↦ (x, uMap x)) (𝓝 x₀) (𝓝 (x₀, u₀)) :=
      continuousAt_id.prodMk huMap_diff.continuousAt
    have hF_x₀ : orthogSystem g (x₀, u₀) = 0 := by
      have hx₀_self := hu_zero.self_of_nhds
      rwa [huMap_0] at hx₀_self
    have huMap_eq_ψ : ∀ᶠ x in 𝓝 x₀, ψ x = uMap x := by
      filter_upwards [hu_zero, hpair_tend.eventually hF_eq_iff] with x hFx hiff
      exact hiff.1 (hFx.trans hF_x₀.symm)
    have hr_eq_gψ : r =ᶠ[𝓝 x₀] fun x ↦ g (ψ x) := by
      filter_upwards [h_near, huMap_eq_ψ] with x ⟨hxU, hrx_src⟩ hψx
      have hrxM : r x ∈ M := hU1.mapsTo hxU
      dsimp only [g]
      rw [hψx]
      dsimp only [uMap]
      rw [hslice.mk_fst_zero_eq hrx_src hrxM, e.left_inv hrx_src]
    have hg_cd_q : ContDiffAt ℝ q g (ψ x₀) := by
      rw [hψ_self]
      exact hg_cd.of_le hqs_le
    exact (hg_cd_q.comp x₀ hψ_cd).congr_of_eventuallyEq hr_eq_gψ
  exact ⟨U, isDefinableTubularNhds_iff.mpr
    ⟨hU1.isOpen, hU1.subset, hU1.isDefinableEuclidean, hU1.isDefinableEuclideanMap,
      hr_cd_q, hU1.mapsTo, fun _ hxM ↦ hU1.eq_self_of_mem hxM,
      fun _ hxU _ hyM hne ↦ hU1.norm_sub_lt_of_ne hxU hyM hne⟩⟩

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private noncomputable def parabolaChartEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₜ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) where
  toFun p := (fun _ ↦ p 0, fun _ ↦ p 1 - (p 0) ^ 2)
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1 0, q.2 0 + (q.1 0) ^ 2]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv q := by
    ext i
    · fin_cases i; simp
    · fin_cases i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop)

/-- Positive witness: in `Real.semialgebraicOMinimalStructure`, the nonconvex unbounded parabola
`{p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2}` admits a `C^∞` definable tubular neighborhood
`(U, Metric.nearestPointProj M)`. -/
theorem exists_definableTubularNhds_parabola :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
    (∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      semialgebraicOMinimalStructure.IsDefinableTubularNhds ∞ M U (Metric.nearestPointProj M)) ∧
      ¬ Convex ℝ M ∧ ¬ IsCompact M := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
  have univ2 := IsDefinableEuclidean.univ semialgebraicOMinimalStructure 2
  have hM_def : semialgebraicOMinimalStructure.IsDefinableEuclidean M := by
    have hsq : semialgebraicOMinimalStructure.IsDefinableEuclideanFun Set.univ
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2) :=
      ((IsDefinableEuclideanFun.coord univ2 0).mul
        (IsDefinableEuclideanFun.coord univ2 0)).congr fun _ _ ↦ (sq _).symm
    exact (IsDefinableEuclidean.eq_fun (IsDefinableEuclideanFun.coord univ2 1) hsq).of_eq
      (Set.ext fun _ ↦ by simp [M])
  have hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M := by
    refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 1 → ℝ)
      (by simp) (by simp) fun y _ ↦ ?_
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    have he_cd : ContDiff ℝ ∞ parabolaChartEquiv :=
      ContDiff.prodMk (contDiff_pi.2 fun _ ↦ p0.contDiff)
        (contDiff_pi.2 fun _ ↦ p1.contDiff.sub (p0.contDiff.pow 2))
    have he_symm_cd : ContDiff ℝ ∞ parabolaChartEquiv.symm := by
      have hcoord : ContDiff ℝ ∞
          (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ![q.1 0, q.2 0 + (q.1 0) ^ 2]) := by
        rw [contDiff_pi]
        intro i
        fin_cases i
        · exact q0.contDiff.comp contDiff_fst
        · exact (q0.contDiff.comp contDiff_snd).add ((q0.contDiff.comp contDiff_fst).pow 2)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hcoord
    refine ⟨parabolaChartEquiv.toOpenPartialHomeomorph, Set.mem_univ y, ?_,
      he_cd.contMDiff.contMDiffOn, he_symm_cd.contMDiff.contMDiffOn⟩
    refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
    change z 1 = (z 0) ^ 2 ↔
      (parabolaChartEquiv z).1 ∈ Set.univ ∧ (parabolaChartEquiv z).2 = 0
    constructor
    · intro hz
      refine ⟨Set.mem_univ _, ?_⟩
      ext _
      exact sub_eq_zero.2 hz
    · rintro ⟨-, h2⟩
      exact sub_eq_zero.1 (congrFun h2 0)
  refine ⟨exists_definableTubularNhds (q := (∞ : ℕ∞ω)) (s := (∞ : ℕ∞ω))
      (by simp) (by simp) hM_def hM_sub, ?_, ?_⟩
  · intro hconv
    let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 4]
    have hp₀ : p₀ ∈ M := by simp [M, p₀]
    have hp₂ : p₂ ∈ M := by change (4 : ℝ) = (2 : ℝ) ^ 2; norm_num
    have hmid : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂ ∈ M :=
      hconv hp₀ hp₂ (by norm_num) (by norm_num) (by norm_num)
    change ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂) 1 =
      (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂) 0) ^ 2 at hmid
    simp [p₀, p₂] at hmid
    norm_num at hmid
  · intro hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let t : ℝ := max R 0 + 1
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, t ^ 2]
    have hpM : p ∈ M := by simp [M, p]
    have hle : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hpM
    have hcoord0 : |p 0| ≤ ‖p‖ := by
      simpa using PiLp.norm_apply_le p (0 : Fin 2)
    have hpt : p 0 = t := by simp [p]
    have ht0 : 0 ≤ t := by positivity
    rw [hpt, abs_of_nonneg ht0] at hcoord0
    linarith [le_max_left R 0]

/-- Negative witness: the discrete integer lattice `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ ℤ}` is
a `0`-dimensional `C^∞` embedded submanifold of `ℝ¹`, yet it fails to admit any definable tubular
neighborhood `(U, r)` in any o-minimal structure `D` — demonstrating that the definability
hypothesis on `M` in `exists_definableTubularNhds` cannot be dropped. -/
theorem isEmbeddedSubmanifold_intCast_and_not_definableTubularNhds :
    let M : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ 0 M ∧
      ∀ (D : OMinimalStructure) (q : ℕ∞ω) (U : Set (EuclideanSpace ℝ (Fin 1)))
        (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        ¬ D.IsDefinableTubularNhds q M U r := by
  let M : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
  refine ⟨?_, fun D q U r ↦ not_isDefinableTubularNhds_intCast D q U r⟩
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 0 → ℝ) (G := Fin 1 → ℝ)
    (by simp) (by simp) fun y hy ↦ ?_
  obtain ⟨k, hk⟩ := hy
  let E : EuclideanSpace ℝ (Fin 1) ≃ₜ ((Fin 0 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun x ↦ (Fin.elim0, fun _ ↦ x 0 - y 0)
      invFun := fun q ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![q.2 0 + y 0]
      left_inv := fun x ↦ by ext i; fin_cases i; simp
      right_inv := fun q ↦ by
        ext i
        · exact Fin.elim0 i
        · fin_cases i; simp
      continuous_toFun := by fun_prop
      continuous_invFun := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (by fun_prop) }
  let e := E.toOpenPartialHomeomorph.restrOpen (Metric.ball y (1 / 2)) Metric.isOpen_ball
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hE_cd : ContDiff ℝ ∞ E :=
    ContDiff.prodMk contDiff_const (contDiff_pi.2 fun _ ↦ p0.contDiff.sub contDiff_const)
  have hEs_cd : ContDiff ℝ ∞ E.symm := by
    have hpi : ContDiff ℝ ∞ (fun q : (Fin 0 → ℝ) × (Fin 1 → ℝ) ↦ ![q.2 0 + y 0]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      exact (q0.contDiff.comp contDiff_snd).add contDiff_const
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp hpi
  refine ⟨e, ?_, ?_, hE_cd.contMDiff.contMDiffOn, hEs_cd.contMDiff.contMDiffOn⟩
  · simp [e, E]
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    have hz_ball : dist z y < 1 / 2 := by simpa [e, E, Metric.mem_ball] using hz
    have hz0 : |z 0 - (k : ℝ)| < 1 / 2 := by
      have hcoord : |z 0 - y 0| ≤ ‖z - y‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - y) (0 : Fin 1)
      rw [← dist_eq_norm, ← hk] at hcoord
      exact hcoord.trans_lt hz_ball
    constructor
    · rintro ⟨m, hm⟩
      have hkm : |(m : ℝ) - (k : ℝ)| < 1 / 2 := by simpa [← hm] using hz0
      have hdiff0 : (m : ℝ) - (k : ℝ) = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by rintro rfl; simp at hne))
        linarith
      refine ⟨Set.mem_univ _, ?_⟩
      ext _
      change z 0 - y 0 = 0
      linarith [hk, hm]
    · rintro ⟨-, h2⟩
      have hz_eq : z 0 = y 0 := sub_eq_zero.1 (congrFun h2 0)
      exact ⟨k, by rw [hz_eq, hk]⟩

/-- Negative witness: the semialgebraic corner `M = {p : EuclideanSpace ℝ (Fin 2) | p 1 = |p 0|}`
admits no closest-point tubular neighborhood `(U, r)` of any regularity `q : ℕ∞ω` in any
o-minimal structure `D`, because every point `(0, t)` with `t > 0` has two distinct closest points
`(±t/2, t/2)` in `M`. -/
theorem not_isDefinableTubularNhds_absCorner (D : OMinimalStructure) (q : ℕ∞ω)
    (U : Set (EuclideanSpace ℝ (Fin 2)))
    (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ D.IsDefinableTubularNhds q {p : EuclideanSpace ℝ (Fin 2) | p 1 = |p 0|} U r := by
  intro h
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = |p 0|}
  have h0M : (0 : EuclideanSpace ℝ (Fin 2)) ∈ M := by simp [M]
  obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.1 h.isOpen 0 (h.subset h0M)
  let t : ℝ := δ / 2
  have htpos : 0 < t := by positivity
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) t
  have hxU : x ∈ U := hδU (by
    rw [Metric.mem_ball, dist_zero_right]
    have hxnorm : ‖x‖ = t := by simp [x, Real.norm_of_nonneg htpos.le]
    dsimp only [t] at hxnorm
    linarith)
  let p₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t / 2, t / 2]
  let p₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(t / 2), t / 2]
  have hp₁M : p₁ ∈ M := by simp [M, p₁, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
  have hp₂M : p₂ ∈ M := by simp [M, p₂, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
  have hp_ne : p₁ ≠ p₂ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p₁, p₂] at h0
    linarith
  have hsq : ∀ p ∈ M, ‖x - p₁‖ ^ 2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p₂‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
    intro p (hp : p 1 = |p 0|)
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖x - y‖ ^ 2 = (y 0) ^ 2 + (t - y 1) ^ 2 := fun y ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x, sub_sq]
    rw [hnorm p, hnorm p₁, hnorm p₂, hp]
    have hp₁0 : p₁ 0 = t / 2 := by simp [p₁]
    have hp₁1 : p₁ 1 = t / 2 := by simp [p₁]
    have hp₂0 : p₂ 0 = -(t / 2) := by simp [p₂]
    have hp₂1 : p₂ 1 = t / 2 := by simp [p₂]
    rw [hp₁0, hp₁1, hp₂0, hp₂1]
    have hge : 0 ≤ 2 * (|p 0| - t / 2) ^ 2 := by positivity
    have habs : |p 0| ^ 2 = (p 0) ^ 2 := sq_abs (p 0)
    constructor <;> nlinarith
  have hr₁ : r x = p₁ := by
    by_contra hne
    have hlt := h.norm_sub_lt_of_ne hxU hp₁M (Ne.symm hne)
    have hle : ‖x - r x‖ ^ 2 < ‖x - p₁‖ ^ 2 := by
      nlinarith [norm_nonneg (x - r x), norm_nonneg (x - p₁)]
    linarith [(hsq (r x) (h.mapsTo hxU)).1]
  have hr₂ : r x = p₂ := by
    by_contra hne
    have hlt := h.norm_sub_lt_of_ne hxU hp₂M (Ne.symm hne)
    have hle : ‖x - r x‖ ^ 2 < ‖x - p₂‖ ^ 2 := by
      nlinarith [norm_nonneg (x - r x), norm_nonneg (x - p₂)]
    linarith [(hsq (r x) (h.mapsTo hxU)).2]
  exact hp_ne (hr₁.symm.trans hr₂)

end Witnesses

end OMinimalStructure

end Real

