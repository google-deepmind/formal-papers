module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Supremal Negative Type on Finite Spaces, Ultrametrics, and Benchmark Spaces

This module develops three structural chapters of the theory of $p$-negative type and supremal
negative type $\wp(X)$ built on `PaperLib.Topology.MetricSpace.NegativeType.Basic`:

1. **Openness of strict $p$-negative type and Deza–Maehara–Weston positivity**:
   on any finite pseudometric or metric space $X$ (`[Finite X]`), compactness of the unit sphere
   in the zero-sum hyperplane $F_0(X)$ and joint continuity of
   $(p, \xi) \mapsto \langle D_p \xi, \xi \rangle$ make
   $\{p \in \mathbb{R} \mid \mathrm{IsStrictPNegativeType}\ p\ X\}$ open in $\mathbb{R}$, yielding
   $\delta > 0$ with strict $p$-negative type on $[0, \delta]$ and hence $\wp(X) > 0$.
2. **Ultrametric spaces (Faver et al.)**:
   every ultrametric space (`IsUltrametricDist X`) has strict $p$-negative type for all $p \ge 0$
   (via the layer-cake decomposition of $D_p$ along the closed-ball equivalence relations on finite
   subsets) and therefore satisfies $\wp(X) = \infty$; conversely, if $\wp(X) = \infty$ (in
   particular if $X$ has $p$-negative type for every $p > 0$), then `IsUltrametricDist X` holds.
3. **Benchmark spaces ($K_{n,n}$, collinear $\{0, 1, 2\}$, and $C([0, 1], \mathbb{R})$)**:
   the complete bipartite metric space `Metric.CompleteBipartite n` ($n \ge 2$) satisfies
   $\wp(K_{n,n}) \le \log_2(n / (n - 1))$; every finite metric space embeds isometrically into
   $C([0, 1], \mathbb{R})$ via Kuratowski's map and piecewise-affine interpolation, forcing
   $\wp(C([0, 1], \mathbb{R})) = 0$; and the collinear three-point set $\{0, 1, 2\} \subset
   \mathbb{R}$ (hence also $\mathbb{R}$) fails $p$-negative type for all $p > 2$ and satisfies
   $\wp(\{0, 1, 2\}) \le 2$ and $\wp(\mathbb{R}) \le 2$.

## Main declarations

* `Metric.isOpen_setOf_isStrictPNegativeType`,
  `Metric.exists_pos_isStrictPNegativeType_of_fintype`,
  `Metric.supremalPNegativeType_pos_of_fintype`.
* `Metric.isStrictPNegativeType_of_isUltrametricDist`,
  `Metric.supremalPNegativeType_of_isUltrametricDist`,
  `Metric.isUltrametricDist_of_supremalPNegativeType_eq_top`,
  `Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist`,
  `Metric.isUltrametricDist_of_forall_isPNegativeType`.
* `Metric.CompleteBipartite`, `Metric.CompleteBipartite.equivProd`,
  `Metric.CompleteBipartite.dist_eq`, `Metric.CompleteBipartite.dist_of_side_ne`,
  `Metric.CompleteBipartite.dist_of_side_eq_of_ne`,
  `Metric.not_isPNegativeType_completeBipartite`,
  `Metric.supremalPNegativeType_completeBipartite_le`.
* `Metric.exists_isometry_continuousMap_Icc`,
  `Metric.supremalPNegativeType_continuousMap_Icc`.
* `Metric.not_isPNegativeType_of_gt_two_collinear`,
  `Metric.supremalPNegativeType_le_two_of_collinear`,
  `Metric.supremalPNegativeType_real_le_two`.

## References

* Ian Doust, Anthony Weston, *Polygonal equalities and $p$-negative type*, arXiv:2404.06658
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Metric

/-! ### Openness of Strict $p$-Negative Type and Deza–Maehara–Weston Positivity -/

section OpennessAndPositivity

private lemma isCompact_zeroSumSphere (X : Type*) [Fintype X] :
    IsCompact ((EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) ∩
      Metric.sphere 0 1) := by
  have hclosed : IsClosed (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) := by
      have hsum : ∀ s : Finset X,
          Continuous (fun ξ : EuclideanSpace ℝ X ↦ ∑ x ∈ s, ξ.ofLp x) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          rw [show (fun ξ : EuclideanSpace ℝ X ↦ ∑ x ∈ insert a s, ξ.ofLp x) =
              fun ξ ↦ ξ.ofLp a + ∑ x ∈ s, ξ.ofLp x from funext fun _ ↦ Finset.sum_insert ha]
          exact (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) a).add ih
      exact hsum Finset.univ
    have hset : (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) =
        (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) ⁻¹' {0} := by
      ext ξ; simp [EuclideanSpace.mem_zeroSumSubmodule_iff]
    rw [hset]
    exact isClosed_singleton.preimage hcont
  exact (isCompact_sphere (0 : EuclideanSpace ℝ X) 1).inter_left hclosed

/-- On a finite pseudometric space $X$, the set of exponents $p \in \mathbb{R}$ for which $X$ has
strict $p$-negative type is open in $\mathbb{R}$. -/
theorem isOpen_setOf_isStrictPNegativeType (X : Type*) [PseudoMetricSpace X] [Finite X] :
    IsOpen {p : ℝ | IsStrictPNegativeType p X} := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  let S : Set (EuclideanSpace ℝ X) :=
    (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) ∩ Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_zeroSumSphere X
  have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ X | ⟪pDistLin q.1 X q.2, q.2⟫_ℝ < 0} :=
    isOpen_lt (continuous_pDistQuad X) continuous_const
  have hsub : ({p₀} : Set ℝ) ×ˢ S ⊆
      {q : ℝ × EuclideanSpace ℝ X | ⟪pDistLin q.1 X q.2, q.2⟫_ℝ < 0} := by
    rintro ⟨p, ξ⟩ ⟨hp, hξ_mem, hξ_norm⟩
    have hp_eq : p = p₀ := Set.mem_singleton_iff.mp hp
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, h0, dist_zero_right, norm_zero] at hξ_norm
      exact zero_ne_one hξ_norm
    rw [hp_eq]
    exact (isStrictPNegativeType_fintype_iff.mp hp₀) ξ hξ_mem hξ_ne
  obtain ⟨U, V, hU_open, _, hp₀U, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS_compact hopen hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hp₀U (Set.mem_singleton p₀))) ?_
  intro p hpU
  rw [Set.mem_ofPred_eq, isStrictPNegativeType_fintype_iff]
  intro ξ hξ hne
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne
  let u : EuclideanSpace ℝ X := ‖ξ‖⁻¹ • ξ
  have huS : u ∈ S := by
    refine ⟨Submodule.smul_mem _ _ hξ, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have hu_neg : ⟪pDistLin p X u, u⟫_ℝ < 0 := hUV (Set.mk_mem_prod hpU (hSV huS))
  have hscale : ⟪pDistLin p X u, u⟫_ℝ = ‖ξ‖⁻¹ ^ 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ := by
    simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  rw [hscale] at hu_neg
  have hinv_sq_pos : 0 < ‖ξ‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hnorm_pos)
  nlinarith

/-- Every finite metric space $X$ admits $\delta > 0$ such that $X$ has strict $p$-negative type
for all $p \in [0, \delta]$. -/
theorem exists_pos_isStrictPNegativeType_of_fintype (X : Type*) [MetricSpace X] [Finite X] :
    ∃ δ > 0, ∀ p ∈ Set.Icc (0 : ℝ) δ, IsStrictPNegativeType p X := by
  have hmem : {p : ℝ | IsStrictPNegativeType p X} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_setOf_isStrictPNegativeType X).mem_nhds (isStrictPNegativeType_zero X)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, half_pos hε_pos, fun p hp ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
  linarith [hp.2]

/-- Deza–Maehara–Weston positivity: every finite metric space $X$ has strictly positive supremal
$p$-negative type $\wp(X) > 0$. -/
theorem supremalPNegativeType_pos_of_fintype (X : Type*) [MetricSpace X] [Finite X] :
    0 < supremalPNegativeType X := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_isStrictPNegativeType_of_fintype X
  have hstrict : IsStrictPNegativeType δ X := hδ δ ⟨hδ_pos.le, le_rfl⟩
  exact (ENNReal.ofReal_pos.mpr hδ_pos).trans_le
    (le_supremalPNegativeType_of_isPNegativeType hstrict.isPNegativeType)

end OpennessAndPositivity

/-! ### Ultrametric Spaces (Faver et al.) -/

section Ultrametric

private lemma ultrametric_closedBall_sum_nonneg {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] [Fintype X] (r : ℝ) (hr : 0 ≤ r) (ξ : EuclideanSpace ℝ X) :
    0 ≤ ∑ x : X, ∑ y : X, (if dist x y ≤ r then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y := by
  classical
  let s : Setoid X :=
    { r := fun x y ↦ dist x y ≤ r
      iseqv :=
        { refl := fun x ↦ by rw [dist_self]; exact hr
          symm := fun {x y} h ↦ by rwa [dist_comm]
          trans := fun {x y z} hxy hyz ↦ (dist_triangle_max x y z).trans (max_le hxy hyz) } }
  let q : X → Quotient s := Quotient.mk s
  have hiff : ∀ x y : X, dist x y ≤ r ↔ q x = q y := fun x y ↦ by
    change s.r x y ↔ Quotient.mk s x = Quotient.mk s y
    exact Quotient.eq.symm
  let classes : Finset (Quotient s) := Finset.univ.image q
  have hmaps : ∀ x ∈ (Finset.univ : Finset X), q x ∈ classes := fun x _ ↦
    Finset.mem_image_of_mem q (Finset.mem_univ x)
  have hsum_eq :
      (∑ x : X, ∑ y : X, (if dist x y ≤ r then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y) =
      ∑ c ∈ classes, (∑ x ∈ Finset.univ.filter (fun x ↦ q x = c), ξ.ofLp x) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ ∑ y : X, (if dist x y ≤ r then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hqx : q x = c := (Finset.mem_filter.mp hx).2
    rw [Finset.mul_sum]
    have hrewrite : ∀ y : X,
        (if dist x y ≤ r then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y =
        if q y = c then ξ.ofLp x * ξ.ofLp y else 0 := fun y ↦ by
      by_cases hqy : q y = c
      · have hle : dist x y ≤ r := (hiff x y).mpr (hqx.trans hqy.symm)
        simp [hqy, hle]
      · have hnotle : ¬ dist x y ≤ r := fun hle ↦ hqy (((hiff x y).mp hle).symm.trans hqx)
        simp [hqy, hnotle]
    simp_rw [hrewrite, ← Finset.sum_filter]
  rw [hsum_eq]
  exact Finset.sum_nonneg fun c _ ↦ sq_nonneg _

private lemma layer_cake_telescope {L : ℕ} (a : Fin (L + 1) → ℝ) (ha0 : a 0 = 0) :
    ∀ (m : ℕ) (hm : m ≤ L),
      (∑ ℓ : Fin L, if ℓ.val < m then a ℓ.succ - a ℓ.castSucc else 0) = a ⟨m, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [ha0]
  | succ m ih =>
    intro hm
    have hsplit : ∀ ℓ : Fin L,
        (if ℓ.val < m + 1 then a ℓ.succ - a ℓ.castSucc else 0) =
        (if ℓ.val < m then a ℓ.succ - a ℓ.castSucc else 0) +
          (if ℓ = ⟨m, by omega⟩ then a (⟨m, by omega⟩ : Fin L).succ -
            a (⟨m, by omega⟩ : Fin L).castSucc else 0) := fun ℓ ↦ by
      by_cases h1 : ℓ.val < m
      · have h2 : ℓ.val < m + 1 := by omega
        have h3 : ℓ ≠ ⟨m, by omega⟩ := fun h ↦ by rw [h] at h1; exact lt_irrefl _ h1
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · by_cases h2 : ℓ.val = m
        · have h3 : ℓ = ⟨m, by omega⟩ := Fin.ext h2
          have h4 : ℓ.val < m + 1 := by omega
          simp only [h1, h4, ↓reduceIte, zero_add]
          simp only [h3, ↓reduceIte]
        · have h3 : ¬ ℓ.val < m + 1 := by omega
          have h4 : ℓ ≠ ⟨m, by omega⟩ := fun h ↦ h2 (congr_arg Fin.val h)
          simp only [h1, h3, h4, ↓reduceIte, add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ih (by omega)]
    have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
    have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, by omega⟩ := rfl
    rw [hcast, hsucc]
    ring

private lemma layer_cake_quad_eq {X : Type*} [PseudoMetricSpace X] [Fintype X] {L : ℕ}
    (r a : Fin (L + 1) → ℝ) {p : ℝ}
    (hdist : ∀ x y : X, distPow p x y =
      ∑ ℓ : Fin L,
        (a ℓ.succ - a ℓ.castSucc) * (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0))
    {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ⟪pDistLin p X ξ, ξ⟫_ℝ =
      - ∑ ℓ : Fin L, (a ℓ.succ - a ℓ.castSucc) *
          (∑ x : X, ∑ y : X,
            (if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y) := by
  have hsum_zero : ∑ x : X, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  rw [inner_pDistLin_self]
  simp_rw [hdist, Finset.sum_mul]
  have hstep1 :
      (∑ x : X, ∑ y : X, ∑ ℓ : Fin L,
        (a ℓ.succ - a ℓ.castSucc) *
          (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y) =
      ∑ ℓ : Fin L, ∑ x : X, ∑ y : X,
        (a ℓ.succ - a ℓ.castSucc) *
          (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y := by
    calc
      ∑ x : X, ∑ y : X, ∑ ℓ : Fin L,
          (a ℓ.succ - a ℓ.castSucc) *
            (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y
          = ∑ x : X, ∑ ℓ : Fin L, ∑ y : X,
              (a ℓ.succ - a ℓ.castSucc) *
                (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ℓ : Fin L, ∑ x : X, ∑ y : X,
            (a ℓ.succ - a ℓ.castSucc) *
              (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y :=
            Finset.sum_comm
  rw [hstep1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpull :
      (∑ x : X, ∑ y : X,
        (a ℓ.succ - a ℓ.castSucc) *
          (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y) =
      (a ℓ.succ - a ℓ.castSucc) *
        (∑ x : X, ∑ y : X, ξ.ofLp x * ξ.ofLp y -
          ∑ x : X, ∑ y : X,
            (if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hzero_prod : (∑ x : X, ∑ y : X, ξ.ofLp x * ξ.ofLp y) = 0 := by
    calc
      ∑ x : X, ∑ y : X, ξ.ofLp x * ξ.ofLp y
          = (∑ x : X, ξ.ofLp x) * ∑ y : X, ξ.ofLp y := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hsum_zero, zero_mul]
  rw [hpull, hzero_prod, zero_sub, mul_neg]

/-- Every ultrametric space has strict $p$-negative type for all $p \ge 0$. -/
theorem isStrictPNegativeType_of_isUltrametricDist {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] {p : ℝ} (hp : 0 ≤ p) : IsStrictPNegativeType p X := by
  classical
  rw [isStrictPNegativeType_iff]
  intro s ξ hξ hne
  let dists : Finset ℝ := (s.attach ×ˢ s.attach).image fun z ↦ dist z.1 z.2
  let rs : List ℝ := dists.sort (· ≤ ·)
  have hmem_rs : ∀ x y : s, dist x y ∈ rs := fun x y ↦ by
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
      Finset.mem_attach _ _⟩, rfl⟩
  have hsorted : rs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort dists (· ≤ ·)).and (Finset.sort_nodup dists (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hnonneg_rs : ∀ r ∈ rs, 0 ≤ r := fun r hr ↦ by
    rw [Finset.mem_sort] at hr
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
    exact dist_nonneg
  have hzero_mem : (0 : ℝ) ∈ rs := by
    have hne_s : s.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : IsEmpty s := by subst hemp; infer_instance
      exact hne (Subsingleton.elim ξ 0)
    obtain ⟨x₀, hx₀⟩ := hne_s
    simpa only [dist_self] using hmem_rs ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩
  have hlen_ge_two : 2 ≤ rs.length := by
    by_contra hlt
    have hsub : Subsingleton s := ⟨fun x y ↦ by
      by_contra hxy
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hzero_mem
      obtain ⟨j, hj, hrj⟩ := List.getElem_of_mem (hmem_rs x y)
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      omega⟩
    rw [EuclideanSpace.zeroSumSubmodule_eq_bot_of_subsingleton, Submodule.mem_bot] at hξ
    exact hne hξ
  have hrs_zero : rs[0]'(by omega) = 0 := by
    have h0_ge : (0 : ℝ) ≤ rs[0]'(by omega) := hnonneg_rs _ (List.getElem_mem _)
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hzero_mem
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact hri
    · have hlt : rs[0]'(by omega) < rs[i]'hi :=
        List.pairwise_iff_getElem.mp hsorted 0 i (by omega) hi hi_pos
      linarith
  let L : ℕ := rs.length - 1
  have hL_pos : 0 < L := by omega
  let r : Fin (L + 1) → ℝ := fun k ↦ rs[k.val]'(by omega)
  have hr_strictMono : StrictMono r := fun i j hij ↦
    List.pairwise_iff_getElem.mp hsorted i.val j.val (by omega) (by omega) hij
  have hr0 : r 0 = 0 := hrs_zero
  have hr_pos : ∀ k : Fin (L + 1), k ≠ 0 → 0 < r k := fun k hk ↦ by
    simpa only [hr0] using hr_strictMono (Fin.pos_iff_ne_zero.mpr hk)
  let a : Fin (L + 1) → ℝ := fun k ↦ if k = 0 then 0 else (r k) ^ p
  have ha0 : a 0 = 0 := by simp [a]
  have ha_pos1 : 0 < a ⟨1, by omega⟩ := by
    have hne0 : (⟨1, by omega⟩ : Fin (L + 1)) ≠ 0 := fun h ↦
      Nat.one_ne_zero (congr_arg Fin.val h)
    simp only [a, hne0, ↓reduceIte]
    exact Real.rpow_pos_of_pos (hr_pos _ hne0) p
  have ha_mono : ∀ ℓ : Fin L, a ℓ.castSucc ≤ a ℓ.succ := fun ℓ ↦ by
    have hne0 : ℓ.succ ≠ 0 := Fin.succ_ne_zero ℓ
    by_cases hℓ : ℓ.castSucc = 0
    · rw [hℓ, ha0]; simp only [a, hne0, ↓reduceIte]
      exact (Real.rpow_pos_of_pos (hr_pos _ hne0) p).le
    · simp only [a, hℓ, hne0, ↓reduceIte]
      exact Real.rpow_le_rpow (hr_pos _ hℓ).le
        (hr_strictMono (Fin.castSucc_lt_succ (i := ℓ))).le hp
  have hdistPow_eq : ∀ x y : s, distPow p x y = ∑ ℓ : Fin L,
      (a ℓ.succ - a ℓ.castSucc) * (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) := by
    intro x y
    obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem (hmem_rs x y)
    let k : Fin (L + 1) := ⟨k_nat, by omega⟩
    have hd_eq : dist x y = r k := hk_eq.symm
    have hlhs : distPow p x y = a k := by
      by_cases hk0 : k = 0
      · rw [distPow_eq_zero_of_dist_eq_zero (by rw [hd_eq, hk0, hr0]), hk0, ha0]
      · rw [distPow_of_dist_ne_zero (by rw [hd_eq]; exact (hr_pos k hk0).ne'), hd_eq]
        simp only [a, hk0, ↓reduceIte]
    have hterm : ∀ ℓ : Fin L,
        (a ℓ.succ - a ℓ.castSucc) * (1 - if dist x y ≤ r ℓ.castSucc then (1 : ℝ) else 0) =
        if ℓ.val < k.val then a ℓ.succ - a ℓ.castSucc else 0 := fun ℓ ↦ by
      rw [hd_eq]
      by_cases hlt : ℓ.val < k.val
      · have hnotle : ¬ r k ≤ r ℓ.castSucc :=
          not_le.mpr (hr_strictMono (show ℓ.castSucc < k from hlt))
        simp [hnotle, hlt]
      · have hle : r k ≤ r ℓ.castSucc :=
          hr_strictMono.monotone (show k ≤ ℓ.castSucc from Nat.le_of_not_lt hlt)
        simp [hle, hlt]
    rw [hlhs]
    simp_rw [hterm]
    exact (layer_cake_telescope a ha0 k.val (by omega)).symm
  rw [layer_cake_quad_eq r a hdistPow_eq hξ, neg_lt_zero]
  refine Finset.sum_pos' (fun ℓ _ ↦ mul_nonneg (sub_nonneg.mpr (ha_mono ℓ))
    (ultrametric_closedBall_sum_nonneg (r ℓ.castSucc) (hnonneg_rs _ (List.getElem_mem _)) ξ))
    ⟨⟨0, hL_pos⟩, Finset.mem_univ _, ?_⟩
  have hdiff_pos : 0 < a (⟨0, hL_pos⟩ : Fin L).succ - a (⟨0, hL_pos⟩ : Fin L).castSucc := by
    change 0 < a ⟨1, by omega⟩ - a 0
    rw [ha0, sub_zero]
    exact ha_pos1
  have hsum0 : (∑ x : s, ∑ y : s,
      (if dist x y ≤ r (⟨0, hL_pos⟩ : Fin L).castSucc then (1 : ℝ) else 0) *
        ξ.ofLp x * ξ.ofLp y) = ‖ξ‖ ^ 2 := by
    have hr0' : r (⟨0, hL_pos⟩ : Fin L).castSucc = 0 := hr0
    rw [hr0', EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : ∀ y : s,
        (if dist x y ≤ 0 then (1 : ℝ) else 0) * ξ.ofLp x * ξ.ofLp y =
        if y = x then (ξ.ofLp x) ^ 2 else 0 := fun y ↦ by
      by_cases hxy : y = x
      · subst hxy; simp [sq]
      · simp [not_le.mpr (dist_pos.mpr (Ne.symm hxy)), hxy]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum0]
  exact mul_pos hdiff_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Every ultrametric space has infinite supremal $p$-negative type: $\wp(X) = \infty$. -/
theorem supremalPNegativeType_of_isUltrametricDist (X : Type*) [MetricSpace X]
    [IsUltrametricDist X] : supremalPNegativeType X = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    have hle := le_supremalPNegativeType_of_isPNegativeType
      (isStrictPNegativeType_of_isUltrametricDist (X := X) (p :=
          (r : ℝ)) r.val_nonneg).isPNegativeType
    rwa [ENNReal.ofReal_coe_nnreal] at hle

/-- Conversely (Faver et al.), any metric space $X$ with $\wp(X) = \infty$ is an ultrametric space
(`IsUltrametricDist X`). -/
theorem isUltrametricDist_of_supremalPNegativeType_eq_top {X : Type*} [MetricSpace X]
    (h : supremalPNegativeType X = ⊤) : IsUltrametricDist X := by
  refine ⟨fun x y z ↦ ?_⟩
  set M : ℝ := max (dist x y) (dist y z)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left dist_nonneg
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hxy0 : dist x y ≤ 0 := (le_max_left _ _).trans hM0.symm.le
    have hyz0 : dist y z ≤ 0 := (le_max_right _ _).trans hM0.symm.le
    exact (dist_triangle x y z).trans (by linarith)
  · have hnbdd : ¬ BddAbove {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} := by
      rwa [bddAbove_isPNegativeType_iff_ne_top, not_not]
    have hroot : ∀ p : ℝ, 0 < p → IsPNegativeType p X →
        dist x z ≤ (4 : ℝ) ^ (1 / p) * M := fun p hp hnt ↦ by
      have hcnd := (isPNegativeType_iff_isConditionallyNegDef.mp hnt).sum_nonpos
        (ι := Fin 3) ![x, y, z] (c := ![(1 : ℝ), -2, 1]) (by simp [Fin.sum_univ_three]; ring)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hcnd
      simp only [distPow_of_pos hp, dist_self, Real.zero_rpow hp.ne', dist_comm y x, dist_comm z x,
        dist_comm z y] at hcnd
      have h1 : dist x y ^ p ≤ M ^ p := Real.rpow_le_rpow dist_nonneg (le_max_left _ _) hp.le
      have h2 : dist y z ^ p ≤ M ^ p := Real.rpow_le_rpow dist_nonneg (le_max_right _ _) hp.le
      have hbd : dist x z ^ p ≤ 4 * M ^ p := by linarith
      have hpow :=
        Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hbd (div_nonneg zero_le_one hp.le)
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_nonneg p),
        ← Real.rpow_mul hM_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
      exact hpow
    have hseq : ∀ n : ℕ, dist x z ≤ (4 : ℝ) ^ (1 / ((n : ℝ) + 1)) * M := fun n ↦ by
      obtain ⟨p, ⟨_, hnt⟩, hp_gt⟩ := not_bddAbove_iff.mp hnbdd ((n : ℝ) + 1)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hp_pos : 0 < p := hn1_pos.trans hp_gt
      have hinv : (1 : ℝ) / p ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le hn1_pos hp_gt.le
      have hrpow_le : (4 : ℝ) ^ (1 / p) ≤ (4 : ℝ) ^ (1 / ((n : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv
      exact (hroot p hp_pos hnt).trans (mul_le_mul_of_nonneg_right hrpow_le hM_nonneg)
    have htend :
        Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 / ((n : ℝ) + 1)) * M) atTop
          (𝓝 ((4 : ℝ) ^ (0 : ℝ) * M)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : ContinuousAt (fun t : ℝ ↦ (4 : ℝ) ^ t) 0 :=
        continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))
      exact (h2.tendsto.comp h1).mul tendsto_const_nhds
    rw [Real.rpow_zero, one_mul] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hseq)

/-- Faver et al. ultrametric characterization: a metric space $X$ has infinite supremal
$p$-negative type $\wp(X) = \infty$ if and only if $X$ is an ultrametric space. -/
theorem supremalPNegativeType_eq_top_iff_isUltrametricDist (X : Type*) [MetricSpace X] :
    supremalPNegativeType X = ⊤ ↔ IsUltrametricDist X :=
  ⟨isUltrametricDist_of_supremalPNegativeType_eq_top,
    fun _ ↦ supremalPNegativeType_of_isUltrametricDist X⟩

/-- If a metric space $X$ has $p$-negative type for every $p > 0$, then $X$ is an ultrametric
space (`IsUltrametricDist X`). -/
theorem isUltrametricDist_of_forall_isPNegativeType {X : Type*} [MetricSpace X]
    (h : ∀ p : ℝ, 0 < p → IsPNegativeType p X) : IsUltrametricDist X :=
  isUltrametricDist_of_supremalPNegativeType_eq_top <|
    ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
      have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hle := le_supremalPNegativeType_of_isPNegativeType (h ((r : ℝ) + 1) hpos)
      exact (show (r : ℝ≥0∞) ≤ ENNReal.ofReal ((r : ℝ) + 1) by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)).trans hle

end Ultrametric

/-! ### Complete Bipartite Benchmark $K_{n,n}$ -/

section CompleteBipartite

/-- The complete bipartite metric space $K_{n,n}$ with two parts of size $n$ (indexed by
`Bool × Fin n`) carrying the shortest-path graph metric: $d(u, u) = 0$, $d(u, v) = 1$ for vertices
in opposite parts, and $d(u, v) = 2$ for distinct vertices in the same part. -/
@[ext]
structure CompleteBipartite (n : ℕ) where
  /-- The bipartition side (`false` or `true`). -/
  side : Bool
  /-- The vertex index within the chosen part. -/
  idx : Fin n
  deriving DecidableEq

namespace CompleteBipartite

/-- Equivalence between `Metric.CompleteBipartite n` and `Bool × Fin n`. -/
@[expose] def equivProd (n : ℕ) : CompleteBipartite n ≃ Bool × Fin n where
  toFun u := (u.side, u.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply {n : ℕ} (u : CompleteBipartite n) :
    equivProd n u = (u.side, u.idx) := rfl

@[simp, grind =]
theorem equivProd_symm_apply {n : ℕ} (p : Bool × Fin n) :
    (equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Metric.CompleteBipartite n` is finite of cardinality $2 n$. -/
instance instFintype (n : ℕ) : Fintype (CompleteBipartite n) :=
  Fintype.ofEquiv (Bool × Fin n) (equivProd n).symm

/-- Cardinality of `Metric.CompleteBipartite n` is $2 n$. -/
@[simp, grind =]
theorem card (n : ℕ) : Fintype.card (CompleteBipartite n) = 2 * n := by
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Shortest-path metric space structure on `Metric.CompleteBipartite n`: distance $0$ on the
diagonal, $1$ across opposite parts, and $2$ between distinct vertices in the same part. -/
instance instMetricSpace (n : ℕ) : MetricSpace (CompleteBipartite n) :=
  let _ : TopologicalSpace (CompleteBipartite n) := ⊥
  have _ : DiscreteTopology (CompleteBipartite n) := ⟨rfl⟩
  let d : CompleteBipartite n → CompleteBipartite n → ℝ :=
    fun u v ↦ if u = v then 0 else if u.side = v.side then 2 else 1
  MetricSpace.ofDistTopology d
    (fun u ↦ by simp [d])
    (fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [d]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [d, huv, hvu, ↓reduceIte, eq_comm])
    (fun u v w ↦ by
      by_cases huv : u = v
      · subst huv; simp [d]
      · by_cases hvw : v = w
        · subst hvw; simp [d]
        · by_cases huw : u = w
          · subst huw
            have h1 : 0 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
            have h2 : 0 ≤ d v u := by dsimp only [d]; split_ifs <;> norm_num
            have h0 : d u u = 0 := by simp [d]
            linarith
          · have h1 : 1 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
            have h2 : 1 ≤ d v w := by dsimp only [d]; split_ifs <;> norm_num
            have h3 : d u w ≤ 2 := by dsimp only [d]; split_ifs <;> norm_num
            linarith)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
      have hxy : x = y := by
        by_contra hne
        have h1 : 1 ≤ d x y := by dsimp only [d]; split_ifs <;> norm_num
        linarith
      rwa [← hxy]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun u v h ↦ by
      by_contra hne
      have h1 : 1 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
      linarith)

/-- Explicit distance formula on `Metric.CompleteBipartite n`. -/
theorem dist_eq {n : ℕ} (u v : CompleteBipartite n) :
    dist u v = if u = v then 0 else if u.side = v.side then 2 else 1 := rfl

/-- Distance between vertices in opposite parts of `Metric.CompleteBipartite n` is $1$. -/
@[simp, grind =]
theorem dist_of_side_ne {n : ℕ} {u v : CompleteBipartite n} (h : u.side ≠ v.side) :
    dist u v = 1 := by
  have huv : u ≠ v := fun heq ↦ h (congr_arg side heq)
  simp [dist_eq, huv, h]

/-- Distance between distinct vertices in the same part of `Metric.CompleteBipartite n` is $2$. -/
@[simp, grind =]
theorem dist_of_side_eq_of_ne {n : ℕ} {u v : CompleteBipartite n} (hs : u.side = v.side)
    (hne : u ≠ v) : dist u v = 2 := by
  simp [dist_eq, hne, hs]

end CompleteBipartite

/-- Complete bipartite obstruction: for $n \ge 2$ and $p \in \mathbb{R}$, if
$n < (n - 1) \cdot 2^p$, then `Metric.CompleteBipartite n` fails to have $p$-negative type. -/
theorem not_isPNegativeType_completeBipartite {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (h : (n : ℝ) < ((n : ℝ) - 1) * (2 : ℝ) ^ p) :
    ¬ IsPNegativeType p (CompleteBipartite n) := by
  rw [isPNegativeType_fintype_iff]
  push Not
  let ξ : EuclideanSpace ℝ (CompleteBipartite n) :=
    WithLp.toLp 2 fun u ↦ if u.side then (1 : ℝ) else -1
  have hsum_part : ∀ (f : CompleteBipartite n → ℝ),
      (∑ u : CompleteBipartite n, f u) =
      (∑ i : Fin n, f ⟨true, i⟩) + ∑ i : Fin n, f ⟨false, i⟩ := fun f ↦ by
    rw [← (CompleteBipartite.equivProd n).symm.sum_comp f, Fintype.sum_prod_type,
      Fintype.sum_bool]
    rfl
  have hξ_mem : ξ ∈ EuclideanSpace.zeroSumSubmodule (CompleteBipartite n) := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff, hsum_part]
    simp [ξ]
  refine ⟨ξ, hξ_mem, ?_⟩
  have hquad : ⟪pDistLin p (CompleteBipartite n) ξ, ξ⟫_ℝ =
      2 * (n : ℝ) * (((n : ℝ) - 1) * (2 : ℝ) ^ p - (n : ℝ)) := by
    rw [inner_pDistLin_self, hsum_part]
    have hinner_same : ∀ (b : Bool) (i : Fin n),
        (∑ j : Fin n, distPow p (⟨b, i⟩ : CompleteBipartite n) ⟨b, j⟩ *
          ξ.ofLp ⟨b, i⟩ * ξ.ofLp ⟨b, j⟩) = ((n : ℝ) - 1) * (2 : ℝ) ^ p := fun b i ↦ by
      have hterm : ∀ j : Fin n,
          distPow p (⟨b, i⟩ : CompleteBipartite n) ⟨b, j⟩ * ξ.ofLp ⟨b, i⟩ * ξ.ofLp ⟨b, j⟩ =
          if j = i then 0 else (2 : ℝ) ^ p := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · have hne : (⟨b, i⟩ : CompleteBipartite n) ≠ ⟨b, j⟩ := fun heq ↦
            hji (congr_arg CompleteBipartite.idx heq).symm
          have hd : dist (⟨b, i⟩ : CompleteBipartite n) ⟨b, j⟩ = 2 :=
            CompleteBipartite.dist_of_side_eq_of_ne rfl hne
          rw [distPow_of_ne p hne, hd]
          cases b <;> simp [ξ, hji]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun j : Fin n ↦ ¬ j = i).card = n - 1 := by
        have h1 : (Finset.univ.filter fun j : Fin n ↦ ¬ j = i) = Finset.univ.erase i := by
          ext j; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hinner_opp : ∀ (b : Bool) (i : Fin n),
        (∑ j : Fin n, distPow p (⟨b, i⟩ : CompleteBipartite n) ⟨!b, j⟩ *
          ξ.ofLp ⟨b, i⟩ * ξ.ofLp ⟨!b, j⟩) = -(n : ℝ) := fun b i ↦ by
      have hterm : ∀ j : Fin n,
          distPow p (⟨b, i⟩ : CompleteBipartite n) ⟨!b, j⟩ * ξ.ofLp ⟨b, i⟩ * ξ.ofLp ⟨!b, j⟩ =
          -1 := fun j ↦ by
        have hside : (⟨b, i⟩ : CompleteBipartite n).side ≠
            (⟨!b, j⟩ : CompleteBipartite n).side := by
          cases b <;> simp
        have hne : (⟨b, i⟩ : CompleteBipartite n) ≠ ⟨!b, j⟩ := fun heq ↦
          hside (congr_arg CompleteBipartite.side heq)
        have hd : dist (⟨b, i⟩ : CompleteBipartite n) ⟨!b, j⟩ = 1 :=
          CompleteBipartite.dist_of_side_ne hside
        rw [distPow_of_ne p hne, hd, Real.one_rpow]
        cases b <;> simp [ξ]
      simp [hterm]
    have htrue : ∀ i : Fin n,
        (∑ v : CompleteBipartite n, distPow p (⟨true, i⟩ : CompleteBipartite n) v *
          ξ.ofLp ⟨true, i⟩ * ξ.ofLp v) = ((n : ℝ) - 1) * (2 : ℝ) ^ p - (n : ℝ) := fun i ↦ by
      rw [hsum_part, hinner_same true i]
      have hopp := hinner_opp true i
      simp only [Bool.not_true] at hopp
      rw [hopp]
      ring
    have hfalse : ∀ i : Fin n,
        (∑ v : CompleteBipartite n, distPow p (⟨false, i⟩ : CompleteBipartite n) v *
          ξ.ofLp ⟨false, i⟩ * ξ.ofLp v) = ((n : ℝ) - 1) * (2 : ℝ) ^ p - (n : ℝ) := fun i ↦ by
      rw [hsum_part, hinner_same false i]
      have hopp := hinner_opp false i
      simp only [Bool.not_false] at hopp
      rw [hopp]
      ring
    simp_rw [htrue, hfalse, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hquad]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- Upper bound on the supremal negative type of $K_{n,n}$: for $n \ge 2$,
$\wp(K_{n,n}) \le \log_2\bigl(\frac{n}{n - 1}\bigr)$. -/
theorem supremalPNegativeType_completeBipartite_le {n : ℕ} (hn : 2 ≤ n) :
    supremalPNegativeType (CompleteBipartite n) ≤
      ENNReal.ofReal (Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1))) := by
  rw [supremalPNegativeType_def]
  refine sSup_le ?_
  rintro _ ⟨p, ⟨_, hnt⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hle : ((n : ℝ) - 1) * (2 : ℝ) ^ p ≤ (n : ℝ) := by
    by_contra hlt
    exact not_isPNegativeType_completeBipartite hn (not_le.mp hlt) hnt
  have h2p_le : (2 : ℝ) ^ p ≤ (n : ℝ) / ((n : ℝ) - 1) := (le_div_iff₀' hn1_pos).mpr hle
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 ((2 : ℝ) ^ p) ≤ Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1)) :=
    Real.logb_le_logb_of_le h2_gt (Real.rpow_pos_of_pos (by norm_num) p) h2p_le
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

end CompleteBipartite

/-! ### Isometric Embedding of Finite Metric Spaces into $C([0, 1], \mathbb{R})$ -/

section ContinuousMapIcc

private noncomputable def piecewiseLinear {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  let k : ℕ := min (m - 1) (Nat.floor ((m : ℝ) * t))
  let s : ℝ := (m : ℝ) * t - (k : ℝ)
  (1 - s) * u ⟨k, by omega⟩ + s * u ⟨k + 1, by omega⟩

private lemma piecewiseLinear_eq_on_subinterval {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ℝ)
    (k : ℕ) (hk : k < m) {t : ℝ} (ht_lo : (k : ℝ) / (m : ℝ) ≤ t)
    (ht_hi : t ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)) :
    piecewiseLinear hm u t =
      (1 - ((m : ℝ) * t - (k : ℝ))) * u ⟨k, by omega⟩ +
        ((m : ℝ) * t - (k : ℝ)) * u ⟨k + 1, by omega⟩ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmt_lo : (k : ℝ) ≤ (m : ℝ) * t := by
    have := (div_le_iff₀ hm_pos).mp ht_lo
    linarith
  have hmt_hi : (m : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
    have := (le_div_iff₀ hm_pos).mp ht_hi
    linarith
  have hmt_nonneg : 0 ≤ (m : ℝ) * t := le_trans (Nat.cast_nonneg k) hmt_lo
  rcases eq_or_lt_of_le hmt_hi with hEq | hLt
  · have hfl : Nat.floor ((m : ℝ) * t) = k + 1 := by
      rw [hEq, Nat.floor_natCast]
    by_cases hkm : k = m - 1
    · have hmin : min (m - 1) (Nat.floor ((m : ℝ) * t)) = k := by rw [hfl]; omega
      simp only [piecewiseLinear, hmin]
    · have hmin : min (m - 1) (k + 1) = k + 1 := by omega
      dsimp only [piecewiseLinear]
      simp only [hEq, Nat.floor_natCast, hmin]
      have hsub : ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := sub_self _
      have hsub' : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hsub, hsub']
      ring
  · have hfl : Nat.floor ((m : ℝ) * t) = k :=
      (Nat.floor_eq_iff hmt_nonneg).mpr ⟨hmt_lo, by exact_mod_cast hLt⟩
    have hmin : min (m - 1) (Nat.floor ((m : ℝ) * t)) = k := by rw [hfl]; omega
    simp only [piecewiseLinear, hmin]

private lemma continuousOn_piecewiseLinear {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ℝ) :
    ContinuousOn (piecewiseLinear hm u) (Set.Icc (0 : ℝ) 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_cont : ∀ k : Fin m,
      ContinuousOn (piecewiseLinear hm u)
        (Set.Icc ((k.val : ℝ) / (m : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (m : ℝ))) := fun k ↦ by
    have haff : ContinuousOn
        (fun t : ℝ ↦ (1 - ((m : ℝ) * t - (k.val : ℝ))) * u ⟨k.val, by omega⟩ +
          ((m : ℝ) * t - (k.val : ℝ)) * u ⟨k.val + 1, by omega⟩)
        (Set.Icc ((k.val : ℝ) / (m : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      fun_prop
    exact haff.congr fun t ht ↦ piecewiseLinear_eq_on_subinterval hm u k.val k.isLt ht.1 ht.2
  have hunion : ∀ j : ℕ, j ≤ m →
      ContinuousOn (piecewiseLinear hm u) (Set.Icc (0 : ℝ) ((j : ℝ) / (m : ℝ))) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_div, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ j ih =>
      intro hj
      have hj_lt : j < m := by omega
      have h1 : ContinuousOn (piecewiseLinear hm u) (Set.Icc (0 : ℝ) ((j : ℝ) / (m : ℝ))) :=
        ih (by omega)
      have h2 : ContinuousOn (piecewiseLinear hm u)
          (Set.Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))) :=
        hsub_cont ⟨j, hj_lt⟩
      have hle1 : (0 : ℝ) ≤ (j : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg j) hm_pos.le
      have hle2 : (j : ℝ) / (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
      have hcov : Set.Icc (0 : ℝ) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
          Set.Icc (0 : ℝ) ((j : ℝ) / (m : ℝ)) ∪
            Set.Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        (Set.Icc_union_Icc_eq_Icc hle1 hle2).symm
      rw [hcov]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  simpa only [div_self hm_pos.ne'] using hunion m le_rfl

private lemma piecewiseLinear_node {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    piecewiseLinear hm u ((i.val : ℝ) / (m : ℝ)) = u i := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hi : i.val < m
  · have h := piecewiseLinear_eq_on_subinterval hm u i.val hi le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hm_pos.le)
    rw [h, mul_div_cancel₀ _ hm_pos.ne', sub_self]
    simp
  · have hi_eq : i.val = m := by omega
    have hlo : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (i.val : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : m - 1 ≤ i.val)) hm_pos.le
    have hhi : (i.val : ℝ) / (m : ℝ) ≤ (((m - 1 + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [show m - 1 + 1 = m by omega, hi_eq]
    have h := piecewiseLinear_eq_on_subinterval hm u (m - 1) (by omega) hlo hhi
    rw [h, hi_eq, mul_div_cancel₀ _ hm_pos.ne']
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]; ring
    rw [hsub]
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    ring

private lemma piecewiseLinear_sub {m : ℕ} (hm : 1 ≤ m) (u v : Fin (m + 1) → ℝ) (t : ℝ) :
    piecewiseLinear hm u t - piecewiseLinear hm v t =
      piecewiseLinear hm (fun i ↦ u i - v i) t := by
  simp only [piecewiseLinear]
  ring

private lemma abs_piecewiseLinear_le {m : ℕ} (hm : 1 ≤ m) (w : Fin (m + 1) → ℝ) {C : ℝ}
    (hC : ∀ i : Fin (m + 1), |w i| ≤ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |piecewiseLinear hm w t| ≤ C := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmt_lo : 0 ≤ (m : ℝ) * t := mul_nonneg hm_pos.le ht.1
  have hmt_hi : (m : ℝ) * t ≤ (m : ℝ) := by nlinarith [ht.2]
  let k : ℕ := min (m - 1) (Nat.floor ((m : ℝ) * t))
  have hk_lt : k < m := by omega
  have hlo : (k : ℝ) / (m : ℝ) ≤ t := by
    rw [div_le_iff₀ hm_pos]
    have h1 : (k : ℝ) ≤ (Nat.floor ((m : ℝ) * t) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    have h2 : (Nat.floor ((m : ℝ) * t) : ℝ) ≤ (m : ℝ) * t := Nat.floor_le hmt_lo
    linarith
  have hhi : t ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    by_cases hfl : Nat.floor ((m : ℝ) * t) ≤ m - 1
    · have hk_eq : k = Nat.floor ((m : ℝ) * t) := Nat.min_eq_right hfl
      rw [hk_eq]
      have := (Nat.lt_floor_add_one ((m : ℝ) * t)).le
      push_cast; linarith
    · have hk_eq : k = m - 1 := Nat.min_eq_left (by omega)
      rw [hk_eq, show m - 1 + 1 = m by omega]
      linarith
  rw [piecewiseLinear_eq_on_subinterval hm w k hk_lt hlo hhi]
  set s : ℝ := (m : ℝ) * t - (k : ℝ)
  have hs0 : 0 ≤ s := by
    have := (div_le_iff₀ hm_pos).mp hlo
    linarith
  have hs1 : s ≤ 1 := by
    have := (le_div_iff₀ hm_pos).mp hhi
    push_cast at this
    linarith
  calc
    |(1 - s) * w ⟨k, by omega⟩ + s * w ⟨k + 1, by omega⟩|
        ≤ |(1 - s) * w ⟨k, by omega⟩| + |s * w ⟨k + 1, by omega⟩| := abs_add_le _ _
    _ = (1 - s) * |w ⟨k, by omega⟩| + s * |w ⟨k + 1, by omega⟩| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
    _ ≤ (1 - s) * C + s * C := by
          gcongr
          · exact hC ⟨k, by omega⟩
          · exact hC ⟨k + 1, by omega⟩
    _ = C := by ring

/-- Every finite metric space $Y$ admits an isometric embedding into $C([0, 1], \mathbb{R})$
equipped with the supremum norm. -/
theorem exists_isometry_continuousMap_Icc (Y : Type*) [MetricSpace Y] [Finite Y] :
    ∃ f : Y → C(Set.Icc (0 : ℝ) 1, ℝ), Isometry f := by
  let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hcard : Fintype.card Y ≤ 1
  · have _ : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp hcard
    refine ⟨fun _ ↦ 0, Isometry.of_dist_eq fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self, dist_self]
  · have hN : 2 ≤ Fintype.card Y := by omega
    let m : ℕ := Fintype.card Y - 1
    have hm : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let e : Fin (m + 1) ≃ Y :=
      (Fintype.equivFinOfCardEq (show Fintype.card Y = m + 1 by omega)).symm
    let Φ : Y → C(Set.Icc (0 : ℝ) 1, ℝ) := fun y ↦
      ⟨fun t ↦ piecewiseLinear hm (fun i ↦ dist y (e i)) t.val,
        (continuousOn_piecewiseLinear hm (fun i ↦ dist y (e i))).comp_continuous
          continuous_subtypeVal fun t ↦ t.property⟩
    refine ⟨Φ, Isometry.of_dist_eq fun y₁ y₂ ↦ ?_⟩
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.dist_le dist_nonneg]
      intro t
      rw [Real.dist_eq]
      change |piecewiseLinear hm (fun i ↦ dist y₁ (e i)) t.val -
          piecewiseLinear hm (fun i ↦ dist y₂ (e i)) t.val| ≤ dist y₁ y₂
      rw [piecewiseLinear_sub]
      exact abs_piecewiseLinear_le hm _ (fun i ↦ abs_dist_sub_le y₁ y₂ (e i)) t.property
    · let i₂ : Fin (m + 1) := e.symm y₂
      have ht_mem : (i₂.val : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, ?_⟩
        rw [div_le_one hm_pos]
        exact_mod_cast Nat.le_of_lt_succ i₂.isLt
      let t₂ : Set.Icc (0 : ℝ) 1 := ⟨(i₂.val : ℝ) / (m : ℝ), ht_mem⟩
      have hle := ContinuousMap.dist_apply_le_dist (f := Φ y₁) (g := Φ y₂) t₂
      have hval1 : Φ y₁ t₂ = dist y₁ y₂ := by
        change piecewiseLinear hm (fun i ↦ dist y₁ (e i)) ((i₂.val : ℝ) / (m : ℝ)) = dist y₁ y₂
        rw [piecewiseLinear_node hm, e.apply_symm_apply]
      have hval2 : Φ y₂ t₂ = 0 := by
        change piecewiseLinear hm (fun i ↦ dist y₂ (e i)) ((i₂.val : ℝ) / (m : ℝ)) = 0
        rw [piecewiseLinear_node hm, e.apply_symm_apply, dist_self]
      rw [hval1, hval2, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hle
      exact hle

/-- The Banach space $C([0, 1], \mathbb{R})$ has supremal $p$-negative type $\wp = 0$. -/
theorem supremalPNegativeType_continuousMap_Icc :
    supremalPNegativeType C(Set.Icc (0 : ℝ) 1, ℝ) = 0 := by
  refine le_antisymm ?_ zero_le
  have hle_all : ∀ n : ℕ, 2 ≤ n →
      supremalPNegativeType C(Set.Icc (0 : ℝ) 1, ℝ) ≤
        ENNReal.ofReal (Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1))) := fun n hn ↦ by
    obtain ⟨f, hf⟩ := exists_isometry_continuousMap_Icc (CompleteBipartite n)
    exact hf.supremalPNegativeType_le.trans (supremalPNegativeType_completeBipartite_le hn)
  have htend_real : Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hrewrite : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
        refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
        have hne : (n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
          linarith
        field_simp [hne]
        ring
      have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub
      have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hsum
      exact hsum.congr' (hrewrite.mono fun _ h ↦ h.symm)
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) 1 := by
      simp_rw [← Real.log_div_log]
      exact (Real.continuousAt_log one_ne_zero).div_const _
    have hcomp := hcont.tendsto.comp hdiv
    rw [Real.logb_one] at hcomp
    exact hcomp
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1))))
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨2, hle_all⟩)

end ContinuousMapIcc

/-! ### Collinear Three-Point Upper Bound ($\{0, 1, 2\} \subset \mathbb{R}$ and $\mathbb{R}$) -/

section Collinear

/-- For every $p > 2$, the three-point collinear subset $\{0, 1, 2\} \subset \mathbb{R}$ does not
have $p$-negative type. -/
theorem not_isPNegativeType_of_gt_two_collinear {p : ℝ} (hp : 2 < p) :
    ¬ IsPNegativeType p ({0, 1, 2} : Set ℝ) := by
  intro hnt
  have hp_pos : 0 < p := by linarith
  let x₀ : ({0, 1, 2} : Set ℝ) := ⟨0, by simp⟩
  let x₁ : ({0, 1, 2} : Set ℝ) := ⟨1, by simp⟩
  let x₂ : ({0, 1, 2} : Set ℝ) := ⟨2, by simp⟩
  have hcnd := (isPNegativeType_iff_isConditionallyNegDef.mp hnt).sum_nonpos
    (ι := Fin 3) ![x₀, x₁, x₂] (c := ![(1 : ℝ), -2, 1]) (by simp [Fin.sum_univ_three]; ring)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcnd
  have hd01 : dist x₀ x₁ = 1 := by simp [x₀, x₁, Subtype.dist_eq, Real.dist_eq]
  have hd12 : dist x₁ x₂ = 1 := by simp [x₁, x₂, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hd02 : dist x₀ x₂ = 2 := by simp [x₀, x₂, Subtype.dist_eq, Real.dist_eq]
  simp only [distPow_of_pos hp_pos, dist_self, Real.zero_rpow hp_pos.ne',
    dist_comm x₁ x₀, dist_comm x₂ x₀, dist_comm x₂ x₁, hd01, hd12, hd02, Real.one_rpow] at hcnd
  have h2p_gt : (4 : ℝ) < (2 : ℝ) ^ p := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [← h4]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  linarith

/-- The collinear three-point subset $\{0, 1, 2\} \subset \mathbb{R}$ satisfies
$\wp(\{0, 1, 2\}) \le 2$. -/
theorem supremalPNegativeType_le_two_of_collinear :
    supremalPNegativeType ({0, 1, 2} : Set ℝ) ≤ 2 := by
  rw [supremalPNegativeType_def]
  refine sSup_le ?_
  rintro _ ⟨p, ⟨_, hnt⟩, rfl⟩
  have hle : p ≤ 2 := by
    by_contra hgt
    exact not_isPNegativeType_of_gt_two_collinear (not_le.mp hgt) hnt
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hle

/-- The real line $\mathbb{R}$ satisfies $\wp(\mathbb{R}) \le 2$. -/
theorem supremalPNegativeType_real_le_two : supremalPNegativeType ℝ ≤ 2 :=
  (isometry_subtypeVal (s := ({0, 1, 2} : Set ℝ))).supremalPNegativeType_le.trans
    supremalPNegativeType_le_two_of_collinear

end Collinear

end Metric
