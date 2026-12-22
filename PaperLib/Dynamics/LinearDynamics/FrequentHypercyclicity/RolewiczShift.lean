module

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Criterion
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rolewicz Shifts on $C_0(\mathbb{N}, \mathbb{K})$ and Contraction Obstructions

This module defines the unweighted backward shift `Dynamics.c0BackwardShift` on
$C_0(\mathbb{N}, \mathbb{K})$, establishes separability `Dynamics.separableSpace_c0_nat`, proves
that the Rolewicz shift $c \cdot B$ satisfies the Frequent Hypercyclicity Criterion (and is hence
frequently hypercyclic, topologically mixing, Devaney chaotic, and hypercyclic) whenever
$1 < \|c\|$ over a complete separable normed field, establishes contraction obstructions against
the Frequent Hypercyclicity Criterion and frequent hypercyclicity, and constructs a joint
`[Nontrivial]` Banach-space witness `Dynamics.exists_nontrivial_rolewicz_and_contraction_c0`.

## Main declarations

- `Dynamics.c0BackwardShift`, `Dynamics.c0BackwardShift_apply`, `Dynamics.c0BackwardShift_def`,
  `Dynamics.norm_c0BackwardShift_le`.
- `Dynamics.separableSpace_c0_nat`.
- `Dynamics.satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift`,
  `Dynamics.isTopologicallyMixing_smul_c0BackwardShift`,
  `Dynamics.dense_periodicPts_smul_c0BackwardShift`,
  `Dynamics.isDevaneyChaotic_smul_c0BackwardShift`,
  `Dynamics.isFrequentlyHypercyclic_smul_c0BackwardShift`,
  `Dynamics.isHypercyclic_smul_c0BackwardShift`.
- `Dynamics.not_satisfiesFrequentHypercyclicityCriterion_of_norm_apply_le`,
  `Dynamics.not_satisfiesFrequentHypercyclicityCriterion_of_opNorm_le_one`,
  `Dynamics.not_isFrequentlyHypercyclic_of_opNorm_le_one`.
- `Dynamics.exists_nontrivial_rolewicz_and_contraction_c0`.

## References

* Antoni López-Martínez, *Frequently hypercyclic composition operators on the little Lipschitz
  space of a rooted tree*, arXiv:2505.02397 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ZeroAtInfty

namespace Dynamics

section RolewiczAndContractions

/-- The continuous $\mathbb{K}$-linear unweighted backward shift on $C_0(\mathbb{N}, \mathbb{K})$
sending $(f_n)_{n \in \mathbb{N}}$ to $(f_{n+1})_{n \in \mathbb{N}}$. -/
noncomputable def c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] :
    C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1))
        (f.tendsto_cofinite.comp (add_left_injective 1).tendsto_cofinite)
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp }
    1
    fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1)

/-- Coordinate evaluation of `Dynamics.c0BackwardShift`. -/
@[simp, grind =]
lemma c0BackwardShift_apply {𝕜 : Type*} [NormedField 𝕜] (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    c0BackwardShift f n = f (n + 1) := by
  change (ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f (k + 1)) _) n = f (n + 1)
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Definitional equality for the underlying function of `Dynamics.c0BackwardShift`. -/
lemma c0BackwardShift_def {𝕜 : Type*} [NormedField 𝕜] (f : C₀(ℕ, 𝕜)) :
    ⇑(c0BackwardShift f) = fun n : ℕ ↦ f (n + 1) := by
  ext n
  exact c0BackwardShift_apply f n

/-- The operator norm of `Dynamics.c0BackwardShift` on $C_0(\mathbb{N}, \mathbb{K})$ is at most
$1$. -/
theorem norm_c0BackwardShift_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ‖(c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
    rw [c0BackwardShift_apply]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1)

private lemma smul_c0BackwardShift_pow_apply {𝕜 : Type*} [NormedField 𝕜] (c : 𝕜) (m : ℕ)
    (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    ((c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) ^ m) f n = c ^ m * f (n + m) := by
  induction m generalizing f n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, FunLike.coe_smul,
      Pi.smul_apply, c0BackwardShift_apply, smul_eq_mul, ih f (n + 1), pow_succ',
      Nat.add_right_comm n 1 m, Nat.add_assoc n m 1, mul_assoc]

/-- If $\mathbb{K}$ is a separable seminormed additive commutative group, then the space
$C_0(\mathbb{N}, \mathbb{K})$ of null sequences is separable. -/
theorem separableSpace_c0_nat (𝕜 : Type*) [SeminormedAddCommGroup 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] :
    TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := by
  set S : Set C₀(ℕ, 𝕜) := ⋃ j : ℕ, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ j)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun j ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ j).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, f j,
          ZeroAtInftyContinuousMap.singleCLM_apply j (f j)⟩))

/-- **Rolewicz operator Frequent Hypercyclicity Criterion**: over a complete normed field
$\mathbb{K}$, for every scalar $c \in \mathbb{K}$ with $1 < \|c\|$, the Rolewicz operator
$c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ satisfies the Frequent Hypercyclicity Criterion. -/
theorem satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {c : 𝕜} (hc : 1 < ‖c‖) :
    SatisfiesFrequentHypercyclicityCriterion
      (c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) := by
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  let X₀ : Set C₀(ℕ, 𝕜) := {f : C₀(ℕ, 𝕜) | (Function.support f).Finite}
  let R : C₀(ℕ, 𝕜) → C₀(ℕ, 𝕜) := fun f ↦ c⁻¹ • ZeroAtInftyContinuousMap.cons 0 f
  have hmaps : Set.MapsTo R X₀ X₀ := fun f hf ↦ by
    refine (hf.image (· + 1)).subset fun n hn ↦ ?_
    rcases n with _ | n
    · exfalso; apply hn; simp [R]
    · refine ⟨n, ?_, rfl⟩
      intro hfn
      apply hn
      simp [R, hfn]
  have hnorm_R : ∀ (m : ℕ) (f : C₀(ℕ, 𝕜)), ‖R^[m] f‖ = (‖c‖⁻¹) ^ m * ‖f‖ := fun m ↦ by
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Function.iterate_succ_apply', norm_smul, norm_inv, ZeroAtInftyContinuousMap.norm_cons,
        norm_zero, max_eq_right (norm_nonneg _), ih f, pow_succ', mul_assoc]
  refine satisfiesFrequentHypercyclicityCriterion_of_mapsTo hmaps
    ZeroAtInftyContinuousMap.dense_setOf_finite_support ?_ ?_ ?_
  · intro f hf
    classical
    let N : ℕ := hf.toFinset.sup id + 1
    refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_
    have hm_ge : N ≤ m := by
      by_contra hlt
      exact hm (Finset.mem_range.mpr (by omega))
    ext n
    rw [smul_c0BackwardShift_pow_apply, FunLike.coe_zero, Pi.zero_apply]
    have hfn0 : f (n + m) = 0 := by
      by_contra hne
      have hle : n + m ≤ hf.toFinset.sup id :=
        Finset.le_sup (f := id) (hf.mem_toFinset.mpr hne)
      dsimp only [N] at hm_ge; omega
    simp [hfn0]
  · intro f _
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hc)).mul_right ‖f‖)
      fun m ↦ (hnorm_R m f).le
  · intro f _
    ext n
    simp only [R, smul_apply, c0BackwardShift_apply, ZeroAtInftyContinuousMap.cons_apply_succ,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

/-- For every scalar $c \in \mathbb{K}$ with $1 < \|c\|$ over a complete normed field $\mathbb{K}$,
the Rolewicz operator $c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ is topologically mixing. -/
theorem isTopologicallyMixing_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c : 𝕜} (hc : 1 < ‖c‖) :
    IsTopologicallyMixing ⇑(c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) :=
  (satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift hc).isTopologicallyMixing

/-- For every scalar $c \in \mathbb{K}$ with $1 < \|c\|$ over a complete normed field $\mathbb{K}$,
the Rolewicz operator $c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ has a dense set of periodic
points. -/
theorem dense_periodicPts_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c : 𝕜} (hc : 1 < ‖c‖) :
    Dense (Function.periodicPts ⇑(c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)))) :=
  (satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift hc).dense_periodicPts

/-- For every scalar $c \in \mathbb{K}$ with $1 < \|c\|$ over a complete normed field $\mathbb{K}$,
the Rolewicz operator $c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ is Devaney chaotic. -/
theorem isDevaneyChaotic_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c : 𝕜} (hc : 1 < ‖c‖) :
    IsDevaneyChaotic ⇑(c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) :=
  (satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift hc).isDevaneyChaotic

/-- Over a complete separable normed field $\mathbb{K}$, for every $c \in \mathbb{K}$ with
$1 < \|c\|$, the Rolewicz operator $c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ is frequently
hypercyclic. -/
theorem isFrequentlyHypercyclic_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] {c : 𝕜} (hc : 1 < ‖c‖) :
    IsFrequentlyHypercyclic (c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) :=
  have := separableSpace_c0_nat 𝕜
  (satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift hc).isFrequentlyHypercyclic

/-- Over a complete separable normed field $\mathbb{K}$, for every $c \in \mathbb{K}$ with
$1 < \|c\|$, the Rolewicz operator $c \cdot B$ on $C_0(\mathbb{N}, \mathbb{K})$ is hypercyclic. -/
theorem isHypercyclic_smul_c0BackwardShift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] {c : 𝕜} (hc : 1 < ‖c‖) :
    IsHypercyclic (c • (c0BackwardShift : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))) :=
  (isFrequentlyHypercyclic_smul_c0BackwardShift hc).isHypercyclic

private lemma clm_pow_norm_apply_le {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {T : X →L[𝕜] X} (hT : ∀ x : X, ‖T x‖ ≤ ‖x‖) (n : ℕ) (z : X) :
    ‖(T ^ n) z‖ ≤ ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hT _).trans ih

private lemma pow_apply_iterate_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).val = x.val) (n : ℕ) (x : X₀) :
    (T ^ n) (B^[n] x).val = x.val := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_apply_eq_comp, ih (B x), hTB x]

/-- **Pointwise contraction obstruction**: on a nontrivial normed module $X$, no continuous linear
operator $T : X \to_L[\mathbb{K}] X$ satisfying $\|T x\| \le \|x\|$ for all $x \in X$ can satisfy
the Frequent Hypercyclicity Criterion. -/
theorem not_satisfiesFrequentHypercyclicityCriterion_of_norm_apply_le {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [Nontrivial X] {T : X →L[𝕜] X}
    (hT : ∀ x : X, ‖T x‖ ≤ ‖x‖) :
    ¬ SatisfiesFrequentHypercyclicityCriterion T := by
  intro hFHC
  obtain ⟨X₀, B, hD, _, hB_sum, hTB⟩ := (satisfiesFrequentHypercyclicityCriterion_iff T).mp hFHC
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨x₀, hx₀_ball, hx₀_mem⟩ := hD.inter_open_nonempty (Metric.ball y (‖y‖ / 2))
    Metric.isOpen_ball ⟨y, Metric.mem_ball_self (half_pos hy_pos)⟩
  have hx₀_pos : 0 < ‖x₀‖ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx₀_ball
    have htri : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_le_insert' y x₀
    linarith
  let x : X₀ := ⟨x₀, hx₀_mem⟩
  have hconst_le : ∀ n : ℕ, ‖x₀‖ ≤ ‖(B^[n] x).val‖ := fun n ↦ by
    calc ‖x₀‖ = ‖(T ^ n) (B^[n] x).val‖ := congrArg norm (pow_apply_iterate_eq_self hTB n x).symm
      _ ≤ ‖(B^[n] x).val‖ := clm_pow_norm_apply_le hT n (B^[n] x).val
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖(B^[n] x).val‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hB_sum x).tendsto_atTop_zero
  linarith [ge_of_tendsto' htend hconst_le]

/-- **Contraction obstruction for the Frequent Hypercyclicity Criterion**: on a nontrivial normed
space over a nontrivially normed field $\mathbb{K}$, no continuous $\mathbb{K}$-linear contraction
($\|T\| \le 1$) satisfies the Frequent Hypercyclicity Criterion. -/
theorem not_satisfiesFrequentHypercyclicityCriterion_of_opNorm_le_one {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) :
    ¬ SatisfiesFrequentHypercyclicityCriterion T :=
  not_satisfiesFrequentHypercyclicityCriterion_of_norm_apply_le fun x ↦
    (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)

/-- On a nontrivial normed space over a nontrivially normed field $\mathbb{K}$, no continuous
$\mathbb{K}$-linear contraction ($\|T\| \le 1$) is frequently hypercyclic. -/
theorem not_isFrequentlyHypercyclic_of_opNorm_le_one {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) :
    ¬ IsFrequentlyHypercyclic T :=
  fun h ↦ not_isHypercyclic_of_opNorm_le_one hT h.isHypercyclic

/-- Joint `[Nontrivial]` Banach-space witness on $C_0(\mathbb{N}, \mathbb{R})$: the Rolewicz
operator $2 B$ satisfies the Frequent Hypercyclicity Criterion, is frequently hypercyclic,
topologically mixing, and Devaney chaotic, whereas the unweighted shift $B$ satisfies $\|B\| \le 1$
and is neither frequently hypercyclic nor hypercyclic and fails the Frequent Hypercyclicity
Criterion. -/
theorem exists_nontrivial_rolewicz_and_contraction_c0 :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X) (T B : X →L[ℝ] X),
      SatisfiesFrequentHypercyclicityCriterion T ∧
      IsFrequentlyHypercyclic T ∧
      IsTopologicallyMixing (⇑T) ∧
      IsDevaneyChaotic (⇑T) ∧
      ‖B‖ ≤ 1 ∧
      ¬ SatisfiesFrequentHypercyclicityCriterion B ∧
      ¬ IsFrequentlyHypercyclic B ∧
      ¬ IsHypercyclic B := by
  have hnt : Nontrivial C₀(ℕ, ℝ) :=
    ⟨⟨ZeroAtInftyContinuousMap.single 0 (1 : ℝ), 0, fun h ↦ by
      simpa using congrArg (fun f : C₀(ℕ, ℝ) ↦ f 0) h⟩⟩
  have h2 : (1 : ℝ) < ‖(2 : ℝ)‖ := by norm_num
  have hB : ‖(c0BackwardShift : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))‖ ≤ 1 := norm_c0BackwardShift_le ℝ
  exact ⟨C₀(ℕ, ℝ), hnt, inferInstance, inferInstance, inferInstance, separableSpace_c0_nat ℝ,
    (2 : ℝ) • c0BackwardShift, c0BackwardShift,
    satisfiesFrequentHypercyclicityCriterion_smul_c0BackwardShift h2,
    isFrequentlyHypercyclic_smul_c0BackwardShift h2,
    isTopologicallyMixing_smul_c0BackwardShift h2,
    isDevaneyChaotic_smul_c0BackwardShift h2,
    hB,
    not_satisfiesFrequentHypercyclicityCriterion_of_opNorm_le_one hB,
    not_isFrequentlyHypercyclic_of_opNorm_le_one hB,
    not_isHypercyclic_of_opNorm_le_one hB⟩

end RolewiczAndContractions

end Dynamics
