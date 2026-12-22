module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Universal Families, Mittag-Leffler Inverse Limits, and the Gethner--Shapiro Equivalence

Universal families of continuous maps, Mittag-Leffler inverse-limit density for continuous linear
endomorphisms with dense range, and equivalence of the Hypercyclicity and Gethner--Shapiro Criteria
on second-countable complete Hausdorff complex topological vector spaces.

## Main declarations

- `Dynamics.IsUniversalPoint`, `Dynamics.IsUniversalFamily`,
  `Dynamics.IsTopologicallyTransitiveFamily`, `Dynamics.isGδ_universalPoints`,
  `Dynamics.IsTopologicallyTransitiveFamily.residual_universalPoints`,
  `Dynamics.dense_universalPoints_iff_isTopologicallyTransitiveFamily`,
  `Dynamics.IsTopologicallyTransitiveFamily.isUniversalFamily`: Universality Criterion.
- `Dynamics.inverseLimitSubmodule`, `Dynamics.isClosed_inverseLimitSubmodule`,
  `Dynamics.inverseLimitEquiv`, `Dynamics.dense_eval_zero_inverseLimitSubmodule`: backward-orbit
  inverse limit and Mittag-Leffler density.
- `Dynamics.SatisfiesHypercyclicityCriterion`, `Dynamics.SatisfiesGethnerShapiroCriterion`,
  `Dynamics.not_satisfiesHypercyclicityCriterion_of_finiteDimensional`,
  `Dynamics.satisfiesHypercyclicityCriterion_iff_satisfiesGethnerShapiroCriterion`,
  `Dynamics.exists_nontrivial_satisfiesGethnerShapiroCriterion`: Gethner--Shapiro equivalence and
  nontrivial witness on $\mathbb{C}^{\mathbb{N}}$.

## References

* Vincent Béhani, *A study of Bishop operators from the point of view of linear dynamics*,
  arXiv:2207.11419 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Dynamics

section UniversalFamilies

variable {ι X Y : Type*}

/-- A point $x \in X$ is universal for $T : \iota \to X \to Y$ if $\{T_i(x) \mid i \in \iota\}$ is
dense in $Y$. -/
def IsUniversalPoint [TopologicalSpace Y] (T : ι → X → Y) (x : X) : Prop :=
  Dense (range fun i : ι ↦ T i x)

lemma isUniversalPoint_def [TopologicalSpace Y] (T : ι → X → Y) (x : X) :
    IsUniversalPoint T x = Dense (range fun i : ι ↦ T i x) := rfl

@[simp, grind =]
lemma isUniversalPoint_iff [TopologicalSpace Y] {T : ι → X → Y} {x : X} :
    IsUniversalPoint T x ↔ Dense (range fun i : ι ↦ T i x) := Iff.rfl

/-- A family $T : \iota \to X \to Y$ is universal if it admits a universal point in $X$. -/
def IsUniversalFamily [TopologicalSpace Y] (T : ι → X → Y) : Prop := ∃ x : X, IsUniversalPoint T x

lemma isUniversalFamily_def [TopologicalSpace Y] (T : ι → X → Y) :
    IsUniversalFamily T = (∃ x : X, IsUniversalPoint T x) := rfl

@[simp, grind =]
lemma isUniversalFamily_iff [TopologicalSpace Y] {T : ι → X → Y} :
    IsUniversalFamily T ↔ ∃ x : X, IsUniversalPoint T x := Iff.rfl

/-- A family $T : \iota \to X \to Y$ is topologically transitive if for every nonempty open
$U \subseteq X$ and $V \subseteq Y$ there exists $i \in \iota$ with $T_i(U) \cap V$ nonempty. -/
def IsTopologicallyTransitiveFamily [TopologicalSpace X] [TopologicalSpace Y]
    (T : ι → X → Y) : Prop :=
  ∀ U : Set X, ∀ V : Set Y, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ i : ι, (T i '' U ∩ V).Nonempty

lemma isTopologicallyTransitiveFamily_def [TopologicalSpace X] [TopologicalSpace Y]
    (T : ι → X → Y) : IsTopologicallyTransitiveFamily T =
      (∀ U : Set X, ∀ V : Set Y, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ i : ι, (T i '' U ∩ V).Nonempty) := rfl

@[simp, grind =]
lemma isTopologicallyTransitiveFamily_iff [TopologicalSpace X] [TopologicalSpace Y]
    {T : ι → X → Y} : IsTopologicallyTransitiveFamily T ↔
      ∀ U : Set X, ∀ V : Set Y, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ i : ι, (T i '' U ∩ V).Nonempty := Iff.rfl

lemma isTopologicallyTransitiveFamily_iff_preimage [TopologicalSpace X] [TopologicalSpace Y]
    {T : ι → X → Y} : IsTopologicallyTransitiveFamily T ↔
      ∀ U : Set X, ∀ V : Set Y, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ i : ι, (U ∩ T i ⁻¹' V).Nonempty := by
  simp only [isTopologicallyTransitiveFamily_iff, image_inter_nonempty_iff]

private lemma universalPoints_eq_iInter_countableBasis [TopologicalSpace Y]
    [SecondCountableTopology Y] (T : ι → X → Y) : {x : X | IsUniversalPoint T x} =
      ⋂ b : {V : Set Y | V ∈ TopologicalSpace.countableBasis Y ∧ V.Nonempty},
        ⋃ i : ι, T i ⁻¹' b.val := by
  ext x; rw [mem_ofPred_eq, isUniversalPoint_iff,
    (TopologicalSpace.isBasis_countableBasis Y).dense_iff, mem_iInter]
  exact ⟨fun hx ⟨V, hV, hVne⟩ ↦ by
      obtain ⟨_, hiV, i, rfl⟩ := hx V hV hVne; exact mem_iUnion.mpr ⟨i, hiV⟩,
    fun hx V hV hVne ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hx ⟨V, hV, hVne⟩); exact ⟨T i x, hi, i, rfl⟩⟩

/-- If $Y$ is second-countable and each $T_i : X \to Y$ is continuous, then
`{x : X | IsUniversalPoint T x}` is a $G_\delta$ subset of $X$. -/
theorem isGδ_universalPoints [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    {T : ι → X → Y} (hcont : ∀ i, Continuous (T i)) : IsGδ {x : X | IsUniversalPoint T x} := by
  let B := {V : Set Y | V ∈ TopologicalSpace.countableBasis Y ∧ V.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis Y).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype; rw [universalPoints_eq_iInter_countableBasis T]
  exact IsGδ.iInter_of_isOpen fun b ↦ isOpen_iUnion fun i ↦
    ((TopologicalSpace.isBasis_countableBasis Y).isOpen b.property.1).preimage (hcont i)

/-- If $Y$ is second-countable and $T : \iota \to X \to Y$ is a topologically transitive family of
continuous maps, then `{x : X | IsUniversalPoint T x}` is residual in $X$. -/
theorem IsTopologicallyTransitiveFamily.residual_universalPoints [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {T : ι → X → Y}
    (hcont : ∀ i, Continuous (T i)) (hT : IsTopologicallyTransitiveFamily T) :
    {x : X | IsUniversalPoint T x} ∈ residual X := by
  let B := {V : Set Y | V ∈ TopologicalSpace.countableBasis Y ∧ V.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis Y).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype; rw [universalPoints_eq_iInter_countableBasis T]
  refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open (isOpen_iUnion fun i ↦
    ((TopologicalSpace.isBasis_countableBasis Y).isOpen b.property.1).preimage (hcont i))
    (dense_iff_inter_open.mpr fun U hU hUne ↦ ?_)
  obtain ⟨i, _, ⟨x, hxU, rfl⟩, hxV⟩ := hT U b.val hU hUne
    ((TopologicalSpace.isBasis_countableBasis Y).isOpen b.property.1) b.property.2
  exact ⟨x, hxU, mem_iUnion.mpr ⟨i, hxV⟩⟩

/-- On a Baire space $X$ and second-countable space $Y$, every topologically transitive family of
continuous maps $T : \iota \to X \to Y$ has a dense set of universal points. -/
theorem IsTopologicallyTransitiveFamily.dense_universalPoints [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {T : ι → X → Y}
    (hcont : ∀ i, Continuous (T i)) (hT : IsTopologicallyTransitiveFamily T) :
    Dense {x : X | IsUniversalPoint T x} :=
  dense_of_mem_residual (hT.residual_universalPoints hcont)

/-- Universality Criterion: for continuous maps $T_i : X \to Y$ from a Baire space $X$ into a
second-countable space $Y$, `{x : X | IsUniversalPoint T x}` is dense iff $T$ is topologically
transitive. -/
theorem dense_universalPoints_iff_isTopologicallyTransitiveFamily [TopologicalSpace X]
    [BaireSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] {T : ι → X → Y}
    (hcont : ∀ i, Continuous (T i)) :
    Dense {x : X | IsUniversalPoint T x} ↔ IsTopologicallyTransitiveFamily T := by
  refine ⟨fun hd U V hU hUne hV hVne ↦ ?_, fun hT ↦ hT.dense_universalPoints hcont⟩
  obtain ⟨x, hxU, hx⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨_, hyV, i, rfl⟩ := hx.inter_open_nonempty V hV hVne; exact ⟨i, T i x, ⟨x, hxU, rfl⟩, hyV⟩

/-- On a nonempty Baire space $X$ and second-countable space $Y$, every topologically transitive
family of continuous maps $T : \iota \to X \to Y$ is universal. -/
theorem IsTopologicallyTransitiveFamily.isUniversalFamily [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] [TopologicalSpace Y] [SecondCountableTopology Y] {T : ι → X → Y}
    (hcont : ∀ i, Continuous (T i)) (hT : IsTopologicallyTransitiveFamily T) :
    IsUniversalFamily T := let ⟨x, hx⟩ := (hT.dense_universalPoints hcont).nonempty; ⟨x, hx⟩

end UniversalFamilies

section InverseLimit

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Backward-orbit $\mathbb{K}$-submodule $\{(u_n)_{n \in \mathbb{N}} \in X^{\mathbb{N}} \mid
\forall n \in \mathbb{N},\; T(u_{n+1}) = u_n\}$ of $T : X \to_L[\mathbb{K}] X$. -/
def inverseLimitSubmodule (T : X →L[𝕜] X) : Submodule 𝕜 (ℕ → X) where
  carrier := {u : ℕ → X | ∀ n : ℕ, T (u (n + 1)) = u n}
  zero_mem' := fun _ ↦ map_zero T
  add_mem' := fun ha hb n ↦ by rw [Pi.add_apply, Pi.add_apply, map_add, ha n, hb n]
  smul_mem' := fun c _ hu n ↦ by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hu n]

lemma inverseLimitSubmodule_def (T : X →L[𝕜] X) :
    (inverseLimitSubmodule T : Set (ℕ → X)) = {u : ℕ → X | ∀ n : ℕ, T (u (n + 1)) = u n} := rfl

@[simp, grind =]
lemma mem_inverseLimitSubmodule_iff {T : X →L[𝕜] X} {u : ℕ → X} :
    u ∈ inverseLimitSubmodule T ↔ ∀ n : ℕ, T (u (n + 1)) = u n := Iff.rfl

lemma pow_apply_of_mem_inverseLimitSubmodule {T : X →L[𝕜] X} {u : ℕ → X}
    (hu : u ∈ inverseLimitSubmodule T) (j n : ℕ) : (T ^ j) (u (n + j)) = u n := by
  induction j with
  | zero => simp
  | succ j ih => rw [(Nat.add_assoc n j 1).symm, pow_succ, mul_apply_eq_comp, hu (n + j), ih]

/-- On a Hausdorff topological module $X$, `Dynamics.inverseLimitSubmodule T` is closed in
$X^{\mathbb{N}}$. -/
theorem isClosed_inverseLimitSubmodule [T2Space X] (T : X →L[𝕜] X) :
    IsClosed (inverseLimitSubmodule T : Set (ℕ → X)) := by
  have heq : (inverseLimitSubmodule T : Set (ℕ → X)) =
      ⋂ n : ℕ, {u : ℕ → X | T (u (n + 1)) = u n} := by
    ext u; simp only [SetLike.mem_coe, mem_inverseLimitSubmodule_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]; exact isClosed_iInter fun n ↦
    isClosed_eq (T.continuous.comp (continuous_apply (n + 1))) (continuous_apply n)

/-- Invertible continuous $\mathbb{K}$-linear lift of $T : X \to_L[\mathbb{K}] X$ to
`Dynamics.inverseLimitSubmodule T`, sending $(u_n)_n \mapsto (T u_n)_n$ with inverse
$(u_n)_n \mapsto (u_{n+1})_n$. -/
def inverseLimitEquiv (T : X →L[𝕜] X) :
    inverseLimitSubmodule T ≃L[𝕜] inverseLimitSubmodule T where
  toFun u := ⟨fun n ↦ T (u.val n), fun n ↦ congrArg T (u.property n)⟩
  map_add' u v := Subtype.ext (funext fun n ↦ map_add T (u.val n) (v.val n))
  map_smul' c u := Subtype.ext (funext fun n ↦ map_smul T c (u.val n))
  invFun u := ⟨fun n ↦ u.val (n + 1), fun n ↦ u.property (n + 1)⟩
  left_inv u := Subtype.ext (funext fun n ↦ u.property n)
  right_inv u := Subtype.ext (funext fun n ↦ u.property n)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun n ↦
    T.continuous.comp ((continuous_apply (A := fun _ : ℕ ↦ X) n).comp continuous_subtypeVal)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun n ↦
    (continuous_apply (A := fun _ : ℕ ↦ X) (n + 1)).comp continuous_subtypeVal) _

@[simp] lemma inverseLimitEquiv_apply_coe (T : X →L[𝕜] X) (u : inverseLimitSubmodule T) (n : ℕ) :
    (inverseLimitEquiv T u : ℕ → X) n = T ((u : ℕ → X) n) := rfl

@[simp] lemma inverseLimitEquiv_symm_apply_coe (T : X →L[𝕜] X) (u : inverseLimitSubmodule T)
    (n : ℕ) : ((inverseLimitEquiv T).symm u : ℕ → X) n = (u : ℕ → X) (n + 1) := rfl

@[simp] lemma inverseLimitEquiv_pow_apply_coe (T : X →L[𝕜] X) (m : ℕ)
    (u : inverseLimitSubmodule T) (n : ℕ) :
    (((inverseLimitEquiv T).toContinuousLinearMap ^ m) u : ℕ → X) n = (T ^ m) ((u : ℕ → X) n) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, inverseLimitEquiv_apply_coe,
      ih, pow_succ', mul_apply_eq_comp]

@[simp] lemma inverseLimitEquiv_symm_pow_apply_coe (T : X →L[𝕜] X) (m : ℕ)
    (u : inverseLimitSubmodule T) (n : ℕ) :
    (((inverseLimitEquiv T).symm.toContinuousLinearMap ^ m) u : ℕ → X) n = (u : ℕ → X) (n + m) := by
  induction m generalizing u n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe,
      inverseLimitEquiv_symm_apply_coe, ih, Nat.add_right_comm, Nat.add_assoc]
end InverseLimit

section MittagLeffler
open scoped Pointwise
private lemma sum_Ico_mem_of_add_subset {X : Type*} [AddCommMonoid X] {B : ℕ → Set X}
    (h0 : ∀ k, (0 : X) ∈ B k) (hadd : ∀ k, B (k + 1) + B (k + 1) ⊆ B k) (v : ℕ → X) :
    ∀ d m : ℕ, (∀ k ∈ Finset.Ico m (m + d), v k ∈ B (k + 1)) →
      ∑ k ∈ Finset.Ico m (m + d), v k ∈ B m
  | 0, m, _ => by simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, h0 m]
  | d + 1, m, hv => by
    have hsplit : Finset.Ico m (m + (d + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + d)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hm_not : m ∉ Finset.Ico (m + 1) (m + 1 + d) := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hm_not]
    refine hadd m (add_mem_add (hv m (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)) ?_)
    exact sum_Ico_mem_of_add_subset h0 hadd v d (m + 1) fun k hk ↦
      hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
        by have := (Finset.mem_Ico.mp hk).2; omega⟩)

/-- Mittag-Leffler inverse-limit density theorem: on a complete Hausdorff uniform additive group $X$
with countably generated uniformity, if $T : X \to_L[\mathbb{K}] X$ has dense range, then
`{u 0 | u ∈ inverseLimitSubmodule T}` is dense in $X$. -/
theorem dense_eval_zero_inverseLimitSubmodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
    [(uniformity X).IsCountablyGenerated] [CompleteSpace X] {T : X →L[𝕜] X} (hT : DenseRange T) :
    Dense (range fun u : inverseLimitSubmodule T ↦ u.val 0) := by
  classical
  obtain ⟨B₀, hB₀_basis, hB₀_add⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero X
  refine fun x₀ ↦ mem_closure_iff.mpr fun G hG hx₀G ↦ ?_
  have hU₀ : (x₀ + ·) ⁻¹' G ∈ 𝓝 (0 : X) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hG.mem_nhds hx₀G)
  obtain ⟨W₀, hW₀_nhds, hW₀_closed, hW₀_sub⟩ := exists_mem_nhds_isClosed_subset hU₀
  obtain ⟨N₀, -, hN₀_sub⟩ := hB₀_basis.toHasBasis.mem_iff.mp hW₀_nhds
  let B : ℕ → Set X := fun k ↦ B₀ (N₀ + k)
  have hB_nhds : ∀ k, B k ∈ 𝓝 (0 : X) := fun k ↦ hB₀_basis.mem (N₀ + k)
  let V : ℕ → Set X := fun k ↦ ⋂ j ∈ Finset.Iic k, ⇑(T ^ j) ⁻¹' B (k + 1)
  have hV_nhds : ∀ k, V k ∈ 𝓝 (0 : X) := fun k ↦ (biInter_finset_mem (Finset.Iic k)).mpr fun j _ ↦
    (T ^ j).continuous.continuousAt.preimage_mem_nhds (by simpa using hB_nhds (k + 1))
  have hex_step : ∀ k (w : X), ∃ z' : X, T z' - w ∈ V k := fun k w ↦ by
    have hw : (· - w) ⁻¹' V k ∈ 𝓝 w :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hV_nhds k)
    obtain ⟨O, hO_sub, hO_open, hwO⟩ := mem_nhds_iff.mp hw
    obtain ⟨_, hyO, z', rfl⟩ := hT.inter_open_nonempty O hO_open ⟨w, hwO⟩; exact ⟨z', hO_sub hyO⟩
  let z : ℕ → X := fun k ↦ Nat.recOn k x₀ fun j w ↦ (hex_step j w).choose
  let seq : ℕ → ℕ → X := fun n m ↦ (T ^ (m - n)) (z m)
  have hseq_diff : ∀ n m M, n ≤ m → m ≤ M → seq n M - seq n m ∈ B m := fun n m M hnm hmM ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmM
    rw [(Finset.sum_Ico_sub (seq n) (Nat.le_add_right m d)).symm]
    refine sum_Ico_mem_of_add_subset (fun k ↦ mem_of_mem_nhds (hB_nhds k))
      (fun k ↦ hB₀_add (N₀ + k)) _ d m fun k hk ↦ ?_
    have hsub : k + 1 - n = (k - n) + 1 := Nat.succ_sub (hnm.trans (Finset.mem_Ico.mp hk).1)
    have hterm : seq n (k + 1) - seq n k = (T ^ (k - n)) (T (z (k + 1)) - z k) := by
      simp only [seq, hsub, pow_succ, mul_apply_eq_comp, map_sub]
    rw [hterm]; exact mem_iInter₂.mp (hex_step k (z k)).choose_spec (k - n)
      (Finset.mem_Iic.mpr (Nat.sub_le _ _))
  have hcauchy : ∀ n, CauchySeq (seq n) := fun n ↦ by
    rw [CauchySeq, IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨atTop_neBot, hB₀_basis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ ?_⟩
    obtain ⟨K, -, hK⟩ := hB₀_basis.toHasBasis.mem_iff.mp (inter_mem (hB₀_basis.mem i)
      (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hB₀_basis.mem i)))
    have hBK : B K ⊆ B₀ i ∩ Neg.neg ⁻¹' B₀ i := (hB₀_basis.antitone (Nat.le_add_left K N₀)).trans hK
    refine mem_prod_iff.mpr ⟨Ici (max n K), Ici_mem_atTop (max n K),
      Ici (max n K), Ici_mem_atTop (max n K), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    change seq n p.1 - seq n p.2 ∈ B₀ i
    rcases le_total p.2 p.1 with hle | hle
    · exact (hBK ((hB₀_basis.antitone (Nat.add_le_add_left ((le_max_right n K).trans hp2) N₀))
        (hseq_diff n p.2 p.1 ((le_max_left n K).trans hp2) hle))).1
    · simpa only [mem_preimage, neg_sub] using (hBK ((hB₀_basis.antitone
        (Nat.add_le_add_left ((le_max_right n K).trans hp1) N₀))
          (hseq_diff n p.1 p.2 ((le_max_left n K).trans hp1) hle))).2
  let u_fun : ℕ → X := fun n ↦ (cauchySeq_tendsto_of_complete (hcauchy n)).choose
  have hu_lim : ∀ n, Tendsto (seq n) atTop (𝓝 (u_fun n)) := fun n ↦
    (cauchySeq_tendsto_of_complete (hcauchy n)).choose_spec
  have hu_mem : u_fun ∈ inverseLimitSubmodule T := fun n ↦ tendsto_nhds_unique
    ((T.continuous.tendsto _).comp (hu_lim (n + 1)))
    ((hu_lim n).congr' (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ by
      have hsub : m - n = (m - (n + 1)) + 1 := by omega
      simp only [Function.comp_apply, seq, hsub, pow_succ', mul_apply_eq_comp]⟩))
  have hu0_sub : u_fun 0 - x₀ ∈ W₀ := hW₀_closed.mem_of_tendsto ((hu_lim 0).sub tendsto_const_nhds)
    (Eventually.of_forall fun M ↦ hN₀_sub (by
      have hM := hseq_diff 0 0 M le_rfl (Nat.zero_le M)
      have h0 : seq 0 0 = x₀ := by simp [seq, z]
      have hB0 : B 0 = B₀ N₀ := by simp [B]
      rwa [h0, hB0] at hM))
  exact ⟨u_fun 0, by simpa only [mem_preimage, add_sub_cancel] using hW₀_sub hu0_sub,
    ⟨u_fun, hu_mem⟩, rfl⟩
end MittagLeffler

section HypercyclicityAndGethnerShapiroCriteria
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- $T : X \to_L[\mathbb{K}] X$ satisfies the Hypercyclicity Criterion if there exist dense
$X_0, Y_0 \subseteq X$, strictly increasing $(n_k)_{k \in \mathbb{N}}$, and $S_k : Y_0 \to X$ with
$T^{n_k} x \to 0$ on $X_0$, $S_k y \to 0$ on $Y_0$, and $T^{n_k}(S_k y) \to y$ on $Y_0$. -/
def SatisfiesHypercyclicityCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
    (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
    (∀ y : Y₀, Tendsto (fun k ↦ S k y) atTop (𝓝 0)) ∧
    (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X)))

lemma satisfiesHypercyclicityCriterion_def (T : X →L[𝕜] X) :
    SatisfiesHypercyclicityCriterion T =
      (∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
        (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ S k y) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X)))) := rfl

@[simp, grind =]
lemma satisfiesHypercyclicityCriterion_iff {T : X →L[𝕜] X} :
    SatisfiesHypercyclicityCriterion T ↔
      ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
        (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ S k y) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X))) := Iff.rfl

private lemma isTopologicallyTransitiveFamily_of_hypercyclicityCriterion_data [ContinuousAdd X]
    {T : X →L[𝕜] X} {X₀ Y₀ : Set X} {n : ℕ → ℕ} {S : ℕ → Y₀ → X} (hX₀ : Dense X₀) (hY₀ : Dense Y₀)
    (hT0 : ∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0))
    (hS0 : ∀ y : Y₀, Tendsto (fun k ↦ S k y) atTop (𝓝 0))
    (hTS : ∀ y : Y₀, Tendsto (fun k ↦ (T ^ n k) (S k y)) atTop (𝓝 (y : X))) :
    IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(T ^ n k)) := by
  intro U V hU hUne hV hVne
  obtain ⟨x, hxU, hxD⟩ := hX₀.inter_open_nonempty U hU hUne
  obtain ⟨y, hyV, hyD⟩ := hY₀.inter_open_nonempty V hV hVne
  have hlimU : Tendsto (fun k ↦ x + S k ⟨y, hyD⟩) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hS0 ⟨y, hyD⟩)
  have hlimV : Tendsto (fun k ↦ (T ^ n k) (x + S k ⟨y, hyD⟩)) atTop (𝓝 y) := by
    simpa only [zero_add] using ((hT0 x hxD).add (hTS ⟨y, hyD⟩)).congr
      fun k ↦ (map_add (T ^ n k) x (S k ⟨y, hyD⟩)).symm
  obtain ⟨k, hkU, hkV⟩ :=
    ((hlimU.eventually (hU.mem_nhds hxU)).and (hlimV.eventually (hV.mem_nhds hyV))).exists
  exact ⟨k, (T ^ n k) (x + S k ⟨y, hyD⟩), ⟨x + S k ⟨y, hyD⟩, hkU, rfl⟩, hkV⟩

/-- Every operator satisfying `Dynamics.SatisfiesHypercyclicityCriterion` on a topological module
with continuous addition is topologically transitive. -/
theorem SatisfiesHypercyclicityCriterion.isTopologicallyTransitive [ContinuousAdd X]
    {T : X →L[𝕜] X} (h : SatisfiesHypercyclicityCriterion T) : IsTopologicallyTransitive (⇑T) := by
  classical
  obtain ⟨X₀, Y₀, n, S, hX₀, hY₀, _, hT0, hS0, hTS⟩ := h
  let S' : ℕ → X → X := fun k y ↦ if hy : y ∈ Y₀ then S k ⟨y, hy⟩ else 0
  exact isTopologicallyTransitive_clm_of_dense_tendsto_zero (S := S') hX₀ hY₀ hT0
    (fun y hy ↦ (hS0 ⟨y, hy⟩).congr fun k ↦ by simp only [S', hy, ↓reduceDIte])
    (fun y hy ↦ (hTS ⟨y, hy⟩).congr fun k ↦ by simp only [S', hy, ↓reduceDIte])

/-- Every operator satisfying `Dynamics.SatisfiesHypercyclicityCriterion` on a second-countable
Baire topological module with continuous addition is hypercyclic. -/
theorem SatisfiesHypercyclicityCriterion.isHypercyclic [ContinuousAdd X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (h : SatisfiesHypercyclicityCriterion T) : IsHypercyclic T :=
  h.isTopologicallyTransitive.isHypercyclic

/-- Every operator satisfying `Dynamics.SatisfiesHypercyclicityCriterion` has dense range. -/
theorem SatisfiesHypercyclicityCriterion.denseRange {T : X →L[𝕜] X}
    (h : SatisfiesHypercyclicityCriterion T) : DenseRange T := by
  obtain ⟨_, Y₀, n, S, _, hY₀, hn, _, _, hTS⟩ := h
  have hsub : Y₀ ⊆ closure (range T) := fun y hy ↦ by
    have hlim : Tendsto (fun k : ℕ ↦ (T ^ n (k + 1)) (S (k + 1) ⟨y, hy⟩)) atTop (𝓝 y) :=
      (hTS ⟨y, hy⟩).comp (tendsto_add_atTop_nat 1)
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hpos : 1 ≤ n (k + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hn k.zero_lt_succ))
    exact ⟨(T ^ (n (k + 1) - 1)) (S (k + 1) ⟨y, hy⟩),
      by rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hpos]⟩
  have hcl : closure Y₀ ⊆ closure (closure (range T)) := closure_mono hsub
  rw [hY₀.closure_eq, closure_closure] at hcl
  exact dense_iff_closure_eq.mpr (eq_univ_of_univ_subset hcl)

/-- $T : X \to_L[\mathbb{K}] X$ satisfies the Gethner--Shapiro Criterion if there exist dense
$X_0, Y_0 \subseteq X$, strictly increasing $(n_k)_{k \in \mathbb{N}}$, and $S : Y_0 \to Y_0$ with
$T^{n_k} x \to 0$ on $X_0$, $S^{[n_k]} y \to 0$ in $X$ on $Y_0$, and $T(S y) = y$ on $Y_0$. -/
def SatisfiesGethnerShapiroCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : Y₀ → Y₀), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
    (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
    (∀ y : Y₀, Tendsto (fun k ↦ ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
    (∀ y : Y₀, T (S y) = y)

lemma satisfiesGethnerShapiroCriterion_def (T : X →L[𝕜] X) :
    SatisfiesGethnerShapiroCriterion T =
      (∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : Y₀ → Y₀), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
        (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
        (∀ y : Y₀, T (S y) = y)) := rfl

@[simp, grind =]
lemma satisfiesGethnerShapiroCriterion_iff {T : X →L[𝕜] X} :
    SatisfiesGethnerShapiroCriterion T ↔
      ∃ (X₀ Y₀ : Set X) (n : ℕ → ℕ) (S : Y₀ → Y₀), Dense X₀ ∧ Dense Y₀ ∧ StrictMono n ∧
        (∀ x ∈ X₀, Tendsto (fun k ↦ (T ^ n k) x) atTop (𝓝 0)) ∧
        (∀ y : Y₀, Tendsto (fun k ↦ ((S^[n k] y) : X)) atTop (𝓝 0)) ∧
        (∀ y : Y₀, T (S y) = y) := Iff.rfl

/-- Every operator satisfying `Dynamics.SatisfiesGethnerShapiroCriterion` satisfies
`Dynamics.SatisfiesHypercyclicityCriterion`. -/
theorem SatisfiesGethnerShapiroCriterion.satisfiesHypercyclicityCriterion {T : X →L[𝕜] X}
    (h : SatisfiesGethnerShapiroCriterion T) : SatisfiesHypercyclicityCriterion T := by
  obtain ⟨X₀, Y₀, n, S, hX₀, hY₀, hn, hT0, hS0, hTS⟩ := h
  have hpow : ∀ (m : ℕ) (y : Y₀), (T ^ m) ((S^[m] y) : X) = (y : X) := fun m ↦ by
    induction m with
    | zero => intro y; simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply', pow_succ, mul_apply_eq_comp, hTS, ih]
  exact ⟨X₀, Y₀, n, fun k y ↦ (S^[n k] y : X), hX₀, hY₀, hn, hT0, hS0,
    fun y ↦ tendsto_const_nhds.congr fun k ↦ (hpow (n k) y).symm⟩

/-- Every operator satisfying `Dynamics.SatisfiesGethnerShapiroCriterion` on a second-countable
Baire topological module with continuous addition is hypercyclic. -/
theorem SatisfiesGethnerShapiroCriterion.isHypercyclic [ContinuousAdd X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (h : SatisfiesGethnerShapiroCriterion T) : IsHypercyclic T :=
  h.satisfiesHypercyclicityCriterion.isHypercyclic

end HypercyclicityAndGethnerShapiroCriteria

section GethnerShapiroEquivalence

/-- On a nontrivial finite-dimensional Hausdorff topological vector space over $\mathbb{C}$, no
continuous linear operator satisfies `Dynamics.SatisfiesHypercyclicityCriterion`. -/
theorem not_satisfiesHypercyclicityCriterion_of_finiteDimensional {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    [Nontrivial X] [FiniteDimensional ℂ X] (T : X →L[ℂ] X) :
    ¬ SatisfiesHypercyclicityCriterion T := by
  rintro ⟨X₀, Y₀, n, S, hX₀, hY₀, _, hT0, hS0, hTS⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Module.Dual.transpose T.toLinearMap)
  obtain ⟨φ, hφ⟩ := hc.exists_hasEigenvector
  have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
  have hφT : ∀ (m : ℕ) (z : X), φ ((T ^ m) z) = c ^ m * φ z := fun m ↦ by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have h1 : φ (T z) = c * φ z := by
        simpa only [Module.Dual.transpose_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun hφ.apply_eq_smul z
      rw [pow_succ, mul_apply_eq_comp, ih, h1, ← mul_assoc, pow_succ]
  have hopen : IsOpen (φ ⁻¹' ({0}ᶜ : Set ℂ)) := isOpen_compl_singleton.preimage hφ_cont
  have hne : (φ ⁻¹' ({0}ᶜ : Set ℂ)).Nonempty := by
    by_contra hempty; apply hφ.2; ext z; by_contra hz; exact hempty ⟨z, hz⟩
  obtain ⟨x, hx_ne, hxD⟩ := hX₀.inter_open_nonempty _ hopen hne
  obtain ⟨y, hy_ne, hyD⟩ := hY₀.inter_open_nonempty _ hopen hne
  have hc_lim : Tendsto (fun k ↦ c ^ n k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ c ^ n k * φ x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, hφT] using (hφ_cont.tendsto 0).comp (hT0 x hxD)
    simpa only [zero_mul] using (h1.mul_const (φ x)⁻¹).congr fun k ↦
      mul_inv_cancel_right₀ (hx_ne : φ x ≠ 0) _
  have hS_lim : Tendsto (fun k ↦ φ (S k ⟨y, hyD⟩)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (hφ_cont.tendsto 0).comp (hS0 ⟨y, hyD⟩)
  have hprod0 : Tendsto (fun k ↦ c ^ n k * φ (S k ⟨y, hyD⟩)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc_lim.mul hS_lim
  have hprody : Tendsto (fun k ↦ c ^ n k * φ (S k ⟨y, hyD⟩)) atTop (𝓝 (φ y)) :=
    ((hφ_cont.tendsto y).comp (hTS ⟨y, hyD⟩)).congr fun k ↦ hφT (n k) (S k ⟨y, hyD⟩)
  exact (hy_ne : φ y ≠ 0) (tendsto_nhds_unique hprody hprod0)

private lemma denseRange_eval_inverseLimitSubmodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [T2Space X]
    [(uniformity X).IsCountablyGenerated] [CompleteSpace X] {T : X →L[𝕜] X} (hT : DenseRange T)
    (m : ℕ) : DenseRange (fun u : inverseLimitSubmodule T ↦ u.val m) := by
  refine (dense_eval_zero_inverseLimitSubmodule hT).mono ?_; rintro _ ⟨w, rfl⟩
  refine ⟨((inverseLimitEquiv T).toContinuousLinearMap ^ m) w, ?_⟩
  change (((inverseLimitEquiv T).toContinuousLinearMap ^ m) w : ℕ → X) m = w.val 0
  rw [inverseLimitEquiv_pow_apply_coe]
  simpa only [Nat.zero_add] using pow_apply_of_mem_inverseLimitSubmodule w.property m 0

section InfiniteDimensionalHelpers

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [T2Space X]

private lemma isTopologicallyTransitiveFamily_inverseLimitEquiv_pow
    [(uniformity X).IsCountablyGenerated] [CompleteSpace X] {T : X →L[ℂ] X} {n : ℕ → ℕ}
    (hT_dense : DenseRange T)
    (hT_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(T ^ n k))) :
    IsTopologicallyTransitiveFamily
      (fun k : ℕ ↦ ⇑((inverseLimitEquiv T).toContinuousLinearMap ^ n k)) := by
  let 𝒳 := inverseLimitSubmodule T; let 𝒯 := (inverseLimitEquiv T).toContinuousLinearMap
  intro 𝒰₀ 𝒱₀ h𝒰₀ ⟨x, hx₀⟩ h𝒱₀ ⟨y, hy₀⟩
  obtain ⟨U_pi, hU_pi, rfl⟩ := isOpen_induced_iff.mp h𝒰₀
  obtain ⟨V_pi, hV_pi, rfl⟩ := isOpen_induced_iff.mp h𝒱₀
  obtain ⟨I_U, U_c, hU_c, hU_sub⟩ := isOpen_pi_iff.mp hU_pi x.val hx₀
  obtain ⟨I_V, V_c, hV_c, hV_sub⟩ := isOpen_pi_iff.mp hV_pi y.val hy₀
  classical
  let N : ℕ := (I_U ∪ I_V).sup id
  have hle_U : ∀ i ∈ I_U, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) (Finset.mem_union_left _ hi)
  have hle_V : ∀ i ∈ I_V, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) (Finset.mem_union_right _ hi)
  let U_N' : Set X := ⋂ i ∈ I_U, ⇑(T ^ (N - i)) ⁻¹' U_c i
  let V_N' : Set X := ⋂ i ∈ I_V, ⇑(T ^ (N - i)) ⁻¹' V_c i
  have hUN'_open : IsOpen U_N' := isOpen_biInter_finset fun i hi ↦
    (hU_c i hi).1.preimage (T ^ (N - i)).continuous
  have hVN'_open : IsOpen V_N' := isOpen_biInter_finset fun i hi ↦
    (hV_c i hi).1.preimage (T ^ (N - i)).continuous
  have hUN'_ne : U_N'.Nonempty := ⟨x.val N, mem_biInter fun i hi ↦ by
    have hpow := pow_apply_of_mem_inverseLimitSubmodule x.property (N - i) i
    rw [Nat.add_sub_of_le (hle_U i hi)] at hpow
    simpa only [mem_preimage, hpow] using (hU_c i hi).2⟩
  have hVN'_ne : V_N'.Nonempty := ⟨y.val N, mem_biInter fun i hi ↦ by
    have hpow := pow_apply_of_mem_inverseLimitSubmodule y.property (N - i) i
    rw [Nat.add_sub_of_le (hle_V i hi)] at hpow
    simpa only [mem_preimage, hpow] using (hV_c i hi).2⟩
  obtain ⟨k, hk_ne⟩ := (isTopologicallyTransitiveFamily_iff_preimage.mp hT_trans) U_N' V_N'
    hUN'_open hUN'_ne hVN'_open hVN'_ne
  obtain ⟨_, hw0_mem, w, rfl⟩ :=
    (dense_eval_zero_inverseLimitSubmodule hT_dense).inter_open_nonempty
      (U_N' ∩ ⇑(T ^ n k) ⁻¹' V_N')
      (hUN'_open.inter (hVN'_open.preimage (T ^ n k).continuous)) hk_ne
  let u_fun : ℕ → X := fun j ↦ if j ≤ N then (T ^ (N - j)) (w.val 0) else w.val (j - N)
  have hu_mem : u_fun ∈ inverseLimitSubmodule T := fun j ↦ by
    by_cases hj1 : j + 1 ≤ N
    · have hj : j ≤ N := by omega
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      simp only [u_fun, hj1, hj, ↓reduceIte, hsub, pow_succ', mul_apply_eq_comp]
    · by_cases hj : j ≤ N
      · have hjN : j = N := by omega
        subst hjN; simpa only [u_fun, hj1, le_rfl, ↓reduceIte, Nat.add_sub_cancel_left,
          Nat.sub_self, pow_zero, one_apply_eq_self] using w.property 0
      · have hsub : j + 1 - N = (j - N) + 1 := by omega
        simpa only [u_fun, hj1, hj, ↓reduceIte, hsub] using w.property (j - N)
  let u : 𝒳 := ⟨u_fun, hu_mem⟩
  have huU : u ∈ Subtype.val ⁻¹' U_pi := hU_sub fun i hi ↦ by
    change u_fun i ∈ U_c i
    simpa only [u_fun, hle_U i hi, ↓reduceIte, mem_preimage] using mem_iInter₂.mp hw0_mem.1 i hi
  have huV : (𝒯 ^ n k) u ∈ Subtype.val ⁻¹' V_pi := hV_sub fun i hi ↦ by
    have hcomm : (T ^ n k) ((T ^ (N - i)) (w.val 0)) = (T ^ (N - i)) ((T ^ n k) (w.val 0)) := by
      rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm, pow_add, mul_apply_eq_comp]
    dsimp only [𝒯]; rw [inverseLimitEquiv_pow_apply_coe]; change (T ^ n k) (u_fun i) ∈ V_c i
    simpa only [u_fun, hle_V i hi, ↓reduceIte, hcomm, mem_preimage] using
      mem_iInter₂.mp hw0_mem.2 i hi
  exact ⟨k, (𝒯 ^ n k) u, ⟨u, huU, rfl⟩, huV⟩

private lemma injective_universal_backwardOrbit [ContinuousSMul ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X) {T : X →L[ℂ] X} {n : ℕ → ℕ} {y : inverseLimitSubmodule T}
    (hdense : ∀ m : ℕ, Dense (range fun k : ℕ ↦ (T ^ n k)
        (y.val m))) : Function.Injective y.val := by
  classical
  have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → y.val m₁ ≠ y.val m₂ := fun {m₁ m₂} hm heq ↦ by
    let d : ℕ := m₂ - m₁
    have hfix : (T ^ d) (y.val m₂) = y.val m₂ := by
      have hpow := pow_apply_of_mem_inverseLimitSubmodule y.property d m₁
      rwa [Nat.add_sub_of_le hm.le, heq] at hpow
    have hmul : ∀ q : ℕ, (T ^ (d * q)) (y.val m₂) = y.val m₂ := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, hfix, ih]
    have hmod : ∀ r : ℕ, (T ^ r) (y.val m₂) = (T ^ (r % d)) (y.val m₂) := fun r ↦ by
      conv_lhs => rw [← Nat.mod_add_div r d, pow_add, mul_apply_eq_comp, hmul]
    let F : Finset X := (Finset.range d).image fun j : ℕ ↦ (T ^ j) (y.val m₂)
    let W : Submodule ℂ X := Submodule.span ℂ (F : Set X)
    have hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ F.finite_toSet
    have hsub : range (fun k : ℕ ↦ (T ^ n k) (y.val m₂)) ⊆ (W : Set X) := by
      rintro _ ⟨k, rfl⟩; dsimp only; rw [hmod (n k)]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨n k % d, Finset.mem_range.mpr (Nat.mod_lt _ (Nat.sub_pos_of_lt hm)), rfl⟩))
    have hcl := closure_mono hsub
    rw [(hdense m₂).closure_eq, W.isClosed_of_finiteDimensional.closure_eq] at hcl
    have hW_top : W = ⊤ := Submodule.coe_eq_univ.mp (eq_univ_of_univ_subset hcl)
    rw [hW_top] at hW_fin; exact hinf (Module.Finite.equiv Submodule.topEquiv)
  intro m₁ m₂ heq; rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd heq (hlt h)
  · rfl
  · exact absurd heq.symm (hlt h)

/-- Equivalence of the Hypercyclicity Criterion and the Gethner--Shapiro Criterion on a
second-countable complete Hausdorff complex topological vector space $X$ with countably generated
uniformity. -/
theorem satisfiesHypercyclicityCriterion_iff_satisfiesGethnerShapiroCriterion
    [ContinuousSMul ℂ X] [(uniformity X).IsCountablyGenerated] [CompleteSpace X]
    [SecondCountableTopology X] (T : X →L[ℂ] X) :
    SatisfiesHypercyclicityCriterion T ↔ SatisfiesGethnerShapiroCriterion T := by
  refine ⟨fun h ↦ ?_, SatisfiesGethnerShapiroCriterion.satisfiesHypercyclicityCriterion⟩
  by_cases hsub : Subsingleton X
  · exact ⟨univ, univ, id, id, dense_univ, dense_univ, strictMono_id,
      fun _ _ ↦ tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hfin : FiniteDimensional ℂ X
  · exact absurd h (not_satisfiesHypercyclicityCriterion_of_finiteDimensional T)
  classical
  have hT_dense : DenseRange T := h.denseRange
  obtain ⟨X₀, Y₀, n, S₀, hX₀, hY₀, hn, hT0, hS0, hTS⟩ := h
  let 𝒳 := inverseLimitSubmodule T
  let 𝒯 := (inverseLimitEquiv T).toContinuousLinearMap
  let ℬ := (inverseLimitEquiv T).symm.toContinuousLinearMap
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace 𝒳 :=
    (isClosed_inverseLimitSubmodule T).isCompletelyPseudoMetrizableSpace
  have : BaireSpace 𝒳 := BaireSpace.of_completelyPseudoMetrizable
  have h𝒯_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(𝒯 ^ n k)) :=
    isTopologicallyTransitiveFamily_inverseLimitEquiv_pow hT_dense
      (isTopologicallyTransitiveFamily_of_hypercyclicityCriterion_data hX₀ hY₀ hT0 hS0 hTS)
  have hℬ𝒯_pow : ∀ (m : ℕ) (z : 𝒳), (ℬ ^ m) ((𝒯 ^ m) z) = z := fun m z ↦ by
    ext j; dsimp only [ℬ, 𝒯]
    rw [inverseLimitEquiv_symm_pow_apply_coe, inverseLimitEquiv_pow_apply_coe]
    exact pow_apply_of_mem_inverseLimitSubmodule z.property m j
  have hℬ_trans : IsTopologicallyTransitiveFamily (fun k : ℕ ↦ ⇑(ℬ ^ n k)) :=
    fun U V hU hUne hV hVne ↦ by
      obtain ⟨k, _, ⟨z, hzV, rfl⟩, hzU⟩ := h𝒯_trans V U hV hVne hU hUne
      exact ⟨k, z, ⟨(𝒯 ^ n k) z, hzU, hℬ𝒯_pow (n k) z⟩, hzV⟩
  have : Nonempty 𝒳 := ⟨0⟩
  obtain ⟨y, hy𝒯, hyℬ⟩ := (dense_of_mem_residual (inter_mem
    (h𝒯_trans.residual_universalPoints fun k ↦ (𝒯 ^ n k).continuous)
    (hℬ_trans.residual_universalPoints fun k ↦ (ℬ ^ n k).continuous))).nonempty
  have hproj_cont : ∀ m : ℕ, Continuous (fun u : 𝒳 ↦ u.val m) := fun m ↦
    (continuous_apply (A := fun _ : ℕ ↦ X) m).comp continuous_subtypeVal
  have hproj_dense : ∀ m : ℕ, DenseRange (fun u : 𝒳 ↦ u.val m) :=
    denseRange_eval_inverseLimitSubmodule hT_dense
  have hy𝒯_coord : ∀ m : ℕ, Dense (range fun k : ℕ ↦ (T ^ n k) (y.val m)) := fun m ↦ by
    have hd := (hproj_dense m).dense_image (hproj_cont m) hy𝒯; rw [← range_comp] at hd
    refine hd.mono ?_; rintro _ ⟨k, rfl⟩; refine ⟨k, ?_⟩; dsimp only [Function.comp_apply, 𝒯]
    exact (inverseLimitEquiv_pow_apply_coe T (n k) y m).symm
  have hy_inj : Function.Injective y.val := injective_universal_backwardOrbit hfin hy𝒯_coord
  let Y₀' : Set X := range y.val
  have hY₀'_dense : Dense Y₀' := by
    have hd := (hproj_dense 0).dense_image (hproj_cont 0) hyℬ; rw [← range_comp] at hd
    refine hd.mono ?_; rintro _ ⟨k, rfl⟩; refine ⟨n k, ?_⟩; dsimp only [Function.comp_apply, ℬ]
    rw [inverseLimitEquiv_symm_pow_apply_coe, Nat.zero_add]
  let e : ℕ ≃ Y₀' := Equiv.ofInjective y.val hy_inj; let S : Y₀' → Y₀' := fun z ↦ e (e.symm z + 1)
  have hS_iter : ∀ (r m : ℕ), S^[r] (e m) = e (m + r) := fun r ↦ by
    induction r with
    | zero => intro m; simp
    | succ r ih => intro m; simp [Function.iterate_succ_apply', ih, S, Nat.add_assoc]
  have hTS' : ∀ z : Y₀', T (S z) = z := fun z ↦
    (y.property (e.symm z)).trans (congrArg Subtype.val (e.apply_symm_apply z))
  let a : ℕ → 𝒳 := fun k ↦ (ℬ ^ n k) y
  have ha_ne_zero : ∀ k : ℕ, a k ≠ 0 := fun k hk0 ↦ by
    have hj (i : ℕ) : (y : ℕ → X) (i + n k) = 0 := by
      have hc := congrFun (congrArg Subtype.val hk0) i; dsimp only [a, ℬ] at hc
      rwa [inverseLimitEquiv_symm_pow_apply_coe] at hc
    have := hy_inj ((hj 0).trans (hj 1).symm); omega
  obtain ⟨V_b, hVb_basis, hVb_anti⟩ := (𝓝 (0 : 𝒳)).exists_antitone_basis
  have hex_after : ∀ (k M : ℕ), ∃ j : ℕ, M < j ∧ a j ∈ V_b k := fun k M ↦ by
    let F : Finset 𝒳 := (Finset.range (M + 1)).image a
    have h0_notMem : (0 : 𝒳) ∉ (F : Set 𝒳) := fun h0F ↦ by
      obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h0F); exact ha_ne_zero j hj0
    obtain ⟨O, hO_sub, hO_open, h0O⟩ := mem_nhds_iff.mp (hVb_basis.mem_of_mem trivial)
    obtain ⟨_, ⟨hjO, hjF⟩, j, rfl⟩ := hyℬ.inter_open_nonempty _
      (hO_open.sdiff F.finite_toSet.isClosed) ⟨0, h0O, h0_notMem⟩
    refine ⟨j, ?_, hO_sub hjO⟩; by_contra hle
    exact hjF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (hex_after 0 0).choose fun j m ↦ (hex_after (j + 1) m).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (hex_after (k + 1) (φ k)).choose_spec.1
  have hφ_mem : ∀ k : ℕ, a (φ k) ∈ V_b k := fun k ↦ by
    cases k with
    | zero => exact (hex_after 0 0).choose_spec.2
    | succ k => exact (hex_after (k + 1) (φ k)).choose_spec.2
  have ha_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 0) := hVb_basis.tendsto_right_iff.mpr fun i _ ↦
    eventually_atTop.mpr ⟨i, fun k hk ↦ hVb_anti hk (hφ_mem k)⟩
  refine ⟨X₀, Y₀', n ∘ φ, S, hX₀, hY₀'_dense, hn.comp hφ_mono,
    fun x hx ↦ (hT0 x hx).comp hφ_mono.tendsto_atTop, fun z ↦ ?_, hTS'⟩
  have hcoord : ∀ k : ℕ, ((S^[(n ∘ φ) k] z) : X) = (a (φ k)).val (e.symm z) := fun k ↦ by
    have hz : S^[(n ∘ φ) k] z = e (e.symm z + n (φ k)) := by
      conv_lhs => rw [← e.apply_symm_apply z]
      exact hS_iter (n (φ k)) (e.symm z)
    rw [hz]; dsimp only [a, ℬ]; exact (inverseLimitEquiv_symm_pow_apply_coe T (n (φ k)) y _).symm
  exact (((hproj_cont (e.symm z)).tendsto (0 : 𝒳)).comp ha_lim).congr fun k ↦ (hcoord k).symm
end InfiniteDimensionalHelpers
end GethnerShapiroEquivalence

section ComplexSequenceSpaceWitness
private noncomputable def complexSeqLeftShift : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (j + 1)

private lemma complexSeqLeftShift_pow_apply (k : ℕ) (x : ℕ → ℂ) (j : ℕ) :
    (complexSeqLeftShift ^ k) x j = x (j + k) := by
  induction k generalizing x j with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [complexSeqLeftShift, Nat.add_assoc]

private noncomputable def complexUnivRightShift (y : (univ : Set (ℕ → ℂ))) :
    (univ : Set (ℕ → ℂ)) := ⟨fun j ↦ if j = 0 then 0 else y.val (j - 1), trivial⟩

private lemma complexUnivRightShift_iterate_eq_zero :
    ∀ (k : ℕ) (y : (univ : Set (ℕ → ℂ))) {j : ℕ}, j < k →
      ((complexUnivRightShift^[k] y) : ℕ → ℂ) j = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, y, j, hj => by
    rw [Function.iterate_succ_apply']; by_cases hj0 : j = 0
    · simp [complexUnivRightShift, hj0]
    · simp only [complexUnivRightShift, hj0, ↓reduceIte]
      exact complexUnivRightShift_iterate_eq_zero k y (by omega)

private lemma satisfiesGethnerShapiroCriterion_complexSeqLeftShift :
    SatisfiesGethnerShapiroCriterion complexSeqLeftShift := by
  let X₀ : Set (ℕ → ℂ) := {x | ∃ N : ℕ, ∀ j ≥ N, x j = 0}
  have hX₀ : Dense X₀ := fun u ↦ mem_closure_iff.mpr fun U hU hu ↦ by
    obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU u hu
    let N : ℕ := I.sup id + 1; let w : ℕ → ℂ := fun j ↦ if j < N then u j else 0
    have hwU : w ∈ U := hsub fun j hj ↦ by
      have hlt : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      simpa only [w, hlt, ↓reduceIte] using (hV j hj).2
    exact ⟨w, hwU, N, fun j hj ↦ by simp only [w, not_lt.mpr hj, ↓reduceIte]⟩
  refine ⟨X₀, univ, id, complexUnivRightShift, hX₀, dense_univ, strictMono_id, ?_, ?_, ?_⟩
  · rintro x ⟨N, hxN⟩; refine tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    simp only [id_eq, complexSeqLeftShift_pow_apply, Pi.zero_apply]
    exact (hxN (j + k) (by omega)).symm
  · intro y; exact tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨j + 1, fun k hk ↦ (complexUnivRightShift_iterate_eq_zero k y (by omega)).symm⟩)
  · intro y; ext j; simp [complexSeqLeftShift, complexUnivRightShift]

/-- Joint `[Nontrivial]` infinite-dimensional witness on $\mathbb{C}^{\mathbb{N}}$ realizing
`Dynamics.SatisfiesGethnerShapiroCriterion`. -/
theorem exists_nontrivial_satisfiesGethnerShapiroCriterion :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℂ X)
      (_ : UniformSpace X) (_ : IsUniformAddGroup X) (_ : ContinuousSMul ℂ X)
      (_ : T2Space X) (_ : (uniformity X).IsCountablyGenerated) (_ : CompleteSpace X)
      (_ : SecondCountableTopology X) (_ : ¬ FiniteDimensional ℂ X) (T : X →L[ℂ] X),
      SatisfiesGethnerShapiroCriterion T :=
  ⟨ℕ → ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    by classical intro _; exact Infinite.not_finite (Pi.linearIndependent_single_one ℕ ℂ).finite,
    complexSeqLeftShift, satisfiesGethnerShapiroCriterion_complexSeqLeftShift⟩
end ComplexSequenceSpaceWitness
end Dynamics
