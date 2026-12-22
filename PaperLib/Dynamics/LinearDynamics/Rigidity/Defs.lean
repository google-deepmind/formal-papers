module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Linear Dynamics: Recurrence, Super-Recurrence, and Rigidity Definitions

This module introduces the foundational definitions, equivalence characterizations, hierarchy
theorems, and nontrivial positive and negative witnesses for recurrence, super-recurrence, rigidity,
and uniform rigidity of continuous linear operators $T : X \to_L[\mathbb{K}] X$.

## Main declarations

- `Dynamics.IsRecurrentCLM`, `Dynamics.IsSuperRecurrentVector`, `Dynamics.IsSuperRecurrent`:
  recurrent operators, super-recurrent vectors, and super-recurrent operators.
- `Dynamics.IsRigidCLM`, `Dynamics.IsUniformlyRigidCLM`: rigid and uniformly rigid continuous
  linear operators.
- `Dynamics.IsUniformlyRigidCLM.isRigidCLM`, `Dynamics.IsRigidCLM.isRecurrentCLM`,
  `Dynamics.IsRecurrentCLM.isSuperRecurrent`, `Dynamics.IsHypercyclic.isRecurrentCLM`,
  `Dynamics.isRecurrentCLM_of_dense_recurrentSet`,
  `Dynamics.isSuperRecurrent_of_dense_isSuperRecurrentVector`: hierarchy implications.
- `Dynamics.exists_isRecurrentCLM`, `Dynamics.exists_not_isRecurrentCLM`,
  `Dynamics.exists_isSuperRecurrent`, `Dynamics.exists_not_isSuperRecurrent`,
  `Dynamics.exists_isRigidCLM`, `Dynamics.exists_not_isRigidCLM`,
  `Dynamics.exists_isUniformlyRigidCLM`, `Dynamics.exists_not_isUniformlyRigidCLM`:
  positive and negative `[Nontrivial]` realizations.

## References

* Otmane Benchiheb, Fatimaezzahra Sadek, Mohamed Amouch, *On super-rigid and uniformly
  super-rigid operators*, arXiv:2108.01424 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section RigidityDefinitions

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological $\mathbb{K}$-module is
recurrent if for every nonempty open subset $U \subseteq X$ there exists $n \ge 1$ such that
$T^n(U) \cap U$ is nonempty. -/
def IsRecurrentCLM (T : X →L[𝕜] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ (⇑(T ^ n) '' U ∩ U).Nonempty

/-- Definitional equality for `Dynamics.IsRecurrentCLM`. -/
lemma isRecurrentCLM_def (T : X →L[𝕜] X) :
    IsRecurrentCLM T =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ (⇑(T ^ n) '' U ∩ U).Nonempty) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsRecurrentCLM`. -/
@[simp, grind =]
lemma isRecurrentCLM_iff {T : X →L[𝕜] X} :
    IsRecurrentCLM T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ (⇑(T ^ n) '' U ∩ U).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsRecurrentCLM`. -/
theorem isRecurrentCLM_iff_preimage {T : X →L[𝕜] X} :
    IsRecurrentCLM T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ (U ∩ ⇑(T ^ n) ⁻¹' U).Nonempty := by
  simp only [isRecurrentCLM_iff, Set.image_inter_nonempty_iff]

/-- Pointwise existential characterization of `Dynamics.IsRecurrentCLM`. -/
theorem isRecurrentCLM_iff_exists {T : X →L[𝕜] X} :
    IsRecurrentCLM T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ U, (T ^ n) x ∈ U := by
  simp only [isRecurrentCLM_iff_preimage, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage]

/-- A vector $x \in X$ in a topological $\mathbb{K}$-module is super-recurrent for
$T : X \to_L[\mathbb{K}] X$ if there exist a strictly increasing sequence $n : \mathbb{N} \to
\mathbb{N}$ and scalars $c : \mathbb{N} \to \mathbb{K}$ such that $c_k \cdot (T^{n_k})(x) \to x$.
-/
def IsSuperRecurrentVector (T : X →L[𝕜] X) (x : X) : Prop :=
  ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
    StrictMono n ∧ Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x)

/-- Definitional equality for `Dynamics.IsSuperRecurrentVector`. -/
lemma isSuperRecurrentVector_def (T : X →L[𝕜] X) (x : X) :
    IsSuperRecurrentVector T x =
      (∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono n ∧ Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsSuperRecurrentVector`. -/
@[simp, grind =]
lemma isSuperRecurrentVector_iff {T : X →L[𝕜] X} {x : X} :
    IsSuperRecurrentVector T x ↔
      ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono n ∧ Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological $\mathbb{K}$-module is
super-recurrent if for every nonempty open subset $U \subseteq X$ there exist $c \in \mathbb{K}$ and
$n \ge 1$ such that $(c \cdot T^n)(U) \cap U$ is nonempty. -/
def IsSuperRecurrent (T : X →L[𝕜] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (c : 𝕜) (n : ℕ), 1 ≤ n ∧ ((fun x ↦ c • (T ^ n) x) '' U ∩ U).Nonempty

/-- Definitional equality for `Dynamics.IsSuperRecurrent`. -/
lemma isSuperRecurrent_def (T : X →L[𝕜] X) :
    IsSuperRecurrent T =
      (∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (c : 𝕜) (n : ℕ), 1 ≤ n ∧ ((fun x ↦ c • (T ^ n) x) '' U ∩ U).Nonempty) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsSuperRecurrent`. -/
@[simp, grind =]
lemma isSuperRecurrent_iff {T : X →L[𝕜] X} :
    IsSuperRecurrent T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (c : 𝕜) (n : ℕ), 1 ≤ n ∧ ((fun x ↦ c • (T ^ n) x) '' U ∩ U).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsSuperRecurrent`. -/
theorem isSuperRecurrent_iff_preimage {T : X →L[𝕜] X} :
    IsSuperRecurrent T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (c : 𝕜) (n : ℕ), 1 ≤ n ∧ (U ∩ (fun x ↦ c • (T ^ n) x) ⁻¹' U).Nonempty := by
  simp only [isSuperRecurrent_iff, Set.image_inter_nonempty_iff]

/-- Pointwise existential characterization of `Dynamics.IsSuperRecurrent`. -/
theorem isSuperRecurrent_iff_exists {T : X →L[𝕜] X} :
    IsSuperRecurrent T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (c : 𝕜) (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, c • (T ^ n) x ∈ U := by
  simp only [isSuperRecurrent_iff_preimage, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological $\mathbb{K}$-module is
rigid if there exists a strictly increasing sequence $n : \mathbb{N} \to \mathbb{N}$ such that
$(T^{n_k})(x) \to x$ for every $x \in X$. -/
def IsRigidCLM (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ x : X, Filter.Tendsto (fun k ↦ (T ^ n k) x) Filter.atTop (nhds x)

/-- Definitional equality for `Dynamics.IsRigidCLM`. -/
lemma isRigidCLM_def (T : X →L[𝕜] X) :
    IsRigidCLM T =
      (∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ x : X, Filter.Tendsto (fun k ↦ (T ^ n k) x) Filter.atTop (nhds x)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsRigidCLM`. -/
@[simp, grind =]
lemma isRigidCLM_iff {T : X →L[𝕜] X} :
    IsRigidCLM T ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ x : X, Filter.Tendsto (fun k ↦ (T ^ n k) x) Filter.atTop (nhds x) :=
  Iff.rfl

private lemma strictMono_shift_one {n : ℕ → ℕ} (hn : StrictMono n) :
    StrictMono (fun k ↦ n (k + 1)) ∧ ∀ k : ℕ, 1 ≤ n (k + 1) :=
  ⟨hn.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1),
    fun k ↦ Nat.succ_le_of_lt ((Nat.zero_le (n 0)).trans_lt (hn (Nat.succ_pos k)))⟩

/-- Any rigid continuous linear operator admits a witnessing strictly increasing sequence of
strictly positive exponents $n_k \ge 1$. -/
theorem IsRigidCLM.exists_strictMono_pos {T : X →L[𝕜] X} (hT : IsRigidCLM T) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      ∀ x : X, Filter.Tendsto (fun k ↦ (T ^ n k) x) Filter.atTop (nhds x) := by
  obtain ⟨n, hn, hlim⟩ := isRigidCLM_iff.mp hT
  obtain ⟨hm, hpos⟩ := strictMono_shift_one hn
  exact ⟨fun k ↦ n (k + 1), hm, hpos, fun x ↦ (hlim x).comp (Filter.tendsto_add_atTop_nat 1)⟩

end RigidityDefinitions

section UniformRigidityDefinitions

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a seminormed vector space over a
nontrivially normed field is uniformly rigid if there exists a strictly increasing sequence
$n : \mathbb{N} \to \mathbb{N}$ such that $\|T^{n_k} - \mathrm{id}_X\| \to 0$. -/
def IsUniformlyRigidCLM (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧
    Filter.Tendsto (fun k ↦ ‖T ^ n k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0)

/-- Definitional equality for `Dynamics.IsUniformlyRigidCLM`. -/
lemma isUniformlyRigidCLM_def (T : X →L[𝕜] X) :
    IsUniformlyRigidCLM T =
      (∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun k ↦ ‖T ^ n k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsUniformlyRigidCLM`. -/
@[simp, grind =]
lemma isUniformlyRigidCLM_iff {T : X →L[𝕜] X} :
    IsUniformlyRigidCLM T ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun k ↦ ‖T ^ n k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Any uniformly rigid continuous linear operator admits a witnessing strictly increasing sequence
of strictly positive exponents $n_k \ge 1$. -/
theorem IsUniformlyRigidCLM.exists_strictMono_pos {T : X →L[𝕜] X} (hT : IsUniformlyRigidCLM T) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Filter.Tendsto (fun k ↦ ‖T ^ n k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0) := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  obtain ⟨hm, hpos⟩ := strictMono_shift_one hn
  exact ⟨fun k ↦ n (k + 1), hm, hpos, hlim.comp (Filter.tendsto_add_atTop_nat 1)⟩

end UniformRigidityDefinitions

section HierarchyGeneral

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Every rigid continuous linear operator is recurrent. -/
theorem IsRigidCLM.isRecurrentCLM {T : X →L[𝕜] X} (hT : IsRigidCLM T) : IsRecurrentCLM T := by
  obtain ⟨n, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  rw [isRecurrentCLM_iff_exists]
  intro U hU ⟨x, hxU⟩
  obtain ⟨k, hk⟩ := ((hlim x).eventually (hU.mem_nhds hxU)).exists
  exact ⟨n k, hpos k, x, hxU, hk⟩

/-- Every recurrent continuous linear operator is super-recurrent (taking scalar $1$). -/
theorem IsRecurrentCLM.isSuperRecurrent {T : X →L[𝕜] X} (hT : IsRecurrentCLM T) :
    IsSuperRecurrent T := by
  rw [isRecurrentCLM_iff_exists] at hT
  rw [isSuperRecurrent_iff_exists]
  intro U hU hUne
  obtain ⟨n, hn, x, hxU, hTxU⟩ := hT U hU hUne
  exact ⟨1, n, hn, x, hxU, by simpa only [one_smul] using hTxU⟩

/-- If the recurrent locus `Dynamics.recurrentSet (⇑T)` is dense in $X$, then $T$ is a recurrent
continuous linear operator. -/
theorem isRecurrentCLM_of_dense_recurrentSet {T : X →L[𝕜] X}
    (hT : Dense (recurrentSet (⇑T))) : IsRecurrentCLM T := by
  rw [isRecurrentCLM_iff_exists]
  intro U hU hUne
  obtain ⟨x, hxU, hxrec⟩ := hT.inter_open_nonempty U hU hUne
  rw [mem_recurrentSet_iff, isRecurrentPt_iff_isOpen] at hxrec
  obtain ⟨n, hn, hfn⟩ := hxrec U hU hxU 1
  exact ⟨n, hn, x, hxU, by simpa only [clm_pow_apply_eq_iterate] using hfn⟩

/-- If the set of super-recurrent vectors of $T : X \to_L[\mathbb{K}] X$ is dense in $X$, then $T$
is super-recurrent. -/
theorem isSuperRecurrent_of_dense_isSuperRecurrentVector {T : X →L[𝕜] X}
    (hT : Dense {x : X | IsSuperRecurrentVector T x}) : IsSuperRecurrent T := by
  rw [isSuperRecurrent_iff_exists]
  intro U hU hUne
  obtain ⟨x, hxU, hx⟩ := hT.inter_open_nonempty U hU hUne
  obtain ⟨n, c, hn, hlim⟩ := isSuperRecurrentVector_iff.mp hx
  obtain ⟨_, hpos⟩ := strictMono_shift_one hn
  have hlim' := hlim.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (hlim'.eventually (hU.mem_nhds hxU)).exists
  exact ⟨c (k + 1), n (k + 1), hpos k, x, hxU, hk⟩

end HierarchyGeneral

section HierarchyUniform

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_apply_of_opNorm_sub_id_tendsto_zero {S : ℕ → X →L[𝕜] X}
    (hS : Filter.Tendsto (fun k ↦ ‖S k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0))
    (x : X) :
    Filter.Tendsto (fun k ↦ S k x) Filter.atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hS.mul_const ‖x‖)
  simpa only [sub_apply, ContinuousLinearMap.id_apply] using
    (S k - ContinuousLinearMap.id 𝕜 X).le_opNorm x

/-- Every uniformly rigid continuous linear operator is rigid. -/
theorem IsUniformlyRigidCLM.isRigidCLM {T : X →L[𝕜] X} (hT : IsUniformlyRigidCLM T) :
    IsRigidCLM T := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  exact isRigidCLM_iff.mpr ⟨n, hn, tendsto_apply_of_opNorm_sub_id_tendsto_zero hlim⟩

end HierarchyUniform

section HierarchyHypercyclic

private lemma nonempty_sdiff_finite_of_isOpen_perfect {X : Type*} [TopologicalSpace X]
    [T1Space X] [PerfectSpace X] {s : Set X} (hs : s.Finite) {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    (U \ s).Nonempty := by
  by_contra hsub
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hsub
  obtain ⟨u, huU⟩ := hUne
  have hopen : IsOpen (U \ (s \ {u})) := hU.sdiff (hs.sdiff).isClosed
  have humem : u ∈ U \ (s \ {u}) := ⟨huU, fun h ↦ h.2 rfl⟩
  obtain ⟨y, hymem, hyne⟩ :=
    preperfect_iff_nhds.mp PerfectSpace.univ_preperfect u (Set.mem_univ u)
      (U \ (s \ {u})) (hopen.mem_nhds humem)
  exact hymem.1.2 ⟨hsub hymem.1.1, hyne⟩

/-- On a $T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$, every
hypercyclic vector for $T : X \to_L[\mathbb{K}] X$ witnesses that $T$ is recurrent. -/
theorem IsHypercyclicVector.isRecurrentCLM {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X} (hx : IsHypercyclicVector T x) :
    IsRecurrentCLM T := by
  rw [isRecurrentCLM_iff_exists]
  intro U hU hUne
  by_cases hnt : Nontrivial X
  · have hperf : PerfectSpace X := perfectSpace_of_module 𝕜 X
    rw [isHypercyclicVector_iff] at hx
    obtain ⟨_, huU, ⟨n₁, rfl⟩⟩ := hx.inter_open_nonempty U hU hUne
    let s : Set X := (fun j : ℕ ↦ (T ^ j) x) '' Set.Iic n₁
    have hs : s.Finite := (Set.finite_Iic n₁).image _
    obtain ⟨_, ⟨hvU, hvs⟩, ⟨n₂, rfl⟩⟩ := hx.inter_open_nonempty (U \ s)
      (hU.sdiff hs.isClosed) (nonempty_sdiff_finite_of_isOpen_perfect hs hU hUne)
    have hlt : n₁ < n₂ := by
      by_contra hle
      exact hvs ⟨n₂, Nat.le_of_not_lt hle, rfl⟩
    refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, (T ^ n₁) x, huU, ?_⟩
    rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hlt.le, ← clm_pow_apply_eq_iterate]
    exact hvU
  · have hsub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨u, huU⟩ := hUne
    exact ⟨1, le_rfl, u, huU, by simpa only [Subsingleton.elim ((T ^ 1) u) u] using huU⟩

/-- On a $T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$, every
hypercyclic continuous linear operator is recurrent. -/
theorem IsHypercyclic.isRecurrentCLM {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsRecurrentCLM T := by
  obtain ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  exact hx.isRecurrentCLM

end HierarchyHypercyclic

section Witnesses

private noncomputable def negIdReal : ℝ →L[ℝ] ℝ :=
  -ContinuousLinearMap.id ℝ ℝ

private lemma negIdReal_pow_two_mul (k : ℕ) :
    negIdReal ^ (2 * k) = ContinuousLinearMap.id ℝ ℝ := by
  have hsq : negIdReal ^ 2 = (1 : ℝ →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [negIdReal, sq]
  rw [pow_mul, hsq, one_pow]
  rfl

private lemma isUniformlyRigidCLM_negIdReal : IsUniformlyRigidCLM negIdReal := by
  rw [isUniformlyRigidCLM_iff]
  refine ⟨fun k ↦ 2 * k, fun _ _ (h : _ < _) ↦ by dsimp only; omega, ?_⟩
  exact tendsto_const_nhds.congr fun k ↦ by
    simp only [negIdReal_pow_two_mul, sub_self, norm_zero]

private noncomputable def twoSmulIdReal : ℝ →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma twoSmulIdReal_ne_zero : twoSmulIdReal ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun h0 1
  simp [twoSmulIdReal] at h1

private lemma twoSmulIdReal_ne_id : twoSmulIdReal ≠ ContinuousLinearMap.id ℝ ℝ := by
  intro hid
  have h1 := DFunLike.congr_fun hid 1
  simp [twoSmulIdReal] at h1

private lemma twoSmulIdReal_pow (k : ℕ) :
    twoSmulIdReal ^ k = ((2 : ℝ) ^ k) • ContinuousLinearMap.id ℝ ℝ := by
  induction k with
  | zero =>
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [twoSmulIdReal, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, pow_succ]
    ring

private lemma isSuperRecurrent_twoSmulIdReal : IsSuperRecurrent twoSmulIdReal := by
  rw [isSuperRecurrent_iff_exists]
  intro U _ ⟨u, huU⟩
  refine ⟨(2 : ℝ)⁻¹, 1, le_rfl, u, huU, ?_⟩
  simpa [twoSmulIdReal] using huU

private lemma not_isRecurrentCLM_twoSmulIdReal : ¬ IsRecurrentCLM twoSmulIdReal := by
  rw [isRecurrentCLM_iff_exists]
  push Not
  refine ⟨Set.Ioo (1 : ℝ) 2, isOpen_Ioo, ⟨3 / 2, by norm_num⟩, fun n hn x hxU hmem ↦ ?_⟩
  rw [Set.mem_Ioo] at hxU hmem
  rw [twoSmulIdReal_pow, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hmem
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  nlinarith [hxU.1, hmem.2, h2]

private noncomputable def diagTwoOne : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma diagTwoOne_apply (p : ℝ × ℝ) : diagTwoOne p = (2 * p.1, p.2) :=
  rfl

private lemma diagTwoOne_pow_apply (n : ℕ) (p : ℝ × ℝ) :
    (diagTwoOne ^ n) p = (2 ^ n * p.1, p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih,
      diagTwoOne_apply]
    exact Prod.ext (by dsimp only; ring) rfl

private lemma diagTwoOne_ne_zero : diagTwoOne ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun h0 (1, 0)
  simp [diagTwoOne_apply] at h1

private lemma diagTwoOne_ne_id : diagTwoOne ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  intro hid
  have h1 := DFunLike.congr_fun hid (1, 0)
  simp [diagTwoOne_apply] at h1

private lemma not_isSuperRecurrent_diagTwoOne : ¬ IsSuperRecurrent diagTwoOne := by
  rw [isSuperRecurrent_iff_exists]
  push Not
  refine ⟨Set.Ioo (3 : ℝ) 4 ×ˢ Set.Ioo (3 : ℝ) 4, isOpen_Ioo.prod isOpen_Ioo,
    ⟨(7 / 2, 7 / 2), by norm_num⟩, fun c n hn p hpU hmem ↦ ?_⟩
  rcases p with ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_Ioo, diagTwoOne_pow_apply, Prod.smul_mk, smul_eq_mul]
    at hpU hmem
  have hc_pos : 0 < c := by nlinarith [hpU.2.1, hmem.2.1]
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hc_gt : (3 : ℝ) / 4 < c := by nlinarith [hpU.2.2, hmem.2.1, hc_pos]
  have h2x : (6 : ℝ) < (2 : ℝ) ^ n * x := by nlinarith [hpU.1.1, h2n]
  nlinarith [hmem.1.2, hc_pos, hc_gt, h2x]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsUniformlyRigidCLM`. -/
theorem exists_isUniformlyRigidCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X), IsUniformlyRigidCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, negIdReal, isUniformlyRigidCLM_negIdReal⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsUniformlyRigidCLM`. -/
theorem exists_not_isUniformlyRigidCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X) (_ : T ≠ 0) (_ : T ≠ ContinuousLinearMap.id ℝ X),
      ¬ IsUniformlyRigidCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, twoSmulIdReal,
    twoSmulIdReal_ne_zero, twoSmulIdReal_ne_id,
    fun h ↦ not_isRecurrentCLM_twoSmulIdReal h.isRigidCLM.isRecurrentCLM⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsRigidCLM`. -/
theorem exists_isRigidCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsRigidCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    negIdReal, isUniformlyRigidCLM_negIdReal.isRigidCLM⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsRigidCLM`. -/
theorem exists_not_isRigidCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
      (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsRigidCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulIdReal, twoSmulIdReal_ne_zero, twoSmulIdReal_ne_id,
    fun h ↦ not_isRecurrentCLM_twoSmulIdReal h.isRecurrentCLM⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsRecurrentCLM`. -/
theorem exists_isRecurrentCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsRecurrentCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    negIdReal, isUniformlyRigidCLM_negIdReal.isRigidCLM.isRecurrentCLM⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsRecurrentCLM`. -/
theorem exists_not_isRecurrentCLM :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
      (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsRecurrentCLM T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulIdReal, twoSmulIdReal_ne_zero, twoSmulIdReal_ne_id, not_isRecurrentCLM_twoSmulIdReal⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsSuperRecurrent`. -/
theorem exists_isSuperRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsSuperRecurrent T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulIdReal, isSuperRecurrent_twoSmulIdReal⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsSuperRecurrent`. -/
theorem exists_not_isSuperRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
      (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsSuperRecurrent T :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    diagTwoOne, diagTwoOne_ne_zero, diagTwoOne_ne_id, not_isSuperRecurrent_diagTwoOne⟩

end Witnesses

end Dynamics
