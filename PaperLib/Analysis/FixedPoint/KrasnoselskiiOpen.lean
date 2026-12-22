module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.FixedPoints.ANRIndex
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Nonlinear Completely Continuous Operators and Open-Set Krasnosel'skii Fixed-Point Theory

Develops nonlinear completely continuous operators on bornological topological spaces, a
convex-hull zero-separation lemma for compact subsets of proper closed convex cones,
Krasnosel'skii's general Banach-space cone expansion and compression fixed-point theorem on open
neighborhoods of `0`, its two-ball specialization on `coneAnnulus`, and sharpness counterexamples.

## Main declarations

- `IsCompletelyContinuousOn`, `IsCompletelyContinuousMap`, `isCompletelyContinuousMap_iff_on_univ`,
  `isCompletelyContinuousOn_id_closedBall_iff`, `exists_banach_not_isCompletelyContinuousOn_id`,
  `not_isCompletelyContinuousOn_unitStep`.
- `cone_inter_frontier_nonempty`, `zero_notMem_closure_convexHull_of_isCompact_subset_cone`.
- `krasnoselskii_cone_fixedPoint_open`,
  `exists_fixedPoint_of_isCompletelyContinuousOn_cone_expansion`,
  `exists_fixedPoint_of_isCompletelyContinuousOn_cone_compression`.
- `exists_fixedPoint_coneAnnulus_of_isCompletelyContinuousOn_isConeExpansionOn`,
  `exists_fixedPoint_coneAnnulus_of_isCompletelyContinuousOn_isConeCompressionOn`.
- `exists_counterexample_krasnoselskii_unbounded_open`,
  `exists_counterexample_krasnoselskii_trivial_cone`.

## References

* Cheikh Guendouz, Faouzi Haddouchi, Slimane Benaicha, *Existence of Positive Solutions for a
  Nonlinear Third-order Integral Boundary Value Problem*, arXiv:1801.08990 (2018) (source
  licensed under CC BY 4.0).
-/

public section

open Metric Set Topology

section CompletelyContinuous

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Bornology E]

/-- An operator $A : E \to F$ is *completely continuous on $S \subseteq E$* if it is continuous
on $S$ and maps every bounded subset $B \subseteq S$ to a set with compact closure in $F$. -/
@[expose]
def IsCompletelyContinuousOn (A : E → F) (S : Set E) : Prop :=
  ContinuousOn A S ∧ ∀ B ⊆ S, Bornology.IsBounded B → IsCompact (closure (A '' B))

/-- Definitional equality expanding `IsCompletelyContinuousOn A S`. -/
lemma isCompletelyContinuousOn_def (A : E → F) (S : Set E) : IsCompletelyContinuousOn A S =
    (ContinuousOn A S ∧ ∀ B ⊆ S, Bornology.IsBounded B →
      IsCompact (closure (A '' B))) := rfl

/-- Equivalence characterizing `IsCompletelyContinuousOn A S`. -/
@[grind =]
lemma isCompletelyContinuousOn_iff {A : E → F} {S : Set E} :
    IsCompletelyContinuousOn A S ↔
      ContinuousOn A S ∧ ∀ B ⊆ S, Bornology.IsBounded B →
        IsCompact (closure (A '' B)) := Iff.rfl

/-- A completely continuous operator on $S$ is continuous on $S$. -/
lemma IsCompletelyContinuousOn.continuousOn {A : E → F} {S : Set E}
    (hA : IsCompletelyContinuousOn A S) : ContinuousOn A S := hA.1

/-- A completely continuous operator on $S$ sends bounded $B \subseteq S$ to compact closure. -/
lemma IsCompletelyContinuousOn.isCompact_closure_image {A : E → F} {S B : Set E}
    (hA : IsCompletelyContinuousOn A S) (hBS : B ⊆ S) (hB : Bornology.IsBounded B) :
    IsCompact (closure (A '' B)) := hA.2 B hBS hB

/-- Restriction monotonicity: `IsCompletelyContinuousOn A S` passes to any $T \subseteq S$. -/
lemma IsCompletelyContinuousOn.mono {A : E → F} {S T : Set E}
    (hA : IsCompletelyContinuousOn A S) (hTS : T ⊆ S) : IsCompletelyContinuousOn A T :=
  ⟨hA.1.mono hTS, fun _ hBT hB ↦ hA.2 _ (hBT.trans hTS) hB⟩

/-- Every constant map into a $T_1$ space is completely continuous on any set $S$. -/
lemma isCompletelyContinuousOn_const [T1Space F] (c : F) (S : Set E) :
    IsCompletelyContinuousOn (fun _ : E ↦ c) S :=
  ⟨continuousOn_const, fun _ _ _ ↦ isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton)⟩

/-- Pairing two completely continuous maps on $S$ gives a completely continuous map into
$F \times G$. -/
lemma IsCompletelyContinuousOn.prodMk {G : Type*} [TopologicalSpace G] {A₁ : E → F}
    {A₂ : E → G} {S : Set E} (h₁ : IsCompletelyContinuousOn A₁ S)
    (h₂ : IsCompletelyContinuousOn A₂ S) :
    IsCompletelyContinuousOn (fun x ↦ (A₁ x, A₂ x)) S :=
  ⟨h₁.1.prodMk h₂.1, fun _ hBS hB ↦ ((h₁.isCompact_closure_image hBS hB).prod
    (h₂.isCompact_closure_image hBS hB)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨subset_closure ⟨x, hx, rfl⟩,
      subset_closure ⟨x, hx, rfl⟩⟩) (isClosed_closure.prod isClosed_closure))⟩

/-- Postcomposing a completely continuous map on $S$ with a continuous map into a $T_2$ space. -/
lemma IsCompletelyContinuousOn.comp_continuous {G : Type*} [TopologicalSpace G] [T2Space G]
    {A : E → F} {g : F → G} {S : Set E} (hg : Continuous g)
    (hA : IsCompletelyContinuousOn A S) :
    IsCompletelyContinuousOn (g ∘ A) S := by
  refine ⟨hg.comp_continuousOn hA.1, fun B hBS hB ↦ ?_⟩
  have himg := (hA.isCompact_closure_image hBS hB).image hg
  exact himg.of_isClosed_subset isClosed_closure
    (closure_minimal (by rw [image_comp]; exact image_mono subset_closure) himg.isClosed)

/-- Pointwise addition of two completely continuous operators into a $T_2$ space. -/
lemma IsCompletelyContinuousOn.add [Add F] [ContinuousAdd F] [T2Space F] {A₁ A₂ : E → F}
    {S : Set E} (h₁ : IsCompletelyContinuousOn A₁ S) (h₂ : IsCompletelyContinuousOn A₂ S) :
    IsCompletelyContinuousOn (fun x ↦ A₁ x + A₂ x) S :=
  (h₁.prodMk h₂).comp_continuous continuous_add

/-- Constant scalar multiplication preserves complete continuity on $S$ in a $T_2$ space. -/
lemma IsCompletelyContinuousOn.smul {𝕜 : Type*} [SMul 𝕜 F] [ContinuousConstSMul 𝕜 F]
    [T2Space F] (c : 𝕜) {A : E → F} {S : Set E} (hA : IsCompletelyContinuousOn A S) :
    IsCompletelyContinuousOn (fun x ↦ c • A x) S := hA.comp_continuous (continuous_const_smul c)

/-- An operator $A : E \to F$ is *globally completely continuous* if it is continuous on $E$ and
maps every bounded subset of $E$ to a set with compact closure in $F$. -/
@[expose]
def IsCompletelyContinuousMap (A : E → F) : Prop :=
  Continuous A ∧ ∀ B : Set E, Bornology.IsBounded B → IsCompact (closure (A '' B))

/-- Definitional equality expanding `IsCompletelyContinuousMap A`. -/
lemma isCompletelyContinuousMap_def (A : E → F) : IsCompletelyContinuousMap A =
    (Continuous A ∧ ∀ B : Set E, Bornology.IsBounded B → IsCompact (closure (A '' B))) := rfl

/-- Equivalence characterizing `IsCompletelyContinuousMap A`. -/
@[grind =]
lemma isCompletelyContinuousMap_iff {A : E → F} : IsCompletelyContinuousMap A ↔
    Continuous A ∧ ∀ B : Set E, Bornology.IsBounded B →
      IsCompact (closure (A '' B)) := Iff.rfl

/-- A globally completely continuous operator is continuous. -/
lemma IsCompletelyContinuousMap.continuous {A : E → F} (hA : IsCompletelyContinuousMap A) :
    Continuous A := hA.1

/-- A globally completely continuous operator maps every bounded set to a precompact image. -/
lemma IsCompletelyContinuousMap.isCompact_closure_image {A : E → F}
    (hA : IsCompletelyContinuousMap A) {B : Set E} (hB : Bornology.IsBounded B) :
    IsCompact (closure (A '' B)) := hA.2 B hB

/-- A globally completely continuous operator is completely continuous on every subset $S$. -/
lemma IsCompletelyContinuousMap.isCompletelyContinuousOn {A : E → F}
    (hA : IsCompletelyContinuousMap A) (S : Set E) : IsCompletelyContinuousOn A S :=
  ⟨hA.1.continuousOn, fun B _ hB ↦ hA.2 B hB⟩

/-- Global complete continuity of $A$ is equivalent to complete continuity on `Set.univ`. -/
theorem isCompletelyContinuousMap_iff_on_univ {A : E → F} : IsCompletelyContinuousMap A ↔
    IsCompletelyContinuousOn A Set.univ := by simp only [isCompletelyContinuousMap_iff,
  isCompletelyContinuousOn_iff, continuousOn_univ, subset_univ, true_implies]

/-- Every constant map into a $T_1$ space is globally completely continuous. -/
lemma isCompletelyContinuousMap_const [T1Space F] (c : F) :
    IsCompletelyContinuousMap (fun _ : E ↦ c) :=
  isCompletelyContinuousMap_iff_on_univ.mpr (isCompletelyContinuousOn_const c Set.univ)

end CompletelyContinuous

section CompletelyContinuousProper

open scoped BoundedContinuousFunction

variable {E F : Type*} [SeminormedAddCommGroup E] [TopologicalSpace F]

/-- On a proper seminormed space, every map continuous on a closed subset $S$ into a $T_2$ space
is completely continuous on $S$. -/
theorem isCompletelyContinuousOn_of_continuousOn_of_properSpace [ProperSpace E] [T2Space F]
    {A : E → F} {S : Set E} (hS : IsClosed S) (hcont : ContinuousOn A S) :
    IsCompletelyContinuousOn A S := ⟨hcont, fun _ hBS hB ↦ by
  have himg := hB.isCompact_closure.image_of_continuousOn
    (hcont.mono (hS.closure_subset_iff.mpr hBS))
  exact himg.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) himg.isClosed)⟩

/-- Every continuous map from a proper seminormed space to a $T_2$ space is globally completely
continuous. -/
theorem IsCompletelyContinuousMap.of_continuous [ProperSpace E] [T2Space F] {A : E → F}
    (hA : Continuous A) : IsCompletelyContinuousMap A := isCompletelyContinuousMap_iff_on_univ.mpr
  (isCompletelyContinuousOn_of_continuousOn_of_properSpace isClosed_univ hA.continuousOn)

/-- **Riesz finite-dimensionality criterion**: on a real normed space $V$ and radius $r > 0$,
`id` is completely continuous on $\overline{B}_r(0)$ iff $V$ is finite-dimensional over
$\mathbb{R}$. -/
theorem isCompletelyContinuousOn_id_closedBall_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr : 0 < r) :
    IsCompletelyContinuousOn (id : V → V) (closedBall (0 : V) r) ↔ FiniteDimensional ℝ V := by
  refine ⟨fun h ↦ FiniteDimensional.of_isCompact_closedBall ℝ hr (by
    simpa only [image_id, isClosed_closedBall.closure_eq] using
      h.isCompact_closure_image Subset.rfl isBounded_closedBall), fun _ ↦ ?_⟩
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  exact isCompletelyContinuousOn_of_continuousOn_of_properSpace isClosed_closedBall continuousOn_id

/-- In any infinite-dimensional real normed space, `id` fails to be completely continuous on
every closed ball of positive radius. -/
theorem not_isCompletelyContinuousOn_id_closedBall_of_not_finiteDimensional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hinf : ¬ FiniteDimensional ℝ V) {r : ℝ}
    (hr : 0 < r) : ¬ IsCompletelyContinuousOn (id : V → V) (closedBall (0 : V) r) :=
  fun h ↦ hinf ((isCompletelyContinuousOn_id_closedBall_iff hr).mp h)

private noncomputable def bcfUnit (n : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k ↦ if k = n then (1 : ℝ) else 0) 1 fun k ↦ by split_ifs <;> norm_num

private lemma bcfUnit_apply (n k : ℕ) : bcfUnit n k = if k = n then (1 : ℝ) else 0 := rfl

/-- Concrete infinite-dimensional negative witness: on `ℕ →ᵇ ℝ`, `id` is continuous yet not
completely continuous on `closedBall 0 1`. -/
theorem exists_banach_not_isCompletelyContinuousOn_id :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V),
      ¬ IsCompletelyContinuousOn (id : V → V) (closedBall (0 : V) 1) := by
  refine ⟨ℕ →ᵇ ℝ, inferInstance, inferInstance, inferInstance, fun hcc ↦ ?_⟩
  have hcomp : IsCompact (closedBall (0 : ℕ →ᵇ ℝ) 1) := by
    simpa only [image_id, isClosed_closedBall.closure_eq] using
      hcc.isCompact_closure_image Subset.rfl isBounded_closedBall
  have hmem : ∀ n : ℕ, bcfUnit n ∈ closedBall (0 : ℕ →ᵇ ℝ) 1 := fun n ↦ mem_closedBall_zero_iff.mpr
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
      (continuous_of_discreteTopology (α := ℕ)) zero_le_one fun k ↦ by split_ifs <;> norm_num)
  obtain ⟨_, -, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (1 / 2) (by norm_num)
  have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have heval := BoundedContinuousFunction.dist_coe_le_dist (f := bcfUnit (φ N))
    (g := bcfUnit (φ (N + 1))) (φ N)
  rw [bcfUnit_apply, bcfUnit_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, Real.dist_eq, sub_zero, abs_one] at heval
  exact absurd (heval.trans_lt (hN N le_rfl (N + 1) (Nat.le_succ N))) (by norm_num)

/-- One-dimensional non-example: the unit step function $x \mapsto \mathbf{1}_{(0, \infty)}(x)$
has finite image $\{0, 1\}$ yet fails `IsCompletelyContinuousOn` on `Set.univ`. -/
theorem not_isCompletelyContinuousOn_unitStep :
    ¬ IsCompletelyContinuousOn (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) Set.univ := by
  intro h
  have heval := ((h.continuousOn.continuousWithinAt (mem_univ 0)).continuousAt
    Filter.univ_mem).tendsto.comp
    (tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
  rw [ite_eq_right_iff.mpr fun h0 : (0 : ℝ) < 0 ↦ absurd h0 (lt_irrefl 0)] at heval
  have heval1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) := heval.congr fun n ↦ by
    dsimp only [Function.comp_apply]
    exact ite_eq_left_iff.mpr fun hle ↦
      absurd (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹) hle
  exact one_ne_zero (tendsto_nhds_unique heval1 (tendsto_const_nhds (x := (1 : ℝ)))).symm

end CompletelyContinuousProper

section ConeGeometryAndSeparation

open Filter

/-- **Boundary ray intersection**: in a real normed space $E$, every proper closed convex cone
$K \subseteq E$ containing a nonzero vector meets $\partial \Omega$ for every bounded open
neighborhood $\Omega$ of $0$. -/
theorem cone_inter_frontier_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    (K ∩ frontier Ω).Nonempty := by
  obtain ⟨v, hvK, hv0⟩ := hK_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
  let T : ℝ := (max R 0 + 1) / ‖v‖
  let S : Set ℝ := {t ∈ Icc 0 T | t • v ∉ Ω}
  have hT_mem : T ∈ S := ⟨⟨by positivity [norm_pos_iff.mpr hv0], le_rfl⟩, fun hm ↦ by
    have hle := mem_closedBall_zero_iff.mp (hR hm)
    rw [norm_smul, Real.norm_of_nonneg (by positivity [norm_pos_iff.mpr hv0])] at hle
    simp only [T, div_mul_cancel₀ _ (norm_pos_iff.mpr hv0).ne'] at hle; linarith [le_max_left R 0]⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := (isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage
    (continuous_id.smul continuous_const))).csInf_mem ⟨T, hT_mem⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun hz ↦ ht₀_mem.2 (by rwa [← hz, zero_smul])
  have ht₀_closure : t₀ • v ∈ closure Ω := mem_closure_iff_seq_limit.mpr
    ⟨fun n : ℕ ↦ (t₀ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)) • v, fun n ↦ by
      have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
      have hlt : t₀ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) < t₀ := by
        have hpos_inv : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
        nlinarith
      by_contra hnot
      exact absurd (csInf_le hS_bdd ⟨⟨mul_nonneg ht₀_pos.le
        (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h1).le), hlt.le.trans ht₀_mem.1.2⟩, hnot⟩)
        (not_le_of_gt hlt), by
      have hseq : Tendsto (fun n : ℕ ↦ t₀ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (t₀ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)))
      rw [sub_zero, mul_one] at hseq; exact hseq.smul tendsto_const_nhds⟩
  exact ⟨t₀ • v, hK.smul_mem ht₀_pos.le hvK, ht₀_closure,
    by rw [hΩ_open.interior_eq]; exact ht₀_mem.2⟩

/-- **Compact convex-hull zero-separation in cones**: if $C$ is a compact subset of a proper closed
convex cone $K \subseteq E$ in a real normed space and $0 \notin C$, then
$0 \notin \overline{\mathrm{conv}}(C)$. -/
theorem zero_notMem_closure_convexHull_of_isCompact_subset_cone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K)
    {C : Set E} (hC_comp : IsCompact C) (hCK : C ⊆ K) (h0C : (0 : E) ∉ C) :
    (0 : E) ∉ closure (convexHull ℝ C) := by
  classical
  intro h0_mem
  let Active : Set E → Prop := fun B ↦ B ⊆ C ∧ IsClosed B ∧
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ b ∈ convexHull ℝ B, ∃ w ∈ K, ‖c • b + w‖ < ε
  have hActive_ne : ∀ {B : Set E}, Active B → B.Nonempty := fun ⟨_, _, _, _, hε⟩ ↦ by
    by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨b, hb, _⟩ := hε 1 zero_lt_one; rw [hne, convexHull_empty] at hb; exact hb
  have hActive_mono : ∀ {B B' : Set E}, Active B → B ⊆ B' → B' ⊆ C → IsClosed B' → Active B' :=
    fun ⟨_, _, c, hc, hε⟩ hBB' hB'C hB'cl ↦ ⟨hB'C, hB'cl, c, hc, fun ε hε0 ↦
      let ⟨b, hb, w, hwK, hlt⟩ := hε ε hε0; ⟨b, convexHull_mono hBB' hb, w, hwK, hlt⟩⟩
  have hActive_C : Active C := ⟨Subset.rfl, hC_comp.isClosed, 1, zero_lt_one, fun ε hε ↦
    let ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp h0_mem ε hε
    ⟨b, hb, 0, hK.zero_mem, by simpa [dist_eq_norm] using hd⟩⟩
  have hActive_split : ∀ {B B₁ B₂ : Set E}, Active B → B ⊆ B₁ ∪ B₂ →
      B₁ ⊆ C → B₂ ⊆ C → IsClosed B₁ → IsClosed B₂ → Active B₁ ∨ Active B₂ := by
    intro B B₁ B₂ hB hsub hB₁C hB₂C hB₁cl hB₂cl
    rcases B₁.eq_empty_or_nonempty with rfl | hB₁ne
    · exact Or.inr (hActive_mono hB (by simpa using hsub) hB₂C hB₂cl)
    rcases B₂.eq_empty_or_nonempty with rfl | hB₂ne
    · exact Or.inl (hActive_mono hB (by simpa using hsub) hB₁C hB₁cl)
    by_contra hneither; push Not at hneither
    obtain ⟨_, _, c, hc, hBc⟩ := hB
    have hfail : ∀ {B' : Set E}, B' ⊆ C → IsClosed B' → ¬ Active B' →
        ∃ ε' > 0, ∀ b' ∈ convexHull ℝ B', ∀ w ∈ K, ε' ≤ ‖(c / 2) • b' + w‖ := fun hB'C hB'cl hno ↦
      by by_contra hnot; push Not at hnot; exact hno ⟨hB'C, hB'cl, c / 2, half_pos hc, hnot⟩
    obtain ⟨ε₁, hε₁, hbd₁⟩ := hfail hB₁C hB₁cl hneither.1
    obtain ⟨ε₂, hε₂, hbd₂⟩ := hfail hB₂C hB₂cl hneither.2
    obtain ⟨b, hb, w, hwK, hlt⟩ := hBc (min ε₁ ε₂) (lt_min hε₁ hε₂)
    have hb_join : b ∈ convexJoin ℝ (convexHull ℝ B₁) (convexHull ℝ B₂) :=
      (convexHull_union (𝕜 := ℝ) hB₁ne hB₂ne) ▸ convexHull_mono hsub hb
    obtain ⟨b₁, hb₁, b₂, hb₂, θ₁, θ₂, hθ₁, hθ₂, hθsum, rfl⟩ := mem_convexJoin.mp hb_join
    have hhalf : ∀ {B' : Set E} (x y : E) (α β ε' : ℝ), B' ⊆ C →
        (∀ b' ∈ convexHull ℝ B', ∀ w' ∈ K, ε' ≤ ‖(c / 2) • b' + w'‖) → x ∈ convexHull ℝ B' →
        y ∈ K → (1 / 2 : ℝ) ≤ α → 0 ≤ β → ‖c • (α • x + β • y) + w‖ < ε' → False := by
      intro B' x y α β ε' hB'C hbd hx hyK hα hβ hlt'
      let w' : E := (c * α - c / 2) • x + (c * β) • y + w
      have hw'K : w' ∈ K := hK.add_mem (hK.add_mem (hK.smul_mem (by nlinarith)
        (convexHull_min (hB'C.trans hCK) hK.convex hx)) (hK.smul_mem (mul_nonneg hc.le hβ) hyK)) hwK
      have heq : c • (α • x + β • y) + w = (c / 2) • x + w' := by
        simp only [w', smul_add, smul_smul, sub_smul]; abel
      linarith [hbd x hx w' hw'K, heq ▸ hlt']
    rcases le_or_gt (1 / 2 : ℝ) θ₁ with hge | hlt1
    · exact hhalf b₁ b₂ θ₁ θ₂ ε₁ hB₁C hbd₁ hb₁ (convexHull_min (hB₂C.trans hCK) hK.convex hb₂)
        hge hθ₂ (hlt.trans_le (min_le_left _ _))
    · exact hhalf b₂ b₁ θ₂ θ₁ ε₂ hB₂C hbd₂ hb₂ (convexHull_min (hB₁C.trans hCK) hK.convex hb₁)
        (by linarith) hθ₁ (by rw [add_comm (θ₂ • b₂) (θ₁ • b₁)]
                              exact hlt.trans_le (min_le_right _ _))
  have hActive_finUnion : ∀ (s : Finset E) (B : Set E) (r : ℝ), Active B →
      B ⊆ ⋃ x ∈ s, closedBall x r → ∃ x ∈ s, Active (B ∩ closedBall x r) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro B r hB hcov; obtain ⟨y, hy⟩ := hActive_ne hB; simpa using hcov hy
    | @insert a s has ih =>
      intro B r hB hcov
      have hcov' : B ⊆ (B ∩ closedBall a r) ∪ (B ∩ ⋃ x ∈ s, closedBall x r) := fun y hy ↦ by
        rcases mem_iUnion₂.mp (hcov hy) with ⟨x, hx, hyx⟩
        exact (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inl ⟨hy, h ▸ hyx⟩)
          fun hxs ↦ Or.inr ⟨hy, mem_iUnion₂.mpr ⟨x, hxs, hyx⟩⟩
      rcases hActive_split hB hcov' (inter_subset_left.trans hB.1) (inter_subset_left.trans hB.1)
          (hB.2.1.inter isClosed_closedBall)
          (hB.2.1.inter (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)) with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨x, hxs, hxact⟩ := ih _ r hs inter_subset_right
        exact ⟨x, Finset.mem_insert_of_mem hxs, hActive_mono hxact
          (fun _ ⟨⟨hyB, _⟩, hyx⟩ ↦ ⟨hyB, hyx⟩) (inter_subset_left.trans hB.1)
          (hB.2.1.inter isClosed_closedBall)⟩
  have hStep : ∀ (n : ℕ) (p : {B : Set E // Active B}), ∃ p' : {B : Set E // Active B},
      p'.val ⊆ p.val ∧ ∀ y ∈ p'.val, ∀ z ∈ p'.val, dist y z ≤ 1 / (n + 1 : ℝ) := by
    intro n ⟨B, hB⟩
    obtain ⟨s, -, hs_cov⟩ := (hC_comp.of_isClosed_subset hB.2.1 hB.1).elim_nhds_subcover
      (fun x ↦ ball x (1 / (2 * (n + 1 : ℝ)))) fun x _ ↦ ball_mem_nhds x (by positivity)
    obtain ⟨x, _, hx_act⟩ := hActive_finUnion s B (1 / (2 * (n + 1 : ℝ))) hB
      (hs_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall))
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    exact ⟨⟨B ∩ closedBall x (1 / (2 * (n + 1 : ℝ))), hx_act⟩, inter_subset_left,
      fun y hy z hz ↦ ((dist_triangle y x z).trans (add_le_add (mem_closedBall.mp hy.2)
        (mem_closedBall'.mp hz.2))).trans_eq (by field_simp; norm_num)⟩
  choose next hnext_sub hnext_diam using hStep
  let Bpair : ℕ → {B : Set E // Active B} := Nat.rec ⟨C, hActive_C⟩ fun n p ↦ next n p
  obtain ⟨y₀, hy₀⟩ := hC_comp.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (Bpair n).val) (fun n ↦ hnext_sub n (Bpair n))
    (fun n ↦ hActive_ne (Bpair n).property) (fun n ↦ (Bpair n).property.2.1)
  have hy₀C : y₀ ∈ C := mem_iInter.mp hy₀ 0
  have hnegK : -y₀ ∈ K := by
    rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
    have hconv_sub := convexHull_min (fun y hy ↦ mem_closedBall.mpr
      ((hnext_diam n (Bpair n) y hy y₀ (mem_iInter.mp hy₀ (n + 1))).trans hn.le))
      (convex_closedBall y₀ (δ / 2))
    obtain ⟨_, _, c, hc, hε⟩ := (Bpair (n + 1)).property
    obtain ⟨b, hb, w, hwK, hlt⟩ := hε (c * (δ / 2)) (mul_pos hc (half_pos hδ))
    refine ⟨c⁻¹ • w, hK.smul_mem (inv_nonneg.mpr hc.le) hwK, ?_⟩
    have hbu : ‖b + c⁻¹ • w‖ < δ / 2 := by
      rw [show b + c⁻¹ • w = c⁻¹ • (c • b + w) by
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul, div_lt_iff₀ hc]; linarith
    have hby₀ : ‖b - y₀‖ ≤ δ / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp (hconv_sub hb)
    calc dist (-y₀) (c⁻¹ • w) = ‖(b - y₀) - (b + c⁻¹ • w)‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖b - y₀‖ + ‖b + c⁻¹ • w‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hby₀ hbu
      _ = δ := add_halves δ
  exact h0C (hK.eq_zero_of_neg_mem (hCK hy₀C) hnegK ▸ hy₀C)

end ConeGeometryAndSeparation

section OpenSetKrasnoselskii

open Dynamics TopologicalSpace

private noncomputable def unitProj (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t

private lemma continuous_unitProj : Continuous unitProj :=
  continuous_subtypeVal.comp continuous_projIcc

private lemma unitProj_mem (t : ℝ) : unitProj t ∈ Icc (0 : ℝ) 1 :=
    (projIcc 0 1 zero_le_one t).property

private lemma unitProj_zero : unitProj 0 = 0 := by simp [unitProj]

private lemma unitProj_one : unitProj 1 = 1 := by simp [unitProj]

private lemma unitProj_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unitProj t = t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ht)

private lemma isCompact_closure_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Set E} (hs : TotallyBounded s) : IsCompact (closure (convexHull ℝ s)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr hs).closure, isClosed_closure.isComplete⟩

private lemma mem_cone_inter_frontier_of_mem_sdiff_closure {E : Type*} [TopologicalSpace E]
    {K Ω : Set E} (hΩ : IsOpen Ω) {x : ↥K}
    (hx : x ∈ closure ((Subtype.val : ↥K → E) ⁻¹' Ω) \ (Subtype.val : ↥K → E) ⁻¹' Ω) :
    x.val ∈ K ∩ frontier Ω :=
  ⟨x.property, continuous_subtypeVal.closure_preimage_subset Ω hx.1, by rw [hΩ.interior_eq]; exact
      hx.2⟩

private lemma exists_cone_hull_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K) {A : E → E} {S : Set E}
    (hS_cl : IsClosed S) (hS_ne : S.Nonempty) (hA_cont : ContinuousOn A S)
    (hA_maps : MapsTo A S K) (hA_comp : IsCompact (closure (A '' S)))
    (h0_notMem : (0 : E) ∉ closure (A '' S)) :
    ∃ H₀ : Set E, IsCompact H₀ ∧ H₀ ⊆ K ∧ (0 : E) ∉ H₀ ∧
      ∃ G : C(E, E), (∀ x : E, G x ∈ H₀) ∧ (∀ x ∈ S, G x = A x) := by
  let C₀ : Set E := closure (A '' S)
  have hC₀_K : C₀ ⊆ K := closure_minimal hA_maps.image_subset hK.isClosed
  let H₀ : Set E := closure (convexHull ℝ C₀)
  have hH₀_ne : H₀.Nonempty := let ⟨u, hu⟩ := hS_ne
    ⟨A u, subset_closure (subset_convexHull ℝ C₀ (subset_closure ⟨u, hu, rfl⟩))⟩
  obtain ⟨G_H, hG_ext, -⟩ := dugundji_extension_of_convex hS_cl hH₀_ne
    (convex_convexHull ℝ C₀).closure
    ⟨fun x ↦ ⟨A x.val, subset_closure (subset_convexHull ℝ C₀
        (subset_closure ⟨x.val, x.property, rfl⟩))⟩,
      (hA_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _⟩
  exact ⟨H₀, isCompact_closure_convexHull hA_comp.totallyBounded,
    closure_minimal (convexHull_min hC₀_K hK.convex) hK.isClosed,
    zero_notMem_closure_convexHull_of_isCompact_subset_cone hK hA_comp hC₀_K h0_notMem,
    ⟨fun x ↦ (G_H x).val, continuous_subtypeVal.comp G_H.continuous⟩, fun x ↦ (G_H x).property,
    fun x hxS ↦ congrArg Subtype.val (DFunLike.congr_fun hG_ext ⟨x, hxS⟩)⟩

private lemma isCompactAdmissibleMapOn_of_compact_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {f : C(↥K, ↥K)} {U : Set ↥K}
    (hU : IsOpen U) {M : Set E} (hM : IsCompact M) (hfM : ∀ x : ↥K, (f x).val ∈ M)
    (hbd : ∀ x ∈ closure U \ U, f x ≠ x) : IsCompactAdmissibleMapOn f U := by
  let L : Set ↥K := Subtype.val ⁻¹' M
  have hL := hK.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hM
  refine (isCompactAdmissibleMapOn_iff f U).mpr ⟨hU, f.continuous.continuousOn,
    hL.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ hfM x) hL.isClosed), ?_⟩
  have hfix : {x ∈ U | f x = x} = (L ∩ closure U) ∩ {x : ↥K | f x = x} := by
    ext x; exact ⟨fun ⟨hxU, hfx⟩ ↦ ⟨⟨hfx ▸ hfM x, subset_closure hxU⟩, hfx⟩,
      fun ⟨⟨_, hxcl⟩, hfx⟩ ↦ ⟨by by_contra hxU; exact hbd x ⟨hxcl, hxU⟩ hfx, hfx⟩⟩
  rw [hfix]
  exact (hL.inter_right isClosed_closure).inter_right (isClosed_eq f.continuous continuous_id)

private lemma isCompactAdmissibleMapHomotopyOn_of_compact_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {H : ℝ → ↥K → ↥K}
    (hH_cont : Continuous (fun p : ℝ × ↥K ↦ H p.1 p.2)) {U : Set ↥K} (hU : IsOpen U)
    {M : Set E} (hM : IsCompact M) (hHM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ↥K, (H t x).val ∈ M)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U \ U, H t x ≠ x) :
    IsCompactAdmissibleMapHomotopyOn H U := by
  let L : Set ↥K := Subtype.val ⁻¹' M
  have hL := hK.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hM
  refine (isCompactAdmissibleMapHomotopyOn_iff H U).mpr ⟨hU, hH_cont.continuousOn,
    hL.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨⟨t, x⟩, ⟨ht, _⟩, hEq⟩ ↦ hEq ▸ hHM t ht x) hL.isClosed), ?_⟩
  have hfix : {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} =
      closure U ∩ Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ L) ∩ {p : ℝ × ↥K | H p.1 p.2 = p.2}) := by
    ext x; exact ⟨fun ⟨hxU, t, ht, hfx⟩ ↦ ⟨subset_closure hxU, (t, x), ⟨⟨ht, hfx ▸ hHM t ht x⟩,
      hfx⟩, rfl⟩, fun ⟨hxcl, ⟨t, _⟩, ⟨⟨ht, _⟩, hfx⟩, rfl⟩ ↦
        ⟨by by_contra hxU; exact hbd t ht _ ⟨hxcl, hxU⟩ hfx, t, ht, hfx⟩⟩
  rw [hfix]; exact (((isCompact_Icc.prod hL).inter_right
    (isClosed_eq hH_cont continuous_snd)).image continuous_snd).inter_left isClosed_closure

private lemma anrFixedPointIndex_eq_one_of_norm_le_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {Ω : Set E} (hΩ : IsOpen Ω)
    (h0 : (0 : E) ∈ Ω) {A : E → E} {F : C(↥K, ↥K)} {M : Set E} (hM : IsCompact M)
    (hFM : ∀ x : ↥K, (F x).val ∈ M) (hFA : ∀ x : ↥K, x.val ∈ frontier Ω → (F x).val = A x.val)
    (hbd_le : ∀ u ∈ K ∩ frontier Ω, ‖A u‖ ≤ ‖u‖)
    (hno_bd : ∀ x ∈ closure ((Subtype.val : ↥K → E) ⁻¹' Ω) \ (Subtype.val : ↥K → E) ⁻¹' Ω,
      F x ≠ x) : anrFixedPointIndex F ((Subtype.val : ↥K → E) ⁻¹' Ω) = 1 := by
  let U : Set ↥K := (Subtype.val : ↥K → E) ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage continuous_subtypeVal
  have hANR := isAbsoluteNeighborhoodRetractForMetrizable_of_convex hK.convex
  let H : ℝ → ↥K → ↥K :=
      fun t x ↦ ⟨unitProj t • (F x).val, hK.smul_mem (unitProj_mem t).1 (F x).property⟩
  have heq := anrFixedPointIndex_homotopy hANR (isCompactAdmissibleMapHomotopyOn_of_compact_range
    (H := H) hK (((continuous_unitProj.comp continuous_fst).smul
      (continuous_subtypeVal.comp (F.continuous.comp continuous_snd))).subtype_mk _) hU
    ((isCompact_Icc.prod hM).image continuous_smul)
    (fun t _ x ↦ ⟨(unitProj t, (F x).val), ⟨unitProj_mem t, hFM x⟩, rfl⟩)
    fun t ht x hx_bd hfix ↦ by
      have hmem_fr := mem_cone_inter_frontier_of_mem_sdiff_closure hΩ hx_bd
      have hx_ne : x.val ≠ 0 := fun hx0 ↦ hmem_fr.2.2 (by rw [hΩ.interior_eq, hx0]; exact h0)
      have heq_vec : t • (F x).val = x.val := by
        simpa [H, unitProj_of_mem ht] using congrArg Subtype.val hfix
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact hno_bd x hx_bd (Subtype.ext (by simpa using heq_vec))
      · have hnorm_le := (hFA x hmem_fr.2) ▸ hbd_le x.val hmem_fr
        have hnorm_eq : ‖t • (F x).val‖ = ‖x.val‖ := congrArg norm heq_vec
        rw [norm_smul, Real.norm_of_nonneg ht.1] at hnorm_eq
        nlinarith [mul_le_mul_of_nonneg_left hnorm_le ht.1, norm_pos_iff.mpr hx_ne])
  rw [show H 0 = fun _ ↦ ⟨0, hK.zero_mem⟩ by ext x; simp [H, unitProj_zero],
    show H 1 = F by ext x; simp [H, unitProj_one],
    anrFixedPointIndex_const_of_mem hANR hU h0] at heq; exact heq.symm

private lemma anrFixedPointIndex_eq_zero_of_norm_ge_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K)
    (hK_ne : ∃ v ∈ K, v ≠ 0) {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {A : E → E} (hA_cont : ContinuousOn A (K ∩ frontier Ω))
    (hA_maps : MapsTo A (K ∩ frontier Ω) K) (hA_comp : IsCompact (closure (A '' (K ∩ frontier Ω))))
    (hbd_ge : ∀ u ∈ K ∩ frontier Ω, ‖u‖ ≤ ‖A u‖) {F : C(↥K, ↥K)} {M : Set E} (hM : IsCompact M)
    (hFM : ∀ x : ↥K, (F x).val ∈ M) (hFA : ∀ x : ↥K, x.val ∈ frontier Ω → (F x).val = A x.val)
    (hno_bd : ∀ x ∈ closure ((Subtype.val : ↥K → E) ⁻¹' Ω) \ (Subtype.val : ↥K → E) ⁻¹' Ω,
      F x ≠ x) : anrFixedPointIndex F ((Subtype.val : ↥K → E) ⁻¹' Ω) = 0 := by
  let U : Set ↥K := (Subtype.val : ↥K → E) ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage continuous_subtypeVal
  have hANR := isAbsoluteNeighborhoodRetractForMetrizable_of_convex hK.convex
  let S : Set E := K ∩ frontier Ω
  obtain ⟨r₀, _, hr₀_ball⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  have hr₀_S : ∀ u ∈ S, r₀ ≤ ‖u‖ := fun u hu ↦ by
    have hnot : u ∉ ball (0 : E) r₀ := fun hm ↦ hu.2.2 (by rw [hΩ.interior_eq]; exact hr₀_ball hm)
    rwa [mem_ball_zero_iff, not_lt] at hnot
  have h0_notMem_C₀ : (0 : E) ∉ closure (A '' S) := fun hmem ↦ by
    have hle : r₀ ≤ ‖(0 : E)‖ :=
      (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
        (by rintro _ ⟨u, huS, rfl⟩; exact (hr₀_S u huS).trans (hbd_ge u huS)) hmem
    rw [norm_zero] at hle; linarith
  obtain ⟨H₀, hH₀_comp, hH₀_K, h0_H₀, G_E, hG_H₀, hGA⟩ := exists_cone_hull_extension hK
    (hK.isClosed.inter isClosed_frontier) (cone_inter_frontier_nonempty hK hK_ne hΩ h0 hΩ_bdd)
    hA_cont hA_maps hA_comp h0_notMem_C₀
  let G : C(↥K, ↥K) := ⟨fun x ↦ ⟨G_E x.val, hH₀_K (hG_H₀ x.val)⟩,
    (G_E.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    hH₀_comp.exists_isMinOn ⟨G_E 0, hG_H₀ 0⟩ continuous_norm.continuousOn
  let δ : ℝ := ‖y₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr fun hy0 ↦ h0_H₀ (hy0 ▸ hy₀_mem)
  obtain ⟨R, hR_sub⟩ := hΩ_bdd.subset_closedBall (0 : E)
  let R' : ℝ := max R 0 + 1
  let μ : ℝ := R' / δ
  have hμ_pos : 0 < μ := by positivity [le_max_right R 0]
  have hGF : ∀ x : ↥K, x.val ∈ frontier Ω → G x = F x := fun x hfr ↦
    Subtype.ext ((hGA x.val ⟨x.property, hfr⟩).trans (hFA x hfr).symm)
  let H₁ : ℝ → ↥K → ↥K := fun t x ↦ ⟨(1 - unitProj t) • (F x).val + unitProj t • (G x).val,
    hK.add_mem (hK.smul_mem (sub_nonneg.mpr (unitProj_mem t).2) (F x).property)
      (hK.smul_mem (unitProj_mem t).1 (G x).property)⟩
  have hFG_idx : anrFixedPointIndex F U = anrFixedPointIndex G U := by
    have heq := anrFixedPointIndex_homotopy hANR (isCompactAdmissibleMapHomotopyOn_of_compact_range
      (H := H₁) hK ((((continuous_const.sub (continuous_unitProj.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (F.continuous.comp continuous_snd))).add
        ((continuous_unitProj.comp continuous_fst).smul
        (continuous_subtypeVal.comp (G.continuous.comp continuous_snd)))).subtype_mk _) hU
      ((isCompact_Icc.prod (hM.prod hH₀_comp)).image
        (((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
          (continuous_fst.smul (continuous_snd.comp continuous_snd))))
      (fun t _ x ↦ ⟨(unitProj t, (F x).val, (G x).val), ⟨unitProj_mem t, hFM x, hG_H₀ x.val⟩, rfl⟩)
      fun t ht x hx_bd hfix ↦ hno_bd x hx_bd ((Subtype.ext (by
        simp only [H₁, unitProj_of_mem ht,
          hGF x (mem_cone_inter_frontier_of_mem_sdiff_closure hΩ hx_bd).2,
          ← add_smul, sub_add_cancel, one_smul]) : H₁ t x = F x) ▸ hfix))
    rwa [show H₁ 0 = F by ext x; simp [H₁, unitProj_zero],
      show H₁ 1 = G by ext x; simp [H₁, unitProj_one]] at heq
  let H₂ : ℝ → ↥K → ↥K := fun t x ↦ ⟨(1 + unitProj t * μ) • (G x).val,
    hK.smul_mem (by linarith [mul_nonneg (unitProj_mem t).1 hμ_pos.le]) (G x).property⟩
  have hno_fix_one : ∀ x ∈ U, H₂ 1 x ≠ x := fun x hxU hfix ↦ by
    have hnorm_eq : ‖(1 + μ) • (G x).val‖ = ‖x.val‖ := congrArg norm (by
      simpa [H₂, unitProj_one] using congrArg Subtype.val hfix)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hnorm_eq
    have hGδ : δ ≤ ‖(G x).val‖ := hy₀_min (hG_H₀ x.val)
    have hxR' : ‖x.val‖ < R' := by
        linarith [mem_closedBall_zero_iff.mp (hR_sub hxU), le_max_left R 0]
    have hcalc : (1 + μ) * δ = δ + R' := by simp only [μ]; field_simp [hδ_pos.ne']
    nlinarith
  have heq₂ := anrFixedPointIndex_homotopy hANR (isCompactAdmissibleMapHomotopyOn_of_compact_range
    (H := H₂) hK
    (((continuous_const.add ((continuous_unitProj.comp continuous_fst).mul continuous_const)).smul
      (continuous_subtypeVal.comp (G.continuous.comp continuous_snd))).subtype_mk _) hU
    ((isCompact_Icc.prod hH₀_comp).image
      ((continuous_const.add (continuous_fst.mul continuous_const)).smul continuous_snd))
    (fun t _ x ↦ ⟨(unitProj t, (G x).val), ⟨unitProj_mem t, hG_H₀ x.val⟩, rfl⟩)
    fun t ht x hx_bd hfix ↦ by
      have hmem_fr := mem_cone_inter_frontier_of_mem_sdiff_closure hΩ hx_bd
      have hGx := hGF x hmem_fr.2
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hno_bd x hx_bd (Subtype.ext (by
          simpa [H₂, unitProj_zero, hGx] using congrArg Subtype.val hfix))
      · have hnorm_eq : ‖(1 + t * μ) • A x.val‖ = ‖x.val‖ := congrArg norm (by
          simpa [H₂, unitProj_of_mem ht, hGx, hFA x hmem_fr.2] using congrArg Subtype.val hfix)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_eq
        nlinarith [hr₀_S x.val hmem_fr, hbd_ge x.val hmem_fr, mul_pos ht_pos hμ_pos])
  rw [show H₂ 0 = G by ext x; simp [H₂, unitProj_zero],
    anrFixedPointIndex_eq_zero_of_no_fixedPoint hno_fix_one] at heq₂
  exact hFG_idx.trans heq₂

/-- **Krasnosel'skii's general open-set cone expansion and compression fixed-point theorem**:
on a real Banach space $E$, let $K \subseteq E$ be a proper closed convex cone containing a nonzero
vector, let $\Omega_1, \Omega_2 \subseteq E$ be open sets with $0 \in \Omega_1 \subseteq \Omega_2$
and $\Omega_2$ bounded, and let $A : E \to E$ be completely continuous on
$D = K \cap (\overline{\Omega}_2 \setminus \Omega_1)$ mapping $D$ into $K$. If either
$\|A u\| \le \|u\|$ on $K \cap \partial\Omega_1$ and $\|u\| \le \|A u\|$ on
$K \cap \partial\Omega_2$ (expansion), or $\|u\| \le \|A u\|$ on $K \cap \partial\Omega_1$ and
$\|A u\| \le \|u\|$ on $K \cap \partial\Omega_2$ (compression), then $A$ admits a nonzero fixed
point $u \in D$. -/
theorem krasnoselskii_cone_fixedPoint_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0)
    {Ω₁ Ω₂ : Set E} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (h0 : (0 : E) ∈ Ω₁) (hsub : Ω₁ ⊆ Ω₂)
    (hbdd : Bornology.IsBounded Ω₂) {A : E → E}
    (hmaps : MapsTo A (K ∩ (closure Ω₂ \ Ω₁)) K)
    (hcc : IsCompletelyContinuousOn A (K ∩ (closure Ω₂ \ Ω₁)))
    (hbd : ((∀ u ∈ K ∩ frontier Ω₁, ‖A u‖ ≤ ‖u‖) ∧ (∀ u ∈ K ∩ frontier Ω₂, ‖u‖ ≤ ‖A u‖)) ∨
      ((∀ u ∈ K ∩ frontier Ω₁, ‖u‖ ≤ ‖A u‖) ∧ (∀ u ∈ K ∩ frontier Ω₂, ‖A u‖ ≤ ‖u‖))) :
    ∃ u ∈ K ∩ (closure Ω₂ \ Ω₁), A u = u ∧ u ≠ 0 := by
  let D : Set E := K ∩ (closure Ω₂ \ Ω₁)
  by_cases hfix : ∃ u ∈ D, A u = u
  · obtain ⟨u, huD, hAu⟩ := hfix; exact ⟨u, huD, hAu, fun h ↦ huD.2.2 (h.symm ▸ h0)⟩
  · push Not at hfix
    let M : Set E := closure (convexHull ℝ (insert (0 : E) (A '' D)))
    have hM_comp : IsCompact M := isCompact_closure_convexHull (((hcc.isCompact_closure_image
      Subset.rfl ((Bornology.IsBounded.closure hbdd).subset
        (inter_subset_right.trans sdiff_subset))).totallyBounded.subset subset_closure).insert 0)
    have hM_K : M ⊆ K := closure_minimal (convexHull_min (by
      rintro y (rfl | ⟨u, huD, rfl⟩); exacts [hK.zero_mem, hmaps huD]) hK.convex) hK.isClosed
    let f₀ : C(↥((Subtype.val : ↥K → E) ⁻¹' D), ↥M) := ⟨fun x ↦ ⟨A x.val.val, subset_closure
      (subset_convexHull ℝ _ (mem_insert_of_mem 0 ⟨x.val.val, x.property, rfl⟩))⟩,
      (hcc.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
        fun x ↦ x.property).subtype_mk _⟩
    obtain ⟨F_M, hF_ext, -⟩ := dugundji_extension_of_convex
      ((hK.isClosed.inter (isClosed_closure.sdiff hΩ₁)).preimage continuous_subtypeVal)
      ⟨0, subset_closure (subset_convexHull ℝ _ (mem_insert 0 _))⟩
      (convex_convexHull ℝ _).closure f₀
    let F : C(↥K, ↥K) := ⟨fun x ↦ ⟨(F_M x).val, hM_K (F_M x).property⟩,
      (continuous_subtypeVal.comp F_M.continuous).subtype_mk _⟩
    have hFM : ∀ x : ↥K, (F x).val ∈ M := fun x ↦ (F_M x).property
    have hFD : ∀ x : ↥K, x.val ∈ D → (F x).val = A x.val := fun x hxD ↦
      congrArg Subtype.val (DFunLike.congr_fun hF_ext ⟨x, hxD⟩)
    have hfr₁_sub : K ∩ frontier Ω₁ ⊆ D := fun u ⟨huK, hcl, hint⟩ ↦
      ⟨huK, closure_mono hsub hcl, by rwa [← hΩ₁.interior_eq]⟩
    have hfr₂_sub : K ∩ frontier Ω₂ ⊆ D := fun u ⟨huK, hcl, hint⟩ ↦
      ⟨huK, hcl, fun h1 ↦ by rw [hΩ₂.interior_eq] at hint; exact hint (hsub h1)⟩
    have hno_bd : ∀ {Ω : Set E}, IsOpen Ω → K ∩ frontier Ω ⊆ D →
        ∀ x ∈ closure ((Subtype.val : ↥K → E) ⁻¹' Ω) \ (Subtype.val : ↥K → E) ⁻¹' Ω, F x ≠ x :=
      fun hΩ hsubD x hx hfx ↦ hfix x.val (hsubD
          (mem_cone_inter_frontier_of_mem_sdiff_closure hΩ hx))
        ((hFD x (hsubD (mem_cone_inter_frontier_of_mem_sdiff_closure hΩ hx))).symm.trans
          (congrArg Subtype.val hfx))
    have hexc : anrFixedPointIndex F ((Subtype.val : ↥K → E) ⁻¹' Ω₂) =
        anrFixedPointIndex F ((Subtype.val : ↥K → E) ⁻¹' Ω₁) :=
      anrFixedPointIndex_excision (isAbsoluteNeighborhoodRetractForMetrizable_of_convex hK.convex)
        (isCompactAdmissibleMapOn_of_compact_range hK (hΩ₂.preimage continuous_subtypeVal)
          hM_comp hFM (hno_bd hΩ₂ hfr₂_sub)) (hΩ₁.preimage continuous_subtypeVal)
        (preimage_mono hsub) fun x ⟨hxU₂, hfx⟩ ↦ by
          by_contra hxU₁
          exact hfix x.val ⟨x.property, subset_closure hxU₂, hxU₁⟩
            ((hFD x ⟨x.property, subset_closure hxU₂, hxU₁⟩).symm.trans (congrArg Subtype.val hfx))
    have hcc_fr : ∀ {Ω : Set E}, Bornology.IsBounded Ω → K ∩ frontier Ω ⊆ D →
        IsCompact (closure (A '' (K ∩ frontier Ω))) := fun hΩb hsubD ↦
      hcc.isCompact_closure_image hsubD ((Bornology.IsBounded.closure hΩb).subset
        (inter_subset_right.trans frontier_subset_closure))
    have hbdd₁ : Bornology.IsBounded Ω₁ := Bornology.IsBounded.subset hbdd hsub
    rcases hbd with ⟨hbd₁, hbd₂⟩ | ⟨hbd₁, hbd₂⟩
    · have idx₁ := anrFixedPointIndex_eq_one_of_norm_le_frontier hK hΩ₁ h0 hM_comp hFM
        (fun x hfr ↦ hFD x (hfr₁_sub ⟨x.property, hfr⟩)) hbd₁ (hno_bd hΩ₁ hfr₁_sub)
      have idx₂ := anrFixedPointIndex_eq_zero_of_norm_ge_frontier hK hK_ne hΩ₂ (hsub h0) hbdd
        (hcc.continuousOn.mono hfr₂_sub) (hmaps.mono_left hfr₂_sub) (hcc_fr hbdd hfr₂_sub)
        hbd₂ hM_comp hFM (fun x hfr ↦ hFD x (hfr₂_sub ⟨x.property, hfr⟩)) (hno_bd hΩ₂ hfr₂_sub)
      linarith
    · have idx₁ := anrFixedPointIndex_eq_zero_of_norm_ge_frontier hK hK_ne hΩ₁ h0 hbdd₁
        (hcc.continuousOn.mono hfr₁_sub) (hmaps.mono_left hfr₁_sub) (hcc_fr hbdd₁ hfr₁_sub)
        hbd₁ hM_comp hFM (fun x hfr ↦ hFD x (hfr₁_sub ⟨x.property, hfr⟩)) (hno_bd hΩ₁ hfr₁_sub)
      have idx₂ := anrFixedPointIndex_eq_one_of_norm_le_frontier hK hΩ₂ (hsub h0) hM_comp hFM
        (fun x hfr ↦ hFD x (hfr₂_sub ⟨x.property, hfr⟩)) hbd₂ (hno_bd hΩ₂ hfr₂_sub)
      linarith

/-- **Krasnosel'skii's general open-set cone expansion fixed-point theorem** on
$D = K \cap (\overline{\Omega}_2 \setminus \Omega_1)$. -/
theorem exists_fixedPoint_of_isCompletelyContinuousOn_cone_expansion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0) {Ω₁ Ω₂ : Set E} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) (h0 : (0 : E) ∈ Ω₁) (hsub : Ω₁ ⊆ Ω₂) (hbdd : Bornology.IsBounded Ω₂)
    {A : E → E} (hmaps : MapsTo A (K ∩ (closure Ω₂ \ Ω₁)) K)
    (hcc : IsCompletelyContinuousOn A (K ∩ (closure Ω₂ \ Ω₁)))
    (hbd₁ : ∀ u ∈ K ∩ frontier Ω₁, ‖A u‖ ≤ ‖u‖) (hbd₂ : ∀ u ∈ K ∩ frontier Ω₂, ‖u‖ ≤ ‖A u‖) :
    ∃ u ∈ K ∩ (closure Ω₂ \ Ω₁), A u = u ∧ u ≠ 0 :=
  krasnoselskii_cone_fixedPoint_open hK hK_ne hΩ₁ hΩ₂ h0 hsub hbdd hmaps hcc (Or.inl ⟨hbd₁, hbd₂⟩)

/-- **Krasnosel'skii's general open-set cone compression fixed-point theorem** on
$D = K \cap (\overline{\Omega}_2 \setminus \Omega_1)$. -/
theorem exists_fixedPoint_of_isCompletelyContinuousOn_cone_compression {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0) {Ω₁ Ω₂ : Set E} (hΩ₁ : IsOpen Ω₁)
    (hΩ₂ : IsOpen Ω₂) (h0 : (0 : E) ∈ Ω₁) (hsub : Ω₁ ⊆ Ω₂) (hbdd : Bornology.IsBounded Ω₂)
    {A : E → E} (hmaps : MapsTo A (K ∩ (closure Ω₂ \ Ω₁)) K)
    (hcc : IsCompletelyContinuousOn A (K ∩ (closure Ω₂ \ Ω₁)))
    (hbd₁ : ∀ u ∈ K ∩ frontier Ω₁, ‖u‖ ≤ ‖A u‖) (hbd₂ : ∀ u ∈ K ∩ frontier Ω₂, ‖A u‖ ≤ ‖u‖) :
    ∃ u ∈ K ∩ (closure Ω₂ \ Ω₁), A u = u ∧ u ≠ 0 :=
  krasnoselskii_cone_fixedPoint_open hK hK_ne hΩ₁ hΩ₂ h0 hsub hbdd hmaps hcc (Or.inr ⟨hbd₁, hbd₂⟩)

end OpenSetKrasnoselskii

section TwoBallSpecializationAndSharpness

private lemma exists_fixedPoint_coneAnnulus_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K)
    (hK_ne : ∃ v ∈ K, v ≠ 0) {A : E → E} {r : ℝ} (hr : 0 < r)
    (hcc : IsCompletelyContinuousOn A (coneAnnulus K r r)) (hmaps : ∀ x ∈ K, A x ∈ K)
    (hbd : ∀ u ∈ K, ‖u‖ = r → ‖A u‖ = r) : ∃ u ∈ coneAnnulus K r r, A u = u ∧ u ≠ 0 := by
  let S : Set E := coneAnnulus K r r
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hvK, hv0⟩ := hK_ne
    refine ⟨(r / ‖v‖) • v, (mem_coneAnnulus_iff).mpr ⟨hK.smul_mem (by positivity) hvK, ?_⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hv0).ne']; exact ⟨le_rfl, le_rfl⟩
  have h0_notMem_C₀ : (0 : E) ∉ closure (A '' S) := fun h0 ↦ by
    have hnorm : ‖(0 : E)‖ = r :=
      (isClosed_eq continuous_norm continuous_const).closure_subset_iff.mpr
        (by rintro _ ⟨x, hx, rfl⟩; have hx' := mem_coneAnnulus_iff.mp hx
            exact hbd x hx'.1 (le_antisymm hx'.2.2 hx'.2.1)) h0
    rw [norm_zero] at hnorm; linarith
  obtain ⟨H₀, hH₀_comp, hH₀_K, h0_H₀, F, hF_H₀, hFA⟩ := exists_cone_hull_extension hK
    (isClosed_coneAnnulus hK r r) hS_ne hcc.continuousOn
    (fun x hx ↦ hmaps x (mem_coneAnnulus_iff.mp hx).1)
    (hcc.isCompact_closure_image Subset.rfl (Bornology.IsBounded.subset isBounded_closedBall
      fun x hx ↦ mem_closedBall_zero_iff.mpr (mem_coneAnnulus_iff.mp hx).2.2)) h0_notMem_C₀
  let T : E → E := fun x ↦ (r / ‖F x‖) • F x
  have hF_pos : ∀ y : E, 0 < ‖F y‖ := fun y ↦ norm_pos_iff.mpr fun h0 ↦ h0_H₀ (h0 ▸ hF_H₀ y)
  have hT_cont : Continuous T := (continuous_const.div (continuous_norm.comp F.continuous) fun x ↦
    (hF_pos x).ne').smul F.continuous
  have hL₀_comp : IsCompact ((fun y : E ↦ (r / ‖y‖) • y) '' H₀) :=
    hH₀_comp.image_of_continuousOn ((continuousOn_const.div continuous_norm.continuousOn
      fun y hy ↦ norm_ne_zero_iff.mpr fun hy0 ↦ h0_H₀ (hy0 ▸ hy)).smul continuousOn_id)
  obtain ⟨x, hxC, hfx⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_coneTruncatedBall hK r) (convex_coneTruncatedBall hK r)
    ⟨0, zero_mem_coneTruncatedBall hK hr.le⟩ hT_cont.continuousOn
    (fun y _ ↦ (mem_coneTruncatedBall_iff).mpr ⟨hK.smul_mem (div_nonneg hr.le (hF_pos y).le)
      (hH₀_K (hF_H₀ y)), by
        change ‖(r / ‖F y‖) • F y‖ ≤ r
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (hF_pos y).le),
          div_mul_cancel₀ _ (hF_pos y).ne']⟩)
    (hL₀_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨y, _, hEq⟩ ↦ ⟨F y, hF_H₀ y, hEq⟩) hL₀_comp.isClosed))
  have hxK : x ∈ K := (mem_coneTruncatedBall_iff.mp hxC).1
  have hnorm_x : ‖x‖ = r := by
    conv_lhs => rw [hfx.eq.symm]
    change ‖(r / ‖F x‖) • F x‖ = r
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (hF_pos x).le),
      div_mul_cancel₀ _ (hF_pos x).ne']
  have hxS : x ∈ S := (mem_coneAnnulus_iff).mpr ⟨hxK, hnorm_x.ge, hnorm_x.le⟩
  have hAx_eq : A x = x := by
    have h1 : x = T x := hfx.eq.symm
    rwa [show T x = (r / ‖F x‖) • F x from rfl, hFA x hxS, hbd x hxK hnorm_x, div_self hr.ne',
      one_smul, eq_comm] at h1
  exact ⟨x, hxS, hAx_eq, ne_zero_of_mem_coneAnnulus hr hxS⟩

private lemma exists_fixedPoint_coneAnnulus_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K)
    (hK_ne : ∃ v ∈ K, v ≠ 0) {A : E → E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hcc : IsCompletelyContinuousOn A (coneAnnulus K r R)) (hmaps : ∀ x ∈ K, A x ∈ K)
    (hbd : ((∀ x ∈ K, ‖x‖ = r → ‖A x‖ ≤ ‖x‖) ∧ (∀ x ∈ K, ‖x‖ = R → ‖x‖ ≤ ‖A x‖)) ∨
      ((∀ x ∈ K, ‖x‖ = r → ‖x‖ ≤ ‖A x‖) ∧ (∀ x ∈ K, ‖x‖ = R → ‖A x‖ ≤ ‖x‖))) :
    ∃ u ∈ coneAnnulus K r R, A u = u ∧ u ≠ 0 := by
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · refine exists_fixedPoint_coneAnnulus_self hK hK_ne hr hcc hmaps fun u huK hur ↦ ?_
    rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_antisymm (hur ▸ h1 u huK hur) (hur ▸ h2 u huK hur)
    · exact le_antisymm (hur ▸ h2 u huK hur) (hur ▸ h1 u huK hur)
  · have hD_eq : K ∩ (closure (ball (0 : E) R) \ ball (0 : E) r) = coneAnnulus K r R := by
      ext x; rw [closure_ball (0 : E) (hr.trans hlt).ne', mem_inter_iff, mem_sdiff,
        mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_coneAnnulus_iff]; tauto
    rw [← hD_eq] at hcc ⊢
    have hfr_map : ∀ {ρ : ℝ} (hρ : 0 < ρ) (P : E → E → Prop), (∀ x ∈ K, ‖x‖ = ρ → P (A x) x) →
        ∀ u ∈ K ∩ frontier (ball (0 : E) ρ), P (A u) u := fun hρ _ hP u ⟨huK, hfr⟩ ↦
      hP u huK (by rwa [frontier_ball (0 : E) hρ.ne', mem_sphere_zero_iff_norm] at hfr)
    refine krasnoselskii_cone_fixedPoint_open hK hK_ne isOpen_ball isOpen_ball
      (mem_ball_self hr) (ball_subset_ball hlt.le) isBounded_ball (fun u hu ↦ hmaps u hu.1) hcc
      (hbd.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hfr_map hr (fun a b ↦ ‖a‖ ≤ ‖b‖) h1,
          hfr_map (hr.trans hlt) (fun a b ↦ ‖b‖ ≤ ‖a‖) h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hfr_map hr (fun a b ↦ ‖b‖ ≤ ‖a‖) h1,
          hfr_map (hr.trans hlt) (fun a b ↦ ‖a‖ ≤ ‖b‖) h2⟩))

/-- **Two-ball Banach-space Krasnosel'skii cone expansion theorem** on `coneAnnulus K r R`
for $0 < r \le R$. -/
theorem exists_fixedPoint_coneAnnulus_of_isCompletelyContinuousOn_isConeExpansionOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0) {A : E → E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hcc : IsCompletelyContinuousOn A (coneAnnulus K r R))
    (hexp : IsConeExpansionOn A K r R) : ∃ u ∈ coneAnnulus K r R, A u = u ∧ u ≠ 0 := by
  rw [isConeExpansionOn_iff_norm_le] at hexp
  exact exists_fixedPoint_coneAnnulus_aux hK hK_ne hr hrR hcc hexp.1 (Or.inl hexp.2)

/-- **Two-ball Banach-space Krasnosel'skii cone compression theorem** on `coneAnnulus K r R`
for $0 < r \le R$. -/
theorem exists_fixedPoint_coneAnnulus_of_isCompletelyContinuousOn_isConeCompressionOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsProperConvexCone K) (hK_ne : ∃ v ∈ K, v ≠ 0) {A : E → E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hcc : IsCompletelyContinuousOn A (coneAnnulus K r R))
    (hcomp : IsConeCompressionOn A K r R) : ∃ u ∈ coneAnnulus K r R, A u = u ∧ u ≠ 0 := by
  rw [isConeCompressionOn_iff_norm_le] at hcomp
  exact exists_fixedPoint_coneAnnulus_aux hK hK_ne hr hrR hcc hcomp.1 (Or.inr hcomp.2)

/-- **Sharpness counterexample (unbounded outer open set)**: boundedness of $\Omega_2$ cannot be
omitted from `krasnoselskii_cone_fixedPoint_open`. -/
theorem exists_counterexample_krasnoselskii_unbounded_open :
    ∃ (K Ω₁ Ω₂ : Set ℝ) (A : ℝ → ℝ), IsProperConvexCone K ∧ (∃ v ∈ K, v ≠ 0) ∧
      IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ (0 : ℝ) ∈ Ω₁ ∧ Ω₁ ⊆ Ω₂ ∧ IsCompletelyContinuousMap A ∧
      MapsTo A (K ∩ (closure Ω₂ \ Ω₁)) K ∧ (∀ u ∈ K ∩ frontier Ω₁, ‖A u‖ ≤ ‖u‖) ∧
      (∀ u ∈ K ∩ frontier Ω₂, ‖u‖ ≤ ‖A u‖) ∧ ¬ ∃ u ∈ K ∩ (closure Ω₂ \ Ω₁), A u = u := by
  refine ⟨Set.Ici (0 : ℝ), ball (0 : ℝ) 1, Set.univ, fun _ ↦ (0 : ℝ), isProperConvexCone_Ici,
    ⟨1, by norm_num, one_ne_zero⟩, isOpen_ball, isOpen_univ, mem_ball_self zero_lt_one,
    subset_univ _, isCompletelyContinuousMap_const 0, fun _ _ ↦ Set.mem_Ici.mpr le_rfl, ?_, ?_, ?_⟩
  · intro u ⟨_, hfr⟩; rw [frontier_ball (0 : ℝ) one_ne_zero, mem_sphere_zero_iff_norm] at hfr
    simp [hfr]
  · intro u ⟨_, hfr⟩; simp [frontier_univ] at hfr
  · rintro ⟨u, ⟨_, -, hu_not⟩, hAu⟩; rw [mem_ball_zero_iff] at hu_not
    have h0 : (0 : ℝ) = u := hAu; rw [← h0, norm_zero] at hu_not; exact hu_not zero_lt_one

/-- **Sharpness counterexample (trivial cone $K = \{0\}$)**: $K \neq \{0\}$ cannot be omitted from
`krasnoselskii_cone_fixedPoint_open`. -/
theorem exists_counterexample_krasnoselskii_trivial_cone :
    ∃ (K Ω₁ Ω₂ : Set ℝ) (A : ℝ → ℝ), IsProperConvexCone K ∧ IsOpen Ω₁ ∧ IsOpen Ω₂ ∧
      (0 : ℝ) ∈ Ω₁ ∧ Ω₁ ⊆ Ω₂ ∧ Bornology.IsBounded Ω₂ ∧ IsCompletelyContinuousMap A ∧
      MapsTo A (K ∩ (closure Ω₂ \ Ω₁)) K ∧ (∀ u ∈ K ∩ frontier Ω₁, ‖A u‖ ≤ ‖u‖) ∧
      (∀ u ∈ K ∩ frontier Ω₂, ‖u‖ ≤ ‖A u‖) ∧ ¬ ∃ u ∈ K ∩ (closure Ω₂ \ Ω₁), A u = u := by
  refine ⟨{(0 : ℝ)}, ball (0 : ℝ) 1, ball (0 : ℝ) 2, fun _ ↦ (0 : ℝ), ⟨isClosed_singleton,
    convex_singleton 0, mem_singleton 0, fun c _ x hx ↦ by simp [mem_singleton_iff.mp hx],
    fun x hx _ ↦ mem_singleton_iff.mpr (mem_singleton_iff.mp hx)⟩, isOpen_ball, isOpen_ball,
    mem_ball_self zero_lt_one, ball_subset_ball (by norm_num), isBounded_ball,
    isCompletelyContinuousMap_const 0, fun _ _ ↦ mem_singleton_iff.mpr rfl, ?_, ?_, ?_⟩
  · intro u ⟨huK, hfr⟩; rw [mem_singleton_iff.mp huK, frontier_ball (0 : ℝ) one_ne_zero,
      mem_sphere_zero_iff_norm, norm_zero] at hfr; norm_num at hfr
  · intro u ⟨huK, hfr⟩; rw [mem_singleton_iff.mp huK, frontier_ball (0 : ℝ) two_ne_zero,
      mem_sphere_zero_iff_norm, norm_zero] at hfr; norm_num at hfr
  · rintro ⟨u, ⟨huK, -, hu_not⟩, -⟩; rw [mem_singleton_iff.mp huK] at hu_not
    exact hu_not (mem_ball_self zero_lt_one)

end TwoBallSpecializationAndSharpness
