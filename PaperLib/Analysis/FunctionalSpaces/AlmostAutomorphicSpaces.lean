/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Banach Spaces and Asymptotically Almost Automorphic Functions

Banach-space, Banach-algebra, and positive-half-line asymptotic theory of almost automorphic
functions, building on `AlmostAutomorphic`:

1. Closed submodules and Banach spaces in `ℝ →ᵇ E` and `ℤ →ᵇ E` (`almostAutomorphicSubmodule`,
   `compactAlmostAutomorphicSubmodule`, `bochnerAlmostPeriodicSubmodule`,
   `discreteAlmostAutomorphicSubmodule`, `discreteAlmostPeriodicSubmodule`, and subalgebras).
2. Functions vanishing at infinity on `ℝ⁺ = [0, ∞)` (`IsVanishingAtTop`, `vanishingAtTopSubmodule`,
   `IsParamVanishingAtTop`).
3. Asymptotically almost automorphic functions (`IsAsymptoticallyAlmostAutomorphic`,
   `IsAsymptoticallyCompactAlmostAutomorphic`, `IsParamAsymptoticallyAlmostAutomorphic`), unique
   decomposition, range compactness, `asymptoticallyAlmostAutomorphicSubmodule`, `aaDecompEquiv`,
   and `aaaSumNorm`.

## References

* Alan Chávez, Lenin Quiñones Huatangari, *Vector valued piecewise continuous almost automorphic
  functions and some consequences*, arXiv:2406.08088 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace AlmostAutomorphic

/-! ### Diagonal Extraction and Closed Banach Submodules -/

section ClosedSubmodules

section Diagonal

variable (Q : ℕ → (ℕ → ℕ) → Prop)
  (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ α : ℕ → ℕ, StrictMono α ∧ Q k (φ ∘ α))

private noncomputable def diagChain : ℕ → { φ : ℕ → ℕ // StrictMono φ }
  | 0 => let h := hstep 0 id strictMono_id; ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  | k + 1 =>
      let prev := diagChain k; let h := hstep (k + 1) prev.val prev.property
      ⟨prev.val ∘ Classical.choose h, prev.property.comp (Classical.choose_spec h).1⟩

private lemma diagStepAlpha_strictMono (k : ℕ) :
    StrictMono (Classical.choose (hstep (k +
      1) (diagChain Q hstep k).val (diagChain Q hstep k).property)) :=
  (Classical.choose_spec (hstep (k + 1) (diagChain Q hstep k).val (diagChain Q hstep k).property)).1

private noncomputable def diagTailComp (k : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | j + 1 => diagTailComp k j ∘
      Classical.choose (hstep (k + j + 1) (diagChain Q hstep (k + j)).val
        (diagChain Q hstep (k + j)).property)

private lemma diagTailComp_strictMono (k : ℕ) : ∀ j : ℕ, StrictMono (diagTailComp Q hstep k j)
  | 0 => strictMono_id
  | j + 1 => (diagTailComp_strictMono k j).comp (diagStepAlpha_strictMono Q hstep (k + j))

private lemma diagChain_add_eq (k : ℕ) :
    ∀ j : ℕ, (diagChain Q hstep (k + j)).val = (diagChain Q hstep k).val ∘ diagTailComp Q hstep k j
  | 0 => rfl
  | j + 1 => by rw [← add_assoc]; exact congrArg (· ∘ _) (diagChain_add_eq k j)

private lemma exists_strictMono_diagonal (Q : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ α : ℕ → ℕ, StrictMono α ∧ Q k (φ ∘ α))
    (hsub : ∀ k (φ β : ℕ → ℕ), Q k φ → StrictMono β → Q k (φ ∘ β)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k : ℕ, Q k (fun j ↦ d (k + j)) := by
  let d : ℕ → ℕ := fun n ↦ (diagChain Q hstep n).val n
  refine ⟨d, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (diagChain Q hstep k).property <| lt_of_lt_of_le (Nat.lt_succ_self k)
      ((diagStepAlpha_strictMono Q hstep k).id_le (k + 1))
  · let tail : ℕ → ℕ := fun j ↦ diagTailComp Q hstep k j (k + j)
    have htail : StrictMono tail := strictMono_nat_of_lt_succ fun j ↦
      (diagTailComp_strictMono Q hstep k j) <| lt_of_lt_of_le (Nat.lt_succ_self (k + j))
        ((diagStepAlpha_strictMono Q hstep (k + j)).id_le (k + j + 1))
    have heq : (fun j ↦ d (k + j)) = (diagChain Q hstep k).val ∘ tail := by
      ext j; simp [d, tail, diagChain_add_eq Q hstep k j]
    have hspec : Q k (diagChain Q hstep k).val := by
      cases k with
      | zero => exact (Classical.choose_spec (hstep 0 id strictMono_id)).2
      | succ m => exact (Classical.choose_spec (hstep (m + 1) _ (diagChain Q hstep m).property)).2
    rw [heq]; exact hsub k (diagChain Q hstep k).val tail hspec htail

end Diagonal

private lemma tendsto_add_shift_iff {α : Type*} [TopologicalSpace α] {u : ℕ → α} {a : α} (k : ℕ) :
    Tendsto (fun j ↦ u (k + j)) atTop (𝓝 a) ↔ Tendsto u atTop (𝓝 a) := by
  simpa [add_comm] using Filter.tendsto_add_atTop_iff_nat (f := u) (l := 𝓝 a) k

private lemma exists_pointwise_limit_of_bcf {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {u : ℕ → α →ᵇ E} {f : α →ᵇ E}
    (hlim : Tendsto u atTop (𝓝 f)) (ftilde : ℕ → α → E)
    (hdist_le : ∀ k m : ℕ, ∀ t : α, dist (ftilde k t) (ftilde m t) ≤ dist (u k) (u m)) :
    ∃ Ftilde : α → E, ∀ k : ℕ, ∀ t : α, dist (ftilde k t) (Ftilde t) ≤ dist (u k) f := by
  have hcauchy : ∀ t : α, CauchySeq fun k ↦ ftilde k t := fun t ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      ⟨N, fun k hk m hm ↦ (hdist_le k m t).trans_lt (hN k hk m hm)⟩
  choose Ftilde hFtilde using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  exact ⟨Ftilde, fun k t ↦ le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hFtilde t))
    (tendsto_const_nhds.dist hlim) fun m ↦ hdist_le k m t⟩

private lemma twoSided_tendsto_of_tendsto_bcf {α E : Type*} [AddCommGroup α] [TopologicalSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {u : ℕ → α →ᵇ E} {f : α →ᵇ E}
    (hlim : Tendsto u atTop (𝓝 f))
    (hu : ∀ k : ℕ, ∀ s' : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : α → E, ∀ t : α,
      Tendsto (fun n ↦ u k (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
        Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (u k t))) :
    ∀ s' : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : α → E, ∀ t : α,
      Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
        Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t)) := by
  intro s'
  let Q : ℕ → (ℕ → ℕ) → Prop := fun k ψ ↦ ∃ ftilde : α → E, ∀ t : α,
    Tendsto (fun n ↦ u k (t + s' (ψ n))) atTop (𝓝 (ftilde t)) ∧
      Tendsto (fun n ↦ ftilde (t - s' (ψ n))) atTop (𝓝 (u k t))
  obtain ⟨d, hd, hQd⟩ := exists_strictMono_diagonal Q (fun k φ _ ↦ hu k (s' ∘ φ))
    (fun _ _ _ ⟨ft, hft⟩ hβ ↦ ⟨ft, fun t ↦
      ⟨(hft t).1.comp hβ.tendsto_atTop, (hft t).2.comp hβ.tendsto_atTop⟩⟩)
  choose ftilde hft using fun k ↦ let ⟨ft, hft⟩ := hQd k
    (⟨ft, fun t ↦ ⟨(tendsto_add_shift_iff k).mp (hft t).1,
      (tendsto_add_shift_iff k).mp (hft t).2⟩⟩ :
      ∃ ft : α → E, ∀ t : α, Tendsto (fun n ↦ u k (t + s' (d n))) atTop (𝓝 (ft t)) ∧
        Tendsto (fun n ↦ ft (t - s' (d n))) atTop (𝓝 (u k t)))
  obtain ⟨Ftilde, hFdist⟩ := exists_pointwise_limit_of_bcf hlim ftilde fun k m t ↦
    le_of_tendsto ((hft k t).1.dist (hft m t).1)
      (Filter.Eventually.of_forall fun _ ↦ BoundedContinuousFunction.dist_coe_le_dist _)
  refine ⟨d, hd, Ftilde, fun t ↦ ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hft k t).1 (ε / 3) (by positivity)] with n hn
    have h1 : dist (f (t + s' (d n))) (u k (t + s' (d n))) < ε / 3 := by
      rw [dist_comm]; exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
    linarith [(hFdist k t).trans_lt hk,
      dist_triangle4 (f (t + s' (d n))) (u k (t + s' (d n))) (ftilde k t) (Ftilde t)]
  · obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hft k t).2 (ε / 3) (by positivity)] with n hn
    have h1 : dist (Ftilde (t - s' (d n))) (ftilde k (t - s' (d n))) < ε / 3 := by
      rw [dist_comm]; exact (hFdist k (t - s' (d n))).trans_lt hk
    linarith [(BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hk,
      dist_triangle4 (Ftilde (t - s' (d n))) (ftilde k (t - s' (d n))) (u k t) (f t)]

private lemma tendstoUniformly_of_tendsto_bcf {α E : Type*} [AddCommGroup α] [TopologicalSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {u : ℕ → α →ᵇ E} {f : α →ᵇ E}
    (hlim : Tendsto u atTop (𝓝 f))
    (hu : ∀ k : ℕ, ∀ s' : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : α → E, TendstoUniformly (fun n t ↦ u k (t + s' (φ n))) ftilde atTop) :
    ∀ s' : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ftilde : α → E, TendstoUniformly (fun n t ↦ f (t + s' (φ n))) ftilde atTop := by
  intro s'
  let Q : ℕ → (ℕ → ℕ) → Prop := fun k ψ ↦ ∃ ftilde : α → E,
    TendstoUniformly (fun n t ↦ u k (t + s' (ψ n))) ftilde atTop
  obtain ⟨d, hd, hQd⟩ := exists_strictMono_diagonal Q (fun k φ _ ↦ hu k (s' ∘ φ))
    (fun _ _ _ ⟨ft, hft⟩ hβ ↦ ⟨ft, Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      hβ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hft ε hε)⟩)
  have hseq : ∀ k : ℕ, ∃ ft : α → E,
      TendstoUniformly (fun n t ↦ u k (t + s' (d n))) ft atTop := fun k ↦ by
    obtain ⟨ft, hft⟩ := hQd k
    refine ⟨ft, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hft ε hε)
    exact Filter.eventually_atTop.mpr ⟨k + N, fun n hn t ↦ by
      simpa [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right k N) hn)] using
        hN (n - k) (Nat.le_sub_of_add_le (by omega)) t⟩
  choose ftilde hft using hseq
  obtain ⟨Ftilde, hFdist⟩ := exists_pointwise_limit_of_bcf hlim ftilde fun k m t ↦
    le_of_tendsto (((hft k).tendsto_at t).dist ((hft m).tendsto_at t))
      (Filter.Eventually.of_forall fun _ ↦ BoundedContinuousFunction.dist_coe_le_dist _)
  refine ⟨d, hd, Ftilde, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
  filter_upwards [Metric.tendstoUniformly_iff.mp (hft k) (ε / 3) (by positivity)] with n hn t
  have h1 : dist (Ftilde t) (ftilde k t) < ε / 3 := by
    rw [dist_comm]; exact (hFdist k t).trans_lt hk
  linarith [hn t, (BoundedContinuousFunction.dist_coe_le_dist (t + s' (d n))).trans_lt hk,
    dist_triangle4 (Ftilde t) (ftilde k t) (u k (t + s' (d n))) (f (t + s' (d n)))]

/-- Closedness of continuous almost automorphic functions in `ℝ →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_isAlmostAutomorphic {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    IsClosed {f : ℝ →ᵇ E | IsAlmostAutomorphic (f : ℝ → E)} :=
  isSeqClosed_iff_isClosed.mp fun _ f hu hlim ↦
    isAlmostAutomorphic_iff.mpr ⟨f.continuous, twoSided_tendsto_of_tendsto_bcf hlim
      fun k ↦ (isAlmostAutomorphic_iff.mp (hu k)).2⟩

/-- Closedness of compact almost automorphic functions in `ℝ →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_isCompactAlmostAutomorphic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {f : ℝ →ᵇ E | IsCompactAlmostAutomorphic (f : ℝ → E)} := by
  rw [show {f : ℝ →ᵇ E | IsCompactAlmostAutomorphic (f : ℝ → E)} =
    {f : ℝ →ᵇ E | IsAlmostAutomorphic (f : ℝ → E)} ∩
      {f : ℝ →ᵇ E | UniformContinuous (f : ℝ → E)} from
    Set.ext fun _ ↦ isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous]
  exact isClosed_setOf_isAlmostAutomorphic.inter
    BoundedContinuousFunction.isClosed_setOf_uniformContinuous

/-- Closedness of Bochner almost periodic functions in `ℝ →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_isBochnerAlmostPeriodic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {f : ℝ →ᵇ E | IsBochnerAlmostPeriodic (f : ℝ → E)} :=
  isSeqClosed_iff_isClosed.mp fun _ f hu hlim ↦
    isBochnerAlmostPeriodic_iff.mpr ⟨f.continuous, tendstoUniformly_of_tendsto_bcf hlim
      fun k ↦ (isBochnerAlmostPeriodic_iff.mp (hu k)).2⟩

/-- Closedness of discrete almost automorphic sequences in `ℤ →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_isDiscreteAlmostAutomorphic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {x : ℤ →ᵇ E | IsDiscreteAlmostAutomorphic (x : ℤ → E)} :=
  isSeqClosed_iff_isClosed.mp fun _ _ hu hlim ↦ isDiscreteAlmostAutomorphic_iff.mpr <|
    twoSided_tendsto_of_tendsto_bcf hlim fun k ↦ isDiscreteAlmostAutomorphic_iff.mp (hu k)

/-- Closedness of discrete almost periodic sequences in `ℤ →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_isDiscreteAlmostPeriodic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {x : ℤ →ᵇ E | IsDiscreteAlmostPeriodic (x : ℤ → E)} :=
  isSeqClosed_iff_isClosed.mp fun _ _ hu hlim ↦ isDiscreteAlmostPeriodic_iff.mpr <|
    tendstoUniformly_of_tendsto_bcf hlim fun k ↦ isDiscreteAlmostPeriodic_iff.mp (hu k)

section SubmoduleDefs

private def mkClosedSubmodule (𝕜 E : Type*) {α : Type*} [TopologicalSpace α]
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : (α → E) → Prop) (h0 : P (fun _ ↦ 0)) (hadd : ∀ {f g}, P f → P g → P (f + g))
    (hsmul : ∀ (c : 𝕜) {f}, P f → P (c • f)) (hcl : IsClosed {f : α →ᵇ E | P (f : α → E)}) :
    ClosedSubmodule 𝕜 (α →ᵇ E) where
  carrier := {f : α →ᵇ E | P (f : α → E)}
  zero_mem' := h0
  add_mem' hf hg := hadd hf hg
  smul_mem' c _ hf := hsmul c hf
  isClosed' := hcl

variable (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Closed submodule (Banach space when `E` is complete) of almost automorphic functions. -/
def almostAutomorphicSubmodule : ClosedSubmodule 𝕜 (ℝ →ᵇ E) :=
  mkClosedSubmodule 𝕜 E IsAlmostAutomorphic (isAlmostAutomorphic_const 0)
    (fun hf hg ↦ hf.add hg) (fun c _ hf ↦ hf.smul c) isClosed_setOf_isAlmostAutomorphic

/-- Closed submodule of compact almost automorphic functions `ℝ →ᵇ E`. -/
noncomputable def compactAlmostAutomorphicSubmodule : ClosedSubmodule 𝕜 (ℝ →ᵇ E) :=
  almostAutomorphicSubmodule 𝕜 E ⊓ BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 ℝ E

/-- Closed submodule of Bochner almost periodic functions `ℝ →ᵇ E`. -/
def bochnerAlmostPeriodicSubmodule : ClosedSubmodule 𝕜 (ℝ →ᵇ E) :=
  mkClosedSubmodule 𝕜 E IsBochnerAlmostPeriodic (isBochnerAlmostPeriodic_const 0)
    (fun hf hg ↦ hf.add hg) (fun c _ hf ↦ hf.smul c) isClosed_setOf_isBochnerAlmostPeriodic

/-- Closed submodule of discrete almost automorphic sequences `ℤ →ᵇ E`. -/
def discreteAlmostAutomorphicSubmodule : ClosedSubmodule 𝕜 (ℤ →ᵇ E) :=
  mkClosedSubmodule 𝕜 E IsDiscreteAlmostAutomorphic (isDiscreteAlmostAutomorphic_const 0)
    (fun hx hy ↦ hx.add hy) (fun c _ hx ↦ hx.smul c) isClosed_setOf_isDiscreteAlmostAutomorphic

/-- Closed submodule of discrete almost periodic sequences `ℤ →ᵇ E`. -/
def discreteAlmostPeriodicSubmodule : ClosedSubmodule 𝕜 (ℤ →ᵇ E) :=
  mkClosedSubmodule 𝕜 E IsDiscreteAlmostPeriodic (isDiscreteAlmostPeriodic_const 0)
    (fun hx hy ↦ hx.add hy) (fun c _ hx ↦ hx.smul c) isClosed_setOf_isDiscreteAlmostPeriodic

/-- Compact almost automorphic functions form a closed submodule of `AA(ℝ; E)`. -/
theorem compactAlmostAutomorphicSubmodule_le_almostAutomorphicSubmodule :
    compactAlmostAutomorphicSubmodule 𝕜 E ≤ almostAutomorphicSubmodule 𝕜 E := inf_le_left

end SubmoduleDefs

section SubmoduleAPI

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Membership characterization for `AlmostAutomorphic.almostAutomorphicSubmodule`. -/
theorem mem_almostAutomorphicSubmodule (f : ℝ →ᵇ E) :
    f ∈ almostAutomorphicSubmodule 𝕜 E ↔ IsAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Membership characterization for `AlmostAutomorphic.compactAlmostAutomorphicSubmodule`. -/
theorem mem_compactAlmostAutomorphicSubmodule (f : ℝ →ᵇ E) :
    f ∈ compactAlmostAutomorphicSubmodule 𝕜 E ↔ IsCompactAlmostAutomorphic (f : ℝ → E) := by
  rw [compactAlmostAutomorphicSubmodule, ClosedSubmodule.mem_inf, mem_almostAutomorphicSubmodule,
    BoundedContinuousFunction.mem_uniformContinuousSubmodule,
    isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous]

/-- Membership characterization for `AlmostAutomorphic.bochnerAlmostPeriodicSubmodule`. -/
theorem mem_bochnerAlmostPeriodicSubmodule (f : ℝ →ᵇ E) :
    f ∈ bochnerAlmostPeriodicSubmodule 𝕜 E ↔ IsBochnerAlmostPeriodic (f : ℝ → E) := by rfl

/-- Membership characterization for `AlmostAutomorphic.discreteAlmostAutomorphicSubmodule`. -/
theorem mem_discreteAlmostAutomorphicSubmodule (x : ℤ →ᵇ E) :
    x ∈ discreteAlmostAutomorphicSubmodule 𝕜 E ↔ IsDiscreteAlmostAutomorphic (x : ℤ → E) := by rfl

/-- Membership characterization for `AlmostAutomorphic.discreteAlmostPeriodicSubmodule`. -/
theorem mem_discreteAlmostPeriodicSubmodule (x : ℤ →ᵇ E) :
    x ∈ discreteAlmostPeriodicSubmodule 𝕜 E ↔ IsDiscreteAlmostPeriodic (x : ℤ → E) := by rfl

end SubmoduleAPI

/-- Bochner almost periodic functions form a closed submodule of `KAA(ℝ; E)`. -/
theorem bochnerAlmostPeriodicSubmodule_le_compactAlmostAutomorphicSubmodule (𝕜 E : Type*)
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    bochnerAlmostPeriodicSubmodule 𝕜 E ≤ compactAlmostAutomorphicSubmodule 𝕜 E := fun f hf ↦
  (mem_compactAlmostAutomorphicSubmodule f).mpr
    ((mem_bochnerAlmostPeriodicSubmodule f).mp hf).isCompactAlmostAutomorphic

/-- Discrete almost periodic sequences form a closed submodule of `𝔸𝔸(ℤ, E)`. -/
theorem discreteAlmostPeriodicSubmodule_le_discreteAlmostAutomorphicSubmodule (𝕜 E : Type*)
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    discreteAlmostPeriodicSubmodule 𝕜 E ≤ discreteAlmostAutomorphicSubmodule 𝕜 E := fun _ hx ↦
  ((mem_discreteAlmostPeriodicSubmodule _).mp hx).isDiscreteAlmostAutomorphic

end ClosedSubmodules

/-! ### Unital and Non-Unital Banach Subalgebras -/

section Subalgebras

section Unital

variable (𝕜 E : Type*) [NormedField 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

private def mkSubalgebra (P : (ℝ → E) → Prop) (h0 : P (fun _ ↦ 0)) (h1 : P (fun _ ↦ 1))
    (hadd : ∀ {f g}, P f → P g → P (f + g)) (hmul : ∀ {f g}, P f → P g → P (f * g))
    (hconst : ∀ c : E, P (fun _ ↦ c)) : Subalgebra 𝕜 (ℝ →ᵇ E) where
  carrier := {f : ℝ →ᵇ E | P (f : ℝ → E)}
  zero_mem' := h0
  one_mem' := h1
  add_mem' hf hg := hadd hf hg
  mul_mem' hf hg := hmul hf hg
  algebraMap_mem' r := by
    change P fun t : ℝ ↦ algebraMap 𝕜 (ℝ →ᵇ E) r t
    simpa only [algebraMap_apply] using hconst (algebraMap 𝕜 E r)

/-- Unital `𝕜`-subalgebra of `ℝ →ᵇ E` consisting of almost automorphic functions. -/
def almostAutomorphicSubalgebra : Subalgebra 𝕜 (ℝ →ᵇ E) :=
  mkSubalgebra 𝕜 E IsAlmostAutomorphic (isAlmostAutomorphic_const 0) (isAlmostAutomorphic_const 1)
    (fun hf hg ↦ hf.add hg) (fun hf hg ↦ hf.mul hg) isAlmostAutomorphic_const

/-- Unital `𝕜`-subalgebra of `ℝ →ᵇ E` consisting of compact almost automorphic functions. -/
def compactAlmostAutomorphicSubalgebra : Subalgebra 𝕜 (ℝ →ᵇ E) :=
  mkSubalgebra 𝕜 E IsCompactAlmostAutomorphic (isCompactAlmostAutomorphic_const 0)
    (isCompactAlmostAutomorphic_const 1) (fun hf hg ↦ hf.add hg) (fun hf hg ↦ hf.mul hg)
    isCompactAlmostAutomorphic_const

/-- Unital `𝕜`-subalgebra of `ℝ →ᵇ E` consisting of Bochner almost periodic functions. -/
def bochnerAlmostPeriodicSubalgebra : Subalgebra 𝕜 (ℝ →ᵇ E) :=
  mkSubalgebra 𝕜 E IsBochnerAlmostPeriodic (isBochnerAlmostPeriodic_const 0)
    (isBochnerAlmostPeriodic_const 1) (fun hf hg ↦ hf.add hg) (fun hf hg ↦ hf.mul hg)
    isBochnerAlmostPeriodic_const

/-- Closedness of `AlmostAutomorphic.almostAutomorphicSubalgebra` when `E` is complete. -/
theorem isClosed_coe_almostAutomorphicSubalgebra [CompleteSpace E] :
    IsClosed (almostAutomorphicSubalgebra 𝕜 E : Set (ℝ →ᵇ E)) := isClosed_setOf_isAlmostAutomorphic

/-- Closedness of `AlmostAutomorphic.compactAlmostAutomorphicSubalgebra` when `E` is complete. -/
theorem isClosed_coe_compactAlmostAutomorphicSubalgebra [CompleteSpace E] :
    IsClosed (compactAlmostAutomorphicSubalgebra 𝕜 E : Set (ℝ →ᵇ E)) :=
  isClosed_setOf_isCompactAlmostAutomorphic

/-- Closedness of `AlmostAutomorphic.bochnerAlmostPeriodicSubalgebra` when `E` is complete. -/
theorem isClosed_coe_bochnerAlmostPeriodicSubalgebra [CompleteSpace E] :
    IsClosed (bochnerAlmostPeriodicSubalgebra 𝕜 E : Set (ℝ →ᵇ E)) :=
  isClosed_setOf_isBochnerAlmostPeriodic

end Unital

section UnitalAPI

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

/-- Membership characterization for `AlmostAutomorphic.almostAutomorphicSubalgebra`. -/
theorem mem_almostAutomorphicSubalgebra (f : ℝ →ᵇ E) :
    f ∈ almostAutomorphicSubalgebra 𝕜 E ↔ IsAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Membership characterization for `AlmostAutomorphic.compactAlmostAutomorphicSubalgebra`. -/
theorem mem_compactAlmostAutomorphicSubalgebra (f : ℝ →ᵇ E) :
    f ∈ compactAlmostAutomorphicSubalgebra 𝕜 E ↔ IsCompactAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Membership characterization for `AlmostAutomorphic.bochnerAlmostPeriodicSubalgebra`. -/
theorem mem_bochnerAlmostPeriodicSubalgebra (f : ℝ →ᵇ E) :
    f ∈ bochnerAlmostPeriodicSubalgebra 𝕜 E ↔ IsBochnerAlmostPeriodic (f : ℝ → E) := by rfl

end UnitalAPI

section NonUnital

variable (𝕜 E : Type*) [NormedField 𝕜] [NonUnitalNormedRing E] [NormedSpace 𝕜 E]

private def mkNonUnitalSubalgebra (P : (ℝ → E) → Prop) (h0 : P (fun _ ↦ 0))
    (hadd : ∀ {f g}, P f → P g → P (f + g)) (hmul : ∀ {f g}, P f → P g → P (f * g))
    (hsmul : ∀ (c : 𝕜) {f}, P f → P (c • f)) : NonUnitalSubalgebra 𝕜 (ℝ →ᵇ E) where
  carrier := {f : ℝ →ᵇ E | P (f : ℝ → E)}
  zero_mem' := h0
  add_mem' hf hg := hadd hf hg
  mul_mem' hf hg := hmul hf hg
  smul_mem' c _ hf := hsmul c hf

/-- Non-unital `𝕜`-subalgebra of `ℝ →ᵇ E` consisting of almost automorphic functions. -/
def almostAutomorphicNonUnitalSubalgebra : NonUnitalSubalgebra 𝕜 (ℝ →ᵇ E) :=
  mkNonUnitalSubalgebra 𝕜 E IsAlmostAutomorphic (isAlmostAutomorphic_const 0)
    (fun hf hg ↦ hf.add hg) (fun hf hg ↦ hf.mul hg) (fun c _ hf ↦ hf.smul c)

/-- Non-unital `𝕜`-subalgebra of `ℝ →ᵇ E` consisting of compact almost automorphic functions. -/
def compactAlmostAutomorphicNonUnitalSubalgebra : NonUnitalSubalgebra 𝕜 (ℝ →ᵇ E) :=
  mkNonUnitalSubalgebra 𝕜 E IsCompactAlmostAutomorphic (isCompactAlmostAutomorphic_const 0)
    (fun hf hg ↦ hf.add hg) (fun hf hg ↦ hf.mul hg) (fun c _ hf ↦ hf.smul c)

end NonUnital

/-- Membership characterization for `AlmostAutomorphic.almostAutomorphicNonUnitalSubalgebra`. -/
theorem mem_almostAutomorphicNonUnitalSubalgebra {𝕜 E : Type*} [NormedField 𝕜]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] (f : ℝ →ᵇ E) :
    f ∈ almostAutomorphicNonUnitalSubalgebra 𝕜 E ↔ IsAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Membership characterization for
`AlmostAutomorphic.compactAlmostAutomorphicNonUnitalSubalgebra`. -/
theorem mem_compactAlmostAutomorphicNonUnitalSubalgebra {𝕜 E : Type*} [NormedField 𝕜]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] (f : ℝ →ᵇ E) :
    f ∈ compactAlmostAutomorphicNonUnitalSubalgebra 𝕜 E ↔
      IsCompactAlmostAutomorphic (f : ℝ → E) := by rfl

end Subalgebras

/-! ### Functions Vanishing at Infinity on `ℝ⁺ = [0, ∞)` -/

section VanishingAtTop

private lemma tendsto_Ici_zero_atTop_iff {α : Type*} {f : ℝ → α} {l : Filter α} :
    Tendsto (fun t : Set.Ici (0 : ℝ) ↦ f t.val) atTop l ↔ Tendsto f atTop l :=
  ⟨fun hf _ hs ↦ let ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hf hs)
    Filter.eventually_atTop.mpr ⟨t₀.val, fun x hx ↦ ht₀ ⟨x, t₀.property.trans hx⟩ hx⟩,
   fun hf _ hs ↦ let ⟨T, hT⟩ := Filter.eventually_atTop.mp (hf hs)
    Filter.eventually_atTop.mpr ⟨⟨max T 0, le_max_right T 0⟩, fun t ht ↦
      hT t.val ((le_max_left T 0).trans ht)⟩⟩

section BasicVanishing

variable {E : Type*} [NormedAddCommGroup E]

/-- `h : ℝ → E` belongs to `C₀(ℝ⁺; E)` if continuous on `[0, ∞)` and `h t → 0` as `t → +∞`. -/
def IsVanishingAtTop (h : ℝ → E) : Prop := ContinuousOn h (Set.Ici 0) ∧ Tendsto h atTop (𝓝 0)

/-- Definitional unfolding of `AlmostAutomorphic.IsVanishingAtTop`. -/
theorem isVanishingAtTop_def (h : ℝ → E) :
    IsVanishingAtTop h = (ContinuousOn h (Set.Ici 0) ∧ Tendsto h atTop (𝓝 0)) := by rfl

/-- Characterization of `AlmostAutomorphic.IsVanishingAtTop`. -/
@[simp, grind =] theorem isVanishingAtTop_iff {h : ℝ → E} :
    IsVanishingAtTop h ↔ ContinuousOn h (Set.Ici 0) ∧ Tendsto h atTop (𝓝 0) := by rfl

/-- The zero function vanishes at infinity on `[0, ∞)`. -/
theorem isVanishingAtTop_zero : IsVanishingAtTop (fun _ : ℝ ↦ (0 : E)) :=
  ⟨continuousOn_const, tendsto_const_nhds⟩

/-- Pointwise sum of two `C₀(ℝ⁺; E)` functions belongs to `C₀(ℝ⁺; E)`. -/
theorem IsVanishingAtTop.add {h₁ h₂ : ℝ → E} (hh₁ : IsVanishingAtTop h₁)
    (hh₂ : IsVanishingAtTop h₂) : IsVanishingAtTop (h₁ + h₂) :=
  ⟨hh₁.1.add hh₂.1, by
    change Tendsto (fun t ↦ h₁ t + h₂ t) atTop (𝓝 0); simpa using hh₁.2.add hh₂.2⟩

/-- Pointwise negation of a `C₀(ℝ⁺; E)` function belongs to `C₀(ℝ⁺; E)`. -/
theorem IsVanishingAtTop.neg {h : ℝ → E} (hh : IsVanishingAtTop h) : IsVanishingAtTop (-h) :=
  ⟨hh.1.neg, by change Tendsto (fun t ↦ -h t) atTop (𝓝 0); simpa using hh.2.neg⟩

/-- Pointwise difference of two `C₀(ℝ⁺; E)` functions belongs to `C₀(ℝ⁺; E)`. -/
theorem IsVanishingAtTop.sub {h₁ h₂ : ℝ → E} (hh₁ : IsVanishingAtTop h₁)
    (hh₂ : IsVanishingAtTop h₂) : IsVanishingAtTop (h₁ - h₂) :=
  ⟨hh₁.1.sub hh₂.1, by
    change Tendsto (fun t ↦ h₁ t - h₂ t) atTop (𝓝 0); simpa using hh₁.2.sub hh₂.2⟩

/-- Scalar multiple of a `C₀(ℝ⁺; E)` function belongs to `C₀(ℝ⁺; E)`. -/
theorem IsVanishingAtTop.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    {h : ℝ → E} (hh : IsVanishingAtTop h) : IsVanishingAtTop (c • h) :=
  ⟨hh.1.const_smul c, by
    change Tendsto (fun t ↦ c • h t) atTop (𝓝 0); simpa using hh.2.const_smul c⟩

/-- Every `h ∈ C₀(ℝ⁺; E)` is norm-bounded on `[0, ∞)`. -/
theorem IsVanishingAtTop.exists_norm_le_nonneg {h : ℝ → E} (hh : IsVanishingAtTop h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖h t‖ ≤ M := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hh.2 1 one_pos)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn (hh.1.mono Set.Icc_subset_Ici_self)).isBounded
  refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun t ht ↦ ?_⟩
  by_cases htT : t ≤ max T 0
  · exact (hM _ ⟨t, ⟨ht, htT⟩, rfl⟩).trans (le_max_left M 1)
  · have h1 : dist (h t) 0 < 1 := hT t ((le_max_left T 0).trans (lt_of_not_ge htT).le)
    rw [dist_zero_right] at h1; exact h1.le.trans (le_max_right M 1)

/-- Every `h ∈ C₀(ℝ⁺; E)` has bounded image on `[0, ∞)`. -/
theorem IsVanishingAtTop.isBounded_image_nonneg {h : ℝ → E} (hh : IsVanishingAtTop h) :
    Bornology.IsBounded (h '' Set.Ici 0) :=
  let ⟨M, _, hM⟩ := hh.exists_norm_le_nonneg
  isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hM t ht⟩

/-- Canonical bounded continuous function on `Set.Ici (0 : ℝ)` associated to `h ∈ C₀(ℝ⁺; E)`. -/
noncomputable def IsVanishingAtTop.toBCF {h : ℝ → E} (hh : IsVanishingAtTop h) :
    Set.Ici (0 : ℝ) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Set.Ici (0 : ℝ) ↦ h t.val)
    (hh.1.comp_continuous continuous_subtypeVal Subtype.coe_prop)
    (Classical.choose hh.exists_norm_le_nonneg)
    (fun t ↦ (Classical.choose_spec hh.exists_norm_le_nonneg).2 t.val t.property)

@[simp] theorem IsVanishingAtTop.toBCF_apply {h : ℝ → E} (hh : IsVanishingAtTop h)
    (t : Set.Ici (0 : ℝ)) : hh.toBCF t = h t.val := by
  rw [IsVanishingAtTop.toBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Closedness of the subspace `C₀(ℝ⁺; E)` in `Set.Ici (0 : ℝ) →ᵇ E`. -/
theorem isClosed_setOf_vanishingAtTop :
    IsClosed {h : Set.Ici (0 : ℝ) →ᵇ E | Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0)} := by
  refine isSeqClosed_iff_isClosed.mp fun u h hu hlim ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hu k) (ε / 2) (half_pos hε)] with t ht
  have h1 : dist (h t) (u k t) < ε / 2 := by
    rw [dist_comm]; exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
  exact (dist_triangle (h t) (u k t) 0).trans_lt ((add_lt_add h1 ht).trans_eq (add_halves ε))

end BasicVanishing

/-- Closed submodule (Banach space when `E` is complete) `C₀(ℝ⁺; E)` inside `Ici 0 →ᵇ E`. -/
def vanishingAtTopSubmodule (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : ClosedSubmodule 𝕜 (Set.Ici (0 : ℝ) →ᵇ E) where
  carrier := {h : Set.Ici (0 : ℝ) →ᵇ E | Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    change Tendsto (fun t ↦ h₁ t + h₂ t) atTop (𝓝 0); simpa using hh₁.add hh₂
  smul_mem' c {h} hh := by
    change Tendsto (fun t ↦ c • h t) atTop (𝓝 0); simpa using hh.const_smul c
  isClosed' := isClosed_setOf_vanishingAtTop

/-- Membership characterization for `AlmostAutomorphic.vanishingAtTopSubmodule`. -/
@[simp, grind =] theorem mem_vanishingAtTopSubmodule {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : Set.Ici (0 : ℝ) →ᵇ E) :
    h ∈ vanishingAtTopSubmodule 𝕜 E ↔ Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) := by rfl

/-- Canonical representative `hh.toBCF` of `h ∈ C₀(ℝ⁺; E)` lies in `vanishingAtTopSubmodule`. -/
theorem IsVanishingAtTop.toBCF_mem_vanishingAtTopSubmodule {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {h : ℝ → E} (hh : IsVanishingAtTop h) :
    hh.toBCF ∈ vanishingAtTopSubmodule 𝕜 E := by
  rw [mem_vanishingAtTopSubmodule]
  have hcoe : (hh.toBCF : Set.Ici (0 : ℝ) → E) = fun t ↦ h t.val := funext hh.toBCF_apply
  rw [hcoe]; exact tendsto_Ici_zero_atTop_iff.mpr hh.2

/-- Extending an element of `vanishingAtTopSubmodule` constantly on `(-∞, 0)` yields `C₀(ℝ⁺; E)`. -/
theorem isVanishingAtTop_of_mem_vanishingAtTopSubmodule {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {h : Set.Ici (0 : ℝ) →ᵇ E}
    (hh : h ∈ vanishingAtTopSubmodule 𝕜 E) :
    IsVanishingAtTop (fun t : ℝ ↦ h ⟨max t 0, le_max_right t 0⟩) :=
  ⟨(h.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)).continuousOn,
    tendsto_Ici_zero_atTop_iff.mp
      ((mem_vanishingAtTopSubmodule h).mp hh |>.congr fun t ↦ by simp [max_eq_left t.property])⟩

/-- Product of two `C₀(ℝ⁺; E)` functions belongs to `C₀(ℝ⁺; E)`. -/
theorem IsVanishingAtTop.mul {E : Type*} [NonUnitalNormedRing E] {h₁ h₂ : ℝ → E}
    (hh₁ : IsVanishingAtTop h₁) (hh₂ : IsVanishingAtTop h₂) : IsVanishingAtTop (h₁ * h₂) := by
  refine ⟨hh₁.1.mul hh₂.1, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  obtain ⟨M, _, hM⟩ := hh₂.exists_norm_le_nonneg
  have hnorm : ∀ᶠ t : ℝ in atTop, ‖h₁ t * h₂ t‖ ≤ ‖h₁ t‖ * M := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
  have hlim : Tendsto (fun t : ℝ ↦ ‖h₁ t‖ * M) atTop (𝓝 (0 * M)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hh₁.2).mul_const M
  rw [zero_mul] at hlim
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm hlim

section ParamVanishing

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- `h : ℝ → X → Y` belongs to `C₀(ℝ⁺ × X; Y)` if jointly continuous on `[0, ∞) × X` and
vanishing as `t → +∞` uniformly on bounded subsets `B ⊆ X`. -/
def IsParamVanishingAtTop (h : ℝ → X → Y) : Prop :=
  ContinuousOn (Function.uncurry h) (Set.Ici 0 ×ˢ Set.univ) ∧ ∀ B : Set X,
    Bornology.IsBounded B → ∀ ε > 0, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x ∈ B, ‖h t x‖ < ε

/-- Definitional unfolding of `AlmostAutomorphic.IsParamVanishingAtTop`. -/
theorem isParamVanishingAtTop_def (h : ℝ → X → Y) : IsParamVanishingAtTop h =
    (ContinuousOn (Function.uncurry h) (Set.Ici 0 ×ˢ Set.univ) ∧ ∀ B : Set X,
      Bornology.IsBounded B → ∀ ε > 0, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x ∈ B, ‖h t x‖ < ε) :=
  by rfl

/-- Characterization of `AlmostAutomorphic.IsParamVanishingAtTop`. -/
@[simp, grind =] theorem isParamVanishingAtTop_iff {h : ℝ → X → Y} : IsParamVanishingAtTop h ↔
    ContinuousOn (Function.uncurry h) (Set.Ici 0 ×ˢ Set.univ) ∧ ∀ B : Set X,
      Bornology.IsBounded B → ∀ ε > 0, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x ∈ B, ‖h t x‖ < ε :=
  by rfl

/-- The zero parameterized map vanishes at infinity uniformly on bounded sets. -/
theorem isParamVanishingAtTop_zero : IsParamVanishingAtTop (fun (_ : ℝ) (_ : X) ↦ (0 : Y)) :=
  ⟨continuousOn_const, fun _ _ _ hε ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simpa using hε⟩⟩

/-- Evaluating a `C₀(ℝ⁺ × X; Y)` map at a fixed `x : X` yields a function in `C₀(ℝ⁺; Y)`. -/
theorem IsParamVanishingAtTop.eval {h : ℝ → X → Y} (hh : IsParamVanishingAtTop h) (x : X) :
    IsVanishingAtTop (fun t ↦ h t x) := by
  refine ⟨hh.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T, _, hT⟩ := hh.2 {x} Bornology.isBounded_singleton ε hε
  exact Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ by
    simpa [dist_zero_right] using hT t ht x (mem_singleton x)⟩

/-- Pointwise sum of two `C₀(ℝ⁺ × X; Y)` maps belongs to `C₀(ℝ⁺ × X; Y)`. -/
theorem IsParamVanishingAtTop.add {h₁ h₂ : ℝ → X → Y} (hh₁ : IsParamVanishingAtTop h₁)
    (hh₂ : IsParamVanishingAtTop h₂) : IsParamVanishingAtTop (fun t x ↦ h₁ t x + h₂ t x) := by
  refine ⟨hh₁.1.add hh₂.1, fun B hB ε hε ↦ ?_⟩
  obtain ⟨T₁, hT₁0, hT₁⟩ := hh₁.2 B hB (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂0, hT₂⟩ := hh₂.2 B hB (ε / 2) (half_pos hε)
  exact ⟨max T₁ T₂, le_trans hT₁0 (le_max_left T₁ T₂), fun t ht x hx ↦
    (norm_add_le _ _).trans_lt ((add_lt_add (hT₁ t ((le_max_left T₁ T₂).trans ht) x hx)
      (hT₂ t ((le_max_right T₁ T₂).trans ht) x hx)).trans_eq (add_halves ε))⟩

/-- Pointwise negation of a `C₀(ℝ⁺ × X; Y)` map belongs to `C₀(ℝ⁺ × X; Y)`. -/
theorem IsParamVanishingAtTop.neg {h : ℝ → X → Y} (hh : IsParamVanishingAtTop h) :
    IsParamVanishingAtTop (fun t x ↦ -h t x) :=
  ⟨hh.1.neg, fun B hB ε hε ↦ let ⟨T, hT0, hT⟩ := hh.2 B hB ε hε
    ⟨T, hT0, fun t ht x hx ↦ by simpa only [norm_neg] using hT t ht x hx⟩⟩

/-- Pointwise difference of two `C₀(ℝ⁺ × X; Y)` maps belongs to `C₀(ℝ⁺ × X; Y)`. -/
theorem IsParamVanishingAtTop.sub {h₁ h₂ : ℝ → X → Y} (hh₁ : IsParamVanishingAtTop h₁)
    (hh₂ : IsParamVanishingAtTop h₂) : IsParamVanishingAtTop (fun t x ↦ h₁ t x - h₂ t x) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- Scalar multiple of a `C₀(ℝ⁺ × X; Y)` map belongs to `C₀(ℝ⁺ × X; Y)`. -/
theorem IsParamVanishingAtTop.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 Y] (c : 𝕜)
    {h : ℝ → X → Y} (hh : IsParamVanishingAtTop h) :
    IsParamVanishingAtTop (fun t x ↦ c • h t x) := by
  refine ⟨hh.1.const_smul c, fun B hB ε hε ↦ ?_⟩
  by_cases hc : ‖c‖ = 0
  · rw [norm_eq_zero] at hc; exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simpa [hc] using hε⟩
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    obtain ⟨T, hT0, hT⟩ := hh.2 B hB (ε / ‖c‖) (div_pos hε hcpos)
    exact ⟨T, hT0, fun t ht x hx ↦ by
      rw [norm_smul]; exact (lt_div_iff₀' hcpos).mp (hT t ht x hx)⟩

end ParamVanishing

end VanishingAtTop

/-! ### Asymptotically Almost Automorphic Functions and Decomposition Theory -/

section AsymptoticallyAlmostAutomorphic

section PredicatesAAA

variable {E : Type*} [NormedAddCommGroup E]

/-- `f : ℝ → E` is asymptotically almost automorphic (`AAA(ℝ⁺; E)`) if on `[0, ∞)` it decomposes
as `f t = g t + h t` with `g ∈ AA(ℝ; E)` and `h ∈ C₀(ℝ⁺; E)`. -/
def IsAsymptoticallyAlmostAutomorphic (f : ℝ → E) : Prop :=
  ∃ g h : ℝ → E, IsAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t

/-- Definitional unfolding of `AlmostAutomorphic.IsAsymptoticallyAlmostAutomorphic`. -/
theorem isAsymptoticallyAlmostAutomorphic_def (f : ℝ → E) :
    IsAsymptoticallyAlmostAutomorphic f =
      (∃ g h : ℝ → E, IsAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t) := by
  rfl

/-- Characterization of `AlmostAutomorphic.IsAsymptoticallyAlmostAutomorphic`. -/
@[grind =] theorem isAsymptoticallyAlmostAutomorphic_iff {f : ℝ → E} :
    IsAsymptoticallyAlmostAutomorphic f ↔
      ∃ g h : ℝ → E, IsAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t := by
  rfl

/-- `f : ℝ → E` is asymptotically compact almost automorphic (`KAAA(ℝ⁺; E)`) if on `[0, ∞)` it
decomposes as `f t = g t + h t` with `g ∈ KAA(ℝ; E)` and `h ∈ C₀(ℝ⁺; E)`. -/
def IsAsymptoticallyCompactAlmostAutomorphic (f : ℝ → E) : Prop :=
  ∃ g h : ℝ → E, IsCompactAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t

/-- Definitional unfolding of `AlmostAutomorphic.IsAsymptoticallyCompactAlmostAutomorphic`. -/
theorem isAsymptoticallyCompactAlmostAutomorphic_def (f : ℝ → E) :
    IsAsymptoticallyCompactAlmostAutomorphic f = (∃ g h : ℝ → E,
      IsCompactAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t) := by rfl

/-- Characterization of `AlmostAutomorphic.IsAsymptoticallyCompactAlmostAutomorphic`. -/
@[grind =] theorem isAsymptoticallyCompactAlmostAutomorphic_iff {f : ℝ → E} :
    IsAsymptoticallyCompactAlmostAutomorphic f ↔ ∃ g h : ℝ → E,
      IsCompactAlmostAutomorphic g ∧ IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t := by rfl

/-- Parameterized map `f : ℝ → X → Y` is asymptotically almost automorphic on bounded subsets
(`AAA(ℝ⁺ × X; Y)`) if `f t x = g t x + h t x` on `[0, ∞) × X` with `g ∈ AA(ℝ × X; Y)` and
`h ∈ C₀(ℝ⁺ × X; Y)`. -/
def IsParamAsymptoticallyAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (f : ℝ → X → Y) : Prop :=
  ∃ g h : ℝ → X → Y, IsParamAlmostAutomorphic g ∧ IsParamVanishingAtTop h ∧
    ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x

/-- Definitional unfolding of `AlmostAutomorphic.IsParamAsymptoticallyAlmostAutomorphic`. -/
theorem isParamAsymptoticallyAlmostAutomorphic_def {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (f : ℝ → X → Y) : IsParamAsymptoticallyAlmostAutomorphic f =
      (∃ g h : ℝ → X → Y, IsParamAlmostAutomorphic g ∧ IsParamVanishingAtTop h ∧
        ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x) := by rfl

/-- Characterization of `AlmostAutomorphic.IsParamAsymptoticallyAlmostAutomorphic`. -/
@[grind =] theorem isParamAsymptoticallyAlmostAutomorphic_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y} :
    IsParamAsymptoticallyAlmostAutomorphic f ↔ ∃ g h : ℝ → X → Y, IsParamAlmostAutomorphic g ∧
      IsParamVanishingAtTop h ∧ ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x := by rfl

/-- Every almost automorphic function is asymptotically almost automorphic. -/
theorem IsAlmostAutomorphic.isAsymptoticallyAlmostAutomorphic {f : ℝ → E}
    (hf : IsAlmostAutomorphic f) : IsAsymptoticallyAlmostAutomorphic f :=
  ⟨f, 0, hf, isVanishingAtTop_zero, fun _ _ ↦ by simp⟩

/-- Every compact almost automorphic function is asymptotically compact almost automorphic. -/
theorem IsCompactAlmostAutomorphic.isAsymptoticallyCompactAlmostAutomorphic {f : ℝ → E}
    (hf : IsCompactAlmostAutomorphic f) : IsAsymptoticallyCompactAlmostAutomorphic f :=
  ⟨f, 0, hf, isVanishingAtTop_zero, fun _ _ ↦ by simp⟩

/-- Every `KAAA(ℝ⁺; E)` function belongs to `AAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyCompactAlmostAutomorphic.isAsymptoticallyAlmostAutomorphic {f : ℝ → E}
    (hf : IsAsymptoticallyCompactAlmostAutomorphic f) : IsAsymptoticallyAlmostAutomorphic f :=
  let ⟨g, h, hg, hh, hfg⟩ := hf; ⟨g, h, hg.isAlmostAutomorphic, hh, hfg⟩

/-- Every `C₀(ℝ⁺; E)` function is asymptotically compact almost automorphic. -/
theorem IsVanishingAtTop.isAsymptoticallyCompactAlmostAutomorphic {h : ℝ → E}
    (hh : IsVanishingAtTop h) : IsAsymptoticallyCompactAlmostAutomorphic h :=
  ⟨0, h, isCompactAlmostAutomorphic_const 0, hh, fun _ _ ↦ by simp⟩

/-- Every `C₀(ℝ⁺; E)` function is asymptotically almost automorphic. -/
theorem IsVanishingAtTop.isAsymptoticallyAlmostAutomorphic {h : ℝ → E}
    (hh : IsVanishingAtTop h) : IsAsymptoticallyAlmostAutomorphic h :=
  hh.isAsymptoticallyCompactAlmostAutomorphic.isAsymptoticallyAlmostAutomorphic

/-- Every constant function is asymptotically compact almost automorphic. -/
theorem isAsymptoticallyCompactAlmostAutomorphic_const (c : E) :
    IsAsymptoticallyCompactAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  (isCompactAlmostAutomorphic_const c).isAsymptoticallyCompactAlmostAutomorphic

/-- Every constant function is asymptotically almost automorphic. -/
theorem isAsymptoticallyAlmostAutomorphic_const (c : E) :
    IsAsymptoticallyAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  (isAlmostAutomorphic_const c).isAsymptoticallyAlmostAutomorphic

/-- Every asymptotically almost automorphic function is continuous on `[0, ∞)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.continuousOn_nonneg {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : ContinuousOn f (Set.Ici 0) :=
  let ⟨_, _, hg, hh, hfg⟩ := hf
  ((isAlmostAutomorphic_iff.mp hg).1.continuousOn.add hh.1).congr fun t ht ↦ hfg t ht

/-- Every asymptotically almost automorphic function is norm-bounded on `[0, ∞)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.exists_norm_le_nonneg {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := by
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  obtain ⟨Mh, hMh0, hMh⟩ := hh.exists_norm_le_nonneg
  refine ⟨max Mg 0 + Mh, add_nonneg (le_max_right Mg 0) hMh0, fun t ht ↦ ?_⟩
  rw [hfg t ht]
  exact (norm_add_le _ _).trans (add_le_add ((hMg _ ⟨t, rfl⟩).trans (le_max_left Mg 0)) (hMh t ht))

/-- Every asymptotically almost automorphic function has bounded image on `[0, ∞)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.isBounded_image_nonneg {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : Bornology.IsBounded (f '' Set.Ici 0) :=
  let ⟨M, _, hM⟩ := hf.exists_norm_le_nonneg
  isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hM t ht⟩

/-- Canonical bounded continuous function on `Set.Ici (0 : ℝ)` associated to `f ∈ AAA(ℝ⁺; E)`. -/
noncomputable def IsAsymptoticallyAlmostAutomorphic.toBCF {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : Set.Ici (0 : ℝ) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Set.Ici (0 : ℝ) ↦ f t.val)
    (hf.continuousOn_nonneg.comp_continuous continuous_subtypeVal Subtype.coe_prop)
    (Classical.choose hf.exists_norm_le_nonneg)
    (fun t ↦ (Classical.choose_spec hf.exists_norm_le_nonneg).2 t.val t.property)

@[simp] theorem IsAsymptoticallyAlmostAutomorphic.toBCF_apply {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) (t : Set.Ici (0 : ℝ)) : hf.toBCF t = f t.val := by
  rw [IsAsymptoticallyAlmostAutomorphic.toBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Pointwise sum of two `AAA(ℝ⁺; E)` functions belongs to `AAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.add {f₁ f₂ : ℝ → E}
    (hf₁ : IsAsymptoticallyAlmostAutomorphic f₁) (hf₂ : IsAsymptoticallyAlmostAutomorphic f₂) :
    IsAsymptoticallyAlmostAutomorphic (f₁ + f₂) :=
  let ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁; let ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, fun t ht ↦ by
    change f₁ t + f₂ t = g₁ t + g₂ t + (h₁ t + h₂ t); rw [e1 t ht, e2 t ht]; abel⟩

/-- Pointwise negation of an `AAA(ℝ⁺; E)` function belongs to `AAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.neg {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : IsAsymptoticallyAlmostAutomorphic (-f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨-g, -h, hg.neg, hh.neg, fun t ht ↦ by simp [hfg t ht, neg_add_rev, add_comm]⟩

/-- Pointwise difference of two `AAA(ℝ⁺; E)` functions belongs to `AAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.sub {f₁ f₂ : ℝ → E}
    (hf₁ : IsAsymptoticallyAlmostAutomorphic f₁) (hf₂ : IsAsymptoticallyAlmostAutomorphic f₂) :
    IsAsymptoticallyAlmostAutomorphic (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Scalar multiple of an `AAA(ℝ⁺; E)` function belongs to `AAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : ℝ → E} (hf : IsAsymptoticallyAlmostAutomorphic f) :
    IsAsymptoticallyAlmostAutomorphic (c • f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨c • g, c • h, hg.smul c, hh.smul c, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

/-- Pointwise sum of two `KAAA(ℝ⁺; E)` functions belongs to `KAAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyCompactAlmostAutomorphic.add {f₁ f₂ : ℝ → E}
    (hf₁ : IsAsymptoticallyCompactAlmostAutomorphic f₁)
    (hf₂ : IsAsymptoticallyCompactAlmostAutomorphic f₂) :
    IsAsymptoticallyCompactAlmostAutomorphic (f₁ + f₂) :=
  let ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁; let ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, fun t ht ↦ by
    change f₁ t + f₂ t = g₁ t + g₂ t + (h₁ t + h₂ t); rw [e1 t ht, e2 t ht]; abel⟩

/-- Pointwise negation of a `KAAA(ℝ⁺; E)` function belongs to `KAAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyCompactAlmostAutomorphic.neg {f : ℝ → E}
    (hf : IsAsymptoticallyCompactAlmostAutomorphic f) :
    IsAsymptoticallyCompactAlmostAutomorphic (-f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨-g, -h, hg.neg, hh.neg, fun t ht ↦ by simp [hfg t ht, neg_add_rev, add_comm]⟩

/-- Pointwise difference of two `KAAA(ℝ⁺; E)` functions belongs to `KAAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyCompactAlmostAutomorphic.sub {f₁ f₂ : ℝ → E}
    (hf₁ : IsAsymptoticallyCompactAlmostAutomorphic f₁)
    (hf₂ : IsAsymptoticallyCompactAlmostAutomorphic f₂) :
    IsAsymptoticallyCompactAlmostAutomorphic (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Scalar multiple of a `KAAA(ℝ⁺; E)` function belongs to `KAAA(ℝ⁺; E)`. -/
theorem IsAsymptoticallyCompactAlmostAutomorphic.smul {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] (c : 𝕜) {f : ℝ → E} (hf : IsAsymptoticallyCompactAlmostAutomorphic f) :
    IsAsymptoticallyCompactAlmostAutomorphic (c • f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨c • g, c • h, hg.smul c, hh.smul c, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

private lemma isAlmostAutomorphic_eval_of_isParam {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {g : ℝ → X → Y}
    (hg : IsParamAlmostAutomorphic g) (x : X) : IsAlmostAutomorphic (fun t ↦ g t x) := by
  refine isAlmostAutomorphic_iff.mpr
    ⟨(isParamAlmostAutomorphic_iff.mp hg).1.comp (continuous_id.prodMk continuous_const),
      fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, gtilde, hlim⟩ :=
    (isParamAlmostAutomorphic_iff.mp hg).2.2 {x} Bornology.isBounded_singleton s'
  exact ⟨φ, hφ, fun t ↦ gtilde t x, fun t ↦
    ⟨(hlim t).1.tendsto_at (mem_singleton x), (hlim t).2.tendsto_at (mem_singleton x)⟩⟩

/-- Evaluating a parameterized map in `AAA(ℝ⁺ × X; Y)` at `x : X` yields `AAA(ℝ⁺; Y)`. -/
theorem IsParamAsymptoticallyAlmostAutomorphic.eval {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {f : ℝ → X → Y} (hf : IsParamAsymptoticallyAlmostAutomorphic f)
    (x : X) : IsAsymptoticallyAlmostAutomorphic (fun t ↦ f t x) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨fun t ↦ g t x, fun t ↦ h t x, isAlmostAutomorphic_eval_of_isParam hg x, hh.eval x,
    fun t ht ↦ hfg t ht x⟩

end PredicatesAAA

section StructuralTheorems

variable {E : Type*} [NormedAddCommGroup E]

/-- An almost automorphic function that vanishes as `t → +∞` is identically zero on `ℝ`. -/
theorem IsAlmostAutomorphic.eq_zero_of_tendsto_atTop {g : ℝ → E}
    (hg : IsAlmostAutomorphic g) (htend : Tendsto g atTop (𝓝 0)) : g = 0 := by
  ext t
  obtain ⟨φ, hφ, gtilde, hlim⟩ := (isAlmostAutomorphic_iff.mp hg).2 (fun n : ℕ ↦ (n : ℝ))
  have hgt_zero : ∀ u : ℝ, gtilde u = 0 := fun u ↦ tendsto_nhds_unique (hlim u).1 <|
    htend.comp (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hback : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 (g t)) := by simpa [hgt_zero] using (hlim t).2
  exact tendsto_nhds_unique hback tendsto_const_nhds

/-- Uniqueness of the `AA(ℝ; E) ⊕ C₀(ℝ⁺; E)` decomposition: `g₁ = g₂` on `ℝ` and `h₁ = h₂`
on `[0, ∞)`. -/
theorem eq_of_isAlmostAutomorphic_add_isVanishingAtTop {g₁ g₂ h₁ h₂ : ℝ → E}
    (hg₁ : IsAlmostAutomorphic g₁) (hg₂ : IsAlmostAutomorphic g₂)
    (hh₁ : IsVanishingAtTop h₁) (hh₂ : IsVanishingAtTop h₂)
    (heq : ∀ t : ℝ, 0 ≤ t → g₁ t + h₁ t = g₂ t + h₂ t) :
    g₁ = g₂ ∧ ∀ t : ℝ, 0 ≤ t → h₁ t = h₂ t := by
  have hdiff : Tendsto (g₁ - g₂) atTop (𝓝 0) :=
    (by simpa using hh₂.2.sub hh₁.2 : Tendsto (fun t ↦ h₂ t - h₁ t) atTop (𝓝 0)).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (h₂ t), heq t ht, add_comm (g₂ t)])
  have hg : g₁ = g₂ := sub_eq_zero.mp ((hg₁.sub hg₂).eq_zero_of_tendsto_atTop hdiff)
  exact ⟨hg, fun t ht ↦ add_left_cancel (hg ▸ heq t ht)⟩

/-- Unique decomposition of `f ∈ AAA(ℝ⁺; E)` into `AA(ℝ; E)` and `C₀(ℝ⁺; E)` parts. -/
theorem existsUnique_decomposition_of_isAsymptoticallyAlmostAutomorphic {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : ∃! g : ℝ → E,
      IsAlmostAutomorphic g ∧ ∃ h : ℝ → E, IsVanishingAtTop h ∧ ∀ t ≥ 0, f t = g t + h t :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨g, ⟨hg, h, hh, hfg⟩, fun _ ⟨hg', _, hh', hfg'⟩ ↦
    (eq_of_isAlmostAutomorphic_add_isVanishingAtTop hg' hg hh' hh
      fun t ht ↦ by rw [← hfg' t ht, hfg t ht]).1⟩

/-- Uniqueness of the parameterized decomposition `AAA(ℝ⁺ × X; Y) = AA ⊕ C₀`. -/
theorem eq_of_isParamAlmostAutomorphic_add_isParamVanishingAtTop {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {g₁ g₂ h₁ h₂ : ℝ → X → Y}
    (hg₁ : IsParamAlmostAutomorphic g₁) (hg₂ : IsParamAlmostAutomorphic g₂)
    (hh₁ : IsParamVanishingAtTop h₁) (hh₂ : IsParamVanishingAtTop h₂)
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ x : X, g₁ t x + h₁ t x = g₂ t x + h₂ t x) :
    g₁ = g₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : X, h₁ t x = h₂ t x := by
  have hpt : ∀ x : X, (fun t ↦ g₁ t x) = (fun t ↦ g₂ t x) ∧ ∀ t ≥ 0, h₁ t x = h₂ t x := fun x ↦
    eq_of_isAlmostAutomorphic_add_isVanishingAtTop (isAlmostAutomorphic_eval_of_isParam hg₁ x)
      (isAlmostAutomorphic_eval_of_isParam hg₂ x) (hh₁.eval x) (hh₂.eval x) fun t ht ↦ heq t ht x
  exact ⟨funext₂ fun t x ↦ congrFun (hpt x).1 t, fun t ht x ↦ (hpt x).2 t ht⟩

/-- Range inclusion for `AAA(ℝ⁺; E)`: `Set.range g ⊆ closure (f '' Set.Ici 0)`. -/
theorem range_subset_closure_image_nonneg_of_isAsymptoticallyAlmostAutomorphic {f g h : ℝ → E}
    (hg : IsAlmostAutomorphic g) (hh : IsVanishingAtTop h) (hfg : ∀ t ≥ 0, f t = g t + h t) :
    Set.range g ⊆ closure (f '' Set.Ici 0) := by
  rintro _ ⟨t₀, rfl⟩
  obtain ⟨φ, hφ, gtilde, hlim⟩ := (isAlmostAutomorphic_iff.mp hg).2 (fun n : ℕ ↦ (n : ℝ))
  refine isClosed_closure.mem_of_tendsto (hlim t₀).2 (Filter.Eventually.of_forall fun k ↦ ?_)
  have hshift : Tendsto (fun m : ℕ ↦ (t₀ - (φ k : ℝ)) + (φ m : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hsum : Tendsto (fun m : ℕ ↦ g ((t₀ - (φ k : ℝ)) + φ m) + h ((t₀ - (φ k : ℝ)) + φ m))
      atTop (𝓝 (gtilde (t₀ - (φ k : ℝ)))) := by
    simpa using (hlim (t₀ - (φ k : ℝ))).1.add (hh.2.comp hshift)
  refine mem_closure_of_tendsto
    (hsum.congr' (by filter_upwards [hshift.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
                     exact (hfg _ hm).symm)) ?_
  filter_upwards [hshift.eventually (eventually_ge_atTop (0 : ℝ))] with m hm; exact ⟨_, hm, rfl⟩

private lemma tendsto_subseq_of_dist_inv_lt {a y : ℕ → E} {z : E} {ψ : ℕ → ℕ}
    (hdist : ∀ n : ℕ, dist (a n) (y n) < 1 / ((n : ℝ) + 1)) (hψ : StrictMono ψ)
    (halim : Tendsto (fun n ↦ a (ψ n)) atTop (𝓝 z)) : Tendsto (fun n ↦ y (ψ n)) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp halim (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : (N₁ : ℝ) ≤ (ψ n : ℝ) := by
    exact_mod_cast ((le_max_left N₁ N₂).trans hn).trans (hψ.id_le n)
  have hinv : 1 / ((ψ n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by gcongr
  have hd1 : dist (y (ψ n)) (a (ψ n)) < ε / 2 := by
    rw [dist_comm]; exact (hdist (ψ n)).trans (hinv.trans_lt hN₁)
  exact (dist_triangle (y (ψ n)) (a (ψ n)) z).trans_lt
    ((add_lt_add hd1 (hN₂ n ((le_max_right N₁ N₂).trans hn))).trans_eq (add_halves ε))

/-- Every asymptotically almost automorphic function has relatively compact range on `[0, ∞)`. -/
theorem IsAsymptoticallyAlmostAutomorphic.isCompact_closure_image_nonneg {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : IsCompact (closure (f '' Set.Ici 0)) := by
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  have hcont : ContinuousOn f (Set.Ici 0) :=
    ((isAlmostAutomorphic_iff.mp hg).1.continuousOn.add hh.1).congr fun t ht ↦ hfg t ht
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  have hdist : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ dist (f t) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨t, ht, rfl⟩, hzt⟩ :=
      Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨t, ht, by simpa [dist_comm] using hzt⟩
  choose t ht0 hty using hdist
  by_cases htop : Tendsto t atTop atTop
  · obtain ⟨z, _, φ, hφ, hz⟩ := hg.isCompact_closure_range.isSeqCompact
      (fun n ↦ subset_closure ⟨t n, rfl⟩)
    have hsum : Tendsto (fun n ↦ g (t (φ n)) + h (t (φ n))) atTop (𝓝 z) := by
      simpa using hz.add ((hh.2.comp htop).comp hφ.tendsto_atTop)
    have hflim : Tendsto (fun n ↦ f (t (φ n))) atTop (𝓝 z) :=
      hsum.congr fun n ↦ (hfg (t (φ n)) (ht0 (φ n))).symm
    exact ⟨z, mem_closure_of_tendsto hflim
      (Filter.Eventually.of_forall fun n ↦ ⟨t (φ n), ht0 (φ n), rfl⟩),
      φ, hφ, tendsto_subseq_of_dist_inv_lt (a := fun n ↦ f (t n)) (ψ := φ) hty hφ hflim⟩
  · rw [Filter.tendsto_atTop] at htop; push Not at htop
    obtain ⟨B, hB⟩ := htop
    obtain ⟨φ, hφ, hφB⟩ := Filter.extraction_of_frequently_atTop hB
    obtain ⟨t₀, ht₀, ψ, hψ, htψ⟩ :=
      isCompact_Icc.isSeqCompact (fun n ↦ ⟨ht0 (φ n), le_of_lt (hφB n)⟩)
    have hflim : Tendsto (fun n ↦ f (t (φ (ψ n)))) atTop (𝓝 (f t₀)) :=
      (hcont t₀ ht₀.1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htψ, Filter.Eventually.of_forall fun n ↦ ht0 _⟩)
    exact ⟨f t₀, subset_closure ⟨t₀, ht₀.1, rfl⟩, φ ∘ ψ, hφ.comp hψ,
      tendsto_subseq_of_dist_inv_lt (a := fun n ↦ f (t n)) (ψ := φ ∘ ψ) hty (hφ.comp hψ) hflim⟩

/-- Every `h ∈ C₀(ℝ⁺; E)` has relatively compact image on `[0, ∞)`. -/
theorem IsVanishingAtTop.isCompact_closure_image_nonneg {h : ℝ → E} (hh : IsVanishingAtTop h) :
    IsCompact (closure (h '' Set.Ici 0)) :=
  hh.isAsymptoticallyAlmostAutomorphic.isCompact_closure_image_nonneg

end StructuralTheorems

section BanachStructureAAA

section NormBounds

/-- Canonical topological embedding `Set.Ici (0 : ℝ) → ℝ`. -/
def nonnegInclusion : C(Set.Ici (0 : ℝ), ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

private lemma norm_le_norm_compContinuous_add {E : Type*} [NormedAddCommGroup E]
    {g : ℝ →ᵇ E} (hg : IsAlmostAutomorphic (g : ℝ → E)) {h : Set.Ici (0 : ℝ) →ᵇ E}
    (hh : Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0)) :
    ‖g‖ ≤ ‖g.compContinuous nonnegInclusion + h‖ := by
  let f' : Set.Ici (0 : ℝ) →ᵇ E := g.compContinuous nonnegInclusion + h
  let hExt : ℝ → E := fun t ↦ h ⟨max t 0, le_max_right t 0⟩
  have hhExt : IsVanishingAtTop hExt :=
    ⟨(h.continuous.comp
      (Continuous.subtype_mk (continuous_id.max continuous_const) _)).continuousOn,
      tendsto_Ici_zero_atTop_iff.mp
        (hh.congr fun t ↦ congrArg h (Subtype.ext (max_eq_left t.property).symm))⟩
  have hsub := range_subset_closure_image_nonneg_of_isAsymptoticallyAlmostAutomorphic
    (f := (g : ℝ → E) + hExt) (g := (g : ℝ → E)) (h := hExt) hg hhExt fun _ _ ↦ rfl
  have him : ((g : ℝ → E) + hExt) '' Set.Ici 0 ⊆ Metric.closedBall (0 : E) ‖f'‖ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have heq : ((g : ℝ → E) + hExt) t = f' ⟨t, ht⟩ := by
      simp [f', hExt, nonnegInclusion, max_eq_left ht]
    rw [heq]; exact f'.norm_coe_le_norm ⟨t, ht⟩
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f')).mpr fun t ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using
    closure_minimal him Metric.isClosed_closedBall (hsub ⟨t, rfl⟩)

/-- Continuous linear restriction from `ℝ →ᵇ E` to `Set.Ici (0 : ℝ) →ᵇ E`. -/
noncomputable def restrictNonneg (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : (ℝ →ᵇ E) →L[𝕜] (Set.Ici (0 : ℝ) →ᵇ E) :=
  BoundedContinuousFunction.compContinuousCLM E 𝕜 nonnegInclusion

section RestrictAPI

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp] theorem restrictNonneg_apply (g : ℝ →ᵇ E) (t : Set.Ici (0 : ℝ)) :
    restrictNonneg 𝕜 E g t = g t.val := by rfl

/-- Restriction from `ℝ →ᵇ E` to `Set.Ici (0 : ℝ) →ᵇ E` is norm-nonincreasing. -/
theorem norm_restrictNonneg_le (g : ℝ →ᵇ E) : ‖restrictNonneg 𝕜 E g‖ ≤ ‖g‖ :=
  BoundedContinuousFunction.norm_compContinuous_le g nonnegInclusion

/-- Norm dominance of the almost automorphic component: `‖g‖_∞ ≤ ‖g|_{ℝ⁺} + h‖_∞`. -/
theorem norm_le_norm_restrictNonneg_add {g : ℝ →ᵇ E} (hg : IsAlmostAutomorphic (g : ℝ → E))
    {h : Set.Ici (0 : ℝ) →ᵇ E} (hh : h ∈ vanishingAtTopSubmodule 𝕜 E) :
    ‖g‖ ≤ ‖restrictNonneg 𝕜 E g + h‖ :=
  norm_le_norm_compContinuous_add hg ((mem_vanishingAtTopSubmodule h).mp hh)

/-- Restriction from `ℝ →ᵇ E` to `Set.Ici (0 : ℝ) →ᵇ E` is isometric on `AA(ℝ; E)`. -/
theorem norm_restrictNonneg_eq_of_isAlmostAutomorphic {g : ℝ →ᵇ E}
    (hg : IsAlmostAutomorphic (g : ℝ → E)) : ‖restrictNonneg 𝕜 E g‖ = ‖g‖ :=
  le_antisymm (norm_restrictNonneg_le g) <| by
    simpa using norm_le_norm_restrictNonneg_add hg (vanishingAtTopSubmodule 𝕜 E).zero_mem

/-- Norm bound `‖h‖_∞ ≤ 2 ‖g|_{ℝ⁺} + h‖_∞` on the `C₀(ℝ⁺; E)` component. -/
theorem norm_vanishing_le_two_mul_norm_restrictNonneg_add {g : ℝ →ᵇ E}
    (hg : IsAlmostAutomorphic (g : ℝ → E)) {h : Set.Ici (0 : ℝ) →ᵇ E}
    (hh : h ∈ vanishingAtTopSubmodule 𝕜 E) : ‖h‖ ≤ 2 * ‖restrictNonneg 𝕜 E g + h‖ := by
  have hg_le := norm_le_norm_restrictNonneg_add hg hh
  have hsub : ‖h‖ ≤ ‖restrictNonneg 𝕜 E g + h‖ + ‖restrictNonneg 𝕜 E g‖ :=
    calc ‖h‖ = ‖restrictNonneg 𝕜 E g + h - restrictNonneg 𝕜 E g‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖restrictNonneg 𝕜 E g + h‖ + ‖restrictNonneg 𝕜 E g‖ := norm_sub_le _ _
  linarith [norm_restrictNonneg_le (𝕜 := 𝕜) g]

/-- Equivalent split-norm inequality `‖g‖_∞ + ‖h‖_∞ ≤ 3 ‖g|_{ℝ⁺} + h‖_∞`. -/
theorem norm_add_norm_le_three_mul_norm_restrictNonneg_add {g : ℝ →ᵇ E}
    (hg : IsAlmostAutomorphic (g : ℝ → E)) {h : Set.Ici (0 : ℝ) →ᵇ E}
    (hh : h ∈ vanishingAtTopSubmodule 𝕜 E) : ‖g‖ + ‖h‖ ≤ 3 * ‖restrictNonneg 𝕜 E g + h‖ := by
  linarith [norm_le_norm_restrictNonneg_add hg hh,
    norm_vanishing_le_two_mul_norm_restrictNonneg_add hg hh]

/-- Triangle-inequality bound `‖g|_{ℝ⁺} + h‖_∞ ≤ ‖g‖_∞ + ‖h‖_∞`. -/
theorem norm_restrictNonneg_add_le (g : ℝ →ᵇ E) (h : Set.Ici (0 : ℝ) →ᵇ E) :
    ‖restrictNonneg 𝕜 E g + h‖ ≤ ‖g‖ + ‖h‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_restrictNonneg_le g) _)

end RestrictAPI

/-- Supremum-norm bounds for `f = g + h` on `[0, ∞)` with `g ∈ AA(ℝ; E)` and `h ∈ C₀(ℝ⁺; E)`. -/
theorem iSup_norm_decomposition_bounds {E : Type*} [NormedAddCommGroup E] {f g h : ℝ → E}
    (hg : IsAlmostAutomorphic g) (hh : IsVanishingAtTop h) (hfg : ∀ t ≥ 0, f t = g t + h t) :
    (⨆ t : ℝ, ‖g t‖) ≤ (⨆ t : Set.Ici (0 : ℝ), ‖f t.val‖) ∧
      (⨆ t : Set.Ici (0 : ℝ), ‖h t.val‖) ≤ 2 * (⨆ t : Set.Ici (0 : ℝ), ‖f t.val‖) ∧
      (⨆ t : ℝ, ‖g t‖) + (⨆ t : Set.Ici (0 : ℝ), ‖h t.val‖) ≤
        3 * (⨆ t : Set.Ici (0 : ℝ), ‖f t.val‖) := by
  have hf : IsAsymptoticallyAlmostAutomorphic f := ⟨g, h, hg, hh, hfg⟩
  have hgaa : IsAlmostAutomorphic (hg.toBCF : ℝ → E) := by
    have hcoe : (hg.toBCF : ℝ → E) = g := funext hg.toBCF_apply; rwa [hcoe]
  have hhc0 : Tendsto (hh.toBCF : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) := by
    have hcoe : (hh.toBCF : Set.Ici (0 : ℝ) → E) = fun t ↦ h t.val := funext hh.toBCF_apply
    rw [hcoe]; exact tendsto_Ici_zero_atTop_iff.mpr hh.2
  have hfeq : hg.toBCF.compContinuous nonnegInclusion + hh.toBCF = hf.toBCF := by
    ext t; simp [nonnegInclusion, hfg t.val t.property]
  have h1 : ‖hg.toBCF‖ ≤ ‖hf.toBCF‖ := by
    rw [← hfeq]; exact norm_le_norm_compContinuous_add hgaa hhc0
  have hcomp := BoundedContinuousFunction.norm_compContinuous_le hg.toBCF nonnegInclusion
  have hsub : ‖hh.toBCF‖ ≤ ‖hf.toBCF‖ + ‖hg.toBCF.compContinuous nonnegInclusion‖ := by
    rw [show hh.toBCF = hf.toBCF - hg.toBCF.compContinuous nonnegInclusion by
      rw [← hfeq, add_sub_cancel_left]]
    exact norm_sub_le _ _
  have h2 : ‖hh.toBCF‖ ≤ 2 * ‖hf.toBCF‖ := by linarith
  have h3 : ‖hg.toBCF‖ + ‖hh.toBCF‖ ≤ 3 * ‖hf.toBCF‖ := by linarith
  simp only [BoundedContinuousFunction.norm_eq_iSup_norm, IsAlmostAutomorphic.toBCF_apply,
    IsVanishingAtTop.toBCF_apply, IsAsymptoticallyAlmostAutomorphic.toBCF_apply] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end NormBounds

section AAASubmodules

private lemma isClosed_compContinuous_add_vanishing {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {S : Set (ℝ →ᵇ E)} (hS_cl : IsClosed S)
    (hS_sub : ∀ {g₁ g₂ : ℝ →ᵇ E}, g₁ ∈ S → g₂ ∈ S → g₁ - g₂ ∈ S)
    (hS_aa : ∀ g ∈ S, IsAlmostAutomorphic (g : ℝ → E)) :
    IsClosed {f : Set.Ici (0 : ℝ) →ᵇ E | ∃ g ∈ S, ∃ h : Set.Ici (0 : ℝ) →ᵇ E,
      Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧
        f = g.compContinuous nonnegInclusion + h} := by
  refine isSeqClosed_iff_isClosed.mp fun u f hu hlim ↦ ?_
  choose g hgS h hh hu_eq using hu
  have hdiff_fn : ∀ m n : ℕ, u m - u n = (g m - g n).compContinuous nonnegInclusion + (h m - h n) :=
    fun m n ↦ by rw [hu_eq m, hu_eq n]; ext t; simp [nonnegInclusion]; abel
  have hgle_fn : ∀ m n : ℕ, ‖g m - g n‖ ≤ ‖u m - u n‖ := fun m n ↦ by
    have hht : Tendsto ((h m - h n : Set.Ici (0 : ℝ) →ᵇ E) : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) := by
      change Tendsto (fun t ↦ h m t - h n t) atTop (𝓝 0); simpa using (hh m).sub (hh n)
    rw [hdiff_fn m n]
    exact norm_le_norm_compContinuous_add (hS_aa _ (hS_sub (hgS m) (hgS n))) hht
  have hg_cauchy : CauchySeq g := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]; exact (hgle_fn m n).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  have hh_cauchy : CauchySeq h := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hcomp := BoundedContinuousFunction.norm_compContinuous_le (g m - g n) nonnegInclusion
    have hsub : ‖h m - h n‖ ≤ ‖u m - u n‖ + ‖(g m - g n).compContinuous nonnegInclusion‖ := by
      rw [show h m - h n = (u m - u n) - (g m - g n).compContinuous nonnegInclusion by
        rw [hdiff_fn m n, add_sub_cancel_left]]
      exact norm_sub_le _ _
    have hhle : ‖h m - h n‖ ≤ 2 * ‖u m - u n‖ := by linarith [hgle_fn m n]
    rw [← dist_eq_norm, ← dist_eq_norm] at hhle; linarith [hN m hm n hn]
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  obtain ⟨h₀, hh₀⟩ := cauchySeq_tendsto_of_complete hh_cauchy
  have hsum := ((BoundedContinuousFunction.lipschitz_compContinuous
    nonnegInclusion).continuous.continuousAt.tendsto.comp hg₀).add hh₀
  exact ⟨g₀, hS_cl.mem_of_tendsto hg₀ (Filter.Eventually.of_forall hgS), h₀,
    isClosed_setOf_vanishingAtTop.mem_of_tendsto hh₀ (Filter.Eventually.of_forall hh),
    tendsto_nhds_unique (hlim.congr fun n ↦ hu_eq n) hsum⟩

/-- Closedness of `AAA(ℝ⁺; E)` in `Set.Ici (0 : ℝ) →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_asymptoticallyAlmostAutomorphic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {f : Set.Ici (0 : ℝ) →ᵇ E |
      ∃ g : ℝ →ᵇ E, IsAlmostAutomorphic (g : ℝ → E) ∧
        ∃ h : Set.Ici (0 : ℝ) →ᵇ E, Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧
          f = g.compContinuous nonnegInclusion + h} :=
  isClosed_compContinuous_add_vanishing isClosed_setOf_isAlmostAutomorphic
    (fun h₁ h₂ ↦ h₁.sub h₂) (fun _ h ↦ h)

/-- Closedness of `KAAA(ℝ⁺; E)` in `Set.Ici (0 : ℝ) →ᵇ E` when `E` is complete. -/
theorem isClosed_setOf_asymptoticallyCompactAlmostAutomorphic {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : IsClosed {f : Set.Ici (0 : ℝ) →ᵇ E |
      ∃ g : ℝ →ᵇ E, IsCompactAlmostAutomorphic (g : ℝ → E) ∧
        ∃ h : Set.Ici (0 : ℝ) →ᵇ E, Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧
          f = g.compContinuous nonnegInclusion + h} :=
  isClosed_compContinuous_add_vanishing isClosed_setOf_isCompactAlmostAutomorphic
    (fun h₁ h₂ ↦ h₁.sub h₂) (fun _ h ↦ h.isAlmostAutomorphic)

private def mkAAASubmodule (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : (ℝ →ᵇ E) → Prop) (h0 : P 0) (hadd : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ + g₂))
    (hsmul : ∀ (c : 𝕜) {g}, P g → P (c • g)) (hcl : IsClosed {f : Set.Ici (0 : ℝ) →ᵇ E |
      ∃ g : ℝ →ᵇ E, P g ∧ ∃ h : Set.Ici (0 : ℝ) →ᵇ E,
        Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧
          f = g.compContinuous nonnegInclusion + h}) :
    ClosedSubmodule 𝕜 (Set.Ici (0 : ℝ) →ᵇ E) where
  carrier := {f : Set.Ici (0 : ℝ) →ᵇ E | ∃ g : ℝ →ᵇ E, P g ∧
    ∃ h : Set.Ici (0 : ℝ) →ᵇ E, Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧
      f = g.compContinuous nonnegInclusion + h}
  zero_mem' := ⟨0, h0, 0, tendsto_const_nhds, by ext t; simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
    refine ⟨g₁ + g₂, hadd hg₁ hg₂, h₁ + h₂,
      by change Tendsto (fun t ↦ h₁ t + h₂ t) atTop (𝓝 0); simpa using hh₁.add hh₂, ?_⟩
    ext t; simp [nonnegInclusion]; abel
  smul_mem' := by
    rintro c _ ⟨g, hg, h, hh, rfl⟩
    refine ⟨c • g, hsmul c hg, c • h,
      by change Tendsto (fun t ↦ c • h t) atTop (𝓝 0); simpa using hh.const_smul c, ?_⟩
    ext t; simp [nonnegInclusion, smul_add]
  isClosed' := hcl

private lemma mem_mkAAASubmodule_iff {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {P : (ℝ →ᵇ E) → Prop} {S : ClosedSubmodule 𝕜 (ℝ →ᵇ E)}
    (h0 hadd hsmul hcl) (hS : ∀ g : ℝ →ᵇ E, g ∈ S ↔ P g) (f : Set.Ici (0 : ℝ) →ᵇ E) :
    f ∈ mkAAASubmodule 𝕜 E P h0 hadd hsmul hcl ↔
      ∃ g ∈ S, ∃ h ∈ vanishingAtTopSubmodule 𝕜 E, f = restrictNonneg 𝕜 E g + h := by
  change (∃ g : ℝ →ᵇ E, P g ∧ ∃ h : Set.Ici (0 : ℝ) →ᵇ E,
    Tendsto (h : Set.Ici (0 : ℝ) → E) atTop (𝓝 0) ∧ f = g.compContinuous nonnegInclusion + h) ↔ _
  simp only [hS, mem_vanishingAtTopSubmodule]
  constructor <;> rintro ⟨g, hg, h, hh, hf⟩ <;> refine ⟨g, hg, h, hh, ?_⟩ <;>
    ext t <;> simpa [nonnegInclusion] using BoundedContinuousFunction.ext_iff.mp hf t

/-- Closed submodule (Banach space when `E` is complete) `AAA(ℝ⁺; E)` inside `Ici 0 →ᵇ E`. -/
def asymptoticallyAlmostAutomorphicSubmodule (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    ClosedSubmodule 𝕜 (Set.Ici (0 : ℝ) →ᵇ E) :=
  mkAAASubmodule 𝕜 E (fun g ↦ IsAlmostAutomorphic (g : ℝ → E)) (isAlmostAutomorphic_const 0)
    (fun h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c) isClosed_setOf_asymptoticallyAlmostAutomorphic

/-- Closed submodule (Banach space when `E` is complete) `KAAA(ℝ⁺; E)` inside `Ici 0 →ᵇ E`. -/
def asymptoticallyCompactAlmostAutomorphicSubmodule (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    ClosedSubmodule 𝕜 (Set.Ici (0 : ℝ) →ᵇ E) :=
  mkAAASubmodule 𝕜 E (fun g ↦ IsCompactAlmostAutomorphic (g : ℝ → E))
    (isCompactAlmostAutomorphic_const 0) (fun h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
    isClosed_setOf_asymptoticallyCompactAlmostAutomorphic

section AAASubmoduleAPI

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Membership characterization for `AlmostAutomorphic.asymptoticallyAlmostAutomorphicSubmodule`. -/
theorem mem_asymptoticallyAlmostAutomorphicSubmodule (f : Set.Ici (0 : ℝ) →ᵇ E) :
    f ∈ asymptoticallyAlmostAutomorphicSubmodule 𝕜 E ↔ ∃ g ∈ almostAutomorphicSubmodule 𝕜 E,
      ∃ h ∈ vanishingAtTopSubmodule 𝕜 E, f = restrictNonneg 𝕜 E g + h :=
  mem_mkAAASubmodule_iff _ _ _ _ mem_almostAutomorphicSubmodule f

/-- Membership in `asymptoticallyAlmostAutomorphicSubmodule` coincides with
`IsAsymptoticallyAlmostAutomorphic` on the constant extension to `ℝ`. -/
theorem mem_asymptoticallyAlmostAutomorphicSubmodule_iff (f : Set.Ici (0 : ℝ) →ᵇ E) :
    f ∈ asymptoticallyAlmostAutomorphicSubmodule 𝕜 E ↔
      IsAsymptoticallyAlmostAutomorphic (fun t : ℝ ↦ f ⟨max t 0, le_max_right t 0⟩) := by
  rw [mem_asymptoticallyAlmostAutomorphicSubmodule]
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact ⟨(g : ℝ → E), fun t ↦ h ⟨max t 0, le_max_right t 0⟩,
      (mem_almostAutomorphicSubmodule g).mp hg,
      isVanishingAtTop_of_mem_vanishingAtTopSubmodule hh, fun t ht ↦ by simp [max_eq_left ht]⟩
  · rintro ⟨g, h, hg, hh, hfg⟩
    have hgaa : IsAlmostAutomorphic (hg.toBCF : ℝ → E) := by
      have hcoe : (hg.toBCF : ℝ → E) = g := funext hg.toBCF_apply; rwa [hcoe]
    refine ⟨hg.toBCF, (mem_almostAutomorphicSubmodule _).mpr hgaa,
      hh.toBCF, hh.toBCF_mem_vanishingAtTopSubmodule, ?_⟩
    ext t; simpa [max_eq_left t.property] using hfg t.val t.property

/-- Canonical representative `hf.toBCF` lies in `asymptoticallyAlmostAutomorphicSubmodule`. -/
theorem IsAsymptoticallyAlmostAutomorphic.toBCF_mem_asymptoticallyAlmostAutomorphicSubmodule
    {f : ℝ → E} (hf : IsAsymptoticallyAlmostAutomorphic f) :
    hf.toBCF ∈ asymptoticallyAlmostAutomorphicSubmodule 𝕜 E := by
  have ⟨g, h, hg, hh, hfg⟩ := hf
  have hgaa : IsAlmostAutomorphic (hg.toBCF : ℝ → E) := by
    have hcoe : (hg.toBCF : ℝ → E) = g := funext hg.toBCF_apply; rwa [hcoe]
  rw [mem_asymptoticallyAlmostAutomorphicSubmodule]
  refine ⟨hg.toBCF, (mem_almostAutomorphicSubmodule _).mpr hgaa,
    hh.toBCF, hh.toBCF_mem_vanishingAtTopSubmodule, ?_⟩
  ext t; rw [FunLike.coe_add, Pi.add_apply, restrictNonneg_apply, hf.toBCF_apply,
    hg.toBCF_apply, hh.toBCF_apply]; exact hfg t.val t.property

/-- Membership characterization for `asymptoticallyCompactAlmostAutomorphicSubmodule`. -/
theorem mem_asymptoticallyCompactAlmostAutomorphicSubmodule (f : Set.Ici (0 : ℝ) →ᵇ E) :
    f ∈ asymptoticallyCompactAlmostAutomorphicSubmodule 𝕜 E ↔
      ∃ g ∈ compactAlmostAutomorphicSubmodule 𝕜 E, ∃ h ∈ vanishingAtTopSubmodule 𝕜 E,
        f = restrictNonneg 𝕜 E g + h :=
  mem_mkAAASubmodule_iff _ _ _ _ mem_compactAlmostAutomorphicSubmodule f

end AAASubmoduleAPI

/-- `KAAA(ℝ⁺; E)` is a closed submodule of `AAA(ℝ⁺; E)`. -/
theorem asymptoticallyCompactAlmostAutomorphicSubmodule_le_asymptoticallyAlmostAutomorphicSubmodule
    (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    asymptoticallyCompactAlmostAutomorphicSubmodule 𝕜 E ≤
      asymptoticallyAlmostAutomorphicSubmodule 𝕜 E := fun f hf ↦ by
  obtain ⟨g, hg, h, hh, hfg⟩ := (mem_asymptoticallyCompactAlmostAutomorphicSubmodule f).mp hf
  exact (mem_asymptoticallyAlmostAutomorphicSubmodule f).mpr
    ⟨g, compactAlmostAutomorphicSubmodule_le_almostAutomorphicSubmodule 𝕜 E hg, h, hh, hfg⟩

/-- `C₀(ℝ⁺; E)` is a closed submodule of `AAA(ℝ⁺; E)`. -/
theorem vanishingAtTopSubmodule_le_asymptoticallyAlmostAutomorphicSubmodule (𝕜 E : Type*)
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    vanishingAtTopSubmodule 𝕜 E ≤ asymptoticallyAlmostAutomorphicSubmodule 𝕜 E := fun h hh ↦
  (mem_asymptoticallyAlmostAutomorphicSubmodule _).mpr
    ⟨0, (almostAutomorphicSubmodule 𝕜 E).zero_mem, h, hh, by simp⟩

end AAASubmodules

section DirectSumAndNormEquivalence

variable (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Direct-sum topological linear isomorphism `AA(ℝ; E) ⊕ C₀(ℝ⁺; E) ≃L[𝕜] AAA(ℝ⁺; E)`. -/
noncomputable def aaDecompEquiv :
    (almostAutomorphicSubmodule 𝕜 E × vanishingAtTopSubmodule 𝕜 E) ≃L[𝕜]
      asymptoticallyAlmostAutomorphicSubmodule 𝕜 E :=
  let lm : (almostAutomorphicSubmodule 𝕜 E × vanishingAtTopSubmodule 𝕜 E) →ₗ[𝕜]
      asymptoticallyAlmostAutomorphicSubmodule 𝕜 E :=
    { toFun := fun p ↦ ⟨restrictNonneg 𝕜 E (p.1 : ℝ →ᵇ E) + (p.2 : Set.Ici (0 : ℝ) →ᵇ E),
        (mem_asymptoticallyAlmostAutomorphicSubmodule _).mpr ⟨p.1, p.1.property, p.2, p.2.property,
          rfl⟩⟩
      map_add' := fun _ _ ↦ by ext t; simp; abel
      map_smul' := fun _ _ ↦ by ext t; simp [smul_add] }
  let e : (almostAutomorphicSubmodule 𝕜 E × vanishingAtTopSubmodule 𝕜 E) ≃ₗ[𝕜]
      asymptoticallyAlmostAutomorphicSubmodule 𝕜 E :=
    LinearEquiv.ofBijective lm ⟨fun p q hpq ↦ by
      have hsum : restrictNonneg 𝕜 E (p.1 : ℝ →ᵇ E) + (p.2 : Set.Ici (0 : ℝ) →ᵇ E) =
          restrictNonneg 𝕜 E (q.1 : ℝ →ᵇ E) + (q.2 : Set.Ici (0 : ℝ) →ᵇ E) :=
        congrArg Subtype.val hpq
      obtain ⟨hg, hh⟩ := eq_of_isAlmostAutomorphic_add_isVanishingAtTop
        ((mem_almostAutomorphicSubmodule _).mp p.1.property)
        ((mem_almostAutomorphicSubmodule _).mp q.1.property)
        (isVanishingAtTop_of_mem_vanishingAtTopSubmodule p.2.property)
        (isVanishingAtTop_of_mem_vanishingAtTopSubmodule q.2.property) fun t ht ↦ by
          simpa [max_eq_left ht] using BoundedContinuousFunction.ext_iff.mp hsum ⟨t, ht⟩
      ext x
      · exact congrFun hg x
      · simpa [max_eq_left x.property] using hh x.val x.property,
      fun f ↦ let ⟨g, hg, h, hh, hfg⟩ :=
        (mem_asymptoticallyAlmostAutomorphicSubmodule _).mp f.property
        ⟨(⟨g, hg⟩, ⟨h, hh⟩), Subtype.ext hfg.symm⟩⟩
  { toLinearEquiv := e
    continuous_toFun := AddMonoidHomClass.continuous_of_bound e.toLinearMap 2 fun p ↦
      calc ‖(e p : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E)‖
          = ‖restrictNonneg 𝕜 E (p.1 : ℝ →ᵇ E) + (p.2 : Set.Ici (0 : ℝ) →ᵇ E)‖ := rfl
        _ ≤ ‖(p.1 : ℝ →ᵇ E)‖ + ‖(p.2 : Set.Ici (0 : ℝ) →ᵇ E)‖ :=
            norm_restrictNonneg_add_le (𝕜 := 𝕜) _ _
        _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖p.1‖ ‖p.2‖ := (two_mul _).symm
    continuous_invFun := AddMonoidHomClass.continuous_of_bound e.symm.toLinearMap 2 fun f ↦ by
      have hsum : (f : Set.Ici (0 : ℝ) →ᵇ E) =
          restrictNonneg 𝕜 E ((e.symm f).1 : ℝ →ᵇ E) + ((e.symm f).2 : Set.Ici (0 : ℝ) →ᵇ E) :=
        congrArg Subtype.val (e.apply_symm_apply f).symm
      have hg_aa := (mem_almostAutomorphicSubmodule _).mp (e.symm f).1.property
      have h1 : ‖(e.symm f).1‖ ≤ ‖f‖ := by
        change ‖((e.symm f).1 : ℝ →ᵇ E)‖ ≤ ‖(f : Set.Ici (0 : ℝ) →ᵇ E)‖
        rw [hsum]; exact norm_le_norm_restrictNonneg_add hg_aa (e.symm f).2.property
      have h2 : ‖(e.symm f).2‖ ≤ 2 * ‖f‖ := by
        change ‖((e.symm f).2 : Set.Ici (0 : ℝ) →ᵇ E)‖ ≤ 2 * ‖(f : Set.Ici (0 : ℝ) →ᵇ E)‖
        rw [hsum]; exact norm_vanishing_le_two_mul_norm_restrictNonneg_add hg_aa
          (e.symm f).2.property
      exact max_le (h1.trans (le_mul_of_one_le_left (norm_nonneg f) one_le_two)) h2 }

@[simp] theorem aaDecompEquiv_apply
    (p : almostAutomorphicSubmodule 𝕜 E × vanishingAtTopSubmodule 𝕜 E) :
    ((aaDecompEquiv 𝕜 E p : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
      Set.Ici (0 : ℝ) →ᵇ E) = restrictNonneg 𝕜 E (p.1 : ℝ →ᵇ E) + (p.2 : Set.Ici (0 : ℝ) →ᵇ E) := by
  rfl

/-- Canonical continuous linear projection from `AAA(ℝ⁺; E)` onto `AA(ℝ; E)`. -/
noncomputable def aaPart :
    asymptoticallyAlmostAutomorphicSubmodule 𝕜 E →L[𝕜] almostAutomorphicSubmodule 𝕜 E :=
  (ContinuousLinearMap.fst 𝕜 _ _).comp (aaDecompEquiv 𝕜 E).symm.toContinuousLinearMap

/-- Canonical continuous linear projection from `AAA(ℝ⁺; E)` onto `C₀(ℝ⁺; E)`. -/
noncomputable def vanishingPart :
    asymptoticallyAlmostAutomorphicSubmodule 𝕜 E →L[𝕜] vanishingAtTopSubmodule 𝕜 E :=
  (ContinuousLinearMap.snd 𝕜 _ _).comp (aaDecompEquiv 𝕜 E).symm.toContinuousLinearMap

@[simp] theorem restrictNonneg_aaPart_add_vanishingPart
    (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    restrictNonneg 𝕜 E (aaPart 𝕜 E f : ℝ →ᵇ E) +
        (vanishingPart 𝕜 E f : Set.Ici (0 : ℝ) →ᵇ E) = (f : Set.Ici (0 : ℝ) →ᵇ E) := by
  have h := congrArg Subtype.val ((aaDecompEquiv 𝕜 E).apply_symm_apply f)
  change ((aaDecompEquiv 𝕜 E ((aaDecompEquiv 𝕜 E).symm f) :
      asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) : Set.Ici (0 : ℝ) →ᵇ E) = f at h
  rwa [aaDecompEquiv_apply] at h

@[simp] theorem aaPart_pair (g : almostAutomorphicSubmodule 𝕜 E)
    (h : vanishingAtTopSubmodule 𝕜 E) : aaPart 𝕜 E (aaDecompEquiv 𝕜 E (g, h)) = g := by
  simp [aaPart]

@[simp] theorem vanishingPart_pair (g : almostAutomorphicSubmodule 𝕜 E)
    (h : vanishingAtTopSubmodule 𝕜 E) : vanishingPart 𝕜 E (aaDecompEquiv 𝕜 E (g, h)) = h := by
  simp [vanishingPart]

/-- Supremum-norm bound `‖aaPart f‖ ≤ ‖f‖` on the almost automorphic component. -/
theorem norm_aaPart_le (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    ‖aaPart 𝕜 E f‖ ≤ ‖f‖ := by
  change ‖(aaPart 𝕜 E f : ℝ →ᵇ E)‖ ≤ ‖(f : Set.Ici (0 : ℝ) →ᵇ E)‖
  rw [← restrictNonneg_aaPart_add_vanishingPart 𝕜 E f]
  exact norm_le_norm_restrictNonneg_add ((mem_almostAutomorphicSubmodule _).mp
    (aaPart 𝕜 E f).property)
    (vanishingPart 𝕜 E f).property

/-- Supremum-norm bound `‖vanishingPart f‖ ≤ 2 ‖f‖` on the vanishing component. -/
theorem norm_vanishingPart_le (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    ‖vanishingPart 𝕜 E f‖ ≤ 2 * ‖f‖ := by
  change ‖(vanishingPart 𝕜 E f : Set.Ici (0 : ℝ) →ᵇ E)‖ ≤ 2 * ‖(f : Set.Ici (0 : ℝ) →ᵇ E)‖
  rw [← restrictNonneg_aaPart_add_vanishingPart 𝕜 E f]
  exact norm_vanishing_le_two_mul_norm_restrictNonneg_add
    ((mem_almostAutomorphicSubmodule _).mp (aaPart 𝕜 E f).property) (vanishingPart 𝕜 E f).property

/-- The classical split norm `‖f‖_{AAA} = ‖g‖_∞ + ‖h‖_∞` on `AAA(ℝ⁺; E)`. -/
noncomputable def aaaSumNorm (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) : ℝ :=
  ‖aaPart 𝕜 E f‖ + ‖vanishingPart 𝕜 E f‖

/-- Definitional unfolding of `AlmostAutomorphic.aaaSumNorm`. -/
theorem aaaSumNorm_def (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    aaaSumNorm 𝕜 E f = ‖aaPart 𝕜 E f‖ + ‖vanishingPart 𝕜 E f‖ := by rfl

/-- Nonnegativity of `AlmostAutomorphic.aaaSumNorm`. -/
theorem aaaSumNorm_nonneg (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    0 ≤ aaaSumNorm 𝕜 E f := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Lower equivalence bound `‖f‖_∞ ≤ ‖f‖_{AAA}`. -/
theorem norm_le_aaaSumNorm (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    ‖f‖ ≤ aaaSumNorm 𝕜 E f := by
  change ‖(f : Set.Ici (0 : ℝ) →ᵇ E)‖ ≤ ‖(aaPart 𝕜 E f : ℝ →ᵇ E)‖ +
    ‖(vanishingPart 𝕜 E f : Set.Ici (0 : ℝ) →ᵇ E)‖
  rw [← restrictNonneg_aaPart_add_vanishingPart 𝕜 E f]; exact norm_restrictNonneg_add_le _ _

/-- Upper equivalence bound `‖f‖_{AAA} ≤ 3 ‖f‖_∞`. -/
theorem aaaSumNorm_le_three_mul_norm (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    aaaSumNorm 𝕜 E f ≤ 3 * ‖f‖ := by
  rw [aaaSumNorm_def]; linarith [norm_aaPart_le 𝕜 E f, norm_vanishingPart_le 𝕜 E f]

/-- Definiteness of `AlmostAutomorphic.aaaSumNorm`. -/
theorem aaaSumNorm_eq_zero (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    aaaSumNorm 𝕜 E f = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ norm_eq_zero.mp (le_antisymm ((norm_le_aaaSumNorm 𝕜 E f).trans_eq h0) (norm_nonneg f)),
    fun hf ↦ by simp [hf, aaaSumNorm_def]⟩

/-- Positive homogeneity of `AlmostAutomorphic.aaaSumNorm`. -/
theorem aaaSumNorm_smul (c : 𝕜) (f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    aaaSumNorm 𝕜 E (c • f) = ‖c‖ * aaaSumNorm 𝕜 E f := by
  simp only [aaaSumNorm_def, map_smul, norm_smul, mul_add]

/-- Triangle inequality for `AlmostAutomorphic.aaaSumNorm`. -/
theorem aaaSumNorm_add_le (f₁ f₂ : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) :
    aaaSumNorm 𝕜 E (f₁ + f₂) ≤ aaaSumNorm 𝕜 E f₁ + aaaSumNorm 𝕜 E f₂ := by
  simp only [aaaSumNorm_def, map_add]
  linarith [norm_add_le (aaPart 𝕜 E f₁) (aaPart 𝕜 E f₂),
    norm_add_le (vanishingPart 𝕜 E f₁) (vanishingPart 𝕜 E f₂)]

/-- Convergence in `aaaSumNorm` is equivalent to uniform convergence on `[0, ∞)`. -/
theorem tendsto_aaaSumNorm_sub_iff {u : ℕ → asymptoticallyAlmostAutomorphicSubmodule 𝕜 E}
    {f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E} :
    Tendsto (fun n ↦ aaaSumNorm 𝕜 E (u n - f)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := u)]
  refine ⟨fun hu ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_le_aaaSumNorm 𝕜 E (u n - f)) hu, fun hu ↦ ?_⟩
  have h3 : Tendsto (fun n ↦ 3 * ‖u n - f‖) atTop (𝓝 (3 * 0)) := tendsto_const_nhds.mul hu
  rw [mul_zero] at h3
  exact squeeze_zero (fun _ ↦ aaaSumNorm_nonneg 𝕜 E _)
    (fun n ↦ aaaSumNorm_le_three_mul_norm 𝕜 E (u n - f)) h3

/-- Completeness of `AAA(ℝ⁺; E)` under `aaaSumNorm` when `E` is complete. -/
theorem exists_tendsto_aaaSumNorm_sub_of_cauchy
    {u : ℕ → asymptoticallyAlmostAutomorphicSubmodule 𝕜 E}
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, aaaSumNorm 𝕜 E (u m - u n) < ε) :
    ∃ f : asymptoticallyAlmostAutomorphicSubmodule 𝕜 E,
      Tendsto (fun n ↦ aaaSumNorm 𝕜 E (u n - f)) atTop (𝓝 0) := by
  have hseq : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := hcauchy ε hε
    ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]; exact (norm_le_aaaSumNorm 𝕜 E (u m - u n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hseq
  exact ⟨f, (tendsto_aaaSumNorm_sub_iff 𝕜 E).mpr hf⟩

end DirectSumAndNormEquivalence

end BanachStructureAAA

end AsymptoticallyAlmostAutomorphic

/-! ### Non-Vacuity and Banach-Space Witnesses -/

section NonVacuity

/-- Constant functions populate every continuous, discrete, and asymptotic almost automorphic
Banach submodule and confirm `CompleteSpace`. -/
theorem mem_almostAutomorphic_submodules_const {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (c : E) :
    BoundedContinuousFunction.const ℝ c ∈ almostAutomorphicSubmodule 𝕜 E ∧
      BoundedContinuousFunction.const ℝ c ∈ compactAlmostAutomorphicSubmodule 𝕜 E ∧
      BoundedContinuousFunction.const ℝ c ∈ bochnerAlmostPeriodicSubmodule 𝕜 E ∧
      BoundedContinuousFunction.const ℤ c ∈ discreteAlmostAutomorphicSubmodule 𝕜 E ∧
      BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c ∈
        asymptoticallyAlmostAutomorphicSubmodule 𝕜 E ∧
      CompleteSpace (almostAutomorphicSubmodule 𝕜 E) ∧
      CompleteSpace (discreteAlmostAutomorphicSubmodule 𝕜 E) ∧
      CompleteSpace (asymptoticallyAlmostAutomorphicSubmodule 𝕜 E) := by
  refine ⟨isAlmostAutomorphic_const c, ?_, isBochnerAlmostPeriodic_const c,
    isDiscreteAlmostAutomorphic_const c, ?_, inferInstance, inferInstance, inferInstance⟩
  · rw [mem_compactAlmostAutomorphicSubmodule]; exact isCompactAlmostAutomorphic_const c
  · rw [mem_asymptoticallyAlmostAutomorphicSubmodule]
    exact ⟨BoundedContinuousFunction.const ℝ c, isAlmostAutomorphic_const c,
      0, (vanishingAtTopSubmodule 𝕜 E).zero_mem, by ext t; simp⟩

/-- When `E` is nontrivial, `C₀(ℝ⁺; E)` and `KAAA(ℝ⁺; E) ⊆ AAA(ℝ⁺; E)` contain genuinely
non-constant, non-zero elements. -/
theorem exists_nontrivial_asymptoticallyCompactAlmostAutomorphic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (h : ℝ → E) (f : ℝ → E), IsVanishingAtTop h ∧ h 0 ≠ 0 ∧
      IsAsymptoticallyCompactAlmostAutomorphic f ∧
      IsAsymptoticallyAlmostAutomorphic f ∧ ¬ IsAlmostAutomorphic f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let decay : ℝ → ℝ := fun t ↦ (1 + max t 0)⁻¹
  have hcont : Continuous decay :=
    Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
      fun t ↦ (by positivity : 0 < 1 + max t 0).ne'
  have htend : Tendsto decay atTop (𝓝 0) := tendsto_inv_atTop_zero.comp <|
    tendsto_const_nhds.add_atTop (Filter.tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id)
  let h : ℝ → E := fun t ↦ decay t • v
  have hh : IsVanishingAtTop h :=
    ⟨(hcont.smul continuous_const).continuousOn, by simpa [h] using htend.smul_const v⟩
  let f : ℝ → E := fun t ↦ v + h t
  have hf_kaa : IsAsymptoticallyCompactAlmostAutomorphic f :=
    ⟨fun _ ↦ v, h, isCompactAlmostAutomorphic_const v, hh, fun _ _ ↦ rfl⟩
  have hf_not_aa : ¬ IsAlmostAutomorphic f := fun hfaa ↦ by
    have heq := (eq_of_isAlmostAutomorphic_add_isVanishingAtTop hfaa
      (isAlmostAutomorphic_const v) isVanishingAtTop_zero hh fun t _ ↦ by simp [f]).2 0 le_rfl
    exact hv (by simpa [h, decay] using (by simpa [f] using heq.symm : h 0 = 0))
  exact ⟨h, f, hh, by simpa [h, decay] using hv,
    hf_kaa, hf_kaa.isAsymptoticallyAlmostAutomorphic, hf_not_aa⟩

end NonVacuity

end AlmostAutomorphic
