module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.BackwardProd
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Ergodic Inhomogeneous Stochastic Chains and Kolmogorov–Blackwell Absolute Probability Sequences

Asymptotic theory of discrete-time inhomogeneous row-stochastic matrix chains
$Q : \mathbb{N} \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ and their backward adjoint
probability evolutions $\psi(t + 1)^\top Q(t) = \psi(t)^\top$:

1. **Simplex preservation, ergodic chains & absolute probability sequences**:
   preservation of `ProbabilityTheory.IsProbDist` under right row-vector multiplication by
   `rowStochastic` matrices, rank-one consensus convergence predicate
   `PaperLib.Matrix.IsErgodicChain`, extracted limit probability vectors
   `PaperLib.Matrix.IsErgodicChain.limitVec`, pigeonhole coordinate and finite-horizon uniform
   positivity bounds, and backward-invariant probability sequences `PaperLib.Matrix.IsAbsProbSeq`.
2. **Kolmogorov's existence theorem (`PaperLib.Matrix.exists_isAbsProbSeq`)**:
   every row-stochastic chain on a nonempty finite state space admits an absolute probability
   sequence $\psi : \mathbb{N} \to \iota \to \mathbb{R}$, proved via Tychonoff compactness of the
   product of probability simplices applied to finite-horizon pullbacks
   $u^\top \Phi(N, t)$.
3. **Blackwell's uniqueness & terminal-invariance characterization**:
   for an ergodic chain `Q`, `hQ.limitVec` is the unique absolute probability sequence of `Q`,
   every probability-simplex pullback sequence converges to `hQ.limitVec`, and ergodicity is
   equivalent to existence of a terminal-distribution-independent limit for
   $p_\infty^\top \Phi(t_\infty, t)$.
4. **Static primitive bridge & concrete `Fin 2` witnesses**:
   any constant primitive row-stochastic matrix generates an ergodic chain
   (`PaperLib.Matrix.isErgodicChain_const_of_isPrimitive`); explicit two-state stochastic chains
   `PaperLib.Matrix.twoStateStochastic p q` for $p, q \in (0, 1)$ have unique stationary absolute
   probability vector `PaperLib.Matrix.twoStateStationaryVec p q` yet strictly nonzero finite-time
   deterministic disagreement $(p + q - 1)^t$ whenever $p + q \ne 1$; and the constant identity
   chain on `Fin 2` is non-ergodic with infinitely many distinct absolute probability sequences.

## Main declarations

* `PaperLib.ProbabilityTheory.IsProbDist.vecMul_of_mem_rowStochastic`.
* `PaperLib.Matrix.IsErgodicChain`, `PaperLib.Matrix.IsErgodicChain.shift`,
  `PaperLib.Matrix.IsErgodicChain.limitVec`,
  `PaperLib.Matrix.IsErgodicChain.isProbDist_limitVec`,
  `PaperLib.Matrix.IsErgodicChain.tendsto_backwardProd`,
  `PaperLib.Matrix.IsErgodicChain.tendsto_backwardProd_apply`,
  `PaperLib.Matrix.IsErgodicChain.eq_limitVec_of_tendsto`,
  `PaperLib.Matrix.IsErgodicChain.exists_index_limitVec_ge_inv_card`,
  `PaperLib.Matrix.IsErgodicChain.exists_time_backwardProd_ge_half_inv_card`.
* `PaperLib.Matrix.IsAbsProbSeq`, `PaperLib.Matrix.IsAbsProbSeq.vecMul_backwardProd`,
  `PaperLib.Matrix.exists_isAbsProbSeq`.
* `PaperLib.Matrix.IsErgodicChain.isAbsProbSeq_limitVec`,
  `PaperLib.Matrix.IsErgodicChain.tendsto_seq_vecMul_backwardProd`,
  `PaperLib.Matrix.IsErgodicChain.eq_limitVec_of_isAbsProbSeq`,
  `PaperLib.Matrix.IsErgodicChain.existsUnique_isAbsProbSeq`,
  `PaperLib.Matrix.tendsto_vecMul_backwardProd_of_isErgodicChain`,
  `PaperLib.Matrix.isErgodicChain_iff_exists_invariant_vecMul_limit`.
* `PaperLib.Matrix.isErgodicChain_const_of_isPrimitive`, `PaperLib.Matrix.twoStateStochastic`,
  `PaperLib.Matrix.twoStateStationaryVec`,
  `PaperLib.Matrix.twoStateStochastic_mem_rowStochastic`,
  `PaperLib.Matrix.isErgodicChain_const_twoStateStochastic`,
  `PaperLib.Matrix.isProbDist_twoStateStationaryVec`,
  `PaperLib.Matrix.isAbsProbSeq_const_twoStateStochastic`,
  `PaperLib.Matrix.limitVec_const_twoStateStochastic`,
  `PaperLib.Matrix.twoStateStochastic_pow_mulVec_single_sub`,
  `PaperLib.Matrix.twoStateStochastic_pow_mulVec_single_ne`,
  `PaperLib.Matrix.not_isErgodicChain_const_one_fin2`,
  `PaperLib.Matrix.isAbsProbSeq_const_one`,
  `PaperLib.Matrix.not_existsUnique_isAbsProbSeq_const_one_fin2`.

## References

* Rohit Parasnis, Ashwin Verma, Massimo Franceschetti, Behrouz Touri, *A Random Adaptation
  Perspective on Distributed Averaging*, arXiv:2206.12709 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter ProbabilityTheory
open scoped _root_.Matrix Topology

namespace PaperLib.ProbabilityTheory

/-- Right multiplication of a finite probability distribution `p` by a row-stochastic matrix `M`
yields a finite probability distribution `p ᵥ* M`. -/
theorem IsProbDist.vecMul_of_mem_rowStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : IsProbDist p) {M : Matrix ι ι ℝ}
    (hM : M ∈ _root_.Matrix.rowStochastic ℝ ι) : IsProbDist (p ᵥ* M) := by
  rw [isProbDist_iff]
  refine ⟨_root_.Matrix.nonneg_vecMul_of_mem_rowStochastic hM fun i ↦ hp.nonneg i, ?_⟩
  have hdot1 : p ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hp.sum_eq_one
  have hdot2 := _root_.Matrix.vecMul_dotProduct_one_eq_one_rowStochastic hM hdot1
  simpa [dotProduct] using hdot2

end PaperLib.ProbabilityTheory

namespace PaperLib.Matrix

open PaperLib _root_.Matrix

private lemma eq_of_vecMulVec_one_eq {ι : Type*} {u v : ι → ℝ}
    (h : vecMulVec (1 : ι → ℝ) u = vecMulVec (1 : ι → ℝ) v) : u = v := by
  ext j
  simpa [vecMulVec_apply] using congrFun₂ h j j

private lemma tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun t ↦ f t i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f t i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : Tendsto (fun t ↦ f t a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun t ↦ ∑ i ∈ s, f t i) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-! ### 1. Ergodic chains and absolute probability sequences -/

section ErgodicChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A discrete-time matrix sequence `Q : ℕ → Matrix ι ι ℝ` is an ergodic stochastic chain if every
`Q t` is row-stochastic and for every starting time `t₀`, `backwardProd Q t t₀` converges as
`t → ∞` to a rank-one consensus matrix `vecMulVec 1 ψ` with `IsProbDist ψ`. -/
@[expose] def IsErgodicChain (Q : ℕ → Matrix ι ι ℝ) : Prop :=
  (∀ t, Q t ∈ rowStochastic ℝ ι) ∧
    ∀ t₀ : ℕ, ∃ ψ : ι → ℝ, IsProbDist ψ ∧
      Tendsto (fun t ↦ backwardProd Q t t₀) atTop (𝓝 (vecMulVec 1 ψ))

/-- Unfolding identity for `PaperLib.Matrix.IsErgodicChain`. -/
theorem isErgodicChain_def (Q : ℕ → Matrix ι ι ℝ) :
    IsErgodicChain Q ↔
      (∀ t, Q t ∈ rowStochastic ℝ ι) ∧
        ∀ t₀ : ℕ, ∃ ψ : ι → ℝ, IsProbDist ψ ∧
          Tendsto (fun t ↦ backwardProd Q t t₀) atTop (𝓝 (vecMulVec 1 ψ)) := Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsErgodicChain`. -/
@[grind =]
theorem isErgodicChain_iff {Q : ℕ → Matrix ι ι ℝ} :
    IsErgodicChain Q ↔
      (∀ t, Q t ∈ rowStochastic ℝ ι) ∧
        ∀ t₀ : ℕ, ∃ ψ : ι → ℝ, IsProbDist ψ ∧
          Tendsto (fun t ↦ backwardProd Q t t₀) atTop (𝓝 (vecMulVec 1 ψ)) := Iff.rfl

/-- Every matrix in an ergodic stochastic chain belongs to `rowStochastic ℝ ι`. -/
theorem IsErgodicChain.mem_rowStochastic {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t : ℕ) : Q t ∈ rowStochastic ℝ ι := hQ.1 t

/-- Shifting an ergodic stochastic chain forward in time by `d` preserves ergodicity. -/
theorem IsErgodicChain.shift {Q : ℕ → Matrix ι ι ℝ} (hQ : IsErgodicChain Q) (d : ℕ) :
    IsErgodicChain (fun t ↦ Q (t + d)) := by
  refine ⟨fun t ↦ hQ.mem_rowStochastic (t + d), fun t₀ ↦ ?_⟩
  obtain ⟨ψ, hψ, hlim⟩ := hQ.2 (t₀ + d)
  refine ⟨ψ, hψ, ?_⟩
  have hshift : (fun t ↦ backwardProd (fun s ↦ Q (s + d)) t t₀) =
      fun t ↦ backwardProd Q (t + d) (t₀ + d) := by
    ext t i j
    rw [backwardProd_shift]
  rw [hshift]
  have hadd : Tendsto (fun t : ℕ ↦ t + d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  exact hlim.comp hadd

/-- Asymptotic consensus weight vector `ψ(t₀) : ι → ℝ` of an ergodic stochastic chain `Q` starting
from time `t₀`. -/
@[expose] noncomputable def IsErgodicChain.limitVec {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) : ι → ℝ :=
  (hQ.2 t₀).choose

/-- For every `t₀`, `hQ.limitVec t₀` is a probability distribution on `ι`. -/
theorem IsErgodicChain.isProbDist_limitVec {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) : IsProbDist (hQ.limitVec t₀) :=
  (hQ.2 t₀).choose_spec.1

/-- For every `t₀`, `backwardProd Q t t₀` converges to `vecMulVec 1 (hQ.limitVec t₀)` as `t → ∞`. -/
theorem IsErgodicChain.tendsto_backwardProd {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) :
    Tendsto (fun t ↦ backwardProd Q t t₀) atTop (𝓝 (vecMulVec 1 (hQ.limitVec t₀))) :=
  (hQ.2 t₀).choose_spec.2

/-- Entrywise convergence `backwardProd Q t t₀ i j → hQ.limitVec t₀ j` as `t → ∞`. -/
theorem IsErgodicChain.tendsto_backwardProd_apply {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) (i j : ι) :
    Tendsto (fun t ↦ backwardProd Q t t₀ i j) atTop (𝓝 (hQ.limitVec t₀ j)) := by
  simpa [vecMulVec_apply] using
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hQ.tendsto_backwardProd t₀) i) j

/-- Uniqueness of the rank-one consensus limit vector at `t₀`: if
`backwardProd Q t t₀ → vecMulVec 1 ψ`, then `ψ = hQ.limitVec t₀`. -/
theorem IsErgodicChain.eq_limitVec_of_tendsto {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) {t₀ : ℕ} {ψ : ι → ℝ}
    (hlim : Tendsto (fun t ↦ backwardProd Q t t₀) atTop (𝓝 (vecMulVec 1 ψ))) :
    ψ = hQ.limitVec t₀ :=
  eq_of_vecMulVec_one_eq (tendsto_nhds_unique hlim (hQ.tendsto_backwardProd t₀))

/-- Pigeonhole lower bound on `hQ.limitVec t₀`: at least one state `ℓ : ι` carries asymptotic
weight at least `(Fintype.card ι)⁻¹`. -/
theorem IsErgodicChain.exists_index_limitVec_ge_inv_card {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) :
    ∃ ℓ : ι, (Fintype.card ι : ℝ)⁻¹ ≤ hQ.limitVec t₀ ℓ := by
  have hprob := hQ.isProbDist_limitVec t₀
  have : Nonempty ι := hprob.nonempty
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_contra! hlt
  have hsum_lt : ∑ ℓ : ι, hQ.limitVec t₀ ℓ < ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ℓ _ ↦ hlt ℓ
  rw [hprob.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard] at hsum_lt
  exact lt_irrefl (1 : ℝ) hsum_lt

/-- Finite-horizon uniform column positivity for an ergodic chain: for every `t₀`, there exist a
column `ℓ : ι` and a time `t₁ > t₀` such that every entry of column `ℓ` in `backwardProd Q t₁ t₀`
is at least `(2 * Fintype.card ι)⁻¹`. -/
theorem IsErgodicChain.exists_time_backwardProd_ge_half_inv_card {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) (t₀ : ℕ) :
    ∃ ℓ : ι, ∃ t₁ > t₀, ∀ i : ι, (2 * (Fintype.card ι : ℝ))⁻¹ ≤ backwardProd Q t₁ t₀ i ℓ := by
  obtain ⟨ℓ, hℓ⟩ := hQ.exists_index_limitVec_ge_inv_card t₀
  have : Nonempty ι := (hQ.isProbDist_limitVec t₀).nonempty
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf_lt : (2 * (Fintype.card ι : ℝ))⁻¹ < hQ.limitVec t₀ ℓ := by
    refine lt_of_lt_of_le ?_ hℓ
    exact inv_strictAnti₀ hc_pos (by linarith)
  have hev_all : ∀ᶠ t in atTop, ∀ i : ι,
      (2 * (Fintype.card ι : ℝ))⁻¹ ≤ backwardProd Q t t₀ i ℓ :=
    eventually_all.mpr fun i ↦
      (hQ.tendsto_backwardProd_apply t₀ i ℓ).eventually (Ici_mem_nhds hhalf_lt)
  obtain ⟨t₁, ht₁_gt, ht₁_le⟩ := ((eventually_gt_atTop t₀).and hev_all).exists
  exact ⟨ℓ, t₁, ht₁_gt, ht₁_le⟩

end ErgodicChain

section AbsProbSeq

variable {ι : Type*} [Fintype ι]

/-- A sequence `ψ : ℕ → ι → ℝ` is an absolute probability sequence (Kolmogorov–Blackwell backward
invariant sequence) for `Q` if every `ψ t` is a probability distribution and
`ψ (t + 1) ᵥ* Q t = ψ t` for all `t : ℕ`. -/
@[expose] def IsAbsProbSeq (Q : ℕ → Matrix ι ι ℝ) (ψ : ℕ → ι → ℝ) : Prop :=
  (∀ t, IsProbDist (ψ t)) ∧ ∀ t, ψ (t + 1) ᵥ* Q t = ψ t

/-- Unfolding identity for `PaperLib.Matrix.IsAbsProbSeq`. -/
theorem isAbsProbSeq_def (Q : ℕ → Matrix ι ι ℝ) (ψ : ℕ → ι → ℝ) :
    IsAbsProbSeq Q ψ ↔ (∀ t, IsProbDist (ψ t)) ∧ ∀ t, ψ (t + 1) ᵥ* Q t = ψ t := Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsAbsProbSeq`. -/
@[grind =]
theorem isAbsProbSeq_iff {Q : ℕ → Matrix ι ι ℝ} {ψ : ℕ → ι → ℝ} :
    IsAbsProbSeq Q ψ ↔ (∀ t, IsProbDist (ψ t)) ∧ ∀ t, ψ (t + 1) ᵥ* Q t = ψ t := Iff.rfl

/-- Each time slice `ψ t` of an absolute probability sequence is a probability distribution. -/
theorem IsAbsProbSeq.isProbDist {Q : ℕ → Matrix ι ι ℝ} {ψ : ℕ → ι → ℝ}
    (hψ : IsAbsProbSeq Q ψ) (t : ℕ) : IsProbDist (ψ t) := hψ.1 t

/-- One-step backward invariance `ψ (t + 1) ᵥ* Q t = ψ t`. -/
theorem IsAbsProbSeq.vecMul_eq {Q : ℕ → Matrix ι ι ℝ} {ψ : ℕ → ι → ℝ}
    (hψ : IsAbsProbSeq Q ψ) (t : ℕ) : ψ (t + 1) ᵥ* Q t = ψ t := hψ.2 t

/-- Multi-step backward invariance `ψ t₂ ᵥ* backwardProd Q t₂ t₁ = ψ t₁` for `t₁ ≤ t₂`. -/
theorem IsAbsProbSeq.vecMul_backwardProd [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} {ψ : ℕ → ι → ℝ}
    (hψ : IsAbsProbSeq Q ψ) {t₂ t₁ : ℕ} (h : t₁ ≤ t₂) :
    ψ t₂ ᵥ* backwardProd Q t₂ t₁ = ψ t₁ :=
  (eq_vecMul_backwardProd_of_pred (fun t _ ↦ (hψ.vecMul_eq t).symm) h).symm

end AbsProbSeq

/-! ### 2. Kolmogorov's existence theorem for absolute probability sequences -/

section KolmogorovExistence

private lemma continuous_sum_of_forall {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have ha_c : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_c : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := ha_c.add hs_c
    simpa only [Finset.sum_insert ha] using hadd

private lemma isCompact_setOf_isProbDist (ι : Type*) [Fintype ι] :
    IsCompact {p : ι → ℝ | IsProbDist p} := by
  have hcl : IsClosed {p : ι → ℝ | IsProbDist p} := by
    have hset : {p : ι → ℝ | IsProbDist p} =
        (⋂ i : ι, {p : ι → ℝ | 0 ≤ p i}) ∩ {p : ι → ℝ | ∑ i : ι, p i = 1} := by
      ext p
      simp [isProbDist_iff]
    rw [hset]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_sum_of_forall Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const)
  have hcube : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcube.of_isClosed_subset hcl fun p hp i _ ↦ hp.mem_Icc i

/-- **Kolmogorov's existence theorem for inhomogeneous stochastic chains**: every row-stochastic
matrix sequence `Q : ℕ → Matrix ι ι ℝ` on a nonempty finite state space admits an absolute
probability sequence `ψ : ℕ → ι → ℝ`. -/
theorem exists_isAbsProbSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) :
    ∃ ψ : ℕ → ι → ℝ, IsAbsProbSeq Q ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : ι → ℝ := Pi.single i₀ 1
  have hu : IsProbDist u := isProbDist_pi_single i₀
  let K : Set (ℕ → ι → ℝ) := Set.pi Set.univ fun _ : ℕ ↦ {p : ι → ℝ | IsProbDist p}
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_setOf_isProbDist ι
  let g : ℕ → ℕ → ι → ℝ := fun N t ↦ u ᵥ* backwardProd Q N t
  have hg_mem : ∀ N : ℕ, g N ∈ K := fun N t _ ↦
    PaperLib.ProbabilityTheory.IsProbDist.vecMul_of_mem_rowStochastic hu
      (backwardProd_mem_rowStochastic hQ N t)
  have hg_map : Filter.map g atTop ≤ 𝓟 K := tendsto_principal.mpr (Eventually.of_forall hg_mem)
  obtain ⟨ψ, hψK, hcl⟩ := hK.exists_mapClusterPt hg_map
  refine ⟨ψ, ⟨fun t ↦ hψK t trivial, fun t ↦ ?_⟩⟩
  let S : Set (ℕ → ι → ℝ) := {φ | φ (t + 1) ᵥ* Q t = φ t}
  have hS_closed : IsClosed S := by
    have hcont_lhs : Continuous (fun φ : ℕ → ι → ℝ ↦ φ (t + 1) ᵥ* Q t) :=
      continuous_pi fun j ↦ continuous_sum_of_forall Finset.univ fun i _ ↦ by
        have heval : Continuous (fun φ : ℕ → ι → ℝ ↦ φ (t + 1) i) :=
          (continuous_apply i).comp (continuous_apply (t + 1))
        exact heval.mul continuous_const
    exact isClosed_eq hcont_lhs (continuous_apply t)
  have hS_ev : ∀ᶠ N in atTop, g N ∈ S := by
    filter_upwards [eventually_gt_atTop t] with N hN
    change (u ᵥ* backwardProd Q N (t + 1)) ᵥ* Q t = u ᵥ* backwardProd Q N t
    rw [vecMul_vecMul, ← backwardProd_step_right hN]
  exact hS_closed.mem_of_mapClusterPt hcl hS_ev

end KolmogorovExistence

/-! ### 3. Blackwell's uniqueness and terminal-invariance characterization -/

section BlackwellUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an ergodic chain `Q`, the asymptotic consensus vectors `hQ.limitVec` form an absolute
probability sequence for `Q`. -/
theorem IsErgodicChain.isAbsProbSeq_limitVec {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) : IsAbsProbSeq Q hQ.limitVec := by
  refine ⟨hQ.isProbDist_limitVec, fun t₀ ↦ ?_⟩
  have hmul : Tendsto (fun t ↦ backwardProd Q t (t₀ + 1) * Q t₀) atTop
      (𝓝 (vecMulVec 1 (hQ.limitVec (t₀ + 1)) * Q t₀)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp
      (hQ.tendsto_backwardProd (t₀ + 1))
  rw [vecMulVec_mul] at hmul
  have hev : (fun t ↦ backwardProd Q t (t₀ + 1) * Q t₀) =ᶠ[atTop]
      fun t ↦ backwardProd Q t t₀ := by
    filter_upwards [eventually_gt_atTop t₀] with t ht
    exact (backwardProd_step_right ht).symm
  exact eq_of_vecMulVec_one_eq
    (tendsto_nhds_unique (hmul.congr' hev) (hQ.tendsto_backwardProd t₀))

/-- Uniform simplex pullback convergence: for an ergodic chain `Q` and *any* sequence of
probability distributions `p : ℕ → ι → ℝ`, `p t ᵥ* backwardProd Q t t₀ → hQ.limitVec t₀` as
`t → ∞`. -/
theorem IsErgodicChain.tendsto_seq_vecMul_backwardProd {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) {p : ℕ → ι → ℝ} (hp : ∀ t, IsProbDist (p t)) (t₀ : ℕ) :
    Tendsto (fun t ↦ p t ᵥ* backwardProd Q t t₀) atTop (𝓝 (hQ.limitVec t₀)) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto
      (fun t ↦ ∑ i : ι, ‖backwardProd Q t t₀ i j - hQ.limitVec t₀ j‖) atTop (𝓝 0) :=
    tendsto_sum_zero_of_forall Finset.univ fun i _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (hQ.tendsto_backwardProd_apply t₀ i j)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hzero
  have hdiff : (p t ᵥ* backwardProd Q t t₀) j - hQ.limitVec t₀ j =
      ∑ i : ι, p t i * (backwardProd Q t t₀ i j - hQ.limitVec t₀ j) := by
    calc
      (p t ᵥ* backwardProd Q t t₀) j - hQ.limitVec t₀ j
          = (∑ i : ι, p t i * backwardProd Q t t₀ i j) -
              (∑ i : ι, p t i) * hQ.limitVec t₀ j := by
            rw [(hp t).sum_eq_one, one_mul]; rfl
      _ = ∑ i : ι, p t i * (backwardProd Q t t₀ i j - hQ.limitVec t₀ j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  calc
    ‖∑ i : ι, p t i * (backwardProd Q t t₀ i j - hQ.limitVec t₀ j)‖
        ≤ ∑ i : ι, ‖p t i * (backwardProd Q t t₀ i j - hQ.limitVec t₀ j)‖ := norm_sum_le _ _
    _ = ∑ i : ι, p t i * ‖backwardProd Q t t₀ i j - hQ.limitVec t₀ j‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg ((hp t).nonneg i)]
    _ ≤ ∑ i : ι, 1 * ‖backwardProd Q t t₀ i j - hQ.limitVec t₀ j‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((hp t).le_one i) (norm_nonneg _)
    _ = ∑ i : ι, ‖backwardProd Q t t₀ i j - hQ.limitVec t₀ j‖ := by simp

/-- **Blackwell's uniqueness theorem**: if `Q` is an ergodic stochastic chain, every absolute
probability sequence `ψ` of `Q` equals `hQ.limitVec`. -/
theorem IsErgodicChain.eq_limitVec_of_isAbsProbSeq {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) {ψ : ℕ → ι → ℝ} (hψ : IsAbsProbSeq Q ψ) :
    ψ = hQ.limitVec := by
  ext t₀ j
  have hlim := tendsto_pi_nhds.mp (hQ.tendsto_seq_vecMul_backwardProd hψ.isProbDist t₀) j
  have hev : (fun t ↦ (ψ t ᵥ* backwardProd Q t t₀) j) =ᶠ[atTop] fun _ ↦ ψ t₀ j := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hψ.vecMul_backwardProd ht]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim

/-- An ergodic stochastic chain admits a unique absolute probability sequence. -/
theorem IsErgodicChain.existsUnique_isAbsProbSeq {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) : ∃! ψ : ℕ → ι → ℝ, IsAbsProbSeq Q ψ :=
  ⟨hQ.limitVec, hQ.isAbsProbSeq_limitVec, fun _ hψ ↦ hQ.eq_limitVec_of_isAbsProbSeq hψ⟩

/-- For an ergodic chain `Q` with absolute probability sequence `ψ`, every terminal probability
distribution `p_inf` pulls back along `backwardProd Q t_inf t` to `ψ t` as `t_inf → ∞`. -/
theorem tendsto_vecMul_backwardProd_of_isErgodicChain {Q : ℕ → Matrix ι ι ℝ}
    (hQ : IsErgodicChain Q) {ψ : ℕ → ι → ℝ} (hψ : IsAbsProbSeq Q ψ)
    {p_inf : ι → ℝ} (hp : IsProbDist p_inf) (t : ℕ) (i : ι) :
    Tendsto (fun t_inf ↦ (p_inf ᵥ* backwardProd Q t_inf t) i) atTop (𝓝 (ψ t i)) := by
  rw [hQ.eq_limitVec_of_isAbsProbSeq hψ]
  exact tendsto_pi_nhds.mp (hQ.tendsto_seq_vecMul_backwardProd (fun _ ↦ hp) t) i

/-- **Terminal-invariance characterization of ergodicity**: a row-stochastic chain `Q` is ergodic
if and only if there exists a sequence of probability distributions `p : ℕ → ι → ℝ` such that for
every terminal distribution `p_inf` with `IsProbDist p_inf`, `(p_inf ᵥ* backwardProd Q t_inf t) i`
converges to `p t i` as `t_inf → ∞`. -/
theorem isErgodicChain_iff_exists_invariant_vecMul_limit {Q : ℕ → Matrix ι ι ℝ}
    (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) :
    IsErgodicChain Q ↔
      ∃ p : ℕ → ι → ℝ, (∀ t, IsProbDist (p t)) ∧
        ∀ (p_inf : ι → ℝ), IsProbDist p_inf → ∀ (t : ℕ) (i : ι),
          Tendsto (fun t_inf ↦ (p_inf ᵥ* backwardProd Q t_inf t) i) atTop (𝓝 (p t i)) := by
  constructor
  · intro herg
    exact ⟨herg.limitVec, herg.isProbDist_limitVec, fun p_inf hp t i ↦
      tendsto_vecMul_backwardProd_of_isErgodicChain herg herg.isAbsProbSeq_limitVec hp t i⟩
  · rintro ⟨p, hp, hlim⟩
    refine ⟨hQ, fun t₀ ↦ ⟨p t₀, hp t₀, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩⟩
    have hsingle := hlim (Pi.single i 1) (isProbDist_pi_single i) t₀ j
    simpa [vecMul, dotProduct, Pi.single_apply, vecMulVec_apply] using hsingle

end BlackwellUniqueness

/-! ### 4. Static primitive bridge and concrete `Fin 2` witnesses -/

section StaticAndWitnesses

/-- Any primitive row-stochastic matrix `M` on a nonempty finite state space generates an ergodic
constant stochastic chain `fun _ ↦ M`. -/
theorem isErgodicChain_const_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ rowStochastic ℝ ι) (hprim : M.IsPrimitive) :
    IsErgodicChain (fun _ ↦ M) := by
  obtain ⟨hirr, hper⟩ := isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπM⟩, _⟩ :=
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic hM hirr
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr ⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩
  have hpow := tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one hM hirr hper
    hπ_pos hπ_sum hπM
  refine ⟨fun _ ↦ hM, fun t₀ ↦ ⟨π, hπ_prob, ?_⟩⟩
  have hsub : Tendsto (fun t : ℕ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun a ha ↦ by omega⟩
  have hev : (fun t : ℕ ↦ M ^ (t - t₀)) =ᶠ[atTop] fun t ↦ backwardProd (fun _ ↦ M) t t₀ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (backwardProd_const M ht).symm
  exact (hpow.comp hsub).congr' hev

/-- General `2 × 2` row-stochastic transition matrix `[[p, 1 - p], [1 - q, q]]` on `Fin 2`. -/
@[expose] def twoStateStochastic (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 1 - q else q)

/-- Unfolding identity for `PaperLib.Matrix.twoStateStochastic`. -/
theorem twoStateStochastic_def (p q : ℝ) :
    twoStateStochastic p q = _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 1 - q else q) := rfl

/-- Entry evaluation for `PaperLib.Matrix.twoStateStochastic`. -/
@[simp, grind =]
theorem twoStateStochastic_apply (p q : ℝ) (i j : Fin 2) :
    twoStateStochastic p q i j =
      if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 1 - q else q) := rfl

/-- Explicit stationary probability vector `![(1 - q) / (2 - p - q), (1 - p) / (2 - p - q)]` for
`PaperLib.Matrix.twoStateStochastic p q`. -/
@[expose] noncomputable def twoStateStationaryVec (p q : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 - q) / (2 - p - q) else (1 - p) / (2 - p - q)

/-- Unfolding identity for `PaperLib.Matrix.twoStateStationaryVec`. -/
theorem twoStateStationaryVec_def (p q : ℝ) :
    twoStateStationaryVec p q =
      fun i ↦ if i = 0 then (1 - q) / (2 - p - q) else (1 - p) / (2 - p - q) := rfl

/-- Coordinate evaluation for `PaperLib.Matrix.twoStateStationaryVec`. -/
@[simp, grind =]
theorem twoStateStationaryVec_apply (p q : ℝ) (i : Fin 2) :
    twoStateStationaryVec p q i =
      if i = 0 then (1 - q) / (2 - p - q) else (1 - p) / (2 - p - q) := rfl

/-- For `p, q ∈ (0, 1)`, `twoStateStochastic p q` is row-stochastic. -/
theorem twoStateStochastic_mem_rowStochastic {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    twoStateStochastic p q ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simpa using hp.1.le, by simpa using sub_nonneg.mpr hp.2.le⟩,
     Fin.forall_fin_two.mpr ⟨by simpa using sub_nonneg.mpr hq.2.le, by simpa using hq.1.le⟩⟩,
    Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩⟩

/-- For `p, q ∈ (0, 1)`, the constant chain `fun _ ↦ twoStateStochastic p q` is ergodic. -/
theorem isErgodicChain_const_twoStateStochastic {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsErgodicChain (fun _ ↦ twoStateStochastic p q) := by
  have hsto := twoStateStochastic_mem_rowStochastic hp hq
  have hpos : ∀ i j : Fin 2, 0 < twoStateStochastic p q i j :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simpa using hp.1, by simpa using sub_pos.mpr hp.2⟩,
       Fin.forall_fin_two.mpr ⟨by simpa using sub_pos.mpr hq.2, by simpa using hq.1⟩⟩
  have hirr : (twoStateStochastic p q).IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hsto.1).mpr fun i j ↦ ⟨1, le_rfl, by simpa using hpos i j⟩
  have hprim : (twoStateStochastic p q).IsPrimitive :=
    isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨0, hpos 0 0⟩
  exact isErgodicChain_const_of_isPrimitive hsto hprim

/-- For `p, q ∈ (0, 1)`, `twoStateStationaryVec p q` is a probability distribution on `Fin 2`. -/
theorem isProbDist_twoStateStationaryVec {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsProbDist (twoStateStationaryVec p q) := by
  have hden : 0 < 2 - p - q := by linarith [hp.2, hq.2]
  rw [isProbDist_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using div_nonneg (by linarith [hq.2]) hden.le
  · simpa using div_nonneg (by linarith [hp.2]) hden.le
  · rw [Fin.sum_univ_two]
    simp only [twoStateStationaryVec_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
    field_simp [hden.ne']
    ring

/-- For `p, q ∈ (0, 1)`, the constant sequence `fun _ ↦ twoStateStationaryVec p q` is the absolute
probability sequence of `fun _ ↦ twoStateStochastic p q`. -/
theorem isAbsProbSeq_const_twoStateStochastic {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsAbsProbSeq (fun _ ↦ twoStateStochastic p q) (fun _ ↦ twoStateStationaryVec p q) := by
  have hden : 2 - p - q ≠ 0 := by linarith [hp.2, hq.2]
  refine ⟨fun _ ↦ isProbDist_twoStateStationaryVec hp hq, fun _ ↦ funext <|
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, twoStateStationaryVec_apply,
      twoStateStochastic_apply, ↓reduceIte, one_ne_zero]
    field_simp [hden]
    ring
  · simp only [vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, twoStateStationaryVec_apply,
      twoStateStochastic_apply, ↓reduceIte, one_ne_zero]
    field_simp [hden]
    ring

/-- For `p, q ∈ (0, 1)`, the ergodic limit vector of `fun _ ↦ twoStateStochastic p q` at every time
`t` equals `twoStateStationaryVec p q`. -/
theorem limitVec_const_twoStateStochastic {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (t : ℕ) :
    (isErgodicChain_const_twoStateStochastic hp hq).limitVec t = twoStateStationaryVec p q :=
  congrFun ((isErgodicChain_const_twoStateStochastic hp hq).eq_limitVec_of_isAbsProbSeq
    (isAbsProbSeq_const_twoStateStochastic hp hq)).symm t

/-- Exact deterministic disagreement gap along powers of `twoStateStochastic p q`:
`((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 0 -
  ((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 1 = (p + q - 1) ^ t`. -/
theorem twoStateStochastic_pow_mulVec_single_sub (p q : ℝ) (t : ℕ) :
    ((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 0 -
        ((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 1 =
      (p + q - 1) ^ t := by
  have hstep : ∀ x : Fin 2 → ℝ,
      (twoStateStochastic p q *ᵥ x) 0 - (twoStateStochastic p q *ᵥ x) 1 =
        (p + q - 1) * (x 0 - x 1) := fun x ↦ by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, twoStateStochastic_apply,
      ↓reduceIte, one_ne_zero]
    ring
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, hstep, ih, pow_succ']

/-- Whenever `p + q ≠ 1`, `twoStateStochastic p q` never achieves exact deterministic consensus in
finite time from initial state `Pi.single 0 1`. -/
theorem twoStateStochastic_pow_mulVec_single_ne {p q : ℝ} (hpq : p + q ≠ 1) (t : ℕ) :
    ((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 0 ≠
      ((twoStateStochastic p q ^ t) *ᵥ Pi.single 0 1) 1 := by
  refine sub_ne_zero.mp ?_
  rw [twoStateStochastic_pow_mulVec_single_sub]
  exact pow_ne_zero t (sub_ne_zero.mpr hpq)

/-- Non-ergodic witness: the constant identity chain `fun _ ↦ 1` on `Fin 2` is not ergodic. -/
theorem not_isErgodicChain_const_one_fin2 :
    ¬ IsErgodicChain (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have h0 : h.limitVec 0 0 = 1 := by
    have hlim0 := h.tendsto_backwardProd_apply 0 0 0
    have hconst0 : (fun t : ℕ ↦ backwardProd (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 0 0) =
        fun _ ↦ 1 := by
      ext t
      simp
    rw [hconst0] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have h1 : h.limitVec 0 0 = 0 := by
    have hlim1 := h.tendsto_backwardProd_apply 0 1 0
    have hconst1 : (fun t : ℕ ↦ backwardProd (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) t 0 1 0) =
        fun _ ↦ 0 := by
      ext t
      simp
    rw [hconst1] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  linarith

/-- Every probability distribution `v` defines a constant absolute probability sequence `fun _ ↦ v`
for the constant identity chain `fun _ ↦ 1`. -/
theorem isAbsProbSeq_const_one {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ}
    (hv : IsProbDist v) :
    IsAbsProbSeq (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ v) :=
  ⟨fun _ ↦ hv, fun _ ↦ vecMul_one v⟩

/-- Non-uniqueness witness on `Fin 2`: the constant identity chain `fun _ ↦ 1` on `Fin 2` admits
multiple distinct absolute probability sequences. -/
theorem not_existsUnique_isAbsProbSeq_const_one_fin2 :
    ¬ ∃! ψ : ℕ → Fin 2 → ℝ, IsAbsProbSeq (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ψ := by
  rintro ⟨ψ, _, huniq⟩
  have h0 := huniq (fun _ ↦ Pi.single 0 1) (isAbsProbSeq_const_one (isProbDist_pi_single 0))
  have h1 := huniq (fun _ ↦ Pi.single 1 1) (isAbsProbSeq_const_one (isProbDist_pi_single 1))
  have heq : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 = (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 :=
    congrFun (congrFun (h0.trans h1.symm) 0) 0
  simp at heq

end StaticAndWitnesses

end PaperLib.Matrix
