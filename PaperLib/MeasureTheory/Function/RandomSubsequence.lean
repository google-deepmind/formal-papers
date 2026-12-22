/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measurable Random Subsequences of Frequently Bounded Sequences

Following Kabanov and Stricker (2001, Lemma 2), if $(X_n)_{n \in \mathbb{N}}$ is a sequence of
measurable random vectors valued in a finite-dimensional real normed space $E$ whose norms have
finite lower limit $\liminf_{n \to \infty} \lVert X_n(\omega) \rVert < \infty$ (equivalently,
some $\omega$-dependent subsequence is bounded), one can extract a deterministic sequence of
Borel measurable integer-valued random indices $\tau_0(\omega) < \tau_1(\omega) < \cdots$ and
a measurable limit $X_\infty : \Omega \to E$ such that $X_{\tau_k(\omega)}(\omega) \to
X_\infty(\omega)$ pointwise on the good set where
$\liminf_{n \to \infty} \lVert X_n(\omega) \rVert < \infty$ (and almost everywhere whenever
$\liminf_{n \to \infty} \lVert X_n \rVert < \infty$ holds $\mu$-almost everywhere).

Crucially, no completeness assumption on the underlying measurable space $(\Omega, \mathcal{F})$
or $\sigma$-finiteness assumption on $\mu$ is required: the subsequence indices are constructed
measurably on $(\Omega, \mathcal{F})$ by iterative measurable threshold hitting times and
measurable `Nat.find` selections against the Borel cluster-point limit inferior of bounded
coordinate sequences.

1. **Measurable composition, liminf-boundedness, and bounded extraction**
   (`MeasureTheory.measurable_comp_nat`,
   `MeasureTheory.measurableSet_frequently_norm_bounded`,
   `MeasureTheory.measurableSet_frequently_bounded_real`,
   `MeasureTheory.liminf_ereal_norm_lt_top_iff_frequently_bounded`,
   `MeasureTheory.liminf_ereal_norm_lt_top_iff_frequently_nat_bounded`,
   `MeasureTheory.exists_measurable_subseq_bounded_norm`): indexing measurable
   functions $f_n : \Omega \to \beta$ by a measurable integer-valued map $\tau : \Omega \to
   \mathbb{N}$ produces a measurable function $\omega \mapsto f_{\tau(\omega)}(\omega)$,
   $\liminf_{n \to \infty} \lVert X_n(\omega) \rVert < \infty$ in $\overline{\mathbb{R}}$ is
   equivalent to $\exists M : \mathbb{N},\; \exists^\infty n,\; \lVert X_n(\omega) \rVert \le M$,
   and frequently norm-bounded measurable sequences admit measurably bounded subsequences.
2. **One-dimensional and product-space measurable subsequence extraction**
   (`MeasureTheory.exists_measurable_subseq_bounded_real`,
   `MeasureTheory.exists_measurable_subseq_tendsto_real`,
   `MeasureTheory.exists_measurable_subseq_bounded_pi`,
   `MeasureTheory.exists_measurable_subseq_tendsto_pi`): for measurable $X_n : \Omega \to
   \mathbb{R}$ and $X_n : \Omega \to \mathbb{R}^d$, construct measurable strictly increasing
   $\tau_k(\omega)$ that stay bounded on the frequent-boundedness set, and extract convergent
   subsequences coordinate-by-coordinate via the Borel cluster point
   $\bigl(\liminf_{k \to \infty} Y_k(\omega)\bigr).\mathrm{toReal}$ and measurable `Nat.find`
   neighborhood hitting times.
3. **Finite-dimensional Kabanov–Stricker extraction**
   (`MeasureTheory.exists_measurable_subseq_tendsto_of_frequently_bounded`,
   `MeasureTheory.exists_measurable_subseq_tendsto_of_liminf_lt_top`): transfer the `Fin d → ℝ`
   theorem to any finite-dimensional real normed Borel space $E$ along
   `(Module.finBasis ℝ E).equivFunL`, yielding measurable strictly increasing random indices
   $\tau_k : \Omega \to \mathbb{N}$ and a measurable limit $X_\infty : \Omega \to E$ such that
   $X_{\tau_k(\omega)}(\omega) \to X_\infty(\omega)$ whenever
   $\liminf_{n \to \infty} \lVert X_n(\omega) \rVert < \infty$.
4. **Measure-space, $\mu$-a.e.-measurable, and sub-$\sigma$-algebra forms**
   (`MeasureTheory.exists_measurable_subseq_tendsto_ae`,
   `MeasureTheory.exists_measurable_subseq_tendsto_aemeasurable_ae`,
   `MeasureTheory.exists_measurable_subseq_tendsto_trim_ae`): almost-everywhere convergence under
   arbitrary measures $\mu$, a.e.-measurable random vectors, and $\mathcal{G}$-measurable
   subsequence selection under sub-$\sigma$-algebras $\mathcal{G} \le \mathcal{F}$.
5. **Illustrative examples on $\mathbb{R}$**
   (`MeasureTheory.oscillatingSignSeq`,
   `MeasureTheory.exists_measurable_subseq_tendsto_oscillatingSignSeq`,
   `MeasureTheory.divergingNatSeq`, `MeasureTheory.not_exists_subseq_tendsto_divergingNatSeq`):
   the oscillating sequence $n \mapsto (-1)^n \cdot \omega$ satisfies frequent boundedness
   everywhere with measurable convergent subsequence $k \mapsto 2k$, whereas $n \mapsto (n :
   \mathbb{R})$ has infinite lower limit and admits no convergent subsequence anywhere.

## Main declarations

* `MeasureTheory.measurable_comp_nat`, `MeasureTheory.measurableSet_frequently_norm_bounded`,
  `MeasureTheory.measurableSet_frequently_bounded_real`,
  `MeasureTheory.liminf_ereal_norm_lt_top_iff_frequently_bounded`,
  `MeasureTheory.liminf_ereal_norm_lt_top_iff_frequently_nat_bounded`,
  `MeasureTheory.exists_measurable_subseq_bounded_norm`.
* `MeasureTheory.exists_measurable_subseq_bounded_real`,
  `MeasureTheory.exists_measurable_subseq_tendsto_real`,
  `MeasureTheory.exists_measurable_subseq_bounded_pi`,
  `MeasureTheory.exists_measurable_subseq_tendsto_pi`.
* `MeasureTheory.exists_measurable_subseq_tendsto_of_frequently_bounded`,
  `MeasureTheory.exists_measurable_subseq_tendsto_of_liminf_lt_top`.
* `MeasureTheory.exists_measurable_subseq_tendsto_ae`,
  `MeasureTheory.exists_measurable_subseq_tendsto_aemeasurable_ae`,
  `MeasureTheory.exists_measurable_subseq_tendsto_trim_ae`.
* `MeasureTheory.oscillatingSignSeq`, `MeasureTheory.oscillatingSignSeq_apply`,
  `MeasureTheory.exists_measurable_subseq_tendsto_oscillatingSignSeq`,
  `MeasureTheory.divergingNatSeq`, `MeasureTheory.divergingNatSeq_apply`,
  `MeasureTheory.not_exists_subseq_tendsto_divergingNatSeq`.

## Source correspondence

* Literature: Yu. M. Kabanov and Ch. Stricker, *A teacher's note on no-arbitrage criteria*,
  Séminaire de Probabilités XXXV, Lecture Notes in Math. 1755, Springer, 2001, pp. 149–152,
  Lemma 2.

## References

* Lóránt Nagy, Miklós Rásonyi, *On the utility problem in a market where price impact is
  transient*, arXiv:2511.12093 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace MeasureTheory

section Basic

variable {Ω β : Type*} [MeasurableSpace Ω]

/-- Evaluating a sequence of measurable functions `f : ℕ → Ω → β` at a measurable random index
`τ : Ω → ℕ` yields a measurable function `ω ↦ f (τ ω) ω`. -/
theorem measurable_comp_nat [MeasurableSpace β] {f : ℕ → Ω → β} (hf : ∀ n, Measurable (f n))
    {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable fun ω ↦ f (τ ω) ω := by
  have hprod : Measurable fun p : Ω × ℕ ↦ f p.2 p.1 :=
    measurable_from_prod_countable_left fun n ↦ hf n
  exact hprod.comp (measurable_id.prodMk hτ)

/-- On an arbitrary measurable space, the set where a sequence of measurable functions into a
normed space with measurable open sets is frequently bounded in norm is measurable. -/
theorem measurableSet_frequently_norm_bounded {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) :
    MeasurableSet {ω : Ω | ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)} := by
  simp_rw [Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
  have heq : {x : Ω | ∃ n ≥ N, ‖X n x‖ ≤ (M : ℝ)} =
      ⋃ n ≥ N, {x : Ω | ‖X n x‖ ≤ (M : ℝ)} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le (hX n).norm measurable_const

/-- On an arbitrary measurable space, the set where a sequence of measurable real functions
visits some bounded integer interval `[-M, M]` infinitely often is measurable. -/
theorem measurableSet_frequently_bounded_real {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    MeasurableSet {ω : Ω | ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, |X n ω| ≤ (M : ℝ)} :=
  measurableSet_frequently_norm_bounded hX

/-- For any sequence `x : ℕ → E`, `liminf (fun n ↦ (‖x n‖ : EReal)) atTop < ⊤` holds if and only
if there exists a finite bound `M : ℝ` visited infinitely often by `‖x n‖`. -/
theorem liminf_ereal_norm_lt_top_iff_frequently_bounded {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) :
    liminf (fun n ↦ (‖x n‖ : EReal)) atTop < ⊤ ↔
      ∃ M : ℝ, ∃ᶠ n in atTop, ‖x n‖ ≤ M := by
  constructor
  · intro hlt
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ (‖x n‖ : EReal)) := by
      rw [IsCoboundedUnder]
      exact ⟨⊤, fun _ _ ↦ le_top⟩
    set L : EReal := liminf (fun n ↦ (‖x n‖ : EReal)) atTop
    have hL_ne_bot : L ≠ ⊥ := by
      have h0le : (0 : EReal) ≤ L :=
        le_liminf_of_le hcobdd (Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
      exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0le)
    lift L to ℝ using ⟨hlt.ne, hL_ne_bot⟩ with L_r hL_r
    refine ⟨L_r + 1, ?_⟩
    have hlt_coe : liminf (fun n ↦ (‖x n‖ : EReal)) atTop < ((L_r + 1 : ℝ) : EReal) := by
      change L < ((L_r + 1 : ℝ) : EReal)
      rw [← hL_r]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_one L_r)
    exact (frequently_lt_of_liminf_lt hcobdd hlt_coe).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le
  · rintro ⟨M, hfreq⟩
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (‖x n‖ : EReal)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (norm_nonneg _))⟩
    have hle : liminf (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (M : EReal) :=
      liminf_le_of_frequently_le (hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn) hbdd
    exact hle.trans_lt (EReal.coe_lt_top M)

/-- Integer-threshold equivalence for `liminf (fun n ↦ (‖x n‖ : EReal)) atTop < ⊤`. -/
theorem liminf_ereal_norm_lt_top_iff_frequently_nat_bounded {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) :
    liminf (fun n ↦ (‖x n‖ : EReal)) atTop < ⊤ ↔
      ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖x n‖ ≤ (M : ℝ) := by
  rw [liminf_ereal_norm_lt_top_iff_frequently_bounded]
  constructor
  · rintro ⟨M, hfreq⟩
    obtain ⟨K, hMK⟩ := exists_nat_ge M
    refine ⟨K, fun N ↦ ?_⟩
    obtain ⟨n, hnN, hnM⟩ := (frequently_atTop.mp hfreq) N
    exact ⟨n, hnN, hnM.trans hMK⟩
  · rintro ⟨M, hM⟩
    exact ⟨(M : ℝ), frequently_atTop.mpr hM⟩

/-- **Measurable bounded subsequence extraction in normed spaces**: given measurable
`X : ℕ → Ω → E` into a normed space with measurable open sets, there exist measurable strictly
increasing random indices `m : ℕ → Ω → ℕ` and a measurable integer bound `B : Ω → ℕ` such that
for every `ω` with `∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)`, one has
`‖X (m k ω) ω‖ ≤ (B ω : ℝ)` for all `k : ℕ`. -/
theorem exists_measurable_subseq_bounded_norm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) :
    ∃ (m : ℕ → Ω → ℕ) (B : Ω → ℕ),
      (∀ k, Measurable (m k)) ∧
      Measurable B ∧
      (∀ ω k, m k ω < m (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) →
        ∀ k : ℕ, ‖X (m k ω) ω‖ ≤ (B ω : ℝ) := by
  classical
  let good : Set Ω := {ω : Ω | ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)}
  have hgood : MeasurableSet good := measurableSet_frequently_norm_bounded hX
  let Pbound : Ω → ℕ → Prop := fun ω M ↦
    (∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) ∨ ω ∉ good
  have hex_B : ∀ ω, ∃ M : ℕ, Pbound ω M := fun ω ↦ by
    by_cases hω : ω ∈ good
    · obtain ⟨M, hM⟩ := hω
      exact ⟨M, Or.inl hM⟩
    · exact ⟨0, Or.inr hω⟩
  let B : Ω → ℕ := fun ω ↦ Nat.find (hex_B ω)
  have hB_meas : Measurable B := by
    refine measurable_find hex_B fun M ↦ ?_
    have heq : {ω : Ω | Pbound ω M} =
        {ω : Ω | ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)} ∪ goodᶜ := rfl
    rw [heq]
    refine MeasurableSet.union ?_ hgood.compl
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun N ↦ ?_
    have heqN : {x : Ω | ∃ n ≥ N, ‖X n x‖ ≤ (M : ℝ)} =
        ⋃ n ≥ N, {x : Ω | ‖X n x‖ ≤ (M : ℝ)} := by
      ext x; simp
    rw [heqN]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le (hX n).norm measurable_const
  have hB_good : ∀ ω ∈ good, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (B ω : ℝ) := fun ω hω N ↦ by
    rcases Nat.find_spec (hex_B ω) with h | h
    · exact h N
    · exact absurd hω h
  let stepPred : ℕ → Ω → ℕ → Prop := fun a ω n ↦
    a ≤ n ∧ (‖X n ω‖ ≤ (B ω : ℝ) ∨ ω ∉ good)
  have hex_step : ∀ a ω, ∃ n : ℕ, stepPred a ω n := fun a ω ↦ by
    by_cases hω : ω ∈ good
    · obtain ⟨n, hn_ge, hn_le⟩ := hB_good ω hω a
      exact ⟨n, hn_ge, Or.inl hn_le⟩
    · exact ⟨a, le_rfl, Or.inr hω⟩
  let hitGe : ℕ → Ω → ℕ := fun a ω ↦ Nat.find (hex_step a ω)
  have hhit_meas : ∀ a, Measurable (hitGe a) := fun a ↦ by
    refine measurable_find (hex_step a) fun n ↦ ?_
    have heq : {ω : Ω | stepPred a ω n} =
        ({ω : Ω | a ≤ n} ∩ ({ω : Ω | ‖X n ω‖ ≤ (B ω : ℝ)} ∪ goodᶜ)) := rfl
    rw [heq]
    refine MeasurableSet.inter (by by_cases h : a ≤ n <;> simp [h]) ?_
    have hB_real_meas : Measurable fun ω ↦ (B ω : ℝ) := measurable_from_nat.comp hB_meas
    exact (measurableSet_le (hX n).norm hB_real_meas).union hgood.compl
  let m : ℕ → Ω → ℕ := Nat.rec (hitGe 0) (fun _ prev ω ↦ hitGe (prev ω + 1) ω)
  have hm_meas : ∀ k, Measurable (m k) := fun k ↦ by
    induction k with
    | zero => exact hhit_meas 0
    | succ k ih =>
      exact measurable_comp_nat (fun a ↦ hhit_meas (a + 1)) ih
  have hm_lt : ∀ ω k, m k ω < m (k + 1) ω := fun ω k ↦ by
    have hle : m k ω + 1 ≤ hitGe (m k ω + 1) ω :=
      (Nat.find_spec (hex_step (m k ω + 1) ω)).1
    exact Nat.lt_of_succ_le hle
  have hm_bdd : ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) →
      ∀ k : ℕ, ‖X (m k ω) ω‖ ≤ (B ω : ℝ) := by
    intro ω hω k
    cases k with
    | zero =>
      rcases (Nat.find_spec (hex_step 0 ω)).2 with h | h
      · exact h
      · exact absurd hω h
    | succ k =>
      rcases (Nat.find_spec (hex_step (m k ω + 1) ω)).2 with h | h
      · exact h
      · exact absurd hω h
  exact ⟨m, B, hm_meas, hB_meas, hm_lt, hm_bdd⟩

end Basic

section OneDimensional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Bounded subsequence extraction in `ℝ`**: given measurable `X : ℕ → Ω → ℝ`, there exist
measurable strictly increasing random indices `m : ℕ → Ω → ℕ` and a measurable integer bound
`B : Ω → ℕ` such that for every `ω` with `∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, |X n ω| ≤ (M : ℝ)`, one has
`|X (m k ω) ω| ≤ (B ω : ℝ)` for all `k : ℕ`. -/
theorem exists_measurable_subseq_bounded_real {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    ∃ (m : ℕ → Ω → ℕ) (B : Ω → ℕ),
      (∀ k, Measurable (m k)) ∧
      Measurable B ∧
      (∀ ω k, m k ω < m (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, |X n ω| ≤ (M : ℝ)) →
        ∀ k : ℕ, |X (m k ω) ω| ≤ (B ω : ℝ) :=
  exists_measurable_subseq_bounded_norm hX

private lemma exists_measurable_subseq_tendsto_on_bdd_real {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) {S : Set Ω} (hS : MeasurableSet S) {B : Ω → ℕ}
    (hbdd : ∀ ω ∈ S, ∀ n : ℕ, |X n ω| ≤ (B ω : ℝ)) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → ℝ),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω ∈ S, Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  classical
  let L_ereal : Ω → EReal := fun ω ↦ liminf (fun n ↦ (X n ω : EReal)) atTop
  have hL_ereal_meas : Measurable L_ereal :=
    Measurable.liminf fun n ↦ (hX n).coe_real_ereal
  let Xlim : Ω → ℝ := fun ω ↦ (L_ereal ω).toReal
  have hXlim_meas : Measurable Xlim := hL_ereal_meas.ereal_toReal
  have hL_cluster : ∀ ω ∈ S, ∀ ε : ℝ, 0 < ε →
      ∀ N : ℕ, ∃ n ≥ N, |X n ω - Xlim ω| < ε := by
    intro ω hω ε hε N
    have hbdd_real : ∀ n : ℕ, X n ω ∈ Icc (-(B ω : ℝ)) (B ω : ℝ) := fun n ↦
      abs_le.mp (hbdd ω hω n)
    have hcobdd_ereal : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (X n ω : EReal)) := by
      rw [IsCoboundedUnder]
      exact ⟨((B ω : ℝ) : EReal), fun a ha ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists
        exact hn.trans (EReal.coe_le_coe_iff.mpr (hbdd_real n).2)⟩
    have hbdd_ereal : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (X n ω : EReal)) :=
      ⟨(-(B ω : ℝ) : EReal), eventually_map.mpr (Eventually.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (hbdd_real n).1)⟩
    have hL_ge : (-(B ω : ℝ) : EReal) ≤ L_ereal ω :=
      le_liminf_of_le hcobdd_ereal (Eventually.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (hbdd_real n).1)
    have hL_le : L_ereal ω ≤ ((B ω : ℝ) : EReal) :=
      liminf_le_of_frequently_le
        (Frequently.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hbdd_real n).2) hbdd_ereal
    have hL_ne_bot : L_ereal ω ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (-(B ω : ℝ))) hL_ge)
    have hL_ne_top : L_ereal ω ≠ ⊤ :=
      ne_top_of_lt (lt_of_le_of_lt hL_le (EReal.coe_lt_top (B ω : ℝ)))
    have hL_coe : ((Xlim ω : ℝ) : EReal) = L_ereal ω :=
      EReal.coe_toReal hL_ne_top hL_ne_bot
    have h_lt : L_ereal ω < ((Xlim ω + ε : ℝ) : EReal) := by
      rw [← hL_coe]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    have h_gt : ((Xlim ω - ε : ℝ) : EReal) < L_ereal ω := by
      rw [← hL_coe]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    have h_ev : ∀ᶠ n : ℕ in atTop, ((Xlim ω - ε : ℝ) : EReal) < (X n ω : EReal) :=
      eventually_lt_of_lt_liminf h_gt hbdd_ereal
    have h_fr : ∃ᶠ n : ℕ in atTop, (X n ω : EReal) < ((Xlim ω + ε : ℝ) : EReal) :=
      frequently_lt_of_liminf_lt hcobdd_ereal h_lt
    obtain ⟨n, hnN, hn_fr, hn_ev⟩ := (frequently_atTop.mp (h_fr.and_eventually h_ev)) N
    refine ⟨n, hnN, abs_lt.mpr ⟨?_, ?_⟩⟩
    · have := EReal.coe_lt_coe_iff.mp hn_ev
      linarith
    · have := EReal.coe_lt_coe_iff.mp hn_fr
      linarith
  let winPred : ℕ → ℕ → Ω → ℕ → Prop := fun j a ω n ↦
    a ≤ n ∧ (|X n ω - Xlim ω| < (1 : ℝ) / ((j : ℝ) + 1) ∨ ω ∉ S)
  have hex_win : ∀ j a ω, ∃ n : ℕ, winPred j a ω n := fun j a ω ↦ by
    by_cases hω : ω ∈ S
    · have hpos : (0 : ℝ) < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
      obtain ⟨n, hna, hn_lt⟩ := hL_cluster ω hω ((1 : ℝ) / ((j : ℝ) + 1)) hpos a
      exact ⟨n, hna, Or.inl hn_lt⟩
    · exact ⟨a, le_rfl, Or.inr hω⟩
  let nextWin : ℕ → ℕ → Ω → ℕ := fun j a ω ↦ Nat.find (hex_win j a ω)
  have hnextWin_meas : ∀ j a, Measurable (nextWin j a) := fun j a ↦ by
    refine measurable_find (hex_win j a) fun n ↦ ?_
    have heq : {ω : Ω | winPred j a ω n} =
        ({ω : Ω | a ≤ n} ∩
          ({ω : Ω | |X n ω - Xlim ω| < (1 : ℝ) / ((j : ℝ) + 1)} ∪ Sᶜ)) := rfl
    rw [heq]
    refine MeasurableSet.inter (by by_cases h : a ≤ n <;> simp [h]) ?_
    have hdist : Measurable fun ω ↦ |X n ω - Xlim ω| := ((hX n).sub hXlim_meas).norm
    exact (measurableSet_lt hdist measurable_const).union hS.compl
  let subseq : ℕ → Ω → ℕ :=
    Nat.rec (nextWin 0 0) (fun j prev ω ↦ nextWin (j + 1) (prev ω + 1) ω)
  have hsubseq_meas : ∀ j, Measurable (subseq j) := fun j ↦ by
    induction j with
    | zero => exact hnextWin_meas 0 0
    | succ j ih =>
      exact measurable_comp_nat (fun a ↦ hnextWin_meas (j + 1) (a + 1)) ih
  have hsubseq_lt : ∀ ω j, subseq j ω < subseq (j + 1) ω := fun ω j ↦ by
    have hle : subseq j ω + 1 ≤ nextWin (j + 1) (subseq j ω + 1) ω :=
      (Nat.find_spec (hex_win (j + 1) (subseq j ω + 1) ω)).1
    exact Nat.lt_of_succ_le hle
  have hsubseq_close :
      ∀ ω ∈ S, ∀ j : ℕ, |X (subseq j ω) ω - Xlim ω| < (1 : ℝ) / ((j : ℝ) + 1) := by
    intro ω hω j
    cases j with
    | zero =>
      rcases (Nat.find_spec (hex_win 0 0 ω)).2 with h | h
      · exact h
      · exact absurd hω h
    | succ j =>
      rcases (Nat.find_spec (hex_win (j + 1) (subseq j ω + 1) ω)).2 with h | h
      · exact h
      · exact absurd hω h
  refine ⟨subseq, Xlim, hsubseq_meas, hXlim_meas, hsubseq_lt, fun ω hω ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
  refine ⟨J, fun j hj ↦ ?_⟩
  have hdist : dist (X (subseq j ω) ω) (Xlim ω) = |X (subseq j ω) ω - Xlim ω| := rfl
  rw [hdist]
  have h1 := hsubseq_close ω hω j
  have h2 : (1 : ℝ) / ((j : ℝ) + 1) ≤ (1 : ℝ) / ((J : ℝ) + 1) := by
    gcongr
  exact lt_of_lt_of_le h1 (h2.trans hJ.le)

/-- **1D measurable subsequence extraction (Kabanov–Stricker)**: given measurable
`X : ℕ → Ω → ℝ` on an arbitrary measurable space `Ω`, there exist measurable functions
`subseq : ℕ → Ω → ℕ` and `Xlim : Ω → ℝ` such that `ω ↦ subseq k ω` is strictly increasing for
every `ω` and `X (subseq k ω) ω → Xlim ω` for every `ω` at which `X · ω` is frequently bounded. -/
theorem exists_measurable_subseq_tendsto_real {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → ℝ),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, |X n ω| ≤ (M : ℝ)) →
        Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  obtain ⟨m, B, hm_meas, _, hm_lt, hm_bdd⟩ := exists_measurable_subseq_bounded_real hX
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (m k ω) ω
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ measurable_comp_nat hX (hm_meas k)
  let good : Set Ω := {ω : Ω | ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, |X n ω| ≤ (M : ℝ)}
  have hgood : MeasurableSet good := measurableSet_frequently_bounded_real hX
  obtain ⟨idx, Xlim, hidx_meas, hXlim_meas, hidx_lt, hidx_tend⟩ :=
    exists_measurable_subseq_tendsto_on_bdd_real hY_meas hgood hm_bdd
  let subseq : ℕ → Ω → ℕ := fun k ω ↦ m (idx k ω) ω
  have hsub_meas : ∀ k, Measurable (subseq k) := fun k ↦
    measurable_comp_nat hm_meas (hidx_meas k)
  have hm_strict : ∀ ω, StrictMono fun k ↦ m k ω := fun ω ↦
    strictMono_nat_of_lt_succ (hm_lt ω)
  have hsub_lt : ∀ ω k, subseq k ω < subseq (k + 1) ω := fun ω k ↦
    hm_strict ω (hidx_lt ω k)
  exact ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, hidx_tend⟩

end OneDimensional

section FiniteDimensional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Bounded subsequence extraction in `Fin d → ℝ`**: given measurable `X : ℕ → Ω → Fin d → ℝ`,
there exist measurable strictly increasing random indices `m : ℕ → Ω → ℕ` and a measurable
integer bound `B : Ω → ℕ` such that `‖X (m k ω) ω‖ ≤ B ω` for all `k` whenever `X · ω` is
frequently bounded. -/
theorem exists_measurable_subseq_bounded_pi (d : ℕ) {X : ℕ → Ω → Fin d → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    ∃ (m : ℕ → Ω → ℕ) (B : Ω → ℕ),
      (∀ k, Measurable (m k)) ∧
      Measurable B ∧
      (∀ ω k, m k ω < m (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) →
        ∀ k : ℕ, ‖X (m k ω) ω‖ ≤ (B ω : ℝ) :=
  exists_measurable_subseq_bounded_norm hX

private theorem exists_measurable_subseq_tendsto_on_bdd_pi :
    ∀ (d : ℕ) {X : ℕ → Ω → Fin d → ℝ} {S : Set Ω} {B : Ω → ℕ},
      (∀ n, Measurable (X n)) →
      MeasurableSet S →
      (∀ ω ∈ S, ∀ n : ℕ, ‖X n ω‖ ≤ (B ω : ℝ)) →
      ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → Fin d → ℝ),
        (∀ k, Measurable (subseq k)) ∧
        Measurable Xlim ∧
        (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
        ∀ ω ∈ S, Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω))
  | 0, X, _, _, _, _, _ => by
    refine ⟨fun k _ ↦ k, fun _ ↦ Fin.elim0, fun _ ↦ measurable_const, measurable_const,
      fun _ k ↦ Nat.lt_succ_self k, fun ω _ ↦ ?_⟩
    rw [tendsto_pi_nhds]
    intro i
    exact i.elim0
  | d + 1, X, S, B, hX, hS, hbdd => by
    let X₀ : ℕ → Ω → ℝ := fun n ω ↦ X n ω 0
    have hX₀ : ∀ n, Measurable (X₀ n) := fun n ↦ (measurable_pi_apply 0).comp (hX n)
    have hX₀_bdd : ∀ ω ∈ S, ∀ n : ℕ, |X₀ n ω| ≤ (B ω : ℝ) := fun ω hω n ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (X n ω) 0).trans (hbdd ω hω n)
    obtain ⟨sub₀, L₀, hsub₀_meas, hL₀_meas, hsub₀_lt, hsub₀_tend⟩ :=
      exists_measurable_subseq_tendsto_on_bdd_real hX₀ hS hX₀_bdd
    let Xtail : ℕ → Ω → Fin d → ℝ := fun k ω ↦ Fin.tail (X (sub₀ k ω) ω)
    have hXtail : ∀ k, Measurable (Xtail k) := fun k ↦ by
      rw [measurable_pi_iff]
      intro i
      exact measurable_comp_nat (fun n ↦ (measurable_pi_apply i.succ).comp (hX n)) (hsub₀_meas k)
    have hXtail_bdd : ∀ ω ∈ S, ∀ k : ℕ, ‖Xtail k ω‖ ≤ (B ω : ℝ) := fun ω hω k ↦ by
      rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
      intro i
      exact (norm_le_pi_norm (X (sub₀ k ω) ω) i.succ).trans (hbdd ω hω (sub₀ k ω))
    obtain ⟨sub₁, Ltail, hsub₁_meas, hLtail_meas, hsub₁_lt, hsub₁_tend⟩ :=
      exists_measurable_subseq_tendsto_on_bdd_pi d hXtail hS hXtail_bdd
    let subseq : ℕ → Ω → ℕ := fun k ω ↦ sub₀ (sub₁ k ω) ω
    let Xlim : Ω → Fin (d + 1) → ℝ := fun ω ↦ Fin.cons (L₀ ω) (Ltail ω)
    have hsub_meas : ∀ k, Measurable (subseq k) := fun k ↦
      measurable_comp_nat hsub₀_meas (hsub₁_meas k)
    have hXlim_meas : Measurable Xlim := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Xlim] using hL₀_meas
      · simpa [Xlim] using measurable_pi_iff.mp hLtail_meas j
    have hsub₀_strict : ∀ ω, StrictMono fun k ↦ sub₀ k ω := fun ω ↦
      strictMono_nat_of_lt_succ (hsub₀_lt ω)
    have hsub₁_strict : ∀ ω, StrictMono fun k ↦ sub₁ k ω := fun ω ↦
      strictMono_nat_of_lt_succ (hsub₁_lt ω)
    have hsub_lt : ∀ ω k, subseq k ω < subseq (k + 1) ω := fun ω k ↦
      hsub₀_strict ω (hsub₁_lt ω k)
    refine ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, fun ω hω ↦ ?_⟩
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : Tendsto (fun k ↦ X₀ (subseq k ω) ω) atTop (𝓝 (L₀ ω)) :=
        (hsub₀_tend ω hω).comp (hsub₁_strict ω).tendsto_atTop
      simpa [Xlim, X₀, subseq] using h0
    · have hj : Tendsto (fun k ↦ Xtail (sub₁ k ω) ω j) atTop (𝓝 (Ltail ω j)) :=
        (tendsto_pi_nhds.mp (hsub₁_tend ω hω)) j
      simpa [Xlim, Xtail, subseq, Fin.tail] using hj

/-- **Product-space measurable subsequence extraction (`Fin d → ℝ`)**: given measurable
`X : ℕ → Ω → Fin d → ℝ` on an arbitrary measurable space `Ω`, there exist measurable random
indices `subseq : ℕ → Ω → ℕ` (`∀ ω k, subseq k ω < subseq (k + 1) ω`) and a measurable limit
`Xlim : Ω → Fin d → ℝ` such that `X (subseq k ω) ω → Xlim ω` for every `ω` at which `X · ω`
is frequently norm-bounded. -/
theorem exists_measurable_subseq_tendsto_pi (d : ℕ) {X : ℕ → Ω → Fin d → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → Fin d → ℝ),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) →
        Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  obtain ⟨m, B, hm_meas, _, hm_lt, hm_bdd⟩ := exists_measurable_subseq_bounded_pi d hX
  let Y : ℕ → Ω → Fin d → ℝ := fun k ω ↦ X (m k ω) ω
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ measurable_comp_nat hX (hm_meas k)
  let good : Set Ω := {ω : Ω | ∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)}
  have hgood : MeasurableSet good := measurableSet_frequently_norm_bounded hX
  obtain ⟨idx, Xlim, hidx_meas, hXlim_meas, hidx_lt, hidx_tend⟩ :=
    exists_measurable_subseq_tendsto_on_bdd_pi d hY_meas hgood hm_bdd
  let subseq : ℕ → Ω → ℕ := fun k ω ↦ m (idx k ω) ω
  have hsub_meas : ∀ k, Measurable (subseq k) := fun k ↦
    measurable_comp_nat hm_meas (hidx_meas k)
  have hm_strict : ∀ ω, StrictMono fun k ↦ m k ω := fun ω ↦
    strictMono_nat_of_lt_succ (hm_lt ω)
  have hsub_lt : ∀ ω k, subseq k ω < subseq (k + 1) ω := fun ω k ↦
    hm_strict ω (hidx_lt ω k)
  exact ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, hidx_tend⟩

/-- **Kabanov–Stricker deterministic measurable subsequence extraction**: given measurable
functions `X : ℕ → Ω → E` into a finite-dimensional real normed Borel space `E` on an
arbitrary measurable space `Ω`, there exist measurable strictly increasing random indices
`subseq : ℕ → Ω → ℕ` and a measurable limit `Xlim : Ω → E` such that
`X (subseq k ω) ω → Xlim ω` at every `ω` where `n ↦ X n ω` is frequently bounded in norm. -/
theorem exists_measurable_subseq_tendsto_of_frequently_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → E),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω, (∃ M : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖X n ω‖ ≤ (M : ℝ)) →
        Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ := b.equivFunL
  let Y : ℕ → Ω → Fin (Module.finrank ℝ E) → ℝ := fun n ω ↦ e (X n ω)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ e.continuous.measurable.comp (hX n)
  obtain ⟨subseq, Ylim, hsub_meas, hYlim_meas, hsub_lt, hY_tend⟩ :=
    exists_measurable_subseq_tendsto_pi (Module.finrank ℝ E) hY
  let Xlim : Ω → E := fun ω ↦ e.symm (Ylim ω)
  have hXlim_meas : Measurable Xlim := e.symm.continuous.measurable.comp hYlim_meas
  refine ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, fun ω hω ↦ ?_⟩
  obtain ⟨M, hM⟩ := hω
  obtain ⟨K, hK⟩ := exists_nat_ge (‖(e : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖ * (M : ℝ))
  have hY_bdd : ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, ‖Y n ω‖ ≤ (K : ℝ) := by
    refine ⟨K, fun N ↦ ?_⟩
    obtain ⟨n, hnN, hnM⟩ := hM N
    refine ⟨n, hnN, ?_⟩
    exact ((e : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ).le_opNorm_of_le hnM).trans hK
  have htend : Tendsto (fun k ↦ e.symm (Y (subseq k ω) ω)) atTop (𝓝 (Xlim ω)) :=
    (e.symm.continuous.tendsto (Ylim ω)).comp (hY_tend ω hY_bdd)
  exact htend.congr fun k ↦ e.symm_apply_apply (X (subseq k ω) ω)

/-- **`liminf`-form deterministic Kabanov–Stricker extraction**: on any measurable space `Ω`, a
sequence of measurable functions `X : ℕ → Ω → E` into a finite-dimensional real normed Borel
space admits measurable strictly increasing random indices `subseq : ℕ → Ω → ℕ` and a
measurable limit `Xlim : Ω → E` converging at every `ω` where
`liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤`. -/
theorem exists_measurable_subseq_tendsto_of_liminf_lt_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → E),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤ →
        Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  obtain ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, htend⟩ :=
    exists_measurable_subseq_tendsto_of_frequently_bounded hX
  refine ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, fun ω hω ↦ ?_⟩
  exact htend ω ((liminf_ereal_norm_lt_top_iff_frequently_nat_bounded (fun n ↦ X n ω)).mp hω)

end FiniteDimensional

section MeasureAndSubSigmaAlgebra

variable {Ω : Type*}

/-- **Kabanov–Stricker measurable subsequence lemma (measure-space version)**: for any
measurable space `(Ω, μ)` (without completeness or `σ`-finiteness assumptions) and measurable
`X : ℕ → Ω → E` into a finite-dimensional real normed Borel space `E` satisfying
`∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤`, there exist measurable strictly
increasing random indices `subseq : ℕ → Ω → ℕ` and a measurable limit `Xlim : Ω → E` such that
`X (subseq k ω) ω → Xlim ω` for `μ`-almost every `ω`. -/
theorem exists_measurable_subseq_tendsto_ae [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n))
    (hlim : ∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → E),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  obtain ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, htend⟩ :=
    exists_measurable_subseq_tendsto_of_liminf_lt_top hX
  exact ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, hlim.mono fun ω hω ↦ htend ω hω⟩

/-- **A.e.-measurable Kabanov–Stricker subsequence lemma**: if `X : ℕ → Ω → E` are
`μ`-almost everywhere measurable into a finite-dimensional real normed Borel space `E` and
`∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤`, there exist measurable strictly
increasing random indices `subseq : ℕ → Ω → ℕ` and a measurable limit `Xlim : Ω → E` such that
`X (subseq k ω) ω → Xlim ω` for `μ`-almost every `ω`. -/
theorem exists_measurable_subseq_tendsto_aemeasurable_ae [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hX : ∀ n, AEMeasurable (X n) μ)
    (hlim : ∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → E),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  let Y : ℕ → Ω → E := fun n ↦ (hX n).mk (X n)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ (hX n).measurable_mk
  have hY_ae : ∀ᵐ ω ∂μ, ∀ n, X n ω = Y n ω :=
    ae_all_iff.mpr fun n ↦ (hX n).ae_eq_mk
  have hY_lim : ∀ᵐ ω ∂μ, liminf (fun n ↦ (‖Y n ω‖ : EReal)) atTop < ⊤ := by
    filter_upwards [hlim, hY_ae] with ω hω hXY
    simpa [hXY] using hω
  obtain ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, hY_tend⟩ :=
    exists_measurable_subseq_tendsto_ae hY_meas hY_lim
  refine ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, ?_⟩
  filter_upwards [hY_tend, hY_ae] with ω hω hXY
  have hfun : (fun k ↦ X (subseq k ω) ω) = fun k ↦ Y (subseq k ω) ω :=
    funext fun k ↦ hXY (subseq k ω)
  simpa [hfun] using hω

/-- **Sub-`σ`-algebra Kabanov–Stricker extraction**: if `m ≤ m₀` is a sub-`σ`-algebra on `Ω`,
`X : ℕ → Ω → E` are `m`-measurable, and
`∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤`, then there exist `m`-measurable
strictly increasing random indices `subseq : ℕ → Ω → ℕ` and an `m`-measurable limit
`Xlim : Ω → E` such that `X (subseq k ω) ω → Xlim ω` for `μ`-almost every `ω`. -/
theorem exists_measurable_subseq_tendsto_trim_ae {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : @Measure Ω m₀} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable[m] (X n))
    (hlim : ∀ᵐ ω ∂μ, liminf (fun n ↦ (‖X n ω‖ : EReal)) atTop < ⊤) :
    ∃ (subseq : ℕ → Ω → ℕ) (Xlim : Ω → E),
      (∀ k, Measurable[m] (subseq k)) ∧
      Measurable[m] Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  let _ := hm
  obtain ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, htend⟩ :=
    @exists_measurable_subseq_tendsto_of_liminf_lt_top Ω m E _ _ _ _ _ X hX
  exact ⟨subseq, Xlim, hsub_meas, hXlim_meas, hsub_lt, hlim.mono fun ω hω ↦ htend ω hω⟩

end MeasureAndSubSigmaAlgebra

section Examples

/-- Oscillating test sequence `n ↦ (-1 : ℝ) ^ n * ω` on `ℝ`, which fails to converge for
nonzero `ω` yet remains uniformly bounded at each `ω` and satisfies `liminf |X_n(ω)| < ∞`. -/
@[expose] noncomputable def oscillatingSignSeq (n : ℕ) (ω : ℝ) : ℝ := (-1 : ℝ) ^ n * ω

/-- Evaluation formula for `MeasureTheory.oscillatingSignSeq`. -/
theorem oscillatingSignSeq_apply (n : ℕ) (ω : ℝ) :
    oscillatingSignSeq n ω = (-1 : ℝ) ^ n * ω := rfl

private lemma measurable_oscillatingSignSeq (n : ℕ) : Measurable (oscillatingSignSeq n) :=
  measurable_const.mul measurable_id

/-- **Oscillating example on `ℝ`**: `oscillatingSignSeq` is measurable, satisfies
`liminf (fun n ↦ (‖oscillatingSignSeq n ω‖ : EReal)) atTop < ⊤` for every `ω : ℝ`, admits
the measurable convergent subsequence `subseq k _ = 2 * k` with limit `Xlim ω = ω`, and also
satisfies the abstract Kabanov–Stricker extraction on `(ℝ, volume)`. -/
theorem exists_measurable_subseq_tendsto_oscillatingSignSeq :
    (∀ ω : ℝ, liminf (fun n ↦ (‖oscillatingSignSeq n ω‖ : EReal)) atTop < ⊤) ∧
    (∃ (subseq : ℕ → ℝ → ℕ) (Xlim : ℝ → ℝ),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ ω : ℝ, Tendsto (fun k ↦ oscillatingSignSeq (subseq k ω) ω) atTop (𝓝 (Xlim ω))) ∧
    (∃ (subseq : ℕ → ℝ → ℕ) (Xlim : ℝ → ℝ),
      (∀ k, Measurable (subseq k)) ∧
      Measurable Xlim ∧
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ᵐ ω ∂volume, Tendsto (fun k ↦ oscillatingSignSeq (subseq k ω) ω) atTop (𝓝 (Xlim ω))) := by
  have hlim : ∀ ω : ℝ, liminf (fun n ↦ (‖oscillatingSignSeq n ω‖ : EReal)) atTop < ⊤ := by
    intro ω
    rw [liminf_ereal_norm_lt_top_iff_frequently_bounded]
    refine ⟨|ω|, Frequently.of_forall fun n ↦ ?_⟩
    simp [oscillatingSignSeq_apply, Real.norm_eq_abs]
  refine ⟨hlim, ?_, ?_⟩
  · refine ⟨fun k _ ↦ 2 * k, id, fun _ ↦ measurable_const, measurable_id,
      fun _ k ↦ by dsimp only; omega, fun ω ↦ ?_⟩
    have hconst : (fun k : ℕ ↦ oscillatingSignSeq (2 * k) ω) = fun _ ↦ ω := by
      ext k
      simp [oscillatingSignSeq_apply, pow_mul]
    rw [hconst]
    exact tendsto_const_nhds
  · exact exists_measurable_subseq_tendsto_ae measurable_oscillatingSignSeq
      (Eventually.of_forall hlim)

/-- Divergent negative test sequence `n ↦ (n : ℝ)` on `ℝ`, whose lower limit is `⊤` everywhere. -/
@[expose] noncomputable def divergingNatSeq (n : ℕ) (_ω : ℝ) : ℝ := (n : ℝ)

/-- Evaluation formula for `MeasureTheory.divergingNatSeq`. -/
theorem divergingNatSeq_apply (n : ℕ) (ω : ℝ) : divergingNatSeq n ω = (n : ℝ) := rfl

/-- **Divergent example on `ℝ`**: `divergingNatSeq` is measurable, fails frequent boundedness at
every `ω : ℝ` (so `liminf (fun n ↦ (‖divergingNatSeq n ω‖ : EReal)) atTop = ⊤`), and admits no
strictly increasing subsequence converging `volume`-almost everywhere (nor at any single point
`ω : ℝ`). -/
theorem not_exists_subseq_tendsto_divergingNatSeq :
    (∀ ω : ℝ, ¬ liminf (fun n ↦ (‖divergingNatSeq n ω‖ : EReal)) atTop < ⊤) ∧
    (∀ ω : ℝ, ¬ ∃ (φ : ℕ → ℕ) (L : ℝ),
      StrictMono φ ∧ Tendsto (fun k ↦ divergingNatSeq (φ k) ω) atTop (𝓝 L)) ∧
    ¬ ∃ (subseq : ℕ → ℝ → ℕ) (Xlim : ℝ → ℝ),
      (∀ ω k, subseq k ω < subseq (k + 1) ω) ∧
      ∀ᵐ ω ∂volume, Tendsto (fun k ↦ divergingNatSeq (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
  have hnot_lim : ∀ ω : ℝ, ¬ liminf (fun n ↦ (‖divergingNatSeq n ω‖ : EReal)) atTop < ⊤ := by
    intro ω hlt
    rw [liminf_ereal_norm_lt_top_iff_frequently_bounded] at hlt
    obtain ⟨M, hM⟩ := hlt
    obtain ⟨N, hMN⟩ := exists_nat_gt M
    obtain ⟨n, hnN, hnM⟩ := (frequently_atTop.mp hM) N
    have hle : (n : ℝ) ≤ M := by
      simpa [divergingNatSeq_apply, Real.norm_eq_abs] using hnM
    have hlt' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    linarith
  have hnot_pt : ∀ ω : ℝ, ¬ ∃ (φ : ℕ → ℕ) (L : ℝ),
      StrictMono φ ∧ Tendsto (fun k ↦ divergingNatSeq (φ k) ω) atTop (𝓝 L) := by
    rintro ω ⟨φ, L, hφ, htend⟩
    have hbdd : ∃ N : ℕ, ∀ k ≥ N, |divergingNatSeq (φ k) ω - L| < 1 :=
      Metric.tendsto_atTop.mp htend 1 zero_lt_one
    obtain ⟨N, hN⟩ := hbdd
    obtain ⟨K, hKL⟩ := exists_nat_gt (L + 1)
    set k := max N K
    have hk_bound := hN k (le_max_left N K)
    have hge : (K : ℝ) ≤ (φ k : ℝ) := by
      have hk1 : K ≤ k := le_max_right N K
      have hk2 : k ≤ φ k := hφ.id_le k
      exact Nat.cast_le.mpr (hk1.trans hk2)
    have habs : (φ k : ℝ) - L < 1 := (abs_lt.mp hk_bound).2
    linarith
  refine ⟨hnot_lim, hnot_pt, ?_⟩
  rintro ⟨subseq, Xlim, hsub_lt, hae⟩
  have h_nonempty : ∃ ω : ℝ,
      Tendsto (fun k ↦ divergingNatSeq (subseq k ω) ω) atTop (𝓝 (Xlim ω)) := by
    by_contra hnone
    push Not at hnone
    have hnull : volume (univ : Set ℝ) = 0 :=
      measure_mono_null (fun ω _ ↦ hnone ω) (ae_iff.mp hae)
    have hpos : (0 : ENNReal) < volume (Icc (0 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
    have hle : volume (Icc (0 : ℝ) 1) ≤ volume (univ : Set ℝ) := measure_mono (subset_univ _)
    rw [hnull] at hle
    exact (lt_of_lt_of_le hpos hle).false
  obtain ⟨ω, hω⟩ := h_nonempty
  exact hnot_pt ω ⟨fun k ↦ subseq k ω, Xlim ω, strictMono_nat_of_lt_succ (hsub_lt ω), hω⟩

end Examples

end MeasureTheory
