module

public import PaperLib.Analysis.Complex.BlochCarleson.CarlesonSeparation
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Tail Stability, Subsequence Inheritance, and Power Preservation for Uniformly Separated Sequences

Stability properties of uniformly Blaschke separated (Carleson interpolating) sequences in the open
unit disc $B(0, 1) \subset \mathbb{C}$: boundary accumulation of moduli, inheritance under
injective reindexing and radial-modulus domination, stability under finite modification (cofinite
tails, index shifts, and prepending points), and stability under positive integer powers for
sequences with strictly increasing uniformly separated moduli.

## Main declarations

* `Complex.tendsto_norm_one_cofinite_of_isBlaschkeSeq`,
  `Complex.tendsto_norm_one_of_isBlaschkeSeq`,
  `Complex.tendsto_norm_one_cofinite_of_isUniformlySeparatedSeq`,
  `Complex.tendsto_norm_one_of_isUniformlySeparatedSeq`: moduli of Blaschke and uniformly
  separated sequences tend to $1$ along `Filter.cofinite` (and `Filter.atTop` on $\mathbb{N}$).
* `Complex.IsUniformlySeparatedSeq.comp_injective`, `Complex.IsUniformlySeparatedSeq.subtype`,
  `Complex.IsUniformlySeparatedSeq.of_norm`: inheritance of uniform Blaschke separation under
  injective maps, subtypes, and radial-modulus domination.
* `Complex.IsUniformlySeparatedSeq.of_cofinite`, `Complex.IsUniformlySeparatedSeq.of_nat_add`,
  `Complex.IsUniformlySeparatedSeq.of_nat_ge`, `Complex.isUniformlySeparatedSeq_nat_add_iff`,
  `Complex.IsUniformlySeparatedSeq.option_elim`, `Complex.IsUniformlySeparatedSeq.cons`:
  stability of uniform Blaschke separation under finite modifications, tails, and prepending
  distinct points in $B(0, 1)$.
* `Complex.isUniformlySeparatedSeq_pow_of_strictMono_norm`: power stability $k \mapsto z_k^N$
  ($N \ge 1$) for sequences in $B(0, 1)$ with strictly increasing uniformly separated moduli.
* Concrete examples and counterexamples:
  `Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq_cons_zero`,
  `Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq_pow`,
  `Complex.not_isUniformlySeparatedSeq_harmonicRadialSeq_add`, and
  `Complex.not_isUniformlySeparatedSeq_dyadicBlaschkeSeq_cons_head`.

## References

* Ole Christensen, Marzieh Hasannasab, Friedrich Philipp, Diana Stoeva, *The mystery of Carleson
  frames*, arXiv:2312.11978 (2023) (source licensed under CC0 1.0).
-/

public section

namespace Complex

open Filter Metric Set Topology

/-! ### 1. Boundary Convergence of Blaschke and Uniformly Separated Sequences -/

section BoundaryConvergence

/-- The moduli of any Blaschke sequence `z : ι → ℂ` in `Metric.ball (0 : ℂ) 1` tend to `1` along
`Filter.cofinite`. -/
theorem tendsto_norm_one_cofinite_of_isBlaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) :
    Tendsto (fun k : ι ↦ ‖z k‖) cofinite (𝓝 1) := by
  have h0 : Tendsto (fun k : ι ↦ 1 - ‖z k‖) cofinite (𝓝 0) :=
    (isBlaschkeSeq_iff.mp hz).2.tendsto_cofinite_zero
  have h1 : Tendsto (fun k : ι ↦ (1 : ℝ) - (1 - ‖z k‖)) cofinite (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  simpa only [sub_sub_cancel, sub_zero] using h1

/-- The moduli of any $\mathbb{N}$-indexed Blaschke sequence `z : ℕ → ℂ` tend to `1` as
`k → ∞`. -/
theorem tendsto_norm_one_of_isBlaschkeSeq {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) :
    Tendsto (fun k : ℕ ↦ ‖z k‖) atTop (𝓝 1) := by
  rw [← Nat.cofinite_eq_atTop]
  exact tendsto_norm_one_cofinite_of_isBlaschkeSeq hz

/-- The moduli of any uniformly Blaschke separated sequence `z : ι → ℂ` tend to `1` along
`Filter.cofinite`. -/
theorem tendsto_norm_one_cofinite_of_isUniformlySeparatedSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) :
    Tendsto (fun k : ι ↦ ‖z k‖) cofinite (𝓝 1) :=
  tendsto_norm_one_cofinite_of_isBlaschkeSeq hz.isBlaschkeSeq

/-- The moduli of any $\mathbb{N}$-indexed uniformly Blaschke separated sequence `z : ℕ → ℂ` tend
to `1` as `k → ∞`. -/
theorem tendsto_norm_one_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : IsUniformlySeparatedSeq z) :
    Tendsto (fun k : ℕ ↦ ‖z k‖) atTop (𝓝 1) :=
  tendsto_norm_one_of_isBlaschkeSeq hz.isBlaschkeSeq

end BoundaryConvergence

/-! ### 2. Subsequence Inheritance and Radial-Modulus Domination -/

section SubsequenceAndNorm

private lemma multipliable_and_le_tprod_of_forall_finset_prod_ge {α : Type*} {f : α → ℝ} {δ : ℝ}
    (hf1 : ∀ a, f a ≤ 1) (hδ : 0 < δ)
    (hprod : ∀ s : Finset α, δ ≤ ∏ a ∈ s, f a) :
    Multipliable f ∧ δ ≤ ∏' a, f a := by
  have hf_ge : ∀ a : α, δ ≤ f a := fun a ↦ by simpa using hprod {a}
  have hf_pos : ∀ a : α, 0 < f a := fun a ↦ hδ.trans_le (hf_ge a)
  have hu : Summable (fun a : α ↦ -Real.log (f a)) := by
    refine summable_of_sum_le
      (fun a ↦ neg_nonneg.mpr (Real.log_nonpos (hf_pos a).le (hf1 a)))
      (c := -Real.log δ) fun s ↦ ?_
    have hexp : δ ≤ Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
      calc δ ≤ ∏ a ∈ s, f a := hprod s
        _ = ∏ a ∈ s, Real.exp (Real.log (f a)) :=
            Finset.prod_congr rfl fun a _ ↦ (Real.exp_log (hf_pos a)).symm
        _ = Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
            rw [← Finset.sum_neg_distrib, ← Real.exp_sum]
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ (neg_neg _).symm
    have hlog := Real.log_le_log hδ hexp
    rw [Real.log_exp] at hlog
    linarith
  have hhp : HasProd f (Real.exp (-∑' a : α, -Real.log (f a))) :=
    hu.hasSum.neg.rexp.congr fun s ↦ Finset.prod_congr rfl fun a _ ↦ by
      dsimp [Function.comp]; rw [neg_neg, Real.exp_log (hf_pos a)]
  exact ⟨hhp.multipliable, ge_of_tendsto hhp.multipliable.hasProd (Eventually.of_forall hprod)⟩

private lemma tprod_le_finset_prod_of_le_one {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) (hm : Multipliable f) (s : Finset α) :
    ∏' a, f a ≤ ∏ a ∈ s, f a :=
  le_of_tendsto hm.hasProd <| by
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun a _ ↦ hf0 a) (fun a _ _ ↦ hf1 a)

/-- Uniform Blaschke separation is inherited under composition with any injective map
`f : ι' → ι`. -/
theorem IsUniformlySeparatedSeq.comp_injective {ι ι' : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) {f : ι' → ι} (hf : Function.Injective f) :
    IsUniformlySeparatedSeq (z ∘ f) := by
  obtain ⟨hzb, δ, hδ, hsep⟩ := isUniformlySeparatedSeq_iff.mp hz
  refine isUniformlySeparatedSeq_iff.mpr ⟨fun k ↦ hzb (f k), δ, hδ, fun k ↦ ?_⟩
  refine multipliable_and_le_tprod_of_forall_finset_prod_ge
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb (f j.val)) (hzb (f k))).le)
    hδ fun s ↦ ?_
  let emb : {j : ι' // j ≠ k} ↪ {i : ι // i ≠ f k} :=
    ⟨fun j ↦ ⟨f j.val, fun h ↦ j.property (hf h)⟩,
      fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))⟩
  obtain ⟨hm, hge⟩ := hsep (f k)
  calc δ ≤ ∏' i : {i : ι // i ≠ f k}, TauCeti.pseudoHyperbolicExpr (z i.val) (z (f k)) := hge
    _ ≤ ∏ i ∈ s.map emb, TauCeti.pseudoHyperbolicExpr (z i.val) (z (f k)) :=
        tprod_le_finset_prod_of_le_one
          (fun i ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (fun i ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb i.val) (hzb (f k))).le)
          hm (s.map emb)
    _ = ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr ((z ∘ f) j.val) ((z ∘ f) k) := by
        rw [Finset.prod_map]
        rfl

/-- Restriction of a uniformly Blaschke separated sequence `z : ι → ℂ` to any index subset
`S : Set ι` remains uniformly Blaschke separated. -/
theorem IsUniformlySeparatedSeq.subtype {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) (S : Set ι) :
    IsUniformlySeparatedSeq (fun j : S ↦ z j.val) :=
  hz.comp_injective Subtype.val_injective

private lemma pseudoHyperbolicExpr_norm_le {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    TauCeti.pseudoHyperbolicExpr (‖a‖ : ℂ) (‖b‖ : ℂ) ≤ TauCeti.pseudoHyperbolicExpr a b := by
  have hden_pos : 0 < 1 - ‖a‖ * ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hrho : TauCeti.pseudoHyperbolicExpr (‖a‖ : ℂ) (‖b‖ : ℂ) =
      |‖a‖ - ‖b‖| / (1 - ‖a‖ * ‖b‖) := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Complex.conj_ofReal,
      show (1 : ℂ) - (‖b‖ : ℂ) * (‖a‖ : ℂ) = ((1 - ‖a‖ * ‖b‖ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg hden_pos.le]
  rw [hrho]
  exact TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one ha hb

/-- If the radial modulus sequence `k ↦ (‖z k‖ : ℂ)` is uniformly Blaschke separated, then `z`
itself is uniformly Blaschke separated. -/
theorem IsUniformlySeparatedSeq.of_norm {ι : Type*} {z : ι → ℂ}
    (hnorm : IsUniformlySeparatedSeq (fun k : ι ↦ (‖z k‖ : ℂ))) :
    IsUniformlySeparatedSeq z := by
  obtain ⟨hnb, δ, hδ, hsep⟩ := isUniformlySeparatedSeq_iff.mp hnorm
  have hzb : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    have hk := mem_ball_zero_iff.mp (hnb k)
    rw [Complex.norm_of_nonneg (norm_nonneg (z k))] at hk
    exact mem_ball_zero_iff.mpr hk
  refine isUniformlySeparatedSeq_iff.mpr ⟨hzb, δ, hδ, fun k ↦ ?_⟩
  refine multipliable_and_le_tprod_of_forall_finset_prod_ge
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.val) (hzb k)).le)
    hδ fun s ↦ ?_
  obtain ⟨hm, hge⟩ := hsep k
  calc δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (‖z j.val‖ : ℂ) (‖z k‖ : ℂ) := hge
    _ ≤ ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (‖z j.val‖ : ℂ) (‖z k‖ : ℂ) :=
        tprod_le_finset_prod_of_le_one
          (fun j ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hnb j.val) (hnb k)).le)
          hm s
    _ ≤ ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) :=
        Finset.prod_le_prod₀ (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _) fun j _ ↦
          pseudoHyperbolicExpr_norm_le
            (mem_ball_zero_iff.mp (hzb j.val)) (mem_ball_zero_iff.mp (hzb k))

end SubsequenceAndNorm

/-! ### 3. Cofinite Tail Stability, Index Shifts, and Prepending Points -/

section TailStability

private lemma pseudoHyperbolicExpr_pos_of_ne {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hne : a ≠ b) :
    0 < TauCeti.pseudoHyperbolicExpr a b :=
  lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg a b)
    (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball ha hb).not.mpr hne))

private lemma exists_pos_le_pseudoHyperbolicExpr_of_isBlaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hne : ∀ k : ι, z k ≠ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ι, c ≤ TauCeti.pseudoHyperbolicExpr a (z k) := by
  classical
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hmid_lt : (1 + ‖a‖) / 2 < 1 := by linarith
  have hev : ∀ᶠ k : ι in cofinite, (1 + ‖a‖) / 2 < ‖z k‖ :=
    (tendsto_norm_one_cofinite_of_isBlaschkeSeq hz).eventually (lt_mem_nhds hmid_lt)
  have hfin : ({k : ι | ¬ ((1 + ‖a‖) / 2 < ‖z k‖)}).Finite := by
    simpa only [Filter.eventually_cofinite] using hev
  let F : Finset ι := hfin.toFinset
  have hfar : ∀ k : ι, k ∉ F → (1 - ‖a‖) / 2 ≤ TauCeti.pseudoHyperbolicExpr a (z k) := by
    intro k hk
    have hgt : (1 + ‖a‖) / 2 < ‖z k‖ := by
      by_contra hnot
      exact hk (hfin.mem_toFinset.mpr hnot)
    have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
    have hden_pos : 0 < 1 - ‖z k‖ * ‖a‖ := by nlinarith [norm_nonneg (z k), norm_nonneg a]
    have hden_le : 1 - ‖z k‖ * ‖a‖ ≤ 1 := by nlinarith [norm_nonneg (z k), norm_nonneg a]
    have hnum_ge : (1 - ‖a‖) / 2 ≤ |‖z k‖ - ‖a‖| :=
      (show (1 - ‖a‖) / 2 ≤ ‖z k‖ - ‖a‖ by linarith).trans (le_abs_self _)
    calc (1 - ‖a‖) / 2 = ((1 - ‖a‖) / 2) / 1 := (div_one _).symm
      _ ≤ |‖z k‖ - ‖a‖| / (1 - ‖z k‖ * ‖a‖) :=
          div_le_div₀ (abs_nonneg _) hnum_ge hden_pos hden_le
      _ ≤ TauCeti.pseudoHyperbolicExpr (z k) a :=
          TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hzk ha_lt
      _ = TauCeti.pseudoHyperbolicExpr a (z k) := TauCeti.pseudoHyperbolicExpr_comm _ _
  by_cases hneF : F.Nonempty
  · obtain ⟨k₀, _, hk₀_min⟩ :=
      F.exists_min_image (fun k ↦ TauCeti.pseudoHyperbolicExpr a (z k)) hneF
    refine ⟨min ((1 - ‖a‖) / 2) (TauCeti.pseudoHyperbolicExpr a (z k₀)),
      lt_min (by linarith) (pseudoHyperbolicExpr_pos_of_ne ha (hz.1 k₀) (hne k₀).symm),
      fun k ↦ ?_⟩
    by_cases hk : k ∈ F
    · exact (min_le_right _ _).trans (hk₀_min k hk)
    · exact (min_le_left _ _).trans (hfar k hk)
  · refine ⟨(1 - ‖a‖) / 2, by linarith, fun k ↦ hfar k fun hk ↦ hneF ⟨k, hk⟩⟩

/-- **Cofinite Tail Stability of Uniform Separation**: if `z : ι → ℂ` is an injective sequence in
`Metric.ball (0 : ℂ) 1` whose restriction outside a finite set `s : Finset ι` is uniformly Blaschke
separated, then the full sequence `z` is uniformly Blaschke separated. -/
theorem IsUniformlySeparatedSeq.of_cofinite {ι : Type*} {z : ι → ℂ}
    (hz : ∀ k : ι, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) (s : Finset ι)
    (htail : IsUniformlySeparatedSeq (fun i : {i : ι // i ∉ s} ↦ z i.val)) :
    IsUniformlySeparatedSeq z := by
  classical
  let z' : {i : ι // i ∉ s} → ℂ := fun i ↦ z i.val
  obtain ⟨_, δ₁, hδ₁, hsep₁⟩ := isUniformlySeparatedSeq_iff.mp htail
  have hbl₁ : IsBlaschkeSeq z' := htail.isBlaschkeSeq
  have hbound_s : ∀ a : ι, a ∈ s →
      ∃ c : ℝ, 0 < c ∧ ∀ k : {i : ι // i ∉ s}, c ≤ TauCeti.pseudoHyperbolicExpr (z a) (z' k) :=
    fun a ha ↦ exists_pos_le_pseudoHyperbolicExpr_of_isBlaschkeSeq hbl₁ (hz a) fun k heq ↦
      k.property (hinj heq ▸ ha)
  let c : ι → ℝ := fun a ↦ if ha : a ∈ s then (hbound_s a ha).choose else 1
  have hc_pos : ∀ a ∈ s, 0 < c a := fun a ha ↦ by
    simp only [c, ha, ↓reduceDIte]
    exact (hbound_s a ha).choose_spec.1
  have hc_le : ∀ a ∈ s, ∀ k : {i : ι // i ∉ s},
      c a ≤ TauCeti.pseudoHyperbolicExpr (z a) (z' k) := fun a ha k ↦ by
    simp only [c, ha, ↓reduceDIte]
    exact (hbound_s a ha).choose_spec.2 k
  let δ_out : ℝ := δ₁ * ∏ a ∈ s, c a
  have hδ_out_pos : 0 < δ_out := mul_pos hδ₁ (Finset.prod_pos hc_pos)
  let P_in : ι → ℝ := fun k ↦
    (∏ a ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z a) (z k)) *
      ∏' i : {i : ι // i ∉ s}, TauCeti.pseudoHyperbolicExpr (z k) (z' i)
  have hP_in_pos : ∀ k ∈ s, 0 < P_in k := fun k hk ↦ by
    refine mul_pos (Finset.prod_pos fun a ha ↦ ?_) ?_
    · exact pseudoHyperbolicExpr_pos_of_ne (hz a) (hz k)
        (fun h ↦ (Finset.mem_erase.mp ha).1 (hinj h))
    · have hB_ne : (blaschkeSeqHInfty 1 hbl₁).val ⟨z k, hz k⟩ ≠ 0 := by
        rw [ne_eq, coe_blaschkeSeqHInfty_eq_zero_iff]
        rintro ⟨i, hi⟩
        exact i.property (hinj hi ▸ hk)
      rw [← norm_blaschkeSeqHInfty_apply 1 hbl₁ ⟨z k, hz k⟩]
      exact norm_pos_iff.mpr hB_ne
  obtain ⟨δ_in, hδ_in_pos, hδ_in_le⟩ : ∃ δ_in : ℝ, 0 < δ_in ∧ ∀ k ∈ s, δ_in ≤ P_in k := by
    by_cases hne : s.Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ := s.exists_min_image P_in hne
      exact ⟨P_in k₀, hP_in_pos k₀ hk₀, hmin⟩
    · exact ⟨1, zero_lt_one, fun k hk ↦ False.elim (hne ⟨k, hk⟩)⟩
  let δ : ℝ := min δ_out δ_in
  have hδ_pos : 0 < δ := lt_min hδ_out_pos hδ_in_pos
  refine isUniformlySeparatedSeq_iff.mpr ⟨hz, δ, hδ_pos, fun k ↦ ?_⟩
  refine multipliable_and_le_tprod_of_forall_finset_prod_ge
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz j.val) (hz k)).le)
    hδ_pos fun F ↦ ?_
  let F_in : Finset {j : ι // j ≠ k} := F.filter (fun j ↦ j.val ∈ s)
  let F_out : Finset {j : ι // j ≠ k} := F.filter (fun j ↦ j.val ∉ s)
  have hF_split :
      ∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) =
        (∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) *
          (∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :=
    (Finset.prod_filter_mul_prod_filter_not F (fun j ↦ j.val ∈ s)
      (fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k))).symm
  rw [hF_split]
  by_cases hks : k ∈ s
  · have hsub_in : F_in.image Subtype.val ⊆ s.erase k := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
    have hprod_in :
        ∏ a ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z a) (z k) ≤
          ∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      have himg : ∏ a ∈ F_in.image Subtype.val, TauCeti.pseudoHyperbolicExpr (z a) (z k) =
          ∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) :=
        Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
      rw [← himg]
      exact Finset.prod_le_prod_of_subset_of_le_one₀ hsub_in
        (fun a _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun a _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz a) (hz k)).le)
    have hF_out_not : ∀ j ∈ F_out, j.val ∉ s := fun j hj ↦ (Finset.mem_filter.mp hj).2
    let T_out : Finset {i : ι // i ∉ s} :=
      F_out.attach.image fun j ↦ ⟨j.val.val, hF_out_not j.val j.property⟩
    have hprod_out :
        ∏' i : {i : ι // i ∉ s}, TauCeti.pseudoHyperbolicExpr (z k) (z' i) ≤
          ∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      have himg : ∏ i ∈ T_out, TauCeti.pseudoHyperbolicExpr (z k) (z' i) =
          ∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
        rw [Finset.prod_image
          (g := fun j : {j : {j : ι // j ≠ k} // j ∈ F_out} ↦
            (⟨j.val.val, hF_out_not j.val j.property⟩ : {i : ι // i ∉ s}))
          fun _ _ _ _ h ↦
            Subtype.ext (Subtype.ext (congrArg (fun x : {i : ι // i ∉ s} ↦ x.val) h))]
        refine (Finset.prod_attach F_out
          (fun j ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.val))).trans ?_
        exact Finset.prod_congr rfl fun j _ ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
      rw [← himg]
      exact tprod_le_finset_prod_of_le_one
        (fun i ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun i ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz k) (hz i.val)).le)
        (multipliable_pseudoHyperbolicExpr hbl₁ (hz k)) T_out
    have hprod_in_nn : 0 ≤ ∏ a ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z a) (z k) :=
      Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
    have hprod_out_nn : 0 ≤ ∏' i : {i : ι // i ∉ s}, TauCeti.pseudoHyperbolicExpr (z k) (z' i) :=
      tprod_nonneg fun _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
    calc δ ≤ δ_in := min_le_right _ _
      _ ≤ P_in k := hδ_in_le k hks
      _ ≤ (∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) *
            (∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :=
          mul_le_mul hprod_in hprod_out hprod_out_nn (hprod_in_nn.trans hprod_in)
  · let k' : {i : ι // i ∉ s} := ⟨k, hks⟩
    have hsub_in : F_in.image Subtype.val ⊆ s := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    have hprod_in : ∏ a ∈ s, c a ≤ ∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      have himg : ∏ a ∈ F_in.image Subtype.val, TauCeti.pseudoHyperbolicExpr (z a) (z k) =
          ∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) :=
        Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
      calc ∏ a ∈ s, c a
          ≤ ∏ a ∈ s, TauCeti.pseudoHyperbolicExpr (z a) (z k) :=
            Finset.prod_le_prod₀ (fun a ha ↦ (hc_pos a ha).le) fun a ha ↦ hc_le a ha k'
        _ ≤ ∏ a ∈ F_in.image Subtype.val, TauCeti.pseudoHyperbolicExpr (z a) (z k) :=
            Finset.prod_le_prod_of_subset_of_le_one₀ hsub_in
              (fun a _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
              (fun a _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz a) (hz k)).le)
        _ = ∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := himg
    have hF_out_not : ∀ j ∈ F_out, j.val ∉ s := fun j hj ↦ (Finset.mem_filter.mp hj).2
    let T_out : Finset {i : {i : ι // i ∉ s} // i ≠ k'} :=
      F_out.attach.image fun j ↦
        ⟨⟨j.val.val, hF_out_not j.val j.property⟩, fun h ↦ j.val.property (congrArg Subtype.val h)⟩
    obtain ⟨hm₁, hge₁⟩ := hsep₁ k'
    have hprod_out : δ₁ ≤ ∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      have himg : ∏ i ∈ T_out, TauCeti.pseudoHyperbolicExpr (z' i.val) (z' k') =
          ∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
        dsimp only [T_out]
        rw [Finset.prod_image fun a _ b _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.val.val) h))]
        exact Finset.prod_attach F_out (fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k))
      calc δ₁ ≤ ∏' i : {i : {i : ι // i ∉ s} // i ≠ k'},
              TauCeti.pseudoHyperbolicExpr (z' i.val) (z' k') := hge₁
        _ ≤ ∏ i ∈ T_out, TauCeti.pseudoHyperbolicExpr (z' i.val) (z' k') :=
            tprod_le_finset_prod_of_le_one
              (fun i ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
              (fun i ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz i.val.val) (hz k)).le)
              hm₁ T_out
        _ = ∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := himg
    have hprod_c_nn : 0 ≤ ∏ a ∈ s, c a := Finset.prod_nonneg fun a ha ↦ (hc_pos a ha).le
    calc δ ≤ δ_out := min_le_left _ _
      _ = (∏ a ∈ s, c a) * δ₁ := mul_comm _ _
      _ ≤ (∏ j ∈ F_in, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) *
            (∏ j ∈ F_out, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :=
          mul_le_mul hprod_in hprod_out hδ₁.le (hprod_c_nn.trans hprod_in)

/-- **Tail Stability for Shifted $\mathbb{N}$-Indexed Sequences**: if `z : ℕ → ℂ` is an injective
sequence in `Metric.ball (0 : ℂ) 1` and some shifted tail `k ↦ z (k + n)` is uniformly Blaschke
separated, then `z` is uniformly Blaschke separated. -/
theorem IsUniformlySeparatedSeq.of_nat_add {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) {n : ℕ}
    (htail : IsUniformlySeparatedSeq (fun k : ℕ ↦ z (k + n))) :
    IsUniformlySeparatedSeq z := by
  refine IsUniformlySeparatedSeq.of_cofinite hz hinj (Finset.range n) ?_
  let e : {i : ℕ // i ∉ Finset.range n} ≃ ℕ :=
    { toFun := fun i ↦ i.val - n
      invFun := fun k ↦ ⟨k + n, by simp⟩
      left_inv := fun i ↦ Subtype.ext <| by
        have hge : n ≤ i.val := by simpa [Finset.mem_range] using i.property
        exact Nat.sub_add_cancel hge
      right_inv := fun k ↦ Nat.add_sub_cancel k n }
  have heq : (fun k : ℕ ↦ z (k + n)) ∘ e = fun i : {i : ℕ // i ∉ Finset.range n} ↦ z i.val := by
    ext i
    have hge : n ≤ i.val := by simpa [Finset.mem_range] using i.property
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Nat.sub_add_cancel hge]
  simpa only [heq] using htail.comp_equiv e

/-- **Tail Stability on `{k : ℕ // n ≤ k}`**: if `z : ℕ → ℂ` is an injective sequence in
`Metric.ball (0 : ℂ) 1` whose restriction to `{k : ℕ // n ≤ k}` is uniformly Blaschke separated,
then `z` is uniformly Blaschke separated. -/
theorem IsUniformlySeparatedSeq.of_nat_ge {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) {n : ℕ}
    (htail : IsUniformlySeparatedSeq (fun k : {k : ℕ // n ≤ k} ↦ z k.val)) :
    IsUniformlySeparatedSeq z := by
  refine IsUniformlySeparatedSeq.of_cofinite hz hinj (Finset.range n) ?_
  let e : {i : ℕ // i ∉ Finset.range n} ≃ {k : ℕ // n ≤ k} :=
    Equiv.subtypeEquivRight fun i ↦ by simp [Finset.mem_range]
  simpa only [Function.comp_def, e, Equiv.subtypeEquivRight_apply] using htail.comp_equiv e

/-- For any injective sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` and any `n : ℕ`, the shifted
tail `k ↦ z (k + n)` is uniformly Blaschke separated if and only if `z` is uniformly Blaschke
separated. -/
theorem isUniformlySeparatedSeq_nat_add_iff {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) (n : ℕ) :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ z (k + n)) ↔ IsUniformlySeparatedSeq z :=
  ⟨fun h ↦ h.of_nat_add hz hinj, fun h ↦ h.comp_injective (add_left_injective n)⟩

/-- Adjoining a single point `w ∈ Metric.ball (0 : ℂ) 1` outside `Set.range z` via `Option.elim'`
preserves uniform Blaschke separation for any index type `ι`. -/
theorem IsUniformlySeparatedSeq.option_elim {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hmem : w ∉ Set.range z) :
    IsUniformlySeparatedSeq (Option.elim' w z) := by
  have hzb : ∀ o : Option ι, Option.elim' w z o ∈ ball (0 : ℂ) 1 := by
    rintro (_ | k)
    · exact hw
    · exact (isUniformlySeparatedSeq_iff.mp hz).1 k
  have hinj : Function.Injective (Option.elim' w z) := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim (hmem ⟨j, h.symm⟩)
    · exact False.elim (hmem ⟨i, h⟩)
    · exact congrArg some (hz.injective h)
  refine IsUniformlySeparatedSeq.of_cofinite hzb hinj {none} ?_
  let e : {o : Option ι // o ∉ ({none} : Finset (Option ι))} ≃ ι :=
    { toFun := fun o ↦ o.val.get (Option.isSome_iff_ne_none.mpr (by simpa using o.property))
      invFun := fun k ↦ ⟨some k, by simp⟩
      left_inv := fun o ↦ Subtype.ext (Option.some_get _)
      right_inv := fun _ ↦ rfl }
  have heq : z ∘ e = fun o : {o : Option ι // o ∉ ({none} : Finset (Option ι))} ↦
      Option.elim' w z o.val := by
    ext o
    rcases o with ⟨_ | k, hk⟩
    · simp at hk
    · rfl
  simpa only [heq] using hz.comp_equiv e

/-- Prepending a single point `w ∈ Metric.ball (0 : ℂ) 1` outside `Set.range z` to an
$\mathbb{N}$-indexed uniformly Blaschke separated sequence preserves uniform Blaschke
separation. -/
theorem IsUniformlySeparatedSeq.cons {z : ℕ → ℂ} (hz : IsUniformlySeparatedSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hmem : w ∉ Set.range z) :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ Nat.casesOn k w z) := by
  let f : ℕ → ℂ := fun k ↦ Nat.casesOn k w z
  have hzb : ∀ k : ℕ, f k ∈ ball (0 : ℂ) 1 := by
    rintro (_ | k)
    · exact hw
    · exact (isUniformlySeparatedSeq_iff.mp hz).1 k
  have hinj : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim (hmem ⟨j, h.symm⟩)
    · exact False.elim (hmem ⟨i, h⟩)
    · exact congrArg Nat.succ (hz.injective h)
  exact IsUniformlySeparatedSeq.of_nat_add (n := 1) hzb hinj hz

end TailStability

/-! ### 4. Power Stability for Monotone Uniformly Separated Moduli -/

section PowerStability

/-- **Power Stability of Uniform Separation**: if `z : ℕ → ℂ` lies in `Metric.ball (0 : ℂ) 1`,
has strictly increasing moduli `k ↦ ‖z k‖`, and its modulus sequence `k ↦ (‖z k‖ : ℂ)` is
uniformly Blaschke separated, then for every `N ≥ 1` the power sequence `k ↦ z k ^ N` is uniformly
Blaschke separated. -/
theorem isUniformlySeparatedSeq_pow_of_strictMono_norm {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hmono : StrictMono (fun k : ℕ ↦ ‖z k‖))
    (hsep : IsUniformlySeparatedSeq (fun k : ℕ ↦ (‖z k‖ : ℂ))) {N : ℕ} (hN : 1 ≤ N) :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ z k ^ N) := by
  let r : ℕ → ℝ := fun k ↦ ‖z k‖
  have hr : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨norm_nonneg (z k), mem_ball_zero_iff.mp (hz k)⟩
  obtain ⟨c, hc, hratio⟩ :=
    exists_one_sub_succ_div_le_of_strictMono_of_isUniformlySeparatedSeq hr hmono hsep
  have hN_ne : N ≠ 0 := by omega
  have hz_N : ∀ k : ℕ, z k ^ N ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (hr k).1 (hr k).2 hN_ne
  have hmono_N : StrictMono (fun k : ℕ ↦ ‖z k ^ N‖) := fun i j hij ↦ by
    simp only [norm_pow]
    exact pow_lt_pow_left₀ (hmono hij) (hr i).1 hN_ne
  have hinj_N : Function.Injective (fun k : ℕ ↦ z k ^ N) :=
    fun _ _ h ↦ hmono_N.injective (congrArg norm h)
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have ht := tendsto_norm_one_of_isUniformlySeparatedSeq hsep
    refine ht.congr fun k ↦ Complex.norm_of_nonneg (hr k).1
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range N, r k ^ i
  have hS_pos : ∀ k : ℕ, 0 < S k := fun k ↦ by
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h1 : (1 : ℝ) ≤ S k := by
      calc (1 : ℝ) = r k ^ 0 := (pow_zero _).symm
        _ ≤ ∑ i ∈ Finset.range N, r k ^ i :=
            Finset.single_le_sum (fun i _ ↦ pow_nonneg (hr k).1 i) h0_mem
    linarith
  have hS_tendsto : Tendsto S atTop (𝓝 (N : ℝ)) := by
    have hfin : ∀ s : Finset ℕ,
        Tendsto (fun k ↦ ∑ i ∈ s, r k ^ i) atTop (𝓝 (∑ _i ∈ s, (1 : ℝ))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa only [Finset.sum_insert ha, one_pow] using (hr_tendsto.pow a).add ih
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      hfin (Finset.range N)
  have hS_div_tendsto : Tendsto (fun k : ℕ ↦ S (k + 1) / S k) atTop (𝓝 1) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Tendsto (fun k ↦ S (k + 1) / S k) atTop (𝓝 ((N : ℝ) / (N : ℝ))) :=
      (hS_tendsto.comp (tendsto_add_atTop_nat 1)).div hS_tendsto hN_pos.ne'
    simpa only [div_self hN_pos.ne'] using h1
  let c' : ℝ := (1 + c) / 2
  have hc'_mem : c' ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [c']
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1_lt : (1 : ℝ) < c' / c := by
    rw [one_lt_div hc.1]
    dsimp only [c']
    linarith [hc.2]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hS_div_tendsto.eventually (gt_mem_nhds h1_lt))
  have htail_sep : IsUniformlySeparatedSeq (fun k : ℕ ↦ z (k + K₀) ^ N) := by
    refine isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le (fun k ↦ hz_N (k + K₀)) hc'_mem
      fun k ↦ ?_
    have hfac : ∀ m : ℕ, 1 - r m ^ N = (1 - r m) * S m := fun m ↦ by
      dsimp only [S]
      rw [mul_comm, geom_sum_mul_neg]
    have hS_ratio_le : S (k + K₀ + 1) / S (k + K₀) ≤ c' / c :=
      (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le
    have hS_ratio_nn : 0 ≤ S (k + K₀ + 1) / S (k + K₀) :=
      div_nonneg (hS_pos _).le (hS_pos _).le
    have hstep : (1 - ‖z (k + 1 + K₀) ^ N‖) / (1 - ‖z (k + K₀) ^ N‖) =
        ((1 - r (k + K₀ + 1)) / (1 - r (k + K₀))) * (S (k + K₀ + 1) / S (k + K₀)) := by
      have hidx : k + 1 + K₀ = k + K₀ + 1 := by omega
      rw [hidx, norm_pow, norm_pow]
      change (1 - r (k + K₀ + 1) ^ N) / (1 - r (k + K₀) ^ N) = _
      rw [hfac (k + K₀ + 1), hfac (k + K₀), mul_div_mul_comm]
    rw [hstep]
    calc ((1 - r (k + K₀ + 1)) / (1 - r (k + K₀))) * (S (k + K₀ + 1) / S (k + K₀))
        ≤ c * (c' / c) := mul_le_mul (hratio (k + K₀)) hS_ratio_le hS_ratio_nn hc.1.le
      _ = c' := mul_div_cancel₀ c' hc.1.ne'
  exact IsUniformlySeparatedSeq.of_nat_add hz_N hinj_N htail_sep

end PowerStability

/-! ### 5. Concrete Examples and Counterexamples -/

section Examples

/-- Prepending `0` to `dyadicBlaschkeSeq` yields a uniformly Blaschke separated sequence. -/
theorem isUniformlySeparatedSeq_dyadicBlaschkeSeq_cons_zero :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ Nat.casesOn k (0 : ℂ) dyadicBlaschkeSeq) := by
  refine isUniformlySeparatedSeq_dyadicBlaschkeSeq.cons (mem_ball_self zero_lt_one) ?_
  rintro ⟨n, hn⟩
  rw [dyadicBlaschkeSeq_apply] at hn
  have hreal : (1 : ℝ) - (1 / 8 : ℝ) ^ (n + 1) = 0 := Complex.ofReal_eq_zero.mp hn
  have hlt : (1 / 8 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- For every `N ≥ 1`, the power sequence `k ↦ dyadicBlaschkeSeq k ^ N` is uniformly Blaschke
separated. -/
theorem isUniformlySeparatedSeq_dyadicBlaschkeSeq_pow {N : ℕ} (hN : 1 ≤ N) :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ dyadicBlaschkeSeq k ^ N) := by
  have hnorm : ∀ k : ℕ, ‖dyadicBlaschkeSeq k‖ = 1 - (1 / 8 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [dyadicBlaschkeSeq_apply]
    have hlt : (1 / 8 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact Complex.norm_of_nonneg (by linarith)
  have hz : ∀ k : ℕ, dyadicBlaschkeSeq k ∈ ball (0 : ℂ) 1 :=
    (isUniformlySeparatedSeq_iff.mp isUniformlySeparatedSeq_dyadicBlaschkeSeq).1
  have hmono : StrictMono (fun k : ℕ ↦ ‖dyadicBlaschkeSeq k‖) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [hnorm k, hnorm (k + 1), pow_succ _ (k + 1)]
      have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ (k + 1) := by positivity
      linarith
  have hsep : IsUniformlySeparatedSeq (fun k : ℕ ↦ (‖dyadicBlaschkeSeq k‖ : ℂ)) := by
    have heq : (fun k : ℕ ↦ (‖dyadicBlaschkeSeq k‖ : ℂ)) = dyadicBlaschkeSeq := by
      ext k
      rw [hnorm k, dyadicBlaschkeSeq_apply]
    rw [heq]
    exact isUniformlySeparatedSeq_dyadicBlaschkeSeq
  exact isUniformlySeparatedSeq_pow_of_strictMono_norm hz hmono hsep hN

/-- For every `n : ℕ`, the shifted harmonic radial tail `k ↦ (harmonicRadialSeq (k + n) : ℂ)` fails
to be uniformly Blaschke separated. -/
theorem not_isUniformlySeparatedSeq_harmonicRadialSeq_add (n : ℕ) :
    ¬ IsUniformlySeparatedSeq (fun k : ℕ ↦ (harmonicRadialSeq (k + n) : ℂ)) := by
  intro htail
  have hz : ∀ k : ℕ, (harmonicRadialSeq k : ℂ) ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (harmonicRadialSeq_mem_Ico k).1]
    exact (harmonicRadialSeq_mem_Ico k).2
  have hinj : Function.Injective (fun k : ℕ ↦ (harmonicRadialSeq k : ℂ)) :=
    Complex.ofReal_injective.comp strictMono_harmonicRadialSeq.injective
  exact not_isUniformlySeparatedSeq_harmonicRadialSeq (htail.of_nat_add hz hinj)

/-- Sharpness of the injectivity hypothesis in tail stability: duplicating the head term
`dyadicBlaschkeSeq 0` produces a sequence whose shifted tail `k + 1` is uniformly separated
(`dyadicBlaschkeSeq`), yet the full sequence fails to be uniformly Blaschke separated. -/
theorem not_isUniformlySeparatedSeq_dyadicBlaschkeSeq_cons_head :
    ¬ IsUniformlySeparatedSeq
        (fun k : ℕ ↦ Nat.casesOn k (dyadicBlaschkeSeq 0) dyadicBlaschkeSeq) := by
  intro hsep
  have h01 : (0 : ℕ) = 1 := hsep.injective (by rfl)
  exact Nat.zero_ne_one h01

end Examples

end Complex
