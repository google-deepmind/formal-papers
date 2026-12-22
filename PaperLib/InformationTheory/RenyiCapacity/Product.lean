module

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
public import PaperLib.InformationTheory.RenyiCapacity.Minimax

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.RenyiCapacity.Endpoints
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tensor Product Channels and Additivity of Rényi Channel Capacity

This module establishes exact additivity of both Sibson mutual information and extended-order
Rényi channel capacity on the canonical independent parallel product `channelProd W₁ W₂` across all
orders $\alpha \in [0, \infty]$:

1. **Product Channel and Sibson Mutual Information**: for $W_1 : X_1 \to \mathcal{P}(Y_1)$ and
   $W_2 : X_2 \to \mathcal{P}(Y_2)$, `channelProd W₁ W₂` satisfies
   $$I_\alpha(p_1 \times p_2, W_1 \times W_2) = I_\alpha(p_1, W_1) + I_\alpha(p_2, W_2)$$
   for all $\alpha \in [0, \infty]$.
2. **Additivity of Rényi Channel Capacity**: for nonempty finite input alphabets $X_1, X_2$,
   $$R_\alpha(W_1 \times W_2) = R_\alpha(W_1) + R_\alpha(W_2)$$
   across every extended order $\alpha \in [0, \infty]$ ($\alpha = 0$ via fractional transversal
   duality, $\alpha = 1$ via subadditivity of Shannon channel capacity,
   $\alpha \in (0, 1) \cup (1, \infty)$ via Csiszár minimax duality and tensorization of Rényi
   divergence, and $\alpha = \infty$ via the column-maximum closed form).
3. **Additivity on $n$-Fold Memoryless Extensions**: for every $n \in \mathbb{N}$ and every
   finite-alphabet channel $W$,
   $$R_\alpha(W^{\otimes n}) = n \, R_\alpha(W)$$
   for all $\alpha \in [0, \infty]$.

## Main declarations

- `InformationTheory.channelProd_apply_pair`, `InformationTheory.toReal_channelProd_apply`:
  pointwise transition evaluations for `channelProd W₁ W₂`.
- `InformationTheory.channelSibsonMutualInfo_channelProd`: additivity of Sibson mutual information
  on product inputs and product channels for all $\alpha \in [0, \infty]$.
- `InformationTheory.renyiCapacity_channelProd`: additivity
  $R_\alpha(W_1 \times W_2) = R_\alpha(W_1) + R_\alpha(W_2)$ for all $\alpha \in [0, \infty]$.
- `InformationTheory.renyiCapacity_congr_equiv`, `InformationTheory.renyiCapacity_dmcExtend`:
  equivalence invariance and $n$-fold memoryless additivity
  $R_\alpha(W^{\otimes n}) = n \, R_\alpha(W)$ for all $\alpha \in [0, \infty]$.

## References

* Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel, *Monotonicity of the Rényi channel
  capacity under non-signaling assisted channel simulation*, arXiv:2609.34213 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set PaperLib.InformationTheory

namespace InformationTheory

/-! ### Tensor product evaluation helpers -/

section ProdChannel

variable {X₁ Y₁ X₂ Y₂ : Type*}

/-- Pointwise evaluation of `channelProd W₁ W₂ (x₁, x₂) (y₁, y₂)` in `ℝ≥0∞`. -/
theorem channelProd_apply_pair (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    channelProd W₁ W₂ (x₁, x₂) (y₁, y₂) = W₁ x₁ y₁ * W₂ x₂ y₂ := by
  rw [channelProd_apply, PMF.prod_apply]

/-- Real-valued pointwise evaluation of `channelProd W₁ W₂ (x₁, x₂) (y₁, y₂)`. -/
theorem toReal_channelProd_apply (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    (channelProd W₁ W₂ (x₁, x₂) (y₁, y₂)).toReal =
      (W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal := by
  rw [channelProd_apply_pair, ENNReal.toReal_mul]

private lemma toMeasure_pmf_prod {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p : PMF A) (q : PMF B) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  have : Countable A := Finite.to_countable
  have : Countable B := Finite.to_countable
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

private lemma pmf_map_equiv_apply {A B : Type*} (e : A ≃ B) (p : PMF A) (b : B) :
    (p.map e) b = p (e.symm b) := by
  classical
  have h : ∀ a : A, (if b = e a then p a else 0) = if a = e.symm b then p a else 0 := fun a ↦ by
    simp [eq_comm, Equiv.eq_symm_apply]
  simp_rw [PMF.map_apply, h, tsum_ite_eq]

end ProdChannel

/-! ### Additivity of Sibson mutual information and Rényi channel capacity on products -/

section ProdAdditivity

private lemma sibsonPartitionSum_prod {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (α : ℝ) (p₁ : PMF X₁) (p₂ : PMF X₂)
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    sibsonPartitionSum α (p₁.prod p₂) (channelProd W₁ W₂) =
      sibsonPartitionSum α p₁ W₁ * sibsonPartitionSum α p₂ W₂ := by
  rw [sibsonPartitionSum_def, sibsonPartitionSum_def, sibsonPartitionSum_def,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  have hinner : ∑ x : X₁ × X₂, ((p₁.prod p₂) x).toReal *
      (channelProd W₁ W₂ x (y₁, y₂)).toReal ^ α =
      (∑ x₁ : X₁, (p₁ x₁).toReal * (W₁ x₁ y₁).toReal ^ α) *
        (∑ x₂ : X₂, (p₂ x₂).toReal * (W₂ x₂ y₂).toReal ^ α) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [PMF.prod_apply, ENNReal.toReal_mul, toReal_channelProd_apply,
      Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    ring
  rw [hinner, Real.mul_rpow
    (Finset.sum_nonneg fun x₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α))
    (Finset.sum_nonneg fun x₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α))]

/-- **Additivity of channel Sibson mutual information on product inputs and channels**:
for all $\alpha \in [0, \infty]$,
$$I_\alpha(p_1 \times p_2, W_1 \times W_2) = I_\alpha(p_1, W_1) + I_\alpha(p_2, W_2).$$ -/
theorem channelSibsonMutualInfo_channelProd {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (α : ℝ≥0∞) (p₁ : PMF X₁) (p₂ : PMF X₂)
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelSibsonMutualInfo α (p₁.prod p₂) (channelProd W₁ W₂) =
      channelSibsonMutualInfo α p₁ W₁ + channelSibsonMutualInfo α p₂ W₂ := by
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  by_cases h0 : α = 0
  · subst h0
    let _ : Nonempty X₁ := p₁.support_nonempty.nonempty
    let _ : Nonempty X₂ := p₂.support_nonempty.nonempty
    let _ : Nonempty Y₁ := (W₁ (Classical.arbitrary X₁)).support_nonempty.nonempty
    let _ : Nonempty Y₂ := (W₂ (Classical.arbitrary X₂)).support_nonempty.nonempty
    have hw : ∀ y : Y₁ × Y₂,
        channelZeroWeight (p₁.prod p₂) (channelProd W₁ W₂) y =
          channelZeroWeight p₁ W₁ y.1 * channelZeroWeight p₂ W₂ y.2 := by
      rintro ⟨y₁, y₂⟩
      rw [channelZeroWeight_def, channelZeroWeight_def, channelZeroWeight_def,
        Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [PMF.prod_apply, ENNReal.toReal_mul, channelProd_apply_pair]
      by_cases h1 : 0 < W₁ x₁ y₁ <;> by_cases h2 : 0 < W₂ x₂ y₂
      · simp [h1, h2, ENNReal.mul_pos h1.ne' h2.ne']
      · have h2' : W₂ x₂ y₂ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h2)
        simp [h2']
      · have h1' : W₁ x₁ y₁ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h1)
        simp [h1']
      · have h1' : W₁ x₁ y₁ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h1)
        simp [h1']
    set M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (channelZeroWeight p₁ W₁)
    set M₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty (channelZeroWeight p₂ W₂)
    have hM₁_pos : 0 < M₁ := by
      obtain ⟨x₁, hx₁⟩ := p₁.support_nonempty
      obtain ⟨y₁, hy₁⟩ := (W₁ x₁).support_nonempty
      have hp1 : 0 < (p₁ x₁).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff p₁ x₁).1 hx₁) (p₁.apply_ne_top x₁)
      have hw1 : (p₁ x₁).toReal ≤ channelZeroWeight p₁ W₁ y₁ := by
        rw [channelZeroWeight_def]
        exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.2 ⟨Finset.mem_univ x₁,
            pos_iff_ne_zero.2 ((PMF.mem_support_iff (W₁ x₁) y₁).1 hy₁)⟩)
      exact (hp1.trans_le hw1).trans_le (Finset.le_sup' _ (Finset.mem_univ y₁))
    have hM₂_pos : 0 < M₂ := by
      obtain ⟨x₂, hx₂⟩ := p₂.support_nonempty
      obtain ⟨y₂, hy₂⟩ := (W₂ x₂).support_nonempty
      have hp2 : 0 < (p₂ x₂).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff p₂ x₂).1 hx₂) (p₂.apply_ne_top x₂)
      have hw2 : (p₂ x₂).toReal ≤ channelZeroWeight p₂ W₂ y₂ := by
        rw [channelZeroWeight_def]
        exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.2 ⟨Finset.mem_univ x₂,
            pos_iff_ne_zero.2 ((PMF.mem_support_iff (W₂ x₂) y₂).1 hy₂)⟩)
      exact (hp2.trans_le hw2).trans_le (Finset.le_sup' _ (Finset.mem_univ y₂))
    have hsup_eq :
        Finset.univ.sup' Finset.univ_nonempty
          (channelZeroWeight (p₁.prod p₂) (channelProd W₁ W₂)) = M₁ * M₂ := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨y₁, y₂⟩ _ ↦ ?_
        rw [hw]
        exact mul_le_mul (Finset.le_sup' (channelZeroWeight p₁ W₁) (Finset.mem_univ y₁))
          (Finset.le_sup' (channelZeroWeight p₂ W₂) (Finset.mem_univ y₂))
          (channelZeroWeight_nonneg p₂ W₂ y₂) hM₁_pos.le
      · obtain ⟨y₁, _, hy₁⟩ :=
          Finset.exists_max_image Finset.univ (channelZeroWeight p₁ W₁) Finset.univ_nonempty
        obtain ⟨y₂, _, hy₂⟩ :=
          Finset.exists_max_image Finset.univ (channelZeroWeight p₂ W₂) Finset.univ_nonempty
        have h1 : channelZeroWeight p₁ W₁ y₁ = M₁ :=
          le_antisymm (Finset.le_sup' _ (Finset.mem_univ y₁))
            (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ hy₁ y (Finset.mem_univ y))
        have h2 : channelZeroWeight p₂ W₂ y₂ = M₂ :=
          le_antisymm (Finset.le_sup' _ (Finset.mem_univ y₂))
            (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ hy₂ y (Finset.mem_univ y))
        rw [← h1, ← h2, ← hw (y₁, y₂)]
        exact Finset.le_sup' _ (Finset.mem_univ (y₁, y₂))
    rw [channelSibsonMutualInfo_zero_eq_sup', channelSibsonMutualInfo_zero_eq_sup',
      channelSibsonMutualInfo_zero_eq_sup', hsup_eq, Real.log_mul hM₁_pos.ne' hM₂_pos.ne']
    ring
  by_cases h1 : α = 1
  · subst h1
    rw [channelSibsonMutualInfo_one_eq_channelMutualInfoNat,
      channelSibsonMutualInfo_one_eq_channelMutualInfoNat,
      channelSibsonMutualInfo_one_eq_channelMutualInfoNat,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hout : channelOutputPMF (p₁.prod p₂) (channelProd W₁ W₂) =
        (channelOutputPMF p₁ W₁).prod (channelOutputPMF p₂ W₂) := by
      ext ⟨y₁, y₂⟩
      rw [channelOutputPMF_apply_fintype, PMF.prod_apply, channelOutputPMF_apply_fintype,
        channelOutputPMF_apply_fintype, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [PMF.prod_apply, channelProd_apply_pair]
      ac_rfl
    have hcond : (∑ x : X₁ × X₂, ((p₁.prod p₂) x).toReal *
        pmfShannonEntropyReal (channelProd W₁ W₂ x)) =
        (∑ x₁ : X₁, (p₁ x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) +
          (∑ x₂ : X₂, (p₂ x₂).toReal * pmfShannonEntropyReal (W₂ x₂)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [PMF.prod_apply, ENNReal.toReal_mul, channelProd_apply, pmfShannonEntropyReal_prod,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        simp_rw [mul_right_comm ((p₁ x₁).toReal)]
        rw [← Finset.mul_sum, p₂.sum_toReal_eq_one, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, p₁.sum_toReal_eq_one, one_mul]
    rw [hout, pmfShannonEntropyReal_prod, hcond]
    ring
  by_cases htop : α = ∞
  · subst htop
    let _ : Nonempty X₁ := p₁.support_nonempty.nonempty
    let _ : Nonempty X₂ := p₂.support_nonempty.nonempty
    let _ : Nonempty Y₁ := (W₁ (Classical.arbitrary X₁)).support_nonempty.nonempty
    let _ : Nonempty Y₂ := (W₂ (Classical.arbitrary X₂)).support_nonempty.nonempty
    have hsupp : (p₁.prod p₂).support = p₁.support ×ˢ p₂.support := by
      ext ⟨x₁, x₂⟩
      simp [PMF.mem_support_iff]
    set S₁fin : Finset X₁ := (Set.toFinite p₁.support).toFinset
    set S₂fin : Finset X₂ := (Set.toFinite p₂.support).toFinset
    set S₁₂fin : Finset (X₁ × X₂) := (Set.toFinite (p₁.prod p₂).support).toFinset
    have hS₁ne : S₁fin.Nonempty := (Set.toFinite p₁.support).toFinset_nonempty.2 p₁.support_nonempty
    have hS₂ne : S₂fin.Nonempty := (Set.toFinite p₂.support).toFinset_nonempty.2 p₂.support_nonempty
    have hS₁₂ne : S₁₂fin.Nonempty :=
      (Set.toFinite (p₁.prod p₂).support).toFinset_nonempty.2 (p₁.prod p₂).support_nonempty
    have hS₁ : 0 < ∑ y₁ : Y₁, S₁fin.sup' hS₁ne (fun x₁ ↦ (W₁ x₁ y₁).toReal) := by
      obtain ⟨x₁, hx₁⟩ := p₁.support_nonempty
      obtain ⟨y₁, hy₁⟩ := (W₁ x₁).support_nonempty
      have hx₁' : x₁ ∈ S₁fin := (Set.toFinite p₁.support).mem_toFinset.2 hx₁
      have hw1 : 0 < (W₁ x₁ y₁).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff (W₁ x₁) y₁).1 hy₁) ((W₁ x₁).apply_ne_top y₁)
      exact (hw1.trans_le (Finset.le_sup' (fun x ↦ (W₁ x y₁).toReal) hx₁')).trans_le
        (Finset.single_le_sum (fun y _ ↦ ENNReal.toReal_nonneg.trans
          (Finset.le_sup' (fun x ↦ (W₁ x y).toReal) hx₁'))
          (Finset.mem_univ y₁))
    have hS₂ : 0 < ∑ y₂ : Y₂, S₂fin.sup' hS₂ne (fun x₂ ↦ (W₂ x₂ y₂).toReal) := by
      obtain ⟨x₂, hx₂⟩ := p₂.support_nonempty
      obtain ⟨y₂, hy₂⟩ := (W₂ x₂).support_nonempty
      have hx₂' : x₂ ∈ S₂fin := (Set.toFinite p₂.support).mem_toFinset.2 hx₂
      have hw2 : 0 < (W₂ x₂ y₂).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff (W₂ x₂) y₂).1 hy₂) ((W₂ x₂).apply_ne_top y₂)
      exact (hw2.trans_le (Finset.le_sup' (fun x ↦ (W₂ x y₂).toReal) hx₂')).trans_le
        (Finset.single_le_sum (fun y _ ↦ ENNReal.toReal_nonneg.trans
          (Finset.le_sup' (fun x ↦ (W₂ x y).toReal) hx₂'))
          (Finset.mem_univ y₂))
    have hsum_eq :
        (∑ y : Y₁ × Y₂,
          S₁₂fin.sup' hS₁₂ne (fun x ↦ (channelProd W₁ W₂ x y).toReal)) =
        (∑ y₁ : Y₁, S₁fin.sup' hS₁ne (fun x₁ ↦ (W₁ x₁ y₁).toReal)) *
        (∑ y₂ : Y₂, S₂fin.sup' hS₂ne (fun x₂ ↦ (W₂ x₂ y₂).toReal)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      set A₁ := S₁fin.sup' hS₁ne (fun x₁ ↦ (W₁ x₁ y₁).toReal)
      set A₂ := S₂fin.sup' hS₂ne (fun x₂ ↦ (W₂ x₂ y₂).toReal)
      have hA₁_nn : 0 ≤ A₁ := by
        obtain ⟨x₁, hx₁⟩ := hS₁ne
        exact ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun x ↦ (W₁ x y₁).toReal) hx₁)
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun ⟨x₁, x₂⟩ hx ↦ ?_
        rw [(Set.toFinite (p₁.prod p₂).support).mem_toFinset, hsupp, Set.mem_prod] at hx
        rw [toReal_channelProd_apply]
        exact mul_le_mul
          (Finset.le_sup' (fun x ↦ (W₁ x y₁).toReal)
            ((Set.toFinite p₁.support).mem_toFinset.2 hx.1))
          (Finset.le_sup' (fun x ↦ (W₂ x y₂).toReal)
            ((Set.toFinite p₂.support).mem_toFinset.2 hx.2))
          ENNReal.toReal_nonneg hA₁_nn
      · obtain ⟨x₁, hx₁, hx₁_max⟩ := Finset.exists_max_image S₁fin
          (fun x₁ ↦ (W₁ x₁ y₁).toReal) hS₁ne
        obtain ⟨x₂, hx₂, hx₂_max⟩ := Finset.exists_max_image S₂fin
          (fun x₂ ↦ (W₂ x₂ y₂).toReal) hS₂ne
        have h1 : (W₁ x₁ y₁).toReal = A₁ :=
          le_antisymm (Finset.le_sup' (fun x ↦ (W₁ x y₁).toReal) hx₁)
            (Finset.sup'_le _ _ hx₁_max)
        have h2 : (W₂ x₂ y₂).toReal = A₂ :=
          le_antisymm (Finset.le_sup' (fun x ↦ (W₂ x y₂).toReal) hx₂)
            (Finset.sup'_le _ _ hx₂_max)
        rw [← h1, ← h2, ← toReal_channelProd_apply]
        refine Finset.le_sup' (fun x ↦ (channelProd W₁ W₂ x (y₁, y₂)).toReal) ?_
        rw [(Set.toFinite (p₁.prod p₂).support).mem_toFinset, hsupp, Set.mem_prod]
        exact ⟨(Set.toFinite p₁.support).mem_toFinset.1 hx₁,
          (Set.toFinite p₂.support).mem_toFinset.1 hx₂⟩
    rw [channelSibsonMutualInfo_top_eq_sup', channelSibsonMutualInfo_top_eq_sup',
      channelSibsonMutualInfo_top_eq_sup', hsum_eq, Real.log_mul hS₁.ne' hS₂.ne']
  · have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
    rw [← hα_eq, channelSibsonMutualInfo_ofReal_eq hr₀ hr₁,
      channelSibsonMutualInfo_ofReal_eq hr₀ hr₁, channelSibsonMutualInfo_ofReal_eq hr₀ hr₁,
      sibsonPartitionSum_prod,
      Real.log_mul (sibsonPartitionSum_pos _ _ _).ne' (sibsonPartitionSum_pos _ _ _).ne',
      mul_add]

/-- **Additivity of Rényi channel capacity on tensor product channels**:
for nonempty finite input alphabets $X_1, X_2$, finite output alphabets $Y_1, Y_2$, and every
extended order $\alpha \in [0, \infty]$,
$$R_\alpha(W_1 \times W_2) = R_\alpha(W_1) + R_\alpha(W_2).$$ -/
theorem renyiCapacity_channelProd {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Nonempty X₁] [Finite Y₁]
    [Finite X₂] [Nonempty X₂] [Finite Y₂]
    (α : ℝ≥0∞) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    renyiCapacity α (channelProd W₁ W₂) =
      renyiCapacity α W₁ + renyiCapacity α W₂ := by
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  by_cases h0 : α = 0
  · subst h0
    let _ : Nonempty Y₁ := (W₁ (Classical.arbitrary X₁)).support_nonempty.nonempty
    let _ : Nonempty Y₂ := (W₂ (Classical.arbitrary X₂)).support_nonempty.nonempty
    obtain ⟨p₁, _, hp₁⟩ := exists_isMaxOn_channelSibsonMutualInfo_zero W₁
    obtain ⟨p₂, _, hp₂⟩ := exists_isMaxOn_channelSibsonMutualInfo_zero W₂
    have hge : renyiCapacity 0 W₁ + renyiCapacity 0 W₂ ≤
        renyiCapacity 0 (channelProd W₁ W₂) := by
      rw [← hp₁, ← hp₂, ← channelSibsonMutualInfo_channelProd]
      exact channelSibsonMutualInfo_le_renyiCapacity 0 (p₁.prod p₂) _
    obtain ⟨v₁, hv₁_nn, hv₁_cov, hv₁_sum⟩ := exists_isMinOn_fractionalTransversal W₁
    obtain ⟨v₂, hv₂_nn, hv₂_cov, hv₂_sum⟩ := exists_isMinOn_fractionalTransversal W₂
    let v : Y₁ × Y₂ → ℝ := fun y ↦ v₁ y.1 * v₂ y.2
    have hv_nn : ∀ y, 0 ≤ v y := fun y ↦ mul_nonneg (hv₁_nn y.1) (hv₂_nn y.2)
    have hv_cov : ∀ x : X₁ × X₂,
        1 ≤ ∑ y ∈ Finset.univ.filter (fun y : Y₁ × Y₂ ↦
          0 < channelProd W₁ W₂ x y), v y := by
      rintro ⟨x₁, x₂⟩
      have hfilt : (∑ y ∈ Finset.univ.filter (fun y : Y₁ × Y₂ ↦
          0 < channelProd W₁ W₂ (x₁, x₂) y), v y) =
          (∑ y₁ ∈ Finset.univ.filter (fun y₁ : Y₁ ↦ 0 < W₁ x₁ y₁), v₁ y₁) *
            (∑ y₂ ∈ Finset.univ.filter (fun y₂ : Y₂ ↦ 0 < W₂ x₂ y₂), v₂ y₂) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        change (if 0 < channelProd W₁ W₂ (x₁, x₂) (y₁, y₂) then v₁ y₁ * v₂ y₂ else 0) = _
        simp only [channelProd_apply_pair]
        by_cases h1 : 0 < W₁ x₁ y₁ <;> by_cases h2 : 0 < W₂ x₂ y₂
        · simp [h1, h2, ENNReal.mul_pos h1.ne' h2.ne']
        · have h2' : W₂ x₂ y₂ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h2)
          simp [h2']
        · have h1' : W₁ x₁ y₁ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h1)
          simp [h1']
        · have h1' : W₁ x₁ y₁ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h1)
          simp [h1']
      rw [hfilt]
      exact one_le_mul_of_one_le_of_one_le (hv₁_cov x₁) (hv₂_cov x₂)
    have hv_sum : ∑ y : Y₁ × Y₂, v y =
        fractionalTransversalNumber W₁ * fractionalTransversalNumber W₂ := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ y₁ : Y₁, (∑ y₂ : Y₂, v (y₁, y₂)) = v₁ y₁ * fractionalTransversalNumber W₂ :=
        fun y₁ ↦ by
          dsimp [v]
          rw [← Finset.mul_sum, hv₂_sum]
      simp_rw [hrow, ← Finset.sum_mul, hv₁_sum]
    have hτ₁_pos : 0 < fractionalTransversalNumber W₁ := by
      rw [← fractionalPackingNumber_eq_fractionalTransversalNumber]
      exact zero_lt_one.trans_le ((by exact_mod_cast one_le_zeroErrorIndependenceNumber W₁ :
        (1 : ℝ) ≤ zeroErrorIndependenceNumber W₁).trans
        (zeroErrorIndependenceNumber_le_fractionalPackingNumber W₁))
    have hτ₂_pos : 0 < fractionalTransversalNumber W₂ := by
      rw [← fractionalPackingNumber_eq_fractionalTransversalNumber]
      exact zero_lt_one.trans_le ((by exact_mod_cast one_le_zeroErrorIndependenceNumber W₂ :
        (1 : ℝ) ≤ zeroErrorIndependenceNumber W₂).trans
        (zeroErrorIndependenceNumber_le_fractionalPackingNumber W₂))
    have hle : renyiCapacity 0 (channelProd W₁ W₂) ≤
        renyiCapacity 0 W₁ + renyiCapacity 0 W₂ := by
      rw [renyiCapacity_zero_eq_log_fractionalTransversalNumber,
        renyiCapacity_zero_eq_log_fractionalTransversalNumber,
        renyiCapacity_zero_eq_log_fractionalTransversalNumber,
        ← Real.log_mul hτ₁_pos.ne' hτ₂_pos.ne']
      refine Real.log_le_log ?_ ((fractionalTransversalNumber_le _ hv_nn hv_cov).trans_eq hv_sum)
      rw [← fractionalPackingNumber_eq_fractionalTransversalNumber]
      exact zero_lt_one.trans_le ((by exact_mod_cast one_le_zeroErrorIndependenceNumber _ :
        (1 : ℝ) ≤ zeroErrorIndependenceNumber _).trans
        (zeroErrorIndependenceNumber_le_fractionalPackingNumber _))
    exact le_antisymm hle hge
  by_cases h1 : α = 1
  · subst h1
    obtain ⟨p₁, _, hp₁⟩ := exists_isMaxOn_channelSibsonMutualInfo_one W₁
    obtain ⟨p₂, _, hp₂⟩ := exists_isMaxOn_channelSibsonMutualInfo_one W₂
    have hge : renyiCapacity 1 W₁ + renyiCapacity 1 W₂ ≤
        renyiCapacity 1 (channelProd W₁ W₂) := by
      rw [← hp₁, ← hp₂, ← channelSibsonMutualInfo_channelProd]
      exact channelSibsonMutualInfo_le_renyiCapacity 1 (p₁.prod p₂) _
    have hle : renyiCapacity 1 (channelProd W₁ W₂) ≤
        renyiCapacity 1 W₁ + renyiCapacity 1 W₂ := by
      rw [renyiCapacity_one_eq_log_two_mul_infoCapacity,
        renyiCapacity_one_eq_log_two_mul_infoCapacity,
        renyiCapacity_one_eq_log_two_mul_infoCapacity, ← mul_add]
      exact mul_le_mul_of_nonneg_left (infoCapacity_channelProd_le W₁ W₂)
        (Real.log_nonneg (by norm_num))
    exact le_antisymm hle hge
  by_cases htop : α = ∞
  · subst htop
    let _ : Nonempty Y₁ := (W₁ (Classical.arbitrary X₁)).support_nonempty.nonempty
    let _ : Nonempty Y₂ := (W₂ (Classical.arbitrary X₂)).support_nonempty.nonempty
    set S₁ : ℝ := ∑ y₁ : Y₁, Finset.univ.sup' Finset.univ_nonempty (fun x₁ : X₁ ↦ (W₁ x₁ y₁).toReal)
    set S₂ : ℝ := ∑ y₂ : Y₂, Finset.univ.sup' Finset.univ_nonempty (fun x₂ : X₂ ↦ (W₂ x₂ y₂).toReal)
    have hS₁_pos : 0 < S₁ := by
      obtain ⟨y₁, hy₁⟩ := (W₁ (Classical.arbitrary X₁)).support_nonempty
      have hw1 : 0 < (W₁ (Classical.arbitrary X₁) y₁).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ y₁).1 hy₁)
          ((W₁ (Classical.arbitrary X₁)).apply_ne_top y₁)
      exact (hw1.trans_le (Finset.le_sup' (fun x₁ : X₁ ↦ (W₁ x₁ y₁).toReal)
        (Finset.mem_univ _))).trans_le
        (Finset.single_le_sum
          (f := fun y : Y₁ ↦ Finset.univ.sup' Finset.univ_nonempty (fun x₁ : X₁ ↦ (W₁ x₁ y).toReal))
          (fun y _ ↦ ENNReal.toReal_nonneg.trans
            (Finset.le_sup' (fun x₁ : X₁ ↦ (W₁ x₁ y).toReal)
              (Finset.mem_univ (Classical.arbitrary X₁))))
          (Finset.mem_univ y₁))
    have hS₂_pos : 0 < S₂ := by
      obtain ⟨y₂, hy₂⟩ := (W₂ (Classical.arbitrary X₂)).support_nonempty
      have hw2 : 0 < (W₂ (Classical.arbitrary X₂) y₂).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ y₂).1 hy₂)
          ((W₂ (Classical.arbitrary X₂)).apply_ne_top y₂)
      exact (hw2.trans_le (Finset.le_sup' (fun x₂ : X₂ ↦ (W₂ x₂ y₂).toReal)
        (Finset.mem_univ _))).trans_le
        (Finset.single_le_sum
          (f := fun y : Y₂ ↦ Finset.univ.sup' Finset.univ_nonempty (fun x₂ : X₂ ↦ (W₂ x₂ y).toReal))
          (fun y _ ↦ ENNReal.toReal_nonneg.trans
            (Finset.le_sup' (fun x₂ : X₂ ↦ (W₂ x₂ y).toReal)
              (Finset.mem_univ (Classical.arbitrary X₂))))
          (Finset.mem_univ y₂))
    have hS_eq :
        (∑ y : Y₁ × Y₂, Finset.univ.sup' Finset.univ_nonempty
          (fun x : X₁ × X₂ ↦ (channelProd W₁ W₂ x y).toReal)) = S₁ * S₂ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      set A₁ := Finset.univ.sup' Finset.univ_nonempty (fun x₁ : X₁ ↦ (W₁ x₁ y₁).toReal)
      set A₂ := Finset.univ.sup' Finset.univ_nonempty (fun x₂ : X₂ ↦ (W₂ x₂ y₂).toReal)
      have hA₁_nn : 0 ≤ A₁ := ENNReal.toReal_nonneg.trans
        (Finset.le_sup' (fun x₁ : X₁ ↦ (W₁ x₁ y₁).toReal)
          (Finset.mem_univ (Classical.arbitrary X₁)))
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x₁, x₂⟩ _ ↦ ?_
        rw [toReal_channelProd_apply]
        exact mul_le_mul (Finset.le_sup' (fun x : X₁ ↦ (W₁ x y₁).toReal) (Finset.mem_univ x₁))
          (Finset.le_sup' (fun x : X₂ ↦ (W₂ x y₂).toReal) (Finset.mem_univ x₂))
          ENNReal.toReal_nonneg hA₁_nn
      · obtain ⟨x₁, _, hx₁⟩ :=
          Finset.exists_max_image Finset.univ (fun x : X₁ ↦ (W₁ x y₁).toReal) Finset.univ_nonempty
        obtain ⟨x₂, _, hx₂⟩ :=
          Finset.exists_max_image Finset.univ (fun x : X₂ ↦ (W₂ x y₂).toReal) Finset.univ_nonempty
        have h1 : (W₁ x₁ y₁).toReal = A₁ :=
          le_antisymm (Finset.le_sup' (fun x : X₁ ↦ (W₁ x y₁).toReal) (Finset.mem_univ x₁))
            (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ hx₁ x (Finset.mem_univ x))
        have h2 : (W₂ x₂ y₂).toReal = A₂ :=
          le_antisymm (Finset.le_sup' (fun x : X₂ ↦ (W₂ x y₂).toReal) (Finset.mem_univ x₂))
            (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ hx₂ x (Finset.mem_univ x))
        rw [← h1, ← h2, ← toReal_channelProd_apply]
        exact Finset.le_sup' (fun x : X₁ × X₂ ↦ (channelProd W₁ W₂ x (y₁, y₂)).toReal)
          (Finset.mem_univ (x₁, x₂))
    rw [renyiCapacity_top_eq_log_sum_sup', renyiCapacity_top_eq_log_sum_sup',
      renyiCapacity_top_eq_log_sum_sup', hS_eq, Real.log_mul hS₁_pos.ne' hS₂_pos.ne']
  · have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal htop
    obtain ⟨p₁, _, hp₁⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hr₀ hr₁ W₁
    obtain ⟨p₂, _, hp₂⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hr₀ hr₁ W₂
    have hge : renyiCapacity α W₁ + renyiCapacity α W₂ ≤
        renyiCapacity α (channelProd W₁ W₂) := by
      rw [← hα_eq, ← hp₁, ← hp₂, ← channelSibsonMutualInfo_channelProd]
      exact channelSibsonMutualInfo_le_renyiCapacity _ (p₁.prod p₂) _
    let mY₁ : MeasurableSpace Y₁ := ⊤
    let mY₂ : MeasurableSpace Y₂ := ⊤
    have _ : @MeasurableSingletonClass Y₁ mY₁ := ⟨fun _ ↦ trivial⟩
    have _ : @MeasurableSingletonClass Y₂ mY₂ := ⟨fun _ ↦ trivial⟩
    have hle : renyiCapacity α (channelProd W₁ W₂) ≤
        renyiCapacity α W₁ + renyiCapacity α W₂ := by
      rw [← hα_eq,
        ← ENNReal.ofReal_le_ofReal_iff
          (add_nonneg (renyiCapacity_nonneg _ W₁) (renyiCapacity_nonneg _ W₂)),
        renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hr₀ hr₁ (channelProd W₁ W₂),
        ENNReal.ofReal_add (renyiCapacity_nonneg _ W₁) (renyiCapacity_nonneg _ W₂),
        renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hr₀ hr₁ W₁,
        renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hr₀ hr₁ W₂,
        ENNReal.iInf_add]
      refine le_iInf fun q₁ ↦ ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun q₂ ↦ (iInf_le _ (q₁.prod q₂)).trans ?_
      refine iSup_le fun ⟨x₁, x₂⟩ ↦ ?_
      rw [channelProd_def, toMeasure_pmf_prod, toMeasure_pmf_prod, renyiDiv_prod]
      exact add_le_add
        (le_iSup (fun x : X₁ ↦ renyiDiv (ENNReal.ofReal α.toReal) (W₁ x).toMeasure q₁.toMeasure) x₁)
        (le_iSup (fun x : X₂ ↦ renyiDiv (ENNReal.ofReal α.toReal) (W₂ x).toMeasure q₂.toMeasure) x₂)
    exact le_antisymm hle hge

/-- Invariance of Rényi channel capacity under equivalences of input and output alphabets. -/
theorem renyiCapacity_congr_equiv {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (α : ℝ≥0∞) (W : DiscreteChannel X₁ Y₁) :
    renyiCapacity α (fun x₂ ↦ (W (eX.symm x₂)).map eY) = renyiCapacity α W := by
  let mX₁ : MeasurableSpace X₁ := ⊤
  let mY₁ : MeasurableSpace Y₁ := ⊤
  let mX₂ : MeasurableSpace X₂ := ⊤
  let mY₂ : MeasurableSpace Y₂ := ⊤
  have _ : @DiscreteMeasurableSpace X₁ mX₁ := ⟨fun _ ↦ trivial⟩
  have _ : @DiscreteMeasurableSpace Y₁ mY₁ := ⟨fun _ ↦ trivial⟩
  have _ : @DiscreteMeasurableSpace X₂ mX₂ := ⟨fun _ ↦ trivial⟩
  have _ : @DiscreteMeasurableSpace Y₂ mY₂ := ⟨fun _ ↦ trivial⟩
  let e : X₁ × Y₁ ≃ᵐ X₂ × Y₂ :=
    { toEquiv := Equiv.prodCongr eX eY
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hmi : ∀ p₁ : PMF X₁,
      channelSibsonMutualInfo α (p₁.map eX) (fun x₂ ↦ (W (eX.symm x₂)).map eY) =
        channelSibsonMutualInfo α p₁ W := by
    intro p₁
    rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo,
      channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo]
    congr 1
    refine le_antisymm ?_ ?_
    · conv_rhs => rw [sibsonMutualInfo_def]
      refine le_sInf ?_
      rintro _ ⟨Q₁, hQ₁, rfl⟩
      dsimp only
      have : IsProbabilityMeasure Q₁ := hQ₁
      refine (sibsonMutualInfo_le_of_isProbabilityMeasure α _ _ (Q₁.map eY)).trans_eq ?_
      rw [← renyiDiv_map_measurableEquiv α e]
      congr 1
      · refine Measure.ext_of_singleton fun ⟨x₂, y₂⟩ ↦ ?_
        rw [compProd_discreteChannelToKernel,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x₂, y₂)),
          channelJointPMF_apply, Measure.map_apply e.measurable (measurableSet_singleton (x₂, y₂)),
          compProd_discreteChannelToKernel,
          show (e ⁻¹' {(x₂, y₂)} : Set (X₁ × Y₁)) = {(eX.symm x₂, eY.symm y₂)} by
            ext ⟨x₁, y₁⟩; simp [e, Equiv.eq_symm_apply],
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
          pmf_map_equiv_apply, pmf_map_equiv_apply]
      · refine Measure.ext_of_singleton fun ⟨x₂, y₂⟩ ↦ ?_
        rw [Measure.map_apply e.measurable (measurableSet_singleton (x₂, y₂)),
          show (e ⁻¹' {(x₂, y₂)} : Set (X₁ × Y₁)) = {(eX.symm x₂, eY.symm y₂)} by
            ext ⟨x₁, y₁⟩; simp [e, Equiv.eq_symm_apply],
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x₂),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (eX.symm x₂)),
          pmf_map_equiv_apply,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton y₂),
          show (eY ⁻¹' {y₂} : Set Y₁) = {eY.symm y₂} by ext y₁; simp [Equiv.eq_symm_apply]]
    · conv_rhs => rw [sibsonMutualInfo_def]
      refine le_sInf ?_
      rintro _ ⟨Q₂, hQ₂, rfl⟩
      dsimp only
      have : IsProbabilityMeasure Q₂ := hQ₂
      refine (sibsonMutualInfo_le_of_isProbabilityMeasure α _ _ (Q₂.map eY.symm)).trans_eq ?_
      rw [← renyiDiv_map_measurableEquiv α e.symm]
      congr 1
      · refine Measure.ext_of_singleton fun ⟨x₁, y₁⟩ ↦ ?_
        rw [compProd_discreteChannelToKernel,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x₁, y₁)),
          channelJointPMF_apply,
          Measure.map_apply e.symm.measurable (measurableSet_singleton (x₁, y₁)),
          compProd_discreteChannelToKernel,
          show (e.symm ⁻¹' {(x₁, y₁)} : Set (X₂ × Y₂)) = {(eX x₁, eY y₁)} by
            ext ⟨x₂, y₂⟩; simp [e, Equiv.symm_apply_eq],
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
          pmf_map_equiv_apply, pmf_map_equiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · refine Measure.ext_of_singleton fun ⟨x₁, y₁⟩ ↦ ?_
        rw [Measure.map_apply e.symm.measurable (measurableSet_singleton (x₁, y₁)),
          show (e.symm ⁻¹' {(x₁, y₁)} : Set (X₂ × Y₂)) = {(eX x₁, eY y₁)} by
            ext ⟨x₂, y₂⟩; simp [e, Equiv.symm_apply_eq],
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x₁),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (eX x₁)),
          pmf_map_equiv_apply, Equiv.symm_apply_apply,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton y₁),
          show (eY.symm ⁻¹' {y₁} : Set Y₂) = {eY y₁} by ext y₂; simp [Equiv.symm_apply_eq]]
  rw [renyiCapacity_def, renyiCapacity_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine ⟨fun ⟨p₂, hp₂⟩ ↦ ⟨p₂.map eX.symm, ?_⟩, fun ⟨p₁, hp₁⟩ ↦ ⟨p₁.map eX, ?_⟩⟩
  · have heq : (p₂.map eX.symm).map eX = p₂ := by
      ext x₂
      rw [pmf_map_equiv_apply, pmf_map_equiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [← hp₂, ← hmi (p₂.map eX.symm), heq]
  · rw [← hp₁, hmi p₁]

/-- **Additivity of Rényi channel capacity on $n$-fold memoryless extensions**:
for every $n \in \mathbb{N}$, finite alphabets $X, Y$, and extended order $\alpha \in [0, \infty]$,
$$R_\alpha(W^{\otimes n}) = n \, R_\alpha(W).$$ -/
theorem renyiCapacity_dmcExtend {X Y : Type*} [Finite X] [Finite Y]
    (n : ℕ) (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α (dmcExtend n W) = (n : ℝ) * renyiCapacity α W := by
  induction n with
  | zero =>
    have h0 : renyiCapacity α (dmcExtend 0 W) = 0 := by
      rw [renyiCapacity_def]
      have hconst : ∀ p : PMF (Fin 0 → X), channelSibsonMutualInfo α p (dmcExtend 0 W) = 0 := by
        intro p
        obtain ⟨x₀, _⟩ := p.support_nonempty
        have h1 : p x₀ = 1 := by
          have hts := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
          rw [Fintype.sum_subsingleton _ x₀] at hts
          exact hts
        have hp : p = PMF.pure x₀ := by
          ext x
          rw [Subsingleton.elim x x₀, h1, PMF.pure_apply_self]
        rw [hp, channelSibsonMutualInfo_pure]
      simp [hconst]
    simp [h0]
  | succ n ih =>
    rcases isEmpty_or_nonempty X with _ | _
    · have hemp : IsEmpty (Fin (n + 1) → X) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
      simp
    · let eX : (Fin (n + 1) → X) ≃ X × (Fin n → X) := (Fin.consEquiv (fun _ ↦ X)).symm
      let eY : (Fin (n + 1) → Y) ≃ Y × (Fin n → Y) := (Fin.consEquiv (fun _ ↦ Y)).symm
      have hstep : dmcExtend (n + 1) W =
          fun x ↦ ((channelProd W (dmcExtend n W)) (eX x)).map eY.symm := by
        ext x y
        rw [dmcExtend_apply, pmf_map_equiv_apply, channelProd_apply_pair,
          dmcExtend_apply]
        exact Fin.prod_univ_succ fun i : Fin (n + 1) ↦ W (x i) (y i)
      have hcongr := renyiCapacity_congr_equiv eX.symm eY.symm α
        (channelProd W (dmcExtend n W))
      have hchan : (fun x : Fin (n + 1) → X ↦
          (channelProd W (dmcExtend n W) (eX.symm.symm x)).map eY.symm) =
          dmcExtend (n + 1) W := by
        ext x y
        have hx : eX.symm.symm x = eX x := rfl
        rw [hx, hstep]
      rw [hchan] at hcongr
      rw [hcongr, renyiCapacity_channelProd, ih, Nat.cast_succ]
      ring

end ProdAdditivity

end InformationTheory

end
