module

public import PaperLib.Statistics.Resampling.Subsampling
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Hoeffding's Exponential Concentration Inequality for Complete Ordered $U$-Statistics

This module establishes Hoeffding's exponential sub-Gaussian moment-generating function bound and
finite-sample tail concentration inequalities (Hoeffding 1963, *J. Amer. Statist. Assoc.* 58,
Section 5a) for complete ordered $U$-statistics `ProbabilityTheory.orderedUStatistic` of bounded
measurable kernels on finite product probability spaces and independent identically distributed
random variables.

Writing $q = \lfloor n / m \rfloor$ for $1 \le m \le n$, any observation vector $x \in \alpha^n$
splits into $q$ disjoint contiguous $m$-blocks whose block average $B(x)$ has bounded differences
$(b - a) / q$ under the product law $\mu^{\otimes n}$, hence is sub-Gaussian with variance proxy
$(b - a)^2 / (4 q)$. Representing $U_{\mathrm{Fin}\,m}(h; x)$ as the uniform permutation average of
$x \mapsto B(x \circ \pi)$ over $S_n$ and applying Jensen's inequality for $\exp$ transfers the
sub-Gaussian moment-generating bound directly to $U_{\mathrm{Fin}\,m}(h; \cdot) - \mathbb{E}[h]$.

## Main declarations

* `ProbabilityTheory.hasSubgaussianMGF_orderedUStatistic_sub_pi`,
  `ProbabilityTheory.mgf_orderedUStatistic_sub_pi_le`
* `ProbabilityTheory.measureReal_orderedUStatistic_sub_ge_le`,
  `ProbabilityTheory.measureReal_orderedUStatistic_sub_le_neg_le`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le`
* `ProbabilityTheory.measureReal_orderedUStatistic_sub_ge_le_guarded`,
  `ProbabilityTheory.measureReal_orderedUStatistic_sub_le_neg_le_guarded`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le_guarded`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le_of_nonneg`
* `ProbabilityTheory.hasSubgaussianMGF_orderedUStatistic_sub_of_iIndepFun`,
  `ProbabilityTheory.measureReal_orderedUStatistic_sub_ge_le_of_iIndepFun`,
  `ProbabilityTheory.measureReal_orderedUStatistic_sub_le_neg_le_of_iIndepFun`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le_of_iIndepFun`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le_guarded_of_iIndepFun`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_ge_le_of_nonneg_of_iIndepFun`
* `ProbabilityTheory.exists_orderedUStatistic_tail_bound_witness_fin_three`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_const_sub_ge_eq_zero`

## References

* Nina M. Gottschling, David Iagaru, Jakob Gawlikowski, Ioannis Sgouralis, *Average Kernel Sizes
  -- Computable Sharp Accuracy Bounds for Inverse Problems*, arXiv:2510.10229 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Disjoint Block Decomposition and Permutation Averaging -/

section Helpers

private def blockEmbedding {m n : ℕ} (r : Fin (n / m)) : Fin m ↪ Fin n where
  toFun i := ⟨r.val * m + i.val, by
    calc r.val * m + i.val < r.val * m + m := Nat.add_lt_add_left i.isLt _
      _ = (r.val + 1) * m := (Nat.succ_mul r.val m).symm
      _ ≤ (n / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt r.isLt)
      _ ≤ n := Nat.div_mul_le_self n m⟩
  inj' i₁ i₂ h12 := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h12))

private def blockSigmaEmbedding {m n : ℕ} : ((_ : Fin (n / m)) × Fin m) ↪ Fin n where
  toFun p := blockEmbedding p.1 p.2
  inj' p₁ p₂ h := by
    have hm : 0 < m := Nat.zero_lt_of_lt p₁.2.isLt
    have hval : p₁.1.val * m + p₁.2.val = p₂.1.val * m + p₂.2.val := congrArg Fin.val h
    have h1 : p₁.1.val = p₂.1.val := by
      have hd := congrArg (· / m) hval
      rwa [Nat.mul_comm p₁.1.val m, Nat.mul_comm p₂.1.val m, Nat.mul_add_div hm,
        Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt,
        Nat.add_zero, Nat.add_zero] at hd
    have h2 : p₁.2.val = p₂.2.val := by
      rw [h1] at hval
      exact Nat.add_left_cancel hval
    rcases p₁ with ⟨r₁, i₁⟩
    rcases p₂ with ⟨r₂, i₂⟩
    obtain rfl : r₁ = r₂ := Fin.ext h1
    obtain rfl : i₁ = i₂ := Fin.ext h2
    rfl

private def blockSplit {m n : ℕ} {α : Type*} (x : Fin n → α) : Fin (n / m) → Fin m → α :=
  fun r i ↦ x (blockEmbedding r i)

private lemma measurePreserving_blockSplit (m n : ℕ) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (blockSplit (m := m) (n := n) (α := α))
      (Measure.pi fun _ : Fin n ↦ μ)
      (Measure.pi fun _ : Fin (n / m) ↦ Measure.pi fun _ : Fin m ↦ μ) := by
  have h1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ)
    (blockSigmaEmbedding (m := m) (n := n))
  have h2 := TauCeti.measurePreserving_piCurry (fun (_ : Fin (n / m)) (_ : Fin m) ↦ μ)
  exact h2.comp h1

private noncomputable def blockAvg {m q : ℕ} {α : Type*} (h : (Fin m → α) → ℝ)
    (z : Fin q → Fin m → α) : ℝ :=
  (q : ℝ)⁻¹ * ∑ r : Fin q, h (z r)

private lemma measurable_blockAvg {m q : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) :
    Measurable (blockAvg (m := m) (q := q) h) := by
  unfold blockAvg
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun r _ ↦
    hh.comp (measurable_pi_apply r))

private lemma hasBoundedDifferences_blockAvg {m q : ℕ} {α : Type*}
    {h : (Fin m → α) → ℝ} {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) :
    HasBoundedDifferences (blockAvg (m := m) (q := q) h) (fun _ ↦ (b - a) / (q : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro r₀ z z' hzz'
  have hdiff : ∑ r : Fin q, h (z r) - ∑ r : Fin q, h (z' r) = h (z r₀) - h (z' r₀) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single r₀ (fun r _ hr ↦ by rw [hzz' r hr, sub_self])
      (fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀)
  have hosc : |h (z r₀) - h (z' r₀)| ≤ b - a :=
    abs_le.mpr ⟨by linarith [(hab (z r₀)).1, (hab (z' r₀)).2],
      by linarith [(hab (z r₀)).2, (hab (z' r₀)).1]⟩
  calc
    |blockAvg h z - blockAvg h z'|
      = |(q : ℝ)⁻¹ * (∑ r : Fin q, h (z r) - ∑ r : Fin q, h (z' r))| := by
        simp only [blockAvg, mul_sub]
    _ = (q : ℝ)⁻¹ * |h (z r₀) - h (z' r₀)| := by
        rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q))]
    _ ≤ (q : ℝ)⁻¹ * (b - a) :=
        mul_le_mul_of_nonneg_left hosc (inv_nonneg.mpr (Nat.cast_nonneg q))
    _ = (b - a) / (q : ℝ) := by rw [div_eq_inv_mul]

private lemma integral_blockAvg_pi {m q : ℕ} (hq : 0 < q) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ} (hh : Measurable h)
    {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) :
    ∫ z, blockAvg h z ∂Measure.pi (fun _ : Fin q ↦ Measure.pi fun _ : Fin m ↦ μ) =
      ∫ y, h y ∂Measure.pi fun _ : Fin m ↦ μ := by
  let πm := Measure.pi fun _ : Fin m ↦ μ
  let πQ := Measure.pi fun _ : Fin q ↦ πm
  have hh_int : Integrable h πm := by
    refine Integrable.of_bound hh.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 : -max |a| |b| ≤ a := by linarith [le_max_left |a| |b|, neg_abs_le a]
    have h2 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨h1.trans (hab y).1, (hab y).2.trans h2⟩
  have hint_r : ∀ r : Fin q, Integrable (fun z : Fin q → Fin m → α ↦ h (z r)) πQ := fun r ↦
    (measurePreserving_eval (fun _ : Fin q ↦ πm) r).integrable_comp_of_integrable hh_int
  have heval_r : ∀ r : Fin q, ∫ z, h (z r) ∂πQ = ∫ y, h y ∂πm := fun r ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ πm) r
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hh_int.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [blockAvg]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
  simp_rw [heval_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (q : ℝ)⁻¹ * ((q : ℝ) * ∫ y, h y ∂πm) = ∫ y, h y ∂πm
  field_simp [hq_ne]

private lemma perm_average_eq_orderedUStatistic {m n : ℕ} (hmn : m ≤ n) {α E : Type*}
    [AddCommMonoid E] [Module ℝ E] (h : (Fin m → α) → E) (x : Fin n → α) (e₀ : Fin m ↪ Fin n) :
    ((Nat.factorial n : ℕ) : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) =
      orderedUStatistic h x := by
  classical
  let act : Equiv.Perm (Fin n) → (Fin m ↪ Fin n) := fun π ↦ e₀.trans π.toEmbedding
  let P : Fin n → Prop := fun j ↦ j ∉ Set.range e₀
  have hcard_compl : Fintype.card (Subtype P) = n - m := by
    dsimp only [P]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective e₀.injective,
      Fintype.card_fin]
  have hstab_card :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ i : Fin m, τ (e₀ i) = e₀ i).card =
        (n - m).factorial := by
    rw [← Fintype.card_coe, ← hcard_compl, ← Fintype.card_perm]
    refine Fintype.card_congr
      { toFun := fun τ ↦ τ.val.subtypePerm fun j ↦ by
          have hτ := (Finset.mem_filter.mp τ.property).2
          exact ⟨fun hj ⟨i, hi⟩ ↦ hj ⟨i, by rw [← hi, hτ i]⟩,
            fun hj ⟨i, hi⟩ ↦ hj ⟨i, τ.val.injective (by rw [hτ i, hi])⟩⟩
        invFun := fun γ ↦ ⟨Equiv.Perm.ofSubtype γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ Equiv.Perm.ofSubtype_apply_of_not_mem γ (by simp [P])⟩⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by
          by_cases hj : P j
          · exact Equiv.Perm.ofSubtype_apply_of_mem _ hj
          · dsimp only [P] at hj
            push Not at hj
            obtain ⟨i, rfl⟩ := hj
            exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [P])).trans
              ((Finset.mem_filter.mp hτ).2 i).symm)
        right_inv := fun γ ↦ by ext ⟨j, hj⟩; simp }
  have hfiber_eq : ∀ e : Fin m ↪ Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ act π = e).card = (n - m).factorial := by
    intro e
    obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    rw [← hstab_card]
    refine Finset.card_bij (fun π _ ↦ σ₀⁻¹ * π) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have h1 : π (e₀ i) = e i := DFunLike.congr_fun hπ.2 i
      rw [Equiv.Perm.mul_apply, h1, ← hσ₀ i]
      exact σ₀.symm_apply_apply (e₀ i)
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun i ↦ ?_⟩,
        by simp⟩
      change (σ₀ * τ) (e₀ i) = e i
      rw [Equiv.Perm.mul_apply, hτ.2 i, hσ₀ i]
  have hsum_act : ∑ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) =
      (n - m).factorial • ∑ e : Fin m ↪ Fin n, h (x ∘ e) := by
    have hfun : ∀ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) = h (x ∘ act π) := fun _ ↦ rfl
    simp_rw [hfun]
    rw [← Finset.sum_fiberwise_of_maps_to (g := act) (fun _ _ ↦ Finset.mem_univ _),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc ∑ π ∈ Finset.univ.filter (fun π ↦ act π = e), h (x ∘ act π)
        = ∑ _ ∈ Finset.univ.filter (fun π ↦ act π = e), h (x ∘ e) :=
          Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
      _ = (n - m).factorial • h (x ∘ e) := by rw [Finset.sum_const, hfiber_eq e]
  have hcard_emb : Fintype.card (Fin m ↪ Fin n) * (n - m).factorial = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_div hmn]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n m))
  have hsub_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hemb_ne : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) ≠ 0 := fun h0 ↦ hn_ne <| by
    have : ((Fintype.card (Fin m ↪ Fin n) * (n - m).factorial : ℕ) : ℝ) = 0 := by
      push_cast; rw [h0, zero_mul]
    rwa [hcard_emb] at this
  rw [orderedUStatistic_def, hsum_act, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hcast : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hcard_emb
  rw [← hcast]
  field_simp [hemb_ne, hsub_ne]

private lemma measurePreserving_comp_perm (n : ℕ) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → α ↦ x ∘ π)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π.symm
  have hfun : (fun x : Fin n → α ↦ x ∘ π) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm : (Fin n → α) → Fin n → α) := by
    ext x i
    change x (π i) = Equiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm x i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  rwa [← hfun] at hmp

private lemma a_le_b_of_mem_Icc_pi {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ} {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) :
    a ≤ b := by
  have hne : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let y₀ : Fin m → α := fun _ ↦ Classical.choice hne
  exact (hab y₀).1.trans (hab y₀).2

private lemma orderedUStatistic_const_sub_integral_eq_zero {m n : ℕ} (hmn : m ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ}
    {a : ℝ} (ha : ∀ y, h y ∈ Set.Icc a a) (x : Fin n → α) :
    orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) = 0 := by
  have hconst : h = fun _ ↦ a := funext fun y ↦ le_antisymm (ha y).2 (ha y).1
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  rw [hconst, orderedUStatistic_const, integral_const, probReal_univ, one_smul, sub_self]

end Helpers

/-! ### 2. Sub-Gaussian MGF Bound on Finite Product Spaces -/

section ProductMGF

/-- **Hoeffding's exponential sub-Gaussian MGF bound for complete ordered $U$-statistics.**
For $1 \le m \le n$, a probability measure $\mu$, and a measurable kernel
$h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ taking values in $[a, b]$, the centered
complete ordered $U$-statistic
$x \mapsto U_{\mathrm{Fin}\,m}(h; x) - \int h\,d\mu^{\otimes m}$ has a sub-Gaussian
moment-generating function under $\mu^{\otimes n}$ with variance proxy
$(b - a)^2 / (4 \lfloor n / m \rfloor)$. -/
theorem hasSubgaussianMGF_orderedUStatistic_sub_pi {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) :
    HasSubgaussianMGF
      (fun x : Fin n → α ↦ orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))
      (Real.toNNReal ((b - a) ^ 2 / (4 * ((n / m : ℕ) : ℝ))))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  let q : ℕ := n / m
  have hq_pos : 0 < q := Nat.div_pos hmn hm
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hab_le : a ≤ b := a_le_b_of_mem_Icc_pi μ hab
  let πm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  let πn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let πQ : Measure (Fin q → Fin m → α) := Measure.pi fun _ : Fin q ↦ πm
  let c : ℝ := ∫ y, h y ∂πm
  let v : ℝ≥0 := Real.toNNReal ((b - a) ^ 2 / (4 * (q : ℝ)))
  have hbd_avg :=
    (hasBoundedDifferences_blockAvg (m := m) (q := q) hab).hasSubgaussianMGF_sub_integral
      (fun _ : Fin q ↦ πm) (measurable_blockAvg hh)
  rw [integral_blockAvg_pi hq_pos μ hh hab] at hbd_avg
  have hv_eq : (∑ _ : Fin q, ((b - a) / (q : ℝ)).toNNReal ^ 2 / 4) = v := by
    rw [← NNReal.coe_inj]
    have hnn : 0 ≤ (b - a) / (q : ℝ) := div_nonneg (sub_nonneg.mpr hab_le) (Nat.cast_nonneg q)
    have hnn2 : 0 ≤ (b - a) ^ 2 / (4 * (q : ℝ)) := by positivity
    simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hnn2]
    field_simp [hq_ne]
  rw [hv_eq] at hbd_avg
  let B : (Fin n → α) → ℝ := fun x ↦ blockAvg h (blockSplit x)
  have hmp_split : MeasurePreserving (blockSplit (m := m) (n := n) (α := α)) πn πQ :=
    measurePreserving_blockSplit m n μ
  have hB_sg : HasSubgaussianMGF (fun x : Fin n → α ↦ B x - c) v πn := by
    have heq : (fun x : Fin n → α ↦ B x - c) =
        (fun z : Fin q → Fin m → α ↦ blockAvg h z - c) ∘ blockSplit := rfl
    rw [heq]
    refine HasSubgaussianMGF.of_map hmp_split.measurable.aemeasurable ?_
    rwa [hmp_split.map_eq]
  have hU_eq_B : ∀ x : Fin n → α, orderedUStatistic h x - c =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) := fun x ↦ by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsum_B : ((n.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin n), B (x ∘ π) =
        orderedUStatistic h x := by
      have hB_unfold : ∀ π : Equiv.Perm (Fin n), B (x ∘ π) =
          (q : ℝ)⁻¹ * ∑ r : Fin q, h (x ∘ ⇑π ∘ ⇑(blockEmbedding (m := m) (n := n) r)) :=
        fun _ ↦ rfl
      simp_rw [hB_unfold, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin q,
          ∑ π : Equiv.Perm (Fin n), h (x ∘ ⇑π ∘ ⇑(blockEmbedding (m := m) (n := n) r)) =
            (n.factorial : ℝ) * orderedUStatistic h x := fun r ↦ by
        have hp := perm_average_eq_orderedUStatistic hmn h x (blockEmbedding r)
        simp only [smul_eq_mul] at hp
        calc
          ∑ π : Equiv.Perm (Fin n), h (x ∘ ⇑π ∘ ⇑(blockEmbedding (m := m) (n := n) r))
            = (n.factorial : ℝ) * (((n.factorial : ℝ))⁻¹ *
                ∑ π : Equiv.Perm (Fin n),
                  h (x ∘ ⇑π ∘ ⇑(blockEmbedding (m := m) (n := n) r))) := by
              field_simp [hn_ne]
          _ = (n.factorial : ℝ) * orderedUStatistic h x := by rw [hp]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne, hq_ne]
    rw [hcard_perm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
      nsmul_eq_mul, mul_sub, hsum_B]
    field_simp [hn_ne]
  have hN_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hjensen : ∀ t (x : Fin n → α),
      Real.exp (t * (orderedUStatistic h x - c)) ≤
        ∑ π : Equiv.Perm (Fin n),
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * Real.exp (t * (B (x ∘ π) - c)) := by
    intro t x
    have hcomb : t * (orderedUStatistic h x - c) =
        ∑ π : Equiv.Perm (Fin n),
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ • (t * (B (x ∘ π) - c)) := by
      rw [hU_eq_B x, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [smul_eq_mul]
    rw [hcomb]
    refine (convexOn_exp.map_sum_le
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ (fun _ _ ↦ Set.mem_univ _)).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hint_perm : ∀ t (π : Equiv.Perm (Fin n)),
      Integrable (fun x : Fin n → α ↦
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * Real.exp (t * (B (x ∘ π) - c))) πn :=
    fun t π ↦ ((measurePreserving_comp_perm n μ π).integrable_comp_of_integrable
      (hB_sg.integrable_exp_mul t)).const_mul _
  have hU_meas : Measurable (fun x : Fin n → α ↦ orderedUStatistic h x) := by
    simp only [orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
      hh.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (integrable_finsetSum Finset.univ fun π _ ↦ hint_perm t π).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hU_meas.sub measurable_const))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hjensen t x
  · have hsum_int : Integrable (fun x : Fin n → α ↦ ∑ π : Equiv.Perm (Fin n),
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * Real.exp (t * (B (x ∘ π) - c))) πn :=
      integrable_finsetSum Finset.univ fun π _ ↦ hint_perm t π
    have hU_int : Integrable (fun x : Fin n → α ↦
        Real.exp (t * (orderedUStatistic h x - c))) πn :=
      hsum_int.mono' ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hU_meas.sub measurable_const))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hjensen t x)
    have hperm_eval : ∀ π : Equiv.Perm (Fin n),
        ∫ x : Fin n → α, Real.exp (t * (B (x ∘ π) - c)) ∂πn =
          ∫ x : Fin n → α, Real.exp (t * (B x - c)) ∂πn := fun π ↦ by
      have hfun : (fun x : Fin n → α ↦ x ∘ π) =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm : (Fin n → α) → Fin n → α) := by
        ext x i
        change x (π i) = Equiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm x i
        rw [Equiv.piCongrLeft_apply_eq_cast]
        simp
      have hcomp : (fun x : Fin n → α ↦ Real.exp (t * (B (x ∘ π) - c))) =
          fun x ↦ Real.exp (t * (B ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm) x)
            - c)) := by
        funext x; exact congrArg (fun z ↦ Real.exp (t * (B z - c))) (congrFun hfun x)
      rw [hcomp]
      exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π.symm).integral_comp'
        (fun x : Fin n → α ↦ Real.exp (t * (B x - c)))
    rw [mgf]
    calc
      ∫ x : Fin n → α, Real.exp (t * (orderedUStatistic h x - c)) ∂πn
        ≤ ∫ x : Fin n → α, ∑ π : Equiv.Perm (Fin n),
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * Real.exp (t * (B (x ∘ π) - c)) ∂πn :=
          integral_mono hU_int hsum_int (hjensen t)
      _ = ∑ π : Equiv.Perm (Fin n),
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
              ∫ x : Fin n → α, Real.exp (t * (B (x ∘ π) - c)) ∂πn := by
          rw [integral_finsetSum Finset.univ fun π _ ↦ hint_perm t π]
          exact Finset.sum_congr rfl fun π _ ↦ integral_const_mul _ _
      _ = ∑ _ : Equiv.Perm (Fin n),
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * mgf (fun x ↦ B x - c) πn t := by
          simp_rw [hperm_eval, mgf]
      _ ≤ ∑ _ : Equiv.Perm (Fin n),
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
          gcongr with π
          exact hB_sg.mgf_le t
      _ = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hN_ne, one_mul]

/-- Explicit moment-generating function bound for complete ordered $U$-statistics under
$\mu^{\otimes n}$: for every $t \in \mathbb{R}$,
$\int \exp(t (U_{\mathrm{Fin}\,m}(h; x) - \mathbb{E}[h]))\,d\mu^{\otimes n}(x) \le
\exp\bigl((b - a)^2 t^2 / (8 \lfloor n / m \rfloor)\bigr)$. -/
theorem mgf_orderedUStatistic_sub_pi_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ}
    (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) (t : ℝ) :
    ∫ x : Fin n → α, Real.exp
        (t * (orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)))
        ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      Real.exp ((b - a) ^ 2 * t ^ 2 / (8 * ((n / m : ℕ) : ℝ))) := by
  have hmgf := (hasSubgaussianMGF_orderedUStatistic_sub_pi hm hmn μ hh hab).mgf_le t
  rw [mgf, Real.coe_toNNReal _ (by positivity)] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  ring

end ProductMGF

/-! ### 3. Hoeffding Tail Concentration Inequalities for Complete Ordered $U$-Statistics -/

section TailBounds

private lemma ustat_exponent_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {a b : ℝ}
    (hab_lt : a < b) (δ : ℝ) :
    -δ ^ 2 / (2 * ((Real.toNNReal ((b - a) ^ 2 / (4 * ((n / m : ℕ) : ℝ))) : ℝ≥0) : ℝ)) =
      -2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2 := by
  have hq_pos : (0 : ℝ) < ((n / m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hmn hm)
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp [hq_pos.ne', hba_pos.ne']
  ring

/-- **One-sided upper Hoeffding tail inequality for complete ordered $U$-statistics.** For
$1 \le m \le n$, a measurable kernel $h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ valued in
$[a, b]$ with $a < b$, and $\delta \ge 0$,
$\mu^{\otimes n}\{x : U_{\mathrm{Fin}\,m}(h; x) - \mathbb{E}[h] \ge \delta\} \le
\exp\bigl(-2 \lfloor n / m \rfloor \delta^2 / (b - a)^2\bigr)$. -/
theorem measureReal_orderedUStatistic_sub_ge_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin m → α) → ℝ}
    (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) (hab_lt : a < b) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | δ ≤ orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)} ≤
      Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_pi hm hmn μ hh hab).measure_ge_le hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

/-- **One-sided lower Hoeffding tail inequality for complete ordered $U$-statistics.** For
$1 \le m \le n$, a measurable kernel $h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ valued in
$[a, b]$ with $a < b$, and $\delta \ge 0$,
$\mu^{\otimes n}\{x : U_{\mathrm{Fin}\,m}(h; x) - \mathbb{E}[h] \le -\delta\} \le
\exp\bigl(-2 \lfloor n / m \rfloor \delta^2 / (b - a)^2\bigr)$. -/
theorem measureReal_orderedUStatistic_sub_le_neg_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b)
    (hab_lt : a < b) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ -δ} ≤
      Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have hset : {x : Fin n → α |
      orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ -δ} =
      {x : Fin n → α |
        δ ≤ -(orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rw [hset]
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_pi hm hmn μ hh hab).neg.measure_ge_le hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

/-- **Two-sided Hoeffding tail inequality for complete ordered $U$-statistics.** For
$1 \le m \le n$, a measurable kernel $h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ valued in
$[a, b]$ with $a < b$, and $\delta \ge 0$,
$\mu^{\otimes n}\{x : |U_{\mathrm{Fin}\,m}(h; x) - \mathbb{E}[h]| \ge \delta\} \le
2 \exp\bigl(-2 \lfloor n / m \rfloor \delta^2 / (b - a)^2\bigr)$. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b)
    (hab_lt : a < b) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          δ ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_pi hm hmn μ hh
    hab).measureReal_abs_ge_le_two_mul_exp hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

private lemma measureReal_le_guarded_ite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s : Set Ω} {a b δ bound : ℝ} (hδ : 0 ≤ δ)
    (heq_empty : a = b → 0 < δ → s = ∅) (hne_bound : a < b → P.real s ≤ bound)
    (hab_le : a ≤ b) :
    P.real s ≤ if a = b then (if δ = 0 then 1 else 0) else bound := by
  by_cases heq : a = b
  · simp only [heq, ↓reduceIte]
    rcases hδ.eq_or_lt with rfl | hδ_pos
    · simp only [↓reduceIte]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    · simp only [hδ_pos.ne', ↓reduceIte]
      rw [heq_empty heq hδ_pos, measureReal_empty]
  · simp only [heq, ↓reduceIte]
    exact hne_bound (lt_of_le_of_ne hab_le heq)

/-- Guarded one-sided upper Hoeffding tail inequality for complete ordered $U$-statistics without
requiring $a < b$. When $a = b$, the bound is $1$ at $\delta = 0$ and $0$ for $\delta > 0$. -/
theorem measureReal_orderedUStatistic_sub_ge_le_guarded {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | δ ≤ orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)} ≤
      if a = b then (if δ = 0 then 1 else 0)
      else Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  refine measureReal_le_guarded_ite _ hδ (fun heq hδ_pos ↦ ?_)
    (fun hlt ↦ measureReal_orderedUStatistic_sub_ge_le hm hmn μ hh hab hlt hδ)
    (a_le_b_of_mem_Icc_pi μ hab)
  subst heq
  ext x
  rw [Set.mem_ofPred_eq, orderedUStatistic_const_sub_integral_eq_zero hmn μ hab x]
  simp [not_le.mpr hδ_pos]

/-- Guarded one-sided lower Hoeffding tail inequality for complete ordered $U$-statistics without
requiring $a < b$. When $a = b$, the bound is $1$ at $\delta = 0$ and $0$ for $\delta > 0$. -/
theorem measureReal_orderedUStatistic_sub_le_neg_le_guarded {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ -δ} ≤
      if a = b then (if δ = 0 then 1 else 0)
      else Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  refine measureReal_le_guarded_ite _ hδ (fun heq hδ_pos ↦ ?_)
    (fun hlt ↦ measureReal_orderedUStatistic_sub_le_neg_le hm hmn μ hh hab hlt hδ)
    (a_le_b_of_mem_Icc_pi μ hab)
  subst heq
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [orderedUStatistic_const_sub_integral_eq_zero hmn μ hab x]
  linarith

/-- Guarded two-sided Hoeffding tail inequality for complete ordered $U$-statistics without
requiring $a < b$. When $a = b$, the bound is $1$ at $\delta = 0$ and $0$ for $\delta > 0$. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le_guarded {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          δ ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      if a = b then (if δ = 0 then 1 else 0)
      else 2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  refine measureReal_le_guarded_ite _ hδ (fun heq hδ_pos ↦ ?_)
    (fun hlt ↦ measureReal_abs_orderedUStatistic_sub_ge_le hm hmn μ hh hab hlt hδ)
    (a_le_b_of_mem_Icc_pi μ hab)
  subst heq
  ext x
  rw [Set.mem_ofPred_eq, orderedUStatistic_const_sub_integral_eq_zero hmn μ hab x, abs_zero]
  simp [not_le.mpr hδ_pos]

/-- Nonnegative bounded kernel specialization ($h(y) \in [0, M]$ with $0 < M$) of Hoeffding's
two-sided tail inequality for complete ordered $U$-statistics under $\mu^{\otimes n}$. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le_of_nonneg {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ y, h y ∈ Set.Icc (0 : ℝ) M) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          δ ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / M ^ 2) := by
  simpa only [sub_zero] using
    measureReal_abs_orderedUStatistic_sub_ge_le hm hmn μ hh hbd hM hδ

end TailBounds

/-! ### 4. Transfer to Independent Identically Distributed Random Variables -/

section IndependentSamples

/-- **Hoeffding's sub-Gaussian MGF bound for ordered $U$-statistics of i.i.d. random variables.**
If $X_0, \dots, X_{n - 1} : \Omega \to \alpha$ are independent and identically distributed with law
$\mu$ under $P$, and $h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ is measurable and valued in
$[a, b]$, then $U_{\mathrm{Fin}\,m}(h; (X_0, \dots, X_{n - 1})) - \int h\,d\mu^{\otimes m}$ has a
sub-Gaussian MGF under $P$ with variance proxy $(b - a)^2 / (4 \lfloor n / m \rfloor)$. -/
theorem hasSubgaussianMGF_orderedUStatistic_sub_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) :
    HasSubgaussianMGF
      (fun ω : Ω ↦ orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))
      (Real.toNNReal ((b - a) ^ 2 / (4 * ((n / m : ℕ) : ℝ)))) P := by
  have hmap : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable]
    congr 1
    funext i
    exact hX_law i
  have hpi := hasSubgaussianMGF_orderedUStatistic_sub_pi hm hmn μ hh hab
  rw [← hmap] at hpi
  exact hpi.of_map (measurable_pi_iff.mpr hX_meas).aemeasurable

/-- One-sided upper Hoeffding tail inequality for complete ordered $U$-statistics evaluated on
independent identically distributed random variables $X_0, \dots, X_{n - 1}$. -/
theorem measureReal_orderedUStatistic_sub_ge_le_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b)
    (hab_lt : a < b) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω : Ω | δ ≤ orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)} ≤
      Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_of_iIndepFun hm hmn P μ hX_meas hX_indep
    hX_law hh hab).measure_ge_le hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

/-- One-sided lower Hoeffding tail inequality for complete ordered $U$-statistics evaluated on
independent identically distributed random variables $X_0, \dots, X_{n - 1}$. -/
theorem measureReal_orderedUStatistic_sub_le_neg_le_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b)
    (hab_lt : a < b) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω : Ω | orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ -δ} ≤
      Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have hset : {ω : Ω | orderedUStatistic h (fun i ↦ X i ω) -
      ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ) ≤ -δ} =
      {ω : Ω | δ ≤ -(orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  rw [hset]
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_of_iIndepFun hm hmn P μ hX_meas hX_indep
    hX_law hh hab).neg.measure_ge_le hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

/-- **Two-sided Hoeffding tail inequality for ordered $U$-statistics of i.i.d. random variables.**
For $1 \le m \le n$, i.i.d. variables $X_0, \dots, X_{n - 1}$ with marginal law $\mu$, a measurable
kernel $h : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ taking values in $[a, b]$ ($a < b$), and
$\delta \ge 0$,
$P\{|U_{\mathrm{Fin}\,m}(h; X) - \int h\,d\mu^{\otimes m}| \ge \delta\} \le
2 \exp\bigl(-2 \lfloor n / m \rfloor \delta^2 / (b - a)^2\bigr)$. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b)
    (hab_lt : a < b) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω : Ω | δ ≤ |orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_orderedUStatistic_sub_of_iIndepFun hm hmn P μ hX_meas hX_indep
    hX_law hh hab).measureReal_abs_ge_le_two_mul_exp hδ
  rwa [ustat_exponent_eq hm hmn hab_lt δ] at htail

/-- Guarded two-sided Hoeffding tail inequality for ordered $U$-statistics of i.i.d. random
variables without requiring $a < b$. When $a = b$, the bound is $1$ at $\delta = 0$ and $0$ for
$\delta > 0$. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le_guarded_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {a b : ℝ} (hab : ∀ y, h y ∈ Set.Icc a b) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    P.real {ω : Ω | δ ≤ |orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      if a = b then (if δ = 0 then 1 else 0)
      else 2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmn)
    calc
      P Set.univ = P (X ⟨0, h0⟩ ⁻¹' Set.univ) := rfl
      _ = (P.map (X ⟨0, h0⟩)) Set.univ :=
        (Measure.map_apply (hX_meas ⟨0, h0⟩) MeasurableSet.univ).symm
      _ = μ Set.univ := by rw [hX_law ⟨0, h0⟩]
      _ = 1 := measure_univ
  refine measureReal_le_guarded_ite P hδ (fun heq hδ_pos ↦ ?_)
    (fun hlt ↦ measureReal_abs_orderedUStatistic_sub_ge_le_of_iIndepFun hm hmn P μ hX_meas hX_indep
      hX_law hh hab hlt hδ) (a_le_b_of_mem_Icc_pi μ hab)
  subst heq
  ext ω
  rw [Set.mem_ofPred_eq, orderedUStatistic_const_sub_integral_eq_zero hmn μ hab _, abs_zero]
  simp [not_le.mpr hδ_pos]

/-- Nonnegative bounded kernel specialization ($h(y) \in [0, M]$ with $0 < M$) of Hoeffding's
two-sided tail inequality for complete ordered $U$-statistics of i.i.d. random variables. -/
theorem measureReal_abs_orderedUStatistic_sub_ge_le_of_nonneg_of_iIndepFun {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {h : (Fin m → α) → ℝ} (hh : Measurable h) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ y, h y ∈ Set.Icc (0 : ℝ) M) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω : Ω | δ ≤ |orderedUStatistic h (fun i ↦ X i ω) -
        ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ)|} ≤
      2 * Real.exp (-2 * ((n / m : ℕ) : ℝ) * δ ^ 2 / M ^ 2) := by
  simpa only [sub_zero] using
    measureReal_abs_orderedUStatistic_sub_ge_le_of_iIndepFun hm hmn P μ hX_meas hX_indep hX_law hh
      hbd hM hδ

end IndependentSamples

/-! ### 5. Non-Vacuity and Constant-Kernel Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3 → Bool` ($m = 2$, $n = 3$) under the symmetric
Bernoulli product measure $\mathrm{Ber}(\mathrm{true}, \mathrm{false}, 1 / 2)^{\otimes 3}$ with
nontrivial pair-equality kernel $h(y) = \mathbf{1}_{y_0 = y_1} \in [0, 1]$ and threshold
$\delta = 1 / 4$: the deviation event has strictly positive probability ($\ge 1 / 8$), obeys
Hoeffding's upper bound, and the bound is strictly positive and nontrivial ($< 2$). -/
theorem exists_orderedUStatistic_tail_bound_witness_fin_three :
    ∃ (μ : Measure Bool) (h : (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ Measurable h ∧ (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ y₁ y₂, h y₁ ≠ h y₂) ∧
      0 < (Measure.pi fun _ : Fin 3 ↦ μ).real
        {x : Fin 3 → Bool | (1 / 4 : ℝ) ≤ |orderedUStatistic h x -
          ∫ y, h y ∂Measure.pi (fun _ : Fin 2 ↦ μ)|} ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real
        {x : Fin 3 → Bool | (1 / 4 : ℝ) ≤ |orderedUStatistic h x -
          ∫ y, h y ∂Measure.pi (fun _ : Fin 2 ↦ μ)|} ≤
        2 * Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) ∧
      0 < 2 * Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) ∧
      2 * Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) < 2 := by
  let p : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let h : (Fin 2 → Bool) → ℝ := fun y ↦ if y 0 = y 1 then 1 else 0
  have hmeas : Measurable h := measurable_of_finite _
  have hbd : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    dsimp [h]
    split_ifs <;> norm_num
  have hne : ∃ y₁ y₂, h y₁ ≠ h y₂ := by
    refine ⟨fun _ ↦ true, fun i ↦ if i = 0 then true else false, ?_⟩
    simp [h]
  have hμ_sing : ∀ b : Bool, μ {b} = (1 / 2 : ℝ≥0∞) := fun b ↦ by
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
      rw [← ENNReal.ofReal_coe_nnreal]
      simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, p]
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
      rw [← ENNReal.ofReal_coe_nnreal]
      simp only [unitInterval.coe_toNNReal, p]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hμ_sing_real : ∀ b : Bool, μ.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    rw [measureReal_def, hμ_sing b]
    norm_num
  have hint_eq : ∫ y, h y ∂Measure.pi (fun _ : Fin 2 ↦ μ) = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ y : Fin 2 → Bool,
        (Measure.pi fun _ : Fin 2 ↦ μ).real {y} • h y = (1 / 4 : ℝ) * h y := fun y ↦ by
      rw [measureReal_def, Measure.pi_singleton]
      simp_rw [hμ_sing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num [smul_eq_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum : ∑ y : Fin 2 → Bool, h y = 2 := by
      have heq : (Finset.univ : Finset (Fin 2 → Bool)).sum h =
          ∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else 0) := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Bool)
          (fun y ↦ if y 0 = y 1 then (1 : ℝ) else 0)
          (fun q : Bool × Bool ↦ if q.1 = q.2 then (1 : ℝ) else 0) fun y ↦ rfl
      rw [heq]
      simp
    rw [hsum]
    norm_num
  let x₀ : Fin 3 → Bool := fun _ ↦ true
  have hx₀_mem : x₀ ∈ {x : Fin 3 → Bool | (1 / 4 : ℝ) ≤ |orderedUStatistic h x -
      ∫ y, h y ∂Measure.pi (fun _ : Fin 2 ↦ μ)|} := by
    rw [Set.mem_ofPred_eq, hint_eq]
    have hne_emb : Nonempty (Fin 2 ↪ Fin 3) := ⟨⟨Fin.castLE (by decide), Fin.castLE_injective _⟩⟩
    have hU : orderedUStatistic h x₀ = 1 := by
      have hconst : ∀ e : Fin 2 ↪ Fin 3, h (x₀ ∘ e) = 1 := fun _ ↦ by
        simp [h, x₀]
      simp only [orderedUStatistic_def, Finset.sum_congr rfl fun e _ ↦ hconst e,
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    rw [hU]
    norm_num
  have hpos_mass : 0 < (Measure.pi fun _ : Fin 3 ↦ μ).real
      {x : Fin 3 → Bool | (1 / 4 : ℝ) ≤ |orderedUStatistic h x -
        ∫ y, h y ∂Measure.pi (fun _ : Fin 2 ↦ μ)|} := by
    have hs_pos : (0 : ℝ) < (Measure.pi fun _ : Fin 3 ↦ μ).real {x₀} := by
      rw [measureReal_def, Measure.pi_singleton]
      simp_rw [hμ_sing, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    exact hs_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hx₀_mem))
  have htail := measureReal_abs_orderedUStatistic_sub_ge_le (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    μ hmeas hbd zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [sub_zero] at htail
  have hbound_pos : 0 < 2 * Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) := by
    positivity
  have hbound_lt : 2 * Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) < 2 := by
    have hexp : Real.exp (-2 * ((3 / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 1 ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨μ, h, inferInstance, hmeas, hbd, hne, hpos_mass, htail, hbound_pos, hbound_lt⟩

/-- Constant-kernel sharpness witness: for $1 \le m \le n$, any constant kernel $y \mapsto c$, and
any strictly positive threshold $\delta > 0$, the deviation probability
$\mu^{\otimes n}\{x : |U_{\mathrm{Fin}\,m}(y \mapsto c; x) - \int c\,d\mu^{\otimes m}| \ge
\delta\}$ vanishes identically. -/
theorem measureReal_abs_orderedUStatistic_const_sub_ge_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | δ ≤ |orderedUStatistic (fun _ : Fin m → α ↦ c) x -
          ∫ _ : Fin m → α, c ∂Measure.pi (fun _ : Fin m ↦ μ)|} = 0 := by
  have hguarded := measureReal_abs_orderedUStatistic_sub_ge_le_guarded hm hmn μ
    (measurable_const : Measurable (fun _ : Fin m → α ↦ c))
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) hδ.le
  simp only [↓reduceIte, hδ.ne'] at hguarded
  exact le_antisymm hguarded measureReal_nonneg

end Witnesses

end ProbabilityTheory
