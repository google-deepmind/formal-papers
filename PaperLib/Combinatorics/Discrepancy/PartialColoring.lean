module

public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Finite Empirical Shannon Entropy and Matoušek–Spencer Partial Coloring

This module develops finite empirical Shannon entropy over uniform finite probability spaces and
proves the Matoušek–Spencer entropy partial-coloring theorem across all positive threshold
scales, together with its large-deviation specialization and `Finset`-supported corollaries.

1. **Finite empirical Shannon entropy (`Discrepancy.uniformEntropy`)**: nonnegativity, Gibbs–Kraft
   cross-entropy inequality (`Discrepancy.uniformEntropy_le_sum_log_of_sum_le`), coordinatewise
   subadditivity on finite products (`Discrepancy.uniformEntropy_pi_le`), and largest-fiber
   collision lower bound (`Discrepancy.exists_card_fiber_ge_mul_exp_neg_uniformEntropy`).
2. **Matoušek–Spencer entropy gauge (`Discrepancy.partialColoringGauge`)**: piecewise definition
   $g(x) = 10 e^{-x^2 / 4}$ for $x \ge 2$, $g(x) = 10 \log(1 + 2/x)$ for $0 < x < 2$, and $0$ for
   $x \le 0$, positivity and decreasing monotonicity on $(0, \infty)$.
3. **Discrepancy buckets and single-bucket Rademacher entropy bound
   (`Discrepancy.discrepancyBucket`, `Discrepancy.uniformEntropy_discrepancyBucket_le`)**: integer
   quantization $\lfloor (\sum_{v \in S} x_v + \Delta)/(2\Delta)\rfloor$, second-moment Rademacher
   orthogonality for $0 < \Delta/\sqrt{|S|} < 2$, hyperbolic-cosine sub-Gaussian moment-generating
   function for $\Delta/\sqrt{|S|} \ge 2$, and geometric Gibbs weighting bounding bucket entropy by
   $\frac{3}{5} g(\Delta / \sqrt{|S|})$.
4. **Hamming ball volume bound and partial-coloring existence
   (`Discrepancy.card_hammingBall_lt_div_ten`,
   `Discrepancy.exists_partial_coloring_of_sum_gauge_le`,
   `Discrepancy.exists_partial_coloring_of_sum_exp_le`,
   `Discrepancy.exists_partial_coloring_on_finset_of_sum_gauge_le`,
   `Discrepancy.exists_partial_coloring_on_finset_of_sum_exp_le`)**: binomial tail estimate
   $|\{b \mid d_{\mathrm{H}}(b, b_0) < n/10\}| < 2^n e^{-3n/25}$, pigeonhole pair extraction within
   a high-collision bucket fiber, half-difference partial sign vector construction on `[Fintype α]`
   and on arbitrary `X : Finset α`, and concrete witnesses on $\mathrm{Bool}$ and
   $\mathrm{Fin}\,10$.

## Main declarations

- `Discrepancy.uniformEntropy`, `Discrepancy.uniformEntropy_nonneg`,
  `Discrepancy.uniformEntropy_le_sum_log_of_sum_le`, `Discrepancy.uniformEntropy_pi_le`,
  `Discrepancy.exists_card_fiber_ge_mul_exp_neg_uniformEntropy`: empirical Shannon entropy of a map
  from a finite domain, Gibbs–Kraft inequality, product subadditivity, and collision lower bound.
- `Discrepancy.partialColoringGauge`, `Discrepancy.partialColoringGauge_antitoneOn`:
  Matoušek–Spencer entropy gauge and decreasing monotonicity on $(0, \infty)$.
- `Discrepancy.discrepancyBucket`, `Discrepancy.uniformEntropy_discrepancyBucket_le`: integer
  discrepancy bucket and uniform Rademacher bucket-entropy bound.
- `Discrepancy.card_hammingBall_lt_div_ten`,
  `Discrepancy.exists_partial_coloring_of_sum_gauge_le`,
  `Discrepancy.exists_partial_coloring_of_sum_exp_le`,
  `Discrepancy.exists_partial_coloring_on_finset_of_sum_gauge_le`,
  `Discrepancy.exists_partial_coloring_on_finset_of_sum_exp_le`: Matoušek–Spencer partial
  coloring theorems over `[Fintype α]` and arbitrary finite subsets `X : Finset α`.

## References

* Jacob Fox, Max Wenqiang Xu, Yunkun Zhou, *Discrepancy in modular arithmetic progressions*,
  arXiv:2104.03929 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Finite Empirical Shannon Entropy, Gibbs–Kraft, Subadditivity, and Collisions -/

section UniformEntropy

variable {Ω α β γ : Type*}

/-- Empirical Shannon entropy (in nats) of a function $f : \Omega \to \beta$ under the uniform
distribution on a finite type $\Omega$, equal to $0$ when $\Omega$ is empty and
$\sum_{y \in f(\Omega)} p_y \log(1 / p_y)$ with $p_y = |f^{-1}(y)| / |\Omega|$ otherwise. -/
noncomputable def uniformEntropy [Fintype Ω] (f : Ω → β) : ℝ :=
  have := Classical.decEq β
  have := Classical.propDecidable (IsEmpty Ω)
  if IsEmpty Ω then 0
  else
    let N : ℝ := Fintype.card Ω
    ∑ y ∈ Finset.univ.image f,
      (((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) / N) *
        Real.log (N / ((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ))

/-- Explicit definitional formula for `Discrepancy.uniformEntropy` under `[DecidableEq β]`. -/
lemma uniformEntropy_def [Fintype Ω] [DecidableEq β] (f : Ω → β) [Decidable (IsEmpty Ω)] :
    uniformEntropy f =
      if IsEmpty Ω then 0
      else
        let N : ℝ := Fintype.card Ω
        ∑ y ∈ Finset.univ.image f,
          (((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) / N) *
            Real.log (N / ((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ)) := by
  dsimp [uniformEntropy]
  split_ifs
  · rfl
  · refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
    have hcard : (@Finset.filter Ω (fun ω ↦ f ω = y) (Classical.decPred _) Finset.univ).card =
        (Finset.univ.filter fun ω ↦ f ω = y).card := by congr 1; ext ω; simp
    rw [hcard]

/-- On an empty domain $\Omega$, `uniformEntropy f = 0`. -/
@[simp] lemma uniformEntropy_of_isEmpty [Fintype Ω] [IsEmpty Ω] (f : Ω → β) :
    uniformEntropy f = 0 := by
  classical
  rw [uniformEntropy_def]
  simp [‹IsEmpty Ω›]

private lemma fiber_card_pos [Fintype Ω] [DecidableEq β] (f : Ω → β) (ω : Ω) :
    (0 : ℝ) < ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ) :=
  Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩⟩)

/-- On a nonempty finite domain $\Omega$, `uniformEntropy f` equals the average fiber code-length
$\frac{1}{|\Omega|} \sum_{\omega \in \Omega} \log\bigl(|\Omega| / |f^{-1}(f(\omega))|\bigr)$. -/
lemma uniformEntropy_eq_sum_univ [Fintype Ω] [Nonempty Ω] [DecidableEq β] (f : Ω → β) :
    uniformEntropy f =
      (∑ ω : Ω, Real.log ((Fintype.card Ω : ℝ) /
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ))) / (Fintype.card Ω : ℝ) := by
  classical
  have hne : ¬ IsEmpty Ω := not_isEmpty_of_nonempty Ω
  rw [uniformEntropy_def]
  simp only [hne, ↓reduceIte]
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), f ω ∈ Finset.univ.image f :=
    fun ω _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ ω)
  have hpart : ∑ ω : Ω, Real.log ((Fintype.card Ω : ℝ) /
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) =
      ∑ y ∈ Finset.univ.image f,
        ((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) *
          Real.log
            ((Fintype.card Ω : ℝ) / ((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = y),
          Real.log ((Fintype.card Ω : ℝ) /
            ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) =
        ∑ _ω ∈ Finset.univ.filter (fun ω ↦ f ω = y),
          Real.log ((Fintype.card Ω : ℝ) /
            ((Finset.univ.filter fun ω' ↦ f ω' = y).card : ℝ)) :=
      Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Empirical Shannon entropy is always nonnegative. -/
lemma uniformEntropy_nonneg [Fintype Ω] (f : Ω → β) : 0 ≤ uniformEntropy f := by
  classical
  by_cases hΩ : IsEmpty Ω
  · exact (uniformEntropy_of_isEmpty f).ge
  · rw [not_isEmpty_iff] at hΩ
    rw [uniformEntropy_eq_sum_univ]
    refine div_nonneg (Finset.sum_nonneg fun ω _ ↦ Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have hle :
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    exact (one_le_div (fiber_card_pos f ω)).mpr hle

/-- Empirical Shannon entropy of a constant map vanishes. -/
@[simp] lemma uniformEntropy_const [Fintype Ω] (c : β) :
    uniformEntropy (fun _ : Ω ↦ c) = 0 := by
  classical
  by_cases hΩ : IsEmpty Ω
  · exact uniformEntropy_of_isEmpty _
  · rw [not_isEmpty_iff] at hΩ
    rw [uniformEntropy_eq_sum_univ]; simp

/-- **Gibbs–Kraft inequality for `uniformEntropy`**: on a nonempty finite domain $\Omega$, if
$S \subseteq \beta$ is a finite superset of the range of $f$, $w : \beta \to \mathbb{R}$ satisfies
$0 < w(y)$ on $S$, and $\sum_{y \in S} w(y) \le W$, then
$H(f) \le \frac{1}{|\Omega|} \sum_{\omega \in \Omega} \log(1 / w(f(\omega))) + \log W$. -/
lemma uniformEntropy_le_avg_log_of_sum_le [Fintype Ω] [Nonempty Ω] {S : Finset β} (f : Ω → β)
    (hfS : ∀ ω : Ω, f ω ∈ S) {w : β → ℝ} (hw : ∀ y ∈ S, 0 < w y) {W : ℝ}
    (hW : ∑ y ∈ S, w y ≤ W) :
    uniformEntropy f ≤
      (∑ ω : Ω, Real.log (1 / w (f ω))) / (Fintype.card Ω : ℝ) + Real.log W := by
  classical
  have hW_pos : 0 < W := by
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact (hw (f ω₀) (hfS ω₀)).trans_le
      ((Finset.single_le_sum (fun y hy ↦ (hw y hy).le) (hfS ω₀)).trans hW)
  have hN_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniformEntropy_eq_sum_univ]
  have hdiff :
      (∑ ω : Ω, Real.log ((Fintype.card Ω : ℝ) /
          ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ))) / (Fintype.card Ω : ℝ) -
        ((∑ ω : Ω, Real.log (1 / w (f ω))) / (Fintype.card Ω : ℝ) + Real.log W) =
      (∑ ω : Ω, Real.log (((Fintype.card Ω : ℝ) * w (f ω)) /
          (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)))) /
        (Fintype.card Ω : ℝ) := by
    have hlogW : Real.log W = (∑ _ω : Ω, Real.log W) / (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN_pos.ne']
    rw [hlogW, ← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hc_pos := fiber_card_pos f ω
    have hw_pos : 0 < w (f ω) := hw (f ω) (hfS ω)
    rw [one_div, Real.log_inv, Real.log_div hN_pos.ne' hc_pos.ne',
      Real.log_div (mul_pos hN_pos hw_pos).ne' (mul_pos hW_pos hc_pos).ne',
      Real.log_mul hN_pos.ne' hw_pos.ne', Real.log_mul hW_pos.ne' hc_pos.ne']
    ring
  suffices hle0 : (∑ ω : Ω, Real.log (((Fintype.card Ω : ℝ) * w (f ω)) /
      (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)))) ≤ 0 by
    linarith [div_nonpos_of_nonpos_of_nonneg hle0 hN_pos.le]
  calc
    (∑ ω : Ω, Real.log (((Fintype.card Ω : ℝ) * w (f ω)) /
        (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ))))
      ≤ ∑ ω : Ω, (((Fintype.card Ω : ℝ) * w (f ω)) /
          (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) - 1) :=
        Finset.sum_le_sum fun ω _ ↦ Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hN_pos (hw (f ω) (hfS ω))) (mul_pos hW_pos (fiber_card_pos f ω)))
    _ = (∑ ω : Ω, ((Fintype.card Ω : ℝ) * w (f ω)) /
          (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ))) - Fintype.card Ω := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ 0 := by
        have hfib : (∑ ω : Ω, ((Fintype.card Ω : ℝ) * w (f ω)) /
              (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ))) =
            ((Fintype.card Ω : ℝ) / W) * ∑ y ∈ Finset.univ.image f, w y := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f)
            (fun ω _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ ω)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hy
          have hc_pos := fiber_card_pos f ω₀
          have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = f ω₀),
                ((Fintype.card Ω : ℝ) * w (f ω)) /
                  (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) =
              ∑ _ω ∈ Finset.univ.filter (fun ω ↦ f ω = f ω₀),
                ((Fintype.card Ω : ℝ) * w (f ω₀)) /
                  (W * ((Finset.univ.filter fun ω' ↦ f ω' = f ω₀).card : ℝ)) :=
            Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          field_simp [hW_pos.ne', hc_pos.ne']
        have himg_sub : Finset.univ.image f ⊆ S := fun y hy ↦ by
          obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hy; exact hfS ω
        have hsum_le : ∑ y ∈ Finset.univ.image f, w y ≤ W :=
          (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun y hy _ ↦ (hw y hy).le).trans hW
        have hprod_le : ((Fintype.card Ω : ℝ) / W) * ∑ y ∈ Finset.univ.image f, w y ≤
            Fintype.card Ω :=
          (mul_le_mul_of_nonneg_left hsum_le (div_nonneg hN_pos.le hW_pos.le)).trans_eq
            (div_mul_cancel₀ _ hW_pos.ne')
        linarith

/-- Image-sum form of the Gibbs–Kraft inequality for `uniformEntropy`. -/
lemma uniformEntropy_le_sum_log_of_sum_le [Fintype Ω] [Nonempty Ω] [DecidableEq β]
    (f : Ω → β) {w : β → ℝ} (hw : ∀ y ∈ Finset.univ.image f, 0 < w y) {W : ℝ}
    (hW : ∑ y ∈ Finset.univ.image f, w y ≤ W) :
    uniformEntropy f ≤
      (∑ y ∈ Finset.univ.image f,
        (((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) / (Fintype.card Ω : ℝ)) *
          Real.log (1 / w y)) + Real.log W := by
  have h1 := uniformEntropy_le_avg_log_of_sum_le f
    (fun ω ↦ Finset.mem_image_of_mem f (Finset.mem_univ ω)) hw hW
  have hrew : (∑ ω : Ω, Real.log (1 / w (f ω))) / (Fintype.card Ω : ℝ) =
      ∑ y ∈ Finset.univ.image f,
        (((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) / (Fintype.card Ω : ℝ)) *
          Real.log (1 / w y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (fun ω _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ ω)), Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = y), Real.log (1 / w (f ω)) =
        ∑ _ω ∈ Finset.univ.filter (fun ω ↦ f ω = y), Real.log (1 / w y) :=
      Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Reindexing the codomain along an equivalence preserves `uniformEntropy`. -/
lemma uniformEntropy_comp_equiv [Fintype Ω] (e : β ≃ γ) (f : Ω → β) :
    uniformEntropy (e ∘ f) = uniformEntropy f := by
  classical
  by_cases hΩ : IsEmpty Ω
  · simp [uniformEntropy_of_isEmpty]
  · rw [not_isEmpty_iff] at hΩ
    simp only [uniformEntropy_eq_sum_univ, Function.comp_apply, e.injective.eq_iff]

/-- Binary subadditivity of `uniformEntropy`: $H(f, g) \le H(f) + H(g)$. -/
lemma uniformEntropy_pair_le [Fintype Ω] (f : Ω → α) (g : Ω → β) :
    uniformEntropy (fun ω ↦ (f ω, g ω)) ≤ uniformEntropy f + uniformEntropy g := by
  classical
  by_cases hΩ : IsEmpty Ω
  · simp [uniformEntropy_of_isEmpty]
  · rw [not_isEmpty_iff] at hΩ
    have hN_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    let S : Finset (α × β) := (Finset.univ.image f) ×ˢ (Finset.univ.image g)
    let w : α × β → ℝ := fun p ↦
      (((Finset.univ.filter fun ω ↦ f ω = p.1).card : ℝ) / (Fintype.card Ω : ℝ)) *
        (((Finset.univ.filter fun ω ↦ g ω = p.2).card : ℝ) / (Fintype.card Ω : ℝ))
    have hfS : ∀ ω : Ω, (f ω, g ω) ∈ S := fun ω ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ ω),
        Finset.mem_image_of_mem g (Finset.mem_univ ω)⟩
    have hw_pos : ∀ p ∈ S, 0 < w p := by
      rintro ⟨a, b⟩ hp
      have hp' := Finset.mem_product.mp hp
      obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp hp'.1
      obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.mp hp'.2
      exact mul_pos
        (div_pos (fiber_card_pos f ω₁) hN_pos) (div_pos (fiber_card_pos g ω₂) hN_pos)
    have hsum_f : ∑ a ∈ Finset.univ.image f,
        ((Finset.univ.filter fun ω ↦ f ω = a).card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hcard : (∑ a ∈ Finset.univ.image f,
          ((Finset.univ.filter fun ω ↦ f ω = a).card : ℝ)) = Fintype.card Ω := by
        exact_mod_cast (Finset.card_eq_sum_card_image f Finset.univ).symm.trans Finset.card_univ
      rw [hcard, div_self hN_pos.ne']
    have hsum_g : ∑ b ∈ Finset.univ.image g,
        ((Finset.univ.filter fun ω ↦ g ω = b).card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hcard : (∑ b ∈ Finset.univ.image g,
          ((Finset.univ.filter fun ω ↦ g ω = b).card : ℝ)) = Fintype.card Ω := by
        exact_mod_cast (Finset.card_eq_sum_card_image g Finset.univ).symm.trans Finset.card_univ
      rw [hcard, div_self hN_pos.ne']
    have hW : ∑ p ∈ S, w p ≤ 1 := by
      have heq : ∑ p ∈ S, w p =
          (∑ a ∈ Finset.univ.image f,
            ((Finset.univ.filter fun ω ↦ f ω = a).card : ℝ) / (Fintype.card Ω : ℝ)) *
          (∑ b ∈ Finset.univ.image g,
            ((Finset.univ.filter fun ω ↦ g ω = b).card : ℝ) / (Fintype.card Ω : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact (Finset.mul_sum (Finset.univ.image g)
          (fun b ↦
            ((Finset.univ.filter fun ω ↦ g ω = b).card : ℝ) / (Fintype.card Ω : ℝ))
          (((Finset.univ.filter fun ω ↦ f ω = a).card : ℝ) / (Fintype.card Ω : ℝ))).symm
      rw [heq, hsum_f, hsum_g, mul_one]
    have hgk := uniformEntropy_le_avg_log_of_sum_le (fun ω ↦ (f ω, g ω)) hfS hw_pos hW
    rw [Real.log_one, add_zero] at hgk
    refine hgk.trans_eq ?_
    rw [uniformEntropy_eq_sum_univ f, uniformEntropy_eq_sum_univ g, ← add_div,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hc1 := fiber_card_pos f ω
    have hc2 := fiber_card_pos g ω
    dsimp only [w]
    rw [one_div, mul_inv, inv_div, inv_div,
      Real.log_mul (div_pos hN_pos hc1).ne' (div_pos hN_pos hc2).ne']

/-- Finite-product subadditivity of `uniformEntropy` over a `Finset` of coordinates. -/
theorem uniformEntropy_pi_finset_le {ι : Type*} {β : ι → Type*} [Fintype Ω] (s : Finset ι)
    (F : ∀ i, Ω → β i) :
    uniformEntropy (fun (ω : Ω) (i : s) ↦ F i.val ω) ≤ ∑ i ∈ s, uniformEntropy (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hconst : (fun (ω : Ω) (i : (∅ : Finset ι)) ↦ F i.val ω) =
        fun _ : Ω ↦
          (fun i : (∅ : Finset ι) ↦ False.elim (Finset.notMem_empty i.val i.property)) := by
      ext ω ⟨i, hi⟩; exact False.elim (Finset.notMem_empty i hi)
    simp [hconst]
  | @insert a s ha ih =>
    let e : (∀ i : ↥(insert a s), β i.val) ≃ β a × (∀ i : s, β i.val) :=
      { toFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ g ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun p i ↦
          if hia : i.val = a then Eq.recOn hia.symm p.1
          else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hia⟩
        left_inv := fun g ↦ by
          ext ⟨i, hi⟩; dsimp only
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := fun ⟨x, g⟩ ↦ by
          refine Prod.ext (by simp) ?_
          ext ⟨i, hi⟩
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [hne] }
    have heq : uniformEntropy (fun (ω : Ω) (i : ↥(insert a s)) ↦ F i.val ω) =
        uniformEntropy (fun ω : Ω ↦ (F a ω, fun i : s ↦ F i.val ω)) :=
      (uniformEntropy_comp_equiv e (fun (ω : Ω) (i : ↥(insert a s)) ↦ F i.val ω)).symm
    rw [heq, Finset.sum_insert ha]
    linarith [uniformEntropy_pair_le (F a) (fun ω (i : s) ↦ F i.val ω)]

/-- Subadditivity of `uniformEntropy` across a finite index type `[Fintype ι]`:
$H(\omega \mapsto (F_i(\omega))_{i \in \iota}) \le \sum_{i \in \iota} H(F_i)$. -/
theorem uniformEntropy_pi_le {ι : Type*} [Fintype ι] {β : ι → Type*} [Fintype Ω]
    (F : ∀ i, Ω → β i) :
    uniformEntropy (fun ω i ↦ F i ω) ≤ ∑ i : ι, uniformEntropy (F i) := by
  let e : (∀ i : ι, β i) ≃ (∀ i : (Finset.univ : Finset ι), β i.val) :=
    { toFun := fun g i ↦ g i.val
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← uniformEntropy_comp_equiv e]
  exact uniformEntropy_pi_finset_le Finset.univ F

/-- **Largest-fiber collision lower bound**: on any nonempty finite domain $\Omega$, there exists a
value $y \in \beta$ whose fiber under $f : \Omega \to \beta$ has cardinality at least
$|\Omega| e^{-H(f)}$. -/
theorem exists_card_fiber_ge_mul_exp_neg_uniformEntropy [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (f : Ω → β) :
    ∃ y : β, (Fintype.card Ω : ℝ) * Real.exp (-uniformEntropy f) ≤
      ((Finset.univ.filter fun ω ↦ f ω = y).card : ℝ) := by
  by_contra! hlt
  have hN_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_gt : ∀ ω : Ω, uniformEntropy f <
      Real.log ((Fintype.card Ω : ℝ) /
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) := by
    intro ω
    have hc_pos := fiber_card_pos f ω
    have hω := hlt (f ω)
    have hdiv_lt :
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ) / (Fintype.card Ω : ℝ) <
          Real.exp (-uniformEntropy f) :=
      (div_lt_iff₀ hN_pos).mpr (by linarith)
    have hlog := Real.log_lt_log (div_pos hc_pos hN_pos) hdiv_lt
    rw [Real.log_exp, Real.log_div hc_pos.ne' hN_pos.ne'] at hlog
    rw [Real.log_div hN_pos.ne' hc_pos.ne']
    linarith
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hsum_gt : (Fintype.card Ω : ℝ) * uniformEntropy f <
      ∑ ω : Ω, Real.log ((Fintype.card Ω : ℝ) /
        ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) := by
    have hconst : (Fintype.card Ω : ℝ) * uniformEntropy f = ∑ _ω : Ω, uniformEntropy f := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_lt_sum
      (fun ω _ ↦ (hlog_gt ω).le) ⟨ω₀, Finset.mem_univ ω₀, hlog_gt ω₀⟩
  have hsum_eq : ∑ ω : Ω, Real.log ((Fintype.card Ω : ℝ) /
      ((Finset.univ.filter fun ω' ↦ f ω' = f ω).card : ℝ)) =
      (Fintype.card Ω : ℝ) * uniformEntropy f := by
    rw [uniformEntropy_eq_sum_univ f, mul_div_cancel₀ _ hN_pos.ne']
  linarith

/-- Non-vacuity computation witness: the identity map on `Bool` has empirical Shannon entropy
$\log 2$. -/
lemma uniformEntropy_id_bool_eq_log_two :
    uniformEntropy (id : Bool → Bool) = Real.log 2 := by
  rw [uniformEntropy_eq_sum_univ]
  have htrue : (Finset.univ.filter fun b : Bool ↦ b = true).card = 1 := by decide
  have hfalse : (Finset.univ.filter fun b : Bool ↦ b = false).card = 1 := by decide
  have hcard : Fintype.card Bool = 2 := by decide
  rw [Fintype.sum_bool]
  simp only [id_eq, htrue, hfalse, hcard, Nat.cast_ofNat, Nat.cast_one, div_one]
  ring

end UniformEntropy

/-! ### Section 2: Matoušek–Spencer Entropy Gauge -/

section Gauge

/-- Matoušek–Spencer partial-coloring entropy gauge:
$g(x) = 10 e^{-x^2 / 4}$ for $x \ge 2$,
$g(x) = 10 \log(1 + 2 / x)$ for $0 < x < 2$, and $0$ for $x \le 0$. -/
noncomputable def partialColoringGauge (x : ℝ) : ℝ :=
  if 2 ≤ x then 10 * Real.exp (-x ^ 2 / 4)
  else if 0 < x then 10 * Real.log (1 + 2 / x)
  else 0

/-- Explicit definitional formula for `Discrepancy.partialColoringGauge`. -/
lemma partialColoringGauge_def (x : ℝ) :
    partialColoringGauge x =
      if 2 ≤ x then 10 * Real.exp (-x ^ 2 / 4)
      else if 0 < x then 10 * Real.log (1 + 2 / x)
      else 0 := rfl

/-- Evaluation of `partialColoringGauge` in the large-deviation regime $2 \le x$. -/
lemma partialColoringGauge_of_two_le {x : ℝ} (h : 2 ≤ x) :
    partialColoringGauge x = 10 * Real.exp (-x ^ 2 / 4) := by
  rw [partialColoringGauge_def]
  simp [h]

/-- Evaluation of `partialColoringGauge` in the small-deviation regime $0 < x < 2$. -/
lemma partialColoringGauge_of_pos_of_lt_two {x : ℝ} (h0 : 0 < x) (h2 : x < 2) :
    partialColoringGauge x = 10 * Real.log (1 + 2 / x) := by
  have hnot2 : ¬ 2 ≤ x := not_le.mpr h2
  rw [partialColoringGauge_def]
  simp [hnot2, h0]

/-- Evaluation of `partialColoringGauge` for $x \le 0$. -/
lemma partialColoringGauge_of_nonpos {x : ℝ} (h : x ≤ 0) :
    partialColoringGauge x = 0 := by
  have hnot2 : ¬ 2 ≤ x := by linarith
  have hnot0 : ¬ 0 < x := not_lt.mpr h
  rw [partialColoringGauge_def]
  simp [hnot2, hnot0]

/-- Evaluating `partialColoringGauge` at $0$ gives $0$. -/
@[simp] lemma partialColoringGauge_zero : partialColoringGauge 0 = 0 :=
  partialColoringGauge_of_nonpos le_rfl

/-- Unconditional nonnegativity of `partialColoringGauge`. -/
lemma partialColoringGauge_nonneg (x : ℝ) : 0 ≤ partialColoringGauge x := by
  rw [partialColoringGauge_def]
  split_ifs with h2 h0
  · positivity
  · refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    linarith [div_pos zero_lt_two h0]
  · exact le_rfl

/-- Strict positivity of `partialColoringGauge` for $0 < x$. -/
lemma partialColoringGauge_pos {x : ℝ} (hx : 0 < x) : 0 < partialColoringGauge x := by
  by_cases h2 : 2 ≤ x
  · rw [partialColoringGauge_of_two_le h2]; positivity
  · rw [partialColoringGauge_of_pos_of_lt_two hx (lt_of_not_ge h2)]
    refine mul_pos (by norm_num) (Real.log_pos ?_)
    linarith [div_pos zero_lt_two hx]

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog : Real.log (Real.exp 1) < Real.log (2 ^ 2) :=
    Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4])
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Monotone decreasing (`AntitoneOn`) property of `partialColoringGauge` on $(0, \infty)$. -/
lemma partialColoringGauge_antitoneOn : AntitoneOn partialColoringGauge (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  by_cases hx2 : 2 ≤ x
  · rw [partialColoringGauge_of_two_le hx2, partialColoringGauge_of_two_le (hx2.trans hxy)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith [sq_le_sq' (by linarith) hxy]
  · have hxlt : x < 2 := lt_of_not_ge hx2
    by_cases hy2 : 2 ≤ y
    · rw [partialColoringGauge_of_pos_of_lt_two hx hxlt, partialColoringGauge_of_two_le hy2]
      have hexp_le : Real.exp (-y ^ 2 / 4) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hlog_ge : Real.log 2 ≤ Real.log (1 + 2 / x) :=
        Real.log_le_log zero_lt_two (by linarith [(one_lt_div hx).mpr hxlt])
      have he_inv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
      linarith [log_two_gt_half]
    · rw [partialColoringGauge_of_pos_of_lt_two hx hxlt,
        partialColoringGauge_of_pos_of_lt_two hy (lt_of_not_ge hy2)]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
      linarith [div_le_div_of_nonneg_left zero_le_two hx hxy]

end Gauge

/-! ### Section 3: Discrepancy Buckets and Single-Bucket Rademacher Entropy Bound -/

section DiscrepancyBucket

variable {α : Type*}

/-- Integer discrepancy bucket $\lfloor (\sum_{v \in S} x_v + \Delta) / (2\Delta) \rfloor$ of a
vector $x : \alpha \to \mathbb{R}$ on a finite subset $S \subseteq \alpha$ at threshold $\Delta$. -/
noncomputable def discrepancyBucket (S : Finset α) (Δ : ℝ) (x : α → ℝ) : ℤ :=
  ⌊(∑ v ∈ S, x v + Δ) / (2 * Δ)⌋

/-- Explicit function-level formula for `Discrepancy.discrepancyBucket`. -/
lemma discrepancyBucket_def (S : Finset α) (Δ : ℝ) :
    discrepancyBucket S Δ = fun x ↦ ⌊(∑ v ∈ S, x v + Δ) / (2 * Δ)⌋ := rfl

/-- Pointwise evaluation of `Discrepancy.discrepancyBucket`. -/
@[simp, grind =] lemma discrepancyBucket_apply (S : Finset α) (Δ : ℝ) (x : α → ℝ) :
    discrepancyBucket S Δ x = ⌊(∑ v ∈ S, x v + Δ) / (2 * Δ)⌋ := rfl

/-- When $0 < \Delta$ and two vectors $x, y : \alpha \to \mathbb{R}$ fall into the same
`discrepancyBucket S Δ`, their half-difference $\frac{1}{2}(x - y)$ has sum on $S$ bounded in
absolute value by $\Delta$. -/
lemma abs_half_sub_le_of_discrepancyBucket_eq {S : Finset α} {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : α → ℝ} (heq : discrepancyBucket S Δ x = discrepancyBucket S Δ y) :
    |∑ v ∈ S, (x v - y v) / 2| ≤ Δ := by
  have h2Δ : 0 < 2 * Δ := by positivity
  have hkx_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((∑ v ∈ S, x v + Δ) / (2 * Δ)))
  have hkx_hi := (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one ((∑ v ∈ S, x v + Δ) / (2 * Δ)))
  have hky_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((∑ v ∈ S, y v + Δ) / (2 * Δ)))
  have hky_hi := (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one ((∑ v ∈ S, y v + Δ) / (2 * Δ)))
  have heq_r :
      (⌊(∑ v ∈ S, x v + Δ) / (2 * Δ)⌋ : ℝ) =
        (⌊(∑ v ∈ S, y v + Δ) / (2 * Δ)⌋ : ℝ) :=
    congrArg Int.cast heq
  have hsum_eq : ∑ v ∈ S, (x v - y v) / 2 = ((∑ v ∈ S, x v) - ∑ v ∈ S, y v) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hsum_eq, abs_le]; constructor <;> nlinarith

/-- For any $0 < \Delta$ and $x : \alpha \to \mathbb{R}$ with $k = \mathrm{discrepancyBucket}\,S\,
\Delta\,x \ne 0$, the sum $Z = \sum_{v \in S} x_v$ satisfies $(2|k| - 1)\Delta \le |Z|$. -/
lemma mul_le_abs_sum_of_discrepancyBucket_ne_zero {S : Finset α} {Δ : ℝ} (hΔ : 0 < Δ)
    {x : α → ℝ} (hne : discrepancyBucket S Δ x ≠ 0) :
    (2 * (discrepancyBucket S Δ x).natAbs - 1 : ℝ) * Δ ≤ |∑ v ∈ S, x v| := by
  have h2Δ : 0 < 2 * Δ := by positivity
  set k := discrepancyBucket S Δ x
  by_cases hkpos : 1 ≤ k
  · have hk_lo : (k : ℝ) * (2 * Δ) ≤ ∑ v ∈ S, x v + Δ :=
      (le_div_iff₀ h2Δ).mp (Int.floor_le _)
    have hnat : (k.natAbs : ℝ) = (k : ℝ) :=
      (Int.cast_natCast _).symm.trans (congrArg Int.cast (Int.natAbs_of_nonneg (by omega)))
    have hZ_nonneg : 0 ≤ ∑ v ∈ S, x v := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      nlinarith
    rw [abs_of_nonneg hZ_nonneg, hnat]; nlinarith
  · have hkneg : k ≤ -1 := by omega
    have hk_hi : ∑ v ∈ S, x v + Δ < ((k : ℝ) + 1) * (2 * Δ) :=
      (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one _)
    have hnat : (k.natAbs : ℝ) = -(k : ℝ) :=
      (Int.cast_natCast _).symm.trans
        ((congrArg Int.cast (Int.ofNat_natAbs_of_nonpos (by omega))).trans (Int.cast_neg k))
    have hZ_neg : ∑ v ∈ S, x v < 0 := by
      have hkm1 : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
      nlinarith
    rw [abs_of_neg hZ_neg, hnat]; nlinarith

/-- Unconditional bucket magnitude bound: for $0 < \Delta$, $|k| \le |\sum_{v \in S} x_v| / \Delta$
for $k = \mathrm{discrepancyBucket}\,S\,\Delta\,x$. -/
lemma natAbs_discrepancyBucket_le_abs_div {S : Finset α} {Δ : ℝ} (hΔ : 0 < Δ)
    (x : α → ℝ) :
    ((discrepancyBucket S Δ x).natAbs : ℝ) ≤ |∑ v ∈ S, x v| / Δ := by
  by_cases h0 : discrepancyBucket S Δ x = 0
  · rw [h0]; simp only [Int.natAbs_zero, Nat.cast_zero]; exact div_nonneg (abs_nonneg _) hΔ.le
  · rw [le_div_iff₀ hΔ]
    have h1r : (1 : ℝ) ≤ ((discrepancyBucket S Δ x).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr h0
    nlinarith [mul_le_abs_sum_of_discrepancyBucket_ne_zero hΔ h0]

/-- Rademacher second-moment orthogonality on `α → Bool`:
$\sum_{b \in \{0, 1\}^\alpha} (\sum_{v \in S} \sigma(b)_v)^2 = 2^{|\alpha|} |S|$. -/
lemma sum_sq_sum_signVecOfBool [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ b : α → Bool, (∑ v ∈ S, signVecOfBool b v) ^ 2) =
      (2 : ℝ) ^ Fintype.card α * (S.card : ℝ) := by
  have hdiag : ∀ u v : α,
      (∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v) =
        if u = v then (2 : ℝ) ^ Fintype.card α else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hsq : ∀ b : α → Bool, signVecOfBool b u * signVecOfBool b u = 1 := fun b ↦ by
        linarith [(isSignVector_signVecOfBool b).sq_eq_one u]
      rw [Finset.sum_congr rfl fun b _ ↦ hsq b]; simp
    · let flip : (α → Bool) ≃ (α → Bool) :=
        { toFun := fun b x ↦ if x = u then !b x else b x
          invFun := fun b x ↦ if x = u then !b x else b x
          left_inv := fun b ↦ by ext x; by_cases hx : x = u <;> simp [hx]
          right_inv := fun b ↦ by ext x; by_cases hx : x = u <;> simp [hx] }
      have hneg : (∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v) =
          -(∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hu : signVecOfBool (flip b) u = -signVecOfBool b u := by
          have hflip_u : flip b u = !b u := by simp [flip]
          rw [signVecOfBool_apply, signVecOfBool_apply, hflip_u]
          cases b u <;> norm_num
        have hv : signVecOfBool (flip b) v = signVecOfBool b v := by
          have hvu : v ≠ u := Ne.symm huv
          simp [flip, hvu]
        rw [hu, hv, neg_mul]
      simp only [huv, ↓reduceIte]
      linarith
  calc
    (∑ b : α → Bool, (∑ v ∈ S, signVecOfBool b v) ^ 2)
      = ∑ b : α → Bool, ∑ u ∈ S, ∑ v ∈ S, signVecOfBool b u * signVecOfBool b v := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u ∈ S, ∑ v ∈ S, (if u = v then (2 : ℝ) ^ Fintype.card α else 0) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hdiag u v
    _ = (2 : ℝ) ^ Fintype.card α * (S.card : ℝ) := by
          have hinner : ∀ u ∈ S,
              (∑ v ∈ S, if u = v then (2 : ℝ) ^ Fintype.card α else 0) =
                (2 : ℝ) ^ Fintype.card α := fun u hu ↦ by simp [hu]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- First-moment bound on signed hypercube sums via Cauchy–Schwarz:
$\sum_{b \in \{0, 1\}^\alpha} |\sum_{v \in S} \sigma(b)_v| \le 2^{|\alpha|} \sqrt{|S|}$. -/
lemma sum_abs_sum_signVecOfBool_le [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ b : α → Bool, |∑ v ∈ S, signVecOfBool b v|) ≤
      (2 : ℝ) ^ Fintype.card α * √(S.card : ℝ) := by
  have hsq_le := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (α → Bool)))
    (f := fun b ↦ |∑ v ∈ S, signVecOfBool b v|)
  have hcard :
      ((Finset.univ : Finset (α → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
  have hsum_sq : (∑ b : α → Bool, |∑ v ∈ S, signVecOfBool b v| ^ 2) =
      (2 : ℝ) ^ Fintype.card α * (S.card : ℝ) := by
    simpa only [sq_abs] using sum_sq_sum_signVecOfBool S
  rw [hcard, hsum_sq] at hsq_le
  have hrhs : (2 : ℝ) ^ Fintype.card α * ((2 : ℝ) ^ Fintype.card α * (S.card : ℝ)) =
      ((2 : ℝ) ^ Fintype.card α * √(S.card : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq]; ring
  rw [hrhs] at hsq_le
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq_le)

/-- Hyperbolic-cosine Rademacher moment-generating function identity on `α → Bool`:
$\sum_{b \in \{0, 1\}^\alpha} \exp(t \sum_{v \in S} \sigma(b)_v) = 2^{|\alpha|} (\cosh t)^{|S|}$.
-/
lemma sum_exp_mul_sum_signVecOfBool [Fintype α] [DecidableEq α] (S : Finset α) (t : ℝ) :
    (∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) =
      (2 : ℝ) ^ Fintype.card α * (Real.cosh t) ^ S.card := by
  have hprod_sum : ∀ b : α → Bool,
      Real.exp (t * ∑ v ∈ S, signVecOfBool b v) =
        ∏ v : α, (if v ∈ S then Real.exp (t * (if b v then (1 : ℝ) else -1)) else 1) := by
    intro b
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext v; simp) fun _ _ ↦ rfl
  simp_rw [hprod_sum]
  rw [← Fintype.prod_sum fun (v : α) (bit : Bool) ↦
    if v ∈ S then Real.exp (t * (if bit then (1 : ℝ) else -1)) else 1]
  have hfactor : ∀ v : α,
      (∑ bit : Bool, if v ∈ S then Real.exp (t * (if bit then (1 : ℝ) else -1)) else 1) =
        if v ∈ S then 2 * Real.cosh t else 2 := fun v ↦ by
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ S
    · simp [hv, Real.cosh_eq]; ring
    · simp [hv]; norm_num
  simp_rw [hfactor]
  have hsplit : (∏ v : α, if v ∈ S then 2 * Real.cosh t else (2 : ℝ)) =
      (∏ _v : α, (2 : ℝ)) * ∏ v : α, (if v ∈ S then Real.cosh t else 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ by by_cases hv : v ∈ S <;> simp [hv]
  rw [hsplit]
  have h1 : (∏ _v : α, (2 : ℝ)) = (2 : ℝ) ^ Fintype.card α := by simp
  have h2 : (∏ v : α, if v ∈ S then Real.cosh t else (1 : ℝ)) = (Real.cosh t) ^ S.card := by
    rw [← Finset.prod_filter]
    have hfilter : Finset.univ.filter (· ∈ S) = S := by ext v; simp
    rw [hfilter, Finset.prod_const]
  rw [h1, h2]

/-- Sub-Gaussian Rademacher moment-generating function bound on `α → Bool`:
$\sum_{b \in \{0, 1\}^\alpha} \exp(t \sum_{v \in S} \sigma(b)_v) \le
2^{|\alpha|} \exp(|S| t^2 / 2)$. -/
lemma sum_exp_mul_sum_signVecOfBool_le [Fintype α] [DecidableEq α] (S : Finset α) (t : ℝ) :
    (∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp ((S.card : ℝ) * t ^ 2 / 2) := by
  rw [sum_exp_mul_sum_signVecOfBool S t]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (Real.cosh t) ^ S.card
      ≤ (Real.exp (t ^ 2 / 2)) ^ S.card :=
        pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) S.card
    _ = Real.exp ((S.card : ℝ) * t ^ 2 / 2) := by rw [← Real.exp_natCast_mul]; ring_nf

private lemma geometric_gibbs_weight_sum_le {M : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs) ≤ (1 + r) / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs) ≤
      1 + 2 * ∑ m ∈ Finset.Icc 1 M, r ^ m := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ) =
          insert (-(m + 1 : ℕ) : ℤ)
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 :
          (-(m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-m : ℤ) m := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      have hnat1 : ((-(m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      have hnat2 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      have hIcc_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hnat1, hnat2, hIcc_nat, Finset.sum_insert (by simp)]
      linarith
  have hgeom : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ r / (1 - r) := by
    have hrange : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun _ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨i, _, _⟩ ↦ by omega⟩
    rw [hrange, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hfactor :
        (∑ i ∈ Finset.range M, r ^ (i + 1)) = r * ∑ i ∈ Finset.range M, r ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' r i
    have hgeom_sum : ∑ i ∈ Finset.range M, r ^ i = (1 - r ^ M) / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp [hrm1, h1mr.ne']; ring
    rw [hfactor, hgeom_sum, mul_div_assoc']
    have hpow_pos : 0 ≤ r ^ M := pow_nonneg hr0.le M
    exact (div_le_div_iff_of_pos_right h1mr).mpr (by nlinarith)
  calc
    (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs)
      ≤ 1 + 2 * (r / (1 - r)) := by linarith
    _ = (1 + r) / (1 - r) := by field_simp [h1mr.ne']; ring

private lemma uniformEntropy_discrepancyBucket_le_of_two_le [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) {Δ : ℝ} (hΔ : 0 < Δ)
    (hlam2 : 2 ≤ Δ / √(S.card : ℝ)) :
    uniformEntropy (fun b : α → Bool ↦ discrepancyBucket S Δ (signVecOfBool b)) ≤
      (3 / 5) * partialColoringGauge (Δ / √(S.card : ℝ)) := by
  set s : ℝ := (S.card : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr hS.card_pos
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  set lam : ℝ := Δ / √s
  have hlam_pos : 0 < lam := div_pos hΔ hsqrt_pos
  have hΔ_eq : Δ = lam * √s := (div_mul_cancel₀ Δ hsqrt_pos.ne').symm
  let f : (α → Bool) → ℤ := fun b ↦ discrepancyBucket S Δ (signVecOfBool b)
  let M : ℕ := ⌈s / Δ⌉₊
  have hf_mem : ∀ b : α → Bool, f b ∈ Finset.Icc (-M : ℤ) M := by
    intro b
    have habs_Z : |∑ v ∈ S, signVecOfBool b v| ≤ s := by
      calc
        |∑ v ∈ S, signVecOfBool b v|
          ≤ ∑ v ∈ S, |signVecOfBool b v| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _v ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ (isSignVector_signVecOfBool b).abs_eq_one v
        _ = s := by simp [s]
    have hnat_le : ((f b).natAbs : ℝ) ≤ M :=
      (natAbs_discrepancyBucket_le_abs_div hΔ (signVecOfBool b)).trans
        ((div_le_div_of_nonneg_right habs_Z hΔ.le).trans (Nat.le_ceil _))
    have hnat_le_nat : (f b).natAbs ≤ M := Nat.cast_le.mp hnat_le
    rw [Finset.mem_Icc]; omega
  have hN_card : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  rw [partialColoringGauge_of_two_le hlam2]
  let r : ℝ := Real.exp (-lam ^ 2 / 4)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_exp1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp1_lt_half : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
  have hr_lt_half : r < 1 / 2 := hr_le_exp1.trans_lt hexp1_lt_half
  have hr_lt_one : r < 1 := by linarith
  have hgk := uniformEntropy_le_avg_log_of_sum_le f hf_mem
    (w := fun k ↦ r ^ k.natAbs) (fun _ _ ↦ pow_pos hr_pos _)
    (geometric_gibbs_weight_sum_le hr_pos hr_lt_one)
  have hlog_term : ∀ b : α → Bool,
      Real.log (1 / r ^ (f b).natAbs) = ((f b).natAbs : ℝ) * (lam ^ 2 / 4) := fun b ↦ by
    rw [one_div, Real.log_inv, Real.log_pow, Real.log_exp]; ring
  simp_rw [hlog_term, hN_card] at hgk
  let t : ℝ := lam / √s
  have ht_pos : 0 < t := div_pos hlam_pos hsqrt_pos
  have htΔ : t * Δ = lam ^ 2 := by
    rw [hΔ_eq]
    calc (lam / √s) * (lam * √s) = lam ^ 2 * (√s / √s) := by ring
      _ = lam ^ 2 := by rw [div_self hsqrt_pos.ne', mul_one]
  have hst2 : s * t ^ 2 / 2 = lam ^ 2 / 2 := by
    have hsq : t ^ 2 = lam ^ 2 / s := by rw [div_pow, Real.sq_sqrt hs_pos.le]
    rw [hsq]; field_simp [hs_pos.ne']
  have hptwise : ∀ b : α → Bool,
      ((f b).natAbs : ℝ) * (lam ^ 2 / 4) ≤
        (Real.exp (t * ∑ v ∈ S, signVecOfBool b v) +
          Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
          Real.exp (-3 * lam ^ 2 / 4) := by
    intro b
    set m := (f b).natAbs
    by_cases hm0 : m = 0
    · rw [hm0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have hfb_ne : f b ≠ 0 := Int.natAbs_ne_zero.mp hm0
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have htZ_lb : (2 * (m : ℝ) - 1) * lam ^ 2 ≤ t * |∑ v ∈ S, signVecOfBool b v| := by
        calc (2 * (m : ℝ) - 1) * lam ^ 2
            = t * ((2 * (m : ℝ) - 1) * Δ) := by rw [← mul_assoc, mul_comm t, mul_assoc, htΔ]
          _ ≤ t * |∑ v ∈ S, signVecOfBool b v| :=
            mul_le_mul_of_nonneg_left
              (mul_le_abs_sum_of_discrepancyBucket_ne_zero hΔ hfb_ne) ht_pos.le
      have hexp_abs : Real.exp (t * |∑ v ∈ S, signVecOfBool b v|) ≤
          Real.exp (t * ∑ v ∈ S, signVecOfBool b v) +
            Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v) := by
        by_cases hZ0 : 0 ≤ ∑ v ∈ S, signVecOfBool b v
        · rw [abs_of_nonneg hZ0]; linarith [Real.exp_pos ((-t) * ∑ v ∈ S, signVecOfBool b v)]
        · rw [abs_of_neg (lt_of_not_ge hZ0)]
          have heq : t * -(∑ v ∈ S, signVecOfBool b v) =
              (-t) * ∑ v ∈ S, signVecOfBool b v := by ring
          rw [heq]; linarith [Real.exp_pos (t * ∑ v ∈ S, signVecOfBool b v)]
      calc
        (m : ℝ) * (lam ^ 2 / 4)
          ≤ (2 * (m : ℝ) - 7 / 4) * lam ^ 2 + 1 := by nlinarith
        _ ≤ Real.exp ((2 * (m : ℝ) - 7 / 4) * lam ^ 2) := Real.add_one_le_exp _
        _ = Real.exp ((2 * (m : ℝ) - 1) * lam ^ 2) * Real.exp (-3 * lam ^ 2 / 4) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (t * |∑ v ∈ S, signVecOfBool b v|) * Real.exp (-3 * lam ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htZ_lb) (Real.exp_pos _).le
        _ ≤ (Real.exp (t * ∑ v ∈ S, signVecOfBool b v) +
              Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
              Real.exp (-3 * lam ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hexp_abs (Real.exp_pos _).le
  have havg_le :
      (∑ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4)) / (2 : ℝ) ^ Fintype.card α ≤
        2 * r := by
    have hsum_le : (∑ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4)) ≤
        ((∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) +
          ∑ b : α → Bool, Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
          Real.exp (-3 * lam ^ 2 / 4) := by
      calc
        (∑ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4))
          ≤ ∑ b : α → Bool,
              (Real.exp (t * ∑ v ∈ S, signVecOfBool b v) +
                Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
                Real.exp (-3 * lam ^ 2 / 4) := Finset.sum_le_sum fun b _ ↦ hptwise b
        _ = ((∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) +
              ∑ b : α → Bool, Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
              Real.exp (-3 * lam ^ 2 / 4) := by rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have hmgf1 := sum_exp_mul_sum_signVecOfBool_le S t
    have hmgf2 := sum_exp_mul_sum_signVecOfBool_le S (-t)
    rw [neg_sq] at hmgf2; rw [hst2] at hmgf1 hmgf2
    have hcomb : ((∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) +
          ∑ b : α → Bool, Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
          Real.exp (-3 * lam ^ 2 / 4) ≤
        (2 : ℝ) ^ Fintype.card α * (2 * r) := by
      calc
        ((∑ b : α → Bool, Real.exp (t * ∑ v ∈ S, signVecOfBool b v)) +
            ∑ b : α → Bool, Real.exp ((-t) * ∑ v ∈ S, signVecOfBool b v)) *
            Real.exp (-3 * lam ^ 2 / 4)
          ≤ (2 * ((2 : ℝ) ^ Fintype.card α * Real.exp (lam ^ 2 / 2))) *
              Real.exp (-3 * lam ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (2 : ℝ) ^ Fintype.card α *
              (2 * (Real.exp (lam ^ 2 / 2) * Real.exp (-3 * lam ^ 2 / 4))) := by ring
        _ = (2 : ℝ) ^ Fintype.card α * (2 * r) := by rw [← Real.exp_add]; congr 3; ring
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hlogW_le : Real.log ((1 + r) / (1 - r)) ≤ 4 * r := by
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt_one
    calc Real.log ((1 + r) / (1 - r))
        ≤ (1 + r) / (1 - r) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) h1mr)
      _ = 2 * r / (1 - r) := by field_simp [h1mr.ne']; ring
      _ ≤ 4 * r := by rw [div_le_iff₀ h1mr]; nlinarith
  linarith

/-- **Single-bucket Rademacher entropy bound**: for any nonempty finite set $S \subseteq \alpha$
and threshold $0 < \Delta$, the uniform empirical Shannon entropy of the discrepancy bucket map
$b \mapsto \mathrm{discrepancyBucket}\,S\,\Delta\,(\mathrm{signVecOfBool}\,b)$ on $\alpha \to
\mathrm{Bool}$ satisfies
$H(b \mapsto \lfloor (\sum_{v \in S} \sigma(b)_v + \Delta)/(2\Delta) \rfloor) \le
\frac{3}{5} g(\Delta / \sqrt{|S|})$. -/
theorem uniformEntropy_discrepancyBucket_le [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) {Δ : ℝ} (hΔ : 0 < Δ) :
    uniformEntropy (fun b : α → Bool ↦ discrepancyBucket S Δ (signVecOfBool b)) ≤
      (3 / 5) * partialColoringGauge (Δ / √(S.card : ℝ)) := by
  set s : ℝ := (S.card : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr hS.card_pos
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  set lam : ℝ := Δ / √s
  have hlam_pos : 0 < lam := div_pos hΔ hsqrt_pos
  let f : (α → Bool) → ℤ := fun b ↦ discrepancyBucket S Δ (signVecOfBool b)
  let M : ℕ := ⌈s / Δ⌉₊
  have hf_mem : ∀ b : α → Bool, f b ∈ Finset.Icc (-M : ℤ) M := by
    intro b
    have habs_Z : |∑ v ∈ S, signVecOfBool b v| ≤ s := by
      calc
        |∑ v ∈ S, signVecOfBool b v|
          ≤ ∑ v ∈ S, |signVecOfBool b v| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _v ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ (isSignVector_signVecOfBool b).abs_eq_one v
        _ = s := by simp [s]
    have hnat_le : ((f b).natAbs : ℝ) ≤ M :=
      (natAbs_discrepancyBucket_le_abs_div hΔ (signVecOfBool b)).trans
        ((div_le_div_of_nonneg_right habs_Z hΔ.le).trans (Nat.le_ceil _))
    have hnat_le_nat : (f b).natAbs ≤ M := Nat.cast_le.mp hnat_le
    rw [Finset.mem_Icc]; omega
  have hN_card : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  by_cases hlam2 : 2 ≤ lam
  · exact uniformEntropy_discrepancyBucket_le_of_two_le hS hΔ hlam2
  · have hlam_lt2 : lam < 2 := lt_of_not_ge hlam2
    rw [partialColoringGauge_of_pos_of_lt_two hlam_pos hlam_lt2]
    let r : ℝ := 1 / (1 + lam)
    have hr_pos : 0 < r := div_pos zero_lt_one (by linarith)
    have hr_lt_one : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hw_sum := geometric_gibbs_weight_sum_le (M := M) hr_pos hr_lt_one
    have hW_eq : (1 + r) / (1 - r) = 1 + 2 / lam := by
      dsimp only [r]; have h1 : 1 + lam ≠ 0 := by linarith
      field_simp [h1, hlam_pos.ne']; ring
    rw [hW_eq] at hw_sum
    have hgk := uniformEntropy_le_avg_log_of_sum_le f hf_mem
      (w := fun k ↦ r ^ k.natAbs) (fun _ _ ↦ pow_pos hr_pos _) hw_sum
    have hlog_term : ∀ b : α → Bool,
        Real.log (1 / r ^ (f b).natAbs) = ((f b).natAbs : ℝ) * Real.log (1 + lam) := fun b ↦ by
      dsimp only [r]; rw [one_div (1 + lam), inv_pow, one_div, inv_inv, Real.log_pow]
    simp_rw [hlog_term, hN_card] at hgk
    have havg_nat :
        (∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α ≤ 1 / lam := by
      have hsum_le : (∑ b : α → Bool, ((f b).natAbs : ℝ)) ≤
          (∑ b : α → Bool, |∑ v ∈ S, signVecOfBool b v|) / Δ := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun b _ ↦
          natAbs_discrepancyBucket_le_abs_div hΔ (signVecOfBool b)
      calc
        (∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α
          ≤ (((2 : ℝ) ^ Fintype.card α * √s) / Δ) / (2 : ℝ) ^ Fintype.card α :=
            div_le_div_of_nonneg_right (hsum_le.trans
              (div_le_div_of_nonneg_right (sum_abs_sum_signVecOfBool_le S) hΔ.le)) hN_pos.le
        _ = √s / Δ := by field_simp [hN_pos.ne', hΔ.ne']
        _ = 1 / lam := by dsimp only [lam]; rw [one_div_div]
    have hlog_lam_le : Real.log (1 + lam) ≤ lam := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + lam)]
    have hfirst_le :
        (∑ b : α → Bool, ((f b).natAbs : ℝ) * Real.log (1 + lam)) /
            (2 : ℝ) ^ Fintype.card α ≤ 1 := by
      rw [← Finset.sum_mul, mul_div_right_comm]
      calc
        ((∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α) *
            Real.log (1 + lam)
          ≤ (1 / lam) * Real.log (1 + lam) :=
            mul_le_mul_of_nonneg_right havg_nat (Real.log_nonneg (by linarith))
        _ ≤ (1 / lam) * lam :=
            mul_le_mul_of_nonneg_left hlog_lam_le (div_nonneg zero_le_one hlam_pos.le)
        _ = 1 := one_div_mul_cancel hlam_pos.ne'
    have hlog_ge_log2 : Real.log 2 ≤ Real.log (1 + 2 / lam) :=
      Real.log_le_log zero_lt_two (by linarith [(one_lt_div hlam_pos).mpr hlam_lt2])
    linarith [log_two_gt_half]

end DiscrepancyBucket

/-! ### Section 4: Hamming Ball Bound and Matoušek–Spencer Partial Coloring -/

section PartialColoring

variable {α : Type*}

private lemma ten_ninths_pow_ten_mul_nine_lt :
    (10 / 9 : ℝ) ^ 10 * 9 < (2 : ℝ) ^ 10 * Real.exp (-6 / 5) := by
  have he2 : Real.exp (6 / 5) < 9 := by
    have hle : Real.exp (6 / 5) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_three, (Real.exp_pos 1).le]
  have hexp_gt : (1 / 9 : ℝ) < Real.exp (-6 / 5) := by
    have hinv := inv_strictAnti₀ (Real.exp_pos (6 / 5)) he2
    have hneg : (-6 / 5 : ℝ) = -(6 / 5 : ℝ) := by norm_num
    rwa [one_div, hneg, Real.exp_neg]
  calc (10 / 9 : ℝ) ^ 10 * 9 < (2 : ℝ) ^ 10 * (1 / 9) := by norm_num
    _ < (2 : ℝ) ^ 10 * Real.exp (-6 / 5) := mul_lt_mul_of_pos_left hexp_gt (by positivity)

private lemma ten_ninths_base_lt :
    (10 / 9 : ℝ) < 2 * Real.exp (-3 / 25) := by
  have h10 : ((10 / 9 : ℝ)) ^ 10 < (2 * Real.exp (-3 / 25)) ^ 10 := by
    have hrhs : (2 * Real.exp (-3 / 25)) ^ 10 = (2 : ℝ) ^ 10 * Real.exp (-6 / 5) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; norm_num
    rw [hrhs]
    linarith [ten_ninths_pow_ten_mul_nine_lt, (show (0 : ℝ) < (10 / 9 : ℝ) ^ 10 by positivity)]
  by_contra! hge
  linarith [pow_le_pow_left₀ (by positivity) hge 10]

private lemma hammingBall_numeric_lt (n : ℕ) (hn : 1 ≤ n) :
    (10 / 9 : ℝ) ^ n * (9 : ℝ) ^ ((n - 1) / 10) <
      (2 : ℝ) ^ n * Real.exp (-3 * (n : ℝ) / 25) := by
  let m : ℕ := (n - 1) / 10
  let r : ℕ := (n - 1) % 10
  have hn_decomp : n = 10 * m + (r + 1) := by have := Nat.div_add_mod (n - 1) 10; omega
  have hstep1 : ((10 / 9 : ℝ) ^ 10 * 9) ^ m ≤ ((2 : ℝ) ^ 10 * Real.exp (-6 / 5)) ^ m :=
    pow_le_pow_left₀ (by positivity) ten_ninths_pow_ten_mul_nine_lt.le m
  have hstep2 : (10 / 9 : ℝ) ^ (r + 1) < (2 * Real.exp (-3 / 25)) ^ (r + 1) :=
    pow_lt_pow_left₀ ten_ninths_base_lt (by positivity) (by omega)
  have hmul : ((10 / 9 : ℝ) ^ 10 * 9) ^ m * (10 / 9 : ℝ) ^ (r + 1) <
      ((2 : ℝ) ^ 10 * Real.exp (-6 / 5)) ^ m * (2 * Real.exp (-3 / 25)) ^ (r + 1) :=
    mul_lt_mul_of_nonneg_of_pos' hstep1 hstep2 (by positivity) (pow_pos (by positivity) m)
  have hlhs : ((10 / 9 : ℝ) ^ 10 * 9) ^ m * (10 / 9 : ℝ) ^ (r + 1) =
      (10 / 9 : ℝ) ^ n * (9 : ℝ) ^ m := by
    rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← hn_decomp]
  have hrhs : ((2 : ℝ) ^ 10 * Real.exp (-6 / 5)) ^ m * (2 * Real.exp (-3 / 25)) ^ (r + 1) =
      (2 : ℝ) ^ n * Real.exp (-3 * (n : ℝ) / 25) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      mul_mul_mul_comm, ← pow_add, ← Real.exp_add, ← hn_decomp]
    congr 2; push_cast [hn_decomp]; ring
  rwa [hlhs, hrhs] at hmul

/-- **Strict Hamming ball volume bound at radius $n / 10$**: for any finite index type $\alpha$ of
size $n = |\alpha|$ and center $b_0 : \alpha \to \mathrm{Bool}$,
$|\{b \in \{0, 1\}^\alpha \mid d_{\mathrm{H}}(b, b_0) < n / 10\}| < 2^n e^{-3n / 25}$. -/
theorem card_hammingBall_lt_div_ten [Fintype α] [DecidableEq α] (b₀ : α → Bool) :
    ((Finset.univ.filter fun b : α → Bool ↦
        (hammingDist b b₀ : ℝ) < (Fintype.card α : ℝ) / 10).card : ℝ) <
      (2 : ℝ) ^ Fintype.card α * Real.exp (-3 * (Fintype.card α : ℝ) / 25) := by
  set n := Fintype.card α
  by_cases hn0 : n = 0
  · have hempty : (Finset.univ.filter fun b : α → Bool ↦
        (hammingDist b b₀ : ℝ) < (n : ℝ) / 10) = ∅ := by ext b; simp [hn0]
    rw [hempty, Finset.card_empty, Nat.cast_zero, hn0]; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let m : ℕ := (n - 1) / 10
    let B : Finset (α → Bool) :=
      Finset.univ.filter fun b : α → Bool ↦ (hammingDist b b₀ : ℝ) < (n : ℝ) / 10
    have hB_le : ∀ b ∈ B, hammingDist b b₀ ≤ m := by
      intro b hb
      have h10 : (10 * hammingDist b b₀ : ℝ) < (n : ℝ) :=
        by linarith [(Finset.mem_filter.mp hb).2]
      have h10_nat : 10 * hammingDist b b₀ < n := by exact_mod_cast h10
      dsimp only [m]; omega
    have hbinom_univ :
        ∑ b : α → Bool, (1 / 10 : ℝ) ^ hammingDist b b₀ *
          (9 / 10 : ℝ) ^ (n - hammingDist b b₀) = 1 := by
      let xorEquiv : (α → Bool) ≃ (α → Bool) :=
        { toFun := fun b v ↦ xor (b v) (b₀ v)
          invFun := fun d v ↦ xor (d v) (b₀ v)
          left_inv := fun b ↦ by ext v; dsimp only; cases b v <;> cases b₀ v <;> simp
          right_inv := fun d ↦ by ext v; dsimp only; cases d v <;> cases b₀ v <;> simp }
      rw [← Equiv.sum_comp xorEquiv.symm]
      have hterm : ∀ d : α → Bool,
          (1 / 10 : ℝ) ^ hammingDist (xorEquiv.symm d) b₀ *
            (9 / 10 : ℝ) ^ (n - hammingDist (xorEquiv.symm d) b₀) =
          ∏ v : α, (if d v = true then (1 / 10 : ℝ) else 9 / 10) := by
        intro d
        have hhd : hammingDist (xorEquiv.symm d) b₀ =
            (Finset.univ.filter fun v ↦ d v = true).card := by
          rw [hammingDist]
          refine congrArg Finset.card (Finset.filter_congr fun v _ ↦ ?_)
          dsimp [xorEquiv]
          cases d v <;> cases b₀ v <;> decide
        rw [hhd]
        have hcomp : n - (Finset.univ.filter fun v ↦ d v = true).card =
            (Finset.univ.filter fun v ↦ ¬ d v = true).card := by
          have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun v : α ↦ d v = true)
          rw [Finset.card_univ] at hadd; dsimp only [n]; omega
        rw [hcomp, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun (_v : α) (bit : Bool) ↦
        if bit = true then (1 / 10 : ℝ) else 9 / 10]
      have hsum1 :
          ∀ v : α, (∑ bit : Bool, if bit = true then (1 / 10 : ℝ) else 9 / 10) = 1 :=
        fun _ ↦ by rw [Fintype.sum_bool]; norm_num
      rw [Finset.prod_congr rfl fun v _ ↦ hsum1 v, Finset.prod_const_one]
    have hB_weight : (B.card : ℝ) * ((9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ m) ≤ 1 := by
      calc
        (B.card : ℝ) * ((9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ m)
          = ∑ _b ∈ B, ((9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ m) :=
              by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ B, (1 / 10 : ℝ) ^ hammingDist b b₀ *
              (9 / 10 : ℝ) ^ (n - hammingDist b b₀) := by
              refine Finset.sum_le_sum fun b hb ↦ ?_
              have hle_m : hammingDist b b₀ ≤ m := hB_le b hb
              have hle_n : hammingDist b b₀ ≤ n := hammingDist_le_card_fintype
              have hrew : (1 / 10 : ℝ) ^ hammingDist b b₀ *
                    (9 / 10 : ℝ) ^ (n - hammingDist b b₀) =
                  (9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ hammingDist b b₀ := by
                have hsplit : (9 / 10 : ℝ) ^ n =
                    (9 / 10 : ℝ) ^ hammingDist b b₀ *
                      (9 / 10 : ℝ) ^ (n - hammingDist b b₀) := by
                  rw [← pow_add, Nat.add_sub_of_le hle_n]
                rw [hsplit, mul_right_comm, ← mul_pow]; norm_num
              rw [hrew]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_m) (by positivity)
        _ ≤ ∑ b : α → Bool, (1 / 10 : ℝ) ^ hammingDist b b₀ *
              (9 / 10 : ℝ) ^ (n - hammingDist b b₀) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 1 := hbinom_univ
    have hB_ub : (B.card : ℝ) ≤ (10 / 9 : ℝ) ^ n * (9 : ℝ) ^ m := by
      have hpos : 0 < (9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ m := by positivity
      have hinv :
          ((9 / 10 : ℝ) ^ n * (1 / 9 : ℝ) ^ m)⁻¹ = (10 / 9 : ℝ) ^ n * (9 : ℝ) ^ m := by
        rw [mul_inv, ← inv_pow, ← inv_pow]; norm_num
      exact ((le_div_iff₀ hpos).mpr hB_weight).trans_eq (by rw [one_div, hinv])
    exact hB_ub.trans_lt (hammingBall_numeric_lt n hn1)

/-- **Matoušek–Spencer full entropy partial-coloring theorem** (`[Fintype α]`): if
$\Delta(S) \ge 0$ for all $S \in C$, $\Delta(S) > 0$ for all nonempty $S \in C$, and
$\sum_{S \in C,\, S \ne \emptyset} g(\Delta(S)/\sqrt{|S|}) \le |\alpha| / 5$, then there exists a
partial sign vector $\chi : \alpha \to \mathbb{R}$ with $\sum_{v \in \alpha} |\chi_v| \ge |\alpha|
/ 10$ and $|\sum_{v \in S} \chi_v| \le \Delta(S)$ for every $S \in C$. -/
theorem exists_partial_coloring_of_sum_gauge_le [Fintype α] (C : Finset (Finset α))
    (Δ : Finset α → ℝ) (hΔ_nonneg : ∀ S ∈ C, 0 ≤ Δ S)
    (hΔ_pos : ∀ S ∈ C, S.Nonempty → 0 < Δ S)
    (hsum : (∑ S ∈ C with S.Nonempty, partialColoringGauge (Δ S / √(S.card : ℝ))) ≤
      (Fintype.card α : ℝ) / 5) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (Fintype.card α : ℝ) / 10 ≤ ∑ v : α, |χ v| ∧
      ∀ S ∈ C, |∑ v ∈ S, χ v| ≤ Δ S := by
  classical
  by_cases hα0 : Fintype.card α = 0
  · have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hα0
    refine ⟨0, isPartialSignVector_zero α, by rw [hα0]; simp, fun S hS ↦ ?_⟩
    simpa [Finset.eq_empty_of_isEmpty S] using hΔ_nonneg S hS
  · set C' : Finset (Finset α) := C.filter Finset.Nonempty
    let F : ∀ _S : C', (α → Bool) → ℤ :=
      fun S b ↦ discrepancyBucket S.val (Δ S.val) (signVecOfBool b)
    let jointMap : (α → Bool) → (C' → ℤ) := fun b S ↦ F S b
    have hH_le : uniformEntropy jointMap ≤ 3 * (Fintype.card α : ℝ) / 25 := by
      calc
        uniformEntropy jointMap
          ≤ ∑ S : C', uniformEntropy (F S) := uniformEntropy_pi_le F
        _ ≤ ∑ S : C', (3 / 5) * partialColoringGauge (Δ S.val / √(S.val.card : ℝ)) :=
            Finset.sum_le_sum fun S _ ↦ by
              have hmem := Finset.mem_filter.mp S.property
              exact uniformEntropy_discrepancyBucket_le hmem.2 (hΔ_pos S.val hmem.1 hmem.2)
        _ = (3 / 5) * ∑ S ∈ C', partialColoringGauge (Δ S / √(S.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.univ_eq_attach,
              Finset.sum_attach C' (fun S ↦ partialColoringGauge (Δ S / √(S.card : ℝ)))]
        _ ≤ (3 / 5) * ((Fintype.card α : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 3 * (Fintype.card α : ℝ) / 25 := by ring
    obtain ⟨y, hy⟩ := exists_card_fiber_ge_mul_exp_neg_uniformEntropy jointMap
    let Fib : Finset (α → Bool) := Finset.univ.filter fun b ↦ jointMap b = y
    have hFib_ge :
        (2 : ℝ) ^ Fintype.card α * Real.exp (-3 * (Fintype.card α : ℝ) / 25) ≤
          (Fib.card : ℝ) := by
      have hcard_dom : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
      calc
        (2 : ℝ) ^ Fintype.card α * Real.exp (-3 * (Fintype.card α : ℝ) / 25)
          ≤ (Fintype.card (α → Bool) : ℝ) * Real.exp (-uniformEntropy jointMap) := by
              rw [hcard_dom]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ (Fib.card : ℝ) := hy
    have hFib_pos : 0 < (Fib.card : ℝ) :=
      (mul_pos (by positivity) (Real.exp_pos _)).trans_le hFib_ge
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hFib_pos)
    let Ball : Finset (α → Bool) :=
      Finset.univ.filter fun b : α → Bool ↦
        (hammingDist b b₀ : ℝ) < (Fintype.card α : ℝ) / 10
    have hBall_lt : (Ball.card : ℝ) < (Fib.card : ℝ) :=
      (card_hammingBall_lt_div_ten b₀).trans_le hFib_ge
    have hnot_sub : ¬ Fib ⊆ Ball := fun hsub ↦
      not_le_of_gt (Nat.cast_lt.mp hBall_lt) (Finset.card_le_card hsub)
    obtain ⟨b₁, hb₁Fib, hb₁notBall⟩ := Finset.not_subset.mp hnot_sub
    have hdist_ge : (Fintype.card α : ℝ) / 10 ≤ (hammingDist b₁ b₀ : ℝ) := by
      simpa only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hb₁notBall
    let χ : α → ℝ := fun v ↦ (signVecOfBool b₁ v - signVecOfBool b₀ v) / 2
    have hχ : IsPartialSignVector χ :=
      (isSignVector_signVecOfBool b₁).isPartialSignVector_half_sub
        (isSignVector_signVecOfBool b₀)
    have hmass_eq : ∑ v : α, |χ v| = (hammingDist b₁ b₀ : ℝ) := by
      rw [hχ.sum_abs_eq_card_filter Finset.univ, hammingDist]
      congr 1
      have hset : (Finset.univ.filter fun v ↦ χ v ≠ 0) =
          Finset.univ.filter (fun v ↦ b₁ v ≠ b₀ v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ,
          IsSignVector.half_sub_ne_zero_iff_ne, signVecOfBool_apply]
        cases hb1 : b₁ v <;> cases hb0 : b₀ v <;> norm_num [hb1, hb0]
      rw [hset]
    refine ⟨χ, hχ, hmass_eq ▸ hdist_ge, fun S hS ↦ ?_⟩
    by_cases hSne : S.Nonempty
    · have hSC' : S ∈ C' := Finset.mem_filter.mpr ⟨hS, hSne⟩
      have hjoint₁ : jointMap b₁ ⟨S, hSC'⟩ = y ⟨S, hSC'⟩ :=
        congr_fun (Finset.mem_filter.mp hb₁Fib).2 ⟨S, hSC'⟩
      have hjoint₀ : jointMap b₀ ⟨S, hSC'⟩ = y ⟨S, hSC'⟩ :=
        congr_fun (Finset.mem_filter.mp hb₀).2 ⟨S, hSC'⟩
      exact abs_half_sub_le_of_discrepancyBucket_eq (hΔ_pos S hS hSne)
        (hjoint₁.trans hjoint₀.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
      simpa using hΔ_nonneg ∅ hS

private lemma sum_gauge_eq_ten_mul_sum_exp (C : Finset (Finset α)) (Δ : Finset α → ℝ)
    (hΔ_ge : ∀ S ∈ C, 2 * √(S.card : ℝ) ≤ Δ S) :
    (∑ S ∈ C with S.Nonempty, partialColoringGauge (Δ S / √(S.card : ℝ))) =
      10 * ∑ S ∈ C with S.Nonempty, Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hSC, hSne⟩ := Finset.mem_filter.mp hS
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsqrt_pos : 0 < √(S.card : ℝ) := Real.sqrt_pos.mpr hs_pos
  rw [partialColoringGauge_of_two_le ((le_div_iff₀ hsqrt_pos).mpr (hΔ_ge S hSC))]
  congr 2
  rw [div_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']

/-- **Matoušek–Spencer large-deviation partial-coloring theorem** (`[Fintype α]`): if every
$S \in C$ satisfies $\Delta(S) \ge 2\sqrt{|S|}$ and
$\sum_{S \in C,\, S \ne \emptyset} \exp(-\Delta(S)^2 / (4|S|)) \le |\alpha| / 50$, then there
exists a partial sign vector $\chi : \alpha \to \mathbb{R}$ coloring at least $|\alpha|/10$
coordinates with $|\sum_{v \in S} \chi_v| \le \Delta(S)$ for all $S \in C$. -/
theorem exists_partial_coloring_of_sum_exp_le [Fintype α] (C : Finset (Finset α))
    (Δ : Finset α → ℝ) (hΔ_ge : ∀ S ∈ C, 2 * √(S.card : ℝ) ≤ Δ S)
    (hsum : (∑ S ∈ C with S.Nonempty, Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ)))) ≤
      (Fintype.card α : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (Fintype.card α : ℝ) / 10 ≤ ∑ v : α, |χ v| ∧
      ∀ S ∈ C, |∑ v ∈ S, χ v| ≤ Δ S := by
  refine exists_partial_coloring_of_sum_gauge_le C Δ
    (fun S hS ↦ (by positivity : (0 : ℝ) ≤ 2 * √(S.card : ℝ)).trans (hΔ_ge S hS))
    (fun S hS hSne ↦ ?_) ?_
  · linarith [hΔ_ge S hS, Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)]
  · linarith [sum_gauge_eq_ten_mul_sum_exp C Δ hΔ_ge]

/-- **`Finset`-supported full entropy partial-coloring theorem** (no `[Fintype α]` required): let
$X : \mathrm{Finset}\,\alpha$ be any finite subset, let $C : \mathrm{Finset}\,(\mathrm{Finset}\,
\alpha)$ be a finite family of subsets of $X$, and let $\Delta : \mathrm{Finset}\,\alpha \to
\mathbb{R}$ satisfy $\Delta(S) \ge 0$ for all $S \in C$, $\Delta(S) > 0$ for all nonempty $S \in C$,
and $\sum_{S \in C,\, S \ne \emptyset} g(\Delta(S)/\sqrt{|S|}) \le |X| / 5$. Then there exists a
partial sign vector $\chi : \alpha \to \mathbb{R}$ vanishing outside $X$ with
$\sum_{v \in X} |\chi_v| \ge |X| / 10$ and $|\sum_{v \in S} \chi_v| \le \Delta(S)$ for every
$S \in C$. -/
theorem exists_partial_coloring_on_finset_of_sum_gauge_le (X : Finset α) (C : Finset (Finset α))
    (hCX : ∀ S ∈ C, S ⊆ X) (Δ : Finset α → ℝ) (hΔ_nonneg : ∀ S ∈ C, 0 ≤ Δ S)
    (hΔ_pos : ∀ S ∈ C, S.Nonempty → 0 < Δ S)
    (hsum : (∑ S ∈ C with S.Nonempty, partialColoringGauge (Δ S / √(S.card : ℝ))) ≤
      (X.card : ℝ) / 5) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ X, χ v = 0) ∧
      (X.card : ℝ) / 10 ≤ ∑ v ∈ X, |χ v| ∧
      ∀ S ∈ C, |∑ v ∈ S, χ v| ≤ Δ S := by
  classical
  let pull : Finset α → Finset X := fun S ↦ Finset.univ.filter (fun x : X ↦ x.val ∈ S)
  have hpull_card : ∀ {S : Finset α}, S ⊆ X → (pull S).card = S.card := fun hSX ↦
    Finset.card_bij (fun (x : X) _ ↦ x.val)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hvS ↦
        ⟨⟨v, hSX hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, rfl⟩)
  have hpull_injOn :
      Set.InjOn pull {S : Finset α | S ⊆ X} := fun S₁ hS₁ S₂ hS₂ heq ↦ by
    ext v
    by_cases hvX : v ∈ X
    · simpa [pull] using Finset.ext_iff.mp heq ⟨v, hvX⟩
    · exact ⟨fun hv ↦ absurd (hS₁ hv) hvX, fun hv ↦ absurd (hS₂ hv) hvX⟩
  let C_sub : Finset (Finset X) := C.image pull
  let Δ_sub : Finset X → ℝ := fun T ↦ Δ (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hmap_pull : ∀ {S : Finset α}, S ⊆ X →
      (pull S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := fun hSX ↦ by
    ext v
    simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact
      ⟨fun ⟨⟨_, _⟩, huS, huv⟩ ↦ huv ▸ huS,
        fun hvS ↦ ⟨⟨v, hSX hvS⟩, hvS, rfl⟩⟩
  have hΔ_sub_nonneg : ∀ T ∈ C_sub, 0 ≤ Δ_sub T := fun T hT ↦ by
    obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp hT
    dsimp only [Δ_sub]; rw [hmap_pull (hCX S hSC)]; exact hΔ_nonneg S hSC
  have hΔ_sub_pos : ∀ T ∈ C_sub, T.Nonempty → 0 < Δ_sub T := fun T hT hTne ↦ by
    obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp hT
    dsimp only [Δ_sub]; rw [hmap_pull (hCX S hSC)]
    exact hΔ_pos S hSC (Finset.card_pos.mp (hpull_card (hCX S hSC) ▸ hTne.card_pos))
  have hsum_sub :
      (∑ T ∈ C_sub with T.Nonempty, partialColoringGauge (Δ_sub T / √(T.card : ℝ))) ≤
        (Fintype.card X : ℝ) / 5 := by
    have hfilter_img : C_sub.filter Finset.Nonempty = (C.filter Finset.Nonempty).image pull := by
      ext T
      simp only [C_sub, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S, hSC, hST⟩, hTne⟩
        subst hST
        exact ⟨S, ⟨hSC, Finset.card_pos.mp (hpull_card (hCX S hSC) ▸ hTne.card_pos)⟩, rfl⟩
      · rintro ⟨S, ⟨hSC, hSne⟩, hST⟩
        subst hST
        exact ⟨⟨S, hSC, rfl⟩,
          Finset.card_pos.mp ((hpull_card (hCX S hSC)).symm ▸ hSne.card_pos)⟩
    rw [hfilter_img, Finset.sum_image (fun S₁ h₁ S₂ h₂ heq ↦ hpull_injOn
      (hCX S₁ (Finset.mem_filter.mp h₁).1) (hCX S₂ (Finset.mem_filter.mp h₂).1) heq)]
    have hcongr : (∑ S ∈ C with S.Nonempty,
          partialColoringGauge (Δ_sub (pull S) / √((pull S).card : ℝ))) =
        ∑ S ∈ C with S.Nonempty, partialColoringGauge (Δ S / √(S.card : ℝ)) :=
      Finset.sum_congr rfl fun S hS ↦ by
        have hSX := hCX S (Finset.mem_filter.mp hS).1
        dsimp only [Δ_sub]; rw [hmap_pull hSX, hpull_card hSX]
    rw [hcongr, Fintype.card_coe]; exact hsum
  obtain ⟨χ₀, hχ₀, hmass₀, hdisc₀⟩ :=
    exists_partial_coloring_of_sum_gauge_le C_sub Δ_sub hΔ_sub_nonneg hΔ_sub_pos hsum_sub
  let χ : α → ℝ := extendFromSet (X : Set α) χ₀ 0
  refine ⟨χ, isPartialSignVector_extendFromSet_zero hχ₀,
    fun v hvX ↦ extendFromSet_of_notMem χ₀ 0 (by simpa using hvX), ?_, fun S hSC ↦ ?_⟩
  · have hmass_eq : ∑ v ∈ X, |χ v| = ∑ x : X, |χ₀ x| := by
      rw [← Finset.sum_attach X]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [χ]; rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr x.property)]; rfl
    rw [hmass_eq]; simpa only [Fintype.card_coe] using hmass₀
  · have hSX := hCX S hSC
    have hsum_S : ∑ v ∈ S, χ v = ∑ x ∈ pull S, χ₀ x := by
      conv_lhs => rw [← hmap_pull hSX, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk, χ]
      rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr x.property)]; rfl
    rw [hsum_S]
    have hbound := hdisc₀ (pull S) (Finset.mem_image_of_mem pull hSC)
    dsimp only [Δ_sub] at hbound; rwa [hmap_pull hSX] at hbound

/-- **`Finset`-supported large-deviation partial-coloring theorem** (no `[Fintype α]` required): if
every $S \in C$ is a subset of $X : \mathrm{Finset}\,\alpha$, satisfies $\Delta(S) \ge 2\sqrt{|S|}$,
and $\sum_{S \in C,\, S \ne \emptyset} \exp(-\Delta(S)^2 / (4|S|)) \le |X| / 50$, then there exists
a partial sign vector $\chi : \alpha \to \mathbb{R}$ vanishing outside $X$ with
$\sum_{v \in X} |\chi_v| \ge |X| / 10$ and $|\sum_{v \in S} \chi_v| \le \Delta(S)$ for all
$S \in C$. -/
theorem exists_partial_coloring_on_finset_of_sum_exp_le (X : Finset α)
    (C : Finset (Finset α)) (hCX : ∀ S ∈ C, S ⊆ X) (Δ : Finset α → ℝ)
    (hΔ_ge : ∀ S ∈ C, 2 * √(S.card : ℝ) ≤ Δ S)
    (hsum : (∑ S ∈ C with S.Nonempty, Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ)))) ≤
      (X.card : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ X, χ v = 0) ∧
      (X.card : ℝ) / 10 ≤ ∑ v ∈ X, |χ v| ∧
      ∀ S ∈ C, |∑ v ∈ S, χ v| ≤ Δ S := by
  refine exists_partial_coloring_on_finset_of_sum_gauge_le X C hCX Δ
    (fun S hS ↦ (by positivity : (0 : ℝ) ≤ 2 * √(S.card : ℝ)).trans (hΔ_ge S hS))
    (fun S hS hSne ↦ ?_) ?_
  · linarith [hΔ_ge S hS, Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)]
  · linarith [sum_gauge_eq_ten_mul_sum_exp C Δ hΔ_ge]

/-- Filter-cardinality formulation of `exists_partial_coloring_of_sum_gauge_le`: the resulting
partial sign vector $\chi$ satisfies $|\alpha| / 10 \le |\{v \in \alpha \mid \chi_v \ne 0\}|$. -/
theorem exists_partial_coloring_card_filter_of_sum_gauge_le [Fintype α] (C : Finset (Finset α))
    (Δ : Finset α → ℝ) (hΔ_nonneg : ∀ S ∈ C, 0 ≤ Δ S)
    (hΔ_pos : ∀ S ∈ C, S.Nonempty → 0 < Δ S)
    (hsum : (∑ S ∈ C with S.Nonempty, partialColoringGauge (Δ S / √(S.card : ℝ))) ≤
      (Fintype.card α : ℝ) / 5) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (∀ [DecidablePred fun v ↦ χ v ≠ 0],
        (Fintype.card α : ℝ) / 10 ≤ ((Finset.univ.filter fun v ↦ χ v ≠ 0).card : ℝ)) ∧
      ∀ S ∈ C, |∑ v ∈ S, χ v| ≤ Δ S := by
  obtain ⟨χ, hχ, hmass, hdisc⟩ :=
    exists_partial_coloring_of_sum_gauge_le C Δ hΔ_nonneg hΔ_pos hsum
  refine ⟨χ, hχ, fun [DecidablePred fun v ↦ χ v ≠ 0] ↦ ?_, hdisc⟩
  rwa [← hχ.sum_abs_eq_card_filter Finset.univ]

/-- Active non-vacuity witness on $\mathrm{Fin}\,2$: the discrepancy bucket of `Finset.univ` at
threshold $2\sqrt{2}$ has uniform Rademacher entropy bounded by $6 e^{-1}$. -/
lemma uniformEntropy_discrepancyBucket_univ_fin_two_le :
    uniformEntropy (fun b : Fin 2 → Bool ↦
      discrepancyBucket (Finset.univ : Finset (Fin 2)) (2 * √2) (signVecOfBool b)) ≤
        6 * Real.exp (-1) := by
  have h := uniformEntropy_discrepancyBucket_le
    (S := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty (Δ := 2 * √2) (by positivity)
  have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by norm_num
  have hdiv : 2 * √2 / √(2 : ℝ) = 2 :=
    mul_div_cancel_right₀ 2 (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [hcard, hdiv, partialColoringGauge_of_two_le le_rfl] at h
  exact h.trans_eq (by ring_nf)

/-- Active non-vacuity witness on $\mathrm{Fin}\,10$: `exists_partial_coloring_of_sum_exp_le`
applied to the singleton family $\{\mathrm{univ}\}$ at threshold $4\sqrt{10}$ produces a nonzero
partial sign vector with $|\sum_{v} \chi_v| \le 4\sqrt{10}$. -/
lemma exists_partial_coloring_fin_ten_univ :
    ∃ χ : Fin 10 → ℝ, IsPartialSignVector χ ∧ 1 ≤ ∑ v : Fin 10, |χ v| ∧
      |∑ v : Fin 10, χ v| ≤ 4 * √10 := by
  have hexp4 : Real.exp (-4) ≤ (10 : ℝ) / 50 := by
    have hgt : (5 : ℝ) < Real.exp 4 := by
      have h16 : (16 : ℝ) < (Real.exp 1) ^ 4 :=
        (by norm_num : (16 : ℝ) = 2 ^ 4) ▸
          pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide)
      have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5) hgt
    rw [Real.exp_neg]
    linarith [show (5 : ℝ)⁻¹ = 10 / 50 by norm_num]
  obtain ⟨χ, hχ, hmass, hdisc⟩ := exists_partial_coloring_of_sum_exp_le
    ({Finset.univ} : Finset (Finset (Fin 10))) (fun _ ↦ 4 * √10)
    (fun S hS ↦ by
      rw [Finset.mem_singleton.mp hS]
      have hc : ((Finset.univ : Finset (Fin 10)).card : ℝ) = 10 := by norm_num
      rw [hc]; linarith [Real.sqrt_nonneg 10])
    (by
      have hfilt : ({Finset.univ} : Finset (Finset (Fin 10))).filter Finset.Nonempty =
          {Finset.univ} := Finset.filter_true_of_mem fun S hS ↦ by
        rw [Finset.mem_singleton.mp hS]; exact Finset.univ_nonempty
      rw [hfilt, Finset.sum_singleton]
      have hc : ((Finset.univ : Finset (Fin 10)).card : ℝ) = 10 := by norm_num
      have hfc : (Fintype.card (Fin 10) : ℝ) = 10 := by norm_num
      have hsq : -(4 * √(10 : ℝ)) ^ 2 / (4 * 10) = -4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hc, hfc, hsq]; exact hexp4)
  refine
    ⟨χ, hχ, by norm_num at hmass; exact hmass,
      hdisc Finset.univ (Finset.mem_singleton_self _)⟩

end PartialColoring

end Discrepancy
