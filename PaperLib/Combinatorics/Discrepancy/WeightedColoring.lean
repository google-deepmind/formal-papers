module

public import PaperLib.Combinatorics.Discrepancy.PartialColoring

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Weighted Partial Coloring and Iterated Weighted Discrepancy

This module develops real-weighted linear discrepancy buckets, Rademacher second-moment and
sub-Gaussian hyperbolic-cosine moment-generating bounds for weighted sums, the weighted
Matoušek–Spencer entropy partial-coloring theorem across all positive threshold scales, its
`Finset`-supported and $[-1, 1]$-bounded specializations, and iterated weighted partial-to-full
coloring combinators.

1. **Weighted sums and quantized weighted discrepancy buckets (`Discrepancy.weightedSum`,
   `Discrepancy.weightedDiscrepancyBucket`)**: linearity, support contraction, vanishing under zero
   $\ell_2$-weight, half-difference bound
   `Discrepancy.abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq`, and nonzero bucket
   lower bounds `Discrepancy.mul_le_abs_weightedSum_of_weightedDiscrepancyBucket_ne_zero` and
   `Discrepancy.natAbs_weightedDiscrepancyBucket_le_abs_div`.
2. **Weighted Rademacher moments and single-bucket entropy bound
   (`Discrepancy.sum_sq_weightedSum_signVecOfBool`,
   `Discrepancy.sum_abs_weightedSum_signVecOfBool_le`,
   `Discrepancy.sum_exp_mul_weightedSum_signVecOfBool`,
   `Discrepancy.sum_exp_mul_weightedSum_signVecOfBool_le`,
   `Discrepancy.uniformEntropy_weightedDiscrepancyBucket_le`)**: exact Rademacher $\ell_2$
   isometry $\sum_b (\sum_{v \in S} w_v \sigma(b)_v)^2 = 2^{|\alpha|} \sum_{v \in S} w_v^2$,
   hyperbolic-cosine MGF factorization $2^{|\alpha|} \prod_{v \in S} \cosh(t w_v)$, sub-Gaussian
   bound $2^{|\alpha|} \exp((\sum_{v \in S} w_v^2) t^2 / 2)$, zero-entropy vanishing when
   $\sum_{v \in S} w_v^2 = 0$, and unified entropy bound
   $\frac{3}{5} g\bigl(\Delta / \sqrt{\sum_{v \in S} w_v^2}\bigr)$.
3. **Weighted partial-coloring theorems
   (`Discrepancy.exists_weighted_partial_coloring_of_sum_gauge_le`,
   `Discrepancy.exists_weighted_partial_coloring_of_sum_exp_le`,
   `Discrepancy.exists_weighted_partial_coloring_on_finset_of_sum_gauge_le`,
   `Discrepancy.exists_weighted_partial_coloring_on_finset_of_sum_exp_le`,
   `Discrepancy.exists_weighted_partial_coloring_on_finset_of_abs_le_one`)**: partial sign vectors
   coloring at least a $1/10$ fraction of coordinates on `[Fintype α]` or on arbitrary finite
   subsets `X : Finset α`, filtering constraints by $0 < \sum_v w_{i,v}^2$ so zero-weight rows
   impose no positivity condition on thresholds.
4. **Iterated weighted partial-to-full coloring combinators
   (`Discrepancy.exists_isSignVectorOn_of_weighted_partial_coloring`,
   `Discrepancy.exists_isSignVector_of_weighted_partial_coloring`)**: strong induction on $|Y|$
   upgrading constant-fraction weighted partial colorings on nonempty subsets $Y \subseteq X$ to a
   full sign vector supported on $X$ with geometrically decaying stage sizes $m_{j+1} \le
   (1 - \gamma) m_j$ and additive error $\sum_{j < k} \delta(m_j)$.

## Main declarations

- `Discrepancy.weightedSum`, `Discrepancy.weightedDiscrepancyBucket`,
  `Discrepancy.abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq`,
  `Discrepancy.mul_le_abs_weightedSum_of_weightedDiscrepancyBucket_ne_zero`,
  `Discrepancy.natAbs_weightedDiscrepancyBucket_le_abs_div`: real-weighted finite sums, quantized
  discrepancy buckets, and bucket geometry bounds.
- `Discrepancy.sum_sq_weightedSum_signVecOfBool`,
  `Discrepancy.sum_abs_weightedSum_signVecOfBool_le`,
  `Discrepancy.sum_exp_mul_weightedSum_signVecOfBool`,
  `Discrepancy.sum_exp_mul_weightedSum_signVecOfBool_le`,
  `Discrepancy.uniformEntropy_weightedDiscrepancyBucket_of_sum_sq_eq_zero`,
  `Discrepancy.uniformEntropy_weightedDiscrepancyBucket_le`: weighted Rademacher moments, MGF, and
  single-bucket empirical Shannon entropy bounds.
- `Discrepancy.exists_weighted_partial_coloring_of_sum_gauge_le`,
  `Discrepancy.exists_weighted_partial_coloring_of_sum_exp_le`,
  `Discrepancy.exists_weighted_partial_coloring_of_abs_le_one`,
  `Discrepancy.exists_weighted_partial_coloring_on_finset_of_sum_gauge_le`,
  `Discrepancy.exists_weighted_partial_coloring_on_finset_of_sum_exp_le`,
  `Discrepancy.exists_weighted_partial_coloring_on_finset_of_abs_le_one`: weighted partial-coloring
  existence theorems on `[Fintype α]` and on `X : Finset α`.
- `Discrepancy.exists_isSignVectorOn_of_weighted_partial_coloring`,
  `Discrepancy.exists_isSignVector_of_weighted_partial_coloring`: iterated partial-to-full
  weighted coloring combinators.

## References

* Pasin Manurangsi, Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy*, arXiv:2504.18489
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Weighted Linear Functionals and Weighted Discrepancy Buckets -/

section WeightedBucket

variable {α : Type*}

/-- Weighted linear sum $\sum_{v \in S} w(v) x(v)$ of a vector $x : \alpha \to \mathbb{R}$ with
weights $w : \alpha \to \mathbb{R}$ over a finite set $S : \mathrm{Finset}\,\alpha$. -/
noncomputable def weightedSum (S : Finset α) (w x : α → ℝ) : ℝ :=
  ∑ v ∈ S, w v * x v

/-- Function-level definitional formula for `Discrepancy.weightedSum`. -/
lemma weightedSum_def (S : Finset α) (w : α → ℝ) :
    weightedSum S w = fun x ↦ ∑ v ∈ S, w v * x v := rfl

/-- Pointwise evaluation of `Discrepancy.weightedSum`. -/
@[simp, grind =] lemma weightedSum_apply (S : Finset α) (w x : α → ℝ) :
    weightedSum S w x = ∑ v ∈ S, w v * x v := rfl

/-- Weighted sum over the empty `Finset` vanishes. -/
lemma weightedSum_empty (w x : α → ℝ) : weightedSum ∅ w x = 0 := by simp

/-- Weighted sum against identically zero weights vanishes. -/
lemma weightedSum_zero_left (S : Finset α) (x : α → ℝ) : weightedSum S 0 x = 0 := by simp

/-- Weighted sum applied to the identically zero vector vanishes. -/
lemma weightedSum_zero_right (S : Finset α) (w : α → ℝ) : weightedSum S w 0 = 0 := by simp

/-- Unit weights reduce `Discrepancy.weightedSum` to the unweighted sum $\sum_{v \in S} x(v)$. -/
lemma weightedSum_const_one (S : Finset α) (x : α → ℝ) :
    weightedSum S (fun _ ↦ 1) x = ∑ v ∈ S, x v := by simp

/-- Additivity of `Discrepancy.weightedSum` in the vector argument. -/
lemma weightedSum_add (S : Finset α) (w x y : α → ℝ) :
    weightedSum S w (x + y) = weightedSum S w x + weightedSum S w y := by
  simp only [weightedSum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negation equivariance of `Discrepancy.weightedSum` in the vector argument. -/
lemma weightedSum_neg (S : Finset α) (w x : α → ℝ) :
    weightedSum S w (-x) = -weightedSum S w x := by
  simp only [weightedSum_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Subtraction linearity of `Discrepancy.weightedSum` in the vector argument. -/
lemma weightedSum_sub (S : Finset α) (w x y : α → ℝ) :
    weightedSum S w (x - y) = weightedSum S w x - weightedSum S w y := by
  simp only [weightedSum_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `Discrepancy.weightedSum` in the vector argument. -/
lemma weightedSum_smul (S : Finset α) (w : α → ℝ) (c : ℝ) (x : α → ℝ) :
    weightedSum S w (c • x) = c * weightedSum S w x := by
  rw [weightedSum_apply, weightedSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Triangle inequality for `Discrepancy.weightedSum`:
$|\sum_{v \in S} w_v x_v| \le \sum_{v \in S} |w_v| |x_v|$. -/
lemma abs_weightedSum_le_sum_abs (S : Finset α) (w x : α → ℝ) :
    |weightedSum S w x| ≤ ∑ v ∈ S, |w v| * |x v| :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ ↦ abs_mul (w v) (x v))

/-- Restricting the summation domain from $T$ to a subset $S \subseteq T$ preserves `weightedSum`
whenever $x$ vanishes on $T \setminus S$. -/
lemma weightedSum_subset_of_eq_zero {S T : Finset α} (hST : S ⊆ T) (w : α → ℝ) {x : α → ℝ}
    (hx : ∀ v ∈ T, v ∉ S → x v = 0) : weightedSum T w x = weightedSum S w x :=
  (Finset.sum_subset hST fun v hvT hvS ↦ by rw [hx v hvT hvS, mul_zero]).symm

/-- Whenever $\sum_{v \in S} w(v)^2 = 0$, the weighted sum `weightedSum S w x` vanishes for every
vector $x : \alpha \to \mathbb{R}$. -/
lemma weightedSum_eq_zero_of_sum_sq_eq_zero {S : Finset α} {w : α → ℝ}
    (hw : ∑ v ∈ S, (w v) ^ 2 = 0) (x : α → ℝ) : weightedSum S w x = 0 :=
  Finset.sum_eq_zero fun v hv ↦ by rw [(Finset.sum_sq_eq_zero_iff S w).mp hw v hv, zero_mul]

/-- Integer quantized weighted discrepancy bucket
$\lfloor (\mathrm{weightedSum}\,S\,w\,x + \Delta) / (2\Delta) \rfloor$ of $x : \alpha \to
\mathbb{R}$ with weights $w : \alpha \to \mathbb{R}$ on $S : \mathrm{Finset}\,\alpha$ at threshold
$\Delta$. -/
noncomputable def weightedDiscrepancyBucket (S : Finset α) (w : α → ℝ) (Δ : ℝ) (x : α → ℝ) : ℤ :=
  ⌊(weightedSum S w x + Δ) / (2 * Δ)⌋

/-- Function-level definitional formula for `Discrepancy.weightedDiscrepancyBucket`. -/
lemma weightedDiscrepancyBucket_def (S : Finset α) (w : α → ℝ) (Δ : ℝ) :
    weightedDiscrepancyBucket S w Δ = fun x ↦ ⌊(weightedSum S w x + Δ) / (2 * Δ)⌋ := rfl

/-- Pointwise evaluation of `Discrepancy.weightedDiscrepancyBucket`. -/
@[simp, grind =] lemma weightedDiscrepancyBucket_apply (S : Finset α) (w : α → ℝ) (Δ : ℝ)
    (x : α → ℝ) :
    weightedDiscrepancyBucket S w Δ x = ⌊(weightedSum S w x + Δ) / (2 * Δ)⌋ := rfl

/-- Unit weights reduce `Discrepancy.weightedDiscrepancyBucket` to `Discrepancy.discrepancyBucket`.
-/
lemma weightedDiscrepancyBucket_const_one (S : Finset α) (Δ : ℝ) (x : α → ℝ) :
    weightedDiscrepancyBucket S (fun _ ↦ 1) Δ x = discrepancyBucket S Δ x := by
  rw [weightedDiscrepancyBucket_apply, discrepancyBucket_apply, weightedSum_const_one]

/-- When $\sum_{v \in S} w(v)^2 = 0$ and $0 < \Delta$, `weightedDiscrepancyBucket S w Δ` is
identically $0$. -/
lemma weightedDiscrepancyBucket_eq_zero_of_sum_sq_eq_zero {S : Finset α} {w : α → ℝ}
    (hw : ∑ v ∈ S, (w v) ^ 2 = 0) {Δ : ℝ} (hΔ : 0 < Δ) (x : α → ℝ) :
    weightedDiscrepancyBucket S w Δ x = 0 := by
  rw [weightedDiscrepancyBucket_apply, weightedSum_eq_zero_of_sum_sq_eq_zero hw x, zero_add]
  have hdiv : Δ / (2 * Δ) = (1 / 2 : ℝ) := by field_simp [hΔ.ne']
  rw [hdiv]; norm_num

/-- When $0 < \Delta$ and two vectors $x, y : \alpha \to \mathbb{R}$ fall into the same
`weightedDiscrepancyBucket S w Δ`, their half-difference $\frac{1}{2}(x - y)$ has weighted sum on
$S$ bounded in absolute value by $\Delta$. -/
lemma abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq {S : Finset α} {w : α → ℝ}
    {Δ : ℝ} (hΔ : 0 < Δ) {x y : α → ℝ}
    (heq : weightedDiscrepancyBucket S w Δ x = weightedDiscrepancyBucket S w Δ y) :
    |weightedSum S w (fun v ↦ (x v - y v) / 2)| ≤ Δ := by
  have h2Δ : 0 < 2 * Δ := by positivity
  have hkx_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((weightedSum S w x + Δ) / (2 * Δ)))
  have hkx_hi := (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one ((weightedSum S w x + Δ) / (2 * Δ)))
  have hky_lo := (le_div_iff₀ h2Δ).mp (Int.floor_le ((weightedSum S w y + Δ) / (2 * Δ)))
  have hky_hi := (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one ((weightedSum S w y + Δ) / (2 * Δ)))
  have heq_r : (⌊(weightedSum S w x + Δ) / (2 * Δ)⌋ : ℝ) =
      (⌊(weightedSum S w y + Δ) / (2 * Δ)⌋ : ℝ) := congrArg Int.cast heq
  have hsum_eq : weightedSum S w (fun v ↦ (x v - y v) / 2) =
      (weightedSum S w x - weightedSum S w y) / 2 := by
    simp only [weightedSum_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum_eq, abs_le]; constructor <;> nlinarith

/-- For $0 < \Delta$ and $x : \alpha \to \mathbb{R}$ with
$k = \mathrm{weightedDiscrepancyBucket}\,S\,w\,\Delta\,x \ne 0$, one has
$(2|k| - 1)\Delta \le |\mathrm{weightedSum}\,S\,w\,x|$. -/
lemma mul_le_abs_weightedSum_of_weightedDiscrepancyBucket_ne_zero {S : Finset α} {w : α → ℝ}
    {Δ : ℝ} (hΔ : 0 < Δ) {x : α → ℝ} (hne : weightedDiscrepancyBucket S w Δ x ≠ 0) :
    (2 * (weightedDiscrepancyBucket S w Δ x).natAbs - 1 : ℝ) * Δ ≤ |weightedSum S w x| := by
  have h2Δ : 0 < 2 * Δ := by positivity
  set k := weightedDiscrepancyBucket S w Δ x
  by_cases hkpos : 1 ≤ k
  · have hk_lo : (k : ℝ) * (2 * Δ) ≤ weightedSum S w x + Δ := (le_div_iff₀ h2Δ).mp (Int.floor_le _)
    have hnat : (k.natAbs : ℝ) = (k : ℝ) :=
      (Int.cast_natCast _).symm.trans (congrArg Int.cast (Int.natAbs_of_nonneg (by omega)))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    rw [abs_of_nonneg (by nlinarith), hnat]; nlinarith
  · have hkneg : k ≤ -1 := by omega
    have hk_hi : weightedSum S w x + Δ < ((k : ℝ) + 1) * (2 * Δ) :=
      (div_lt_iff₀ h2Δ).mp (Int.lt_floor_add_one _)
    have hnat : (k.natAbs : ℝ) = -(k : ℝ) := (Int.cast_natCast _).symm.trans
      ((congrArg Int.cast (Int.ofNat_natAbs_of_nonpos (by omega))).trans (Int.cast_neg k))
    have hkm1 : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
    rw [abs_of_neg (by nlinarith), hnat]; nlinarith

/-- Unconditional weighted bucket magnitude bound: for $0 < \Delta$,
$|\mathrm{weightedDiscrepancyBucket}\,S\,w\,\Delta\,x| \le |\mathrm{weightedSum}\,S\,w\,x| /
\Delta$. -/
lemma natAbs_weightedDiscrepancyBucket_le_abs_div {S : Finset α} {w : α → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (x : α → ℝ) :
    ((weightedDiscrepancyBucket S w Δ x).natAbs : ℝ) ≤ |weightedSum S w x| / Δ := by
  by_cases h0 : weightedDiscrepancyBucket S w Δ x = 0
  · rw [h0]; simp only [Int.natAbs_zero, Nat.cast_zero]; exact div_nonneg (abs_nonneg _) hΔ.le
  · rw [le_div_iff₀ hΔ]
    have h1r : (1 : ℝ) ≤ ((weightedDiscrepancyBucket S w Δ x).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr h0
    nlinarith [mul_le_abs_weightedSum_of_weightedDiscrepancyBucket_ne_zero hΔ h0]

end WeightedBucket

/-! ### Section 2: Weighted Rademacher Moments and Single-Bucket Entropy Bound -/

section WeightedBucketEntropy

variable {α : Type*}

/-- Weighted Rademacher second-moment identity on `α → Bool`:
$\sum_{b \in \{0, 1\}^\alpha} (\sum_{v \in S} w_v \sigma(b)_v)^2 = 2^{|\alpha|} \sum_{v \in S}
w_v^2$. -/
lemma sum_sq_weightedSum_signVecOfBool [Fintype α] [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    (∑ b : α → Bool, (weightedSum S w (signVecOfBool b)) ^ 2) =
      (2 : ℝ) ^ Fintype.card α * ∑ v ∈ S, (w v) ^ 2 := by
  have hdiag : ∀ u v : α, (∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v) =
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
          rw [signVecOfBool_apply, signVecOfBool_apply]; simp [flip, Ne.symm huv]
        rw [hu, hv, neg_mul]
      simp only [huv, ↓reduceIte]; linarith
  calc
    (∑ b : α → Bool, (weightedSum S w (signVecOfBool b)) ^ 2)
      = ∑ b : α → Bool, ∑ u ∈ S, ∑ v ∈ S,
          (w u * w v) * (signVecOfBool b u * signVecOfBool b v) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [weightedSum_apply, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ = ∑ u ∈ S, ∑ v ∈ S, (w u * w v) * ∑ b : α → Bool, signVecOfBool b u * signVecOfBool b v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ S, ∑ v ∈ S, (w u * w v) * (if u = v then (2 : ℝ) ^ Fintype.card α else 0) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hdiag u v]
    _ = (2 : ℝ) ^ Fintype.card α * ∑ u ∈ S, (w u) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm])
            (fun hnot ↦ absurd hu hnot)]
          simp only [↓reduceIte]; ring

/-- First-moment bound on weighted Rademacher sums via Cauchy–Schwarz:
$\sum_{b \in \{0, 1\}^\alpha} |\sum_{v \in S} w_v \sigma(b)_v| \le 2^{|\alpha|}
\sqrt{\sum_{v \in S} w_v^2}$. -/
lemma sum_abs_weightedSum_signVecOfBool_le [Fintype α] [DecidableEq α] (S : Finset α)
    (w : α → ℝ) :
    (∑ b : α → Bool, |weightedSum S w (signVecOfBool b)|) ≤
      (2 : ℝ) ^ Fintype.card α * √(∑ v ∈ S, (w v) ^ 2) := by
  have hsq_le := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (α → Bool)))
    (f := fun b ↦ |weightedSum S w (signVecOfBool b)|)
  have hcard :
      ((Finset.univ : Finset (α → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
  have hsum_sq : (∑ b : α → Bool, |weightedSum S w (signVecOfBool b)| ^ 2) =
      (2 : ℝ) ^ Fintype.card α * ∑ v ∈ S, (w v) ^ 2 := by
    simpa only [sq_abs] using sum_sq_weightedSum_signVecOfBool S w
  rw [hcard, hsum_sq] at hsq_le
  have hrhs : (2 : ℝ) ^ Fintype.card α * ((2 : ℝ) ^ Fintype.card α * ∑ v ∈ S, (w v) ^ 2) =
      ((2 : ℝ) ^ Fintype.card α * √(∑ v ∈ S, (w v) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun v _ ↦ sq_nonneg (w v)), sq]; ring
  rw [hrhs] at hsq_le
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq_le)

/-- Hyperbolic-cosine Rademacher moment-generating function identity for weighted sums:
$\sum_{b \in \{0, 1\}^\alpha} \exp(t \sum_{v \in S} w_v \sigma(b)_v) = 2^{|\alpha|}
\prod_{v \in S} \cosh(t w_v)$. -/
lemma sum_exp_mul_weightedSum_signVecOfBool [Fintype α] [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (t : ℝ) :
    (∑ b : α → Bool, Real.exp (t * weightedSum S w (signVecOfBool b))) =
      (2 : ℝ) ^ Fintype.card α * ∏ v ∈ S, Real.cosh (t * w v) := by
  have hprod_sum : ∀ b : α → Bool,
      Real.exp (t * weightedSum S w (signVecOfBool b)) =
        ∏ v : α, (if v ∈ S then Real.exp ((t * w v) * (if b v then (1 : ℝ) else -1)) else 1) := by
    intro b
    rw [weightedSum_apply, Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext v; simp) fun v _ ↦ ?_
    rw [signVecOfBool_apply, mul_assoc]
  simp_rw [hprod_sum]
  rw [← Fintype.prod_sum fun (v : α) (bit : Bool) ↦
    if v ∈ S then Real.exp ((t * w v) * (if bit then (1 : ℝ) else -1)) else 1]
  have hfactor : ∀ v : α,
      (∑ bit : Bool,
        if v ∈ S then Real.exp ((t * w v) * (if bit then (1 : ℝ) else -1)) else 1) =
        if v ∈ S then 2 * Real.cosh (t * w v) else 2 := fun v ↦ by
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ S
    · simp [hv, Real.cosh_eq]; ring
    · simp [hv]; norm_num
  simp_rw [hfactor]
  have hsplit : (∏ v : α, if v ∈ S then 2 * Real.cosh (t * w v) else (2 : ℝ)) =
      (∏ _v : α, (2 : ℝ)) * ∏ v : α, (if v ∈ S then Real.cosh (t * w v) else 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ by by_cases hv : v ∈ S <;> simp [hv]
  rw [hsplit]
  have h1 : (∏ _v : α, (2 : ℝ)) = (2 : ℝ) ^ Fintype.card α := by simp
  have h2 : (∏ v : α, if v ∈ S then Real.cosh (t * w v) else (1 : ℝ)) =
      ∏ v ∈ S, Real.cosh (t * w v) := by
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext v; simp) fun _ _ ↦ rfl
  rw [h1, h2]

/-- Sub-Gaussian Rademacher moment-generating function bound for weighted sums:
$\sum_{b \in \{0, 1\}^\alpha} \exp(t \sum_{v \in S} w_v \sigma(b)_v) \le 2^{|\alpha|}
\exp\bigl((\sum_{v \in S} w_v^2) t^2 / 2\bigr)$. -/
lemma sum_exp_mul_weightedSum_signVecOfBool_le [Fintype α] [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (t : ℝ) :
    (∑ b : α → Bool, Real.exp (t * weightedSum S w (signVecOfBool b))) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp ((∑ v ∈ S, (w v) ^ 2) * t ^ 2 / 2) := by
  rw [sum_exp_mul_weightedSum_signVecOfBool S w t]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (∏ v ∈ S, Real.cosh (t * w v))
      ≤ ∏ v ∈ S, Real.exp ((t * w v) ^ 2 / 2) := by
        gcongr with v; exact Real.cosh_le_exp_half_sq (t * w v)
    _ = Real.exp (∑ v ∈ S, (t * w v) ^ 2 / 2) := (Real.exp_sum S _).symm
    _ = Real.exp ((∑ v ∈ S, (w v) ^ 2) * t ^ 2 / 2) := by
        congr 1; rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- When $\sum_{v \in S} w(v)^2 = 0$, the weighted bucket map is constant and therefore has zero
empirical Shannon entropy. -/
lemma uniformEntropy_weightedDiscrepancyBucket_of_sum_sq_eq_zero [Fintype α] [DecidableEq α]
    {S : Finset α} {w : α → ℝ} (hw : ∑ v ∈ S, (w v) ^ 2 = 0) (Δ : ℝ) :
    uniformEntropy
      (fun b : α → Bool ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)) = 0 := by
  have hconst : (fun b : α → Bool ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)) =
      fun _ ↦ ⌊Δ / (2 * Δ)⌋ := by
    ext b
    rw [weightedDiscrepancyBucket_apply,
      weightedSum_eq_zero_of_sum_sq_eq_zero hw (signVecOfBool b), zero_add]
  rw [hconst, uniformEntropy_const]

private lemma geometric_gibbs_weight_sum_le {M : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs) ≤ (1 + r) / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs) ≤
      1 + 2 * ∑ m ∈ Finset.Icc 1 M, r ^ m := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ) =
          insert (-(m + 1 : ℕ) : ℤ) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : (-(m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-m : ℤ) m) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-m : ℤ) m := by simp only [Finset.mem_Icc]; omega
      have hIcc_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        show ((-(m + 1 : ℕ) : ℤ)).natAbs = m + 1 by omega,
        show (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 by omega, hIcc_nat, Finset.sum_insert (by simp)]
      linarith
  have hgeom : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ r / (1 - r) := by
    have hrange : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun _ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨i, _, _⟩ ↦ by omega⟩
    rw [hrange, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
    have hfactor : (∑ i ∈ Finset.range M, r ^ (i + 1)) = r * ∑ i ∈ Finset.range M, r ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' r i
    have hgeom_sum : ∑ i ∈ Finset.range M, r ^ i = (1 - r ^ M) / (1 - r) := by
      rw [geom_sum_eq hr1.ne]; have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp [hrm1, h1mr.ne']; ring
    rw [hfactor, hgeom_sum, mul_div_assoc']
    exact (div_le_div_iff_of_pos_right h1mr).mpr (by nlinarith [pow_nonneg hr0.le M])
  calc (∑ k ∈ Finset.Icc (-M : ℤ) M, r ^ k.natAbs) ≤ 1 + 2 * (r / (1 - r)) := by linarith
    _ = (1 + r) / (1 - r) := by field_simp [h1mr.ne']; ring

private lemma weightedBucket_mem_Icc {S : Finset α} {w : α → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (b : α → Bool) :
    weightedDiscrepancyBucket S w Δ (signVecOfBool b) ∈
      Finset.Icc (-(⌈(∑ v ∈ S, |w v|) / Δ⌉₊ : ℤ)) (⌈(∑ v ∈ S, |w v|) / Δ⌉₊ : ℤ) := by
  have habs_Z : |weightedSum S w (signVecOfBool b)| ≤ ∑ v ∈ S, |w v| :=
    (abs_weightedSum_le_sum_abs S w (signVecOfBool b)).trans_eq (Finset.sum_congr rfl fun v _ ↦ by
      rw [(isSignVector_signVecOfBool b).abs_eq_one v, mul_one])
  have hnat_le : (weightedDiscrepancyBucket S w Δ (signVecOfBool b)).natAbs ≤
      ⌈(∑ v ∈ S, |w v|) / Δ⌉₊ :=
    Nat.cast_le.mp ((natAbs_weightedDiscrepancyBucket_le_abs_div hΔ (signVecOfBool b)).trans
      ((div_le_div_of_nonneg_right habs_Z hΔ.le).trans (Nat.le_ceil _)))
  rw [Finset.mem_Icc]; omega

private lemma uniformEntropy_weightedDiscrepancyBucket_le_of_two_le [Fintype α] [DecidableEq α]
    {S : Finset α} {w : α → ℝ} (hw : 0 < ∑ v ∈ S, (w v) ^ 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (hlam2 : 2 ≤ Δ / √(∑ v ∈ S, (w v) ^ 2)) :
    uniformEntropy (fun b : α → Bool ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)) ≤
      (3 / 5) * partialColoringGauge (Δ / √(∑ v ∈ S, (w v) ^ 2)) := by
  set W2 : ℝ := ∑ v ∈ S, (w v) ^ 2
  have hsqrt_pos : 0 < √W2 := Real.sqrt_pos.mpr hw
  set lam : ℝ := Δ / √W2
  have hlam_pos : 0 < lam := div_pos hΔ hsqrt_pos
  have hΔ_eq : Δ = lam * √W2 := (div_mul_cancel₀ Δ hsqrt_pos.ne').symm
  let f : (α → Bool) → ℤ := fun b ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)
  have hN_card : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  rw [partialColoringGauge_of_two_le hlam2]
  let r : ℝ := Real.exp (-lam ^ 2 / 4)
  have hr_pos : 0 < r := Real.exp_pos _
  have hexp1_lt_half : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
  have hr_lt_half : r < 1 / 2 := (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hexp1_lt_half
  have hr_lt_one : r < 1 := by linarith
  have hgk := uniformEntropy_le_avg_log_of_sum_le f (weightedBucket_mem_Icc hΔ)
    (w := fun k ↦ r ^ k.natAbs) (fun _ _ ↦ pow_pos hr_pos _)
    (geometric_gibbs_weight_sum_le hr_pos hr_lt_one)
  have hlog_term : ∀ b : α → Bool,
      Real.log (1 / r ^ (f b).natAbs) = ((f b).natAbs : ℝ) * (lam ^ 2 / 4) := fun b ↦ by
    rw [one_div, Real.log_inv, Real.log_pow, Real.log_exp]; ring
  simp_rw [hlog_term, hN_card] at hgk
  let t : ℝ := lam / √W2
  have ht_pos : 0 < t := div_pos hlam_pos hsqrt_pos
  have htΔ : t * Δ = lam ^ 2 := by
    rw [hΔ_eq]; calc (lam / √W2) * (lam * √W2) = lam ^ 2 * (√W2 / √W2) := by ring
      _ = lam ^ 2 := by rw [div_self hsqrt_pos.ne', mul_one]
  have hwt2 : W2 * t ^ 2 / 2 = lam ^ 2 / 2 := by
    have hsq : t ^ 2 = lam ^ 2 / W2 := by rw [div_pow, Real.sq_sqrt hw.le]
    rw [hsq]; field_simp [hw.ne']
  have hptwise : ∀ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4) ≤
      (Real.exp (t * weightedSum S w (signVecOfBool b)) +
        Real.exp ((-t) * weightedSum S w (signVecOfBool b))) * Real.exp (-3 * lam ^ 2 / 4) := by
    intro b; set m := (f b).natAbs
    by_cases hm0 : m = 0
    · rw [hm0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have hfb_ne : f b ≠ 0 := Int.natAbs_ne_zero.mp hm0
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have htZ_lb : (2 * (m : ℝ) - 1) * lam ^ 2 ≤ t * |weightedSum S w (signVecOfBool b)| := by
        calc (2 * (m : ℝ) - 1) * lam ^ 2 = t * ((2 * (m : ℝ) - 1) * Δ) := by
              rw [← mul_assoc, mul_comm t, mul_assoc, htΔ]
          _ ≤ t * |weightedSum S w (signVecOfBool b)| := mul_le_mul_of_nonneg_left
              (mul_le_abs_weightedSum_of_weightedDiscrepancyBucket_ne_zero hΔ hfb_ne) ht_pos.le
      have hexp_abs : Real.exp (t * |weightedSum S w (signVecOfBool b)|) ≤
          Real.exp (t * weightedSum S w (signVecOfBool b)) +
            Real.exp ((-t) * weightedSum S w (signVecOfBool b)) := by
        by_cases hZ0 : 0 ≤ weightedSum S w (signVecOfBool b)
        · rw [abs_of_nonneg hZ0]; linarith [Real.exp_pos ((-t) * weightedSum S w (signVecOfBool b))]
        · rw [abs_of_neg (lt_of_not_ge hZ0)]
          have heq : t * -(weightedSum S w (signVecOfBool b)) =
              (-t) * weightedSum S w (signVecOfBool b) := by ring
          rw [heq]; linarith [Real.exp_pos (t * weightedSum S w (signVecOfBool b))]
      calc (m : ℝ) * (lam ^ 2 / 4) ≤ (2 * (m : ℝ) - 7 / 4) * lam ^ 2 + 1 := by nlinarith
        _ ≤ Real.exp ((2 * (m : ℝ) - 7 / 4) * lam ^ 2) := Real.add_one_le_exp _
        _ = Real.exp ((2 * (m : ℝ) - 1) * lam ^ 2) * Real.exp (-3 * lam ^ 2 / 4) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (t * |weightedSum S w (signVecOfBool b)|) * Real.exp (-3 * lam ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htZ_lb) (Real.exp_pos _).le
        _ ≤ (Real.exp (t * weightedSum S w (signVecOfBool b)) +
              Real.exp ((-t) * weightedSum S w (signVecOfBool b))) *
              Real.exp (-3 * lam ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hexp_abs (Real.exp_pos _).le
  have havg_le :
      (∑ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4)) / (2 : ℝ) ^ Fintype.card α ≤ 2 * r := by
    have hsum_le : (∑ b : α → Bool, ((f b).natAbs : ℝ) * (lam ^ 2 / 4)) ≤
        ((∑ b : α → Bool, Real.exp (t * weightedSum S w (signVecOfBool b))) +
          ∑ b : α → Bool, Real.exp ((-t) * weightedSum S w (signVecOfBool b))) *
          Real.exp (-3 * lam ^ 2 / 4) :=
      (Finset.sum_le_sum fun b _ ↦ hptwise b).trans_eq (by
        rw [← Finset.sum_mul, Finset.sum_add_distrib])
    have hmgf1 := sum_exp_mul_weightedSum_signVecOfBool_le S w t
    have hmgf2 := sum_exp_mul_weightedSum_signVecOfBool_le S w (-t)
    rw [neg_sq] at hmgf2; rw [hwt2] at hmgf1 hmgf2
    have hcomb : ((∑ b : α → Bool, Real.exp (t * weightedSum S w (signVecOfBool b))) +
          ∑ b : α → Bool, Real.exp ((-t) * weightedSum S w (signVecOfBool b))) *
          Real.exp (-3 * lam ^ 2 / 4) ≤ (2 : ℝ) ^ Fintype.card α * (2 * r) := by
      calc ((∑ b : α → Bool, Real.exp (t * weightedSum S w (signVecOfBool b))) +
            ∑ b : α → Bool, Real.exp ((-t) * weightedSum S w (signVecOfBool b))) *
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

/-- **Weighted single-bucket Rademacher entropy bound**: for any finite set $S \subseteq \alpha$,
weights $w : \alpha \to \mathbb{R}$ with $0 < \sum_{v \in S} w(v)^2$, and threshold $0 < \Delta$,
the empirical Shannon entropy of $b \mapsto \mathrm{weightedDiscrepancyBucket}\,S\,w\,\Delta\,
(\mathrm{signVecOfBool}\,b)$ on $\alpha \to \mathrm{Bool}$ satisfies
$H(b \mapsto \lfloor (\sum_{v \in S} w_v \sigma(b)_v + \Delta)/(2\Delta) \rfloor) \le
\frac{3}{5} g\bigl(\Delta / \sqrt{\sum_{v \in S} w_v^2}\bigr)$. -/
theorem uniformEntropy_weightedDiscrepancyBucket_le [Fintype α] [DecidableEq α] {S : Finset α}
    {w : α → ℝ} (hw : 0 < ∑ v ∈ S, (w v) ^ 2) {Δ : ℝ} (hΔ : 0 < Δ) :
    uniformEntropy (fun b : α → Bool ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)) ≤
      (3 / 5) * partialColoringGauge (Δ / √(∑ v ∈ S, (w v) ^ 2)) := by
  set W2 : ℝ := ∑ v ∈ S, (w v) ^ 2
  have hsqrt_pos : 0 < √W2 := Real.sqrt_pos.mpr hw
  set lam : ℝ := Δ / √W2
  have hlam_pos : 0 < lam := div_pos hΔ hsqrt_pos
  by_cases hlam2 : 2 ≤ lam
  · exact uniformEntropy_weightedDiscrepancyBucket_le_of_two_le hw hΔ hlam2
  · have hlam_lt2 : lam < 2 := lt_of_not_ge hlam2
    let f : (α → Bool) → ℤ := fun b ↦ weightedDiscrepancyBucket S w Δ (signVecOfBool b)
    have hN_card : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
    have hN_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
    rw [partialColoringGauge_of_pos_of_lt_two hlam_pos hlam_lt2]
    let r : ℝ := 1 / (1 + lam)
    have hr_pos : 0 < r := div_pos zero_lt_one (by linarith)
    have hr_lt_one : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hw_sum := geometric_gibbs_weight_sum_le (M := ⌈(∑ v ∈ S, |w v|) / Δ⌉₊) hr_pos hr_lt_one
    have hW_eq : (1 + r) / (1 - r) = 1 + 2 / lam := by
      dsimp only [r]; have h1 : 1 + lam ≠ 0 := by linarith
      field_simp [h1, hlam_pos.ne']; ring
    rw [hW_eq] at hw_sum
    have hgk := uniformEntropy_le_avg_log_of_sum_le f (weightedBucket_mem_Icc hΔ)
      (w := fun k ↦ r ^ k.natAbs) (fun _ _ ↦ pow_pos hr_pos _) hw_sum
    have hlog_term : ∀ b : α → Bool,
        Real.log (1 / r ^ (f b).natAbs) = ((f b).natAbs : ℝ) * Real.log (1 + lam) := fun b ↦ by
      dsimp only [r]; rw [one_div (1 + lam), inv_pow, one_div, inv_inv, Real.log_pow]
    simp_rw [hlog_term, hN_card] at hgk
    have havg_nat :
        (∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α ≤ 1 / lam := by
      have hsum_le : (∑ b : α → Bool, ((f b).natAbs : ℝ)) ≤
          (∑ b : α → Bool, |weightedSum S w (signVecOfBool b)|) / Δ := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun b _ ↦
          natAbs_weightedDiscrepancyBucket_le_abs_div hΔ (signVecOfBool b)
      calc (∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α
          ≤ (((2 : ℝ) ^ Fintype.card α * √W2) / Δ) / (2 : ℝ) ^ Fintype.card α :=
            div_le_div_of_nonneg_right (hsum_le.trans (div_le_div_of_nonneg_right
              (sum_abs_weightedSum_signVecOfBool_le S w) hΔ.le)) hN_pos.le
        _ = √W2 / Δ := by field_simp [hN_pos.ne', hΔ.ne']
        _ = 1 / lam := by dsimp only [lam]; rw [one_div_div]
    have hlog_lam_le : Real.log (1 + lam) ≤ lam := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + lam)]
    have hfirst_le : (∑ b : α → Bool, ((f b).natAbs : ℝ) * Real.log (1 + lam)) /
        (2 : ℝ) ^ Fintype.card α ≤ 1 := by
      rw [← Finset.sum_mul, mul_div_right_comm]
      calc ((∑ b : α → Bool, ((f b).natAbs : ℝ)) / (2 : ℝ) ^ Fintype.card α) * Real.log (1 + lam)
          ≤ (1 / lam) * Real.log (1 + lam) :=
            mul_le_mul_of_nonneg_right havg_nat (Real.log_nonneg (by linarith))
        _ ≤ (1 / lam) * lam :=
            mul_le_mul_of_nonneg_left hlog_lam_le (div_nonneg zero_le_one hlam_pos.le)
        _ = 1 := one_div_mul_cancel hlam_pos.ne'
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have hlog := Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4] : Real.exp 1 < 2 ^ 2)
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
    have hlog_ge_log2 : Real.log 2 ≤ Real.log (1 + 2 / lam) :=
      Real.log_le_log zero_lt_two (by linarith [(one_lt_div hlam_pos).mpr hlam_lt2])
    linarith

end WeightedBucketEntropy

/-! ### Section 3: Weighted Matoušek–Spencer Partial Coloring -/

section WeightedPartialColoring

variable {α ι : Type*}

/-- **Weighted Matoušek–Spencer full entropy partial-coloring theorem** (`[Fintype α]`): given a
finite constraint family $C : \mathrm{Finset}\,\iota$, weights $w : \iota \to \alpha \to
\mathbb{R}$, and thresholds $\Delta : \iota \to \mathbb{R}$ satisfying $\Delta_i \ge 0$ for all
$i \in C$, $\Delta_i > 0$ whenever $\sum_{v \in \alpha} w_{i,v}^2 > 0$, and
$\sum_{i \in C,\, \sum_v w_{i,v}^2 > 0} g\bigl(\Delta_i / \sqrt{\sum_v w_{i,v}^2}\bigr) \le
|\alpha| / 5$, there exists a partial sign vector $\chi : \alpha \to \mathbb{R}$ with
$\sum_{v \in \alpha} |\chi_v| \ge |\alpha| / 10$ and
$|\mathrm{weightedSum}\,\mathrm{univ}\,(w\,i)\,\chi| \le \Delta_i$ for all $i \in C$. -/
theorem exists_weighted_partial_coloring_of_sum_gauge_le [Fintype α] (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hΔ_nonneg : ∀ i ∈ C, 0 ≤ Δ i)
    (hΔ_pos : ∀ i ∈ C, 0 < ∑ v : α, (w i v) ^ 2 → 0 < Δ i)
    (hsum : (∑ i ∈ C with 0 < ∑ v : α, (w i v) ^ 2,
        partialColoringGauge (Δ i / √(∑ v : α, (w i v) ^ 2))) ≤ (Fintype.card α : ℝ) / 5) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (Fintype.card α : ℝ) / 10 ≤ ∑ v : α, |χ v| ∧
      ∀ i ∈ C, |weightedSum Finset.univ (w i) χ| ≤ Δ i := by
  classical
  by_cases hα0 : Fintype.card α = 0
  · have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hα0
    refine ⟨0, isPartialSignVector_zero α, by rw [hα0]; simp, fun i hi ↦ ?_⟩
    rw [weightedSum_zero_right, abs_zero]; exact hΔ_nonneg i hi
  · set C' : Finset ι := C.filter fun i ↦ 0 < ∑ v : α, (w i v) ^ 2
    let F : ∀ i : C', (α → Bool) → ℤ :=
      fun i b ↦ weightedDiscrepancyBucket Finset.univ (w i.val) (Δ i.val) (signVecOfBool b)
    let jointMap : (α → Bool) → (C' → ℤ) := fun b i ↦ F i b
    have hH_le : uniformEntropy jointMap ≤ 3 * (Fintype.card α : ℝ) / 25 := by
      calc uniformEntropy jointMap ≤ ∑ i : C', uniformEntropy (F i) := uniformEntropy_pi_le F
        _ ≤ ∑ i : C', (3 / 5) * partialColoringGauge (Δ i.val / √(∑ v : α, (w i.val v) ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hmem := Finset.mem_filter.mp i.property
              exact uniformEntropy_weightedDiscrepancyBucket_le hmem.2 (hΔ_pos i.val hmem.1 hmem.2)
        _ = (3 / 5) * ∑ i ∈ C', partialColoringGauge (Δ i / √(∑ v : α, (w i v) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach C'
              (fun i ↦ partialColoringGauge (Δ i / √(∑ v : α, (w i v) ^ 2)))]
        _ ≤ (3 / 5) * ((Fintype.card α : ℝ) / 5) := by
            have hC'_eq : (∑ i ∈ C', partialColoringGauge (Δ i / √(∑ v : α, (w i v) ^ 2))) =
                ∑ i ∈ C with 0 < ∑ v : α, (w i v) ^ 2,
                  partialColoringGauge (Δ i / √(∑ v : α, (w i v) ^ 2)) :=
              Finset.sum_congr (by ext i; simp [C']) fun _ _ ↦ rfl
            rw [hC'_eq]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 3 * (Fintype.card α : ℝ) / 25 := by ring
    obtain ⟨y, hy⟩ := exists_card_fiber_ge_mul_exp_neg_uniformEntropy jointMap
    let Fib : Finset (α → Bool) := Finset.univ.filter fun b ↦ jointMap b = y
    have hFib_ge : (2 : ℝ) ^ Fintype.card α * Real.exp (-3 * (Fintype.card α : ℝ) / 25) ≤
        (Fib.card : ℝ) := by
      have hcard_dom : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by simp
      calc (2 : ℝ) ^ Fintype.card α * Real.exp (-3 * (Fintype.card α : ℝ) / 25)
          ≤ (Fintype.card (α → Bool) : ℝ) * Real.exp (-uniformEntropy jointMap) := by
              rw [hcard_dom]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ (Fib.card : ℝ) := hy
    have hFib_pos : 0 < (Fib.card : ℝ) :=
      (mul_pos (by positivity) (Real.exp_pos _)).trans_le hFib_ge
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hFib_pos)
    let Ball : Finset (α → Bool) := Finset.univ.filter fun b : α → Bool ↦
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
      (isSignVector_signVecOfBool b₁).isPartialSignVector_half_sub (isSignVector_signVecOfBool b₀)
    have hmass_eq : ∑ v : α, |χ v| = (hammingDist b₁ b₀ : ℝ) := by
      rw [hχ.sum_abs_eq_card_filter Finset.univ, hammingDist]
      have hset : (Finset.univ.filter fun v ↦ χ v ≠ 0) =
          Finset.univ.filter (fun v ↦ b₁ v ≠ b₀ v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ,
          IsSignVector.half_sub_ne_zero_iff_ne, signVecOfBool_apply]
        cases hb1 : b₁ v <;> cases hb0 : b₀ v <;> norm_num [hb1, hb0]
      rw [hset]
    refine ⟨χ, hχ, hmass_eq ▸ hdist_ge, fun i hi ↦ ?_⟩
    by_cases hwi : 0 < ∑ v : α, (w i v) ^ 2
    · have hiC' : i ∈ C' := Finset.mem_filter.mpr ⟨hi, hwi⟩
      have hjoint₁ : jointMap b₁ ⟨i, hiC'⟩ = y ⟨i, hiC'⟩ :=
        congr_fun (Finset.mem_filter.mp hb₁Fib).2 ⟨i, hiC'⟩
      have hjoint₀ : jointMap b₀ ⟨i, hiC'⟩ = y ⟨i, hiC'⟩ :=
        congr_fun (Finset.mem_filter.mp hb₀).2 ⟨i, hiC'⟩
      exact abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq (hΔ_pos i hi hwi)
        (hjoint₁.trans hjoint₀.symm)
    · have hw0 : ∑ v : α, (w i v) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hwi) (Finset.sum_nonneg fun v _ ↦ sq_nonneg (w i v))
      rw [weightedSum_eq_zero_of_sum_sq_eq_zero hw0 χ, abs_zero]
      exact hΔ_nonneg i hi

private lemma sum_weighted_gauge_eq_ten_mul_sum_exp (X : Finset α) (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hΔ_ge : ∀ i ∈ C, 2 * √(∑ v ∈ X, (w i v) ^ 2) ≤ Δ i) :
    (∑ i ∈ C with 0 < ∑ v ∈ X, (w i v) ^ 2,
        partialColoringGauge (Δ i / √(∑ v ∈ X, (w i v) ^ 2))) =
      10 * ∑ i ∈ C with 0 < ∑ v ∈ X, (w i v) ^ 2,
        Real.exp (-(Δ i) ^ 2 / (4 * ∑ v ∈ X, (w i v) ^ 2)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hiC, hw_pos⟩ := Finset.mem_filter.mp hi
  have hsqrt_pos : 0 < √(∑ v ∈ X, (w i v) ^ 2) := Real.sqrt_pos.mpr hw_pos
  rw [partialColoringGauge_of_two_le ((le_div_iff₀ hsqrt_pos).mpr (hΔ_ge i hiC))]
  congr 2; rw [div_pow, Real.sq_sqrt hw_pos.le]; field_simp [hw_pos.ne']

/-- **Weighted Matoušek–Spencer large-deviation partial-coloring theorem** (`[Fintype α]`): if
every $i \in C$ satisfies $\Delta_i \ge 2\sqrt{\sum_{v \in \alpha} w_{i,v}^2}$ and
$\sum_{i \in C,\, \sum_v w_{i,v}^2 > 0} \exp\bigl(-\Delta_i^2 / (4 \sum_v w_{i,v}^2)\bigr) \le
|\alpha| / 50$, then there exists a partial sign vector $\chi : \alpha \to \mathbb{R}$ coloring at
least $|\alpha| / 10$ coordinates with $|\mathrm{weightedSum}\,\mathrm{univ}\,(w\,i)\,\chi| \le
\Delta_i$ for all $i \in C$. -/
theorem exists_weighted_partial_coloring_of_sum_exp_le [Fintype α] (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hΔ_ge : ∀ i ∈ C, 2 * √(∑ v : α, (w i v) ^ 2) ≤ Δ i)
    (hsum : (∑ i ∈ C with 0 < ∑ v : α, (w i v) ^ 2,
        Real.exp (-(Δ i) ^ 2 / (4 * ∑ v : α, (w i v) ^ 2))) ≤ (Fintype.card α : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (Fintype.card α : ℝ) / 10 ≤ ∑ v : α, |χ v| ∧
      ∀ i ∈ C, |weightedSum Finset.univ (w i) χ| ≤ Δ i := by
  refine exists_weighted_partial_coloring_of_sum_gauge_le C w Δ
    (fun i hi ↦ (by positivity : (0 : ℝ) ≤ 2 * √(∑ v : α, (w i v) ^ 2)).trans (hΔ_ge i hi))
    (fun i hi hwi ↦ by linarith [hΔ_ge i hi, Real.sqrt_pos.mpr hwi]) ?_
  linarith [sum_weighted_gauge_eq_ten_mul_sum_exp Finset.univ C w Δ hΔ_ge]

/-- **`Finset`-supported weighted full entropy partial-coloring theorem** (no `[Fintype α]`
required): for any finite subset $X : \mathrm{Finset}\,\alpha$, finite constraint family
$C : \mathrm{Finset}\,\iota$, weights $w : \iota \to \alpha \to \mathbb{R}$, and thresholds
$\Delta : \iota \to \mathbb{R}$ with $\Delta_i \ge 0$ for all $i \in C$, $\Delta_i > 0$ whenever
$\sum_{v \in X} w_{i,v}^2 > 0$, and
$\sum_{i \in C,\, \sum_{v \in X} w_{i,v}^2 > 0} g\bigl(\Delta_i / \sqrt{\sum_{v \in X}
w_{i,v}^2}\bigr) \le |X| / 5$, there exists a partial sign vector $\chi : \alpha \to \mathbb{R}$
vanishing outside $X$ with $\sum_{v \in X} |\chi_v| \ge |X| / 10$ and
$|\mathrm{weightedSum}\,X\,(w\,i)\,\chi| \le \Delta_i$ for all $i \in C$. -/
theorem exists_weighted_partial_coloring_on_finset_of_sum_gauge_le (X : Finset α) (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hΔ_nonneg : ∀ i ∈ C, 0 ≤ Δ i)
    (hΔ_pos : ∀ i ∈ C, 0 < ∑ v ∈ X, (w i v) ^ 2 → 0 < Δ i)
    (hsum : (∑ i ∈ C with 0 < ∑ v ∈ X, (w i v) ^ 2,
        partialColoringGauge (Δ i / √(∑ v ∈ X, (w i v) ^ 2))) ≤ (X.card : ℝ) / 5) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ X, χ v = 0) ∧
      (X.card : ℝ) / 10 ≤ ∑ v ∈ X, |χ v| ∧
      ∀ i ∈ C, |weightedSum X (w i) χ| ≤ Δ i := by
  let w_sub : ι → X → ℝ := fun i x ↦ w i x.val
  have hsq_eq : ∀ i : ι, (∑ x : X, (w_sub i x) ^ 2) = ∑ v ∈ X, (w i v) ^ 2 := fun i ↦ by
    rw [Finset.univ_eq_attach]; exact Finset.sum_attach X (fun v ↦ (w i v) ^ 2)
  have hΔ_pos_sub : ∀ i ∈ C, 0 < ∑ x : X, (w_sub i x) ^ 2 → 0 < Δ i := fun i hi hw ↦
    hΔ_pos i hi (hsq_eq i ▸ hw)
  have hsum_sub : (∑ i ∈ C with 0 < ∑ x : X, (w_sub i x) ^ 2,
      partialColoringGauge (Δ i / √(∑ x : X, (w_sub i x) ^ 2))) ≤ (Fintype.card X : ℝ) / 5 := by
    simp_rw [hsq_eq, Fintype.card_coe]; exact hsum
  obtain ⟨χ₀, hχ₀, hmass₀, hdisc₀⟩ :=
    exists_weighted_partial_coloring_of_sum_gauge_le C w_sub Δ hΔ_nonneg hΔ_pos_sub hsum_sub
  let χ : α → ℝ := extendFromSet (X : Set α) χ₀ 0
  refine ⟨χ, isPartialSignVector_extendFromSet_zero hχ₀,
    fun v hvX ↦ extendFromSet_of_notMem χ₀ 0 (by simpa using hvX), ?_, fun i hiC ↦ ?_⟩
  · have hmass_eq : ∑ v ∈ X, |χ v| = ∑ x : X, |χ₀ x| := by
      rw [← Finset.sum_attach X, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [χ]; rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr x.property)]; rfl
    rw [hmass_eq]; simpa only [Fintype.card_coe] using hmass₀
  · have hsum_X : weightedSum X (w i) χ = weightedSum Finset.univ (w_sub i) χ₀ := by
      rw [weightedSum_apply, weightedSum_apply, ← Finset.sum_attach X, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [w_sub, χ]; rw [extendFromSet_of_mem χ₀ 0 (Finset.mem_coe.mpr x.property)]; rfl
    rw [hsum_X]; exact hdisc₀ i hiC

/-- **`Finset`-supported weighted large-deviation partial-coloring theorem** (no `[Fintype α]`
required): if every $i \in C$ satisfies $\Delta_i \ge 2\sqrt{\sum_{v \in X} w_{i,v}^2}$ and
$\sum_{i \in C,\, \sum_{v \in X} w_{i,v}^2 > 0} \exp\bigl(-\Delta_i^2 / (4 \sum_{v \in X}
w_{i,v}^2)\bigr) \le |X| / 50$, then there exists a partial sign vector $\chi : \alpha \to
\mathbb{R}$ vanishing outside $X$ with $\sum_{v \in X} |\chi_v| \ge |X| / 10$ and
$|\mathrm{weightedSum}\,X\,(w\,i)\,\chi| \le \Delta_i$ for all $i \in C$. -/
theorem exists_weighted_partial_coloring_on_finset_of_sum_exp_le (X : Finset α) (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hΔ_ge : ∀ i ∈ C, 2 * √(∑ v ∈ X, (w i v) ^ 2) ≤ Δ i)
    (hsum : (∑ i ∈ C with 0 < ∑ v ∈ X, (w i v) ^ 2,
        Real.exp (-(Δ i) ^ 2 / (4 * ∑ v ∈ X, (w i v) ^ 2))) ≤ (X.card : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ X, χ v = 0) ∧
      (X.card : ℝ) / 10 ≤ ∑ v ∈ X, |χ v| ∧
      ∀ i ∈ C, |weightedSum X (w i) χ| ≤ Δ i := by
  refine exists_weighted_partial_coloring_on_finset_of_sum_gauge_le X C w Δ
    (fun i hi ↦ (by positivity : (0 : ℝ) ≤ 2 * √(∑ v ∈ X, (w i v) ^ 2)).trans (hΔ_ge i hi))
    (fun i hi hwi ↦ by linarith [hΔ_ge i hi, Real.sqrt_pos.mpr hwi]) ?_
  linarith [sum_weighted_gauge_eq_ten_mul_sum_exp X C w Δ hΔ_ge]

/-- **Bounded-weight `Finset` partial-coloring theorem**: if $|w_{i,v}| \le 1$ for all $i \in C$
and $v \in X$, $\Delta_i \ge 2\sqrt{|X|}$ for all $i \in C$, and
$\sum_{i \in C} \exp\bigl(-\Delta_i^2 / (4|X|)\bigr) \le |X| / 50$, then there exists a partial
sign vector $\chi : \alpha \to \mathbb{R}$ vanishing outside $X$ with
$\sum_{v \in X} |\chi_v| \ge |X| / 10$ and $|\mathrm{weightedSum}\,X\,(w\,i)\,\chi| \le \Delta_i$
for all $i \in C$. -/
theorem exists_weighted_partial_coloring_on_finset_of_abs_le_one (X : Finset α) (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hw : ∀ i ∈ C, ∀ v ∈ X, |w i v| ≤ 1)
    (hΔ_ge : ∀ i ∈ C, 2 * √(X.card : ℝ) ≤ Δ i)
    (hsum : (∑ i ∈ C, Real.exp (-(Δ i) ^ 2 / (4 * (X.card : ℝ)))) ≤ (X.card : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ X, χ v = 0) ∧
      (X.card : ℝ) / 10 ≤ ∑ v ∈ X, |χ v| ∧
      ∀ i ∈ C, |weightedSum X (w i) χ| ≤ Δ i := by
  have hw2_le : ∀ i ∈ C, ∑ v ∈ X, (w i v) ^ 2 ≤ (X.card : ℝ) := fun i hi ↦ by
    calc ∑ v ∈ X, (w i v) ^ 2
        ≤ ∑ _v ∈ X, (1 : ℝ) := Finset.sum_le_sum fun v hv ↦ by
          have := abs_le.mp (hw i hi v hv); nlinarith
      _ = (X.card : ℝ) := by simp
  refine exists_weighted_partial_coloring_on_finset_of_sum_exp_le X C w Δ
    (fun i hi ↦ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw2_le i hi)) zero_le_two).trans
      (hΔ_ge i hi)) ?_
  refine ((Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C)
      fun _ _ _ ↦ (Real.exp_pos _).le)).trans hsum
  obtain ⟨hiC, hwi_pos⟩ := Finset.mem_filter.mp hi
  have hw_card := hw2_le i hiC
  refine Real.exp_le_exp.mpr ?_
  have hdiv_le : (Δ i) ^ 2 / (4 * (X.card : ℝ)) ≤ (Δ i) ^ 2 / (4 * ∑ v ∈ X, (w i v) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith [neg_div (4 * ∑ v ∈ X, (w i v) ^ 2) ((Δ i) ^ 2),
    neg_div (4 * (X.card : ℝ)) ((Δ i) ^ 2)]

/-- **Bounded-weight `[Fintype α]` partial-coloring theorem**: if $|w_{i,v}| \le 1$ for all
$i \in C$ and $v \in \alpha$, $\Delta_i \ge 2\sqrt{|\alpha|}$ for all $i \in C$, and
$\sum_{i \in C} \exp\bigl(-\Delta_i^2 / (4|\alpha|)\bigr) \le |\alpha| / 50$, then there exists a
partial sign vector $\chi : \alpha \to \mathbb{R}$ with $\sum_{v \in \alpha} |\chi_v| \ge
|\alpha| / 10$ and $|\mathrm{weightedSum}\,\mathrm{univ}\,(w\,i)\,\chi| \le \Delta_i$ for all
$i \in C$. -/
theorem exists_weighted_partial_coloring_of_abs_le_one [Fintype α] (C : Finset ι)
    (w : ι → α → ℝ) (Δ : ι → ℝ) (hw : ∀ i ∈ C, ∀ v : α, |w i v| ≤ 1)
    (hΔ_ge : ∀ i ∈ C, 2 * √(Fintype.card α : ℝ) ≤ Δ i)
    (hsum : (∑ i ∈ C, Real.exp (-(Δ i) ^ 2 / (4 * (Fintype.card α : ℝ)))) ≤
      (Fintype.card α : ℝ) / 50) :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧
      (Fintype.card α : ℝ) / 10 ≤ ∑ v : α, |χ v| ∧
      ∀ i ∈ C, |weightedSum Finset.univ (w i) χ| ≤ Δ i := by
  obtain ⟨χ, hχ, _, hmass, hdisc⟩ := exists_weighted_partial_coloring_on_finset_of_abs_le_one
    (Finset.univ : Finset α) C w Δ (fun i hi v _ ↦ hw i hi v)
    (by simpa only [Finset.card_univ] using hΔ_ge) (by simpa only [Finset.card_univ] using hsum)
  exact ⟨χ, hχ, hmass, hdisc⟩

end WeightedPartialColoring

/-! ### Section 4: Iterated Weighted Partial-to-Full Coloring Combinators -/

section IteratedWeightedColoring

variable {α ι : Type*}

/-- **Strong-induction iterated weighted partial-to-full coloring upgrade**: if $0 < \gamma$,
$\delta : \mathbb{N} \to \mathbb{R}$, and every nonempty finite subset $Y \subseteq X$ admits a
partial sign vector $\chi$ supported on $Y$ coloring at least $\gamma |Y|$ elements of $Y$ with
$|\mathrm{weightedSum}\,Y\,(w\,i)\,\chi| \le \delta(|Y|)$ for all $i \in I$, then $X$ admits a
full subset sign vector `IsSignVectorOn (X : Set α) χ` across $k$ geometric stages of sizes
$1 \le m_j \le |X|$ with $m_0 = |X|$ (when $0 < k$), $m_{j+1} \le (1 - \gamma) m_j$, and
$|\mathrm{weightedSum}\,X\,(w\,i)\,\chi| \le \sum_{j < k} \delta(m_j)$ for all $i \in I$. -/
theorem exists_isSignVectorOn_of_weighted_partial_coloring {X : Finset α} {I : Set ι}
    {w : ι → α → ℝ} {γ : ℝ} (hγ : 0 < γ) {δ : ℕ → ℝ}
    (hstep : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ Y, χ v = 0) ∧
        γ * (Y.card : ℝ) ≤ ∑ v ∈ Y, |χ v| ∧
        ∀ i ∈ I, |weightedSum Y (w i) χ| ≤ δ Y.card) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ X.card) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ = X.card) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      IsSignVectorOn (X : Set α) χ ∧
      ∀ i ∈ I, |weightedSum X (w i) χ| ≤ ∑ j : Fin k, δ (m j) := by
  classical
  have hmain : ∀ n : ℕ, ∀ Y : Finset α, Y.card = n → Y ⊆ X →
      ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
        (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ Y.card) ∧ (∀ h0 : 0 < k, m ⟨0, h0⟩ = Y.card) ∧
        (∀ j : ℕ, ∀ hj : j + 1 < k,
          (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
        IsSignVectorOn (Y : Set α) χ ∧
        ∀ i ∈ I, |weightedSum Y (w i) χ| ≤ ∑ j : Fin k, δ (m j) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hcard hYX
      by_cases hY : Y.Nonempty
      · obtain ⟨χ₀, hχ₀, hsupp₀, hmass₀, hdisc₀⟩ := hstep Y hYX hY
        let Z : Finset α := Y.filter fun v ↦ χ₀ v = 0
        have hZY : Z ⊆ Y := Finset.filter_subset _ _
        let S : Finset α := Y.filter fun v ↦ χ₀ v ≠ 0
        have hcard_part : Z.card + S.card = Y.card := Finset.card_filter_add_card_filter_not _
        have hS_mass : γ * (Y.card : ℝ) ≤ (S.card : ℝ) := by
          simpa only [S, hχ₀.sum_abs_eq_card_filter Y] using hmass₀
        have hSpos : 0 < S.card := Nat.cast_pos.mp
          ((mul_pos hγ (Nat.cast_pos.mpr hY.card_pos)).trans_le hS_mass)
        have hZ_geom : (Z.card : ℝ) ≤ (1 - γ) * (Y.card : ℝ) := by
          have hsum_real : (Z.card : ℝ) + (S.card : ℝ) = (Y.card : ℝ) := by
            exact_mod_cast hcard_part
          linarith
        obtain ⟨k', m', χ', hm'_bounds, hm'0, hm'_geom, hχ', hdisc'⟩ :=
          ih Z.card (by omega) Z rfl (hZY.trans hYX)
        refine ⟨k' + 1, Fin.cons Y.card m', χ₀ + χ', ?_, fun _ ↦ by simp, ?_, ?_, ?_⟩
        · exact Fin.cases ⟨hY.card_pos, le_rfl⟩ fun r ↦
            ⟨(hm'_bounds r).1, (hm'_bounds r).2.trans (Finset.card_le_card hZY)⟩
        · intro j hj
          cases j with
          | zero =>
            have hk' : 0 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨1, hj⟩ = m' ⟨0, hk'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨0, hk'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨0, Nat.lt_of_succ_lt hj⟩ =
                Y.card := rfl
            rw [hcons1, hcons0, hm'0 hk']; exact hZ_geom
          | succ j' =>
            have hj' : j' + 1 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1 + 1, hj⟩ = m' ⟨j' + 1, hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, hj'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, Nat.lt_of_succ_lt hj⟩ =
                m' ⟨j', Nat.lt_of_succ_lt hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j', Nat.lt_of_succ_lt hj'⟩
            rw [hcons1, hcons0]; exact hm'_geom j' hj'
        · rw [isSignVectorOn_iff] at hχ' ⊢
          refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · have hvY : v ∈ Y := Finset.mem_coe.mp hv
            by_cases hv0 : χ₀ v = 0
            · have hvZ : v ∈ (Z : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hvY, hv0⟩)
              simpa only [Pi.add_apply, hv0, zero_add] using hχ'.1 v hvZ
            · have hχ'0 : χ' v = 0 := hχ'.2 v (by simp [Z, hv0])
              rcases isPartialSignVector_iff.mp hχ₀ v with h1 | h0 | hm1
              · exact Or.inl (by simp [Pi.add_apply, h1, hχ'0])
              · exact absurd h0 hv0
              · exact Or.inr (by simp [Pi.add_apply, hm1, hχ'0])
          · have hvY : v ∉ Y := fun h ↦ hv (Finset.mem_coe.mpr h)
            have hvZ : v ∉ (Z : Set α) := fun h ↦ hvY (hZY (Finset.mem_coe.mp h))
            simp only [Pi.add_apply, hsupp₀ v hvY, hχ'.2 v hvZ, add_zero]
        · intro i hi; rw [Fin.sum_univ_succ]
          have hsub_Z : weightedSum Y (w i) χ' = weightedSum Z (w i) χ' :=
            weightedSum_subset_of_eq_zero hZY (w i) fun v _ hvnotZ ↦
              (isSignVectorOn_iff.mp hχ').2 v (by simpa using hvnotZ)
          calc |weightedSum Y (w i) (χ₀ + χ')|
              = |weightedSum Y (w i) χ₀ + weightedSum Z (w i) χ'| := by rw [weightedSum_add, hsub_Z]
            _ ≤ |weightedSum Y (w i) χ₀| + |weightedSum Z (w i) χ'| := abs_add_le _ _
            _ ≤ δ Y.card + ∑ r : Fin k', δ (m' r) := add_le_add (hdisc₀ i hi) (hdisc' i hi)
      · rw [Finset.not_nonempty_iff_eq_empty] at hY; subst hY
        refine ⟨0, Fin.elim0, 0, fun j ↦ j.elim0, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0),
          fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_, fun _ _ ↦ ?_⟩
        · simp only [Finset.coe_empty, isSignVectorOn_empty_iff]
        · simp only [weightedSum_empty, abs_zero, Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  exact hmain X.card X rfl Finset.Subset.rfl

/-- Global `[Fintype α]` specialization of `exists_isSignVectorOn_of_weighted_partial_coloring`,
producing a global sign vector `IsSignVector χ` on $\alpha$. -/
theorem exists_isSignVector_of_weighted_partial_coloring [Fintype α] {I : Set ι}
    {w : ι → α → ℝ} {γ : ℝ} (hγ : 0 < γ) {δ : ℕ → ℝ}
    (hstep : ∀ Y : Finset α, Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ Y, χ v = 0) ∧
        γ * (Y.card : ℝ) ≤ ∑ v ∈ Y, |χ v| ∧
        ∀ i ∈ I, |weightedSum Y (w i) χ| ≤ δ Y.card) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ Fintype.card α) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ = Fintype.card α) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      IsSignVector χ ∧
      ∀ i ∈ I, |weightedSum Finset.univ (w i) χ| ≤ ∑ j : Fin k, δ (m j) := by
  obtain ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc⟩ :=
    exists_isSignVectorOn_of_weighted_partial_coloring (X := (Finset.univ : Finset α)) hγ
      (fun Y _ hY ↦ hstep Y hY)
  rw [Finset.coe_univ, isSignVectorOn_univ_iff] at hχ
  simpa only [Finset.card_univ] using ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc⟩

end IteratedWeightedColoring

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on $\mathrm{Fin}\,2$ (large-deviation branch): for inhomogeneous fractional
weights $(3/5, 4/5)$ in $(0, 1)$ (satisfying $(3/5)^2 + (4/5)^2 = 1$) at threshold $\Delta = 2$,
the weighted discrepancy bucket map has empirical Shannon entropy at most $6 e^{-1}$. -/
lemma uniformEntropy_weightedDiscrepancyBucket_fin_two_pythagorean_le :
    uniformEntropy (fun b : Fin 2 → Bool ↦
      weightedDiscrepancyBucket (Finset.univ : Finset (Fin 2))
        (fun v : Fin 2 ↦ if v = 0 then (3 / 5 : ℝ) else 4 / 5) 2 (signVecOfBool b)) ≤
      6 * Real.exp (-1) := by
  have hw2 : (∑ v : Fin 2, (if v = 0 then (3 / 5 : ℝ) else 4 / 5) ^ 2) = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have h := uniformEntropy_weightedDiscrepancyBucket_le (S := (Finset.univ : Finset (Fin 2)))
    (w := fun v : Fin 2 ↦ if v = 0 then (3 / 5 : ℝ) else 4 / 5)
    (by rw [hw2]; exact zero_lt_one) (Δ := 2) zero_lt_two
  rw [hw2, Real.sqrt_one, div_one, partialColoringGauge_of_two_le le_rfl] at h
  exact h.trans_eq (by ring_nf)

/-- Non-vacuity witness on $\mathrm{Fin}\,2$ (small-deviation branch): for inhomogeneous fractional
weights $(3/5, 4/5)$ in $(0, 1)$ at threshold $\Delta = 1$ ($\lambda = 1 \in (0, 2)$), the weighted
discrepancy bucket map has empirical Shannon entropy at most $6 \log 3$. -/
lemma uniformEntropy_weightedDiscrepancyBucket_fin_two_small_scale_le :
    uniformEntropy (fun b : Fin 2 → Bool ↦
      weightedDiscrepancyBucket (Finset.univ : Finset (Fin 2))
        (fun v : Fin 2 ↦ if v = 0 then (3 / 5 : ℝ) else 4 / 5) 1 (signVecOfBool b)) ≤
      6 * Real.log 3 := by
  have hw2 : (∑ v : Fin 2, (if v = 0 then (3 / 5 : ℝ) else 4 / 5) ^ 2) = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have h := uniformEntropy_weightedDiscrepancyBucket_le (S := (Finset.univ : Finset (Fin 2)))
    (w := fun v : Fin 2 ↦ if v = 0 then (3 / 5 : ℝ) else 4 / 5)
    (by rw [hw2]; exact zero_lt_one) (Δ := 1) zero_lt_one
  rw [hw2, Real.sqrt_one, div_one,
    partialColoringGauge_of_pos_of_lt_two zero_lt_one one_lt_two] at h
  exact h.trans_eq (by norm_num; ring)

/-- Sharpness witness on $\mathrm{Fin}\,2$: for inhomogeneous weights $(3/5, 4/5)$, every full sign
vector $\varepsilon \in \{-1, 1\}^{\mathrm{Fin}\,2}$ has weighted sum magnitude at least $1 / 5$.
-/
lemma one_fifth_le_abs_weightedSum_fin_two_pythagorean {ε : Fin 2 → ℝ} (hε : IsSignVector ε) :
    (1 / 5 : ℝ) ≤ |weightedSum (Finset.univ : Finset (Fin 2))
      (fun v : Fin 2 ↦ if v = 0 then (3 / 5 : ℝ) else 4 / 5) ε| := by
  rw [weightedSum_apply, Fin.sum_univ_two]
  rcases isSignVector_iff.mp hε 0 with h0 | h0 <;>
    rcases isSignVector_iff.mp hε 1 with h1 | h1 <;> norm_num [h0, h1]

private lemma exp_neg_four_lt_one_fiftieth : Real.exp (-4) < (1 / 50 : ℝ) := by
  have hgt : (50 : ℝ) < Real.exp 4 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (27 / 10 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he1 (by positivity) (by decide)
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith [show (50 : ℝ) < (27 / 10 : ℝ) ^ 4 by norm_num]
  simpa only [Real.exp_neg, one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 50) hgt

/-- Non-vacuity witness on $\mathrm{Fin}\,10$:
`exists_weighted_partial_coloring_on_finset_of_sum_exp_le` simultaneously balances constant weights
$1/2 < 1$ at threshold $2\sqrt{10}$ (strictly below the unweighted $4\sqrt{10}$ scale),
inhomogeneous weights in $\{3/5, 4/5\}$ at threshold $4\sqrt{5}$, and a zero-weight row at
threshold $\Delta = 0$. -/
lemma exists_weighted_partial_coloring_fin_ten_fractional :
    ∃ χ : Fin 10 → ℝ, IsPartialSignVector χ ∧ 1 ≤ ∑ v : Fin 10, |χ v| ∧
      |weightedSum Finset.univ (fun _ ↦ (1 / 2 : ℝ)) χ| ≤ 2 * √10 ∧
      |weightedSum Finset.univ (fun v : Fin 10 ↦ if v.val < 5 then (3 / 5 : ℝ) else 4 / 5) χ| ≤
        4 * √5 ∧
      weightedSum Finset.univ 0 χ = 0 := by
  let w : Fin 3 → Fin 10 → ℝ := fun i v ↦
    if i = 0 then 1 / 2 else if i = 1 then (if v.val < 5 then 3 / 5 else 4 / 5) else 0
  let Δ : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 * √10 else if i = 1 then 4 * √5 else 0
  have hw0 : (∑ v : Fin 10, (w 0 v) ^ 2) = 5 / 2 := by simp only [w, ↓reduceIte]; norm_num
  have hw1 : (∑ v : Fin 10, (w 1 v) ^ 2) = 5 := by
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [w, h10, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k < 5 then (3 / 5 : ℝ) else 4 / 5) ^ 2) 10]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hw2 : (∑ v : Fin 10, (w 2 v) ^ 2) = 0 := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [w, h20, h21]
  have hΔ_ge : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      2 * √(∑ v ∈ (Finset.univ : Finset (Fin 10)), (w i v) ^ 2) ≤ Δ i := by
    intro i _; fin_cases i
    · change 2 * √(∑ v : Fin 10, (w 0 v) ^ 2) ≤ Δ 0
      rw [hw0]; simp only [Δ, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) zero_le_two
    · change 2 * √(∑ v : Fin 10, (w 1 v) ^ 2) ≤ Δ 1
      rw [hw1]; have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [Δ, h10, ↓reduceIte]; linarith [Real.sqrt_nonneg 5]
    · change 2 * √(∑ v : Fin 10, (w 2 v) ^ 2) ≤ Δ 2
      rw [hw2]; have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp [Δ, h20, h21]
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin 3)) with
          0 < ∑ v ∈ (Finset.univ : Finset (Fin 10)), (w i v) ^ 2,
        Real.exp (-(Δ i) ^ 2 / (4 * ∑ v ∈ (Finset.univ : Finset (Fin 10)), (w i v) ^ 2))) ≤
      ((Finset.univ : Finset (Fin 10)).card : ℝ) / 50 := by
    have hsub : ((Finset.univ : Finset (Fin 3)).filter
        fun i ↦ 0 < ∑ v ∈ (Finset.univ : Finset (Fin 10)), (w i v) ^ 2) ⊆ {0, 1} := by
      intro i hi; have hpos := (Finset.mem_filter.mp hi).2
      fin_cases i
      · decide
      · decide
      · change 0 < ∑ v : Fin 10, (w 2 v) ^ 2 at hpos
        rw [hw2] at hpos; exact absurd hpos (lt_irrefl 0)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hw0, hw1]
    have hexp0 : -(Δ 0) ^ 2 / (4 * (5 / 2 : ℝ)) = -4 := by
      simp only [Δ, ↓reduceIte]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hexp1 : -(Δ 1) ^ 2 / (4 * (5 : ℝ)) = -4 := by
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [Δ, h10, ↓reduceIte]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcard10 : ((Finset.univ : Finset (Fin 10)).card : ℝ) = 10 := by norm_num
    rw [hexp0, hexp1, hcard10]; linarith [exp_neg_four_lt_one_fiftieth]
  obtain ⟨χ, hχ, _, hmass, hdisc⟩ := exists_weighted_partial_coloring_on_finset_of_sum_exp_le
    (Finset.univ : Finset (Fin 10)) Finset.univ w Δ hΔ_ge hsum
  have hmass1 : 1 ≤ ∑ v : Fin 10, |χ v| := by norm_num at hmass; exact hmass
  have hd0 := hdisc 0 (Finset.mem_univ 0)
  have hd1 := hdisc 1 (Finset.mem_univ 1)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [w, Δ, ↓reduceIte] at hd0
  simp only [w, Δ, h10, ↓reduceIte] at hd1
  exact ⟨χ, hχ, hmass1, hd0, hd1, weightedSum_zero_left Finset.univ χ⟩

/-- Non-vacuity witness on $\mathrm{Fin}\,10$: iterating
`exists_weighted_partial_coloring_on_finset_of_abs_le_one` via
`exists_isSignVector_of_weighted_partial_coloring` upgrades strictly fractional weights
$w_v = (v + 1) / 11 \in (0, 1)$ to a full sign vector $\chi \in \{-1, 1\}^{\mathrm{Fin}\,10}$
across geometric stage sizes $m_{j+1} \le \frac{9}{10} m_j$ with weighted discrepancy at most
$\sum_{j < k} 4\sqrt{m_j}$. -/
lemma exists_isSignVector_fin_ten_of_weighted_partial_coloring :
    ∃ (k : ℕ) (m : Fin k → ℕ) (χ : Fin 10 → ℝ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ 10) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ = 10) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (9 / 10 : ℝ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      IsSignVector χ ∧
      |weightedSum Finset.univ (fun v : Fin 10 ↦ ((v.val : ℝ) + 1) / 11) χ| ≤
        ∑ j : Fin k, 4 * √(m j : ℝ) := by
  let w : Unit → Fin 10 → ℝ := fun _ v ↦ ((v.val : ℝ) + 1) / 11
  have hstep : ∀ Y : Finset (Fin 10), Y.Nonempty →
      ∃ χ : Fin 10 → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ Y, χ v = 0) ∧
        (1 / 10 : ℝ) * (Y.card : ℝ) ≤ ∑ v ∈ Y, |χ v| ∧
        ∀ i ∈ (Set.univ : Set Unit), |weightedSum Y (w i) χ| ≤ 4 * √(Y.card : ℝ) := by
    intro Y hY
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
    have hY_ge1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY.card_pos
    obtain ⟨χ, hχ, hsupp, hmass, hdisc⟩ :=
      exists_weighted_partial_coloring_on_finset_of_abs_le_one Y ({()} : Finset Unit) w
        (fun _ ↦ 4 * √(Y.card : ℝ))
        (fun _ _ v _ ↦ by
          dsimp only [w]; rw [abs_of_nonneg (by positivity)]
          have hv : (v.val : ℝ) < 10 := by exact_mod_cast v.isLt
          linarith)
        (fun _ _ ↦ by linarith [Real.sqrt_nonneg (Y.card : ℝ)])
        (by
          rw [Finset.sum_singleton]
          have hexp : -(4 * √(Y.card : ℝ)) ^ 2 / (4 * (Y.card : ℝ)) = -4 := by
            rw [mul_pow, Real.sq_sqrt hY_pos.le]; field_simp [hY_pos.ne']
          rw [hexp]; linarith [exp_neg_four_lt_one_fiftieth])
    refine ⟨χ, hχ, hsupp, by linarith, fun i _ ↦ ?_⟩
    cases i; exact hdisc () (Finset.mem_singleton_self ())
  obtain ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc⟩ :=
    exists_isSignVector_of_weighted_partial_coloring (w := w) (I := Set.univ)
      (γ := 1 / 10) (by norm_num) (δ := fun s ↦ 4 * √(s : ℝ)) hstep
  have h1mr : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
  simp only [Fintype.card_fin, h1mr] at hm_bounds hm0 hm_geom
  exact ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc () (Set.mem_univ ())⟩

end Witnesses

end Discrepancy
