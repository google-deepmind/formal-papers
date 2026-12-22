module

public import PaperLib.MeasureTheory.Geometric.MinkowskiContent.BoxEquivalence
public import Mathlib.Topology.Instances.CantorSet

/-!
# Uniform Self-Similar Cantor Sets and Exact Minkowski Contents

This module constructs uniform self-similar Cantor sets $E_{N, r} \subseteq [0, 1]$ with $N \ge 2$
contractions of ratio $0 < r < 1 / N$ separated by uniform gaps
$s = (1 - N r) / (N - 1)$, establishes their symbolic level-interval representation and
separation properties, derives the exact $\varepsilon$-neighborhood (`Metric.cthickening`) and
Lebesgue volume formulas on every geometric shell
$\frac{s}{2} r^{k + 1} \le \varepsilon \le \frac{s}{2} r^k$, and evaluates the exact unnormalized
upper and lower $d$-dimensional Minkowski contents ($d = -\log N / \log r$) via the oscillatory
profile function on $[1, 1 / r]$, together with the classical middle-third Cantor set
specialization ($N = 2$, $r = 1 / 3$) and its identification with Mathlib's `cantorSet`.

## Main declarations

- `MeasureTheory.uniformCantorGap`, `MeasureTheory.uniformCantorDim`,
  `MeasureTheory.uniformCantorMap`, `MeasureTheory.uniformCantorLevel`,
  `MeasureTheory.uniformCantorSet`, `MeasureTheory.uniformCantorLeft`,
  `MeasureTheory.uniformCantorUpperContentUnnorm`,
  `MeasureTheory.uniformCantorLowerContentUnnorm`,
  `MeasureTheory.uniformCantorProfile`, `MeasureTheory.uniformCantorCrit`
- `MeasureTheory.uniformCantorGap_pos`, `MeasureTheory.uniformCantorDim_pos`,
  `MeasureTheory.uniformCantorDim_lt_one`, `MeasureTheory.rpow_uniformCantorDim_eq_inv_nat`,
  `MeasureTheory.natCast_mul_rpow_uniformCantorDim`
- `MeasureTheory.uniformCantorLevel_antitone`, `MeasureTheory.uniformCantorSet_subset_Icc`,
  `MeasureTheory.isClosed_uniformCantorSet`, `MeasureTheory.isCompact_uniformCantorSet`,
  `MeasureTheory.zero_mem_uniformCantorSet`, `MeasureTheory.one_mem_uniformCantorSet`,
  `MeasureTheory.nonempty_uniformCantorSet`, `MeasureTheory.uniformCantorLevel_eq_iUnion_Icc`,
  `MeasureTheory.uniformCantorLeft_mem_uniformCantorSet`,
  `MeasureTheory.uniformCantorRight_mem_uniformCantorSet`,
  `MeasureTheory.uniformCantorLeft_add_gap_le_or`,
  `MeasureTheory.uniformCantorGap_mul_pow_le_dist_of_ne`
- `MeasureTheory.cthickening_uniformCantorSet_eq`,
  `MeasureTheory.volume_cthickening_uniformCantorSet`
- `MeasureTheory.one_lt_uniformCantorCrit`, `MeasureTheory.uniformCantorCrit_lt_inv`,
  `MeasureTheory.uniformCantorLowerContentUnnorm_le_profile`,
  `MeasureTheory.uniformCantorProfile_crit`, `MeasureTheory.uniformCantorProfile_one`,
  `MeasureTheory.uniformCantorProfile_inv`,
  `MeasureTheory.uniformCantorProfile_antitoneOn`,
  `MeasureTheory.uniformCantorProfile_monotoneOn`,
  `MeasureTheory.uniformCantorProfile_le_upperContentUnnorm`,
  `MeasureTheory.uniformCantorLowerContentUnnorm_pos`,
  `MeasureTheory.uniformCantorUpperContentUnnorm_pos`,
  `MeasureTheory.uniformCantorLowerContentUnnorm_lt_upperContentUnnorm`,
  `MeasureTheory.limsup_volume_cthickening_div_uniformCantorSet`,
  `MeasureTheory.liminf_volume_cthickening_div_uniformCantorSet`
- `MeasureTheory.uniformCantorGap_two_one_third`,
  `MeasureTheory.uniformCantorDim_two_one_third`,
  `MeasureTheory.uniformCantorUpperContentUnnorm_two_one_third`,
  `MeasureTheory.uniformCantorLowerContentUnnorm_two_one_third`,
  `MeasureTheory.limsup_volume_cthickening_div_uniformCantorSet_two_one_third`,
  `MeasureTheory.liminf_volume_cthickening_div_uniformCantorSet_two_one_third`,
  `MeasureTheory.uniformCantorLevel_two_one_third_eq_preCantorSet`,
  `MeasureTheory.uniformCantorSet_two_one_third_eq_cantorSet`
- `MeasureTheory.upperMinkowskiContent_uniformCantorSet`,
  `MeasureTheory.lowerMinkowskiContent_uniformCantorSet`,
  `MeasureTheory.isMinkowskiNonDegenerate_uniformCantorSet`,
  `MeasureTheory.upperBoxDim_uniformCantorSet`, `MeasureTheory.lowerBoxDim_uniformCantorSet`,
  `MeasureTheory.upperMinkowskiContent_uniformCantorSet_two_one_third`,
  `MeasureTheory.lowerMinkowskiContent_uniformCantorSet_two_one_third`

## References

* Siniša Miličić, *Box counting dimensions of generalised fractal nests*, arXiv:1802.00870
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal Topology

section Definitions

/-- The uniform gap length $s = (1 - N r) / (N - 1)$ between consecutive level-$1$ intervals of
a uniform self-similar Cantor set with $N$ branches of contraction ratio $r$. -/
noncomputable def uniformCantorGap (N : ℕ) (r : ℝ) : ℝ :=
  (1 - (N : ℝ) * r) / ((N : ℝ) - 1)

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorGap`. -/
lemma uniformCantorGap_def (N : ℕ) (r : ℝ) :
    uniformCantorGap N r = (1 - (N : ℝ) * r) / ((N : ℝ) - 1) := rfl

/-- The similarity (Minkowski) dimension $d = -\log N / \log r$ of the uniform self-similar Cantor
set with $N$ branches of ratio $r$. -/
noncomputable def uniformCantorDim (N : ℕ) (r : ℝ) : ℝ :=
  -Real.log (N : ℝ) / Real.log r

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorDim`. -/
lemma uniformCantorDim_def (N : ℕ) (r : ℝ) :
    uniformCantorDim N r = -Real.log (N : ℝ) / Real.log r := rfl

/-- The $j$-th affine similarity map $x \mapsto r x + j (r + s)$ generating the uniform
self-similar Cantor set. -/
noncomputable def uniformCantorMap (N : ℕ) (r : ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  r * x + (j : ℝ) * (r + uniformCantorGap N r)

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorMap`. -/
lemma uniformCantorMap_def (N : ℕ) (r : ℝ) (j : Fin N) :
    uniformCantorMap N r j = fun x ↦ r * x + (j : ℝ) * (r + uniformCantorGap N r) := rfl

/-- Pointwise evaluation formula for `MeasureTheory.uniformCantorMap`. -/
@[simp, grind =]
lemma uniformCantorMap_apply (N : ℕ) (r : ℝ) (j : Fin N) (x : ℝ) :
    uniformCantorMap N r j x = r * x + (j : ℝ) * (r + uniformCantorGap N r) := rfl

/-- The level-$k$ compact approximation of the uniform self-similar Cantor set, obtained by
iterating the $N$ similarities starting from $[0, 1]$. -/
noncomputable def uniformCantorLevel (N : ℕ) (r : ℝ) : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | k + 1 => ⋃ j : Fin N, uniformCantorMap N r j '' uniformCantorLevel N r k

/-- Level-$0$ evaluation of `MeasureTheory.uniformCantorLevel`. -/
@[simp, grind =]
lemma uniformCantorLevel_zero (N : ℕ) (r : ℝ) :
    uniformCantorLevel N r 0 = Set.Icc 0 1 := rfl

/-- Successor-level evaluation of `MeasureTheory.uniformCantorLevel`. -/
@[simp, grind =]
lemma uniformCantorLevel_succ (N : ℕ) (r : ℝ) (k : ℕ) :
    uniformCantorLevel N r (k + 1) =
      ⋃ j : Fin N, uniformCantorMap N r j '' uniformCantorLevel N r k := rfl

/-- The uniform self-similar Cantor set $\bigcap_{k : \mathbb{N}} E_k$ on $[0, 1]$ with $N$
branches of contraction ratio $r$. -/
noncomputable def uniformCantorSet (N : ℕ) (r : ℝ) : Set ℝ :=
  ⋂ k : ℕ, uniformCantorLevel N r k

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorSet`. -/
lemma uniformCantorSet_def (N : ℕ) (r : ℝ) :
    uniformCantorSet N r = ⋂ k : ℕ, uniformCantorLevel N r k := rfl

/-- Membership characterization of `MeasureTheory.uniformCantorSet`. -/
@[simp, grind =]
lemma mem_uniformCantorSet_iff (N : ℕ) (r x : ℝ) :
    x ∈ uniformCantorSet N r ↔ ∀ k : ℕ, x ∈ uniformCantorLevel N r k := by
  simp [uniformCantorSet_def]

/-- The exact unnormalized upper $d$-dimensional Minkowski content of the uniform self-similar
Cantor set. -/
noncomputable def uniformCantorUpperContentUnnorm (N : ℕ) (r : ℝ) : ℝ :=
  2 * (N : ℝ) * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (1 - r) /
    (1 - (N : ℝ) * r)

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorUpperContentUnnorm`. -/
lemma uniformCantorUpperContentUnnorm_def (N : ℕ) (r : ℝ) :
    uniformCantorUpperContentUnnorm N r =
      2 * (N : ℝ) * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (1 - r) /
        (1 - (N : ℝ) * r) := rfl

/-- The exact unnormalized lower $d$-dimensional Minkowski content of the uniform self-similar
Cantor set. -/
noncomputable def uniformCantorLowerContentUnnorm (N : ℕ) (r : ℝ) : ℝ :=
  2 / (1 - uniformCantorDim N r) *
    ((1 - uniformCantorDim N r) / (2 * uniformCantorDim N r)) ^ uniformCantorDim N r

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorLowerContentUnnorm`. -/
lemma uniformCantorLowerContentUnnorm_def (N : ℕ) (r : ℝ) :
    uniformCantorLowerContentUnnorm N r =
      2 / (1 - uniformCantorDim N r) *
        ((1 - uniformCantorDim N r) / (2 * uniformCantorDim N r)) ^ uniformCantorDim N r := rfl

/-- Left endpoint of the level-$k$ interval indexed by the word $w : \mathrm{Fin}\,k \to
\mathrm{Fin}\,N$. -/
noncomputable def uniformCantorLeft (N : ℕ) (r : ℝ) {k : ℕ} (w : Fin k → Fin N) : ℝ :=
  ∑ i : Fin k, (w i : ℝ) * (r + uniformCantorGap N r) * r ^ (i : ℕ)

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorLeft`. -/
lemma uniformCantorLeft_def (N : ℕ) (r : ℝ) {k : ℕ} (w : Fin k → Fin N) :
    uniformCantorLeft N r w =
      ∑ i : Fin k, (w i : ℝ) * (r + uniformCantorGap N r) * r ^ (i : ℕ) := rfl

/-- Left endpoint of the unique level-$0$ word is $0$. -/
@[simp, grind =]
lemma uniformCantorLeft_zero (N : ℕ) (r : ℝ) (w : Fin 0 → Fin N) :
    uniformCantorLeft N r w = 0 := by
  simp [uniformCantorLeft_def]

/-- Prepending a digit `j` at level $0$ applies `MeasureTheory.uniformCantorMap` to the left
endpoint. -/
@[simp, grind =]
lemma uniformCantorLeft_cons (N : ℕ) (r : ℝ) {k : ℕ} (j : Fin N) (w : Fin k → Fin N) :
    uniformCantorLeft N r (Fin.cons j w) =
      r * uniformCantorLeft N r w + (j : ℝ) * (r + uniformCantorGap N r) := by
  simp only [uniformCantorLeft_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero,
    mul_one, Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Appending a digit `j` at the end of a level-$k$ word shifts the left endpoint by
$j (r + s) r^k$. -/
lemma uniformCantorLeft_snoc (N : ℕ) (r : ℝ) {k : ℕ} (w : Fin k → Fin N) (j : Fin N) :
    uniformCantorLeft N r (Fin.snoc w j) =
      uniformCantorLeft N r w + (j : ℝ) * (r + uniformCantorGap N r) * r ^ k := by
  simp only [uniformCantorLeft_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last]

/-- The exact oscillatory profile function $g(t) = (s / 2)^{d - 1} t^{d - 1} + 2 (s / 2)^d t^d$
governing $\mathrm{vol}(\mathrm{cthickening}_\varepsilon(E)) / \varepsilon^{1 - d}$ on
$[1, 1 / r]$. -/
noncomputable def uniformCantorProfile (N : ℕ) (r t : ℝ) : ℝ :=
  (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1) +
    2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * t ^ uniformCantorDim N r

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorProfile`. -/
lemma uniformCantorProfile_def (N : ℕ) (r t : ℝ) :
    uniformCantorProfile N r t =
      (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1) +
        2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * t ^ uniformCantorDim N r := rfl

/-- The interior critical point $t^* = (1 - d) / (d s)$ minimizing
`MeasureTheory.uniformCantorProfile` on $(0, \infty)$. -/
noncomputable def uniformCantorCrit (N : ℕ) (r : ℝ) : ℝ :=
  (1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r)

/-- Explicit unfolding equation for `MeasureTheory.uniformCantorCrit`. -/
lemma uniformCantorCrit_def (N : ℕ) (r : ℝ) :
    uniformCantorCrit N r =
      (1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r) := rfl

end Definitions

section BasicProperties

private lemma one_lt_cast_real {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) < (N : ℝ) := by
  have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma natCast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 :=
  sub_pos.mpr (one_lt_cast_real hN)

private lemma r_lt_one_of_mul_lt_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hrN : (N : ℝ) * r < 1) :
    r < 1 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := one_lt_cast_real hN
  by_contra! hr1
  have : (1 : ℝ) < (N : ℝ) * r := by nlinarith
  linarith

/-- For $N \ge 2$ and $N r < 1$, the uniform gap `MeasureTheory.uniformCantorGap` is strictly
positive. -/
theorem uniformCantorGap_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hrN : (N : ℝ) * r < 1) :
    0 < uniformCantorGap N r := by
  rw [uniformCantorGap_def]
  exact div_pos (sub_pos.mpr hrN) (natCast_sub_one_pos hN)

/-- Algebraic identity $N r + (N - 1) s = 1$ for $N \ge 2$. -/
lemma natCast_mul_add_sub_one_mul_uniformCantorGap {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    (N : ℝ) * r + ((N : ℝ) - 1) * uniformCantorGap N r = 1 := by
  rw [uniformCantorGap_def, mul_div_cancel₀ _ (natCast_sub_one_pos hN).ne']
  ring

/-- Algebraic identity $r + s = (1 - r) / (N - 1)$ for $N \ge 2$. -/
lemma add_uniformCantorGap {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    r + uniformCantorGap N r = (1 - r) / ((N : ℝ) - 1) := by
  rw [uniformCantorGap_def]
  field_simp [(natCast_sub_one_pos hN).ne']
  ring

/-- Algebraic identity $1 + s = N (r + s)$ for $N \ge 2$. -/
lemma one_add_uniformCantorGap {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    1 + uniformCantorGap N r = (N : ℝ) * (r + uniformCantorGap N r) := by
  rw [uniformCantorGap_def]
  field_simp [(natCast_sub_one_pos hN).ne']
  ring

/-- For $N \ge 2$ and $0 < r < 1 / N$, the similarity dimension `MeasureTheory.uniformCantorDim`
is strictly positive. -/
theorem uniformCantorDim_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : (N : ℝ) * r < 1) :
    0 < uniformCantorDim N r := by
  rw [uniformCantorDim_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos (one_lt_cast_real hN)))
    (Real.log_neg hr0 (r_lt_one_of_mul_lt_one hN hrN))

/-- For $N \ge 2$ and $0 < r < 1 / N$, the similarity dimension `MeasureTheory.uniformCantorDim`
is strictly less than $1$. -/
theorem uniformCantorDim_lt_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : uniformCantorDim N r < 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 (r_lt_one_of_mul_lt_one hN hrN)
  have hr_lt_invN : r < 1 / (N : ℝ) := (lt_div_iff₀ hN0).mpr (by rwa [mul_comm])
  have hlog_lt : Real.log r < -Real.log (N : ℝ) := by
    simpa [one_div, Real.log_inv] using Real.log_lt_log hr0 hr_lt_invN
  rw [uniformCantorDim_def, div_lt_one_of_neg hlogr_neg]
  linarith

/-- Self-similarity scaling identity $r^d = N^{-1}$ for $d = \mathrm{uniformCantorDim}(N, r)$. -/
theorem rpow_uniformCantorDim_eq_inv_nat {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : r ^ uniformCantorDim N r = (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 (r_lt_one_of_mul_lt_one hN hrN)).ne
  rw [Real.rpow_def_of_pos hr0, uniformCantorDim_def, mul_comm, div_mul_cancel₀ _ hlogr_ne,
    Real.exp_neg, Real.exp_log hN0]

/-- Self-similarity scaling identity $N r^d = 1$ for $d = \mathrm{uniformCantorDim}(N, r)$. -/
theorem natCast_mul_rpow_uniformCantorDim {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : (N : ℝ) * r ^ uniformCantorDim N r = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := (lt_trans zero_lt_one (one_lt_cast_real hN)).ne'
  rw [rpow_uniformCantorDim_eq_inv_nat hN hr0 hrN, mul_inv_cancel₀ hN0]

private lemma uniformCantorMap_mem_Icc {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (j : Fin N) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    uniformCantorMap N r j x ∈ Set.Icc 0 1 := by
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val
  have hj_le : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hrs_pos : 0 ≤ r + uniformCantorGap N r := by linarith
  rw [Set.mem_Icc, uniformCantorMap_apply]
  refine ⟨by nlinarith [hx.1], ?_⟩
  calc
    r * x + (j : ℝ) * (r + uniformCantorGap N r)
        ≤ r * 1 + ((N : ℝ) - 1) * (r + uniformCantorGap N r) := by gcongr; exact hx.2
    _ = (N : ℝ) * r + ((N : ℝ) - 1) * uniformCantorGap N r := by ring
    _ = 1 := natCast_mul_add_sub_one_mul_uniformCantorGap hN r

/-- The level sets `MeasureTheory.uniformCantorLevel` form a decreasing sequence in $k$. -/
theorem uniformCantorLevel_antitone {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : Antitone (uniformCantorLevel N r) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    rw [uniformCantorLevel_succ, uniformCantorLevel_zero]
    exact Set.iUnion_subset fun j _ ⟨x, hx, hxj⟩ ↦
      hxj ▸ uniformCantorMap_mem_Icc hN hr0 hrN j hx
  | succ k ih =>
    rw [uniformCantorLevel_succ, uniformCantorLevel_succ]
    exact Set.iUnion_mono fun j ↦ Set.image_mono ih

/-- The Cantor set `MeasureTheory.uniformCantorSet` is contained in $[0, 1]$. -/
theorem uniformCantorSet_subset_Icc (N : ℕ) (r : ℝ) :
    uniformCantorSet N r ⊆ Set.Icc 0 1 := by
  rw [uniformCantorSet_def]
  simpa only [uniformCantorLevel_zero] using Set.iInter_subset (uniformCantorLevel N r) 0

private lemma isCompact_uniformCantorLevel (N : ℕ) (r : ℝ) (k : ℕ) :
    IsCompact (uniformCantorLevel N r k) := by
  induction k with
  | zero => rw [uniformCantorLevel_zero]; exact isCompact_Icc
  | succ k ih =>
    rw [uniformCantorLevel_succ]
    refine isCompact_iUnion fun j ↦ ih.image ?_
    rw [uniformCantorMap_def]
    fun_prop

/-- The Cantor set `MeasureTheory.uniformCantorSet` is closed in $\mathbb{R}$. -/
theorem isClosed_uniformCantorSet (N : ℕ) (r : ℝ) :
    IsClosed (uniformCantorSet N r) := by
  rw [uniformCantorSet_def]
  exact isClosed_iInter fun k ↦ (isCompact_uniformCantorLevel N r k).isClosed

/-- The Cantor set `MeasureTheory.uniformCantorSet` is compact in $\mathbb{R}$. -/
theorem isCompact_uniformCantorSet (N : ℕ) (r : ℝ) :
    IsCompact (uniformCantorSet N r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_uniformCantorSet N r)
    (uniformCantorSet_subset_Icc N r)

/-- $0$ always belongs to `MeasureTheory.uniformCantorSet` for $N \ge 2$. -/
theorem zero_mem_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    (0 : ℝ) ∈ uniformCantorSet N r := by
  rw [mem_uniformCantorSet_iff]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [uniformCantorLevel_succ, Set.mem_iUnion]
    exact ⟨⟨0, by omega⟩, 0, ih, by simp⟩

/-- $1$ always belongs to `MeasureTheory.uniformCantorSet` for $N \ge 2$. -/
theorem one_mem_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    (1 : ℝ) ∈ uniformCantorSet N r := by
  rw [mem_uniformCantorSet_iff]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [uniformCantorLevel_succ, Set.mem_iUnion]
    refine ⟨⟨N - 1, by omega⟩, 1, ih, ?_⟩
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp only [uniformCantorMap_apply, hcast, mul_one]
    linarith [natCast_mul_add_sub_one_mul_uniformCantorGap hN r]

/-- `MeasureTheory.uniformCantorSet` is nonempty for $N \ge 2$. -/
theorem nonempty_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    (uniformCantorSet N r).Nonempty :=
  ⟨0, zero_mem_uniformCantorSet hN r⟩

private lemma uniformCantorMap_image_Icc (N : ℕ) {r : ℝ} (hr0 : 0 < r) (j : Fin N)
    (a b : ℝ) :
    uniformCantorMap N r j '' Set.Icc a b =
      Set.Icc (uniformCantorMap N r j a) (uniformCantorMap N r j b) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, uniformCantorMap_apply]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxy⟩ ↦ hxy ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  refine ⟨(y - (j : ℝ) * (r + uniformCantorGap N r)) / r,
    ⟨(le_div_iff₀ hr0).mpr (by linarith), (div_le_iff₀ hr0).mpr (by linarith)⟩, ?_⟩
  field_simp [hr0.ne']
  ring

/-- Every level `MeasureTheory.uniformCantorLevel` equals the union of $N^k$ closed intervals of
length $r^k$ indexed by words $w : \mathrm{Fin}\,k \to \mathrm{Fin}\,N$. -/
theorem uniformCantorLevel_eq_iUnion_Icc (N : ℕ) {r : ℝ} (hr0 : 0 < r) (k : ℕ) :
    uniformCantorLevel N r k =
      ⋃ w : Fin k → Fin N, Set.Icc (uniformCantorLeft N r w) (uniformCantorLeft N r w + r ^ k) := by
  induction k with
  | zero =>
    ext x
    simp only [uniformCantorLevel_zero, Set.mem_iUnion, Set.mem_Icc, uniformCantorLeft_zero,
      pow_zero, zero_add]
    exact ⟨fun hx ↦ ⟨fun i ↦ Fin.elim0 i, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ k ih =>
    rw [uniformCantorLevel_succ, ih]
    ext x
    simp only [Set.mem_iUnion, Set.image_iUnion]
    constructor
    · rintro ⟨j, w, hx⟩
      rw [uniformCantorMap_image_Icc N hr0 j] at hx
      refine ⟨Fin.cons j w, ?_⟩
      simp only [Set.mem_Icc, uniformCantorLeft_cons, uniformCantorMap_apply, pow_succ'] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rintro ⟨w', hx⟩
      refine ⟨w' 0, fun i ↦ w' i.succ, ?_⟩
      rw [uniformCantorMap_image_Icc N hr0 (w' 0)]
      have hw' : Fin.cons (w' 0) (fun i ↦ w' i.succ) = w' := Fin.cons_self_tail w'
      rw [← hw'] at hx
      simp only [Set.mem_Icc, uniformCantorLeft_cons, uniformCantorMap_apply, pow_succ'] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma uniformCantorLeft_add_pow_mul_mem_uniformCantorLevel (N : ℕ) (r : ℝ)
    {k p : ℕ} (w : Fin k → Fin N) {y : ℝ} (hy : y ∈ uniformCantorLevel N r p) :
    uniformCantorLeft N r w + r ^ k * y ∈ uniformCantorLevel N r (k + p) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [Nat.succ_add, uniformCantorLevel_succ, Set.mem_iUnion]
    refine ⟨w 0, uniformCantorLeft N r (Fin.tail w) + r ^ k * y, ih _, ?_⟩
    have hcons : uniformCantorLeft N r w =
        r * uniformCantorLeft N r (Fin.tail w) + (w 0 : ℝ) * (r + uniformCantorGap N r) := by
      conv_lhs => rw [← Fin.cons_self_tail w, uniformCantorLeft_cons]
    rw [hcons, uniformCantorMap_apply, pow_succ']
    ring

/-- The left endpoint of every level-$k$ interval belongs to `MeasureTheory.uniformCantorSet`. -/
theorem uniformCantorLeft_mem_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} (w : Fin k → Fin N) :
    uniformCantorLeft N r w ∈ uniformCantorSet N r := by
  rw [mem_uniformCantorSet_iff]
  intro m
  have hmem : uniformCantorLeft N r w ∈ uniformCantorLevel N r (k + m) := by
    have h0 : (0 : ℝ) ∈ uniformCantorLevel N r m :=
      (mem_uniformCantorSet_iff N r 0).mp (zero_mem_uniformCantorSet hN r) m
    simpa using uniformCantorLeft_add_pow_mul_mem_uniformCantorLevel N r w h0
  exact uniformCantorLevel_antitone hN hr0 hrN (Nat.le_add_left m k) hmem

/-- The right endpoint of every level-$k$ interval belongs to `MeasureTheory.uniformCantorSet`. -/
theorem uniformCantorRight_mem_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} (w : Fin k → Fin N) :
    uniformCantorLeft N r w + r ^ k ∈ uniformCantorSet N r := by
  rw [mem_uniformCantorSet_iff]
  intro m
  have hmem : uniformCantorLeft N r w + r ^ k ∈ uniformCantorLevel N r (k + m) := by
    have h1 : (1 : ℝ) ∈ uniformCantorLevel N r m :=
      (mem_uniformCantorSet_iff N r 1).mp (one_mem_uniformCantorSet hN r) m
    simpa using uniformCantorLeft_add_pow_mul_mem_uniformCantorLevel N r w h1
  exact uniformCantorLevel_antitone hN hr0 hrN (Nat.le_add_left m k) hmem

private lemma uniformCantorLeft_add_gap_le_of_lt_at_zero {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} {w₁ w₂ : Fin (k + 1) → Fin N} (hlt : w₁ 0 < w₂ 0) :
    uniformCantorLeft N r w₁ + r ^ (k + 1) + uniformCantorGap N r * r ^ k ≤
      uniformCantorLeft N r w₂ := by
  let t₁ : Fin k → Fin N := fun i ↦ w₁ i.succ
  let t₂ : Fin k → Fin N := fun i ↦ w₂ i.succ
  have ht₁ : uniformCantorLeft N r t₁ + r ^ k ≤ 1 :=
    (uniformCantorSet_subset_Icc N r (uniformCantorRight_mem_uniformCantorSet hN hr0 hrN t₁)).2
  have ht₂ : 0 ≤ uniformCantorLeft N r t₂ :=
    (uniformCantorSet_subset_Icc N r (uniformCantorLeft_mem_uniformCantorSet hN hr0 hrN t₂)).1
  have hw_le : (w₁ 0 : ℝ) + 1 ≤ (w₂ 0 : ℝ) := by exact_mod_cast (hlt : (w₁ 0 : ℕ) + 1 ≤ w₂ 0)
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hrs_pos : 0 < r + uniformCantorGap N r := add_pos hr0 hs_pos
  have hrpow : r ^ k ≤ 1 := pow_le_one₀ hr0.le (r_lt_one_of_mul_lt_one hN hrN).le
  rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, uniformCantorLeft_cons,
    uniformCantorLeft_cons]
  calc
    r * uniformCantorLeft N r t₁ + (w₁ 0 : ℝ) * (r + uniformCantorGap N r) + r ^ (k + 1) +
        uniformCantorGap N r * r ^ k
        = r * (uniformCantorLeft N r t₁ + r ^ k) + (w₁ 0 : ℝ) * (r + uniformCantorGap N r) +
            uniformCantorGap N r * r ^ k := by rw [pow_succ']; ring
    _ ≤ r * 1 + (w₁ 0 : ℝ) * (r + uniformCantorGap N r) + uniformCantorGap N r * 1 := by gcongr
    _ = ((w₁ 0 : ℝ) + 1) * (r + uniformCantorGap N r) := by ring
    _ ≤ (w₂ 0 : ℝ) * (r + uniformCantorGap N r) := by gcongr
    _ ≤ r * uniformCantorLeft N r t₂ + (w₂ 0 : ℝ) * (r + uniformCantorGap N r) := by
          linarith [mul_nonneg hr0.le ht₂]

/-- Separation of distinct level-$k$ intervals ($k \ge 1$): any two distinct words
$w_1 \ne w_2 : \mathrm{Fin}\,k \to \mathrm{Fin}\,N$ produce closed intervals separated by at least
$\mathrm{uniformCantorGap}(N, r) \cdot r^{k - 1}$. -/
theorem uniformCantorLeft_add_gap_le_or {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} (hk : 1 ≤ k) {w₁ w₂ : Fin k → Fin N} (hw : w₁ ≠ w₂) :
    uniformCantorLeft N r w₁ + r ^ k + uniformCantorGap N r * r ^ (k - 1) ≤
        uniformCantorLeft N r w₂ ∨
      uniformCantorLeft N r w₂ + r ^ k + uniformCantorGap N r * r ^ (k - 1) ≤
        uniformCantorLeft N r w₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    have h0 : w₁ 0 ≠ w₂ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i; exact h)
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inl (uniformCantorLeft_add_gap_le_of_lt_at_zero hN hr0 hrN hlt)
    · exact Or.inr (uniformCantorLeft_add_gap_le_of_lt_at_zero hN hr0 hrN hgt)
  | succ m ih =>
    by_cases h0 : w₁ 0 = w₂ 0
    · have ht : Fin.tail w₁ ≠ Fin.tail w₂ := fun h ↦ hw (by
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, h])
      have ih' := ih ht
      simp only [Nat.add_one_sub_one] at ih' ⊢
      rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, uniformCantorLeft_cons,
        uniformCantorLeft_cons, h0]
      rcases ih' with h | h
      · left
        have hmul := mul_le_mul_of_nonneg_left h hr0.le
        rw [mul_add, mul_add, mul_left_comm r (uniformCantorGap N r),
          ← pow_succ', ← pow_succ'] at hmul
        linarith
      · right
        have hmul := mul_le_mul_of_nonneg_left h hr0.le
        rw [mul_add, mul_add, mul_left_comm r (uniformCantorGap N r),
          ← pow_succ', ← pow_succ'] at hmul
        linarith
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact Or.inl (uniformCantorLeft_add_gap_le_of_lt_at_zero hN hr0 hrN hlt)
      · exact Or.inr (uniformCantorLeft_add_gap_le_of_lt_at_zero hN hr0 hrN hgt)

/-- Pointwise metric separation: points in distinct level-$k$ intervals ($k \ge 1$) have distance at
least $\mathrm{uniformCantorGap}(N, r) \cdot r^{k - 1}$. -/
theorem uniformCantorGap_mul_pow_le_dist_of_ne {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} (hk : 1 ≤ k) {w₁ w₂ : Fin k → Fin N} (hw : w₁ ≠ w₂)
    {x y : ℝ} (hx : x ∈ Set.Icc (uniformCantorLeft N r w₁) (uniformCantorLeft N r w₁ + r ^ k))
    (hy : y ∈ Set.Icc (uniformCantorLeft N r w₂) (uniformCantorLeft N r w₂ + r ^ k)) :
    uniformCantorGap N r * r ^ (k - 1) ≤ dist x y := by
  rw [Real.dist_eq]
  rcases uniformCantorLeft_add_gap_le_or hN hr0 hrN hk hw with h12 | h21
  · exact (show uniformCantorGap N r * r ^ (k - 1) ≤ y - x by linarith [hx.2, hy.1]).trans
      ((neg_le_abs _).trans' (by linarith))
  · exact (show uniformCantorGap N r * r ^ (k - 1) ≤ x - y by linarith [hx.1, hy.2]).trans
      (le_abs_self _)

end BasicProperties

section ThickeningVolume

private lemma exists_gap_in_Icc_of_notMem {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hnot : ∀ j : Fin N, ¬ ((j : ℝ) * (r + uniformCantorGap N r) ≤ y ∧
      y ≤ (j : ℝ) * (r + uniformCantorGap N r) + r)) :
    ∃ j : Fin N, (j : ℕ) + 1 < N ∧
      (j : ℝ) * (r + uniformCantorGap N r) + r < y ∧
      y < ((j : ℕ) + 1 : ℝ) * (r + uniformCantorGap N r) := by
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hclaim : ∀ m : ℕ, m ≤ N →
      (∃ j : Fin N, (j : ℕ) < m ∧ (j : ℝ) * (r + uniformCantorGap N r) + r < y ∧
        y < ((j : ℕ) + 1 : ℝ) * (r + uniformCantorGap N r)) ∨
      (m : ℝ) * (r + uniformCantorGap N r) ≤ y := by
    intro m hm
    induction m with
    | zero => right; simpa using hy0
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨j, hjm, hjl, hjr⟩ | hm_le
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hjm, hjl, hjr⟩
      · let j0 : Fin N := ⟨m, hm⟩
        have hm_gt : (j0 : ℝ) * (r + uniformCantorGap N r) + r < y := by
          by_contra! hle
          exact hnot j0 ⟨hm_le, hle⟩
        rcases lt_or_ge y (((m : ℝ) + 1) * (r + uniformCantorGap N r)) with hlt | hge
        · refine Or.inl ⟨j0, Nat.lt_succ_self m, hm_gt, ?_⟩
          simpa [j0, Nat.cast_add, Nat.cast_one] using hlt
        · right; simpa [Nat.cast_add, Nat.cast_one] using hge
  rcases hclaim N le_rfl with ⟨j, _, hjl, hjr⟩ | hN_le
  · have hrs_pos : 0 < r + uniformCantorGap N r := add_pos hr0 hs_pos
    have hN1 : ((N : ℝ) - 1) * (r + uniformCantorGap N r) + r = 1 := by
      linarith [natCast_mul_add_sub_one_mul_uniformCantorGap hN r]
    have hlt_real : (j : ℝ) * (r + uniformCantorGap N r) + r <
        ((N : ℝ) - 1) * (r + uniformCantorGap N r) + r := hjl.trans_le (hy1.trans_eq hN1.symm)
    have hj_lt : (j : ℝ) + 1 < (N : ℝ) := by linarith [show (j : ℝ) < (N : ℝ) - 1 by nlinarith]
    exact ⟨j, by exact_mod_cast hj_lt, hjl, hjr⟩
  · exfalso; linarith [one_add_uniformCantorGap hN r]

private lemma dist_le_of_mem_uniformCantorLevel_Icc {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {k : ℕ} {x : ℝ} (hx : x ∈ uniformCantorLevel N r (k + 1)) :
    x ∈ Metric.cthickening (uniformCantorGap N r / 2 * r ^ (k + 1)) (uniformCantorSet N r) := by
  by_cases hall : ∀ m : ℕ, x ∈ uniformCantorLevel N r m
  · exact Metric.self_subset_cthickening _ ((mem_uniformCantorSet_iff N r x).mpr hall)
  · push Not at hall
    classical
    let m := Nat.find hall
    have hm_not : x ∉ uniformCantorLevel N r m := Nat.find_spec hall
    have hm_gt : k + 1 < m := by
      by_contra! hm_le
      exact hm_not (uniformCantorLevel_antitone hN hr0 hrN hm_le hx)
    obtain ⟨n, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hkn : k + 1 ≤ n := by omega
    have hm_not' : x ∉ uniformCantorLevel N r (n + 1) := by
      rw [← Nat.succ_eq_add_one, ← hm_eq]; exact hm_not
    have hn_mem : x ∈ uniformCantorLevel N r n := by
      by_contra hn_not
      exact (by omega : n < m).not_ge (Nat.find_min' hall hn_not)
    rw [uniformCantorLevel_eq_iUnion_Icc N hr0 n, Set.mem_iUnion] at hn_mem
    obtain ⟨u, hxu⟩ := hn_mem
    have hrn_pos : 0 < r ^ n := pow_pos hr0 n
    let y : ℝ := (x - uniformCantorLeft N r u) / r ^ n
    have hnot : ∀ j : Fin N, ¬ ((j : ℝ) * (r + uniformCantorGap N r) ≤ y ∧
        y ≤ (j : ℝ) * (r + uniformCantorGap N r) + r) := by
      intro j ⟨hj1, hj2⟩
      apply hm_not'
      rw [uniformCantorLevel_eq_iUnion_Icc N hr0 (n + 1), Set.mem_iUnion]
      refine ⟨Fin.snoc u j, ?_⟩
      rw [Set.mem_Icc, uniformCantorLeft_snoc, pow_succ']
      exact ⟨by linarith [(le_div_iff₀ hrn_pos).mp hj1], by linarith [(div_le_iff₀ hrn_pos).mp hj2]⟩
    obtain ⟨j, hj_lt, hjl, hjr⟩ := exists_gap_in_Icc_of_notMem hN hr0 hrN
      (div_nonneg (sub_nonneg.mpr hxu.1) hrn_pos.le)
      ((div_le_one hrn_pos).mpr (by linarith [hxu.2])) hnot
    let j' : Fin N := ⟨(j : ℕ) + 1, hj_lt⟩
    let p₁ : ℝ := uniformCantorLeft N r (Fin.snoc u j) + r ^ (n + 1)
    let p₂ : ℝ := uniformCantorLeft N r (Fin.snoc u j')
    have hp₁_lt : p₁ < x := by
      dsimp only [p₁]; rw [uniformCantorLeft_snoc, pow_succ']
      linarith [(lt_div_iff₀ hrn_pos).mp hjl]
    have hx_lt_p₂ : x < p₂ := by
      dsimp only [p₂]; rw [uniformCantorLeft_snoc, show (j' : ℝ) = (j : ℕ) + 1 by simp [j']]
      linarith [(div_lt_iff₀ hrn_pos).mp hjr]
    have hgap_eq : p₂ - p₁ = uniformCantorGap N r * r ^ n := by
      dsimp only [p₁, p₂]
      rw [uniformCantorLeft_snoc, uniformCantorLeft_snoc, pow_succ',
        show (j' : ℝ) = (j : ℕ) + 1 by simp [j']]
      ring
    have hgap_le : p₂ - p₁ ≤ uniformCantorGap N r * r ^ (k + 1) := by
      rw [hgap_eq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr0.le (r_lt_one_of_mul_lt_one hN hrN).le hkn)
        (uniformCantorGap_pos hN hrN).le
    rcases le_total (x - p₁) (uniformCantorGap N r / 2 * r ^ (k + 1)) with hle | hge
    · refine Metric.mem_cthickening_of_dist_le x p₁ _ _
        (uniformCantorRight_mem_uniformCantorSet hN hr0 hrN (Fin.snoc u j)) ?_
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₁_lt)]
    · refine Metric.mem_cthickening_of_dist_le x p₂ _ _
        (uniformCantorLeft_mem_uniformCantorSet hN hr0 hrN (Fin.snoc u j')) ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt_p₂), neg_sub]
      linarith

/-- Exact $\varepsilon$-sausage identity on the $(k+1)$-st shell: whenever
$\frac{s}{2} r^{k + 1} \le \varepsilon$, the closed $\varepsilon$-thickening of
`MeasureTheory.uniformCantorSet` equals the union of the $\varepsilon$-thickened level-$(k+1)$
intervals. -/
theorem cthickening_uniformCantorSet_eq {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (k : ℕ) {ε : ℝ}
    (hε : uniformCantorGap N r / 2 * r ^ (k + 1) ≤ ε) :
    Metric.cthickening ε (uniformCantorSet N r) =
      ⋃ w : Fin (k + 1) → Fin N,
        Set.Icc (uniformCantorLeft N r w - ε) (uniformCantorLeft N r w + r ^ (k + 1) + ε) := by
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hε_nonneg : 0 ≤ ε :=
    le_trans (mul_nonneg (half_pos hs_pos).le (pow_nonneg hr0.le _)) hε
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · intro hx
    rw [(isCompact_uniformCantorSet N r).cthickening_eq_biUnion_closedBall hε_nonneg,
      Set.mem_iUnion₂] at hx
    obtain ⟨y, hyE, hyx⟩ := hx
    have hy_lvl := (mem_uniformCantorSet_iff N r y).mp hyE (k + 1)
    rw [uniformCantorLevel_eq_iUnion_Icc N hr0 (k + 1), Set.mem_iUnion] at hy_lvl
    obtain ⟨w, hyw⟩ := hy_lvl
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hyx
    exact ⟨w, by linarith [hyw.1, hyx.2], by linarith [hyw.2, hyx.1]⟩
  · rintro ⟨w, hxl, hxr⟩
    rcases lt_or_ge x (uniformCantorLeft N r w) with h1 | h1
    · refine Metric.mem_cthickening_of_dist_le x (uniformCantorLeft N r w) ε _
        (uniformCantorLeft_mem_uniformCantorSet hN hr0 hrN w) ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h1), neg_sub]; linarith
    · rcases lt_or_ge (uniformCantorLeft N r w + r ^ (k + 1)) x with h2 | h2
      · refine Metric.mem_cthickening_of_dist_le x (uniformCantorLeft N r w + r ^ (k + 1)) ε _
          (uniformCantorRight_mem_uniformCantorSet hN hr0 hrN w) ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith
      · have hx_lvl : x ∈ uniformCantorLevel N r (k + 1) := by
          rw [uniformCantorLevel_eq_iUnion_Icc N hr0 (k + 1), Set.mem_iUnion]; exact ⟨w, h1, h2⟩
        exact Metric.cthickening_mono hε _ (dist_le_of_mem_uniformCantorLevel_Icc hN hr0 hrN hx_lvl)

/-- Exact Lebesgue volume of the closed $\varepsilon$-thickening of
`MeasureTheory.uniformCantorSet` on the geometric shell
$\frac{s}{2} r^{k + 1} \le \varepsilon \le \frac{s}{2} r^k$. -/
theorem volume_cthickening_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (k : ℕ) {ε : ℝ}
    (hε_lo : uniformCantorGap N r / 2 * r ^ (k + 1) ≤ ε)
    (hε_hi : ε ≤ uniformCantorGap N r / 2 * r ^ k) :
    volume (Metric.cthickening ε (uniformCantorSet N r)) =
      ENNReal.ofReal ((N : ℝ) ^ (k + 1) * (r ^ (k + 1) + 2 * ε)) := by
  let J : (Fin (k + 1) → Fin N) → Set ℝ := fun w ↦
    Set.Icc (uniformCantorLeft N r w - ε) (uniformCantorLeft N r w + r ^ (k + 1) + ε)
  have hdisj : Pairwise fun w₁ w₂ ↦ AEDisjoint volume (J w₁) (J w₂) := by
    intro w₁ w₂ hw
    rw [AEDisjoint]
    have hsep := uniformCantorLeft_add_gap_le_or hN hr0 hrN (Nat.succ_pos k) hw
    simp only [Nat.add_one_sub_one, Nat.succ_eq_add_one] at hsep
    rcases hsep with h12 | h21
    · refine measure_mono_null (fun x hx ↦ ?_) (by simp : volume {uniformCantorLeft N r w₂ - ε} = 0)
      rw [Set.mem_singleton_iff]
      linarith [hx.1.2, hx.2.1]
    · refine measure_mono_null (fun x hx ↦ ?_) (by simp : volume {uniformCantorLeft N r w₁ - ε} = 0)
      rw [Set.mem_singleton_iff]
      linarith [hx.1.1, hx.2.2]
  rw [cthickening_uniformCantorSet_eq hN hr0 hrN k hε_lo]
  change volume (⋃ w, J w) = _
  rw [measure_iUnion₀ hdisj (fun _ ↦ measurableSet_Icc.nullMeasurableSet), tsum_fintype]
  have hvol_w : ∀ w : Fin (k + 1) → Fin N, volume (J w) = ENNReal.ofReal (r ^ (k + 1) + 2 * ε) :=
    fun w ↦ by dsimp only [J]; rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hvol_w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, Nat.cast_pow,
    ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) _)]

end ThickeningVolume

section MinkowskiContent

private lemma one_sub_dim_div_dim {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    (1 - uniformCantorDim N r) / uniformCantorDim N r =
      Real.log (1 / ((N : ℝ) * r)) / Real.log (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (one_lt_cast_real hN)).ne'
  have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 (r_lt_one_of_mul_lt_one hN hrN)).ne
  rw [uniformCantorDim_def, one_div, Real.log_inv, Real.log_mul hN0.ne' hr0.ne']
  field_simp [hlogr_ne, hlogN_ne]
  ring

/-- The critical point $t^* = (1 - d) / (d s)$ satisfies $1 < t^*$. -/
theorem one_lt_uniformCantorCrit {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : 1 < uniformCantorCrit N r := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hN1 : (1 : ℝ) < (N : ℝ) := one_lt_cast_real hN
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogN_lt : Real.log (N : ℝ) < (N : ℝ) - 1 := Real.log_lt_sub_one_of_pos hN0 hN1.ne'
  let u : ℝ := (N : ℝ) * r
  have hlog_u : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos (mul_pos hN0 hr0) hrN.ne
  have h1u_lt_log : 1 - u < Real.log (1 / u) := by rw [one_div, Real.log_inv]; linarith
  have hs_lt : uniformCantorGap N r < (1 - uniformCantorDim N r) / uniformCantorDim N r := by
    rw [uniformCantorGap_def, one_sub_dim_div_dim hN hr0 hrN]
    exact (div_lt_div_of_pos_right h1u_lt_log (natCast_sub_one_pos hN)).trans
      (div_lt_div_of_pos_left (lt_trans (sub_pos.mpr hrN) h1u_lt_log) hlogN_pos hlogN_lt)
  rw [uniformCantorCrit_def, ← div_div, one_lt_div hs_pos]
  exact hs_lt

/-- The critical point $t^* = (1 - d) / (d s)$ satisfies $t^* < 1 / r$. -/
theorem uniformCantorCrit_lt_inv {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : uniformCantorCrit N r < 1 / r := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hN1 : (1 : ℝ) < (N : ℝ) := one_lt_cast_real hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog_invN : Real.log ((N : ℝ)⁻¹) < (N : ℝ)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hN0) (inv_ne_one.mpr hN1.ne')
  have hN_logN : (N : ℝ) - 1 < (N : ℝ) * Real.log (N : ℝ) := by
    rw [Real.log_inv] at hlog_invN
    have hmul := mul_lt_mul_of_pos_left hlog_invN hN0
    rw [mul_sub, mul_inv_cancel₀ hN0.ne', mul_one, mul_neg] at hmul
    linarith
  let u : ℝ := (N : ℝ) * r
  have hu_pos : 0 < u := mul_pos hN0 hr0
  have hinv_u_gt : 1 < 1 / u := one_lt_one_div hu_pos hrN
  have h1 : Real.log (1 / u) / (1 / u - 1) < 1 := (div_lt_one (sub_pos.mpr hinv_u_gt)).mpr
    (Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hinv_u_gt) hinv_u_gt.ne')
  have h2 : 1 < (N : ℝ) * Real.log (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (natCast_sub_one_pos hN)).mpr hN_logN
  have hdiv_lt : (Real.log (1 / u) / (1 / u - 1)) /
      ((N : ℝ) * Real.log (N : ℝ) / ((N : ℝ) - 1)) < 1 :=
    (div_lt_one (lt_trans zero_lt_one h2)).mpr (h1.trans h2)
  rw [uniformCantorCrit_def, ← div_div, one_sub_dim_div_dim hN hr0 hrN, uniformCantorGap_def]
  have h_eq : (Real.log (1 / u) / Real.log (N : ℝ)) / ((1 - u) / ((N : ℝ) - 1)) =
      (Real.log (1 / u) / (1 / u - 1)) /
        ((N : ℝ) * Real.log (N : ℝ) / ((N : ℝ) - 1)) * (1 / r) := by
    dsimp only [u]
    field_simp [hlogN_pos.ne', (sub_pos.mpr hrN).ne', (natCast_sub_one_pos hN).ne', hr0.ne',
      hN0.ne']
  rw [h_eq]
  exact (mul_lt_mul_of_pos_right hdiv_lt (one_div_pos.mpr hr0)).trans_eq (one_mul _)

private lemma uniformCantorProfile_amgm_geom_eq {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {t : ℝ} (ht : 0 < t) :
    (2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * t ^ uniformCantorDim N r /
        (1 - uniformCantorDim N r)) ^ (1 - uniformCantorDim N r) *
      ((uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1) /
        uniformCantorDim N r) ^ uniformCantorDim N r =
      uniformCantorLowerContentUnnorm N r := by
  let d := uniformCantorDim N r
  let s2 := uniformCantorGap N r / 2
  have hd_pos : 0 < d := uniformCantorDim_pos hN hr0 hrN
  have h1d_pos : 0 < 1 - d := sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)
  have hs2_pos : 0 < s2 := half_pos (uniformCantorGap_pos hN hrN)
  have hcancel : ∀ x : ℝ, 0 < x → (x ^ d) ^ (1 - d) * (x ^ (d - 1)) ^ d = 1 := fun x hx ↦ by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      show d * (1 - d) + (d - 1) * d = 0 by ring, Real.rpow_zero]
  have h1 : (2 * s2 ^ d * t ^ d / (1 - d)) ^ (1 - d) =
      (2 / (1 - d)) ^ (1 - d) * ((s2 ^ d) ^ (1 - d) * (t ^ d) ^ (1 - d)) := by
    rw [show 2 * s2 ^ d * t ^ d / (1 - d) = (2 / (1 - d)) * (s2 ^ d * t ^ d) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (s2 ^ (d - 1) * t ^ (d - 1) / d) ^ d =
      (1 / d) ^ d * ((s2 ^ (d - 1)) ^ d * (t ^ (d - 1)) ^ d) := by
    rw [show s2 ^ (d - 1) * t ^ (d - 1) / d = (1 / d) * (s2 ^ (d - 1) * t ^ (d - 1)) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  change (2 * s2 ^ d * t ^ d / (1 - d)) ^ (1 - d) * (s2 ^ (d - 1) * t ^ (d - 1) / d) ^ d = _
  rw [uniformCantorLowerContentUnnorm_def, h1, h2]
  calc
    (2 / (1 - d)) ^ (1 - d) * ((s2 ^ d) ^ (1 - d) * (t ^ d) ^ (1 - d)) *
        ((1 / d) ^ d * ((s2 ^ (d - 1)) ^ d * (t ^ (d - 1)) ^ d))
        = (2 / (1 - d)) ^ (1 - d) * (1 / d) ^ d *
            ((s2 ^ d) ^ (1 - d) * (s2 ^ (d - 1)) ^ d) *
            ((t ^ d) ^ (1 - d) * (t ^ (d - 1)) ^ d) := by ring
    _ = (2 / (1 - d)) / (2 / (1 - d)) ^ d * (1 / d) ^ d := by
          rw [hcancel s2 hs2_pos, hcancel t ht, mul_one, mul_one,
            Real.rpow_sub (div_pos two_pos h1d_pos), Real.rpow_one]
    _ = 2 / (1 - d) * (((1 - d) / 2) ^ d * (1 / d) ^ d) := by
          rw [div_eq_mul_inv, ← Real.inv_rpow (by positivity), inv_div]; ring
    _ = 2 / (1 - d) * ((1 - d) / (2 * d)) ^ d := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 2; ring

private lemma uniformCantorProfile_arith_eq {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (t : ℝ) :
    (1 - uniformCantorDim N r) *
        (2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * t ^ uniformCantorDim N r /
          (1 - uniformCantorDim N r)) +
      uniformCantorDim N r *
        ((uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1) /
          uniformCantorDim N r) =
      uniformCantorProfile N r t := by
  have hd_ne : uniformCantorDim N r ≠ 0 := (uniformCantorDim_pos hN hr0 hrN).ne'
  have h1d_ne : 1 - uniformCantorDim N r ≠ 0 :=
    (sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)).ne'
  rw [uniformCantorProfile_def, mul_div_cancel₀ _ h1d_ne, mul_div_cancel₀ _ hd_ne, add_comm]

/-- By the weighted AM-GM inequality with weights $1 - d$ and $d$,
`MeasureTheory.uniformCantorLowerContentUnnorm` bounds `MeasureTheory.uniformCantorProfile`
from below on $(0, \infty)$. -/
theorem uniformCantorLowerContentUnnorm_le_profile {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {t : ℝ} (ht : 0 < t) :
    uniformCantorLowerContentUnnorm N r ≤ uniformCantorProfile N r t := by
  have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
  have h1d_pos : 0 < 1 - uniformCantorDim N r := sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1d_pos.le hd_pos.le
    (by positivity : 0 ≤ 2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
      t ^ uniformCantorDim N r / (1 - uniformCantorDim N r))
    (by positivity : 0 ≤ (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
      t ^ (uniformCantorDim N r - 1) / uniformCantorDim N r)
    (by ring : (1 - uniformCantorDim N r) + uniformCantorDim N r = 1)
  rwa [uniformCantorProfile_amgm_geom_eq hN hr0 hrN ht,
    uniformCantorProfile_arith_eq hN hr0 hrN t] at hamgm

/-- At the critical point $t^*$, `MeasureTheory.uniformCantorProfile` attains
`MeasureTheory.uniformCantorLowerContentUnnorm`. -/
theorem uniformCantorProfile_crit {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    uniformCantorProfile N r (uniformCantorCrit N r) = uniformCantorLowerContentUnnorm N r := by
  have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
  have h1d_pos : 0 < 1 - uniformCantorDim N r := sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
  have ht_pos : 0 < uniformCantorCrit N r := by
    rw [uniformCantorCrit_def]; exact div_pos h1d_pos (mul_pos hd_pos hs_pos)
  rw [uniformCantorProfile_def, uniformCantorLowerContentUnnorm_def, Real.rpow_sub hs2_pos,
    Real.rpow_one, Real.rpow_sub ht_pos, Real.rpow_one, uniformCantorCrit_def]
  have h_prod : (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
      ((1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r)) ^
        uniformCantorDim N r =
      ((1 - uniformCantorDim N r) / (2 * uniformCantorDim N r)) ^ uniformCantorDim N r := by
    rw [← Real.mul_rpow hs2_pos.le (by positivity)]
    congr 1; field_simp [hs_pos.ne', hd_pos.ne']
  calc
    (uniformCantorGap N r / 2) ^ uniformCantorDim N r / (uniformCantorGap N r / 2) *
        (((1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r)) ^
          uniformCantorDim N r /
          ((1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r))) +
        2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
          ((1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r)) ^
            uniformCantorDim N r
        = (2 * uniformCantorDim N r / (1 - uniformCantorDim N r) + 2) *
            ((uniformCantorGap N r / 2) ^ uniformCantorDim N r *
              ((1 - uniformCantorDim N r) / (uniformCantorDim N r * uniformCantorGap N r)) ^
                uniformCantorDim N r) := by
          field_simp [hs_pos.ne', h1d_pos.ne']
    _ = 2 / (1 - uniformCantorDim N r) *
          ((1 - uniformCantorDim N r) / (2 * uniformCantorDim N r)) ^ uniformCantorDim N r := by
          rw [h_prod]; field_simp [h1d_pos.ne']; ring

/-- At $t = 1$, `MeasureTheory.uniformCantorProfile` equals
`MeasureTheory.uniformCantorUpperContentUnnorm`. -/
theorem uniformCantorProfile_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hrN : (N : ℝ) * r < 1) :
    uniformCantorProfile N r 1 = uniformCantorUpperContentUnnorm N r := by
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
  have h1s : 1 + uniformCantorGap N r = (N : ℝ) * (1 - r) / ((N : ℝ) - 1) := by
    rw [one_add_uniformCantorGap hN r, add_uniformCantorGap hN r]; ring
  rw [uniformCantorProfile_def, uniformCantorUpperContentUnnorm_def, Real.one_rpow, Real.one_rpow,
    mul_one, mul_one, Real.rpow_sub hs2_pos, Real.rpow_one]
  calc
    (uniformCantorGap N r / 2) ^ uniformCantorDim N r / (uniformCantorGap N r / 2) +
        2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r
        = 2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
            ((1 + uniformCantorGap N r) / uniformCantorGap N r) := by
          field_simp [hs_pos.ne']
    _ = 2 * (N : ℝ) * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (1 - r) /
          (1 - (N : ℝ) * r) := by
          rw [h1s, uniformCantorGap_def]
          field_simp [(natCast_sub_one_pos hN).ne', (sub_pos.mpr hrN).ne']

/-- At $t = 1 / r$, `MeasureTheory.uniformCantorProfile` equals
`MeasureTheory.uniformCantorUpperContentUnnorm`. -/
theorem uniformCantorProfile_inv {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    uniformCantorProfile N r (1 / r) = uniformCantorUpperContentUnnorm N r := by
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
  have hinv_d : (1 / r) ^ uniformCantorDim N r = (N : ℝ) := by
    rw [one_div, Real.inv_rpow hr0.le, rpow_uniformCantorDim_eq_inv_nat hN hr0 hrN, inv_inv]
  have hinv_d1 : (1 / r) ^ (uniformCantorDim N r - 1) = (N : ℝ) * r := by
    rw [Real.rpow_sub (one_div_pos.mpr hr0), Real.rpow_one, hinv_d, one_div, div_inv_eq_mul]
  rw [uniformCantorProfile_def, uniformCantorUpperContentUnnorm_def, hinv_d, hinv_d1,
    Real.rpow_sub hs2_pos, Real.rpow_one]
  calc
    (uniformCantorGap N r / 2) ^ uniformCantorDim N r / (uniformCantorGap N r / 2) *
        ((N : ℝ) * r) + 2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (N : ℝ)
        = 2 * (N : ℝ) * (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
            ((r + uniformCantorGap N r) / uniformCantorGap N r) := by
          field_simp [hs_pos.ne']
    _ = 2 * (N : ℝ) * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (1 - r) /
          (1 - (N : ℝ) * r) := by
          rw [add_uniformCantorGap hN r, uniformCantorGap_def]
          field_simp [(natCast_sub_one_pos hN).ne', (sub_pos.mpr hrN).ne']

private lemma uniformCantorProfile_eq_fun (N : ℕ) (r : ℝ) :
    uniformCantorProfile N r =
      (fun t ↦ (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
        t ^ (uniformCantorDim N r - 1)) +
      (fun t ↦ 2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r *
        t ^ uniformCantorDim N r) :=
  funext fun t ↦ uniformCantorProfile_def N r t

private lemma hasDerivAt_uniformCantorProfile {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (uniformCantorProfile N r)
      (uniformCantorDim N r * uniformCantorGap N r *
        (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
        t ^ (uniformCantorDim N r - 2) * (t - uniformCantorCrit N r)) t := by
  have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
  have h1 := ((Real.hasDerivAt_rpow_const (p := uniformCantorDim N r - 1)
    (Or.inl ht.ne')).const_mul ((uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1))).add
    ((Real.hasDerivAt_rpow_const (p := uniformCantorDim N r) (Or.inl ht.ne')).const_mul
      (2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r))
  rw [← uniformCantorProfile_eq_fun] at h1
  refine h1.congr_deriv ?_
  have hs_pow : (uniformCantorGap N r / 2) ^ uniformCantorDim N r =
      (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * (uniformCantorGap N r / 2) := by
    rw [← Real.rpow_add_one hs2_pos.ne', sub_add_cancel]
  have ht_pow : t ^ (uniformCantorDim N r - 1) = t ^ (uniformCantorDim N r - 2) * t := by
    rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  rw [uniformCantorCrit_def, show uniformCantorDim N r - 1 - 1 = uniformCantorDim N r - 2 by ring,
    hs_pow, ht_pow]
  field_simp [hd_pos.ne', hs_pos.ne']
  ring

private lemma continuousOn_uniformCantorProfile_Ioi (N : ℕ) (r : ℝ) :
    ContinuousOn (uniformCantorProfile N r) (Set.Ioi 0) := by
  rw [uniformCantorProfile_eq_fun]
  exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦
    Or.inl (Set.mem_Ioi.mp hx).ne')).add
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (Set.mem_Ioi.mp hx).ne'))

/-- `MeasureTheory.uniformCantorProfile` is antitone on $[1, t^*]$. -/
theorem uniformCantorProfile_antitoneOn {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    AntitoneOn (uniformCantorProfile N r) (Set.Icc 1 (uniformCantorCrit N r)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    ((continuousOn_uniformCantorProfile_Ioi N r).mono fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1)
    (f' := fun t ↦ uniformCantorDim N r * uniformCantorGap N r *
      (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
      t ^ (uniformCantorDim N r - 2) * (t - uniformCantorCrit N r))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_uniformCantorProfile hN hr0 hrN (lt_trans zero_lt_one ht.1)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
    have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
    have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
    have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.2.le)

/-- `MeasureTheory.uniformCantorProfile` is monotone on $[t^*, 1 / r]$. -/
theorem uniformCantorProfile_monotoneOn {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    MonotoneOn (uniformCantorProfile N r) (Set.Icc (uniformCantorCrit N r) (1 / r)) := by
  have h1t : 1 < uniformCantorCrit N r := one_lt_uniformCantorCrit hN hr0 hrN
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((continuousOn_uniformCantorProfile_Ioi N r).mono fun t ht ↦
      lt_of_lt_of_le (lt_trans zero_lt_one h1t) ht.1)
    (f' := fun t ↦ uniformCantorDim N r * uniformCantorGap N r *
      (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
      t ^ (uniformCantorDim N r - 2) * (t - uniformCantorCrit N r))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_uniformCantorProfile hN hr0 hrN
      (lt_trans (lt_trans zero_lt_one h1t) ht.1)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
    have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
    have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
    have ht_pos : 0 < t := lt_trans (lt_trans zero_lt_one h1t) ht.1
    have hnonneg : 0 ≤ t - uniformCantorCrit N r := sub_nonneg.mpr ht.1.le
    positivity

/-- On $[1, 1 / r]$, `MeasureTheory.uniformCantorProfile` is bounded above by
`MeasureTheory.uniformCantorUpperContentUnnorm`. -/
theorem uniformCantorProfile_le_upperContentUnnorm {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {t : ℝ} (ht : t ∈ Set.Icc 1 (1 / r)) :
    uniformCantorProfile N r t ≤ uniformCantorUpperContentUnnorm N r := by
  rcases le_total t (uniformCantorCrit N r) with hle | hge
  · exact (uniformCantorProfile_antitoneOn hN hr0 hrN
      ⟨le_rfl, (one_lt_uniformCantorCrit hN hr0 hrN).le⟩ ⟨ht.1, hle⟩ ht.1).trans_eq
      (uniformCantorProfile_one hN hrN)
  · exact (uniformCantorProfile_monotoneOn hN hr0 hrN
      ⟨hge, ht.2⟩ ⟨(uniformCantorCrit_lt_inv hN hr0 hrN).le, le_rfl⟩ ht.2).trans_eq
      (uniformCantorProfile_inv hN hr0 hrN)

/-- `MeasureTheory.uniformCantorLowerContentUnnorm` is strictly positive for $N \ge 2$ and
$0 < r < 1 / N$. -/
theorem uniformCantorLowerContentUnnorm_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) : 0 < uniformCantorLowerContentUnnorm N r := by
  have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
  have h1d_pos : 0 < 1 - uniformCantorDim N r := sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)
  rw [uniformCantorLowerContentUnnorm_def]
  positivity

/-- `MeasureTheory.uniformCantorUpperContentUnnorm` is strictly positive for $N \ge 2$ and
$N r < 1$. -/
theorem uniformCantorUpperContentUnnorm_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hrN : (N : ℝ) * r < 1) :
    0 < uniformCantorUpperContentUnnorm N r := by
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_real hN)
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have h1r : 0 < 1 - r := sub_pos.mpr (r_lt_one_of_mul_lt_one hN hrN)
  have h1Nr : 0 < 1 - (N : ℝ) * r := sub_pos.mpr hrN
  rw [uniformCantorUpperContentUnnorm_def]
  positivity

/-- The unnormalized lower Minkowski content is strictly smaller than the unnormalized upper
Minkowski content for every $N \ge 2$ and $0 < r < 1 / N$. -/
theorem uniformCantorLowerContentUnnorm_lt_upperContentUnnorm {N : ℕ} (hN : 2 ≤ N) {r : ℝ}
    (hr0 : 0 < r) (hrN : (N : ℝ) * r < 1) :
    uniformCantorLowerContentUnnorm N r < uniformCantorUpperContentUnnorm N r := by
  have hd_pos : 0 < uniformCantorDim N r := uniformCantorDim_pos hN hr0 hrN
  have h1d_pos : 0 < 1 - uniformCantorDim N r := sub_pos.mpr (uniformCantorDim_lt_one hN hr0 hrN)
  have hs_pos : 0 < uniformCantorGap N r := uniformCantorGap_pos hN hrN
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos hs_pos
  let p₁ : ℝ := 2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * (1 : ℝ) ^
    uniformCantorDim N r / (1 - uniformCantorDim N r)
  let p₂ : ℝ := (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * (1 : ℝ) ^
    (uniformCantorDim N r - 1) / uniformCantorDim N r
  have hne : p₁ ≠ p₂ := by
    intro heq
    have hs_pow : (uniformCantorGap N r / 2) ^ uniformCantorDim N r =
        (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * (uniformCantorGap N r / 2) := by
      rw [← Real.rpow_add_one hs2_pos.ne', sub_add_cancel]
    have hmul : uniformCantorGap N r / (1 - uniformCantorDim N r) = 1 / uniformCantorDim N r := by
      have h1 : (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
          (uniformCantorGap N r / (1 - uniformCantorDim N r)) =
          (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
            (1 / uniformCantorDim N r) := by
        calc
          _ = p₁ := by dsimp only [p₁]; rw [Real.one_rpow, mul_one, hs_pow]; ring
          _ = p₂ := heq
          _ = _ := by dsimp only [p₂]; rw [Real.one_rpow, mul_one]; ring
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos hs2_pos _).ne' h1
    have hcrit1 : uniformCantorCrit N r = 1 := by
      rw [uniformCantorCrit_def]
      have hds : uniformCantorDim N r * uniformCantorGap N r = 1 - uniformCantorDim N r := by
        field_simp [h1d_pos.ne', hd_pos.ne'] at hmul; linarith
      rw [hds, div_self h1d_pos.ne']
    linarith [one_lt_uniformCantorCrit hN hr0 hrN]
  have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos h1d_pos hd_pos
    (by positivity : 0 ≤ p₁) (by positivity : 0 ≤ p₂)
    (by ring : (1 - uniformCantorDim N r) + uniformCantorDim N r = 1)).mpr hne
  rw [uniformCantorProfile_amgm_geom_eq hN hr0 hrN zero_lt_one,
    uniformCantorProfile_arith_eq hN hr0 hrN 1, uniformCantorProfile_one hN hrN] at hlt
  exact hlt

private lemma volume_cthickening_div_eq_profile {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (k : ℕ) {ε : ℝ}
    (hε_lo : uniformCantorGap N r / 2 * r ^ (k + 1) ≤ ε)
    (hε_hi : ε ≤ uniformCantorGap N r / 2 * r ^ k) :
    volume (Metric.cthickening ε (uniformCantorSet N r)) /
        ENNReal.ofReal (ε ^ (1 - uniformCantorDim N r)) =
      ENNReal.ofReal (uniformCantorProfile N r
        (ε / (uniformCantorGap N r / 2 * r ^ (k + 1)))) := by
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
  have hrk1_pos : 0 < r ^ (k + 1) := pow_pos hr0 (k + 1)
  have hbase_pos : 0 < uniformCantorGap N r / 2 * r ^ (k + 1) := mul_pos hs2_pos hrk1_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le hbase_pos hε_lo
  let t : ℝ := ε / (uniformCantorGap N r / 2 * r ^ (k + 1))
  have ht_pos : 0 < t := div_pos hε_pos hbase_pos
  have hε_eq : ε = uniformCantorGap N r / 2 * r ^ (k + 1) * t :=
    (mul_div_cancel₀ _ hbase_pos.ne').symm
  rw [volume_cthickening_uniformCantorSet hN hr0 hrN k hε_lo hε_hi,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hε_pos _)]
  congr 1
  have hr_pow_d : (r ^ (k + 1)) ^ uniformCantorDim N r = (N : ℝ)⁻¹ ^ (k + 1) := by
    rw [← Real.rpow_natCast r (k + 1), ← Real.rpow_mul hr0.le,
      mul_comm ((k + 1 : ℕ) : ℝ) (uniformCantorDim N r), Real.rpow_mul hr0.le,
      rpow_uniformCantorDim_eq_inv_nat hN hr0 hrN, Real.rpow_natCast]
  have hN_cancel : (N : ℝ) ^ (k + 1) * (r ^ (k + 1)) ^ uniformCantorDim N r = 1 := by
    rw [hr_pow_d, ← mul_pow]
    simp [(lt_trans zero_lt_one (one_lt_cast_real hN)).ne']
  have hε_pow : ε ^ (1 - uniformCantorDim N r) =
      (uniformCantorGap N r / 2) ^ (1 - uniformCantorDim N r) *
        (r ^ (k + 1)) ^ (1 - uniformCantorDim N r) * t ^ (1 - uniformCantorDim N r) := by
    rw [hε_eq, Real.mul_rpow (mul_nonneg hs2_pos.le hrk1_pos.le) ht_pos.le,
      Real.mul_rpow hs2_pos.le hrk1_pos.le]
  have hs_mul : uniformCantorGap N r * (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) =
      2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r := by
    rw [show (uniformCantorGap N r / 2) ^ uniformCantorDim N r =
        (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * (uniformCantorGap N r / 2) by
      rw [← Real.rpow_add_one hs2_pos.ne', sub_add_cancel]]
    ring
  have ht_mul : t * t ^ (uniformCantorDim N r - 1) = t ^ uniformCantorDim N r := by
    rw [show t ^ uniformCantorDim N r = t ^ (uniformCantorDim N r - 1) * t by
      rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]]
    ring
  rw [hε_pow, Real.rpow_sub hrk1_pos, Real.rpow_one, uniformCantorProfile_def]
  have hnum : r ^ (k + 1) + 2 * ε = r ^ (k + 1) * (1 + uniformCantorGap N r * t) := by
    rw [hε_eq]; ring
  have hmain : ((N : ℝ) ^ (k + 1) * (r ^ (k + 1) * (1 + uniformCantorGap N r * t))) /
      ((uniformCantorGap N r / 2) ^ (1 - uniformCantorDim N r) *
        (r ^ (k + 1) / (r ^ (k + 1)) ^ uniformCantorDim N r) *
        t ^ (1 - uniformCantorDim N r)) =
      ((N : ℝ) ^ (k + 1) * (r ^ (k + 1)) ^ uniformCantorDim N r) *
        (1 + uniformCantorGap N r * t) *
        ((uniformCantorGap N r / 2) ^ (1 - uniformCantorDim N r))⁻¹ *
        (t ^ (1 - uniformCantorDim N r))⁻¹ := by
    have h1 : r ^ (k + 1) ≠ 0 := hrk1_pos.ne'
    have h2 : (r ^ (k + 1)) ^ uniformCantorDim N r ≠ 0 := (Real.rpow_pos_of_pos hrk1_pos _).ne'
    have h3 : (uniformCantorGap N r / 2) ^ (1 - uniformCantorDim N r) ≠ 0 :=
      (Real.rpow_pos_of_pos hs2_pos _).ne'
    have h4 : t ^ (1 - uniformCantorDim N r) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp [h1, h2, h3, h4]
  change (N : ℝ) ^ (k + 1) * (r ^ (k + 1) + 2 * ε) / _ = _
  rw [hnum, hmain, hN_cancel, one_mul, ← Real.rpow_neg hs2_pos.le, neg_sub,
    ← Real.rpow_neg ht_pos.le, neg_sub]
  calc
    (1 + uniformCantorGap N r * t) *
        (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1)
        = (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) *
            t ^ (uniformCantorDim N r - 1) +
            (uniformCantorGap N r * (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1)) *
              (t * t ^ (uniformCantorDim N r - 1)) := by ring
    _ = (uniformCantorGap N r / 2) ^ (uniformCantorDim N r - 1) * t ^ (uniformCantorDim N r - 1) +
          2 * (uniformCantorGap N r / 2) ^ uniformCantorDim N r * t ^ uniformCantorDim N r := by
          rw [hs_mul, ht_mul]

private lemma exists_shell_of_mem_Ioc {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ uniformCantorGap N r / 2) :
    ∃ k : ℕ, uniformCantorGap N r / 2 * r ^ (k + 1) ≤ ε ∧ ε ≤ uniformCantorGap N r / 2 * r ^ k := by
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
  have hr1 : r < 1 := r_lt_one_of_mul_lt_one hN hrN
  have htend : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hex : ∃ n : ℕ, r ^ (n + 1) ≤ ε / (uniformCantorGap N r / 2) := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (div_pos hε0 hs2_pos))).exists
    have hle : r ^ (n + 1) ≤ r ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0.le n) hr1.le
    exact ⟨n, hle.trans hn.le⟩
  classical
  let k := Nat.find hex
  refine ⟨k, (le_div_iff₀' hs2_pos).mp (Nat.find_spec hex), ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, pow_zero, mul_one]; exact hε_le
  · have hnot : ¬ (r ^ (k - 1 + 1) ≤ ε / (uniformCantorGap N r / 2)) :=
      Nat.find_min hex (Nat.pred_lt hkpos.ne')
    rw [Nat.sub_add_cancel hkpos] at hnot
    exact (div_le_iff₀' hs2_pos).mp (not_le.mp hnot).le

private lemma eventually_mem_shell_profile {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ t ∈ Set.Icc (1 : ℝ) (1 / r),
      volume (Metric.cthickening ε (uniformCantorSet N r)) /
          ENNReal.ofReal (ε ^ (1 - uniformCantorDim N r)) =
        ENNReal.ofReal (uniformCantorProfile N r t) := by
  have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
  filter_upwards [Ioc_mem_nhdsGT hs2_pos] with ε hε
  obtain ⟨k, hlo, hhi⟩ := exists_shell_of_mem_Ioc hN hr0 hrN hε.1 hε.2
  have hbase_pos : 0 < uniformCantorGap N r / 2 * r ^ (k + 1) :=
    mul_pos hs2_pos (pow_pos hr0 (k + 1))
  refine ⟨ε / (uniformCantorGap N r / 2 * r ^ (k + 1)),
    ⟨(one_le_div hbase_pos).mpr hlo, (div_le_iff₀ hbase_pos).mpr ?_⟩,
    volume_cthickening_div_eq_profile hN hr0 hrN k hlo hhi⟩
  calc
    ε ≤ uniformCantorGap N r / 2 * r ^ k := hhi
    _ = 1 / r * (uniformCantorGap N r / 2 * r ^ (k + 1)) := by rw [pow_succ']; field_simp [hr0.ne']

/-- Exact unnormalized upper $d$-dimensional Minkowski content of
`MeasureTheory.uniformCantorSet`. -/
theorem limsup_volume_cthickening_div_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    Filter.limsup
        (fun ε : ℝ ↦ volume (Metric.cthickening ε (uniformCantorSet N r)) /
          ENNReal.ofReal (ε ^ (1 - uniformCantorDim N r))) (𝓝[>] 0) =
      ENNReal.ofReal (uniformCantorUpperContentUnnorm N r) := by
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_mem_shell_profile hN hr0 hrN] with ε ⟨t, ht, hval⟩
    rw [hval]
    exact ENNReal.ofReal_le_ofReal (uniformCantorProfile_le_upperContentUnnorm hN hr0 hrN ht)
  · have hr1 : r < 1 := r_lt_one_of_mul_lt_one hN hrN
    have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
    let seq : ℕ → ℝ := fun k ↦ uniformCantorGap N r / 2 * r ^ (k + 1)
    have hseq_tend : Tendsto seq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ mul_pos hs2_pos (pow_pos hr0 (k + 1)))
      have htend :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)
      simpa [seq] using tendsto_const_nhds.mul htend
    refine Filter.le_limsup_of_frequently_le
      (hseq_tend.frequently (Frequently.of_forall fun k ↦ ?_)) (by isBoundedDefault)
    have hhi : seq k ≤ uniformCantorGap N r / 2 * r ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ k)) hs2_pos.le
    rw [volume_cthickening_div_eq_profile hN hr0 hrN k le_rfl hhi,
      div_self (mul_pos hs2_pos (pow_pos hr0 (k + 1))).ne', uniformCantorProfile_one hN hrN]

/-- Exact unnormalized lower $d$-dimensional Minkowski content of
`MeasureTheory.uniformCantorSet`. -/
theorem liminf_volume_cthickening_div_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    Filter.liminf
        (fun ε : ℝ ↦ volume (Metric.cthickening ε (uniformCantorSet N r)) /
          ENNReal.ofReal (ε ^ (1 - uniformCantorDim N r))) (𝓝[>] 0) =
      ENNReal.ofReal (uniformCantorLowerContentUnnorm N r) := by
  refine le_antisymm ?_ ?_
  · have hr1 : r < 1 := r_lt_one_of_mul_lt_one hN hrN
    have hs2_pos : 0 < uniformCantorGap N r / 2 := half_pos (uniformCantorGap_pos hN hrN)
    have h1t : 1 < uniformCantorCrit N r := one_lt_uniformCantorCrit hN hr0 hrN
    have htinv : uniformCantorCrit N r < 1 / r := uniformCantorCrit_lt_inv hN hr0 hrN
    let seq : ℕ → ℝ := fun k ↦ uniformCantorGap N r / 2 * r ^ (k + 1) * uniformCantorCrit N r
    have hseq_tend : Tendsto seq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ mul_pos (mul_pos hs2_pos (pow_pos hr0 (k + 1)))
          (lt_trans zero_lt_one h1t))
      have htend :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)
      simpa [seq] using (tendsto_const_nhds.mul htend).mul tendsto_const_nhds
    refine Filter.liminf_le_of_frequently_le
      (hseq_tend.frequently (Frequently.of_forall fun k ↦ ?_)) (by isBoundedDefault)
    have hbase_pos : 0 < uniformCantorGap N r / 2 * r ^ (k + 1) :=
      mul_pos hs2_pos (pow_pos hr0 (k + 1))
    have hlo : uniformCantorGap N r / 2 * r ^ (k + 1) ≤ seq k :=
      le_mul_of_one_le_right hbase_pos.le h1t.le
    have hhi : seq k ≤ uniformCantorGap N r / 2 * r ^ k := by
      calc
        uniformCantorGap N r / 2 * r ^ (k + 1) * uniformCantorCrit N r
            ≤ uniformCantorGap N r / 2 * r ^ (k + 1) * (1 / r) := by gcongr
        _ = uniformCantorGap N r / 2 * r ^ k := by rw [pow_succ']; field_simp [hr0.ne']
    rw [volume_cthickening_div_eq_profile hN hr0 hrN k hlo hhi,
      show seq k / (uniformCantorGap N r / 2 * r ^ (k + 1)) = uniformCantorCrit N r from
        mul_div_cancel_left₀ _ hbase_pos.ne', uniformCantorProfile_crit hN hr0 hrN]
  · refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_mem_shell_profile hN hr0 hrN] with ε ⟨t, ht, hval⟩
    rw [hval]
    exact ENNReal.ofReal_le_ofReal
      (uniformCantorLowerContentUnnorm_le_profile hN hr0 hrN (lt_of_lt_of_le zero_lt_one ht.1))

end MinkowskiContent

section MiddleThird

/-- The uniform gap of the middle-third Cantor set ($N = 2$, $r = 1 / 3$) is $1 / 3$. -/
theorem uniformCantorGap_two_one_third : uniformCantorGap 2 (1 / 3) = 1 / 3 := by
  rw [uniformCantorGap_def]; norm_num

/-- The similarity dimension of the middle-third Cantor set ($N = 2$, $r = 1 / 3$) is
$\log 2 / \log 3$. -/
theorem uniformCantorDim_two_one_third : uniformCantorDim 2 (1 / 3) = Real.log 2 / Real.log 3 := by
  rw [uniformCantorDim_def, Nat.cast_ofNat, one_div, Real.log_inv, neg_div_neg_eq]

/-- Exact unnormalized upper Minkowski content of the middle-third Cantor set:
$4 \cdot 2^{-\log 2 / \log 3}$. -/
theorem uniformCantorUpperContentUnnorm_two_one_third :
    uniformCantorUpperContentUnnorm 2 (1 / 3) = 4 * (2 : ℝ) ^ (-(Real.log 2 / Real.log 3)) := by
  have hrpow := rpow_uniformCantorDim_eq_inv_nat (N := 2) le_rfl (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num)
  rw [uniformCantorDim_two_one_third, Nat.cast_ofNat] at hrpow
  rw [uniformCantorUpperContentUnnorm_def, uniformCantorGap_two_one_third,
    uniformCantorDim_two_one_third, Nat.cast_ofNat,
    show ((1 / 3 : ℝ) / 2) ^ (Real.log 2 / Real.log 3) =
        (2 : ℝ) ^ (-(Real.log 2 / Real.log 3)) * (2 : ℝ)⁻¹ by
      rw [show (1 / 3 : ℝ) / 2 = (2 : ℝ)⁻¹ * (1 / 3 : ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num), hrpow, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num)]]
  ring

/-- Exact unnormalized lower Minkowski content of the middle-third Cantor set:
$2 (\log 3 / \log(3 / 2)) (\log(3 / 2) / \log 4)^{\log 2 / \log 3}$. -/
theorem uniformCantorLowerContentUnnorm_two_one_third :
    uniformCantorLowerContentUnnorm 2 (1 / 3) =
      2 * (Real.log 3 / Real.log (3 / 2)) *
        (Real.log (3 / 2) / Real.log 4) ^ (Real.log 2 / Real.log 3) := by
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog32_ne : Real.log (3 / 2) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne'
  have h1d : 1 - Real.log 2 / Real.log 3 = Real.log (3 / 2) / Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; field_simp [hlog3_ne]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hratio : (1 - Real.log 2 / Real.log 3) / (2 * (Real.log 2 / Real.log 3)) =
      Real.log (3 / 2) / Real.log 4 := by
    rw [h1d, h4]; field_simp [hlog3_ne, hlog2_ne]
  rw [uniformCantorLowerContentUnnorm_def, uniformCantorDim_two_one_third, hratio, h1d]
  field_simp [hlog32_ne]

/-- Unnormalized upper Minkowski content of the middle-third Cantor set equals
`ENNReal.ofReal (4 * 2 ^ (-(Real.log 2 / Real.log 3)))`. -/
theorem limsup_volume_cthickening_div_uniformCantorSet_two_one_third :
    Filter.limsup
        (fun ε : ℝ ↦ volume (Metric.cthickening ε (uniformCantorSet 2 (1 / 3))) /
          ENNReal.ofReal (ε ^ (1 - Real.log 2 / Real.log 3))) (𝓝[>] 0) =
      ENNReal.ofReal (4 * (2 : ℝ) ^ (-(Real.log 2 / Real.log 3))) := by
  conv_lhs => rw [← uniformCantorDim_two_one_third]
  rw [← uniformCantorUpperContentUnnorm_two_one_third]
  exact limsup_volume_cthickening_div_uniformCantorSet le_rfl (by norm_num) (by norm_num)

/-- Unnormalized lower Minkowski content of the middle-third Cantor set equals
`ENNReal.ofReal (2 * (log 3 / log (3 / 2)) * (log (3 / 2) / log 4) ^ (log 2 / log 3))`. -/
theorem liminf_volume_cthickening_div_uniformCantorSet_two_one_third :
    Filter.liminf
        (fun ε : ℝ ↦ volume (Metric.cthickening ε (uniformCantorSet 2 (1 / 3))) /
          ENNReal.ofReal (ε ^ (1 - Real.log 2 / Real.log 3))) (𝓝[>] 0) =
      ENNReal.ofReal (2 * (Real.log 3 / Real.log (3 / 2)) *
        (Real.log (3 / 2) / Real.log 4) ^ (Real.log 2 / Real.log 3)) := by
  conv_lhs => rw [← uniformCantorDim_two_one_third]
  rw [← uniformCantorLowerContentUnnorm_two_one_third]
  exact liminf_volume_cthickening_div_uniformCantorSet le_rfl (by norm_num) (by norm_num)

/-- Level-$k$ approximation of `MeasureTheory.uniformCantorSet 2 (1 / 3)` coincides with
Mathlib's `preCantorSet k`. -/
theorem uniformCantorLevel_two_one_third_eq_preCantorSet (k : ℕ) :
    uniformCantorLevel 2 (1 / 3) k = preCantorSet k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    simp only [uniformCantorLevel_succ, preCantorSet_succ, ih, Set.mem_iUnion, Set.mem_union,
      Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Set.mem_image, uniformCantorMap_apply,
      uniformCantorGap_def]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, hx, by norm_num; ring⟩
      · exact Or.inr ⟨x, hx, by norm_num; ring⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, hx, by norm_num; ring⟩
      · exact Or.inr ⟨x, hx, by norm_num; ring⟩

/-- The specialization `MeasureTheory.uniformCantorSet 2 (1 / 3)` coincides with Mathlib's
middle-third `cantorSet`. -/
theorem uniformCantorSet_two_one_third_eq_cantorSet :
    uniformCantorSet 2 (1 / 3) = cantorSet := by
  ext x
  simp only [uniformCantorSet_def, cantorSet, Set.mem_iInter,
    uniformCantorLevel_two_one_third_eq_preCantorSet]

end MiddleThird
section NormalizedContent

private lemma minkowskiRatio_uniformCantorSet_eq {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) (ε : ℝ) :
    minkowskiRatio (uniformCantorDim N r) ε
        (euclideanSpaceFinOneIsometry '' uniformCantorSet N r) =
      (volume (Metric.cthickening ε (uniformCantorSet N r)) /
          ENNReal.ofReal (ε ^ (1 - uniformCantorDim N r))) *
        ENNReal.ofReal (unitBallVolConst (1 - uniformCantorDim N r))⁻¹ := by
  have hc : 0 < unitBallVolConst (1 - uniformCantorDim N r) :=
    unitBallVolConst_pos (by linarith [uniformCantorDim_lt_one hN hr0 hrN])
  have hc0 : ENNReal.ofReal (unitBallVolConst (1 - uniformCantorDim N r)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc).ne'
  rw [minkowskiRatio_def, volume_cthickening_euclideanSpaceFinOne_image, Nat.cast_one,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos hc, ENNReal.div_eq_inv_mul]
  ring

/-- Normalized upper $d$-dimensional Minkowski content of `MeasureTheory.uniformCantorSet`. -/
theorem upperMinkowskiContent_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    upperMinkowskiContent (uniformCantorDim N r)
        (euclideanSpaceFinOneIsometry '' uniformCantorSet N r) =
      ENNReal.ofReal (uniformCantorUpperContentUnnorm N r *
        (unitBallVolConst (1 - uniformCantorDim N r))⁻¹) := by
  simp_rw [upperMinkowskiContent_def, minkowskiRatio_uniformCantorSet_eq hN hr0 hrN]
  rw [ENNReal.limsup_mul_const_of_ne_top ENNReal.ofReal_ne_top,
    limsup_volume_cthickening_div_uniformCantorSet hN hr0 hrN, mul_comm,
    ← ENNReal.ofReal_mul (uniformCantorUpperContentUnnorm_pos hN hrN).le]

/-- Normalized lower $d$-dimensional Minkowski content of `MeasureTheory.uniformCantorSet`. -/
theorem lowerMinkowskiContent_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    lowerMinkowskiContent (uniformCantorDim N r)
        (euclideanSpaceFinOneIsometry '' uniformCantorSet N r) =
      ENNReal.ofReal (uniformCantorLowerContentUnnorm N r *
        (unitBallVolConst (1 - uniformCantorDim N r))⁻¹) := by
  simp_rw [lowerMinkowskiContent_def, minkowskiRatio_uniformCantorSet_eq hN hr0 hrN]
  rw [ENNReal.liminf_mul_const_of_ne_top ENNReal.ofReal_ne_top,
    liminf_volume_cthickening_div_uniformCantorSet hN hr0 hrN, mul_comm,
    ← ENNReal.ofReal_mul (uniformCantorLowerContentUnnorm_pos hN hr0 hrN).le]

/-- Minkowski non-degeneracy of `MeasureTheory.uniformCantorSet` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isMinkowskiNonDegenerate_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    IsMinkowskiNonDegenerate (uniformCantorDim N r)
      (euclideanSpaceFinOneIsometry '' uniformCantorSet N r) := by
  have hγ : 0 < (unitBallVolConst (1 - uniformCantorDim N r))⁻¹ :=
    inv_pos.mpr (unitBallVolConst_pos (by linarith [uniformCantorDim_lt_one hN hr0 hrN]))
  rw [isMinkowskiNonDegenerate_iff, lowerMinkowskiContent_uniformCantorSet hN hr0 hrN,
    upperMinkowskiContent_uniformCantorSet hN hr0 hrN]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (uniformCantorLowerContentUnnorm_pos hN hr0 hrN) hγ),
    ENNReal.ofReal_lt_top⟩

/-- Upper box-counting dimension of `MeasureTheory.uniformCantorSet N r`. -/
theorem upperBoxDim_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    Metric.upperBoxDim (uniformCantorSet N r) = ENNReal.ofReal (uniformCantorDim N r) := by
  rw [← (euclideanSpaceFinOneIsometry.isometry.biLipschitzOnWith
    (s := uniformCantorSet N r)).upperBoxDim_image]
  exact (isMinkowskiNonDegenerate_uniformCantorSet hN hr0 hrN).upperBoxDim_eq

/-- Lower box-counting dimension of `MeasureTheory.uniformCantorSet N r`. -/
theorem lowerBoxDim_uniformCantorSet {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hrN : (N : ℝ) * r < 1) :
    Metric.lowerBoxDim (uniformCantorSet N r) = ENNReal.ofReal (uniformCantorDim N r) := by
  rw [← (euclideanSpaceFinOneIsometry.isometry.biLipschitzOnWith
    (s := uniformCantorSet N r)).lowerBoxDim_image]
  exact (isMinkowskiNonDegenerate_uniformCantorSet hN hr0 hrN).lowerBoxDim_eq

/-- Normalized upper Minkowski content of the middle-third Cantor set. -/
theorem upperMinkowskiContent_uniformCantorSet_two_one_third :
    upperMinkowskiContent (Real.log 2 / Real.log 3)
        (euclideanSpaceFinOneIsometry '' uniformCantorSet 2 (1 / 3)) =
      ENNReal.ofReal (4 * (2 : ℝ) ^ (-(Real.log 2 / Real.log 3)) *
        (unitBallVolConst (1 - Real.log 2 / Real.log 3))⁻¹) := by
  rw [← uniformCantorUpperContentUnnorm_two_one_third, ← uniformCantorDim_two_one_third]
  exact upperMinkowskiContent_uniformCantorSet le_rfl (by norm_num) (by norm_num)

/-- Normalized lower Minkowski content of the middle-third Cantor set. -/
theorem lowerMinkowskiContent_uniformCantorSet_two_one_third :
    lowerMinkowskiContent (Real.log 2 / Real.log 3)
        (euclideanSpaceFinOneIsometry '' uniformCantorSet 2 (1 / 3)) =
      ENNReal.ofReal (2 * (Real.log 3 / Real.log (3 / 2)) *
        (Real.log (3 / 2) / Real.log 4) ^ (Real.log 2 / Real.log 3) *
        (unitBallVolConst (1 - Real.log 2 / Real.log 3))⁻¹) := by
  rw [← uniformCantorLowerContentUnnorm_two_one_third, ← uniformCantorDim_two_one_third]
  exact lowerMinkowskiContent_uniformCantorSet le_rfl (by norm_num) (by norm_num)

end NormalizedContent

end MeasureTheory
