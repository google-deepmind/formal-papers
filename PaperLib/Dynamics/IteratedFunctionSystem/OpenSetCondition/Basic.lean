module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Contracting Similarities, Coding Map, and Natural Self-Similar Measure

This module develops the affine structure of one-dimensional contracting similarities, the
general symbolic coding map `Dynamics.simCodingMap`, and the natural self-similar probability
measure `Dynamics.naturalSelfSimilarMeasure` for a finite contracting-similarity iterated
function system on $\mathbb{R}$, together with uniqueness under the self-similarity equation.

## Main declarations

- `Dynamics.IsContractingSimilarity.eq_affine_real`,
  `Dynamics.IsContractingSimilarity.wordMap_eq_affine_real`,
  `Dynamics.IsContractingSimilarity.dist_wordMap`,
  `Dynamics.IsContractingSimilarity.surjective_wordMap`,
  `Dynamics.IsContractingSimilarity.injective_wordMap`,
  `Dynamics.IsContractingSimilarity.isOpen_wordMap_image`,
  `Dynamics.IsContractingSimilarity.wordMap_image_Icc`,
  `Dynamics.IsContractingSimilarity.interior_wordMap_image_Icc`,
  `Dynamics.IsContractingSimilarity.volume_wordMap_image`,
  `Dynamics.two_le_card_of_sum_rpow_eq_one`,
  `Dynamics.IsContractingSimilarity.two_le_card_of_sum_rpow_eq_one`.
- `Dynamics.simCodingMap`, `Dynamics.simCodingMap_def`,
  `Dynamics.tendsto_wordMap_zero_simCodingMap`, `Dynamics.simCodingMap_seqPrepend`,
  `Dynamics.simCodingMap_seqAppendWord`, `Dynamics.isCodingMap_simCodingMap`,
  `Dynamics.range_simCodingMap_eq_attractor`, `Dynamics.continuous_simCodingMap`,
  `Dynamics.measurable_simCodingMap`, `Dynamics.simCodingMap_affineSimIFS`.
- `Dynamics.naturalSelfSimilarMeasure`, `Dynamics.naturalSelfSimilarMeasure_def`,
  `Dynamics.naturalSelfSimilarMeasure_affineSimIFS`,
  `Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure`,
  `Dynamics.naturalSelfSimilarMeasure_attractor_compl`,
  `Dynamics.naturalSelfSimilarMeasure_Icc_compl`,
  `Dynamics.naturalSelfSimilarMeasure_eq_sum_map`,
  `Dynamics.eq_naturalSelfSimilarMeasure_of_eq_sum_map`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: 1D Contracting Similarities, Affine Representation, and Cardinality -/

section AffineRealAndCardinality

variable {ι : Type*}

/-- Every contracting similarity $S : \mathbb{R} \to \mathbb{R}$ with ratio $r$ is affine of the
form $S(x) = S(0) + \varepsilon r x$ for some sign $\varepsilon \in \{1, -1\}$. -/
theorem IsContractingSimilarity.eq_affine_real {r : ℝ} {S : ℝ → ℝ}
    (h : IsContractingSimilarity r S) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x : ℝ, S x = S 0 + ε * r * x := by
  have hr : 0 < r := h.pos
  have hcases : S 1 - S 0 = r ∨ S 1 - S 0 = -r :=
    (abs_eq hr.le).mp (by simpa [Real.dist_eq] using h.dist_eq 1 0)
  let ε : ℝ := if S 1 - S 0 = r then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
  have hS1 : S 1 = S 0 + ε * r := by
    dsimp [ε]; rcases hcases with hp | hn
    · simp [hp]; linarith
    · simp [show S 1 - S 0 ≠ r by linarith]; linarith
  refine ⟨ε, hε, fun x ↦ ?_⟩
  have hx0 : (S x - S 0) ^ 2 = r ^ 2 * x ^ 2 := by
    have hd := congr_arg (· ^ 2) (h.dist_eq x 0)
    simpa [Real.dist_eq, sq_abs, mul_pow] using hd
  have hx1 : ((S x - S 0) - ε * r) ^ 2 = r ^ 2 * (x - 1) ^ 2 := by
    have hd := congr_arg (· ^ 2) (h.dist_eq x 1)
    simp only [Real.dist_eq, sq_abs, mul_pow] at hd
    rwa [hS1, show S x - (S 0 + ε * r) = (S x - S 0) - ε * r by ring] at hd
  have hlin : 2 * ε * r * (S x - S 0) = 2 * r ^ 2 * x := by
    have hexp : (S x - S 0) ^ 2 - 2 * ε * r * (S x - S 0) + ε ^ 2 * r ^ 2 =
        r ^ 2 * (x - 1) ^ 2 := by
      calc (S x - S 0) ^ 2 - 2 * ε * r * (S x - S 0) + ε ^ 2 * r ^ 2
          = ((S x - S 0) - ε * r) ^ 2 := by ring
        _ = r ^ 2 * (x - 1) ^ 2 := hx1
    rw [hx0, hε2, one_mul] at hexp; linarith
  have hε_ne : ε ≠ 0 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
  have hmul : (2 * ε * r) * (S x - S 0) = (2 * ε * r) * (ε * r * x) := by
    calc (2 * ε * r) * (S x - S 0) = 2 * r ^ 2 * x := hlin
      _ = 2 * ε ^ 2 * r ^ 2 * x := by rw [hε2, mul_one]
      _ = (2 * ε * r) * (ε * r * x) := by ring
  linarith [mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hε_ne) hr.ne') hmul]

/-- Finite-word compositions of 1D contracting similarities are affine similarities of the form
$S_w(x) = S_w(0) + \varepsilon_w r_w x$ with $\varepsilon_w \in \{1, -1\}$. -/
theorem IsContractingSimilarity.wordMap_eq_affine_real {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x : ℝ, wordMap S w x = wordMap S w 0 + ε * wordProd r w * x := by
  induction w with
  | nil => exact ⟨1, Or.inl rfl, fun x ↦ by simp⟩
  | cons i u ih =>
    obtain ⟨ε₁, hε₁, hS₁⟩ := (hsim i).eq_affine_real
    obtain ⟨ε₂, hε₂, hS₂⟩ := ih
    refine ⟨ε₁ * ε₂,
      by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp, fun x ↦ ?_⟩
    simp only [wordMap_cons, Function.comp_apply, wordProd_cons]
    rw [hS₁ (wordMap S u x), hS₁ (wordMap S u 0), hS₂ x]; ring

/-- Exact distance scaling under finite-word compositions of 1D contracting similarities. -/
theorem IsContractingSimilarity.dist_wordMap {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (x y : ℝ) :
    dist (wordMap S w x) (wordMap S w y) = wordProd r w * dist x y := by
  obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [haff x, haff y, Real.dist_eq, Real.dist_eq,
    show wordMap S w 0 + ε * wordProd r w * x - (wordMap S w 0 + ε * wordProd r w * y) =
      ε * wordProd r w * (x - y) by ring,
    abs_mul, abs_mul, hεabs, one_mul, abs_of_pos (wordProd_pos (fun i ↦ (hsim i).pos) w)]

/-- Finite-word compositions of 1D contracting similarities are surjective. -/
theorem IsContractingSimilarity.surjective_wordMap {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    Function.Surjective (wordMap S w) := fun y ↦ by
  obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have ha : ε * wordProd r w ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
    (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'
  exact ⟨(y - wordMap S w 0) / (ε * wordProd r w), by
    rw [haff, mul_div_cancel₀ _ ha]; ring⟩

/-- Finite-word compositions of 1D contracting similarities are injective. -/
theorem IsContractingSimilarity.injective_wordMap {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    Function.Injective (wordMap S w) := fun x y hxy ↦ dist_eq_zero.mp <|
  (mul_eq_zero.mp (by
    rw [← IsContractingSimilarity.dist_wordMap hsim, hxy, dist_self])).resolve_left
    (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'

/-- Finite-word compositions of 1D contracting similarities map open sets to open sets. -/
theorem IsContractingSimilarity.isOpen_wordMap_image {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) {U : Set ℝ}
    (hU : IsOpen U) : IsOpen (wordMap S w '' U) := by
  obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have ha : ε * wordProd r w ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
    (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'
  rw [show wordMap S w = fun x ↦ wordMap S w 0 + (ε * wordProd r w) * x from funext haff]
  exact ((Homeomorph.addLeft _).isOpenMap.comp (Homeomorph.mulLeft₀ _ ha).isOpenMap) U hU

/-- Image of $[0, 1]$ under a finite-word composition of 1D contracting similarities. -/
theorem IsContractingSimilarity.wordMap_image_Icc {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    wordMap S w '' Icc (0 : ℝ) 1 =
      Icc (min (wordMap S w 0) (wordMap S w 1)) (max (wordMap S w 0) (wordMap S w 1)) := by
  obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have hrw : 0 < wordProd r w := wordProd_pos (fun i ↦ (hsim i).pos) w
  have hw1 : wordMap S w 1 = wordMap S w 0 + ε * wordProd r w := by simpa using haff 1
  rcases hε with rfl | rfl
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ext y; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ ?_, fun ⟨hy0, hy1⟩ ↦
      ⟨(y - wordMap S w 0) / wordProd r w,
        ⟨div_nonneg (sub_nonneg.mpr hy0) hrw.le, (div_le_one hrw).mpr (by linarith)⟩,
        by rw [haff]; field_simp [hrw.ne']; ring⟩⟩
    rw [← hx, haff x]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ext y; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ ?_, fun ⟨hy0, hy1⟩ ↦
      ⟨(wordMap S w 0 - y) / wordProd r w,
        ⟨div_nonneg (sub_nonneg.mpr (by linarith)) hrw.le, (div_le_one hrw).mpr (by linarith)⟩,
        by rw [haff]; field_simp [hrw.ne']; ring⟩⟩
    rw [← hx, haff x]; exact ⟨by nlinarith, by nlinarith⟩

/-- Interior of the image of $[0, 1]$ under a finite-word composition of 1D contracting
similarities. -/
theorem IsContractingSimilarity.interior_wordMap_image_Icc {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    interior (wordMap S w '' Icc (0 : ℝ) 1) =
      Ioo (min (wordMap S w 0) (wordMap S w 1)) (max (wordMap S w 0) (wordMap S w 1)) := by
  rw [IsContractingSimilarity.wordMap_image_Icc hsim w, interior_Icc]

/-- Lebesgue measure scaling under finite-word compositions of 1D contracting similarities. -/
theorem IsContractingSimilarity.volume_wordMap_image {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι) (U : Set ℝ) :
    volume (wordMap S w '' U) = ENNReal.ofReal (wordProd r w) * volume U := by
  obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have hrw : 0 < wordProd r w := wordProd_pos (fun i ↦ (hsim i).pos) w
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  let a : ℝ := ε * wordProd r w
  have ha : a ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hrw.ne'
  have himg : wordMap S w '' U =
      (fun y : ℝ ↦ y + (-wordMap S w 0)) ⁻¹' ((fun z : ℝ ↦ a⁻¹ * z) ⁻¹' U) := by
    ext y; simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨a⁻¹ * (y + -wordMap S w 0), hy, ?_⟩⟩
    · rw [← hxy, haff x]
      rwa [show a⁻¹ * (wordMap S w 0 + a * x + -wordMap S w 0) = x by
        rw [show wordMap S w 0 + a * x + -wordMap S w 0 = a * x by ring, ← mul_assoc,
          inv_mul_cancel₀ ha, one_mul]]
    · rw [haff]; change wordMap S w 0 + a * (a⁻¹ * (y + -wordMap S w 0)) = y
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring
  rw [himg, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero ha),
    inv_inv, abs_mul, hεabs, one_mul, abs_of_pos hrw]

/-- If $\sum_{i \in \iota} r_i^s = 1$ with $0 < r_i < 1$ and $s > 0$, then $|\iota| \ge 2$. -/
theorem two_le_card_of_sum_rpow_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ} {s : ℝ}
    (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1) (hs0 : 0 < s)
    (hdim : ∑ i : ι, (r i) ^ s = 1) : 2 ≤ Fintype.card ι := by
  by_contra! hlt
  obtain ⟨i₀, hi₀⟩ :=
    Fintype.card_eq_one_iff.mp (le_antisymm (Nat.lt_succ_iff.mp hlt) Fintype.card_pos)
  have hsum : ∑ i : ι, (r i) ^ s = (r i₀) ^ s :=
    Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀ i) hi)
      fun h ↦ absurd (Finset.mem_univ i₀) h
  linarith [Real.rpow_lt_one (hr0 i₀).le (hr1 i₀) hs0]

/-- Contracting-similarity specialization of `Dynamics.two_le_card_of_sum_rpow_eq_one`. -/
theorem IsContractingSimilarity.two_le_card_of_sum_rpow_eq_one [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) : 2 ≤ Fintype.card ι :=
  Dynamics.two_le_card_of_sum_rpow_eq_one
    (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hs0 hdim

end AffineRealAndCardinality

/-! ### Section 2: General Coding Map and Natural Self-Similar Measure -/

section CodingMapAndNaturalMeasure

variable {ι : Type*}

/-- Symbolic coding map $\pi_S(\omega) = \lim_{n \to \infty} S_{[\omega]_n}(0)$. -/
noncomputable def simCodingMap (S : ι → ℝ → ℝ) (ω : ℕ → ι) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ wordMap S (seqRestrict ω n) 0

/-- Definitional unfolding of `Dynamics.simCodingMap`. -/
lemma simCodingMap_def (S : ι → ℝ → ℝ) (ω : ℕ → ι) :
    simCodingMap S ω =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ wordMap S (seqRestrict ω n) 0 := rfl

/-- Indexing into `Dynamics.seqRestrict ω n`. -/
lemma seqRestrict_getElem {ω : ℕ → ι} {n k : ℕ} (hk : k < n) :
    (seqRestrict ω n)[k]'(by simpa using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [seqRestrict_succ, ih (Nat.succ_lt_succ_iff.mp hk)]

private lemma seqRestrict_eq_of_forall_eq {x y : ℕ → ι} {n : ℕ} (h : ∀ k < n, x k = y k) :
    seqRestrict x n = seqRestrict y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [seqRestrict_succ, seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
      ih (x := seqShift x) (y := seqShift y) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

/-- Shorter prefixes of an infinite sequence are prefixes of longer ones. -/
lemma seqRestrict_prefix_of_le (ω : ℕ → ι) {m n : ℕ} (hmn : m ≤ n) :
    seqRestrict ω m <+: seqRestrict ω n :=
  ⟨(seqRestrict ω n).drop m,
    by rw [← wordTruncate_seqRestrict hmn, wordTruncate_def, List.take_append_drop]⟩

/-- Shifting `Dynamics.seqAppendWord w ω` by `w.length` recovers `ω`. -/
lemma seqShift_iter_seqAppendWord (w : Word ι) (ω : ℕ → ι) :
    seqShift^[w.length] (seqAppendWord w ω) = ω := by
  induction w with
  | nil => rfl
  | cons i t ih => simp [List.length_cons, Function.iterate_succ_apply, ih]

/-- Maximum contraction ratio over a finite nonempty alphabet is strictly below $1$. -/
lemma sup_r_lt_one [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr1 : ∀ i, r i < 1) :
    Finset.univ.sup' Finset.univ_nonempty r < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i

/-- Upper bound $r_w \le r_{\max}^{|w|}$ for word products. -/
lemma wordProd_le_pow_sup [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (w : Word ι) :
    wordProd r w ≤ (Finset.univ.sup' Finset.univ_nonempty r) ^ w.length := by
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ :=
    (hr0 (Classical.arbitrary ι)).trans (Finset.le_sup' r (Finset.mem_univ _))
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) ih (wordProd_nonneg hr0 u) hρ0

private lemma exists_wordMap_zero_cauchy [Finite ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (ω : ℕ → ι) :
    ∃ x : ℝ, Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) 0) atTop (𝓝 x) := by
  cases nonempty_fintype ι
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  let C := Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (S i 0) 0
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ C (sup_r_lt_one fun i ↦
    (hsim i).lt_one) fun n ↦ ?_)
  rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
    IsContractingSimilarity.dist_wordMap hsim]
  have hp := (wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) (seqRestrict ω n)).trans_eq
    (by rw [length_seqRestrict])
  have hd : dist 0 (S (ω n) 0) ≤ C := by
    rw [dist_comm]; exact Finset.le_sup' (fun i ↦ dist (S i 0) 0) (Finset.mem_univ _)
  exact (mul_le_mul hp hd dist_nonneg (pow_nonneg ((hsim (Classical.arbitrary ι)).pos.le.trans
    (Finset.le_sup' r (Finset.mem_univ _))) n)).trans_eq (mul_comm _ _)

/-- Finite-word iterates $S_{[\omega]_n}(0)$ converge to `Dynamics.simCodingMap S ω`. -/
theorem tendsto_wordMap_zero_simCodingMap [Finite ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i))
    (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) 0) atTop (𝓝 (simCodingMap S ω)) :=
  tendsto_nhds_limUnder (exists_wordMap_zero_cauchy hsim ω)

/-- Symbolic prepend equivariance: $\pi_S(i\omega) = S_i(\pi_S(\omega))$. -/
theorem simCodingMap_seqPrepend [Finite ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (i : ι) (ω : ℕ → ι) :
    simCodingMap S (seqPrepend i ω) = S i (simCodingMap S ω) := by
  have h1 := ((hsim i).continuous.tendsto _).comp (tendsto_wordMap_zero_simCodingMap hsim ω)
  have h2 := (tendsto_wordMap_zero_simCodingMap hsim (seqPrepend i ω)).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict (seqPrepend i ω) (n + 1)) 0) atTop _ at h2
  rw [show (fun n : ℕ ↦ wordMap S (seqRestrict (seqPrepend i ω) (n + 1)) 0) =
      fun n : ℕ ↦ S i (wordMap S (seqRestrict ω n) 0) by ext n; simp] at h2
  exact tendsto_nhds_unique h2 h1

/-- Symbolic word equivariance: $\pi_S(w\omega) = S_w(\pi_S(\omega))$. -/
theorem simCodingMap_seqAppendWord [Finite ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (w : Word ι)
    (ω : ℕ → ι) :
    simCodingMap S (seqAppendWord w ω) = wordMap S w (simCodingMap S ω) := by
  induction w with
  | nil => rfl
  | cons i u ih => simp [simCodingMap_seqPrepend hsim, ih]

/-- Agreement between `Dynamics.simCodingMap S` and `Dynamics.existsUnique_codingMap`. -/
theorem isCodingMap_simCodingMap [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    IsCodingMap S ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
      (simCodingMap S) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  obtain ⟨π, hπ, _⟩ := existsUnique_codingMap hhyp
  have hEq : simCodingMap S = π := funext fun ω ↦ by
    let ρ := Finset.univ.sup' Finset.univ_nonempty r
    have hρ0 : 0 ≤ ρ := (hsim (Classical.arbitrary ι)).pos.le.trans
      (Finset.le_sup' r (Finset.mem_univ _))
    let M : ℝ := sSup ((fun y ↦ dist 0 y) '' K)
    have hbd : ∀ n : ℕ, dist (wordMap S (seqRestrict ω n) 0) (π ω) ≤ ρ ^ n * M := by
      intro n
      rcases hπ.mem_ifsCell_seqRestrict ω n with ⟨y, hyK, hy_eq⟩
      rw [← hy_eq, IsContractingSimilarity.dist_wordMap hsim]
      exact mul_le_mul ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le)
          (seqRestrict ω n)).trans_eq (by rw [length_seqRestrict]))
        (le_csSup (hhyp.attractor.isCompact.image (continuous_const.dist continuous_id)).bddAbove
          ⟨y, hyK, rfl⟩) dist_nonneg (pow_nonneg hρ0 n)
    exact tendsto_nhds_unique (tendsto_wordMap_zero_simCodingMap hsim ω) <|
      tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
          (sup_r_lt_one fun i ↦ (hsim i).lt_one)).mul_const M) (fun _ ↦ dist_nonneg) hbd
  exact hEq ▸ hπ

/-- The range of `Dynamics.simCodingMap S` equals the Hutchinson–Barnsley attractor. -/
theorem range_simCodingMap_eq_attractor [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    Set.range (simCodingMap S) =
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  (isCodingMap_simCodingMap hsim).range_eq

/-- `Dynamics.simCodingMap` is continuous on the discrete product space $\mathbb{N} \to \iota$. -/
theorem continuous_simCodingMap [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    Continuous (simCodingMap S) := by
  cases nonempty_fintype ι
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  have hπ := isCodingMap_simCodingMap hsim
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let ρ : ℝ := (Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0)
  have htend :
      Tendsto (fun n : ℕ ↦ ρ ^ n * Metric.diam (hhyp.attractor : Set ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
      (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hcyl_open : IsOpen (PiNat.wordCylinder (seqRestrict ω N)) := by
    rw [show PiNat.wordCylinder (seqRestrict ω N) =
        ⋂ k : Fin (seqRestrict ω N).length,
          (fun y : ℕ → ι ↦ y k) ⁻¹' {(seqRestrict ω N)[k]} by
      ext y; simp [PiNat.mem_wordCylinder_iff, Fin.forall_iff]]
    exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.val)
  have hω_mem : ω ∈ PiNat.wordCylinder (seqRestrict ω N) := PiNat.mem_wordCylinder_iff.mpr
    fun k hk ↦ (seqRestrict_getElem (by simpa [length_seqRestrict] using hk)).symm
  refine Filter.mem_of_superset (hcyl_open.mem_nhds hω_mem) fun τ hτ ↦ ?_
  have hτ_eq : seqRestrict τ N = seqRestrict ω N := seqRestrict_eq_of_forall_eq fun k hk ↦
    (PiNat.mem_wordCylinder_iff.mp hτ k (by simpa [length_seqRestrict] using hk)).trans
      (seqRestrict_getElem hk)
  have hdist := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell hhyp.continuous hhyp.attractor.isCompact _).isBounded
    (hτ_eq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have hdiam := diam_ifsCell_le hhyp hhyp.attractor.isCompact.isBounded (seqRestrict ω N)
  rw [length_seqRestrict] at hdiam; exact (hdist.trans hdiam).trans_lt (hN N le_rfl)

/-- Measurability of `Dynamics.simCodingMap`. -/
theorem measurable_simCodingMap [Finite ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    Measurable (simCodingMap S) := by
  classical
  cases nonempty_fintype ι
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦ wordMap S (seqRestrict ω n) 0)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ tendsto_wordMap_zero_simCodingMap hsim ω)
  have heq : (fun ω : ℕ → ι ↦ wordMap S (seqRestrict ω n) 0) = fun ω ↦
      ∑ w ∈ wordsOfLengthFinset ι n,
        if ω ∈ PiNat.wordCylinder w then wordMap S w 0 else 0 := by
    ext ω; rw [Finset.sum_eq_single (seqRestrict ω n)]
    · simp [PiNat.mem_wordCylinder_iff.mpr fun k hk ↦
        (seqRestrict_getElem (by simpa [length_seqRestrict] using hk)).symm]
    · intro w hw hne
      have hnot : ω ∉ PiNat.wordCylinder w := fun hmem ↦ hne <| List.ext_getElem
        (by simp [mem_wordsOfLengthFinset_iff.mp hw]) fun k hk _ ↦ by
          rw [seqRestrict_getElem (by simpa [mem_wordsOfLengthFinset_iff.mp hw] using hk)]
          exact (PiNat.mem_wordCylinder_iff.mp hmem k hk).symm
      simp [hnot]
    · intro hnot; exact absurd (mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω n)) hnot
  rw [heq]
  refine Finset.measurable_sum _ fun w _ ↦ Measurable.ite ?_ measurable_const measurable_const
  rw [show PiNat.wordCylinder w =
      ⋂ k : Fin w.length, (fun y : ℕ → ι ↦ y k) ⁻¹' {w[k]} by
    ext y; simp [PiNat.mem_wordCylinder_iff, Fin.forall_iff]]
  exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k.val) MeasurableSet.of_discrete

/-- Agreement between `Dynamics.simCodingMap` and `Dynamics.affineSimCodingMap`. -/
theorem simCodingMap_affineSimIFS [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (ω : ℕ → ι) :
    simCodingMap (affineSimIFS r t) ω = affineSimCodingMap r t ω :=
  (tendsto_wordMap_zero_affineSimCodingMap hr0 hr1 ω).limUnder_eq

/-- The natural self-similar measure $\mu = (\pi_S)_* \mathbb{P}$ with weights $p_i = r_i^s$. -/
noncomputable def naturalSelfSimilarMeasure [Fintype ι] (S : ι → ℝ → ℝ) (r : ι → ℝ)
    (s : ℝ) : Measure ℝ :=
  let _ : MeasurableSpace ι := ⊤
  (bernoulliSymMeasure fun i ↦ (r i) ^ s).map (simCodingMap S)

/-- Definitional unfolding of `Dynamics.naturalSelfSimilarMeasure`. -/
lemma naturalSelfSimilarMeasure_def [Fintype ι] (S : ι → ℝ → ℝ) (r : ι → ℝ)
    (s : ℝ) :
    naturalSelfSimilarMeasure S r s =
      let _ : MeasurableSpace ι := ⊤
      (bernoulliSymMeasure fun i ↦ (r i) ^ s).map (simCodingMap S) := rfl

/-- Agreement between `Dynamics.naturalSelfSimilarMeasure` for `Dynamics.affineSimIFS r t` and
`Dynamics.bernoulliSelfSimilarMeasure`. -/
theorem naturalSelfSimilarMeasure_affineSimIFS [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (s : ℝ) :
    naturalSelfSimilarMeasure (affineSimIFS r t) r s =
      bernoulliSelfSimilarMeasure r t (fun i ↦ (r i) ^ s) := by
  have htop : (‹MeasurableSpace ι›) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ MeasurableSet.of_discrete
  have hfun : simCodingMap (affineSimIFS r t) = affineSimCodingMap r t :=
    funext (simCodingMap_affineSimIFS hr0 hr1)
  rw [naturalSelfSimilarMeasure_def, bernoulliSelfSimilarMeasure_def, hfun]
  exact congrArg (fun (m : MeasurableSpace ι) ↦
    (@bernoulliSymMeasure ι _ m fun i ↦ (r i) ^ s).map (affineSimCodingMap r t)) htop.symm

/-- Finite sums of measures evaluate pointwise on sets. -/
lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- `Dynamics.naturalSelfSimilarMeasure` is a probability measure whenever $\sum_i r_i^s = 1$. -/
theorem isProbabilityMeasure_naturalSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) :
    IsProbabilityMeasure (naturalSelfSimilarMeasure S r s) := by
  let _ : MeasurableSpace ι := ⊤
  have hprob0 : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal ((r i) ^ s) • Measure.dirac i) :=
    ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ Real.rpow_nonneg (hsim i).pos.le s), hdim]⟩
  rw [naturalSelfSimilarMeasure_def,
    Measure.isProbabilityMeasure_map_iff (measurable_simCodingMap hsim).aemeasurable,
    bernoulliSymMeasure_def]
  infer_instance

/-- `Dynamics.naturalSelfSimilarMeasure` assigns zero mass to the complement of the attractor. -/
theorem naturalSelfSimilarMeasure_attractor_compl [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) (s : ℝ) :
    naturalSelfSimilarMeasure S r s
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)ᶜ = 0 := by
  let _ : MeasurableSpace ι := ⊤
  have hcomp := (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  rw [naturalSelfSimilarMeasure_def,
    Measure.map_apply (measurable_simCodingMap hsim) hcomp.isClosed.measurableSet.compl,
    ← range_simCodingMap_eq_attractor hsim,
    show simCodingMap S ⁻¹' (Set.range (simCodingMap S))ᶜ = ∅ by ext ω; simp, measure_empty]

/-- If every branch $S_i$ maps $[0, 1]$ into $[0, 1]$, `Dynamics.naturalSelfSimilarMeasure` is
supported on $[0, 1]$. -/
theorem naturalSelfSimilarMeasure_Icc_compl [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) (s : ℝ) :
    naturalSelfSimilarMeasure S r s (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
      Icc (0 : ℝ) 1 := by
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim)
      isClosed_Icc (nonempty_Icc.mpr zero_le_one) hmap
  exact measure_mono_null (compl_subset_compl.mpr hsub)
    (naturalSelfSimilarMeasure_attractor_compl hsim s)

private lemma measurable_seqPrepend' [MeasurableSpace ι] (i : ι) :
    Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp [seqPrepend]
    | succ k => simpa [seqPrepend] using measurable_pi_apply k

/-- Measurability of prepending a finite word on the product space $\mathbb{N} \to \iota$. -/
lemma measurable_seqAppendWord [MeasurableSpace ι] (w : Word ι) :
    Measurable (seqAppendWord w : (ℕ → ι) → ℕ → ι) := by
  induction w with
  | nil =>
    have : (seqAppendWord ([] : Word ι) : (ℕ → ι) → ℕ → ι) = id := funext fun _ ↦ rfl
    rw [this]; exact measurable_id
  | cons i t ih =>
    have : (seqAppendWord (i :: t) : (ℕ → ι) → ℕ → ι) =
        seqPrepend i ∘ seqAppendWord t := funext fun _ ↦ rfl
    rw [this]; exact (measurable_seqPrepend' i).comp ih

private lemma sum_wordsOfLengthFinset_succ [Fintype ι] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : Word ι → M) :
    ∑ w ∈ wordsOfLengthFinset ι (n + 1), f w =
      ∑ i : ι, ∑ u ∈ wordsOfLengthFinset ι n, f (i :: u) := by
  classical
  let g : ι × Word ι → Word ι := fun p ↦ p.1 :: p.2
  have hg_inj : Set.InjOn g (((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n : Finset _) :
      Set (ι × Word ι)) := by
    rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ _ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  have himg : ((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n).image g =
      wordsOfLengthFinset ι (n + 1) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      mem_wordsOfLengthFinset_iff, g]
    constructor
    · rintro ⟨⟨i, u⟩, hu, rfl⟩; simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons i u => exact ⟨⟨i, u⟩, Nat.succ.inj hw, rfl⟩
  rw [← himg, Finset.sum_image hg_inj, Finset.sum_product]

private lemma bernoulliSymMeasure_eq_sum_map_seqPrepend [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [finset_sum_measure_apply]
        simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
  symm; refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  let s' : Finset ℕ := (Finset.range (s.sup id)).filter fun k ↦ k + 1 ∈ s
  have hs'_mem : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦ by
    simp only [s', Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hk ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := id) hk)
  have hpre : ∀ i : ι, seqPrepend i ⁻¹' Set.pi (s : Set ℕ) u =
      if 0 ∈ s then if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅
      else Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) := fun i ↦ by
    ext ω; by_cases h0 : 0 ∈ s <;> [by_cases hi : i ∈ u 0; skip]
    · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => simpa using hi | succ k => exact h k hn⟩
    · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe,
        mem_empty_iff_false, iff_false, not_forall]; exact ⟨0, h0, by simpa using hi⟩
    · simp only [h0, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => exact (h0 hn).elim | succ k => exact h k hn⟩
  have hprod_s' : ∏ k ∈ s', μ₀ (u (k + 1)) = ∏ n ∈ s.erase 0, μ₀ (u n) :=
    Finset.prod_nbij (· + 1) (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
      (hs'_mem k).mp hk⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
        obtain ⟨hn0, hns⟩ := Finset.mem_erase.mp hn
        cases n with
        | zero => exact (hn0 rfl).elim
        | succ k => exact ⟨k, (hs'_mem k).mpr hns, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]
  simp_rw [Measure.map_apply (measurable_seqPrepend' _)
    (MeasurableSet.pi s.countable_toSet fun n hn ↦ hu n hn), hpre]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte]
    have hterm : ∀ i : ι, ENNReal.ofReal (p i) * bernoulliSymMeasure p
          (if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅) =
        (ENNReal.ofReal (p i) * (if i ∈ u 0 then 1 else 0)) * ∏ k ∈ s', μ₀ (u (k + 1)) :=
      fun i ↦ by
        split_ifs
        · rw [mul_one, bernoulliSymMeasure_def,
            Measure.infinitePi_pi _ fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk)]
        · simp
    simp_rw [hterm, ← Finset.sum_mul, hprod_s']
    rw [show (∑ i : ι, ENNReal.ofReal (p i) * if i ∈ u 0 then (1 : ℝ≥0∞) else 0) =
          μ₀ (u 0) by
        change _ = (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) (u 0)
        rw [finset_sum_measure_apply]
        simp [Measure.dirac_apply' _ (hu 0 h0), Set.indicator_apply],
      Finset.mul_prod_erase s (fun n ↦ μ₀ (u n)) h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_mul, show (∑ i : ι, ENNReal.ofReal (p i)) = 1 by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one],
      one_mul, bernoulliSymMeasure_def,
      Measure.infinitePi_pi _ (fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk)), hprod_s',
      Finset.erase_eq_of_notMem h0]

/-- Iterated cylinder decomposition of `Dynamics.bernoulliSymMeasure` over length-$n$ words. -/
theorem bernoulliSymMeasure_eq_sum_wordsOfLength [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    bernoulliSymMeasure p = ∑ w ∈ wordsOfLengthFinset ι n,
      ENNReal.ofReal (wordProd p w) • (bernoulliSymMeasure p).map (seqAppendWord w) := by
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, wordProd_nil, ENNReal.ofReal_one, one_smul]
    have : (seqAppendWord ([] : Word ι) : (ℕ → ι) → ℕ → ι) = id := funext fun _ ↦ rfl
    rw [this, Measure.map_id]
  | succ n ih =>
    conv_lhs => rw [bernoulliSymMeasure_eq_sum_map_seqPrepend hp0 hp1]
    rw [sum_wordsOfLengthFinset_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [ih]
    ext A hA
    have hi : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqPrepend' i
    rw [smul_apply, smul_eq_mul, Measure.map_apply hi hA, finset_sum_measure_apply,
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (measurable_seqAppendWord u) (hi hA),
      Measure.map_apply (measurable_seqAppendWord (i :: u)) hA, wordProd_cons,
      ENNReal.ofReal_mul (hp0 i), mul_assoc]
    rfl

/-- Self-similarity equation $\mu = \sum_{i \in \iota} r_i^s (S_i)_* \mu$. -/
theorem naturalSelfSimilarMeasure_eq_sum_map [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) :
    naturalSelfSimilarMeasure S r s =
      ∑ i : ι, ENNReal.ofReal ((r i) ^ s) • (naturalSelfSimilarMeasure S r s).map (S i) := by
  let _ : MeasurableSpace ι := ⊤
  have hmeas : Measurable (simCodingMap S) := measurable_simCodingMap hsim
  ext A hA
  rw [naturalSelfSimilarMeasure_def, Measure.map_apply hmeas hA, finset_sum_measure_apply,
    show bernoulliSymMeasure (fun i ↦ (r i) ^ s) (simCodingMap S ⁻¹' A) =
        ∑ i : ι, ENNReal.ofReal ((r i) ^ s) *
          (bernoulliSymMeasure (fun i ↦ (r i) ^ s)).map (seqPrepend i)
            (simCodingMap S ⁻¹' A) by
      conv_lhs => rw [bernoulliSymMeasure_eq_sum_map_seqPrepend
        (fun i ↦ Real.rpow_nonneg (hsim i).pos.le s) hdim]
      rw [finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : Measurable (S i) := (hsim i).continuous.measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_seqPrepend' i) (hmeas hA), Measure.map_apply hf hA,
    Measure.map_apply hmeas (hf hA),
    show seqPrepend i ⁻¹' (simCodingMap S ⁻¹' A) = simCodingMap S ⁻¹' (S i ⁻¹' A) by
      ext ω; simp [simCodingMap_seqPrepend hsim i ω]]

private lemma measure_eq_sum_wordsOfLength [Fintype ι] {S : ι → ℝ → ℝ}
    (hS : ∀ i, Continuous (S i)) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {ν : Measure ℝ} (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (S i)) (n : ℕ) :
    ν = ∑ w ∈ wordsOfLengthFinset ι n,
      ENNReal.ofReal (wordProd p w) • ν.map (wordMap S w) := by
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, wordProd_nil, ENNReal.ofReal_one, one_smul]
    have : (wordMap S ([] : Word ι) : ℝ → ℝ) = id := funext fun _ ↦ rfl
    rw [this, Measure.map_id]
  | succ n ih =>
    conv_lhs => rw [hν]
    rw [sum_wordsOfLengthFinset_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [ih]
    ext A hA
    have hi : Measurable (S i) := (hS i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hi hA, finset_sum_measure_apply,
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_wordMap hS u).measurable (hi hA),
      Measure.map_apply (continuous_wordMap hS (i :: u)).measurable hA, wordProd_cons,
      ENNReal.ofReal_mul (hp0 i), mul_assoc,
      show wordMap S u ⁻¹' (S i ⁻¹' A) = wordMap S (i :: u) ⁻¹' A by
        ext x; simp [wordMap_cons]]

/-- **Uniqueness of the natural self-similar measure**: any Borel probability measure $\nu$ on
$\mathbb{R}$ satisfying $\nu = \sum_{i \in \iota} r_i^s (S_i)_* \nu$ coincides with
`Dynamics.naturalSelfSimilarMeasure S r s`. -/
theorem eq_naturalSelfSimilarMeasure_of_eq_sum_map [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = ∑ i : ι, ENNReal.ofReal ((r i) ^ s) • ν.map (S i)) :
    ν = naturalSelfSimilarMeasure S r s := by
  let μ := naturalSelfSimilarMeasure S r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have hμ_eq := naturalSelfSimilarMeasure_eq_sum_map hsim hdim
  have hp0 : ∀ i, 0 ≤ (r i) ^ s := fun i ↦ Real.rpow_nonneg (hsim i).pos.le s
  have hint_eq : ∀ (f : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, |f x| ≤ 1) →
      ∫ x, f x ∂ν = ∫ x, f x ∂μ := fun f L hfL hfb ↦ by
    have hf_cont : Continuous f := hfL.continuous
    let ρ := Finset.univ.sup' Finset.univ_nonempty r
    have hρ0 : 0 ≤ ρ := (hsim (Classical.arbitrary ι)).pos.le.trans
      (Finset.le_sup' r (Finset.mem_univ _))
    have hdiff_le : ∀ n : ℕ, |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤
        ∫ p : ℝ × ℝ, min (2 : ℝ) ((L : ℝ) * ρ ^ n * dist p.1 p.2) ∂(ν.prod μ) := by
      intro n
      have hsplit : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
          m = ∑ w ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd (fun i ↦ (r i) ^ s) w) • m.map (wordMap S w) →
          ∫ x, f x ∂m = ∑ w ∈ wordsOfLengthFinset ι n,
            wordProd (fun i ↦ (r i) ^ s) w * ∫ x, f (wordMap S w x) ∂m := fun m _ hm ↦ by
        conv_lhs => rw [hm]
        rw [integral_finsetSum_measure fun w _ ↦
          (Integrable.of_bound hf_cont.aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)).smul_measure
            ENNReal.ofReal_ne_top]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (wordProd_nonneg hp0 w), smul_eq_mul,
          integral_map (continuous_wordMap (fun i ↦ (hsim i).continuous) w).aemeasurable
            hf_cont.aestronglyMeasurable]
      rw [hsplit ν (measure_eq_sum_wordsOfLength (fun i ↦ (hsim i).continuous) hp0 hν n),
        hsplit μ (measure_eq_sum_wordsOfLength (fun i ↦ (hsim i).continuous) hp0 hμ_eq n),
        ← Finset.sum_sub_distrib]
      have hterm : ∀ w ∈ wordsOfLengthFinset ι n,
          |wordProd (fun i ↦ (r i) ^ s) w * ∫ x, f (wordMap S w x) ∂ν -
            wordProd (fun i ↦ (r i) ^ s) w * ∫ x, f (wordMap S w x) ∂μ| ≤
          wordProd (fun i ↦ (r i) ^ s) w *
            ∫ p : ℝ × ℝ, min (2 : ℝ) ((L : ℝ) * ρ ^ n * dist p.1 p.2) ∂(ν.prod μ) :=
        fun w hw ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (wordProd_nonneg hp0 w)]
          refine mul_le_mul_of_nonneg_left ?_ (wordProd_nonneg hp0 w)
          have hSw := continuous_wordMap (fun i ↦ (hsim i).continuous) w
          have hbd2 : ∀ p : ℝ × ℝ, |f (wordMap S w p.1) - f (wordMap S w p.2)| ≤ 2 :=
            fun p ↦ (abs_sub _ _).trans ((add_le_add (hfb _) (hfb _)).trans (by norm_num))
          have hint_w : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
              Integrable (fun x ↦ f (wordMap S w x)) m := fun m _ ↦ Integrable.of_bound
            (hf_cont.comp hSw).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb _)
          have hint_prod :
              Integrable (fun p : ℝ × ℝ ↦ f (wordMap S w p.1) - f (wordMap S w p.2))
                (ν.prod μ) := Integrable.of_bound
            (((hf_cont.comp hSw).comp continuous_fst).sub
              ((hf_cont.comp hSw).comp continuous_snd)).aestronglyMeasurable 2
            (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hbd2 p)
          rw [show ∫ x, f (wordMap S w x) ∂ν - ∫ y, f (wordMap S w y) ∂μ =
              ∫ p : ℝ × ℝ, (f (wordMap S w p.1) - f (wordMap S w p.2)) ∂(ν.prod μ) by
            rw [integral_prod _ hint_prod]
            simp_rw [integral_sub (integrable_const _) (hint_w μ), integral_const,
              Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
            rw [integral_sub (hint_w ν) (integrable_const _), integral_const, Measure.real_def,
              measure_univ, ENNReal.toReal_one, one_smul]]
          have hint_min :
              Integrable (fun p : ℝ × ℝ ↦ min (2 : ℝ) ((L : ℝ) * ρ ^ n * dist p.1 p.2))
                (ν.prod μ) :=
            Integrable.of_bound (continuous_const.min
              (continuous_const.mul continuous_dist)).aestronglyMeasurable 2
              (Eventually.of_forall fun p ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
                  (mul_nonneg (mul_nonneg L.coe_nonneg (pow_nonneg hρ0 n)) dist_nonneg))]
                exact min_le_left _ _)
          refine abs_integral_le_integral_abs.trans (integral_mono hint_prod.abs hint_min fun p ↦
            le_min (hbd2 p) ?_)
          have h1 : |f (wordMap S w p.1) - f (wordMap S w p.2)| ≤
              (L : ℝ) * dist (wordMap S w p.1) (wordMap S w p.2) := by
            simpa [Real.dist_eq] using hfL.dist_le_mul (wordMap S w p.1) (wordMap S w p.2)
          have h2 : dist (wordMap S w p.1) (wordMap S w p.2) ≤ ρ ^ n * dist p.1 p.2 := by
            rw [IsContractingSimilarity.dist_wordMap hsim]
            exact mul_le_mul_of_nonneg_right ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le)
              w).trans_eq (by rw [mem_wordsOfLengthFinset_iff.mp hw])) dist_nonneg
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq (by ring))
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq <| by
        rw [← Finset.sum_mul, sum_wordsOfLengthFinset_wordProd, hdim, one_pow, one_mul])
    have htend0 :
        Tendsto (fun n : ℕ ↦
          ∫ p : ℝ × ℝ, min (2 : ℝ) ((L : ℝ) * ρ ^ n * dist p.1 p.2) ∂(ν.prod μ))
          atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂(ν.prod μ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun n ↦
          (continuous_const.min (continuous_const.mul continuous_dist)).aestronglyMeasurable)
        (integrable_const 2) (fun n ↦ Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
            (mul_nonneg (mul_nonneg L.coe_nonneg (pow_nonneg hρ0 n)) dist_nonneg))]
          exact min_le_left _ _) (Eventually.of_forall fun p ↦ ?_)
      have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
        (sup_r_lt_one fun i ↦ (hsim i).lt_one)).const_mul (L : ℝ)).mul_const (dist p.1 p.2)
      rw [mul_zero, zero_mul] at ht
      simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
        (tendsto_const_nhds (x := (2 : ℝ))).min ht
    exact sub_eq_zero.mp <| abs_nonpos_iff.mp <|
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hdiff_le
  refine Measure.ext_of_Iic ν μ fun c ↦ ?_
  let g : ℕ → ℝ → ℝ := fun k x ↦ max 0 (min 1 (1 - (k : ℝ) * (x - c)))
  have hg_lip : ∀ k : ℕ, LipschitzWith k (g k) := fun k ↦ by
    have h1 : LipschitzWith k (fun x : ℝ ↦ 1 - (k : ℝ) * (x - c)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq,
          show 1 - (k : ℝ) * (x - c) - (1 - (k : ℝ) * (y - c)) = -(k : ℝ) * (x - y) by ring,
          abs_mul, abs_neg, Nat.abs_cast, NNReal.coe_natCast]
    exact (h1.const_min (1 : ℝ)).const_max (0 : ℝ)
  have hg_bd : ∀ k x, |g k x| ≤ 1 := fun k x ↦
    abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min 1 (1 - (k : ℝ) * (x - c)))],
      max_le (by norm_num) (min_le_left _ _)⟩
  have hg_tend : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ g k x) atTop
      (𝓝 ((Iic c).indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ≤ c
    · rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      dsimp [g]; rw [min_eq_left (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
        max_eq_right zero_le_one]
    · rw [indicator_of_notMem hx]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - c))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_gt : 1 < (k : ℝ) * (x - c) :=
        (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge hx))).mp (hN.trans_le (Nat.cast_le.mpr hk))
      have hmin_le : min (1 : ℝ) (1 - (k : ℝ) * (x - c)) ≤ 0 :=
        (min_le_right (1 : ℝ) (1 - (k : ℝ) * (x - c))).trans (by linarith)
      dsimp [g]
      exact max_eq_left hmin_le
  have hg_int_tend : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂m) atTop (𝓝 (m.real (Iic c))) := fun m _ ↦ by
    rw [show m.real (Iic c) = ∫ x, (Iic c).indicator (fun _ ↦ (1 : ℝ)) x ∂m by
      simp [integral_indicator measurableSet_Iic, Measure.real_def]]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hg_lip k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd k x)
      (Eventually.of_forall hg_tend)
  have hreal_eq : ν.real (Iic c) = μ.real (Iic c) := tendsto_nhds_unique (hg_int_tend ν) <| by
    simpa only [fun k ↦ hint_eq (g k) k (hg_lip k) (hg_bd k)] using hg_int_tend μ
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Iic c)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (Iic c))]
  exact congrArg ENNReal.ofReal hreal_eq

end CodingMapAndNaturalMeasure

end Dynamics
