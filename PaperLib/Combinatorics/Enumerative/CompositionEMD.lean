module

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.Young.BoxSymmetricDiff
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import PaperLib.Combinatorics.Young.RowLens

/-!
# Weak Integer Compositions, Earth Mover's Distance, and Symmetric-Difference Identities

This module develops the enumerative combinatorics of weak integer compositions, their bijection
with rectangular Young diagrams, the one-dimensional Earth Mover's Distance (EMD) together with its
Young-diagram symmetric-difference and optimal-transport (`TauCeti.wassersteinEDist`) bridges, and
La Haye's symmetric-difference identity over finite power sets:

1. **Weak integer compositions (`weakCompositionsFin`)**:
   Defined as `boundedWeakCompositions (fun _ : Fin n ↦ s) s`, characterizing `Fin n → ℕ` tuples
   with `∑ i, α i = s`. We prove boundary evaluations, exact nonemptiness (`1 ≤ n ∨ s = 0`),
   Erickson's canonical bijection
   `weakCompEquivBoxDiagram : ↥(weakCompositionsFin s n) ≃ YoungDiagram.BoxDiagram s (n - 1)`
   with column-length, row-length, conjugate-multiplicity, and size APIs, and the stars-and-bars
   enumeration `(s + n - 1).choose s`.
2. **One-dimensional Earth Mover's Distance (`compositionPref`, `compositionEMD`)**:
   Defined via zero-padded prefix sums `compositionPref α k` as
   `∑ k ∈ Finset.range (max p q - 1), |(compositionPref α k : ℤ) - compositionPref β k|`.
   We establish metric properties (diagonal vanishing, symmetry, equal-sum padding invariance,
   and triangle inequality), tail-zero and tail-decrement identities, and the Young-diagram
   symmetric-difference bridge: `(weakCompEquivBoxDiagram s hn α).val.symmDiffCard
   (weakCompEquivBoxDiagram s hn β).val = compositionEMD α.val β.val`.
3. **Optimal transport / Wasserstein bridge (`histogramMeasure`,
   `wassersteinEDist_one_histogramMeasure`)**:
   For `α : Fin n → ℕ` with `0 < ∑ j, α j`, `histogramMeasure α` is the empirical probability law
   supported on `{1, ..., n}` with mass `α i / ∑ j, α j` at `(i : ℝ) + 1`. We compute
   `ProbabilityTheory.cdf (histogramMeasure α)` explicitly as a step function and deduce from
   `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub` that for `1 ≤ s` and
   `α ∈ weakCompositionsFin s p`, `β ∈ weakCompositionsFin s q`, `TauCeti.wassersteinEDist 1
   (histogramMeasure α) (histogramMeasure β) = ENNReal.ofReal ((compositionEMD α β : ℝ) / s)`.
4. **La Haye's symmetric-difference identity (`laHayeSum`)**:
   The double sum `∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), (X ∆ Y).card` evaluates to
   `n * 2 ^ (2 * n - 1)` and equals `∑ k ∈ Finset.Icc 1 n, k * (2 * n).choose k`.
5. **Nontrivial concrete witnesses**:
   Explicit evaluations over `Fin 4` and `Fin 2` verifying `weakCompositionsFin`,
   `weakCompEquivBoxDiagram`, `compositionEMD`, `compositionEMD_decLast`,
   `wassersteinEDist_one_histogramMeasure`, and `laHayeSum`.

## Main declarations

- `Combinatorics.weakCompositionsFin`, `Combinatorics.weakCompositionsFin_def`,
  `Combinatorics.mem_weakCompositionsFin_iff`, `Combinatorics.weakCompositionsFin_zero_left`,
  `Combinatorics.weakCompositionsFin_zero_right_of_pos`,
  `Combinatorics.weakCompositionsFin_zero_zero`, `Combinatorics.weakCompositionsFin_one_right`,
  `Combinatorics.weakCompositionsFin_nonempty_iff`.
- `Combinatorics.weakCompEquivBoxDiagram`, `Combinatorics.coe_weakCompEquivBoxDiagram`,
  `Combinatorics.colLen_weakCompEquivBoxDiagram`,
  `Combinatorics.colLen_weakCompEquivBoxDiagram_of_lt`,
  `Combinatorics.colLen_weakCompEquivBoxDiagram_of_le`,
  `Combinatorics.rowLen_weakCompEquivBoxDiagram`,
  `Combinatorics.count_rowLens_weakCompEquivBoxDiagram`,
  `Combinatorics.count_rowLens_weakCompEquivBoxDiagram_of_gt`,
  `Combinatorics.card_weakCompEquivBoxDiagram`,
  `Combinatorics.weakCompEquivBoxDiagram_symm_apply_coe`,
  `Combinatorics.card_weakCompositionsFin`, `Combinatorics.card_weakCompositionsFin_eq_ite`.
- `Combinatorics.compositionPref`, `Combinatorics.compositionPref_def`,
  `Combinatorics.compositionPref_eq_sum_filter`, `Combinatorics.compositionPref_of_le`,
  `Combinatorics.compositionPref_le_sum`, `Combinatorics.compositionPref_snoc_zero`,
  `Combinatorics.compositionEMD`, `Combinatorics.compositionEMD_def`,
  `Combinatorics.compositionEMD_self`, `Combinatorics.compositionEMD_comm`,
  `Combinatorics.compositionEMD_eq_sum_range_of_le`,
  `Combinatorics.compositionEMD_triangle_sameLen`, `Combinatorics.compositionEMD_triangle`,
  `Combinatorics.compositionEMD_snoc_zero_left`, `Combinatorics.compositionEMD_snoc_zero_right`,
  `Combinatorics.compositionEMD_decLast`, `Combinatorics.compositionEMD_eq_symmDiffCard`,
  `Combinatorics.compositionEMD_eq_zero_iff`.
- `Combinatorics.histogramMeasure`, `Combinatorics.histogramMeasure_def`,
  `Combinatorics.histogramMeasure_apply`, `Combinatorics.isProbabilityMeasure_histogramMeasure`,
  `Combinatorics.cdf_histogramMeasure_eq_div`, `Combinatorics.cdf_histogramMeasure_of_lt_one`,
  `Combinatorics.cdf_histogramMeasure_of_mem_Ico`, `Combinatorics.cdf_histogramMeasure_of_le`,
  `Combinatorics.cdf_histogramMeasure_eq_step`,
  `Combinatorics.wassersteinEDist_one_histogramMeasure`.
- `Combinatorics.laHayeSum`, `Combinatorics.laHayeSum_def`, `Combinatorics.laHayeSum_zero`,
  `Combinatorics.laHayeSum_eq`, `Combinatorics.laHayeSum_eq_sum_choose`.
- `Combinatorics.compositionEMD_witness_fin_four`, `Combinatorics.laHayeSum_witnesses`.

## References

* Rebecca Bourn, William Q. Erickson, *Palindromicity of the numerator of a statistical
  generating function*, arXiv:2307.02652 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset symmDiff ENNReal

namespace Combinatorics

/-! ### Weak integer compositions and rectangular Young diagram bijection -/

/-- The finite set of weak integer compositions of `s` into `n` parts, i.e., tuples
`α : Fin n → ℕ` whose entries sum to `s`. -/
noncomputable def weakCompositionsFin (s n : ℕ) : Finset (Fin n → ℕ) :=
  boundedWeakCompositions (fun _ : Fin n ↦ s) s

/-- Definitional unfolding of `Combinatorics.weakCompositionsFin`. -/
theorem weakCompositionsFin_def (s n : ℕ) :
    weakCompositionsFin s n = boundedWeakCompositions (fun _ : Fin n ↦ s) s := by
  rfl

/-- Membership characterization for `Combinatorics.weakCompositionsFin`:
`α ∈ weakCompositionsFin s n` if and only if `∑ i : Fin n, α i = s`. -/
@[simp, grind =]
theorem mem_weakCompositionsFin_iff {s n : ℕ} {α : Fin n → ℕ} :
    α ∈ weakCompositionsFin s n ↔ ∑ i : Fin n, α i = s := by
  rw [weakCompositionsFin_def, mem_boundedWeakCompositions_iff]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The unique weak composition of `0` into `n` parts is the zero tuple `0`. -/
@[simp]
theorem weakCompositionsFin_zero_left (n : ℕ) : weakCompositionsFin 0 n = {0} := by
  rw [weakCompositionsFin_def, boundedWeakCompositions_zero]

/-- There are no weak compositions of a positive integer `s` into `0` parts. -/
@[simp]
theorem weakCompositionsFin_zero_right_of_pos {s : ℕ} (hs : 0 < s) :
    weakCompositionsFin s 0 = ∅ := by
  ext α
  simp [hs.ne'.symm]

/-- The unique weak composition of `0` into `0` parts is the empty tuple `0`. -/
theorem weakCompositionsFin_zero_zero : weakCompositionsFin 0 0 = {0} :=
  weakCompositionsFin_zero_left 0

/-- The unique weak composition of `s` into `1` part is the constant tuple `fun _ ↦ s`. -/
@[simp]
theorem weakCompositionsFin_one_right (s : ℕ) :
    weakCompositionsFin s 1 = {fun _ ↦ s} := by
  ext α
  simp only [mem_weakCompositionsFin_iff, Finset.mem_singleton, Fin.sum_univ_one]
  constructor
  · intro h
    funext i
    fin_cases i
    exact h
  · rintro rfl
    rfl

/-- `weakCompositionsFin s n` is nonempty if and only if `1 ≤ n ∨ s = 0`. -/
@[simp]
theorem weakCompositionsFin_nonempty_iff (s n : ℕ) :
    (weakCompositionsFin s n).Nonempty ↔ 1 ≤ n ∨ s = 0 := by
  rw [weakCompositionsFin_def, boundedWeakCompositions_nonempty_iff]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := hn
    simp only [hn1, true_or, iff_true]
    exact Nat.le_mul_of_pos_left s hn

private def weakCompColLens {n : ℕ} (α : Fin n → ℕ) : Fin (n - 1) → ℕ :=
  fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j.val), α i

private lemma antitone_weakCompColLens {n : ℕ} (α : Fin n → ℕ) :
    Antitone (weakCompColLens α) := by
  intro j₁ j₂ hj
  refine Finset.sum_le_sum_of_subset ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hle : j₁.val ≤ j₂.val := hj
  omega

private lemma weakComp_fitsInBox {s n : ℕ} (hn : 1 ≤ n) (α : ↥(weakCompositionsFin s n)) :
    ((YoungDiagram.ofRowLensFin (weakCompColLens α.val)
      (antitone_weakCompColLens α.val)).transpose).FitsInBox s (n - 1) := by
  rw [YoungDiagram.fitsInBox_iff, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
  refine ⟨?_, YoungDiagram.colLen_zero_ofRowLensFin_le _ _⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le]
  · have hpos : 0 < n - 1 := by omega
    rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hpos⟩]
    have hsum := mem_weakCompositionsFin_iff.mp α.property
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hsum

private lemma sum_Ico_sub_succ_of_antitone {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ k ∈ Finset.Ico a (a + (m + 1)), (f k - f (k + 1)) =
        (∑ k ∈ Finset.Ico a (a + m), (f k - f (k + 1))) + (f (a + m) - f (a + m + 1)) := by
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    rw [hsum, ih (by omega) fun k hk1 hk2 ↦ hf k hk1 (by omega)]
    have hle1 : f (a + m) ≤ f a := by
      clear ih hsum
      induction m with
      | zero => simp
      | succ k ihk =>
        exact (hf (a + k) (by omega) (by omega)).trans
          (ihk (by omega) fun r hr1 hr2 ↦ hf r hr1 (by omega))
    have hle2 := hf (a + m) (by omega) (by omega)
    rw [show a + (m + 1) = a + m + 1 by omega]
    omega

private lemma colLen_last_eq_zero_of_boxDiagram {s n : ℕ}
    (lam : YoungDiagram.BoxDiagram s (n - 1)) : lam.val.colLen (n - 1) = 0 := by
  by_contra hne
  have hmem : (0, n - 1) ∈ lam.val :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
  have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hle := lam.rowLen_le 0
  omega

private def boxToWeakComp {s n : ℕ} (lam : YoungDiagram.BoxDiagram s (n - 1)) : Fin n → ℕ :=
  fun i ↦
    if i.val = n - 1 then s - lam.val.colLen 0
    else lam.val.colLen (n - 2 - i.val) - lam.val.colLen (n - 1 - i.val)

private lemma sum_filter_boxToWeakComp {s n : ℕ}
    (lam : YoungDiagram.BoxDiagram s (n - 1)) (j : Fin (n - 1)) :
    weakCompColLens (boxToWeakComp lam) j = lam.val.colLen j.val := by
  have hn2 : 2 ≤ n := by have := j.isLt; omega
  rw [weakCompColLens]
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j.val), boxToWeakComp lam i =
        ∑ k ∈ Finset.Ico j.val (n - 1), (lam.val.colLen k - lam.val.colLen (k + 1)) := by
    refine Finset.sum_bij (fun i _ ↦ n - 2 - i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨n - 2 - k, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hne : i.val ≠ n - 1 := by omega
      simp [boxToWeakComp, hne, show n - 2 - i.val + 1 = n - 1 - i.val by omega]
  rw [hbij, sum_Ico_sub_succ_of_antitone (by omega)
    (fun k _ _ ↦ lam.val.colLen_anti k (k + 1) (Nat.le_succ k)),
    colLen_last_eq_zero_of_boxDiagram lam, Nat.sub_zero]

private lemma sum_boxToWeakComp {s n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram.BoxDiagram s (n - 1)) :
    ∑ i : Fin n, boxToWeakComp lam i = s := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hcol : lam.val.colLen 0 = 0 := by
      simpa using colLen_last_eq_zero_of_boxDiagram lam
    simp [boxToWeakComp, hcol]
  · have hsplit : ∑ i : Fin n, boxToWeakComp lam i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2), boxToWeakComp lam i) +
          boxToWeakComp lam ⟨n - 1, by omega⟩ := by
      have hlast : (∑ i : Fin n, boxToWeakComp lam i) =
          (∑ i : Fin (n - 1), boxToWeakComp lam ⟨i.val, by omega⟩) +
            boxToWeakComp lam ⟨n - 1, by omega⟩ := by
        have hsum_cs := Fin.sum_univ_castSucc (fun i : Fin ((n - 1) + 1) ↦
          boxToWeakComp lam ⟨i.val, by omega⟩)
        have hcast : ∑ i : Fin n, boxToWeakComp lam i =
            ∑ i : Fin ((n - 1) + 1), boxToWeakComp lam ⟨i.val, by omega⟩ := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hcast, hsum_cs]
        rfl
      rw [hlast]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hcol0 := sum_filter_boxToWeakComp lam ⟨0, by omega⟩
    rw [weakCompColLens, Nat.sub_zero] at hcol0
    rw [hsplit, hcol0]
    simp only [boxToWeakComp, ↓reduceIte]
    have hle := lam.colLen_zero_le
    omega

/-- Canonical bijection between weak integer compositions `weakCompositionsFin s n` and rectangular
Young diagrams `YoungDiagram.BoxDiagram s (n - 1)` for `1 ≤ n`, sending `α` to
`(ofRowLensFin c hc).transpose` where `c j = ∑ i ≤ n - 2 - j, α i` (giving row lengths
`((n-1)^{α₀}, (n-2)^{α₁}, ..., 1^{α_{n-2}})`). -/
def weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ↥(weakCompositionsFin s n) ≃ YoungDiagram.BoxDiagram s (n - 1) where
  toFun α :=
    ⟨(YoungDiagram.ofRowLensFin (weakCompColLens α.val)
        (antitone_weakCompColLens α.val)).transpose,
      weakComp_fitsInBox hn α⟩
  invFun lam :=
    ⟨boxToWeakComp lam, mem_weakCompositionsFin_iff.mpr (sum_boxToWeakComp hn lam)⟩
  left_inv α := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val = n - 1
    · have hsum := mem_weakCompositionsFin_iff.mp α.property
      simp only [boxToWeakComp, hi, ↓reduceIte, YoungDiagram.colLen_transpose]
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · have h0 : i = 0 := Fin.ext (by omega)
        subst h0
        simpa [Fin.sum_univ_one] using hsum.symm
      · have hpos : 0 < n - 1 := by omega
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hpos⟩, weakCompColLens, Nat.sub_zero]
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin n ↦ k.val ≤ n - 2) α.val).symm
        rw [hsum] at hpart
        have hrest : Finset.univ.filter (fun k : Fin n ↦ ¬ k.val ≤ n - 2) = {i} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hrest, Finset.sum_singleton] at hpart
        omega
    · have hn2 : 2 ≤ n := by omega
      have hj1 : n - 2 - i.val < n - 1 := by omega
      simp only [boxToWeakComp, hi, ↓reduceIte, YoungDiagram.colLen_transpose]
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨n - 2 - i.val, hj1⟩, weakCompColLens]
      by_cases hi0 : i.val = 0
      · have hge : n - 1 ≤ n - 1 - i.val := by omega
        rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hge, Nat.sub_zero]
        have hfilt :
            Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 2 - i.val)) = {i} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
      · have hj2 : n - 1 - i.val < n - 1 := by omega
        rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨n - 1 - i.val, hj2⟩, weakCompColLens]
        have hsub1 :
            Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 2 - i.val)) =
              insert i
                (Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - i.val))) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : i ∉
            Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - i.val)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hsub1, Finset.sum_insert hnot]
        dsimp only
        omega
  right_inv lam := by
    apply Subtype.ext
    dsimp only
    rw [← lam.val.transpose_transpose]
    congr 1
    apply YoungDiagram.rowLen_injective
    funext j
    by_cases hj : j < n - 1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩, YoungDiagram.rowLen_transpose]
      exact sum_filter_boxToWeakComp lam ⟨j, hj⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj),
        YoungDiagram.rowLen_transpose]
      symm
      by_contra hne
      have hmem : (0, j) ∈ lam.val := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have hle := lam.rowLen_le 0
      omega

/-- Explicit `ofRowLensFin.transpose` description of `weakCompEquivBoxDiagram s hn α`. -/
theorem coe_weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n))
    (hc : Antitone fun j : Fin (n - 1) ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j.val), α.val i) :
    (weakCompEquivBoxDiagram s hn α).val =
      (YoungDiagram.ofRowLensFin
        (fun j : Fin (n - 1) ↦
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j.val),
            α.val i) hc).transpose := by
  rfl

/-- Column lengths of `weakCompEquivBoxDiagram s hn α` for every `j : ℕ`:
`colLen j = ∑ i with i + j + 2 ≤ n, α i`. -/
@[simp, grind =]
theorem colLen_weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) (j : ℕ) :
    (weakCompEquivBoxDiagram s hn α).val.colLen j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val + j + 2 ≤ n), α.val i := by
  change (YoungDiagram.ofRowLensFin (weakCompColLens α.val)
    (antitone_weakCompColLens α.val)).transpose.colLen j = _
  rw [YoungDiagram.colLen_transpose]
  by_cases hj : j < n - 1
  · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩, weakCompColLens]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj)]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega

/-- Column lengths of `weakCompEquivBoxDiagram s hn α` for `j < n - 1`. -/
theorem colLen_weakCompEquivBoxDiagram_of_lt (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) {j : ℕ} (hj : j < n - 1) :
    (weakCompEquivBoxDiagram s hn α).val.colLen j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j), α.val i := by
  rw [colLen_weakCompEquivBoxDiagram]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Columns `j ≥ n - 1` of `weakCompEquivBoxDiagram s hn α` are empty. -/
theorem colLen_weakCompEquivBoxDiagram_of_le (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) {j : ℕ} (hj : n - 1 ≤ j) :
    (weakCompEquivBoxDiagram s hn α).val.colLen j = 0 := by
  rw [colLen_weakCompEquivBoxDiagram]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- Row lengths of `weakCompEquivBoxDiagram s hn α`: row `r` has length equal to the number of
indices `j : Fin (n - 1)` with `r < ∑ i ≤ n - 2 - j, α i`. -/
theorem rowLen_weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) (r : ℕ) :
    (weakCompEquivBoxDiagram s hn α).val.rowLen r =
      (Finset.univ.filter fun j : Fin (n - 1) ↦
        r < ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 2 - j.val), α.val i).card := by
  change (YoungDiagram.ofRowLensFin (weakCompColLens α.val)
    (antitone_weakCompColLens α.val)).transpose.rowLen r = _
  rw [YoungDiagram.transpose_rowLen_ofRowLensFin]
  rfl

/-- Exact part multiplicities of `weakCompEquivBoxDiagram s hn α`: for `i < n - 1`, the part
`n - 1 - i` occurs `α i` times in `(weakCompEquivBoxDiagram s hn α).val.rowLens`. -/
theorem count_rowLens_weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) {i : ℕ} (hi : i < n - 1) :
    ((weakCompEquivBoxDiagram s hn α).val.rowLens : Multiset ℕ).count (n - 1 - i) =
      α.val ⟨i, by omega⟩ := by
  change ((YoungDiagram.ofRowLensFin (weakCompColLens α.val)
    (antitone_weakCompColLens α.val)).transpose.rowLens : Multiset ℕ).count (n - 1 - i) = _
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [Nat.sub_zero, YoungDiagram.count_transpose_rowLens_ofRowLensFin_eq (by omega)]
    simp only [weakCompColLens]
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - 1)) =
        {⟨0, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
  · have hlt : n - 1 - i < n - 1 := by omega
    have hpos : 0 < n - 1 - i := by omega
    rw [YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_lt _ _ hpos hlt]
    simp only [weakCompColLens]
    have hsub1 :
        Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - i - 1)) =
          insert ⟨i, by omega⟩
            (Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - i))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨i, by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun k : Fin n ↦ k.val ≤ n - 2 - (n - 1 - i)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hsub1, Finset.sum_insert hnot]
    omega

/-- No row of `weakCompEquivBoxDiagram s hn α` has length exceeding `n - 1`. -/
theorem count_rowLens_weakCompEquivBoxDiagram_of_gt (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) {h : ℕ} (hh : n - 1 < h) :
    ((weakCompEquivBoxDiagram s hn α).val.rowLens : Multiset ℕ).count h = 0 := by
  change ((YoungDiagram.ofRowLensFin (weakCompColLens α.val)
    (antitone_weakCompColLens α.val)).transpose.rowLens : Multiset ℕ).count h = 0
  exact YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_gt _ _ hh

/-- Total cell count of `weakCompEquivBoxDiagram s hn α`:
`card = ∑ i : Fin n, (n - 1 - i) * α i`. -/
@[simp]
theorem card_weakCompEquivBoxDiagram (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (α : ↥(weakCompositionsFin s n)) :
    (weakCompEquivBoxDiagram s hn α).val.card = ∑ i : Fin n, (n - 1 - i.val) * α.val i := by
  have hcard :
      (weakCompEquivBoxDiagram s hn α).val.card =
        (YoungDiagram.ofRowLensFin (weakCompColLens α.val)
          (antitone_weakCompColLens α.val)).card := by
    change (YoungDiagram.ofRowLensFin (weakCompColLens α.val)
      (antitone_weakCompColLens α.val)).transpose.card = _
    simp only [YoungDiagram.card, ← Fintype.card_coe]
    exact Fintype.card_congr
      (YoungDiagram.ofRowLensFin (weakCompColLens α.val)
        (antitone_weakCompColLens α.val)).transposeCellsEquiv
  rw [hcard, YoungDiagram.card_ofRowLensFin]
  simp_rw [weakCompColLens, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hbij : (Finset.univ.filter fun j : Fin (n - 1) ↦ i.val ≤ n - 2 - j.val).card =
      (Finset.range (n - 1 - i.val)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      have := j.isLt
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk' : k < n - 1 := by omega
      refine ⟨⟨k, hk'⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

/-- Explicit coordinate formula for the inverse bijection `(weakCompEquivBoxDiagram s hn).symm`. -/
@[simp]
theorem weakCompEquivBoxDiagram_symm_apply_coe (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram.BoxDiagram s (n - 1)) (i : Fin n) :
    ((weakCompEquivBoxDiagram s hn).symm lam).val i =
      if i.val = n - 1 then s - lam.val.colLen 0
      else lam.val.colLen (n - 2 - i.val) - lam.val.colLen (n - 1 - i.val) := by
  rfl

/-- Exact stars-and-bars count of weak compositions for `1 ≤ n`:
`#(weakCompositionsFin s n) = (s + n - 1).choose s`. -/
theorem card_weakCompositionsFin (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    #(weakCompositionsFin s n) = (s + n - 1).choose s := by
  rw [← Fintype.card_coe, Fintype.card_congr (weakCompEquivBoxDiagram s hn),
    YoungDiagram.BoxDiagram.card_boxDiagram, show s + (n - 1) = s + n - 1 by omega]

/-- Unconditional cardinality of `weakCompositionsFin s n` for all `s, n : ℕ`. -/
theorem card_weakCompositionsFin_eq_ite (s n : ℕ) :
    #(weakCompositionsFin s n) =
      if 1 ≤ n then (s + n - 1).choose s else if s = 0 then 1 else 0 := by
  split_ifs with hn hs
  · exact card_weakCompositionsFin s hn
  · subst hs
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [weakCompositionsFin_zero_right_of_pos (Nat.pos_of_ne_zero hs), Finset.card_empty]

/-! ### One-dimensional Earth Mover's Distance on weak compositions -/

/-- Padded prefix sum `∑_{i=0}^{k} α_i` of a composition `α : Fin p → ℕ`, extending `α` by `0`
for `i ≥ p`. -/
def compositionPref {p : ℕ} (α : Fin p → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), if h : i < p then α ⟨i, h⟩ else 0

/-- Definitional unfolding of `Combinatorics.compositionPref`. -/
theorem compositionPref_def {p : ℕ} (α : Fin p → ℕ) (k : ℕ) :
    compositionPref α k = ∑ i ∈ Finset.range (k + 1), if h : i < p then α ⟨i, h⟩ else 0 := by
  rfl

/-- Prefix sum `compositionPref α k` expressed as a filtered sum over `Fin p`. -/
theorem compositionPref_eq_sum_filter {p : ℕ} (α : Fin p → ℕ) (k : ℕ) :
    compositionPref α k = ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val ≤ k), α i := by
  rw [compositionPref_def]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (· < p)
    (fun i ↦ if h : i < p then α ⟨i, h⟩ else 0)).symm
  have hzero : ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ ¬ i < p),
      (if h : i < p then α ⟨i, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
  rw [hzero, add_zero] at hpart
  rw [hpart]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    exact congrArg Fin.val h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i.isLt⟩, Fin.ext rfl⟩
  · intro i hi
    have hi' : i < p := (Finset.mem_filter.mp hi).2
    simp [hi']

/-- Beyond index `p - 1` (i.e. when `p ≤ k + 1`), `compositionPref α k` equals the total sum
`∑ i, α i`. -/
theorem compositionPref_of_le {p : ℕ} (α : Fin p → ℕ) {k : ℕ} (hk : p ≤ k + 1) :
    compositionPref α k = ∑ i : Fin p, α i := by
  rw [compositionPref_eq_sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have := i.isLt
  omega

/-- Every prefix sum `compositionPref α k` is at most the total sum `∑ i, α i`. -/
theorem compositionPref_le_sum {p : ℕ} (α : Fin p → ℕ) (k : ℕ) :
    compositionPref α k ≤ ∑ i : Fin p, α i := by
  rw [compositionPref_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Appending a trailing zero bin via `Fin.snoc α 0` leaves all prefix sums unchanged. -/
@[simp]
theorem compositionPref_snoc_zero {p : ℕ} (α : Fin p → ℕ) (k : ℕ) :
    compositionPref (Fin.snoc α 0) k = compositionPref α k := by
  rw [compositionPref_def, compositionPref_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i < p
  · have hi1 : i < p + 1 := hi.trans (Nat.lt_succ_self p)
    simp only [hi, hi1, ↓reduceDIte]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 α ⟨i, hi⟩
  · by_cases hip : i = p
    · subst hip
      have hlast : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i := rfl
      simp only [hi, Nat.lt_succ_self i, ↓reduceDIte, hlast, Fin.snoc_last]
    · have hge : ¬ i < p + 1 := by omega
      simp [hi, hge]

/-- The one-dimensional Earth Mover's Distance between compositions `α : Fin p → ℕ` and
`β : Fin q → ℕ`:
`∑ k ∈ Finset.range (max p q - 1), |(compositionPref α k : ℤ) - compositionPref β k|`. -/
def compositionEMD {p q : ℕ} (α : Fin p → ℕ) (β : Fin q → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (max p q - 1),
    Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k)

/-- Definitional unfolding of `Combinatorics.compositionEMD`. -/
theorem compositionEMD_def {p q : ℕ} (α : Fin p → ℕ) (β : Fin q → ℕ) :
    compositionEMD α β =
      ∑ k ∈ Finset.range (max p q - 1),
        Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) := by
  rfl

/-- Self-distance vanishes: `compositionEMD α α = 0`. -/
@[simp]
theorem compositionEMD_self {p : ℕ} (α : Fin p → ℕ) : compositionEMD α α = 0 := by
  simp [compositionEMD_def]

/-- Symmetry of the one-dimensional Earth Mover's Distance:
`compositionEMD α β = compositionEMD β α`. -/
theorem compositionEMD_comm {p q : ℕ} (α : Fin p → ℕ) (β : Fin q → ℕ) :
    compositionEMD α β = compositionEMD β α := by
  rw [compositionEMD_def, compositionEMD_def, max_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  omega

/-- Equal-sum padding invariance: when `∑ i, α i = ∑ j, β j`, the EMD sum over `max p q - 1`
equals the sum over `N - 1` for every `N ≥ max p q`. -/
theorem compositionEMD_eq_sum_range_of_le {p q N : ℕ} {α : Fin p → ℕ} {β : Fin q → ℕ}
    (hsum : ∑ i, α i = ∑ j, β j) (hN : max p q ≤ N) :
    compositionEMD α β =
      ∑ k ∈ Finset.range (N - 1),
        Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) := by
  rw [compositionEMD_def]
  have hsub : Finset.range (max p q - 1) ⊆ Finset.range (N - 1) :=
    Finset.range_mono (Nat.sub_le_sub_right hN 1)
  refine Finset.sum_subset hsub fun k hk hnk ↦ ?_
  rw [Finset.mem_range] at hk hnk
  have hk1 : max p q ≤ k + 1 := by omega
  rw [compositionPref_of_le α ((le_max_left p q).trans hk1),
    compositionPref_of_le β ((le_max_right p q).trans hk1), hsum, sub_self, Int.natAbs_zero]

/-- Triangle inequality for fixed-length compositions `α, β, γ : Fin n → ℕ`. -/
theorem compositionEMD_triangle_sameLen {n : ℕ} (α β γ : Fin n → ℕ) :
    compositionEMD α γ ≤ compositionEMD α β + compositionEMD β γ := by
  rw [compositionEMD_def, compositionEMD_def, compositionEMD_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  omega

/-- Triangle inequality for compositions of arbitrary lengths having equal total mass. -/
theorem compositionEMD_triangle {p q r : ℕ} {α : Fin p → ℕ} {β : Fin q → ℕ} {γ : Fin r → ℕ}
    (hαβ : ∑ i, α i = ∑ j, β j) (hβγ : ∑ j, β j = ∑ k, γ k) :
    compositionEMD α γ ≤ compositionEMD α β + compositionEMD β γ := by
  let N := max p (max q r)
  rw [compositionEMD_eq_sum_range_of_le (hαβ.trans hβγ) (max_le (le_max_left _ _)
      ((le_max_right _ _).trans (le_max_right _ _))),
    compositionEMD_eq_sum_range_of_le hαβ (max_le (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))),
    compositionEMD_eq_sum_range_of_le hβγ (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  omega

/-- Appending a trailing zero bin on the left preserves `compositionEMD` when total sums match. -/
theorem compositionEMD_snoc_zero_left {p q : ℕ} {α : Fin p → ℕ} {β : Fin q → ℕ}
    (hsum : ∑ i, α i = ∑ j, β j) :
    compositionEMD (Fin.snoc α 0) β = compositionEMD α β := by
  have hsum' : ∑ i : Fin (p + 1), Fin.snoc α 0 i = ∑ j, β j := by
    rw [Fin.sum_univ_castSucc]
    simpa using hsum
  have hle : max p q ≤ max (p + 1) q := max_le_max_right q (Nat.le_succ p)
  rw [compositionEMD_eq_sum_range_of_le hsum hle, compositionEMD_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [compositionPref_snoc_zero]

/-- Appending a trailing zero bin on the right preserves `compositionEMD` when total sums match. -/
theorem compositionEMD_snoc_zero_right {p q : ℕ} {α : Fin p → ℕ} {β : Fin q → ℕ}
    (hsum : ∑ i, α i = ∑ j, β j) :
    compositionEMD α (Fin.snoc β 0) = compositionEMD α β := by
  rw [compositionEMD_comm, compositionEMD_snoc_zero_left hsum.symm, compositionEMD_comm]

private lemma compositionPref_decLast_lt {p : ℕ} (_hp : 1 ≤ p) (α : Fin p → ℕ)
    {k : ℕ} (hk : k < p - 1) :
    compositionPref (fun i : Fin p ↦ if i.val = p - 1 then α i - 1 else α i) k =
      compositionPref α k := by
  rw [compositionPref_def, compositionPref_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hip : i < p
  · have hne : (⟨i, hip⟩ : Fin p).val ≠ p - 1 := by dsimp only; omega
    simp [hip, hne]
  · simp [hip]

private lemma sum_decLast {p s : ℕ} (hp : 1 ≤ p) (α : Fin p → ℕ) (hsum : ∑ i, α i = s)
    (hlast : 1 ≤ α ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) :
    ∑ i : Fin p, (if i.val = p - 1 then α i - 1 else α i) = s - 1 := by
  let idx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  have hlast' : 1 ≤ α idx := hlast
  have h1 : ∑ i : Fin p, (if i.val = p - 1 then α i - 1 else α i) =
      (α idx - 1) + ∑ i ∈ Finset.univ.erase idx, α i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    congr 1
    · simp [idx]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ p - 1 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      simp [hne]
  have h2 : α idx + ∑ i ∈ Finset.univ.erase idx, α i = s := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ idx), hsum]
  omega

private lemma compositionPref_le_sub_of_lt {q s : ℕ} (hq : 1 ≤ q) (β : Fin q → ℕ)
    (hsum : ∑ j, β j = s) (hlast : 1 ≤ β ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩)
    {k : ℕ} (hk : k < q - 1) :
    compositionPref β k ≤ s - 1 := by
  rw [compositionPref_eq_sum_filter]
  let idx : Fin q := ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩
  have hlast' : 1 ≤ β idx := hlast
  have hsub : Finset.univ.filter (fun j : Fin q ↦ j.val ≤ k) ⊆ Finset.univ.erase idx := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true] at hj ⊢
    dsimp only [idx]
    omega
  have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val ≤ k), β j ≤
      ∑ j ∈ Finset.univ.erase idx, β j :=
    Finset.sum_le_sum_of_subset hsub
  have htot := Finset.add_sum_erase Finset.univ β (Finset.mem_univ idx)
  rw [hsum] at htot
  omega

private lemma compositionEMD_decLast_of_le {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    {α : Fin p → ℕ} {β : Fin q → ℕ} (hα_sum : ∑ i, α i = s) (hβ_sum : ∑ j, β j = s)
    (hα_last : 1 ≤ α ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)
    (hβ_last : 1 ≤ β ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩) :
    compositionEMD α β =
      compositionEMD
        (fun i : Fin p ↦ if i.val = p - 1 then α i - 1 else α i)
        (fun j : Fin q ↦ if j.val = q - 1 then β j - 1 else β j) + (q - p) := by
  let α' : Fin p → ℕ := fun i ↦ if i.val = p - 1 then α i - 1 else α i
  let β' : Fin q → ℕ := fun j ↦ if j.val = q - 1 then β j - 1 else β j
  have hmax : max p q = q := max_eq_right hpq
  rw [compositionEMD_def, compositionEMD_def, hmax]
  have hsplit : q - 1 = (p - 1) + (q - p) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  conv_rhs => lhs; arg 1; rw [hsplit]
  rw [Finset.sum_range_add]
  have hhead :
      ∑ k ∈ Finset.range (p - 1),
          Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) =
        ∑ k ∈ Finset.range (p - 1),
          Int.natAbs ((compositionPref α' k : ℤ) - compositionPref β' k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [compositionPref_decLast_lt hp α hk, compositionPref_decLast_lt hq β (by omega)]
  have htail :
      ∑ t ∈ Finset.range (q - p),
          Int.natAbs ((compositionPref α ((p - 1) + t) : ℤ) - compositionPref β ((p - 1) + t)) =
        (∑ t ∈ Finset.range (q - p),
          Int.natAbs ((compositionPref α' ((p - 1) + t) : ℤ) -
            compositionPref β' ((p - 1) + t))) + (q - p) := by
    have hconst : q - p = ∑ _t ∈ Finset.range (q - p), 1 := by simp
    conv_rhs => rhs; rw [hconst]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have hk_lt : (p - 1) + t < q - 1 := by omega
    have hβ'_eq : compositionPref β' ((p - 1) + t) = compositionPref β ((p - 1) + t) :=
      compositionPref_decLast_lt hq β hk_lt
    have hα_pref : compositionPref α ((p - 1) + t) = s := by
      rw [compositionPref_of_le α (by omega), hα_sum]
    have hα'_pref : compositionPref α' ((p - 1) + t) = s - 1 := by
      rw [compositionPref_of_le α' (by omega), sum_decLast hp α hα_sum hα_last]
    have hβ_le := compositionPref_le_sub_of_lt hq β hβ_sum hβ_last hk_lt
    have hs1 : 1 ≤ s := by
      have hsingle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i))
        (Finset.mem_univ (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p))
      omega
    rw [hβ'_eq, hα_pref, hα'_pref]
    omega
  change _ + _ = (_ + _) + _
  dsimp only [α', β'] at hhead htail
  omega

/-- Decrementing the final bin of two equal-mass compositions (each with last entry `≥ 1`) reduces
`compositionEMD` by `|p - q|`. -/
theorem compositionEMD_decLast {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α : Fin p → ℕ} {β : Fin q → ℕ}
    (hα_sum : ∑ i, α i = s) (hβ_sum : ∑ j, β j = s)
    (hα_last : 1 ≤ α ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)
    (hβ_last : 1 ≤ β ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩) :
    compositionEMD α β =
      compositionEMD
        (fun i : Fin p ↦ if i.val = p - 1 then α i - 1 else α i)
        (fun j : Fin q ↦ if j.val = q - 1 then β j - 1 else β j) +
        Int.natAbs ((p : ℤ) - q) := by
  rcases le_total p q with hpq | hqp
  · rw [compositionEMD_decLast_of_le hp hq hpq hα_sum hβ_sum hα_last hβ_last,
      show Int.natAbs ((p : ℤ) - q) = q - p by omega]
  · rw [compositionEMD_comm α β, compositionEMD_comm
      (fun i : Fin p ↦ if i.val = p - 1 then α i - 1 else α i)
      (fun j : Fin q ↦ if j.val = q - 1 then β j - 1 else β j),
      compositionEMD_decLast_of_le hq hp hqp hβ_sum hα_sum hβ_last hα_last,
      show Int.natAbs ((p : ℤ) - q) = p - q by omega]

/-- Under the canonical bijection `weakCompEquivBoxDiagram`, the one-dimensional Earth Mover's
Distance equals the symmetric-difference cardinality of the corresponding rectangular Young
diagrams. -/
theorem compositionEMD_eq_symmDiffCard {s n : ℕ} (hn : 1 ≤ n)
    (α β : ↥(weakCompositionsFin s n)) :
    compositionEMD α.val β.val =
      (weakCompEquivBoxDiagram s hn α).val.symmDiffCard
        (weakCompEquivBoxDiagram s hn β).val := by
  let lam := weakCompEquivBoxDiagram s hn α
  let mu := weakCompEquivBoxDiagram s hn β
  rw [YoungDiagram.symmDiffCard_eq_sum_range_colLen_abs (lam.rowLen_le 0) (mu.rowLen_le 0)]
  rw [compositionEMD_def, max_self]
  have hterm : ∀ j ∈ Finset.range (n - 1),
      Int.natAbs ((lam.val.colLen j : ℤ) - mu.val.colLen j) =
        Int.natAbs ((compositionPref α.val (n - 2 - j) : ℤ) -
          compositionPref β.val (n - 2 - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [lam, mu]
    rw [colLen_weakCompEquivBoxDiagram_of_lt s hn α hj,
      colLen_weakCompEquivBoxDiagram_of_lt s hn β hj,
      compositionPref_eq_sum_filter, compositionPref_eq_sum_filter]
  rw [Finset.sum_congr rfl hterm]
  have hrefl := Finset.sum_range_reflect
    (fun k ↦ Int.natAbs ((compositionPref α.val k : ℤ) - compositionPref β.val k)) (n - 1)
  simpa [show n - 1 - 1 = n - 2 by omega] using hrefl.symm

/-- For fixed length `n` and equal total mass `s`, `compositionEMD α.val β.val` vanishes if and
only if `α = β`. -/
@[simp]
theorem compositionEMD_eq_zero_iff {s n : ℕ} (α β : ↥(weakCompositionsFin s n)) :
    compositionEMD α.val β.val = 0 ↔ α = β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim α β]
  · rw [compositionEMD_eq_symmDiffCard hn α β, YoungDiagram.symmDiffCard_eq_zero_iff,
      Subtype.coe_inj, (weakCompEquivBoxDiagram s hn).injective.eq_iff]

/-! ### Optimal transport / Wasserstein bridge -/

/-- The discrete empirical measure on `ℝ` associated with a composition `α : Fin n → ℕ`, placing
normalized mass `α i / ∑ j, α j` at `(i : ℝ) + 1` (defaulting to `0` when `∑ j, α j = 0`). -/
noncomputable def histogramMeasure {n : ℕ} (α : Fin n → ℕ) : MeasureTheory.Measure ℝ :=
  ∑ i : Fin n,
    ((α i : ℝ≥0∞) / ((∑ j, α j : ℕ) : ℝ≥0∞)) • MeasureTheory.Measure.dirac ((i : ℕ) + 1 : ℝ)

/-- Definitional unfolding of `Combinatorics.histogramMeasure`. -/
theorem histogramMeasure_def {n : ℕ} (α : Fin n → ℕ) :
    histogramMeasure α =
      ∑ i : Fin n,
        ((α i : ℝ≥0∞) / ((∑ j, α j : ℕ) : ℝ≥0∞)) •
          MeasureTheory.Measure.dirac ((i : ℕ) + 1 : ℝ) := by
  rfl

/-- Evaluation of `Combinatorics.histogramMeasure` on an arbitrary subset `S ⊆ ℝ`. -/
theorem histogramMeasure_apply {n : ℕ} (α : Fin n → ℕ) (S : Set ℝ) :
    histogramMeasure α S =
      ∑ i : Fin n,
        S.indicator (fun _ ↦ (α i : ℝ≥0∞) / ((∑ j, α j : ℕ) : ℝ≥0∞)) ((i : ℕ) + 1 : ℝ) := by
  rw [histogramMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply]
  classical
  simp [Set.indicator_apply]

/-- When `0 < ∑ j, α j`, `histogramMeasure α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_histogramMeasure {n : ℕ} {α : Fin n → ℕ}
    (hα : 0 < ∑ j, α j) :
    MeasureTheory.IsProbabilityMeasure (histogramMeasure α) := by
  refine ⟨?_⟩
  rw [histogramMeasure_apply]
  simp only [Set.indicator_univ]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hα.ne') (ENNReal.natCast_ne_top _)

/-- Cumulative distribution function of `histogramMeasure α` when `0 < ∑ j, α j`. -/
theorem cdf_histogramMeasure_eq_div {n : ℕ} {α : Fin n → ℕ} (hα : 0 < ∑ j, α j) (x : ℝ) :
    ProbabilityTheory.cdf (histogramMeasure α) x =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) ≤ x), α i : ℕ) : ℝ) /
        (∑ j, α j : ℕ) := by
  have : MeasureTheory.IsProbabilityMeasure (histogramMeasure α) :=
    isProbabilityMeasure_histogramMeasure hα
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def, histogramMeasure_apply]
  have hsum :
      (∑ i : Fin n,
          (Set.Iic x).indicator (fun _ ↦ (α i : ℝ≥0∞) / ((∑ j, α j : ℕ) : ℝ≥0∞))
            ((i : ℕ) + 1 : ℝ)) =
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) ≤ x), α i : ℕ) :
          ℝ≥0∞) / ((∑ j, α j : ℕ) : ℝ≥0∞) := by
    simp_rw [Set.indicator_apply, Set.mem_Iic, ← Finset.sum_filter, div_eq_mul_inv,
      ← Finset.sum_mul, ← Nat.cast_sum]
  rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Below `1`, `ProbabilityTheory.cdf (histogramMeasure α)` vanishes identically. -/
theorem cdf_histogramMeasure_of_lt_one {n : ℕ} {α : Fin n → ℕ} (hα : 0 < ∑ j, α j)
    {x : ℝ} (hx : x < 1) :
    ProbabilityTheory.cdf (histogramMeasure α) x = 0 := by
  rw [cdf_histogramMeasure_eq_div hα]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) ≤ x) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    have hi : (1 : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast Nat.succ_pos i.val
    linarith
  rw [hfilt, Finset.sum_empty, Nat.cast_zero, zero_div]

/-- On the unit interval `[k + 1, k + 2)`, `ProbabilityTheory.cdf (histogramMeasure α)` is
constant and equal to `compositionPref α k / ∑ j, α j`. -/
theorem cdf_histogramMeasure_of_mem_Ico {n : ℕ} {α : Fin n → ℕ} (hα : 0 < ∑ j, α j)
    {k : ℕ} {x : ℝ} (hx₁ : ((k + 1 : ℕ) : ℝ) ≤ x) (hx₂ : x < ((k + 2 : ℕ) : ℝ)) :
    ProbabilityTheory.cdf (histogramMeasure α) x =
      (compositionPref α k : ℝ) / (∑ j, α j : ℕ) := by
  rw [cdf_histogramMeasure_eq_div hα, compositionPref_eq_sum_filter]
  have hfilt :
      Finset.univ.filter (fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) ≤ x) =
        Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hlt : ((i : ℕ) + 1 : ℝ) < ((k + 2 : ℕ) : ℝ) := hi.trans_lt hx₂
      have hlt' : (i : ℕ) + 1 < k + 2 := by exact_mod_cast hlt
      omega
    · intro hi
      have hle' : (i : ℕ) + 1 ≤ k + 1 := by omega
      have hle : ((i : ℕ) + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hle'
      exact hle.trans hx₁
  rw [hfilt]

/-- At or above `n`, `ProbabilityTheory.cdf (histogramMeasure α)` equals `1`. -/
theorem cdf_histogramMeasure_of_le {n : ℕ} {α : Fin n → ℕ} (hα : 0 < ∑ j, α j)
    {x : ℝ} (hx : (n : ℝ) ≤ x) :
    ProbabilityTheory.cdf (histogramMeasure α) x = 1 := by
  rw [cdf_histogramMeasure_eq_div hα]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) ≤ x) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hi : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast i.isLt
    exact hi.trans hx
  rw [hfilt]
  exact div_self (Nat.cast_ne_zero.mpr hα.ne')

/-- Explicit global step-function formula for `ProbabilityTheory.cdf (histogramMeasure α)`. -/
theorem cdf_histogramMeasure_eq_step {n : ℕ} {α : Fin n → ℕ} (hα : 0 < ∑ j, α j) (x : ℝ) :
    ProbabilityTheory.cdf (histogramMeasure α) x =
      if x < 1 then 0 else (compositionPref α (Nat.floor x - 1) : ℝ) / (∑ j, α j : ℕ) := by
  split_ifs with hx
  · exact cdf_histogramMeasure_of_lt_one hα hx
  · have hx1 : 1 ≤ x := not_lt.mp hx
    have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor (by norm_cast)
    have hx_lo : (((Nat.floor x - 1 + 1 : ℕ)) : ℝ) ≤ x := by
      rw [Nat.sub_add_cancel hfl1]
      exact Nat.floor_le (by linarith)
    have hx_hi : x < (((Nat.floor x - 1 + 2 : ℕ)) : ℝ) := by
      rw [show Nat.floor x - 1 + 2 = Nat.floor x + 1 by omega]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
    exact cdf_histogramMeasure_of_mem_Ico hα hx_lo hx_hi

private lemma Ico_one_nat_eq_biUnion (N : ℕ) (hN : 1 ≤ N) :
    Set.Ico (1 : ℝ) (N : ℝ) =
      ⋃ k ∈ Finset.range (N - 1), Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
  ext x
  simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hx1, hxN⟩
    have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor (by norm_cast)
    have hflN : Nat.floor x < N := (Nat.floor_lt (by linarith)).mpr hxN
    refine ⟨Nat.floor x - 1, by omega, ?_, ?_⟩
    · rw [show Nat.floor x - 1 + 1 = Nat.floor x by omega]
      exact Nat.floor_le (by linarith)
    · rw [show Nat.floor x - 1 + 2 = Nat.floor x + 1 by omega]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  · rintro ⟨k, hk, hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact h1.trans hx1
    · have hkN : ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ N)
      exact hx2.trans_le hkN

private lemma pairwiseDisjoint_Ico_nat :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun k ↦ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((k₁ + 2 : ℕ) : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k₁ + 2 ≤ k₂ + 1)
    linarith
  · have hle : ((k₂ + 2 : ℕ) : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k₂ + 2 ≤ k₁ + 1)
    linarith

/-- **Wasserstein–EMD bridge.** For positive mass `s ≥ 1` and equal-mass weak compositions
`α ∈ weakCompositionsFin s p` and `β ∈ weakCompositionsFin s q`, the exponent-`1` Wasserstein
distance (`TauCeti.wassersteinEDist 1`) between `histogramMeasure α` and `histogramMeasure β`
equals `ENNReal.ofReal ((compositionEMD α β : ℝ) / s)`. -/
theorem wassersteinEDist_one_histogramMeasure {p q s : ℕ} (hs : 1 ≤ s)
    {α : Fin p → ℕ} {β : Fin q → ℕ}
    (hα : α ∈ weakCompositionsFin s p) (hβ : β ∈ weakCompositionsFin s q) :
    TauCeti.wassersteinEDist 1 (histogramMeasure α) (histogramMeasure β) =
      ENNReal.ofReal ((compositionEMD α β : ℝ) / s) := by
  have hsum_α : ∑ i, α i = s := mem_weakCompositionsFin_iff.mp hα
  have hsum_β : ∑ j, β j = s := mem_weakCompositionsFin_iff.mp hβ
  have hpos_α : 0 < ∑ i, α i := by omega
  have hpos_β : 0 < ∑ j, β j := by omega
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have : p = 0 := by omega
    subst this
    simp at hsum_α
    omega
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp at hsum_β
    omega
  have : MeasureTheory.IsProbabilityMeasure (histogramMeasure α) :=
    isProbabilityMeasure_histogramMeasure hpos_α
  have : MeasureTheory.IsProbabilityMeasure (histogramMeasure β) :=
    isProbabilityMeasure_histogramMeasure hpos_β
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  let N := max p q
  have hN1 : 1 ≤ N := hp1.trans (le_max_left p q)
  rw [← MeasureTheory.lintegral_add_compl _ (measurableSet_Ico (a := (1 : ℝ)) (b := (N : ℝ)))]
  have hcompl :
      ∫⁻ x in (Set.Ico (1 : ℝ) (N : ℝ))ᶜ,
        ‖ProbabilityTheory.cdf (histogramMeasure α) x -
          ProbabilityTheory.cdf (histogramMeasure β) x‖ₑ = 0 := by
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ico.compl fun x hx ↦ ?_,
      MeasureTheory.lintegral_zero]
    rw [Set.mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
    rcases hx with hx1 | hxN
    · rw [cdf_histogramMeasure_of_lt_one hpos_α hx1,
        cdf_histogramMeasure_of_lt_one hpos_β hx1, sub_self, eNorm_zero]
    · have hp_le : (p : ℝ) ≤ x := (by exact_mod_cast le_max_left p q : (p : ℝ) ≤ N).trans hxN
      have hq_le : (q : ℝ) ≤ x := (by exact_mod_cast le_max_right p q : (q : ℝ) ≤ N).trans hxN
      rw [cdf_histogramMeasure_of_le hpos_α hp_le,
        cdf_histogramMeasure_of_le hpos_β hq_le, sub_self, eNorm_zero]
  rw [hcompl, add_zero, Ico_one_nat_eq_biUnion N hN1,
    MeasureTheory.lintegral_biUnion_finset
      (pairwiseDisjoint_Ico_nat.subset (Set.subset_univ _))
      (fun _ _ ↦ measurableSet_Ico)]
  have hterm : ∀ k ∈ Finset.range (N - 1),
      (∫⁻ x in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
        ‖ProbabilityTheory.cdf (histogramMeasure α) x -
          ProbabilityTheory.cdf (histogramMeasure β) x‖ₑ) =
        ENNReal.ofReal
          ((Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) : ℝ) / s) := by
    intro k _
    have hcongr :
        (∫⁻ x in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
          ‖ProbabilityTheory.cdf (histogramMeasure α) x -
            ProbabilityTheory.cdf (histogramMeasure β) x‖ₑ) =
          ∫⁻ _x in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
            ENNReal.ofReal
              ((Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) : ℝ) / s) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [cdf_histogramMeasure_of_mem_Ico hpos_α hx.1 hx.2,
        cdf_histogramMeasure_of_mem_Ico hpos_β hx.1 hx.2,
        hsum_α, hsum_β, Real.eNorm_eq_ofReal_abs, ← sub_div, abs_div,
        abs_of_pos (by exact_mod_cast hs : (0 : ℝ) < s)]
      congr 2
      have habs : |(compositionPref α k : ℝ) - (compositionPref β k : ℝ)| =
          (Int.natAbs ((compositionPref α k : ℤ) - compositionPref β k) : ℝ) := by
        rw [← Int.cast_natCast (compositionPref α k), ← Int.cast_natCast (compositionPref β k),
          ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact habs
    rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Ico]
    have hone : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      ring
    rw [hone, ENNReal.ofReal_one, mul_one]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    ← Finset.sum_div, ← Nat.cast_sum,
    ← compositionEMD_eq_sum_range_of_le (hsum_α.trans hsum_β.symm) le_rfl]

/-! ### La Haye's symmetric-difference identity -/

/-- La Haye's total symmetric-difference sum over ordered pairs of subsets of `Fin n`:
`∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), (X ∆ Y).card`. -/
def laHayeSum (n : ℕ) : ℕ :=
  ∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), (X ∆ Y).card

/-- Definitional unfolding of `Combinatorics.laHayeSum`. -/
theorem laHayeSum_def (n : ℕ) :
    laHayeSum n = ∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), (X ∆ Y).card := by
  rfl

/-- At `n = 0`, `laHayeSum 0 = 0`. -/
@[simp]
theorem laHayeSum_zero : laHayeSum 0 = 0 := by
  simp [laHayeSum_def]

/-- **La Haye's symmetric-difference identity.** For every `n : ℕ`,
`laHayeSum n = n * 2 ^ (2 * n - 1)`. -/
theorem laHayeSum_eq (n : ℕ) : laHayeSum n = n * 2 ^ (2 * n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [laHayeSum_def]
    have hcard : ∀ X Y : Finset (Fin n),
        (X ∆ Y).card = ∑ i : Fin n, if i ∈ X ∆ Y then 1 else 0 := fun X Y ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcard]
    have hcomm_inner :
        (∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), ∑ i : Fin n,
            if i ∈ X ∆ Y then 1 else 0) =
          ∑ X : Finset (Fin n), ∑ i : Fin n, ∑ Y : Finset (Fin n),
            if i ∈ X ∆ Y then 1 else 0 :=
      Finset.sum_congr rfl fun X _ ↦ Finset.sum_comm
    rw [hcomm_inner, Finset.sum_comm]
    have hconst_i : ∀ i : Fin n,
        (∑ X : Finset (Fin n), ∑ Y : Finset (Fin n), if i ∈ X ∆ Y then 1 else 0) =
          2 ^ (2 * n - 1) := fun i ↦ by
      have hconst_X : ∀ X : Finset (Fin n),
          (∑ Y : Finset (Fin n), if i ∈ X ∆ Y then 1 else 0) = 2 ^ (n - 1) := fun X ↦ by
        let A := Finset.univ.filter fun Y : Finset (Fin n) ↦ i ∈ X ∆ Y
        let B := Finset.univ.filter fun Y : Finset (Fin n) ↦ i ∉ X ∆ Y
        have hsum_eq : (∑ Y : Finset (Fin n), if i ∈ X ∆ Y then 1 else 0) = A.card := by
          rw [← Finset.sum_filter]
          simp [A]
        have hAB : A.card + B.card = 2 ^ n := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Finset (Fin n)))) (fun Y ↦ i ∈ X ∆ Y)
          simpa [A, B, Fintype.card_fin] using hpart
        have hbij : A.card = B.card := by
          refine Finset.card_bij (fun Y _ ↦ Y ∆ {i}) ?_ ?_ ?_
          · intro Y hY
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_symmDiff, Finset.mem_singleton] at hY ⊢
            tauto
          · intro Y₁ _ Y₂ _ h
            have h' := congrArg (fun Z ↦ Z ∆ {i}) h
            simpa [symmDiff_symmDiff_cancel_right] using h'
          · intro Z hZ
            refine ⟨Z ∆ {i}, ?_, by simp [symmDiff_symmDiff_cancel_right]⟩
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_symmDiff, Finset.mem_singleton] at hZ ⊢
            tauto
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        omega
      simp_rw [hconst_X, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, smul_eq_mul, ← pow_add, show n + (n - 1) = 2 * n - 1 by omega]
    simp_rw [hconst_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Binomial-sum form of La Haye's identity (OEIS A002699):
`laHayeSum n = ∑ k ∈ Finset.Icc 1 n, k * (2 * n).choose k`. -/
theorem laHayeSum_eq_sum_choose (n : ℕ) :
    laHayeSum n = ∑ k ∈ Finset.Icc 1 n, k * (2 * n).choose k := by
  rw [laHayeSum_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hbij :
        ∑ k ∈ Finset.Icc 1 n, k * (2 * n).choose k =
          ∑ j ∈ Finset.range n, (2 * n) * (2 * n - 1).choose j := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (k - 1) + 1 = k := by omega
        have hn1 : (2 * n - 1) + 1 = 2 * n := by omega
        have hmul_eq := Nat.add_one_mul_choose_eq (2 * n - 1) (k - 1)
        rw [hn1, hk1] at hmul_eq
        rw [mul_comm k _]
        exact hmul_eq.symm
    rw [hbij, ← Finset.mul_sum]
    set S := ∑ j ∈ Finset.range n, (2 * n - 1).choose j
    have hsymm : S = ∑ j ∈ Finset.range n, (2 * n - 1).choose (2 * n - 1 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * n - 1)).symm
    have hIco :
        (∑ j ∈ Finset.range n, (2 * n - 1).choose (2 * n - 1 - j)) =
          ∑ m ∈ Finset.Ico n (2 * n), (2 * n - 1).choose m := by
      refine Finset.sum_bij (fun j _ ↦ 2 * n - 1 - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_range] at hj₁ hj₂
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨2 * n - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_all : S + S = ∑ m ∈ Finset.range (2 * n), (2 * n - 1).choose m := by
      rw [← Finset.sum_range_add_sum_Ico (fun m ↦ (2 * n - 1).choose m) (by omega : n ≤ 2 * n)]
      rw [← hIco, ← hsymm]
    have hpow : ∑ m ∈ Finset.range (2 * n), (2 * n - 1).choose m = 2 ^ (2 * n - 1) := by
      have hch := Nat.sum_range_choose (2 * n - 1)
      rwa [show 2 * n - 1 + 1 = 2 * n by omega] at hch
    have h2S : 2 * S = 2 ^ (2 * n - 1) := by omega
    have hmul : 2 * (2 * n * S) = 2 * (n * 2 ^ (2 * n - 1)) := by
      calc
        2 * (2 * n * S) = 2 * n * (2 * S) := by ring
        _ = 2 * n * 2 ^ (2 * n - 1) := by rw [h2S]
        _ = 2 * (n * 2 ^ (2 * n - 1)) := by ring
    omega

/-! ### Nontrivial concrete witnesses -/

/-- Concrete non-vacuity and bridge witness on `Fin 4` and `Fin 2`:
for `s = 3`, `α = ![1, 0, 2, 0]` and `β = ![0, 2, 0, 1]` lie in `weakCompositionsFin 3 4`
(cardinality `20`) while `![1, 1, 0, 0]` does not; `weakCompEquivBoxDiagram` sends `α` and `β`
to diagrams with `count 3 = 1, count 2 = 0, count 1 = 2` and
`count 3 = 0, count 2 = 2, count 1 = 0`, satisfying `compositionEMD α β = 3 = lam.symmDiffCard mu`
and `TauCeti.wassersteinEDist 1 (histogramMeasure α) (histogramMeasure β) = 1`; moreover, for the
heterogeneous-length composition `γ = ![2, 1] : Fin 2 → ℕ` and `δ = ![1, 0, 1, 1] : Fin 4 → ℕ`,
`compositionEMD γ β = 4`,
`TauCeti.wassersteinEDist 1 (histogramMeasure γ) (histogramMeasure β) = ENNReal.ofReal (4 / 3)`,
and `compositionEMD_decLast` holds cleanly. -/
theorem compositionEMD_witness_fin_four :
    let α : Fin 4 → ℕ := ![1, 0, 2, 0]
    let β : Fin 4 → ℕ := ![0, 2, 0, 1]
    let γ : Fin 2 → ℕ := ![2, 1]
    let δ : Fin 4 → ℕ := ![1, 0, 1, 1]
    α ∈ weakCompositionsFin 3 4 ∧
      β ∈ weakCompositionsFin 3 4 ∧
      (![1, 1, 0, 0] : Fin 4 → ℕ) ∉ weakCompositionsFin 3 4 ∧
      #(weakCompositionsFin 3 4) = 20 ∧
      ((weakCompEquivBoxDiagram 3 (by decide) ⟨α, by simp [α, Fin.sum_univ_four]⟩).val.rowLens :
        Multiset ℕ).count 3 = 1 ∧
      ((weakCompEquivBoxDiagram 3 (by decide) ⟨α, by simp [α, Fin.sum_univ_four]⟩).val.rowLens :
        Multiset ℕ).count 1 = 2 ∧
      (weakCompEquivBoxDiagram 3 (by decide) ⟨α, by simp [α, Fin.sum_univ_four]⟩).val.card = 5 ∧
      (weakCompEquivBoxDiagram 3 (by decide) ⟨β, by simp [β, Fin.sum_univ_four]⟩).val.card = 4 ∧
      compositionEMD α β = 3 ∧
      (weakCompEquivBoxDiagram 3 (by decide) ⟨α, by simp [α, Fin.sum_univ_four]⟩).val.symmDiffCard
        (weakCompEquivBoxDiagram 3 (by decide) ⟨β, by simp [β, Fin.sum_univ_four]⟩).val = 3 ∧
      compositionEMD γ β = 4 ∧
      TauCeti.wassersteinEDist 1 (histogramMeasure α) (histogramMeasure β) = 1 ∧
      TauCeti.wassersteinEDist 1 (histogramMeasure γ) (histogramMeasure β) =
        ENNReal.ofReal ((4 : ℝ) / 3) ∧
      compositionEMD γ δ =
        compositionEMD ![2, 0] ![1, 0, 1, 0] + Int.natAbs ((2 : ℤ) - 4) := by
  intro α β γ δ
  have hα : α ∈ weakCompositionsFin 3 4 := by simp [α, Fin.sum_univ_four]
  have hβ : β ∈ weakCompositionsFin 3 4 := by simp [β, Fin.sum_univ_four]
  have hγ : γ ∈ weakCompositionsFin 3 2 := by simp [γ, Fin.sum_univ_two]
  have hnot : (![1, 1, 0, 0] : Fin 4 → ℕ) ∉ weakCompositionsFin 3 4 := by
    simp [Fin.sum_univ_four]
  have hcard : #(weakCompositionsFin 3 4) = 20 := by
    rw [card_weakCompositionsFin 3 (by decide)]
    decide
  have hcount3 :
      ((weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩).val.rowLens : Multiset ℕ).count 3 = 1 := by
    simpa [α] using count_rowLens_weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩ (i := 0) (by decide)
  have hcount1 :
      ((weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩).val.rowLens : Multiset ℕ).count 1 = 2 := by
    simpa [α] using count_rowLens_weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩ (i := 2) (by decide)
  have hcard_α : (weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩).val.card = 5 := by
    rw [card_weakCompEquivBoxDiagram]
    simp [α, Fin.sum_univ_four]
  have hcard_β : (weakCompEquivBoxDiagram 3 (by decide) ⟨β, hβ⟩).val.card = 4 := by
    rw [card_weakCompEquivBoxDiagram]
    simp [β, Fin.sum_univ_four]
  have hemd_αβ : compositionEMD α β = 3 := by
    rw [compositionEMD_def]
    simp [compositionPref_def, α, β, Finset.sum_range_succ]
  have hsymm :
      (weakCompEquivBoxDiagram 3 (by decide) ⟨α, hα⟩).val.symmDiffCard
        (weakCompEquivBoxDiagram 3 (by decide) ⟨β, hβ⟩).val = 3 := by
    rw [← compositionEMD_eq_symmDiffCard (by decide) ⟨α, hα⟩ ⟨β, hβ⟩, hemd_αβ]
  have hemd_γβ : compositionEMD γ β = 4 := by
    rw [compositionEMD_def]
    simp [compositionPref_def, γ, β, Finset.sum_range_succ]
  have hw_αβ : TauCeti.wassersteinEDist 1 (histogramMeasure α) (histogramMeasure β) = 1 := by
    rw [wassersteinEDist_one_histogramMeasure (by decide : 1 ≤ 3) hα hβ, hemd_αβ]
    norm_num
  have hw_γβ :
      TauCeti.wassersteinEDist 1 (histogramMeasure γ) (histogramMeasure β) =
        ENNReal.ofReal ((4 : ℝ) / 3) := by
    rw [wassersteinEDist_one_histogramMeasure (by decide : 1 ≤ 3) hγ hβ, hemd_γβ]
    norm_num
  have hdec :
      compositionEMD γ δ =
        compositionEMD ![2, 0] ![1, 0, 1, 0] + Int.natAbs ((2 : ℤ) - 4) := by
    have h := compositionEMD_decLast (p := 2) (q := 4) (s := 3) (by decide) (by decide)
      (α := γ) (β := δ) (by simp [γ, Fin.sum_univ_two]) (by simp [δ, Fin.sum_univ_four])
      (by decide) (by decide)
    have hγ' : (fun i : Fin 2 ↦ if i.val = 1 then γ i - 1 else γ i) = ![2, 0] := by
      ext i
      fin_cases i <;> rfl
    have hδ' : (fun j : Fin 4 ↦ if j.val = 3 then δ j - 1 else δ j) = ![1, 0, 1, 0] := by
      ext j
      fin_cases j <;> rfl
    simpa [hγ', hδ'] using h
  exact ⟨hα, hβ, hnot, hcard, hcount3, hcount1, hcard_α, hcard_β, hemd_αβ, hsymm, hemd_γβ,
    hw_αβ, hw_γβ, hdec⟩

/-- Concrete evaluations of La Haye's symmetric difference identity for `n = 0, 1, 2, 3, 4`. -/
theorem laHayeSum_witnesses :
    laHayeSum 0 = 0 ∧
      laHayeSum 1 = 2 ∧
      laHayeSum 2 = 16 ∧
      laHayeSum 3 = 96 ∧
      laHayeSum 4 = 512 ∧
      ∑ k ∈ Finset.Icc 1 4, k * (2 * 4).choose k = 512 := by
  refine ⟨laHayeSum_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [laHayeSum_eq]
    decide
  · rw [laHayeSum_eq]
    decide
  · rw [laHayeSum_eq]
    decide
  · rw [laHayeSum_eq]
    decide
  · rw [← laHayeSum_eq_sum_choose, laHayeSum_eq]
    decide

end Combinatorics
