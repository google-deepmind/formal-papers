module

public import PaperLib.Combinatorics.PositionalGame.GeometricLine
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.PiLex

/-!
# The Beck–Pegden–Vijay Exponential Lower Bound for Geometric Hales–Jewett Numbers

Exponential lower bound on the halving and geometric Hales–Jewett numbers $\mathrm{HJ}_{1/2}(n)$
and $\mathrm{HJ}(n)$ via a random halving $2$-coloring of $[n]^d$ factored through linear and
quadratic centered-coordinate sums and lexicographic central-flip orientation, analyzed via the
symmetric Lovász Local Lemma:
\[
  \mathrm{HJ}(n) \ge \mathrm{HJ}_{1/2}(n) \ge \frac{2^{(n - 2) / 4}}{3 (n - 2)^4} \qquad (n \ge 3).
\]

## Main declarations

- `Combinatorics.beck_pegden_vijay_halvingHalesJewett`: exponential lower bound
  $2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}_{1/2}(n)$ for all $n \ge 3$.
- `Combinatorics.beck_pegden_vijay_geometricHalesJewett`: exponential lower bound
  $2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}(n)$ for all $n \ge 3$.
- `Combinatorics.beck_pegden_vijay`: combined chain
  $2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$ for all $n \ge 3$.
- `Combinatorics.beck_pegden_vijay_of_ne_two`: extension of the lower bound on
  $\mathrm{HJ}_{1/2}(n)$ to all $n \ge 1$ with $n \ne 2$.
- `Combinatorics.exists_isHalvingColoring_and_isProperGeometricColoring_of_lt`: existence of a
  proper halving $2$-coloring of $[n]^d$ whenever $n \ge 3$ and $d < 2^{(n - 2)/4} / (3 (n - 2)^4)$.
- `Combinatorics.six_le_halvingHalesJewett_130`, `Combinatorics.six_le_geometricHalesJewett_130`,
  `Combinatorics.exists_isHalvingColoring_and_isProperGeometricColoring_fin_five_130`: concrete
  non-vacuity witnesses in the exponential regime at $n = 130$.

## References

* Pranav Avadhanam, Siddhartha G. Jena, *Restricted Positional Games*, arXiv:2108.12839 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

open MeasureTheory ProbabilityTheory

section FlipAndProjection

private def gridFlip {n d : ℕ} (x : Fin d → Fin n) (j : Fin d) : Fin n := Fin.rev (x j)

private lemma gridFlip_gridFlip {n d : ℕ} (x : Fin d → Fin n) : gridFlip (gridFlip x) = x := by
  funext j; simp [gridFlip]

private lemma gridFlip_eq_self_iff {n d : ℕ} (hn : 1 ≤ n) {x : Fin d → Fin n} :
    gridFlip x = x ↔ ∀ j : Fin d, 2 * (x j : ℕ) = n - 1 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ funext fun j ↦ Fin.ext ?_⟩
  · have hj : ((x j).rev : ℕ) = (x j : ℕ) := congr_arg Fin.val (congr_fun h j)
    have hlt := (x j).isLt; rw [Fin.val_rev] at hj; omega
  · have hj := h j; have hlt := (x j).isLt; simp only [gridFlip, Fin.val_rev]; omega

private lemma card_filter_gridFlip_eq_self_le_one {n d : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin d → Fin n ↦ gridFlip x = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ funext fun j ↦ Fin.ext ?_
  have h₁ := (gridFlip_eq_self_iff hn).mp (Finset.mem_filter.mp hx₁).2 j
  have h₂ := (gridFlip_eq_self_iff hn).mp (Finset.mem_filter.mp hx₂).2 j
  omega

private noncomputable def lexOrient {n d : ℕ} (x : Fin d → Fin n) : ℤ :=
  @ite ℤ (toLex x < toLex (gridFlip x)) (Classical.propDecidable _) 1
    (@ite ℤ (toLex (gridFlip x) < toLex x) (Classical.propDecidable _) (-1) 0)

private lemma lexOrient_gridFlip {n d : ℕ} (x : Fin d → Fin n) :
    lexOrient (gridFlip x) = -lexOrient x := by
  have hFF : gridFlip (gridFlip x) = x := gridFlip_gridFlip x
  by_cases hP : toLex x < toLex (gridFlip x)
  · have hP' : toLex (gridFlip (gridFlip x)) < toLex (gridFlip x) := by rwa [hFF]
    have hNotQ' : ¬ toLex (gridFlip x) < toLex (gridFlip (gridFlip x)) := by
      rw [hFF]; exact lt_asymm hP
    rw [lexOrient, lexOrient, ite_eq_right_of_eq_false _ _ (eq_false hNotQ'),
      ite_eq_left_of_eq_true _ _ (eq_true hP'), ite_eq_left_of_eq_true _ _ (eq_true hP)]
  · by_cases hQ : toLex (gridFlip x) < toLex x
    · have hQ' : toLex (gridFlip x) < toLex (gridFlip (gridFlip x)) := by rwa [hFF]
      rw [lexOrient, lexOrient, ite_eq_left_of_eq_true _ _ (eq_true hQ'),
        ite_eq_right_of_eq_false _ _ (eq_false hP), ite_eq_left_of_eq_true _ _ (eq_true hQ)]
      norm_num
    · have hNotP' : ¬ toLex (gridFlip (gridFlip x)) < toLex (gridFlip x) := by rwa [hFF]
      have hNotQ' : ¬ toLex (gridFlip x) < toLex (gridFlip (gridFlip x)) := by rwa [hFF]
      rw [lexOrient, lexOrient, ite_eq_right_of_eq_false _ _ (eq_false hNotQ'),
        ite_eq_right_of_eq_false _ _ (eq_false hNotP'), ite_eq_right_of_eq_false _ _ (eq_false hP),
        ite_eq_right_of_eq_false _ _ (eq_false hQ)]; norm_num

private lemma lexOrient_cases {n d : ℕ} (x : Fin d → Fin n) :
    lexOrient x = 1 ∨ lexOrient x = -1 ∨ lexOrient x = 0 := by
  simp only [lexOrient]; split_ifs <;> simp

private lemma lexOrient_eq_zero_iff {n d : ℕ} {x : Fin d → Fin n} :
    lexOrient x = 0 ↔ gridFlip x = x := by
  by_cases hP : toLex x < toLex (gridFlip x)
  · rw [lexOrient, ite_eq_left_of_eq_true _ _ (eq_true hP)]
    exact ⟨fun h ↦ absurd h (by norm_num),
      fun hEq ↦ False.elim (lt_irrefl (toLex x) (by nth_rw 2 [← hEq]; exact hP))⟩
  · by_cases hQ : toLex (gridFlip x) < toLex x
    · rw [lexOrient, ite_eq_right_of_eq_false _ _ (eq_false hP),
        ite_eq_left_of_eq_true _ _ (eq_true hQ)]
      exact ⟨fun h ↦ absurd h (by norm_num),
        fun hEq ↦ False.elim (lt_irrefl (toLex x) (by nth_rw 1 [← hEq]; exact hQ))⟩
    · rw [lexOrient, ite_eq_right_of_eq_false _ _ (eq_false hP),
        ite_eq_right_of_eq_false _ _ (eq_false hQ)]
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases lt_trichotomy (toLex x) (toLex (gridFlip x)) with hlt | heq | hgt
      · exact absurd hlt hP
      · exact (toLex_inj.mp heq).symm
      · exact absurd hgt hQ

private lemma lexOrient_eq_one_or_neg_one_of_ne_zero {n d : ℕ} {x : Fin d → Fin n}
    (h : lexOrient x ≠ 0) : lexOrient x = 1 ∨ lexOrient x = -1 :=
  (lexOrient_cases x).imp id fun h' ↦ h'.resolve_right h

private lemma lexOrient_eq_one_of_first_lt {n d : ℕ} {x : Fin d → Fin n} {j₁ : Fin d}
    (hpre : ∀ j < j₁, x j = gridFlip x j) (hlt : x j₁ < gridFlip x j₁) : lexOrient x = 1 :=
  have hLex : toLex x < toLex (gridFlip x) := ⟨j₁, hpre, hlt⟩
  by rw [lexOrient, ite_eq_left_of_eq_true _ _ (eq_true hLex)]

private lemma lexOrient_eq_neg_one_of_first_gt {n d : ℕ} {x : Fin d → Fin n} {j₁ : Fin d}
    (hpre : ∀ j < j₁, x j = gridFlip x j) (hgt : gridFlip x j₁ < x j₁) : lexOrient x = -1 := by
  have hLex : toLex (gridFlip x) < toLex x := ⟨j₁, fun j hj ↦ (hpre j hj).symm, hgt⟩
  have hNot : ¬ toLex x < toLex (gridFlip x) := lt_asymm hLex
  rw [lexOrient, ite_eq_right_of_eq_false _ _ (eq_false hNot),
    ite_eq_left_of_eq_true _ _ (eq_true hLex)]

private def centeredCoord {n d : ℕ} (x : Fin d → Fin n) (j : Fin d) : ℤ :=
  2 * ((x j : ℕ) : ℤ) - ((n : ℤ) - 1)

private lemma centeredCoord_gridFlip {n d : ℕ} (x : Fin d → Fin n) (j : Fin d) :
    centeredCoord (gridFlip x) j = -centeredCoord x j := by
  have hlt := (x j).isLt; simp only [centeredCoord, gridFlip, Fin.val_rev]; omega

private def linCoordSum {n d : ℕ} (x : Fin d → Fin n) : ℤ := ∑ j : Fin d, centeredCoord x j

private def quadCoordSum {n d : ℕ} (x : Fin d → Fin n) : ℤ := ∑ j : Fin d, centeredCoord x j ^ 2

private noncomputable def projGrid {n d : ℕ} (x : Fin d → Fin n) : ℤ × ℤ × ℤ :=
  (linCoordSum x, quadCoordSum x, lexOrient x)

private def projFlip (y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-y.1, y.2.1, -y.2.2)

private lemma projGrid_gridFlip {n d : ℕ} (x : Fin d → Fin n) :
    projGrid (gridFlip x) = projFlip (projGrid x) := by
  have h1 : linCoordSum (gridFlip x) = -linCoordSum x := by
    simp [linCoordSum, centeredCoord_gridFlip, Finset.sum_neg_distrib]
  have h2 : quadCoordSum (gridFlip x) = quadCoordSum x := by
    simp [quadCoordSum, centeredCoord_gridFlip]
  ext <;> simp [projGrid, projFlip, h1, h2, lexOrient_gridFlip]

private lemma lexOrient_ne_zero_of_quadCoordSum_pos {n d : ℕ} (hn : 1 ≤ n) {x : Fin d → Fin n}
    (hpos : 0 < quadCoordSum x) : lexOrient x ≠ 0 := by
  intro h0
  have hFix := (gridFlip_eq_self_iff hn).mp (lexOrient_eq_zero_iff.mp h0)
  have hZero : quadCoordSum x = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hj := hFix j; have hcj : centeredCoord x j = 0 := by simp only [centeredCoord]; omega
    rw [hcj]; ring
  omega

private def coinOfProj (y : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  if y.2.2 = 1 then (y.1, y.2.1) else (-y.1, y.2.1)

private lemma snd_coinOfProj (y : ℤ × ℤ × ℤ) : (coinOfProj y).2 = y.2.1 := by
  simp only [coinOfProj]; split_ifs <;> rfl

private lemma coinOfProj_projFlip {y : ℤ × ℤ × ℤ} (hy : y.2.2 = 1 ∨ y.2.2 = -1) :
    coinOfProj (projFlip y) = coinOfProj y := by
  rcases y with ⟨z₁, z₂, s⟩; dsimp only at hy
  rcases hy with rfl | rfl <;> simp [coinOfProj, projFlip]

private lemma coinOfProj_eq_iff {y y' : ℤ × ℤ × ℤ}
    (hy : y.2.2 = 1 ∨ y.2.2 = -1) (hy' : y'.2.2 = 1 ∨ y'.2.2 = -1) :
    coinOfProj y = coinOfProj y' ↔ y' = y ∨ y' = projFlip y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hEq ↦ by rw [hEq])
    fun hEq ↦ by rw [hEq, coinOfProj_projFlip hy]⟩
  rcases y with ⟨z₁, z₂, s⟩; rcases y' with ⟨z₁', z₂', s'⟩
  dsimp only at hy hy'
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> dsimp [coinOfProj] at h1 h2
  · exact Or.inl (Prod.ext h1.symm (Prod.ext h2.symm rfl))
  · exact Or.inr (Prod.ext (by dsimp [projFlip]; omega) (Prod.ext h2.symm rfl))
  · exact Or.inr (Prod.ext (by dsimp [projFlip]; omega) (Prod.ext h2.symm rfl))
  · exact Or.inl (Prod.ext (by omega) (Prod.ext h2.symm rfl))

private def projColor (ω : ℤ × ℤ → Bool) (y : ℤ × ℤ × ℤ) : Bool :=
  if y.2.2 = 1 then ω (y.1, y.2.1) else if y.2.2 = -1 then !(ω (-y.1, y.2.1)) else true

private lemma projColor_projFlip {y : ℤ × ℤ × ℤ} (hy : y.2.2 = 1 ∨ y.2.2 = -1)
    (ω : ℤ × ℤ → Bool) : projColor ω (projFlip y) = !(projColor ω y) := by
  rcases y with ⟨z₁, z₂, s⟩; dsimp only at hy
  rcases hy with rfl | rfl <;> simp [projColor, projFlip]

private lemma projColor_eq_iff_coin {y : ℤ × ℤ × ℤ} (hy : y.2.2 = 1 ∨ y.2.2 = -1)
    (ω : ℤ × ℤ → Bool) (b : Bool) :
    projColor ω y = b ↔ ω (coinOfProj y) = (if y.2.2 = 1 then b else !b) := by
  rcases y with ⟨z₁, z₂, s⟩; dsimp only at hy
  rcases hy with rfl | rfl
  · simp [projColor, coinOfProj]
  · cases hω : ω (-z₁, z₂) <;> cases b <;> simp [projColor, coinOfProj, hω]

private noncomputable def gridRandColor {n d : ℕ} (ω : ℤ × ℤ → Bool) (x : Fin d → Fin n) : Bool :=
  projColor ω (projGrid x)

private lemma gridRandColor_gridFlip_of_ne {n d : ℕ} (ω : ℤ × ℤ → Bool)
    {x : Fin d → Fin n} (hne : gridFlip x ≠ x) :
    gridRandColor ω (gridFlip x) = !(gridRandColor ω x) := by
  rw [gridRandColor, gridRandColor, projGrid_gridFlip]
  exact projColor_projFlip
    (lexOrient_eq_one_or_neg_one_of_ne_zero (mt lexOrient_eq_zero_iff.mp hne)) ω

private lemma gridRandColor_of_gridFlip_eq {n d : ℕ} (ω : ℤ × ℤ → Bool) {x : Fin d → Fin n}
    (hFix : gridFlip x = x) : gridRandColor ω x = true := by
  simp [gridRandColor, projGrid, projColor, lexOrient_eq_zero_iff.mpr hFix]

private lemma isHalvingColoring_gridRandColor {n d : ℕ} (hn : 1 ≤ n) (ω : ℤ × ℤ → Bool) :
    IsHalvingColoring (gridRandColor (n := n) (d := d) ω) := by
  rw [isHalvingColoring_def]
  let F := Finset.univ.filter (fun x : Fin d → Fin n ↦ gridRandColor ω x = false)
  let T := Finset.univ.filter (fun x : Fin d → Fin n ↦ gridFlip x ≠ x ∧ gridRandColor ω x = true)
  let Fix := Finset.univ.filter (fun x : Fin d → Fin n ↦ gridFlip x = x)
  change F.card = Fintype.card (Fin d → Fin n) / 2
  have hFT : F.card = T.card := Finset.card_bij (fun x _ ↦ gridFlip x)
    (fun x hx ↦ by
      have hxF : gridRandColor ω x = false := (Finset.mem_filter.mp hx).2
      have hne : gridFlip x ≠ x := fun hEq ↦
        Bool.noConfusion ((gridRandColor_of_gridFlip_eq ω hEq).symm.trans hxF)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [gridFlip_gridFlip]; exact hne.symm, ?_⟩
      rw [gridRandColor_gridFlip_of_ne ω hne, hxF]; rfl)
    (fun x₁ _ x₂ _ hEq ↦ by
      have h := congr_arg gridFlip hEq; rwa [gridFlip_gridFlip, gridFlip_gridFlip] at h)
    (fun y hy ↦ by
      obtain ⟨-, hneY, hyT⟩ := Finset.mem_filter.mp hy
      refine ⟨gridFlip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, gridFlip_gridFlip y⟩
      rw [gridRandColor_gridFlip_of_ne ω hneY, hyT]; rfl)
  have hDisjFT : Disjoint F T := Finset.disjoint_left.mpr fun x hxF hxT ↦
    Bool.noConfusion ((Finset.mem_filter.mp hxF).2.symm.trans (Finset.mem_filter.mp hxT).2.2)
  have hDisjUTFix : Disjoint (F ∪ T) Fix := Finset.disjoint_left.mpr fun x hxUT hxFix ↦
    (Finset.mem_union.mp hxUT).elim
      (fun hxF ↦ Bool.noConfusion ((gridRandColor_of_gridFlip_eq ω
        (Finset.mem_filter.mp hxFix).2).symm.trans (Finset.mem_filter.mp hxF).2))
      (fun hxT ↦ (Finset.mem_filter.mp hxT).2.1 (Finset.mem_filter.mp hxFix).2)
  have hUnion : F ∪ T ∪ Fix = Finset.univ := by
    ext x; simp only [F, T, Fix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases hFix : gridFlip x = x
    · exact Or.inr hFix
    · cases gridRandColor ω x <;> [exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr ⟨hFix, rfl⟩)]
  have hSum : F.card + T.card + Fix.card = Fintype.card (Fin d → Fin n) := by
    rw [← Finset.card_union_of_disjoint hDisjFT, ← Finset.card_union_of_disjoint hDisjUTFix,
      hUnion, Finset.card_univ]
  have hFixLe : Fix.card ≤ 1 := card_filter_gridFlip_eq_self_le_one hn; omega
end FlipAndProjection

section LineProfilesAndProbBound

private def posCount {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin d ↦ w j = Sum.inl true)).card

private def negCount {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin d ↦ w j = Sum.inl false)).card

private def constQuadSum {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) : ℤ :=
  ∑ j : Fin d, match w j with
    | Sum.inl _ => 0 | Sum.inr c => (2 * ((c : ℕ) : ℤ) - ((n : ℤ) - 1)) ^ 2

private lemma constQuadSum_nonneg {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) : 0 ≤ constQuadSum w :=
  Finset.sum_nonneg fun j _ ↦ by rcases w j with _ | _ <;> [exact le_rfl; exact sq_nonneg _]

private lemma one_le_posCount_add_negCount {n d : ℕ} {w : Fin d → Bool ⊕ Fin n}
    (hw : ∃ j, (w j).isLeft) : 1 ≤ posCount w + negCount w := by
  obtain ⟨j₀, hj₀⟩ := hw
  rcases h : w j₀ with (_ | _) | c
  · have hpos : 0 < negCount w :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩⟩
    omega
  · have hpos : 0 < posCount w :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩⟩
    omega
  · rw [h] at hj₀; simp at hj₀

private lemma sum_word_inl_const {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (a b : ℤ) :
    (∑ j : Fin d, ((if w j = Sum.inl true then a else 0) +
      (if w j = Sum.inl false then b else 0))) =
      (posCount w : ℤ) * a + (negCount w : ℤ) * b := by
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  rfl

private lemma linCoordSum_geometricLineOfWord {n d : ℕ} (hn : 1 ≤ n)
    (w : Fin d → Bool ⊕ Fin n) (k : Fin n) :
    linCoordSum (geometricLineOfWord w k) =
      linCoordSum (geometricLineOfWord w ⟨0, hn⟩) +
        2 * ((posCount w : ℤ) - (negCount w : ℤ)) * (k : ℤ) := by
  have hDiff : linCoordSum (geometricLineOfWord w k) -
      linCoordSum (geometricLineOfWord w ⟨0, hn⟩) =
      ∑ j : Fin d, ((if w j = Sum.inl true then (2 * (k : ℤ) : ℤ) else 0) +
        (if w j = Sum.inl false then -(2 * (k : ℤ)) else 0)) := by
    rw [linCoordSum, linCoordSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk_lt := k.isLt
    rcases hj : w j with (_ | _) | c
    · simp only [centeredCoord, geometricLineOfWord_def, hj, Fin.val_rev, ↓reduceIte,
        Sum.inl.injEq, Bool.false_eq_true, zero_add]; omega
    · simp only [centeredCoord, geometricLineOfWord_def, hj, ↓reduceIte,
        Sum.inl.injEq, Bool.true_eq_false, add_zero]; omega
    · simp [centeredCoord, geometricLineOfWord_def, hj]
  rw [sum_word_inl_const] at hDiff; linarith

private lemma quadCoordSum_geometricLineOfWord {n d : ℕ}
    (w : Fin d → Bool ⊕ Fin n) (k : Fin n) :
    quadCoordSum (geometricLineOfWord w k) =
      constQuadSum w +
        ((posCount w : ℤ) + (negCount w : ℤ)) * (2 * (k : ℤ) - ((n : ℤ) - 1)) ^ 2 := by
  let sqK : ℤ := (2 * (k : ℤ) - ((n : ℤ) - 1)) ^ 2
  have hDiff : quadCoordSum (geometricLineOfWord w k) - constQuadSum w =
      ∑ j : Fin d, ((if w j = Sum.inl true then sqK else 0) +
        (if w j = Sum.inl false then sqK else 0)) := by
    rw [quadCoordSum, constQuadSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk_lt := k.isLt
    rcases hj : w j with (_ | _) | c
    · simp only [centeredCoord, geometricLineOfWord_def, hj, Fin.val_rev, sqK, ↓reduceIte,
        Sum.inl.injEq, Bool.false_eq_true, zero_add, sub_zero]
      have hVal : 2 * (((n - (k + 1) : ℕ) : ℤ)) - ((n : ℤ) - 1) =
          -(2 * (k : ℤ) - ((n : ℤ) - 1)) := by omega
      rw [hVal]; ring
    · simp [centeredCoord, geometricLineOfWord_def, hj, sqK]
    · simp [centeredCoord, geometricLineOfWord_def, hj]
  rw [sum_word_inl_const] at hDiff; linarith

private noncomputable def fairCoinMeasure : Measure (ℤ × ℤ → Bool) :=
  bernoulliHomMeasure (ℤ × ℤ) ⟨1 / 2, by norm_num, by norm_num⟩

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure]; infer_instance

private lemma fairCoinMeasure_real_eval (u : ℤ × ℤ) (b : Bool) :
    fairCoinMeasure.real {ω | ω u = b} = 1 / 2 := by
  cases b
  · rw [fairCoinMeasure, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]; norm_num
  · rw [fairCoinMeasure, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

private lemma fairCoinMeasure_real_forall_projColor {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ)
    (I : Finset (Fin n)) (b : Bool)
    (hSign : ∀ k ∈ I, (e k).2.2 = 1 ∨ (e k).2.2 = -1)
    (hInj : Set.InjOn (fun k ↦ coinOfProj (e k)) (I : Set (Fin n))) :
    fairCoinMeasure.real {ω | ∀ k ∈ I, projColor ω (e k) = b} = (1 / 2 : ℝ) ^ I.card := by
  classical
  let u : Fin n → ℤ × ℤ := fun k ↦ coinOfProj (e k)
  let target : Fin n → Bool := fun k ↦ if (e k).2.2 = 1 then b else !b
  let S : Finset (ℤ × ℤ) := I.image u
  let tCoin : ℤ × ℤ → Bool := fun v ↦ if hv : ∃ k ∈ I, u k = v then target hv.choose else true
  have htCoin : ∀ k ∈ I, tCoin (u k) = target k := fun k hk ↦ by
    have hv : ∃ k' ∈ I, u k' = u k := ⟨k, hk, rfl⟩
    simp only [tCoin, hv, ↓reduceDIte]
    exact congr_arg target (hInj hv.choose_spec.1 hk hv.choose_spec.2)
  have hEventEq : {ω : ℤ × ℤ → Bool | ∀ k ∈ I, projColor ω (e k) = b} =
      ⋂ v ∈ S, (fun ω : ℤ × ℤ → Bool ↦ ω v) ⁻¹' ({tCoin v} : Set Bool) := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_image, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨?_, fun h k hk ↦
      (projColor_eq_iff_coin (hSign k hk) ω b).mpr ((h (u k) ⟨k, hk, rfl⟩).trans (htCoin k hk))⟩
    rintro h _ ⟨k, hk, rfl⟩; rw [htCoin k hk]
    exact (projColor_eq_iff_coin (hSign k hk) ω b).mp (h k hk)
  have hind : iIndepFun (fun v (ω : ℤ × ℤ → Bool) ↦ ω v) fairCoinMeasure := by
    rw [fairCoinMeasure, bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  rw [hEventEq, measureReal_def,
    hind.measure_inter_preimage_eq_mul S (fun v _ ↦ measurableSet_singleton (tCoin v)),
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def,
    show ∀ v : ℤ × ℤ, (fun ω : ℤ × ℤ → Bool ↦ ω v) ⁻¹' ({tCoin v} : Set Bool) =
      {ω | ω v = tCoin v} from fun _ ↦ rfl,
    fairCoinMeasure_real_eval, Finset.prod_const]
  rw [Finset.card_image_of_injOn hInj]

private def badTupleEvent {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ) : Set (ℤ × ℤ → Bool) :=
  {ω | ∃ b : Bool, ∀ k : Fin n, projColor ω (e k) = b}

private lemma badTupleEvent_eq_union {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ) :
    badTupleEvent e =
      {ω | ∀ k : Fin n, projColor ω (e k) = true} ∪
        {ω | ∀ k : Fin n, projColor ω (e k) = false} := by
  ext ω; simp only [badTupleEvent, Set.mem_ofPred_eq, Set.mem_union, Bool.exists_bool]
  exact Or.comm

private def tupleCoins {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.univ.filter (fun k : Fin n ↦ (e k).2.2 ≠ 0)).image (fun k ↦ coinOfProj (e k))

private lemma measurableSet_blockSigma_badTupleEvent {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : ℤ × ℤ → Bool) ↦ ω v)
      (tupleCoins e : Set (ℤ × ℤ))] (badTupleEvent e) := by
  let Z : (ℤ × ℤ) → (ℤ × ℤ → Bool) → Bool := fun v ω ↦ ω v
  let m := TauCeti.Probability.blockSigma Z (tupleCoins e : Set (ℤ × ℤ))
  have hCoordMeas : ∀ k : Fin n, Measurable[m] (fun ω : ℤ × ℤ → Bool ↦ projColor ω (e k)) := by
    intro k
    have hMemOfNe : (e k).2.2 ≠ 0 → coinOfProj (e k) ∈ (tupleCoins e : Set (ℤ × ℤ)) := fun hne ↦
      Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    by_cases hs1 : (e k).2.2 = 1
    · have hFun : (fun ω : ℤ × ℤ → Bool ↦ projColor ω (e k)) = Z (coinOfProj (e k)) := by
        ext ω; simp [projColor, coinOfProj, hs1, Z]
      rw [hFun]; exact TauCeti.Probability.measurable_blockSigma_of_mem (hMemOfNe (by omega))
    · by_cases hs2 : (e k).2.2 = -1
      · have hFun : (fun ω : ℤ × ℤ → Bool ↦ projColor ω (e k)) =
            Bool.not ∘ Z (coinOfProj (e k)) := by ext ω; simp [projColor, coinOfProj, hs2, Z]
        rw [hFun]
        exact (measurable_of_countable Bool.not).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (hMemOfNe (by omega)))
      · have hFun : (fun ω : ℤ × ℤ → Bool ↦ projColor ω (e k)) = fun _ ↦ true := by
          ext ω; simp [projColor, hs1, hs2]
        rw [hFun]; exact measurable_const
  have hAllEq : ∀ b : Bool, MeasurableSet[m] {ω : ℤ × ℤ → Bool | ∀ k, projColor ω (e k) = b} := by
    intro b
    rw [show {ω : ℤ × ℤ → Bool | ∀ k, projColor ω (e k) = b} =
        ⋂ k : Fin n, (fun ω ↦ projColor ω (e k)) ⁻¹' ({b} : Set Bool) by ext; simp]
    exact @MeasurableSet.iInter _ _ m _ _ fun k ↦
      (measurableSet_singleton b).preimage (hCoordMeas k)
  rw [badTupleEvent_eq_union]; exact @MeasurableSet.union _ m _ _ (hAllEq true) (hAllEq false)

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m)).card = m := by
  have hBij : (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m)).card = (Finset.range m).card :=
    Finset.card_bij (fun k _ ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans_le hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
  rw [hBij, Finset.card_range]

private lemma injOn_coinOfProj_of_two_mul_le {n d : ℕ}
    {w : Fin d → Bool ⊕ Fin n} (hw : ∃ j, (w j).isLeft) {I : Finset (Fin n)}
    (hI : ∀ k ∈ I, 2 * (k : ℕ) ≤ n - 1) :
    Set.InjOn (fun k ↦ coinOfProj (projGrid (geometricLineOfWord w k))) (I : Set (Fin n)) := by
  intro k₁ hk₁ k₂ hk₂ hEq
  have hSnd := congr_arg Prod.snd hEq
  simp only [snd_coinOfProj, projGrid, quadCoordSum_geometricLineOfWord] at hSnd
  have hpq : (1 : ℤ) ≤ (posCount w : ℤ) + (negCount w : ℤ) := by
    exact_mod_cast one_le_posCount_add_negCount hw
  have hSqEq : (2 * ((k₁ : ℕ) : ℤ) - ((n : ℤ) - 1)) ^ 2 =
      (2 * ((k₂ : ℕ) : ℤ) - ((n : ℤ) - 1)) ^ 2 := by nlinarith
  have hk₁Lt := k₁.isLt
  have hk₁B := hI k₁ (Finset.mem_coe.mp hk₁); have hk₂B := hI k₂ (Finset.mem_coe.mp hk₂)
  have hk₁Z : 2 * ((k₁ : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hk₂Z : 2 * ((k₂ : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  apply Fin.ext; have hIntEq : ((k₁ : ℕ) : ℤ) = ((k₂ : ℕ) : ℤ) := by nlinarith
  omega

private lemma sign_projGrid_of_two_mul_lt {n d : ℕ} (hn : 1 ≤ n)
    {w : Fin d → Bool ⊕ Fin n} (hw : ∃ j, (w j).isLeft) {k : Fin n} (hk : 2 * (k : ℕ) < n - 1) :
    (projGrid (geometricLineOfWord w k)).2.2 = 1 ∨
      (projGrid (geometricLineOfWord w k)).2.2 = -1 := by
  refine lexOrient_eq_one_or_neg_one_of_ne_zero (lexOrient_ne_zero_of_quadCoordSum_pos hn ?_)
  rw [quadCoordSum_geometricLineOfWord]
  have hβ := constQuadSum_nonneg w
  have hpq : (1 : ℤ) ≤ (posCount w : ℤ) + (negCount w : ℤ) := by
    exact_mod_cast one_le_posCount_add_negCount hw
  have hkZ : 2 * ((k : ℕ) : ℤ) ≤ (n : ℤ) - 2 := by omega
  have hSq : (1 : ℤ) ≤ (2 * ((k : ℕ) : ℤ) - ((n : ℤ) - 1)) ^ 2 := by nlinarith
  nlinarith

private lemma half_pow_eq_two_rpow_neg (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]

private lemma fairCoinMeasure_real_badTupleEvent_le_two_mul_pow {n : ℕ}
    (e : Fin n → ℤ × ℤ × ℤ) (I : Finset (Fin n))
    (hSign : ∀ k ∈ I, (e k).2.2 = 1 ∨ (e k).2.2 = -1)
    (hInj : Set.InjOn (fun k ↦ coinOfProj (e k)) (I : Set (Fin n))) :
    fairCoinMeasure.real (badTupleEvent e) ≤ 2 * (1 / 2 : ℝ) ^ I.card := by
  have hSub : badTupleEvent e ⊆
      {ω | ∀ k ∈ I, projColor ω (e k) = true} ∪ {ω | ∀ k ∈ I, projColor ω (e k) = false} := by
    rw [badTupleEvent_eq_union]
    exact Set.union_subset_union (fun _ h k _ ↦ h k) (fun _ h k _ ↦ h k)
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [fairCoinMeasure_real_forall_projColor e I true hSign hInj,
    fairCoinMeasure_real_forall_projColor e I false hSign hInj]; ring

private lemma fairCoinMeasure_real_badTupleEvent_le {n d : ℕ} (hn : 3 ≤ n)
    {w : Fin d → Bool ⊕ Fin n} (hw : ∃ j, (w j).isLeft) :
    fairCoinMeasure.real (badTupleEvent (fun k ↦ projGrid (geometricLineOfWord w k))) ≤
      (2 : ℝ) ^ (-(((n : ℝ) - 2) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  let e : Fin n → ℤ × ℤ × ℤ := fun k ↦ projGrid (geometricLineOfWord w k)
  let I : ℕ → Finset (Fin n) := fun t ↦ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < t)
  have hLowSign : ∀ t : ℕ, 2 * t ≤ n → ∀ k ∈ I t, (e k).2.2 = 1 ∨ (e k).2.2 = -1 :=
    fun t ht k hk ↦ by
      have hkLt := (Finset.mem_filter.mp hk).2; exact sign_projGrid_of_two_mul_lt hn1 hw (by omega)
  have hLowInj : ∀ t : ℕ, 2 * t ≤ n + 1 →
      Set.InjOn (fun k ↦ coinOfProj (e k)) (I t : Set (Fin n)) := fun t ht ↦
    injOn_coinOfProj_of_two_mul_le hw fun k hk ↦ by
      have hkLt := (Finset.mem_filter.mp hk).2; omega
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases m with _ | m'
    · omega
    · have hm2 : n = 2 * m' + 2 := by omega
      refine (fairCoinMeasure_real_badTupleEvent_le_two_mul_pow e (I (m' + 1))
        (hLowSign (m' + 1) (by omega)) (hLowInj (m' + 1) (by omega))).trans_eq ?_
      rw [card_filter_val_lt (by omega), pow_succ,
        show 2 * ((1 / 2 : ℝ) ^ m' * (1 / 2)) = (1 / 2 : ℝ) ^ m' by ring,
        half_pow_eq_two_rpow_neg]
      congr 1; have hnReal : (n : ℝ) = 2 * (m' : ℝ) + 2 := by exact_mod_cast hm2
      linarith
  · let kMid : Fin n := ⟨m, by omega⟩
    have hExpLe : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(((n : ℝ) - 2) / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hnReal : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    by_cases hMidZero : (e kMid).2.2 = 0
    · have hSub : badTupleEvent e ⊆ {ω | ∀ k ∈ I m, projColor ω (e k) = true} := by
        rintro ω ⟨b, hb⟩; cases b
        · have hMidTrue : projColor ω (e kMid) = true := by simp [projColor, hMidZero]
          exact Bool.noConfusion (hMidTrue.symm.trans (hb kMid))
        · exact fun k _ ↦ hb k
      refine (measureReal_mono hSub).trans ?_
      rw [fairCoinMeasure_real_forall_projColor e (I m) true
        (hLowSign m (by omega)) (hLowInj m (by omega)),
        card_filter_val_lt (by omega), half_pow_eq_two_rpow_neg]; exact hExpLe
    · have hI₁Sign : ∀ k ∈ I (m + 1), (e k).2.2 = 1 ∨ (e k).2.2 = -1 := fun k hk ↦ by
        have hkLt := (Finset.mem_filter.mp hk).2
        by_cases hkEq : (k : ℕ) = m
        · have hkMid : k = kMid := Fin.ext hkEq
          rw [hkMid]; exact lexOrient_eq_one_or_neg_one_of_ne_zero hMidZero
        · exact sign_projGrid_of_two_mul_lt hn1 hw (by omega)
      refine (fairCoinMeasure_real_badTupleEvent_le_two_mul_pow e (I (m + 1))
        hI₁Sign (hLowInj (m + 1) (by omega))).trans ?_
      rw [card_filter_val_lt (by omega), pow_succ,
        show 2 * ((1 / 2 : ℝ) ^ m * (1 / 2)) = (1 / 2 : ℝ) ^ m by ring,
        half_pow_eq_two_rpow_neg]; exact hExpLe
end LineProfilesAndProbBound

section DependencyDegreeAndLLL

private def signProfile (n : ℕ) (idx : Fin 8) (r : Fin n) : ℤ :=
  match idx.val with
  | 0 => 1 | 1 => -1
  | 2 => if 2 * (r : ℕ) < n - 1 then 1 else if n - 1 < 2 * (r : ℕ) then -1 else -1
  | 3 => if 2 * (r : ℕ) < n - 1 then 1 else if n - 1 < 2 * (r : ℕ) then -1 else 0
  | 4 => if 2 * (r : ℕ) < n - 1 then 1 else if n - 1 < 2 * (r : ℕ) then -1 else 1
  | 5 => if 2 * (r : ℕ) < n - 1 then -1 else if n - 1 < 2 * (r : ℕ) then 1 else -1
  | 6 => if 2 * (r : ℕ) < n - 1 then -1 else if n - 1 < 2 * (r : ℕ) then 1 else 0
  | _ => if 2 * (r : ℕ) < n - 1 then -1 else if n - 1 < 2 * (r : ℕ) then 1 else 1

private def isNonCenterSym (n : ℕ) : Bool ⊕ Fin n → Bool
  | Sum.inl _ => true | Sum.inr c => decide (2 * (c : ℕ) ≠ n - 1)

private lemma exists_idx_signProfile_of_step {n : ℕ} {f : Fin n → ℤ} {s₀ : ℤ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hNonMid : ∀ r : Fin n, 2 * (r : ℕ) ≠ n - 1 → f r = if 2 * (r : ℕ) < n - 1 then s₀ else -s₀)
    {mVal : ℤ} (hmCases : mVal = 1 ∨ mVal = -1 ∨ mVal = 0)
    (hMid : ∀ r : Fin n, 2 * (r : ℕ) = n - 1 → f r = mVal) :
    ∃ idx : Fin 8, ∀ r : Fin n, f r = signProfile n idx r := by
  have hEq : ∀ r : Fin n, f r =
      if 2 * (r : ℕ) < n - 1 then s₀ else if n - 1 < 2 * (r : ℕ) then -s₀ else mVal := fun r ↦ by
    by_cases hr : 2 * (r : ℕ) = n - 1
    · rw [hMid r hr]; split_ifs <;> omega
    · rw [hNonMid r hr]; split_ifs <;> omega
  rcases hs₀ with rfl | rfl <;> rcases hmCases with rfl | rfl | rfl
  · exact ⟨⟨4, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile]⟩
  · exact ⟨⟨2, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile]⟩
  · exact ⟨⟨3, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile]⟩
  · exact ⟨⟨7, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile, Int.reduceNeg]⟩
  · exact ⟨⟨5, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile, Int.reduceNeg]⟩
  · exact ⟨⟨6, by omega⟩, fun r ↦ by rw [hEq r]; simp only [signProfile, Int.reduceNeg]⟩

private lemma exists_signProfile_of_isLeft {n d : ℕ} (hn : 1 ≤ n) {w : Fin d → Bool ⊕ Fin n}
    (hw : ∃ j, (w j).isLeft) :
    ∃ idx : Fin 8, ∀ r : Fin n, lexOrient (geometricLineOfWord w r) = signProfile n idx r := by
  let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ isNonCenterSym n (w j) = true)
  have hSNe : S.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hw
    refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases h : w j₀ with b | c <;> [rfl; (rw [h] at hj₀; simp at hj₀)]
  let j₁ : Fin d := S.min' hSNe
  have hj₁Mem : isNonCenterSym n (w j₁) = true := (Finset.mem_filter.mp (Finset.min'_mem S hSNe)).2
  have hPre : ∀ (r : Fin n) (j : Fin d), j < j₁ →
      geometricLineOfWord w r j = gridFlip (geometricLineOfWord w r) j := fun r j hjLt ↦ by
    have hjNot : j ∉ S := fun hjS ↦ lt_irrefl _ ((Finset.min'_le S j hjS).trans_lt hjLt)
    have hjSym : isNonCenterSym n (w j) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rcases hwj : w j with b | c
    · simp [isNonCenterSym, hwj] at hjSym
    · simp only [isNonCenterSym, hwj, decide_eq_false_iff_not, not_not] at hjSym
      apply Fin.ext; have hc_lt := c.isLt
      simp only [gridFlip, geometricLineOfWord_def, hwj, Fin.val_rev]; omega
  let rMid : Fin n := ⟨(n - 1) / 2, by omega⟩
  have hAtMid : ∀ r : Fin n, 2 * (r : ℕ) = n - 1 →
      lexOrient (geometricLineOfWord w r) = lexOrient (geometricLineOfWord w rMid) := fun r hrEq ↦
    congr_arg (fun t ↦ lexOrient (geometricLineOfWord w t)) (Fin.ext (by dsimp [rMid]; omega))
  rcases hwj₁ : w j₁ with (_ | _) | c
  · refine exists_idx_signProfile_of_step (s₀ := -1) (Or.inr rfl) (fun r hrNe ↦ ?_)
      (lexOrient_cases _) hAtMid
    have hr_lt := r.isLt; split_ifs with hrLt
    · refine lexOrient_eq_neg_one_of_first_gt (hPre r) (Fin.lt_def.mpr ?_)
      simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.rev_rev, Fin.val_rev]; omega
    · refine (lexOrient_eq_one_of_first_lt (hPre r) (Fin.lt_def.mpr ?_)).trans (by norm_num)
      simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.rev_rev, Fin.val_rev]; omega
  · refine exists_idx_signProfile_of_step (s₀ := 1) (Or.inl rfl) (fun r hrNe ↦ ?_)
      (lexOrient_cases _) hAtMid
    have hr_lt := r.isLt; split_ifs with hrLt
    · refine lexOrient_eq_one_of_first_lt (hPre r) (Fin.lt_def.mpr ?_)
      simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.val_rev]; omega
    · refine lexOrient_eq_neg_one_of_first_gt (hPre r) (Fin.lt_def.mpr ?_)
      simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.val_rev]; omega
  · simp only [isNonCenterSym, hwj₁, decide_eq_true_eq] at hj₁Mem
    have hc_lt := c.isLt; by_cases hcLt : 2 * (c : ℕ) < n - 1
    · refine ⟨⟨0, by omega⟩, fun r ↦ (lexOrient_eq_one_of_first_lt (hPre r) ?_).trans rfl⟩
      rw [Fin.lt_def]; simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.val_rev]; omega
    · refine ⟨⟨1, by omega⟩, fun r ↦ (lexOrient_eq_neg_one_of_first_gt (hPre r) ?_).trans rfl⟩
      rw [Fin.lt_def]; simp only [gridFlip, geometricLineOfWord_def, hwj₁, Fin.val_rev]; omega

private def tupleSupportDigraph (n : ℕ) : Digraph (Fin n → ℤ × ℤ × ℤ) where
  Adj e e' := ¬ Disjoint (tupleCoins e) (tupleCoins e')

private lemma isEventDependencyDigraph_tupleSupportDigraph (n : ℕ) :
    IsEventDependencyDigraph (tupleSupportDigraph n) badTupleEvent fairCoinMeasure :=
  isEventDependencyDigraph_of_blockSigma (Ξ := fun v (ω : ℤ × ℤ → Bool) ↦ ω v)
    (fun v ↦ measurable_pi_apply v)
    (by rw [fairCoinMeasure, bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _)
    (fun e ↦ (tupleCoins e : Set (ℤ × ℤ))) measurableSet_blockSigma_badTupleEvent
    (fun _ _ _ hnd ↦ Finset.disjoint_coe.not.mp hnd)

private def reconstructTuple {n : ℕ} (e : Fin n → ℤ × ℤ × ℤ)
    (param : Bool × Fin n × Fin n × (ℕ × ℕ) × Fin 8) (r : Fin n) : ℤ × ℤ × ℤ :=
  let yStar := if param.1 then projFlip (e param.2.1) else e param.2.1
  let k' := param.2.2.1; let p' := param.2.2.2.1.1; let q' := param.2.2.2.1.2
  (yStar.1 + 2 * ((p' : ℤ) - (q' : ℤ)) * ((r : ℤ) - (k' : ℤ)),
   yStar.2.1 + ((p' : ℤ) + (q' : ℤ)) *
     ((2 * (r : ℤ) - ((n : ℤ) - 1)) ^ 2 - (2 * (k' : ℤ) - ((n : ℤ) - 1)) ^ 2),
   signProfile n param.2.2.2.2 r)

private lemma outDegree_tupleSupportDigraph_le {n d : ℕ} (hn : 3 ≤ n)
    {ℰ : Finset (Fin n → ℤ × ℤ × ℤ)}
    (hℰ : ∀ e ∈ ℰ, ∃ w : Fin d → Bool ⊕ Fin n,
      (∃ j, (w j).isLeft) ∧ e = fun r ↦ projGrid (geometricLineOfWord w r))
    {e : Fin n → ℤ × ℤ × ℤ} (he : e ∈ ℰ) :
    ((tupleSupportDigraph n).outNeighborFinsetIn ℰ e).card + 1 ≤ 16 * n ^ 2 * d * (d + 2) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let M : Finset (Fin n → ℤ × ℤ × ℤ) :=
    ℰ.filter (fun e' ↦ ¬ Disjoint (tupleCoins e) (tupleCoins e'))
  have heCoinsNe : (tupleCoins e).Nonempty := by
    obtain ⟨w, hw, rfl⟩ := hℰ e he
    have hSign0 := sign_projGrid_of_two_mul_lt hn1 hw (k := ⟨0, hn1⟩) (by simp; omega)
    refine ⟨coinOfProj (projGrid (geometricLineOfWord w ⟨0, hn1⟩)),
      Finset.mem_image.mpr ⟨⟨0, hn1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
    rcases hSign0 with h | h <;> simp [h]
  have heMemM : e ∈ M := Finset.mem_filter.mpr ⟨he, Finset.not_disjoint_iff.mpr
    (let ⟨u, hu⟩ := heCoinsNe; ⟨u, hu, hu⟩)⟩
  have hMEqInsert : M = insert e ((tupleSupportDigraph n).outNeighborFinsetIn ℰ e) := by
    ext e'; simp only [M, Finset.mem_filter, Finset.mem_insert, Digraph.mem_outNeighborFinsetIn,
      tupleSupportDigraph]
    refine ⟨fun ⟨he'ℰ, hnd⟩ ↦ ?_, ?_⟩
    · by_cases hEq : e' = e <;> [exact Or.inl hEq; exact Or.inr ⟨he'ℰ, hEq, hnd⟩]
    · rintro (rfl | ⟨he'ℰ, _, hnd⟩) <;>
        [exact ⟨he, (Finset.mem_filter.mp heMemM).2⟩; exact ⟨he'ℰ, hnd⟩]
  have hMCard : M.card = ((tupleSupportDigraph n).outNeighborFinsetIn ℰ e).card + 1 := by
    rw [hMEqInsert, Finset.card_insert_of_notMem (Digraph.notMem_outNeighborFinsetIn_self _ _ _)]
  let PQSet : Finset (ℕ × ℕ) := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).erase (0, 0)
  have hPQCard : PQSet.card = d * (d + 2) := by
    rw [Finset.card_erase_of_mem (by simp), Finset.card_product, Finset.card_range]
    exact Nat.sub_eq_of_eq_add (by ring)
  let Params : Finset (Bool × Fin n × Fin n × (ℕ × ℕ) × Fin 8) :=
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ PQSet ×ˢ Finset.univ
  have hParamsCard : Params.card = 16 * n ^ 2 * d * (d + 2) := by
    simp only [Params, Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
      hPQCard]; ring
  have hSub : M ⊆ Params.image (reconstructTuple e) := by
    intro e' he'
    obtain ⟨he'ℰ, hnd⟩ := Finset.mem_filter.mp he'
    obtain ⟨w, hw, heEq⟩ := hℰ e he; obtain ⟨w', hw', he'Eq⟩ := hℰ e' he'ℰ
    obtain ⟨u, huE, huE'⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨k, hkF, hkCoin⟩ := Finset.mem_image.mp huE
    obtain ⟨k', hk'F, hk'Coin⟩ := Finset.mem_image.mp huE'
    have hkSign : (e k).2.2 = 1 ∨ (e k).2.2 = -1 := by
      have hkO : lexOrient (geometricLineOfWord w k) ≠ 0 := by
        simpa [heEq, projGrid] using (Finset.mem_filter.mp hkF).2
      simpa [heEq, projGrid] using lexOrient_eq_one_or_neg_one_of_ne_zero hkO
    have hk'Sign : (e' k').2.2 = 1 ∨ (e' k').2.2 = -1 := by
      have hk'O : lexOrient (geometricLineOfWord w' k') ≠ 0 := by
        simpa [he'Eq, projGrid] using (Finset.mem_filter.mp hk'F).2
      simpa [he'Eq, projGrid] using lexOrient_eq_one_or_neg_one_of_ne_zero hk'O
    obtain ⟨bFlip, hyStarEq⟩ : ∃ bFlip : Bool, (if bFlip then projFlip (e k) else e k) = e' k' :=
      ((coinOfProj_eq_iff hkSign hk'Sign).mp (hkCoin.trans hk'Coin.symm)).elim
        (fun hEq ↦ ⟨false, hEq.symm⟩) (fun hFlip ↦ ⟨true, hFlip.symm⟩)
    obtain ⟨idx, hIdx⟩ := exists_signProfile_of_isLeft hn1 hw'
    have hpqMem : (posCount w', negCount w') ∈ PQSet := by
      have hpLe : posCount w' ≤ d := (Finset.card_filter_le Finset.univ _).trans (by simp)
      have hqLe : negCount w' ≤ d := (Finset.card_filter_le Finset.univ _).trans (by simp)
      have hpqPos := one_le_posCount_add_negCount hw'
      refine Finset.mem_erase.mpr ⟨by simp only [ne_eq, Prod.mk.injEq]; omega,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
    refine Finset.mem_image.mpr ⟨(bFlip, k, k', (posCount w', negCount w'), idx), ?_, ?_⟩
    · simp only [Params, Finset.mem_product, Finset.mem_univ, true_and, and_true]; exact hpqMem
    · funext r; simp only [reconstructTuple, hyStarEq]; rw [he'Eq]; ext
      · dsimp only [projGrid]
        rw [linCoordSum_geometricLineOfWord hn1 w' r, linCoordSum_geometricLineOfWord hn1 w' k']
        ring
      · dsimp only [projGrid]
        rw [quadCoordSum_geometricLineOfWord w' r, quadCoordSum_geometricLineOfWord w' k']; ring
      · dsimp only [projGrid]; exact (hIdx r).symm
  rw [← hMCard, ← hParamsCard]; exact (Finset.card_le_card hSub).trans Finset.card_image_le

private lemma lll_criterion_of_lt_bpv {n d : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d)
    (hdLt : (d : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4)) :
    Real.exp 1 * (2 : ℝ) ^ (-(((n : ℝ) - 2) / 2)) *
      (((16 * n ^ 2 * d * (d + 2) - 1 : ℕ) : ℝ) + 1) ≤ 1 := by
  let m : ℕ := n - 2
  have hm3 : 3 ≤ m := by omega
  have hnEq : n = m + 2 := by omega
  have hmReal : (n : ℝ) - 2 = (m : ℝ) := by rw [hnEq]; push_cast; ring
  rw [hmReal] at hdLt ⊢
  have hMulLt : 3 * (m : ℝ) ^ 4 * (d : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 4) := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ) ^ 4)).mp hdLt; linarith
  have hLHS0 : 0 ≤ 3 * (m : ℝ) ^ 4 * (d : ℝ) := by positivity
  have hSqLt : 9 * (m : ℝ) ^ 8 * (d : ℝ) ^ 2 < (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have hMul := mul_lt_mul'' hMulLt hMulLt hLHS0 hLHS0
    have hRHS : (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ ((m : ℝ) / 4) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    linarith [show 3 * (m : ℝ) ^ 4 * (d : ℝ) * (3 * (m : ℝ) ^ 4 * (d : ℝ)) =
      9 * (m : ℝ) ^ 8 * (d : ℝ) ^ 2 by ring]
  have hNatPoly : 48 * n ^ 2 * d * (d + 2) ≤ 9 * m ^ 8 * d ^ 2 := by
    have hd2 : d * (d + 2) ≤ 2 * d ^ 2 := by nlinarith
    have hn2 : n ^ 2 ≤ 4 * m ^ 2 := by rw [hnEq]; nlinarith
    have hm6 : 384 ≤ 9 * m ^ 6 := by have h36 := Nat.pow_le_pow_left hm3 6; omega
    calc
      48 * n ^ 2 * d * (d + 2) = 48 * n ^ 2 * (d * (d + 2)) := by ring
      _ ≤ 48 * (4 * m ^ 2) * (2 * d ^ 2) := by gcongr
      _ = 384 * (m ^ 2 * d ^ 2) := by ring
      _ ≤ (9 * m ^ 6) * (m ^ 2 * d ^ 2) := Nat.mul_le_mul_right _ hm6
      _ = 9 * m ^ 8 * d ^ 2 := by ring
  have hDegSucc : (16 * n ^ 2 * d * (d + 2) - 1) + 1 = 16 * n ^ 2 * d * (d + 2) := by
    have hPos : 0 < 16 * n ^ 2 * d * (d + 2) := by positivity
    omega
  have hExpProdLe : Real.exp 1 * (((16 * n ^ 2 * d * (d + 2) - 1 : ℕ) : ℝ) + 1) ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have hDegCast : (((16 * n ^ 2 * d * (d + 2) - 1 : ℕ) : ℝ) + 1) =
        (16 * n ^ 2 * d * (d + 2) : ℝ) := by exact_mod_cast hDegSucc
    have hRealPoly : (48 * n ^ 2 * d * (d + 2) : ℝ) ≤ 9 * (m : ℝ) ^ 8 * (d : ℝ) ^ 2 := by
      exact_mod_cast hNatPoly
    rw [hDegCast]
    have hExpLe3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc
      Real.exp 1 * (16 * (n : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 2))
        ≤ 3 * (16 * (n : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 2)) := by gcongr
      _ = (48 * n ^ 2 * d * (d + 2) : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := hRealPoly.trans hSqLt.le
  calc
    Real.exp 1 * (2 : ℝ) ^ (-((m : ℝ) / 2)) *
        (((16 * n ^ 2 * d * (d + 2) - 1 : ℕ) : ℝ) + 1)
      = Real.exp 1 * (((16 * n ^ 2 * d * (d + 2) - 1 : ℕ) : ℝ) + 1) *
          (2 : ℝ) ^ (-((m : ℝ) / 2)) := by ring
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hExpProdLe (Real.rpow_pos_of_pos two_pos _).le
    _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]

private lemma exists_halving_proper_of_five_le_of_two_le {n d : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d)
    (hdLt : (d : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4)) :
    ∃ c : (Fin d → Fin n) → Bool, IsHalvingColoring c ∧ IsProperGeometricColoring c := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let chooseWord : ∀ g ∈ geometricLines n d, Fin d → Bool ⊕ Fin n :=
    fun g hg ↦ ((isGeometricLine_iff_exists_word hn2).mp (mem_geometricLines.mp hg)).choose
  have hChooseSpec : ∀ (g : Finset (Fin d → Fin n)) (hg : g ∈ geometricLines n d),
      (∃ j, (chooseWord g hg j).isLeft) ∧
        Finset.univ.image (geometricLineOfWord (chooseWord g hg)) = g :=
    fun g hg ↦ ((isGeometricLine_iff_exists_word hn2).mp (mem_geometricLines.mp hg)).choose_spec
  let lineTuple : ∀ g ∈ geometricLines n d, Fin n → ℤ × ℤ × ℤ :=
    fun g hg k ↦ projGrid (geometricLineOfWord (chooseWord g hg) k)
  let ℰ : Finset (Fin n → ℤ × ℤ × ℤ) :=
    (geometricLines n d).attach.image (fun x ↦ lineTuple x.val x.property)
  have hℰWord : ∀ e ∈ ℰ, ∃ w : Fin d → Bool ⊕ Fin n,
      (∃ j, (w j).isLeft) ∧ e = fun r ↦ projGrid (geometricLineOfWord w r) := by
    intro e he; obtain ⟨⟨g, hg⟩, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨chooseWord g hg, (hChooseSpec g hg).1, rfl⟩
  have hpBound : ∀ e ∈ ℰ, fairCoinMeasure.real (badTupleEvent e) ≤
      (2 : ℝ) ^ (-(((n : ℝ) - 2) / 2)) := by
    intro e he; obtain ⟨w, hw, rfl⟩ := hℰWord e he
    exact fairCoinMeasure_real_badTupleEvent_le hn3 hw
  have hDegBound : ∀ e ∈ ℰ, ((tupleSupportDigraph n).outNeighborFinsetIn ℰ e).card ≤
      16 * n ^ 2 * d * (d + 2) - 1 := by
    intro e he; have h := outDegree_tupleSupportDigraph_le hn3 hℰWord he; omega
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    (isEventDependencyDigraph_tupleSupportDigraph n) hpBound hDegBound
    (lll_criterion_of_lt_bpv hn hd hdLt)
  refine ⟨gridRandColor ω, isHalvingColoring_gridRandColor hn1 ω, ?_⟩
  rw [isProperGeometricColoring_def]; intro g hg ⟨b, hb⟩
  have heMem : lineTuple g hg ∈ ℰ := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
  refine hω (lineTuple g hg) heMem ⟨b, fun k ↦ hb _ ?_⟩
  exact (Finset.ext_iff.mp (hChooseSpec g hg).2 _).mp
    (Finset.mem_image_of_mem _ (Finset.mem_univ k))

end DependencyDegreeAndLLL

section MainTheorems
/-- **Beck–Pegden–Vijay Exponential Lower Bound (halving Hales–Jewett number)**:
for every integer $n \ge 3$, $2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}_{1/2}(n)$. -/
theorem beck_pegden_vijay_halvingHalesJewett {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ (halvingHalesJewett n : ℝ) := by
  have hTwoLe : 2 ≤ halvingHalesJewett n := two_le_halvingHalesJewett (by omega)
  by_cases hn5 : 5 ≤ n
  · by_contra hNotLe; push Not at hNotLe
    obtain ⟨c, hcHalving, hcProper⟩ := exists_halving_proper_of_five_le_of_two_le hn5 hTwoLe hNotLe
    exact not_isProperGeometricColoring_halvingHalesJewett hcHalving hcProper
  · have hnLe4 : n ≤ 4 := by omega
    have hExpLe : (2 : ℝ) ^ (((n : ℝ) - 2) / 4) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (z := 1) ?_).trans_eq
        (Real.rpow_one 2)
      have hnCast : (n : ℝ) ≤ 4 := by exact_mod_cast hnLe4
      linarith
    have hSubGe1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have hnCast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hDenGe3 : (3 : ℝ) ≤ 3 * ((n : ℝ) - 2) ^ 4 := by
      have hPow : (1 : ℝ) ≤ ((n : ℝ) - 2) ^ 4 := one_le_pow₀ hSubGe1; linarith
    have hFracLe : (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact hFracLe.trans (by exact_mod_cast hTwoLe)

/-- **Beck–Pegden–Vijay Exponential Lower Bound (geometric Hales–Jewett number)**:
for every integer $n \ge 3$, $2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}(n)$. -/
theorem beck_pegden_vijay_geometricHalesJewett {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ (geometricHalesJewett n : ℝ) :=
  (beck_pegden_vijay_halvingHalesJewett hn).trans
    (Nat.cast_le.mpr (halvingHalesJewett_le_geometricHalesJewett n))

/-- **Beck–Pegden–Vijay Exponential Lower Bound**: for every integer $n \ge 3$,
$2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$. -/
theorem beck_pegden_vijay {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ (halvingHalesJewett n : ℝ) ∧
      (halvingHalesJewett n : ℝ) ≤ (geometricHalesJewett n : ℝ) :=
  ⟨beck_pegden_vijay_halvingHalesJewett hn,
    Nat.cast_le.mpr (halvingHalesJewett_le_geometricHalesJewett n)⟩

/-- For every integer $n \ge 1$ with $n \ne 2$,
$2^{(n - 2)/4} / (3 (n - 2)^4) \le \mathrm{HJ}_{1/2}(n)$. -/
theorem beck_pegden_vijay_of_ne_two {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 2) :
    (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ (halvingHalesJewett n : ℝ) := by
  by_cases hn3 : 3 ≤ n
  · exact beck_pegden_vijay_halvingHalesJewett hn3
  · obtain rfl : n = 1 := by omega
    rw [halvingHalesJewett_one, Nat.cast_one]
    have hNumLe : (2 : ℝ) ^ (((1 : ℝ) - 2) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hDenEq : 3 * ((1 : ℝ) - 2) ^ 4 = 3 := by norm_num
    rw [hDenEq, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith

/-- Whenever $n \ge 3$ and $d < 2^{(n - 2)/4} / (3 (n - 2)^4)$, the hypercube grid $[n]^d$ admits
a proper halving $2$-coloring. -/
theorem exists_isHalvingColoring_and_isProperGeometricColoring_of_lt {n d : ℕ} (hn : 3 ≤ n)
    (hd : (d : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4)) :
    ∃ c : (Fin d → Fin n) → Bool, IsHalvingColoring c ∧ IsProperGeometricColoring c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · refine ⟨fun _ ↦ true, ?_, ?_⟩
    · rw [isHalvingColoring_def]; simp
    · rw [isProperGeometricColoring_def, geometricLines_zero (by omega)]; simp
  · exact exists_isHalvingColoring_and_isProper_of_lt_halvingHalesJewett hd1
      (Nat.cast_lt.mp (hd.trans_le (beck_pegden_vijay_halvingHalesJewett hn)))

/-- Concrete non-vacuity witness in the exponential regime at $n = 130$: the Beck–Pegden–Vijay
lower bound equals $16 / 3 > 5$, forcing $\mathrm{HJ}_{1/2}(130) \ge 6$. -/
theorem six_le_halvingHalesJewett_130 : 6 ≤ halvingHalesJewett 130 := by
  have hBPV := beck_pegden_vijay_halvingHalesJewett (by omega : 3 ≤ 130)
  have hVal : (2 : ℝ) ^ ((((130 : ℕ) : ℝ) - 2) / 4) / (3 * (((130 : ℕ) : ℝ) - 2) ^ 4) = 16 / 3 := by
    have hExp : ((((130 : ℕ) : ℝ) - 2) / 4) = ((32 : ℕ) : ℝ) := by norm_num
    have hBase : (((130 : ℕ) : ℝ) - 2) = (2 : ℝ) ^ 7 := by norm_num
    rw [hExp, Real.rpow_natCast, hBase, ← pow_mul,
      show (2 : ℝ) ^ 32 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (7 * 4) by rw [← pow_add],
      mul_div_mul_right _ _ (by positivity)]
    norm_num
  have hFiveLt : ((5 : ℕ) : ℝ) < (halvingHalesJewett 130 : ℝ) := by
    rw [hVal] at hBPV; push_cast; linarith
  exact Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hFiveLt)

/-- Concrete non-vacuity witness in the exponential regime at $n = 130$:
$\mathrm{HJ}(130) \ge 6$. -/
theorem six_le_geometricHalesJewett_130 : 6 ≤ geometricHalesJewett 130 :=
  six_le_halvingHalesJewett_130.trans (halvingHalesJewett_le_geometricHalesJewett 130)

/-- Concrete non-vacuity witness in dimension $d = 5$ at $n = 130$: the $5$-dimensional grid
$[130]^5$ admits a proper halving $2$-coloring. -/
theorem exists_isHalvingColoring_and_isProperGeometricColoring_fin_five_130 :
    ∃ c : (Fin 5 → Fin 130) → Bool, IsHalvingColoring c ∧ IsProperGeometricColoring c :=
  exists_isHalvingColoring_and_isProper_of_lt_halvingHalesJewett (by omega)
    (Nat.lt_of_lt_of_le (by omega : 5 < 6) six_le_halvingHalesJewett_130)
end MainTheorems
end Combinatorics
