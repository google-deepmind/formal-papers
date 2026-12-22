module

public import PaperLib.Analysis.RiemannStieltjes.Basic

import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Riemann–Darboux Equivalence, Continuous and Step Integrands, and Jump Sharpness

This module establishes the equivalence between refinement-directed Riemann–Stieltjes integrability
and Rudin's Darboux–Stieltjes upper-and-lower sum criterion for monotone nondecreasing integrators
on `[a, b]`, together with order monotonicity, uniform-norm bounds, Chasles interval additivity,
integrability of continuous functions, exact evaluation of half-open and closed interval indicators
at continuity points, density of the common continuity locus of finitely many monotone functions,
simultaneous nonnegative step-function sandwiching, and the counterexample at a shared jump
discontinuity.

## Main declarations

- `lowerRiemannStieltjesIntegral_eq_upper_of_darboux`, `hasRiemannStieltjesIntegral_of_darboux`,
  `RiemannStieltjesIntegrableOn.exists_subdivision_upper_sub_lower_lt`,
  `riemannStieltjesIntegrableOn_iff_darboux`, `riemannStieltjesIntegrableOn_iff_lower_eq_upper`,
  `RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_eq_lower`,
  `RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_eq_upper`,
  `RiemannStieltjesIntegrableOn.lowerStieltjesSum_le_riemannStieltjesIntegral`,
  `RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_le_upperStieltjesSum`:
  Riemann–Darboux equivalence and Darboux sandwich bounds on `riemannStieltjesIntegral`.
- `riemannStieltjesIntegral_nonneg`, `riemannStieltjesIntegral_mono`,
  `abs_riemannStieltjesIntegral_le`, `IntervalSubdivision.append`,
  `riemannStieltjesIntegrableOn_iff_split`, `riemannStieltjesIntegral_add_adjacent`:
  positivity, order monotonicity, supremum bound, subdivision concatenation, and Chasles interval
  additivity.
- `ContinuousOn.riemannStieltjesIntegrableOn_of_monotoneOn`,
  `Continuous.riemannStieltjesIntegrableOn_of_monotone`:
  Riemann–Stieltjes integrability of continuous functions against monotone integrators.
- `hasRiemannStieltjesIntegral_indicator_Ico_left`, `riemannStieltjesIntegral_indicator_Ico_left`,
  `hasRiemannStieltjesIntegral_indicator_Ico`, `riemannStieltjesIntegral_indicator_Ico`,
  `hasRiemannStieltjesIntegral_indicator_singleton_right`,
  `riemannStieltjesIntegral_indicator_singleton_right`,
  `hasRiemannStieltjesIntegral_indicator_Icc_right`, `riemannStieltjesIntegral_indicator_Icc_right`:
  integrability and exact integrals of half-open, singleton, and closed interval indicators at
  relative continuity points of `g`.
- `countable_compl_iInter_continuousAt_of_monotone`, `dense_iInter_continuousAt_of_monotone`,
  `IntervalSubdivision.exists_mesh_le_continuousAt`,
  `hasRiemannStieltjesIntegral_step_Ico_add_singleton`,
  `exists_subdivision_step_sandwich_of_continuousOn`, `exists_step_sandwich_of_continuousOn`:
  countability of the joint discontinuity locus, density of common continuity points for finitely
  many monotone functions, strict small-mesh subdivisions at common continuity nodes, and
  simultaneous nonnegative step-function sandwiching.
- `lowerStieltjesSum_indicator_Ici_half`, `upperStieltjesSum_indicator_Ici_half`,
  `lowerRiemannStieltjesIntegral_indicator_Ici_half`,
  `upperRiemannStieltjesIntegral_indicator_Ici_half`,
  `not_riemannStieltjesIntegrableOn_indicator_Ici_half`:
  persistent unit Darboux gap and non-integrability of `1_{[1/2, ∞)}` against itself on `[0, 1]`.

## References

* Milan Pasteka, *On statistical independence and density independence*, arXiv:2411.02357 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Set

/-! ### Subdivision concatenation and cell oscillation helpers -/

namespace IntervalSubdivision

section AppendAndCells
variable {a b c : ℝ}

/-- Concatenates a subdivision `P₁` of `[a, c]` and a subdivision `P₂` of `[c, b]` along their
common endpoint `c` into a `(P₁.n + P₂.n)`-cell subdivision of `[a, b]`. -/
@[expose]
def append (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    IntervalSubdivision a b where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts i := if hi : i.val ≤ P₁.n then P₁.pts ⟨i.val, Nat.lt_succ_of_le hi⟩
    else P₂.pts ⟨i.val - P₁.n, by omega⟩
  monotone i j hij := by
    rw [Fin.le_iff_val_le_val] at hij
    dsimp only
    split_ifs with hi hj hj
    · exact P₁.monotone (Fin.le_iff_val_le_val.mpr hij)
    · calc P₁.pts ⟨i.val, Nat.lt_succ_of_le hi⟩
          ≤ P₁.pts (Fin.last P₁.n) := P₁.monotone (Fin.le_last _)
        _ = c := P₁.pts_last
        _ = P₂.pts 0 := P₂.pts_zero.symm
        _ ≤ P₂.pts ⟨j.val - P₁.n, by omega⟩ := P₂.monotone (Fin.zero_le _)
    · omega
    · exact P₂.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  pts_zero := by simp
  pts_last := by
    have hnot : ¬ (P₁.n + P₂.n ≤ P₁.n) := by have := P₂.hn; omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact P₂.pts_last

/-- Cell count of `P₁.append P₂`. -/
@[simp, grind =]
theorem append_n (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    (P₁.append P₂).n = P₁.n + P₂.n := by rfl

/-- Node map of `P₁.append P₂`. -/
theorem append_pts (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b)
    (i : Fin ((P₁.append P₂).n + 1)) :
    (P₁.append P₂).pts i = if hi : i.val ≤ P₁.n then P₁.pts ⟨i.val, Nat.lt_succ_of_le hi⟩
      else P₂.pts ⟨i.val - P₁.n, by
        have hi' : i.val < P₁.n + P₂.n + 1 := i.isLt
        omega⟩ := by rfl

/-- Left-block node evaluation of `P₁.append P₂`. -/
theorem append_pts_left (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b)
    (i : Fin (P₁.n + 1)) :
    (P₁.append P₂).pts ⟨i.val, by
      change i.val < P₁.n + P₂.n + 1
      have := i.isLt
      omega⟩ = P₁.pts i := by
  have hi : i.val ≤ P₁.n := Nat.lt_succ_iff.mp i.isLt
  rw [append_pts]
  simp only [hi, ↓reduceDIte, Fin.eta]

/-- Right-block node evaluation of `P₁.append P₂`. -/
theorem append_pts_right (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b)
    (j : Fin (P₂.n + 1)) :
    (P₁.append P₂).pts ⟨P₁.n + j.val, by
      change P₁.n + j.val < P₁.n + P₂.n + 1
      have := j.isLt
      omega⟩ = P₂.pts j := by
  rw [append_pts]
  rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
  · have hj_eq : j = 0 := Fin.ext hj0.symm
    subst hj_eq
    simp only [Fin.val_zero, add_zero, le_rfl, ↓reduceDIte]
    exact P₁.pts_last.trans P₂.pts_zero.symm
  · have hnot : ¬ (P₁.n + j.val ≤ P₁.n) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Lower Darboux–Stieltjes sum over a concatenated subdivision `P₁.append P₂`. -/
theorem lowerStieltjesSum_append (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b)
    (f g : ℝ → ℝ) :
    (P₁.append P₂).lowerStieltjesSum f g =
      P₁.lowerStieltjesSum f g + P₂.lowerStieltjesSum f g := by
  rw [lowerStieltjesSum_def, lowerStieltjesSum_def, lowerStieltjesSum_def]
  let term (u v : ℝ) : ℝ := sInf (f '' Icc u v) * (g v - g u)
  change (∑ k : Fin (P₁.n + P₂.n),
      term ((P₁.append P₂).pts ⟨k.val, by change k.val < P₁.n + P₂.n + 1; omega⟩)
        ((P₁.append P₂).pts ⟨k.val + 1, by change k.val + 1 < P₁.n + P₂.n + 1; omega⟩)) =
    (∑ k : Fin P₁.n, term (P₁.pts k.castSucc) (P₁.pts k.succ)) +
      ∑ k : Fin P₂.n, term (P₂.pts k.castSucc) (P₂.pts k.succ)
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ term ?_ ?_
    · exact append_pts_left P₁ P₂ k.castSucc
    · exact append_pts_left P₁ P₂ k.succ
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ term ?_ ?_
    · exact append_pts_right P₁ P₂ k.castSucc
    · exact append_pts_right P₁ P₂ k.succ

/-- Upper Darboux–Stieltjes sum over a concatenated subdivision `P₁.append P₂`. -/
theorem upperStieltjesSum_append (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b)
    (f g : ℝ → ℝ) :
    (P₁.append P₂).upperStieltjesSum f g =
      P₁.upperStieltjesSum f g + P₂.upperStieltjesSum f g := by
  rw [upperStieltjesSum_def, upperStieltjesSum_def, upperStieltjesSum_def]
  let term (u v : ℝ) : ℝ := sSup (f '' Icc u v) * (g v - g u)
  change (∑ k : Fin (P₁.n + P₂.n),
      term ((P₁.append P₂).pts ⟨k.val, by change k.val < P₁.n + P₂.n + 1; omega⟩)
        ((P₁.append P₂).pts ⟨k.val + 1, by change k.val + 1 < P₁.n + P₂.n + 1; omega⟩)) =
    (∑ k : Fin P₁.n, term (P₁.pts k.castSucc) (P₁.pts k.succ)) +
      ∑ k : Fin P₂.n, term (P₂.pts k.castSucc) (P₂.pts k.succ)
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ term ?_ ?_
    · exact append_pts_left P₁ P₂ k.castSucc
    · exact append_pts_left P₁ P₂ k.succ
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ term ?_ ?_
    · exact append_pts_right P₁ P₂ k.castSucc
    · exact append_pts_right P₁ P₂ k.succ

/-- Lower Darboux–Stieltjes sum of the single-cell subdivision `uniform hab 1 Nat.one_pos`. -/
theorem lowerStieltjesSum_uniform_one (hab : a ≤ b) (f g : ℝ → ℝ) :
    (uniform hab 1 Nat.one_pos).lowerStieltjesSum f g = sInf (f '' Icc a b) * (g b - g a) := by
  rw [lowerStieltjesSum_def]
  let term (u v : ℝ) : ℝ := sInf (f '' Icc u v) * (g v - g u)
  change (∑ k : Fin 1,
      term ((uniform hab 1 Nat.one_pos).pts ⟨k.val, by change k.val < 1 + 1; omega⟩)
        ((uniform hab 1 Nat.one_pos).pts ⟨k.val + 1, by change k.val + 1 < 1 + 1; omega⟩)) =
    term a b
  rw [Fin.sum_univ_one]
  exact congrArg₂ term (uniform hab 1 Nat.one_pos).pts_zero (uniform hab 1 Nat.one_pos).pts_last

/-- Upper Darboux–Stieltjes sum of the single-cell subdivision `uniform hab 1 Nat.one_pos`. -/
theorem upperStieltjesSum_uniform_one (hab : a ≤ b) (f g : ℝ → ℝ) :
    (uniform hab 1 Nat.one_pos).upperStieltjesSum f g = sSup (f '' Icc a b) * (g b - g a) := by
  rw [upperStieltjesSum_def]
  let term (u v : ℝ) : ℝ := sSup (f '' Icc u v) * (g v - g u)
  change (∑ k : Fin 1,
      term ((uniform hab 1 Nat.one_pos).pts ⟨k.val, by change k.val < 1 + 1; omega⟩)
        ((uniform hab 1 Nat.one_pos).pts ⟨k.val + 1, by change k.val + 1 < 1 + 1; omega⟩)) =
    term a b
  rw [Fin.sum_univ_one]
  exact congrArg₂ term (uniform hab 1 Nat.one_pos).pts_zero
    (uniform hab 1 Nat.one_pos).pts_last

/-- Cell oscillation bound: if every cell of `P` has length at most `δ` and `|f u - f v| ≤ η`
whenever `u, v ∈ Set.Icc a b` satisfy `|u - v| ≤ δ`, then `sSup - sInf ≤ η` on each cell of `P`. -/
theorem csSup_sub_csInf_cell_le (P : IntervalSubdivision a b) {f : ℝ → ℝ} {δ η : ℝ}
    (hmesh : ∀ k : Fin P.n, P.pts k.succ - P.pts k.castSucc ≤ δ)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ δ → |f u - f v| ≤ η) (k : Fin P.n) :
    sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) -
      sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) ≤ η := by
  refine sub_le_iff_le_add.mpr (csSup_le (P.cellImage_nonempty f k) ?_)
  rintro _ ⟨u, hu, rfl⟩
  refine sub_le_iff_le_add'.mp (le_csInf (P.cellImage_nonempty f k) ?_)
  rintro _ ⟨v, hv, rfl⟩
  have huv : |u - v| ≤ δ := by
    rw [abs_le]
    exact ⟨by linarith [hu.1, hv.2, hmesh k], by linarith [hu.2, hv.1, hmesh k]⟩
  have hfu := abs_le.mp (hosc u (P.cell_subset_Icc k hu) v (P.cell_subset_Icc k hv) huv)
  linarith

end AppendAndCells

end IntervalSubdivision

/-! ### Riemann–Darboux equivalence -/

namespace MeasureTheory

section DarbouxEquivalence
variable {f g : ℝ → ℝ} {a b : ℝ}

/-- If the Darboux–Stieltjes gap `U(P, f, g) - L(P, f, g)` can be made arbitrarily small, then the
lower and upper Darboux–Stieltjes integrals coincide. -/
theorem lowerRiemannStieltjesIntegral_eq_upper_of_darboux
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b))
    (hdarb : ∀ ε > 0, ∃ P : IntervalSubdivision a b,
      P.upperStieltjesSum f g - P.lowerStieltjesSum f g < ε) :
    lowerRiemannStieltjesIntegral f g a b = upperRiemannStieltjesIntegral f g a b := by
  refine le_antisymm (lowerRiemannStieltjesIntegral_le_upperRiemannStieltjesIntegral f g a b) ?_
  by_contra! hlt
  obtain ⟨P, hP⟩ := hdarb (upperRiemannStieltjesIntegral f g a b -
    lowerRiemannStieltjesIntegral f g a b) (sub_pos.mpr hlt)
  have hlo := le_lowerRiemannStieltjesIntegral hf hg P
  have hhi := upperRiemannStieltjesIntegral_le hf hg P
  linarith

/-- Rudin's Darboux–Stieltjes criterion implies refinement-directed `HasRiemannStieltjesIntegral`
with value `lowerRiemannStieltjesIntegral f g a b`. -/
theorem hasRiemannStieltjesIntegral_of_darboux (hab : a ≤ b) (hf : IsBoundedOnIcc f a b)
    (hg : MonotoneOn g (Icc a b))
    (hdarb : ∀ ε > 0, ∃ P : IntervalSubdivision a b,
      P.upperStieltjesSum f g - P.lowerStieltjesSum f g < ε) :
    HasRiemannStieltjesIntegral f g a b (lowerRiemannStieltjesIntegral f g a b) := by
  have heq := lowerRiemannStieltjesIntegral_eq_upper_of_darboux hf hg hdarb
  rw [hasRiemannStieltjesIntegral_iff]
  refine ⟨hab, hf, fun ε hε ↦ ?_⟩
  obtain ⟨P, hP⟩ := hdarb ε hε
  refine ⟨P, fun Q hQP ξ hξ ↦ ?_⟩
  have h1 := hQP.lowerStieltjesSum_le hf.bddBelow hg
  have h2 := Q.lowerStieltjesSum_le_taggedStieltjesSum hξ hf.bddBelow hg
  have h3 := Q.taggedStieltjesSum_le_upperStieltjesSum hξ hf.bddAbove hg
  have h4 := hQP.upperStieltjesSum_le hf.bddAbove hg
  have h5 := le_lowerRiemannStieltjesIntegral hf hg P
  have h6 : lowerRiemannStieltjesIntegral f g a b ≤ P.upperStieltjesSum f g :=
    heq.trans_le (upperRiemannStieltjesIntegral_le hf hg P)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- If `f` is Riemann–Stieltjes integrable with respect to a monotone nondecreasing `g` on `[a, b]`,
then for every `ε > 0` there exists a subdivision `P` with `U(P, f, g) - L(P, f, g) < ε`. -/
theorem RiemannStieltjesIntegrableOn.exists_subdivision_upper_sub_lower_lt
    (h : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IntervalSubdivision a b, P.upperStieltjesSum f g - P.lowerStieltjesSum f g < ε := by
  obtain ⟨I, hI⟩ := (riemannStieltjesIntegrableOn_iff f g a b).mp h
  obtain ⟨hab, hf, hconv⟩ := (hasRiemannStieltjesIntegral_iff f g a b I).mp hI
  obtain ⟨P, hP⟩ := hconv (ε / 4) (by linarith)
  have hg_ab : 0 ≤ g b - g a :=
    sub_nonneg.mpr (hg ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have hdenom : 0 < 4 * (1 + (g b - g a)) := by linarith
  let η : ℝ := ε / (4 * (1 + (g b - g a)))
  have hη : 0 < η := div_pos hε hdenom
  have hη_mul : η * (g b - g a) < ε / 4 := by
    have hlt : η * (g b - g a) < η * (1 + (g b - g a)) :=
      mul_lt_mul_of_pos_left (by linarith) hη
    have heq : η * (1 + (g b - g a)) = ε / 4 := by
      dsimp only [η]
      field_simp
    linarith
  have hsup : ∀ k : Fin P.n, ∃ x ∈ Icc (P.pts k.castSucc) (P.pts k.succ),
      sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) - η < f x := fun k ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (P.cellImage_nonempty f k) (sub_lt_self _ hη)
    exact ⟨x, hx, hlt⟩
  have hinf : ∀ k : Fin P.n, ∃ x ∈ Icc (P.pts k.castSucc) (P.pts k.succ),
      f x < sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) + η := fun k ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (P.cellImage_nonempty f k) (lt_add_of_pos_right _ hη)
    exact ⟨x, hx, hlt⟩
  choose ξ hξ_mem hξ_gt using hsup
  choose ζ hζ_mem hζ_lt using hinf
  have hSξ := abs_lt.mp (hP P P.isRefinement_refl ξ ((P.isTag_iff ξ).mpr hξ_mem))
  have hSζ := abs_lt.mp (hP P P.isRefinement_refl ζ ((P.isTag_iff ζ).mpr hζ_mem))
  have hU_diff : P.upperStieltjesSum f g - P.taggedStieltjesSum ξ f g ≤ η * (g b - g a) := by
    rw [P.upperStieltjesSum_def, P.taggedStieltjesSum_def, ← Finset.sum_sub_distrib,
      ← P.sum_pts_succ_sub_castSucc g, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sub_mul]
    have hinc : 0 ≤ g (P.pts k.succ) - g (P.pts k.castSucc) :=
      sub_nonneg.mpr
        (hg (P.pts_mem_Icc k.castSucc) (P.pts_mem_Icc k.succ) (P.pts_castSucc_le_succ k))
    exact mul_le_mul_of_nonneg_right (by linarith [hξ_gt k]) hinc
  have hL_diff : P.taggedStieltjesSum ζ f g - P.lowerStieltjesSum f g ≤ η * (g b - g a) := by
    rw [P.taggedStieltjesSum_def, P.lowerStieltjesSum_def, ← Finset.sum_sub_distrib,
      ← P.sum_pts_succ_sub_castSucc g, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sub_mul]
    have hinc : 0 ≤ g (P.pts k.succ) - g (P.pts k.castSucc) :=
      sub_nonneg.mpr
        (hg (P.pts_mem_Icc k.castSucc) (P.pts_mem_Icc k.succ) (P.pts_castSucc_le_succ k))
    exact mul_le_mul_of_nonneg_right (by linarith [hζ_lt k]) hinc
  exact ⟨P, by linarith⟩

/-- Equivalence of refinement-directed Riemann–Stieltjes integrability and Rudin's Darboux–Stieltjes
criterion when `a ≤ b`, `f` is bounded on `[a, b]`, and `g` is monotone nondecreasing on
`[a, b]`. -/
theorem riemannStieltjesIntegrableOn_iff_darboux (hab : a ≤ b) (hf : IsBoundedOnIcc f a b)
    (hg : MonotoneOn g (Icc a b)) :
    RiemannStieltjesIntegrableOn f g a b ↔
      ∀ ε > 0, ∃ P : IntervalSubdivision a b,
        P.upperStieltjesSum f g - P.lowerStieltjesSum f g < ε :=
  ⟨fun h _ hε ↦ h.exists_subdivision_upper_sub_lower_lt hg hε,
    fun hdarb ↦
      (hasRiemannStieltjesIntegral_of_darboux hab hf hg hdarb).riemannStieltjesIntegrableOn⟩

/-- Equivalence of refinement-directed Riemann–Stieltjes integrability and equality of the lower
and upper Darboux–Stieltjes integrals when `a ≤ b`, `f` is bounded on `[a, b]`, and `g` is monotone
nondecreasing on `[a, b]`. -/
theorem riemannStieltjesIntegrableOn_iff_lower_eq_upper (hab : a ≤ b) (hf : IsBoundedOnIcc f a b)
    (hg : MonotoneOn g (Icc a b)) :
    RiemannStieltjesIntegrableOn f g a b ↔
      lowerRiemannStieltjesIntegral f g a b = upperRiemannStieltjesIntegral f g a b := by
  rw [riemannStieltjesIntegrableOn_iff_darboux hab hf hg]
  refine ⟨lowerRiemannStieltjesIntegral_eq_upper_of_darboux hf hg, fun heq ε hε ↦ ?_⟩
  have hne_lo : (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g).Nonempty :=
    ⟨_, IntervalSubdivision.uniform hab 1 Nat.one_pos, rfl⟩
  have hne_hi : (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g).Nonempty :=
    ⟨_, IntervalSubdivision.uniform hab 1 Nat.one_pos, rfl⟩
  have hlt_lo : sSup (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g) - ε / 2 <
      sSup (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g) :=
    sub_lt_self _ (half_pos hε)
  have hlt_hi : sInf (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g) <
      sInf (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g) + ε / 2 :=
    lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_lt_csSup hne_lo hlt_lo
  obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_csInf_lt hne_hi hlt_hi
  rw [← lowerRiemannStieltjesIntegral_eq_sSup hab hf hg] at hP₁
  rw [← upperRiemannStieltjesIntegral_eq_sInf hab hf hg, ← heq] at hP₂
  refine ⟨P₁.refine P₂, ?_⟩
  have href₁ := (IntervalSubdivision.isRefinement_refine_left P₁ P₂).lowerStieltjesSum_le
    hf.bddBelow hg
  have href₂ := (IntervalSubdivision.isRefinement_refine_right P₁ P₂).upperStieltjesSum_le
    hf.bddAbove hg
  linarith

/-- When `f` is Riemann–Stieltjes integrable with respect to a monotone nondecreasing `g` on
`[a, b]`, `riemannStieltjesIntegral f g a b` equals `lowerRiemannStieltjesIntegral f g a b`. -/
theorem RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_eq_lower
    (h : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b)) :
    riemannStieltjesIntegral f g a b = lowerRiemannStieltjesIntegral f g a b :=
  (hasRiemannStieltjesIntegral_of_darboux h.le h.isBoundedOnIcc hg
    fun _ hε ↦ h.exists_subdivision_upper_sub_lower_lt hg hε).riemannStieltjesIntegral_eq

/-- When `f` is Riemann–Stieltjes integrable with respect to a monotone nondecreasing `g` on
`[a, b]`, `riemannStieltjesIntegral f g a b` equals `upperRiemannStieltjesIntegral f g a b`. -/
theorem RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_eq_upper
    (h : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b)) :
    riemannStieltjesIntegral f g a b = upperRiemannStieltjesIntegral f g a b :=
  (h.riemannStieltjesIntegral_eq_lower hg).trans
    ((riemannStieltjesIntegrableOn_iff_lower_eq_upper h.le h.isBoundedOnIcc hg).mp h)

/-- Every lower Darboux–Stieltjes sum bounds `riemannStieltjesIntegral f g a b` from below when `f`
is integrable and `g` is monotone nondecreasing on `[a, b]`. -/
theorem RiemannStieltjesIntegrableOn.lowerStieltjesSum_le_riemannStieltjesIntegral
    (h : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b))
    (P : IntervalSubdivision a b) :
    P.lowerStieltjesSum f g ≤ riemannStieltjesIntegral f g a b := by
  rw [h.riemannStieltjesIntegral_eq_lower hg]
  exact le_lowerRiemannStieltjesIntegral h.isBoundedOnIcc hg P

/-- Every upper Darboux–Stieltjes sum bounds `riemannStieltjesIntegral f g a b` from above when `f`
is integrable and `g` is monotone nondecreasing on `[a, b]`. -/
theorem RiemannStieltjesIntegrableOn.riemannStieltjesIntegral_le_upperStieltjesSum
    (h : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b))
    (P : IntervalSubdivision a b) :
    riemannStieltjesIntegral f g a b ≤ P.upperStieltjesSum f g := by
  rw [h.riemannStieltjesIntegral_eq_upper hg]
  exact upperRiemannStieltjesIntegral_le h.isBoundedOnIcc hg P

end DarbouxEquivalence

/-! ### Order monotonicity, supremum bound, and Chasles interval additivity -/

section MonotonicityAndChasles

/-- Nonnegativity of `riemannStieltjesIntegral` for a nonnegative integrand against a monotone
nondecreasing integrator on `[a, b]`. -/
theorem riemannStieltjesIntegral_nonneg {f g : ℝ → ℝ} {a b : ℝ} (hg : MonotoneOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ riemannStieltjesIntegral f g a b := by
  by_cases hint : RiemannStieltjesIntegrableOn f g a b
  · let P := IntervalSubdivision.uniform hint.le 1 Nat.one_pos
    refine (le_trans ?_ (hint.lowerStieltjesSum_le_riemannStieltjesIntegral hg P))
    rw [IntervalSubdivision.lowerStieltjesSum_uniform_one]
    have hinf : 0 ≤ sInf (f '' Icc a b) := by
      refine le_csInf ((nonempty_Icc.mpr hint.le).image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf x hx
    have hg_ab : 0 ≤ g b - g a := sub_nonneg.mpr (hg ⟨le_rfl, hint.le⟩ ⟨hint.le, le_rfl⟩ hint.le)
    exact mul_nonneg hinf hg_ab
  · rw [riemannStieltjesIntegral_of_not_integrable hint]

/-- Order monotonicity of `riemannStieltjesIntegral` in the integrand for a monotone nondecreasing
integrator on `[a, b]`. -/
theorem riemannStieltjesIntegral_mono {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f₁ g a b) (h₂ : RiemannStieltjesIntegrableOn f₂ g a b)
    (hg : MonotoneOn g (Icc a b)) (h : ∀ x ∈ Icc a b, f₁ x ≤ f₂ x) :
    riemannStieltjesIntegral f₁ g a b ≤ riemannStieltjesIntegral f₂ g a b := by
  refine sub_nonneg.mp ?_
  rw [← riemannStieltjesIntegral_sub h₂ h₁]
  exact riemannStieltjesIntegral_nonneg hg fun x hx ↦ sub_nonneg.mpr (h x hx)

/-- Uniform-norm bound `|∫_a^b f dg| ≤ M * (g b - g a)` when `|f x| ≤ M` on `[a, b]` and `g` is
monotone nondecreasing on `[a, b]`. -/
theorem abs_riemannStieltjesIntegral_le {f g : ℝ → ℝ} {a b M : ℝ}
    (hf : RiemannStieltjesIntegrableOn f g a b) (hg : MonotoneOn g (Icc a b))
    (hM : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |riemannStieltjesIntegral f g a b| ≤ M * (g b - g a) := by
  have hab := hf.le
  have hlo : -(M * (g b - g a)) ≤ riemannStieltjesIntegral f g a b := by
    have hc := riemannStieltjesIntegral_const_left hab (-M) g
    rw [neg_mul] at hc
    rw [← hc]
    exact riemannStieltjesIntegral_mono (riemannStieltjesIntegrableOn_const_left hab (-M) g) hf hg
      fun x hx ↦ (abs_le.mp (hM x hx)).1
  have hhi : riemannStieltjesIntegral f g a b ≤ M * (g b - g a) := by
    rw [← riemannStieltjesIntegral_const_left hab M g]
    exact riemannStieltjesIntegral_mono hf (riemannStieltjesIntegrableOn_const_left hab M g) hg
      fun x hx ↦ (abs_le.mp (hM x hx)).2
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma isBoundedOnIcc_of_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : IsBoundedOnIcc f a c) (h₂ : IsBoundedOnIcc f c b) :
    IsBoundedOnIcc f a b := by
  rw [isBoundedOnIcc_iff, ← Icc_union_Icc_eq_Icc hac hcb, image_union]
  exact ⟨h₁.bddBelow.union h₂.bddBelow, h₁.bddAbove.union h₂.bddAbove⟩

/-- Clamping nodes of `P` to `[a, c]` and `[c, b]` and concatenating refines `P`. -/
private lemma exists_split_append_isRefinement {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (P : IntervalSubdivision a b) :
    ∃ (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b),
      (P₁.append P₂).IsRefinement P := by
  let P₁ : IntervalSubdivision a c :=
    { n := P.n
      hn := P.hn
      pts := fun i ↦ min (P.pts i) c
      monotone := fun i j hij ↦ min_le_min_right c (P.monotone hij)
      pts_zero := by rw [P.pts_zero, min_eq_left hac]
      pts_last := by rw [P.pts_last, min_eq_right hcb] }
  let P₂ : IntervalSubdivision c b :=
    { n := P.n
      hn := P.hn
      pts := fun i ↦ max (P.pts i) c
      monotone := fun i j hij ↦ max_le_max_right c (P.monotone hij)
      pts_zero := by rw [P.pts_zero, max_eq_right hac]
      pts_last := by rw [P.pts_last, max_eq_left hcb] }
  refine ⟨P₁, P₂, (P₁.append P₂).isRefinement_iff P |>.mpr fun i ↦ ?_⟩
  rcases le_total (P.pts i) c with hic | hci
  · refine ⟨⟨i.val, by change i.val < P.n + P.n + 1; have := i.isLt; omega⟩, ?_⟩
    rw [IntervalSubdivision.append_pts_left P₁ P₂ i]
    exact min_eq_left hic
  · refine ⟨⟨P₁.n + i.val, by change P.n + i.val < P.n + P.n + 1; have := i.isLt; omega⟩, ?_⟩
    rw [IntervalSubdivision.append_pts_right P₁ P₂ i]
    exact max_eq_left hci

/-- Chasles interval-splitting equivalence for `RiemannStieltjesIntegrableOn` against a monotone
nondecreasing integrator on `[a, b]` (`a ≤ c ≤ b`). -/
theorem riemannStieltjesIntegrableOn_iff_split {f g : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hg : MonotoneOn g (Icc a b)) :
    RiemannStieltjesIntegrableOn f g a b ↔
      RiemannStieltjesIntegrableOn f g a c ∧ RiemannStieltjesIntegrableOn f g c b := by
  have hab : a ≤ b := hac.trans hcb
  have hg₁ : MonotoneOn g (Icc a c) := hg.mono (Icc_subset_Icc_right hcb)
  have hg₂ : MonotoneOn g (Icc c b) := hg.mono (Icc_subset_Icc_left hac)
  constructor
  · intro h
    have hf := h.isBoundedOnIcc
    have hf₁ : IsBoundedOnIcc f a c := hf.mono le_rfl hcb
    have hf₂ : IsBoundedOnIcc f c b := hf.mono hac le_rfl
    rw [riemannStieltjesIntegrableOn_iff_darboux hac hf₁ hg₁,
      riemannStieltjesIntegrableOn_iff_darboux hcb hf₂ hg₂]
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨P, hP⟩ := h.exists_subdivision_upper_sub_lower_lt hg hε
      obtain ⟨P₁, P₂, href⟩ := exists_split_append_isRefinement hac hcb P
      have hU := href.upperStieltjesSum_le hf.bddAbove hg
      have hL := href.lowerStieltjesSum_le hf.bddBelow hg
      rw [P₁.upperStieltjesSum_append P₂] at hU
      rw [P₁.lowerStieltjesSum_append P₂] at hL
      have hnonneg₂ : 0 ≤ P₂.upperStieltjesSum f g - P₂.lowerStieltjesSum f g :=
        sub_nonneg.mpr (P₂.lowerStieltjesSum_le_upperStieltjesSum hf₂.bddBelow hf₂.bddAbove hg₂)
      exact ⟨P₁, by linarith⟩
    · obtain ⟨P, hP⟩ := h.exists_subdivision_upper_sub_lower_lt hg hε
      obtain ⟨P₁, P₂, href⟩ := exists_split_append_isRefinement hac hcb P
      have hU := href.upperStieltjesSum_le hf.bddAbove hg
      have hL := href.lowerStieltjesSum_le hf.bddBelow hg
      rw [P₁.upperStieltjesSum_append P₂] at hU
      rw [P₁.lowerStieltjesSum_append P₂] at hL
      have hnonneg₁ : 0 ≤ P₁.upperStieltjesSum f g - P₁.lowerStieltjesSum f g :=
        sub_nonneg.mpr (P₁.lowerStieltjesSum_le_upperStieltjesSum hf₁.bddBelow hf₁.bddAbove hg₁)
      exact ⟨P₂, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    have hf : IsBoundedOnIcc f a b :=
      isBoundedOnIcc_of_split hac hcb h₁.isBoundedOnIcc h₂.isBoundedOnIcc
    rw [riemannStieltjesIntegrableOn_iff_darboux hab hf hg]
    intro ε hε
    obtain ⟨P₁, hP₁⟩ := h₁.exists_subdivision_upper_sub_lower_lt hg₁ (half_pos hε)
    obtain ⟨P₂, hP₂⟩ := h₂.exists_subdivision_upper_sub_lower_lt hg₂ (half_pos hε)
    refine ⟨P₁.append P₂, ?_⟩
    rw [P₁.upperStieltjesSum_append P₂, P₁.lowerStieltjesSum_append P₂]
    linarith

/-- Chasles interval additivity `∫_a^b f dg = ∫_a^c f dg + ∫_c^b f dg` for a monotone nondecreasing
integrator `g` on `[a, b]`. -/
theorem riemannStieltjesIntegral_add_adjacent {f g : ℝ → ℝ} {a c b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f g a c) (h₂ : RiemannStieltjesIntegrableOn f g c b)
    (hg : MonotoneOn g (Icc a b)) :
    riemannStieltjesIntegral f g a b =
      riemannStieltjesIntegral f g a c + riemannStieltjesIntegral f g c b := by
  have hac := h₁.le
  have hcb := h₂.le
  have hg₁ : MonotoneOn g (Icc a c) := hg.mono (Icc_subset_Icc_right hcb)
  have hg₂ : MonotoneOn g (Icc c b) := hg.mono (Icc_subset_Icc_left hac)
  have hab_int : RiemannStieltjesIntegrableOn f g a b :=
    (riemannStieltjesIntegrableOn_iff_split hac hcb hg).mpr ⟨h₁, h₂⟩
  by_contra hne
  let ε := |riemannStieltjesIntegral f g a b -
    (riemannStieltjesIntegral f g a c + riemannStieltjesIntegral f g c b)|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨P₁, hP₁⟩ := h₁.exists_subdivision_upper_sub_lower_lt hg₁ (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := h₂.exists_subdivision_upper_sub_lower_lt hg₂ (half_pos hε)
  have hL₁ := h₁.lowerStieltjesSum_le_riemannStieltjesIntegral hg₁ P₁
  have hU₁ := h₁.riemannStieltjesIntegral_le_upperStieltjesSum hg₁ P₁
  have hL₂ := h₂.lowerStieltjesSum_le_riemannStieltjesIntegral hg₂ P₂
  have hU₂ := h₂.riemannStieltjesIntegral_le_upperStieltjesSum hg₂ P₂
  have hLab := hab_int.lowerStieltjesSum_le_riemannStieltjesIntegral hg (P₁.append P₂)
  have hUab := hab_int.riemannStieltjesIntegral_le_upperStieltjesSum hg (P₁.append P₂)
  rw [P₁.lowerStieltjesSum_append P₂] at hLab
  rw [P₁.upperStieltjesSum_append P₂] at hUab
  have habs : ε ≤ (P₁.upperStieltjesSum f g - P₁.lowerStieltjesSum f g) +
      (P₂.upperStieltjesSum f g - P₂.lowerStieltjesSum f g) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

end MonotonicityAndChasles

end MeasureTheory

/-! ### Integrability of continuous functions -/

section ContinuousIntegrands
open MeasureTheory

/-- Every function continuous on `Set.Icc a b` (`a ≤ b`) is Riemann–Stieltjes integrable with
respect to any monotone nondecreasing function `g` on `Set.Icc a b`. -/
theorem ContinuousOn.riemannStieltjesIntegrableOn_of_monotoneOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : MonotoneOn g (Icc a b)) :
    RiemannStieltjesIntegrableOn f g a b := by
  have hf_bdd := hf.isBoundedOnIcc
  rw [riemannStieltjesIntegrableOn_iff_darboux hab hf_bdd hg]
  intro ε hε
  have hg_ab : 0 ≤ g b - g a := sub_nonneg.mpr (hg ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  let η : ℝ := ε / (2 * (1 + (g b - g a)))
  have hη : 0 < η := div_pos hε (by linarith)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (δ / 2))
  let P := IntervalSubdivision.uniform hab (N + 1) (Nat.succ_pos N)
  have hmesh_lt : P.mesh < δ / 2 := by
    rw [IntervalSubdivision.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
    have h1 : b - a < (N : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hN
    have h2 : (N : ℝ) * (δ / 2) ≤ (δ / 2) * ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith [half_pos hδ]
    exact h1.trans_le h2
  have hcell_osc : ∀ k : Fin P.n,
      sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) -
        sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) ≤ η :=
    P.csSup_sub_csInf_cell_le (fun k ↦ (P.sub_le_mesh k).trans hmesh_lt.le) fun u hu v hv huv ↦ by
      have hd : dist u v < δ := by rw [Real.dist_eq]; linarith
      exact (Real.dist_eq (f u) (f v) ▸ hosc u hu v hv hd).le
  refine ⟨P, ?_⟩
  have hdiff : P.upperStieltjesSum f g - P.lowerStieltjesSum f g ≤ η * (g b - g a) := by
    rw [P.upperStieltjesSum_def, P.lowerStieltjesSum_def, ← Finset.sum_sub_distrib,
      ← P.sum_pts_succ_sub_castSucc g, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sub_mul]
    have hinc : 0 ≤ g (P.pts k.succ) - g (P.pts k.castSucc) :=
      sub_nonneg.mpr
        (hg (P.pts_mem_Icc k.castSucc) (P.pts_mem_Icc k.succ) (P.pts_castSucc_le_succ k))
    exact mul_le_mul_of_nonneg_right (hcell_osc k) hinc
  have hη_lt : η * (g b - g a) < ε := by
    have h1 : η * (g b - g a) < η * (1 + (g b - g a)) :=
      mul_lt_mul_of_pos_left (by linarith) hη
    have h2 : η * (1 + (g b - g a)) = ε / 2 := by dsimp only [η]; field_simp
    linarith
  linarith

/-- Global convenience corollary: if `f` is continuous on `ℝ` and `g` is monotone on `ℝ`, then `f`
is Riemann–Stieltjes integrable with respect to `g` on `[a, b]` (`a ≤ b`). -/
theorem Continuous.riemannStieltjesIntegrableOn_of_monotone {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hg : Monotone g) :
    RiemannStieltjesIntegrableOn f g a b :=
  hf.continuousOn.riemannStieltjesIntegrableOn_of_monotoneOn hab (hg.monotoneOn _)

end ContinuousIntegrands

namespace MeasureTheory

/-! ### Exact evaluations of interval indicators at continuity points -/

section IntervalIndicators

private lemma csInf_indicator_one_eq_one {s : Set ℝ} {p q : ℝ} (hpq : p ≤ q) (hsub : Icc p q ⊆ s) :
    sInf ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 1 := by
  have himg : (s.indicator (1 : ℝ → ℝ)) '' Icc p q = {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [indicator_of_mem (hsub ht)]
    · rintro rfl; exact ⟨p, ⟨le_rfl, hpq⟩, by simp [indicator_of_mem (hsub ⟨le_rfl, hpq⟩)]⟩
  rw [himg, csInf_singleton]

private lemma csSup_indicator_one_eq_one_of_subset {s : Set ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hsub : Icc p q ⊆ s) :
    sSup ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 1 := by
  have himg : (s.indicator (1 : ℝ → ℝ)) '' Icc p q = {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [indicator_of_mem (hsub ht)]
    · rintro rfl; exact ⟨p, ⟨le_rfl, hpq⟩, by simp [indicator_of_mem (hsub ⟨le_rfl, hpq⟩)]⟩
  rw [himg, csSup_singleton]

private lemma csInf_indicator_one_eq_zero_of_disjoint {s : Set ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hdisj : ∀ t ∈ Icc p q, t ∉ s) :
    sInf ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 0 := by
  have himg : (s.indicator (1 : ℝ → ℝ)) '' Icc p q = {0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [indicator_of_notMem (hdisj t ht)]
    · rintro rfl
      exact ⟨p, ⟨le_rfl, hpq⟩, by simp [indicator_of_notMem (hdisj p ⟨le_rfl, hpq⟩)]⟩
  rw [himg, csInf_singleton]

private lemma csSup_indicator_one_eq_zero_of_disjoint {s : Set ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hdisj : ∀ t ∈ Icc p q, t ∉ s) :
    sSup ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 0 := by
  have himg : (s.indicator (1 : ℝ → ℝ)) '' Icc p q = {0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [indicator_of_notMem (hdisj t ht)]
    · rintro rfl
      exact ⟨p, ⟨le_rfl, hpq⟩, by simp [indicator_of_notMem (hdisj p ⟨le_rfl, hpq⟩)]⟩
  rw [himg, csSup_singleton]

private lemma csInf_indicator_one_eq_zero_of_exists_notMem {s : Set ℝ} {p q : ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc p q) (hnot : t₀ ∉ s) :
    sInf ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 0 := by
  have hbdd := (isBoundedOnIcc_indicator_const s 1 p q).bddBelow
  refine le_antisymm ?_ ?_
  · exact (csInf_le hbdd ⟨t₀, ht₀, rfl⟩).trans_eq (indicator_of_notMem hnot _)
  · refine le_csInf ⟨_, t₀, ht₀, rfl⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    by_cases hts : t ∈ s <;> simp [hts]

private lemma csSup_indicator_one_eq_one_of_exists_mem {s : Set ℝ} {p q : ℝ}
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc p q) (hmem : t₁ ∈ s) :
    sSup ((s.indicator (1 : ℝ → ℝ)) '' Icc p q) = 1 := by
  have hbdd := (isBoundedOnIcc_indicator_const s 1 p q).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, t₁, ht₁, rfl⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    by_cases hts : t ∈ s <;> simp [hts]
  · exact (indicator_of_mem hmem (1 : ℝ → ℝ)).symm.trans_le (le_csSup hbdd ⟨t₁, ht₁, rfl⟩)

/-- For `x ∈ Set.Icc a b` (`a ≤ b`) at which a monotone nondecreasing `g` is continuous within
`[a, b]`, `(Set.Ico a x).indicator 1` has Riemann–Stieltjes integral `g x - g a` on `[a, b]`. -/
theorem hasRiemannStieltjesIntegral_indicator_Ico_left {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hg : MonotoneOn g (Icc a b))
    (hcont : ContinuousWithinAt g (Icc a b) x) :
    HasRiemannStieltjesIntegral ((Ico a x).indicator 1) g a b (g x - g a) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · have hzero : (Ico a a).indicator (1 : ℝ → ℝ) = fun _ ↦ 0 := by simp
    rw [hzero, sub_self]
    simpa using hasRiemannStieltjesIntegral_const_left hab 0 g
  · let f : ℝ → ℝ := (Ico a x).indicator 1
    have hf_bdd : IsBoundedOnIcc f a b := isBoundedOnIcc_indicator_const (Ico a x) 1 a b
    have hcell : ∀ ε > 0, ∃ P : IntervalSubdivision a b,
        P.lowerStieltjesSum f g ≤ g x - g a ∧ g x - g a ≤ P.upperStieltjesSum f g ∧
          P.upperStieltjesSum f g - P.lowerStieltjesSum f g < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
      let δ' : ℝ := min (δ / 2) ((x - a) / 2)
      have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hax))
      let u : ℝ := x - δ'
      let v : ℝ := min b (x + δ')
      have hau : a ≤ u := by
        have hle : δ' ≤ (x - a) / 2 := min_le_right _ _
        linarith
      have hux : u < x := sub_lt_self x hδ'
      have hxv : x ≤ v := le_min hx.2 (le_add_of_nonneg_right hδ'.le)
      have hvb : v ≤ b := min_le_left _ _
      have huv : u ≤ v := hux.le.trans hxv
      have hu_mem : u ∈ Icc a b := ⟨hau, hux.le.trans hx.2⟩
      have hv_mem : v ∈ Icc a b := ⟨hx.1.trans hxv, hvb⟩
      have hu_dist : dist u x < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hux)]
        have hle : δ' ≤ δ / 2 := min_le_left _ _
        linarith
      have hv_dist : dist v x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxv)]
        have hv_hi : v ≤ x + δ' := min_le_right _ _
        have hle : δ' ≤ δ / 2 := min_le_left _ _
        linarith
      have hu_d := hδ_cont hu_mem hu_dist
      rw [Real.dist_eq] at hu_d
      have hgu := abs_lt.mp hu_d
      have hv_d := hδ_cont hv_mem hv_dist
      rw [Real.dist_eq] at hv_d
      have hgv := abs_lt.mp hv_d
      let P₁ := IntervalSubdivision.uniform hau 1 Nat.one_pos
      let P₂ := IntervalSubdivision.uniform huv 1 Nat.one_pos
      let P₃ := IntervalSubdivision.uniform hvb 1 Nat.one_pos
      let P := P₁.append (P₂.append P₃)
      have hL : P.lowerStieltjesSum f g = g u - g a := by
        dsimp only [f]
        rw [P₁.lowerStieltjesSum_append, P₂.lowerStieltjesSum_append,
          IntervalSubdivision.lowerStieltjesSum_uniform_one,
          IntervalSubdivision.lowerStieltjesSum_uniform_one,
          IntervalSubdivision.lowerStieltjesSum_uniform_one,
          csInf_indicator_one_eq_one (s := Ico a x) hau (fun t ht ↦ ⟨ht.1, ht.2.trans_lt hux⟩),
          csInf_indicator_one_eq_zero_of_exists_notMem (s := Ico a x) ⟨huv, le_rfl⟩
            (fun hvx ↦ hvx.2.not_ge hxv),
          csInf_indicator_one_eq_zero_of_disjoint (s := Ico a x) hvb
            (fun t ht htx ↦ htx.2.not_ge (hxv.trans ht.1))]
        ring
      have hU : P.upperStieltjesSum f g = g v - g a := by
        dsimp only [f]
        rw [P₁.upperStieltjesSum_append, P₂.upperStieltjesSum_append,
          IntervalSubdivision.upperStieltjesSum_uniform_one,
          IntervalSubdivision.upperStieltjesSum_uniform_one,
          IntervalSubdivision.upperStieltjesSum_uniform_one,
          csSup_indicator_one_eq_one_of_subset (s := Ico a x) hau
            (fun t ht ↦ ⟨ht.1, ht.2.trans_lt hux⟩),
          csSup_indicator_one_eq_one_of_exists_mem (s := Ico a x) ⟨le_rfl, huv⟩ ⟨hau, hux⟩,
          csSup_indicator_one_eq_zero_of_disjoint (s := Ico a x) hvb
            (fun t ht htx ↦ htx.2.not_ge (hxv.trans ht.1))]
        ring
      refine ⟨P, ?_, ?_, ?_⟩
      · rw [hL]; linarith [hg hu_mem hx hux.le]
      · rw [hU]; linarith [hg hx hv_mem hxv]
      · rw [hU, hL]; linarith
    have hint : RiemannStieltjesIntegrableOn f g a b :=
      (riemannStieltjesIntegrableOn_iff_darboux hab hf_bdd hg).mpr fun ε hε ↦
        let ⟨P, _, _, hP⟩ := hcell ε hε; ⟨P, hP⟩
    have hval : riemannStieltjesIntegral f g a b = g x - g a := by
      by_contra hne
      let ε := |riemannStieltjesIntegral f g a b - (g x - g a)|
      obtain ⟨P, hgx_lo, hgx_hi, hgap⟩ := hcell ε (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hI_lo := hint.lowerStieltjesSum_le_riemannStieltjesIntegral hg P
      have hI_hi := hint.riemannStieltjesIntegral_le_upperStieltjesSum hg P
      have habs : ε ≤ P.upperStieltjesSum f g - P.lowerStieltjesSum f g :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    exact hval ▸ hint.hasRiemannStieltjesIntegral

/-- Riemann–Stieltjes integrability of `(Set.Ico a x).indicator 1` on `[a, b]` when `g` is monotone
nondecreasing on `[a, b]` and continuous within `[a, b]` at `x ∈ Set.Icc a b`. -/
theorem riemannStieltjesIntegrableOn_indicator_Ico_left {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hg : MonotoneOn g (Icc a b))
    (hcont : ContinuousWithinAt g (Icc a b) x) :
    RiemannStieltjesIntegrableOn ((Ico a x).indicator 1) g a b :=
  (hasRiemannStieltjesIntegral_indicator_Ico_left hab hx hg hcont).riemannStieltjesIntegrableOn

/-- Exact Riemann–Stieltjes integral `∫_a^b 1_{[a, x)} dg = g x - g a` at a relative continuity
point `x ∈ Set.Icc a b` of a monotone nondecreasing `g`. -/
theorem riemannStieltjesIntegral_indicator_Ico_left {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hg : MonotoneOn g (Icc a b))
    (hcont : ContinuousWithinAt g (Icc a b) x) :
    riemannStieltjesIntegral ((Ico a x).indicator 1) g a b = g x - g a :=
  (hasRiemannStieltjesIntegral_indicator_Ico_left hab hx hg hcont).riemannStieltjesIntegral_eq

/-- For `a ≤ c ≤ d ≤ b` with `g` monotone nondecreasing on `[a, b]` and continuous within `[a, b]`
at both `c` and `d`, `(Set.Ico c d).indicator 1` has Riemann–Stieltjes integral `g d - g c`. -/
theorem hasRiemannStieltjesIntegral_indicator_Ico {g : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hd : ContinuousWithinAt g (Icc a b) d) :
    HasRiemannStieltjesIntegral ((Ico c d).indicator 1) g a b (g d - g c) := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hdI := hasRiemannStieltjesIntegral_indicator_Ico_left hab ⟨hac.trans hcd, hdb⟩ hg hd
  have hcI := hasRiemannStieltjesIntegral_indicator_Ico_left hab ⟨hac, hcd.trans hdb⟩ hg hc
  have hsub := hdI.sub hcI
  rw [sub_sub_sub_cancel_right] at hsub
  refine hsub.congr (fun t ht ↦ ?_) (eqOn_refl g _)
  rcases lt_or_ge t c with htc | hct
  · have htd : t < d := htc.trans_le hcd
    simp [ht.1, htc, htd, not_le.mpr htc]
  · rcases lt_or_ge t d with htd | hdt
    · simp [ht.1, hct, htd, not_lt.mpr hct]
    · simp [not_lt.mpr hdt, not_lt.mpr (hcd.trans hdt)]

/-- Riemann–Stieltjes integrability of `(Set.Ico c d).indicator 1` on `[a, b]` (`a ≤ c ≤ d ≤ b`)
when `g` is monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `c` and `d`. -/
theorem riemannStieltjesIntegrableOn_indicator_Ico {g : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hd : ContinuousWithinAt g (Icc a b) d) :
    RiemannStieltjesIntegrableOn ((Ico c d).indicator 1) g a b :=
  (hasRiemannStieltjesIntegral_indicator_Ico hac hcd hdb hg hc hd).riemannStieltjesIntegrableOn

/-- Exact Riemann–Stieltjes integral `∫_a^b 1_{[c, d)} dg = g d - g c` (`a ≤ c ≤ d ≤ b`) when `g`
is monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `c` and `d`. -/
theorem riemannStieltjesIntegral_indicator_Ico {g : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hd : ContinuousWithinAt g (Icc a b) d) :
    riemannStieltjesIntegral ((Ico c d).indicator 1) g a b = g d - g c :=
  (hasRiemannStieltjesIntegral_indicator_Ico hac hcd hdb hg hc hd).riemannStieltjesIntegral_eq

/-- For `a ≤ b` with `g` monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `b`,
the right-endpoint singleton indicator `({b} : Set ℝ).indicator 1` has Riemann–Stieltjes integral
`0` on `[a, b]`. -/
theorem hasRiemannStieltjesIntegral_indicator_singleton_right {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : MonotoneOn g (Icc a b)) (hb : ContinuousWithinAt g (Icc a b) b) :
    HasRiemannStieltjesIntegral (({b} : Set ℝ).indicator 1) g a b 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hasRiemannStieltjesIntegral_self _ g rfl
  · let f : ℝ → ℝ := ({b} : Set ℝ).indicator 1
    have hf_bdd : IsBoundedOnIcc f a b := isBoundedOnIcc_indicator_const {b} 1 a b
    have hcell : ∀ ε > 0, ∃ P : IntervalSubdivision a b,
        P.lowerStieltjesSum f g = 0 ∧ P.upperStieltjesSum f g < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hb ε hε
      let δ' : ℝ := min (δ / 2) ((b - a) / 2)
      have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))
      let u : ℝ := b - δ'
      have hau : a ≤ u := by
        have hle : δ' ≤ (b - a) / 2 := min_le_right _ _
        linarith
      have hub : u < b := sub_lt_self b hδ'
      have hu_mem : u ∈ Icc a b := ⟨hau, hub.le⟩
      have hu_dist : dist u b < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hub)]
        have hle : δ' ≤ δ / 2 := min_le_left _ _
        linarith
      have hu_d := hδ_cont hu_mem hu_dist
      rw [Real.dist_eq] at hu_d
      have hgu := abs_lt.mp hu_d
      let P₁ := IntervalSubdivision.uniform hau 1 Nat.one_pos
      let P₂ := IntervalSubdivision.uniform hub.le 1 Nat.one_pos
      refine ⟨P₁.append P₂, ?_, ?_⟩
      · rw [P₁.lowerStieltjesSum_append, IntervalSubdivision.lowerStieltjesSum_uniform_one,
          IntervalSubdivision.lowerStieltjesSum_uniform_one,
          csInf_indicator_one_eq_zero_of_disjoint hau (fun t ht htb ↦ (ht.2.trans_lt hub).ne htb),
          csInf_indicator_one_eq_zero_of_exists_notMem ⟨le_rfl, hub.le⟩ hub.ne]
        ring
      · rw [P₁.upperStieltjesSum_append, IntervalSubdivision.upperStieltjesSum_uniform_one,
          IntervalSubdivision.upperStieltjesSum_uniform_one,
          csSup_indicator_one_eq_zero_of_disjoint hau (fun t ht htb ↦ (ht.2.trans_lt hub).ne htb),
          csSup_indicator_one_eq_one_of_exists_mem ⟨hub.le, le_rfl⟩ rfl]
        linarith
    have hint : RiemannStieltjesIntegrableOn f g a b :=
      (riemannStieltjesIntegrableOn_iff_darboux hab hf_bdd hg).mpr fun ε hε ↦ by
        obtain ⟨P, hL, hU⟩ := hcell ε hε
        exact ⟨P, by linarith⟩
    have hval : riemannStieltjesIntegral f g a b = 0 := by
      refine le_antisymm ?_ (riemannStieltjesIntegral_nonneg hg fun x _ ↦ by
        by_cases hxb : x = b <;> simp [f, hxb])
      by_contra! hpos
      obtain ⟨P, _, hU⟩ := hcell (riemannStieltjesIntegral f g a b) hpos
      linarith [hint.riemannStieltjesIntegral_le_upperStieltjesSum hg P]
    exact hval ▸ hint.hasRiemannStieltjesIntegral

/-- Riemann–Stieltjes integrability of `({b} : Set ℝ).indicator 1` on `[a, b]` (`a ≤ b`) when `g` is
monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `b`. -/
theorem riemannStieltjesIntegrableOn_indicator_singleton_right {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : MonotoneOn g (Icc a b)) (hb : ContinuousWithinAt g (Icc a b) b) :
    RiemannStieltjesIntegrableOn (({b} : Set ℝ).indicator 1) g a b :=
  (hasRiemannStieltjesIntegral_indicator_singleton_right hab hg hb).riemannStieltjesIntegrableOn

/-- Exact Riemann–Stieltjes integral `∫_a^b 1_{{b}} dg = 0` (`a ≤ b`) when `g` is monotone
nondecreasing on `[a, b]` and continuous within `[a, b]` at `b`. -/
theorem riemannStieltjesIntegral_indicator_singleton_right {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : MonotoneOn g (Icc a b)) (hb : ContinuousWithinAt g (Icc a b) b) :
    riemannStieltjesIntegral (({b} : Set ℝ).indicator 1) g a b = 0 :=
  (hasRiemannStieltjesIntegral_indicator_singleton_right hab hg hb).riemannStieltjesIntegral_eq

/-- For `a ≤ c ≤ b` with `g` monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at
both `c` and `b`, `(Set.Icc c b).indicator 1` has Riemann–Stieltjes integral `g b - g c`. -/
theorem hasRiemannStieltjesIntegral_indicator_Icc_right {g : ℝ → ℝ} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hb : ContinuousWithinAt g (Icc a b) b) :
    HasRiemannStieltjesIntegral ((Icc c b).indicator 1) g a b (g b - g c) := by
  have h1 := hasRiemannStieltjesIntegral_indicator_Ico hac hcb le_rfl hg hc hb
  have h2 := hasRiemannStieltjesIntegral_indicator_singleton_right (hac.trans hcb) hg hb
  have hadd := h1.add h2
  rw [add_zero] at hadd
  refine hadd.congr (fun t _ ↦ ?_) (eqOn_refl g _)
  rcases eq_or_ne t b with rfl | hne
  · simp [hcb]
  · by_cases hct : c ≤ t
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hct, hlt, hlt.le, hne]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hne]
    · simp [hct, hne]

/-- Riemann–Stieltjes integrability of `(Set.Icc c b).indicator 1` on `[a, b]` (`a ≤ c ≤ b`) when
`g` is monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `c` and `b`. -/
theorem riemannStieltjesIntegrableOn_indicator_Icc_right {g : ℝ → ℝ} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hb : ContinuousWithinAt g (Icc a b) b) :
    RiemannStieltjesIntegrableOn ((Icc c b).indicator 1) g a b :=
  (hasRiemannStieltjesIntegral_indicator_Icc_right hac hcb hg hc hb).riemannStieltjesIntegrableOn

/-- Exact Riemann–Stieltjes integral `∫_a^b 1_{[c, b]} dg = g b - g c` (`a ≤ c ≤ b`) when `g` is
monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at `c` and `b`. -/
theorem riemannStieltjesIntegral_indicator_Icc_right {g : ℝ → ℝ} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hg : MonotoneOn g (Icc a b))
    (hc : ContinuousWithinAt g (Icc a b) c) (hb : ContinuousWithinAt g (Icc a b) b) :
    riemannStieltjesIntegral ((Icc c b).indicator 1) g a b = g b - g c :=
  (hasRiemannStieltjesIntegral_indicator_Icc_right hac hcb hg hc hb).riemannStieltjesIntegral_eq

end IntervalIndicators

/-! ### Common continuity density and simultaneous monotone step-function sandwiching -/

section StepSandwich

/-- The complement of the common continuity locus of a finite family of monotone functions on `ℝ` is
countable. -/
theorem countable_compl_iInter_continuousAt_of_monotone {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) :
    (⋂ i : ι, {x : ℝ | ContinuousAt (F i) x})ᶜ.Countable := by
  rw [compl_iInter]
  exact countable_iUnion fun i ↦ (hF i).countable_not_continuousAt

/-- The common continuity locus `⋂ i, {x | ContinuousAt (F i) x}` of a finite family of monotone
functions `F : ι → ℝ → ℝ` is dense in `ℝ`. -/
theorem dense_iInter_continuousAt_of_monotone {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) :
    Dense (⋂ i : ι, {x : ℝ | ContinuousAt (F i) x}) := by
  simpa only [compl_compl] using (countable_compl_iInter_continuousAt_of_monotone hF).dense_compl ℝ

end StepSandwich

end MeasureTheory

/-- Given `a < b`, `0 < δ`, and a finite family `F : ι → ℝ → ℝ` of monotone functions continuous at
both `a` and `b`, there exists a strictly increasing subdivision `P` of `[a, b]` of mesh at most `δ`
every node of which is a continuity point of every `F i`. -/
theorem IntervalSubdivision.exists_mesh_le_continuousAt {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ}
    {a b δ : ℝ} (hab : a < b) (hF : ∀ i, Monotone (F i)) (hFa : ∀ i, ContinuousAt (F i) a)
    (hFb : ∀ i, ContinuousAt (F i) b) (hδ : 0 < δ) :
    ∃ P : IntervalSubdivision a b,
      (∀ k : Fin P.n, P.pts k.castSucc < P.pts k.succ) ∧
        (∀ k : Fin P.n, P.pts k.succ - P.pts k.castSucc ≤ δ) ∧
        (∀ j : Fin (P.n + 1), ∀ i : ι, ContinuousAt (F i) (P.pts j)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (b - a) / δ)
  let N : ℕ := M + 2
  have hN_pos : 0 < N := by omega
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_real
  have h2h_le : 2 * h ≤ δ := by
    dsimp only [h]
    rw [← mul_div_assoc, div_le_iff₀ hN_real]
    have hlt : 2 * (b - a) < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    have hle : (M : ℝ) * δ ≤ δ * (N : ℝ) := by dsimp only [N]; push_cast; linarith
    exact hlt.le.trans hle
  have hC_dense := MeasureTheory.dense_iInter_continuousAt_of_monotone hF
  have hex_node : ∀ k : ℕ, ∃ t : ℝ,
      t ∈ Ioo (a + (k : ℝ) * h - h / 3) (a + (k : ℝ) * h + h / 3) ∧
        ∀ i : ι, ContinuousAt (F i) t := fun k ↦ by
    obtain ⟨t, ht_Ioo, ht_C⟩ := hC_dense.inter_open_nonempty
      (Ioo (a + (k : ℝ) * h - h / 3) (a + (k : ℝ) * h + h / 3)) isOpen_Ioo
      (nonempty_Ioo.mpr (by linarith))
    exact ⟨t, ht_Ioo, fun i ↦ mem_iInter.mp ht_C i⟩
  choose t ht_Ioo ht_cont using hex_node
  let pts : Fin (N + 1) → ℝ := fun j ↦
    if j.val = 0 then a else if j.val = N then b else t j.val
  have hpts_approx : ∀ j : Fin (N + 1),
      a + (j.val : ℝ) * h - h / 3 ≤ pts j ∧ pts j ≤ a + (j.val : ℝ) * h + h / 3 := fun j ↦ by
    dsimp only [pts]
    split_ifs with hj0 hjN
    · rw [hj0, Nat.cast_zero, zero_mul, add_zero]; exact ⟨by linarith, by linarith⟩
    · have hb_eq : a + (N : ℝ) * h = b := by
        dsimp only [h]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
      rw [hjN, hb_eq]; exact ⟨by linarith, by linarith⟩
    · exact ⟨(ht_Ioo j.val).1.le, (ht_Ioo j.val).2.le⟩
  have hlt_succ : ∀ k : Fin N, pts k.castSucc < pts k.succ := fun k ↦ by
    have hc := (hpts_approx k.castSucc).2
    have hs := (hpts_approx k.succ).1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hc hs
    linarith
  let P : IntervalSubdivision a b :=
    { n := N
      hn := hN_pos
      pts := pts
      monotone := (Fin.strictMono_iff_lt_succ.mpr hlt_succ).monotone
      pts_zero := by simp [pts]
      pts_last := by
        have hN0 : N ≠ 0 := by omega
        simp [pts, hN0] }
  refine ⟨P, hlt_succ, fun k ↦ ?_, fun j i ↦ ?_⟩
  · have hc := (hpts_approx k.castSucc).1
    have hs := (hpts_approx k.succ).2
    change pts k.succ - pts k.castSucc ≤ δ
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hc hs
    linarith
  · change ContinuousAt (F i) (pts j)
    dsimp only [pts]
    split_ifs with hj0 hjN
    · exact hFa i
    · exact hFb i
    · exact ht_cont j.val i

namespace MeasureTheory

section StepSandwich

/-- Exact `HasRiemannStieltjesIntegral` evaluation for a half-open-plus-right-singleton step
function `(∑ k, (Ico t_k t_{k+1}).indicator (fun _ ↦ w k)) + {b}.indicator (fun _ ↦ c)` when `g` is
monotone nondecreasing on `[a, b]` and continuous within `[a, b]` at every node of `P`. -/
theorem hasRiemannStieltjesIntegral_step_Ico_add_singleton {g : ℝ → ℝ} {a b c : ℝ}
    (P : IntervalSubdivision a b) (w : Fin P.n → ℝ) (hg : MonotoneOn g (Icc a b))
    (hcont : ∀ j : Fin (P.n + 1), ContinuousWithinAt g (Icc a b) (P.pts j)) :
    HasRiemannStieltjesIntegral
      (fun x ↦
        (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ w k) x) +
          ({b} : Set ℝ).indicator (fun _ ↦ c) x)
      g a b (∑ k : Fin P.n, w k * (g (P.pts k.succ) - g (P.pts k.castSucc))) := by
  have hcell : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
      HasRiemannStieltjesIntegral
        ((Ico (P.pts k.castSucc) (P.pts k.succ)).indicator fun _ ↦ w k) g a b
        (w k * (g (P.pts k.succ) - g (P.pts k.castSucc))) := fun k _ ↦ by
    have h1 := hasRiemannStieltjesIntegral_indicator_Ico (P.pts_mem_Icc k.castSucc).1
      (P.pts_castSucc_le_succ k) (P.pts_mem_Icc k.succ).2 hg (hcont k.castSucc) (hcont k.succ)
    refine (h1.const_mul (w k)).congr (fun x _ ↦ ?_) (eqOn_refl g _)
    by_cases hx : x ∈ Ico (P.pts k.castSucc) (P.pts k.succ) <;> simp [hx]
  have hsum := hasRiemannStieltjesIntegral_finset_sum P.hab hcell
  have hsing : HasRiemannStieltjesIntegral (({b} : Set ℝ).indicator fun _ ↦ c) g a b 0 := by
    have hb : ContinuousWithinAt g (Icc a b) b := by
      have hlast := hcont (Fin.last P.n)
      rwa [P.pts_last] at hlast
    have h1 := (hasRiemannStieltjesIntegral_indicator_singleton_right P.hab hg hb).const_mul c
    rw [mul_zero] at h1
    refine h1.congr (fun x _ ↦ ?_) (eqOn_refl g _)
    by_cases hxb : x = b <;> simp [hxb]
  simpa only [add_zero] using hsum.add hsing

/-- Riemann–Stieltjes integrability of a step function built from half-open cells of `P` and `{b}`
at continuity nodes of a monotone nondecreasing `g`. -/
theorem riemannStieltjesIntegrableOn_step_Ico_add_singleton {g : ℝ → ℝ} {a b c : ℝ}
    (P : IntervalSubdivision a b) (w : Fin P.n → ℝ) (hg : MonotoneOn g (Icc a b))
    (hcont : ∀ j : Fin (P.n + 1), ContinuousWithinAt g (Icc a b) (P.pts j)) :
    RiemannStieltjesIntegrableOn
      (fun x ↦
        (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ w k) x) +
          ({b} : Set ℝ).indicator (fun _ ↦ c) x)
      g a b :=
  (hasRiemannStieltjesIntegral_step_Ico_add_singleton P w hg hcont).riemannStieltjesIntegrableOn

/-- Exact `riemannStieltjesIntegral` formula for a step function built from half-open cells of `P`
and `{b}` at continuity nodes of a monotone nondecreasing `g`. -/
theorem riemannStieltjesIntegral_step_Ico_add_singleton {g : ℝ → ℝ} {a b c : ℝ}
    (P : IntervalSubdivision a b) (w : Fin P.n → ℝ) (hg : MonotoneOn g (Icc a b))
    (hcont : ∀ j : Fin (P.n + 1), ContinuousWithinAt g (Icc a b) (P.pts j)) :
    riemannStieltjesIntegral
      (fun x ↦
        (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ w k) x) +
          ({b} : Set ℝ).indicator (fun _ ↦ c) x)
      g a b = ∑ k : Fin P.n, w k * (g (P.pts k.succ) - g (P.pts k.castSucc)) :=
  (hasRiemannStieltjesIntegral_step_Ico_add_singleton P w hg hcont).riemannStieltjesIntegral_eq

/-- Structured simultaneous step-function sandwiching over an explicit strict subdivision `P` whose
nodes are common continuity points of finitely many monotone functions `F i` (`i : ι`). -/
theorem exists_subdivision_step_sandwich_of_continuousOn {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ}
    {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) (hF : ∀ i, Monotone (F i))
    (hFa : ∀ i, ContinuousAt (F i) a) (hFb : ∀ i, ContinuousAt (F i) b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x) (hε : 0 < ε) :
    ∃ (P : IntervalSubdivision a b) (m M : Fin P.n → ℝ),
      (∀ k : Fin P.n, P.pts k.castSucc < P.pts k.succ) ∧
      (∀ j : Fin (P.n + 1), ∀ i : ι, ContinuousAt (F i) (P.pts j)) ∧
      (∀ k : Fin P.n, 0 ≤ m k ∧ m k ≤ M k) ∧
      let s : ℝ → ℝ := fun x ↦
        (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ m k) x) +
          ({b} : Set ℝ).indicator (fun _ ↦ f b) x
      let S : ℝ → ℝ := fun x ↦
        (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ M k) x) +
          ({b} : Set ℝ).indicator (fun _ ↦ f b) x
      (∀ x : ℝ, 0 ≤ s x ∧ 0 ≤ S x) ∧
      (∀ x ∈ Icc a b, s x ≤ f x ∧ f x ≤ S x) ∧
      (∀ i : ι, RiemannStieltjesIntegrableOn s (F i) a b ∧
        RiemannStieltjesIntegrableOn S (F i) a b) ∧
      (∀ i : ι, 0 ≤ riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b ∧
        riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b < ε) := by
  classical
  cases nonempty_fintype ι
  let V : ℝ := ∑ i : ι, (F i b - F i a)
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hF i hab.le)
  let η : ℝ := ε / (V + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨P, hP_strict, hP_mesh, hP_cont⟩ :=
    IntervalSubdivision.exists_mesh_le_continuousAt hab hF hFa hFb (half_pos hδ)
  have hf_bdd := hf_cont.isBoundedOnIcc
  let m : Fin P.n → ℝ := fun k ↦ sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ))
  let M : Fin P.n → ℝ := fun k ↦ sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ))
  have hm_nonneg : ∀ k : Fin P.n, 0 ≤ m k := fun k ↦ by
    refine le_csInf (P.cellImage_nonempty f k) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf_nonneg x (P.cell_subset_Icc k hx)
  have hmM_le : ∀ k : Fin P.n, m k ≤ M k := fun k ↦ by
    obtain ⟨y, hy⟩ := P.cellImage_nonempty f k
    exact (csInf_le (P.bddBelow_cellImage hf_bdd.bddBelow k) hy).trans
      (le_csSup (P.bddAbove_cellImage hf_bdd.bddAbove k) hy)
  have hM_sub_m : ∀ k : Fin P.n, M k - m k ≤ η :=
    P.csSup_sub_csInf_cell_le hP_mesh fun u hu v hv huv ↦ by
      have hd : dist u v < δ := by rw [Real.dist_eq]; linarith
      exact (Real.dist_eq (f u) (f v) ▸ hosc u hu v hv hd).le
  let s : ℝ → ℝ := fun x ↦
    (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ m k) x) +
      ({b} : Set ℝ).indicator (fun _ ↦ f b) x
  let S : ℝ → ℝ := fun x ↦
    (∑ k : Fin P.n, (Ico (P.pts k.castSucc) (P.pts k.succ)).indicator (fun _ ↦ M k) x) +
      ({b} : Set ℝ).indicator (fun _ ↦ f b) x
  have hfb_nonneg : 0 ≤ f b := hf_nonneg b ⟨hab.le, le_rfl⟩
  refine ⟨P, m, M, hP_strict, hP_cont, fun k ↦ ⟨hm_nonneg k, hmM_le k⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    have hs0 : 0 ≤ s x := add_nonneg
      (Finset.sum_nonneg fun k _ ↦ by
        by_cases hx : x ∈ Ico (P.pts k.castSucc) (P.pts k.succ) <;> simp [hx, hm_nonneg k])
      (by by_cases hxb : x = b <;> simp [hxb, hfb_nonneg])
    have hS0 : 0 ≤ S x := add_nonneg
      (Finset.sum_nonneg fun k _ ↦ by
        have hM0 : 0 ≤ M k := (hm_nonneg k).trans (hmM_le k)
        by_cases hx : x ∈ Ico (P.pts k.castSucc) (P.pts k.succ) <;> simp [hx, hM0])
      (by by_cases hxb : x = b <;> simp [hxb, hfb_nonneg])
    exact ⟨hs0, hS0⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · have hnot : ∀ k : Fin P.n, x ∉ Ico (P.pts k.castSucc) (P.pts k.succ) := fun k hmem ↦
        hmem.2.not_ge (P.pts_mem_Icc k.succ).2
      have hs_b : s x = f x := by simp [s, hnot]
      have hS_b : S x = f x := by simp [S, hnot]
      exact ⟨hs_b.le, hS_b.ge⟩
    · obtain ⟨r, hr, hruniq⟩ := P.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx.1, hxb⟩
      have hne_b : x ≠ b := hxb.ne
      have hs_eq : s x = m r := by
        dsimp only [s]
        rw [indicator_of_notMem (mem_singleton_iff.not.mpr hne_b), add_zero,
          Finset.sum_eq_single r]
        · exact indicator_of_mem hr _
        · intro k _ hkr
          exact indicator_of_notMem (fun hk ↦ hkr (hruniq k hk)) _
        · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs
      have hS_eq : S x = M r := by
        dsimp only [S]
        rw [indicator_of_notMem (mem_singleton_iff.not.mpr hne_b), add_zero,
          Finset.sum_eq_single r]
        · exact indicator_of_mem hr _
        · intro k _ hkr
          exact indicator_of_notMem (fun hk ↦ hkr (hruniq k hk)) _
        · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs
      have hx_cell : x ∈ Icc (P.pts r.castSucc) (P.pts r.succ) := Ico_subset_Icc_self hr
      exact ⟨hs_eq.trans_le (csInf_le (P.bddBelow_cellImage hf_bdd.bddBelow r) ⟨x, hx_cell, rfl⟩),
        (le_csSup (P.bddAbove_cellImage hf_bdd.bddAbove r) ⟨x, hx_cell, rfl⟩).trans_eq hS_eq.symm⟩
  · intro i
    exact ⟨riemannStieltjesIntegrableOn_step_Ico_add_singleton P m ((hF i).monotoneOn _)
        fun j ↦ (hP_cont j i).continuousWithinAt,
      riemannStieltjesIntegrableOn_step_Ico_add_singleton P M ((hF i).monotoneOn _)
        fun j ↦ (hP_cont j i).continuousWithinAt⟩
  · intro i
    have hsI := riemannStieltjesIntegral_step_Ico_add_singleton (c := f b) P m
      ((hF i).monotoneOn _) fun j ↦ (hP_cont j i).continuousWithinAt
    have hSI := riemannStieltjesIntegral_step_Ico_add_singleton (c := f b) P M
      ((hF i).monotoneOn _) fun j ↦ (hP_cont j i).continuousWithinAt
    change 0 ≤ riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b ∧
      riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b < ε
    rw [hSI, hsI, ← Finset.sum_sub_distrib]
    have hnonneg : 0 ≤ ∑ k : Fin P.n,
        (M k * (F i (P.pts k.succ) - F i (P.pts k.castSucc)) -
          m k * (F i (P.pts k.succ) - F i (P.pts k.castSucc))) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hmM_le k))
        (sub_nonneg.mpr (hF i (P.pts_castSucc_le_succ k)))
    have hle_eta : (∑ k : Fin P.n,
        (M k * (F i (P.pts k.succ) - F i (P.pts k.castSucc)) -
          m k * (F i (P.pts k.succ) - F i (P.pts k.castSucc)))) ≤
        η * (F i b - F i a) := by
      rw [← P.sum_pts_succ_sub_castSucc (F i), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (hM_sub_m k)
        (sub_nonneg.mpr (hF i (P.pts_castSucc_le_succ k)))
    have hFib_le_V : F i b - F i a ≤ V :=
      Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hF j hab.le)) (Finset.mem_univ i)
    have hlt_eps : η * (F i b - F i a) < ε := by
      have h1 : η * (F i b - F i a) ≤ η * V := mul_le_mul_of_nonneg_left hFib_le_V hη.le
      have h2 : η * V < η * (V + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      have h3 : η * (V + 1) = ε := div_mul_cancel₀ ε (by linarith)
      linarith
    exact ⟨hnonneg, hle_eta.trans_lt hlt_eps⟩

/-- Simultaneous nonnegative step-function sandwiching of a nonnegative continuous function `f` on
`[a, b]` (`a < b`) with respect to finitely many monotone functions `F i` continuous at `a` and
`b`. -/
theorem exists_step_sandwich_of_continuousOn {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ}
    {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) (hF : ∀ i, Monotone (F i))
    (hFa : ∀ i, ContinuousAt (F i) a) (hFb : ∀ i, ContinuousAt (F i) b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x) (hε : 0 < ε) :
    ∃ s S : ℝ → ℝ,
      (∀ x : ℝ, 0 ≤ s x ∧ 0 ≤ S x) ∧
      (∀ x ∈ Icc a b, s x ≤ f x ∧ f x ≤ S x) ∧
      (∀ i : ι, RiemannStieltjesIntegrableOn s (F i) a b ∧
        RiemannStieltjesIntegrableOn S (F i) a b) ∧
      (∀ i : ι, 0 ≤ riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b ∧
        riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b < ε) := by
  obtain ⟨P, m, M, _, _, _, hpos, hsand, hint, hgap⟩ :=
    exists_subdivision_step_sandwich_of_continuousOn hab hF hFa hFb hf_cont hf_nonneg hε
  exact ⟨_, _, hpos, hsand, hint, hgap⟩

end StepSandwich

/-! ### Failure of Riemann–Stieltjes integrability at a shared jump discontinuity -/

section JumpCounterexample

private lemma isBoundedOnIcc_indicator_Ici_half :
    IsBoundedOnIcc ((Ici (1 / 2 : ℝ)).indicator 1) 0 1 :=
  isBoundedOnIcc_indicator_const (Ici (1 / 2 : ℝ)) 1 0 1

private lemma monotoneOn_indicator_Ici_half :
    MonotoneOn ((Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (Icc 0 1) := by
  intro x _ y _ hxy
  by_cases hx : x ∈ Ici (1 / 2 : ℝ)
  · have hy : y ∈ Ici (1 / 2 : ℝ) := mem_Ici.mpr ((mem_Ici.mp hx).trans hxy)
    rw [indicator_of_mem hx, indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem hx]
    by_cases hy : y ∈ Ici (1 / 2 : ℝ)
    · rw [indicator_of_mem hy, Pi.one_apply]; exact zero_le_one
    · rw [indicator_of_notMem hy]

private lemma indicator_Ici_half_pts_sub_eq_zero (P : IntervalSubdivision 0 1) {r k : Fin P.n}
    (hruniq : ∀ j : Fin P.n, (1 / 2 : ℝ) ∈ Ioc (P.pts j.castSucc) (P.pts j.succ) → j = r)
    (hkr : k ≠ r) :
    (Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (P.pts k.succ) -
      (Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (P.pts k.castSucc) = 0 := by
  by_cases hsucc : P.pts k.succ ∈ Ici (1 / 2 : ℝ)
  · have hcast : P.pts k.castSucc ∈ Ici (1 / 2 : ℝ) := by
      rw [mem_Ici]
      by_contra hlt
      exact hkr (hruniq k ⟨not_le.mp hlt, mem_Ici.mp hsucc⟩)
    rw [indicator_of_mem hsucc, indicator_of_mem hcast, Pi.one_apply, Pi.one_apply, sub_self]
  · have hcast : P.pts k.castSucc ∉ Ici (1 / 2 : ℝ) :=
      fun hle ↦ hsucc (mem_Ici.mpr ((mem_Ici.mp hle).trans (P.pts_castSucc_le_succ k)))
    rw [indicator_of_notMem hsucc, indicator_of_notMem hcast, sub_self]

/-- For every finite subdivision `P` of `[0, 1]`, the lower Darboux–Stieltjes sum of
`1_{[1/2, ∞)}` against itself equals `0`. -/
theorem lowerStieltjesSum_indicator_Ici_half (P : IntervalSubdivision 0 1) :
    P.lowerStieltjesSum ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1) = 0 := by
  let H : ℝ → ℝ := (Ici (1 / 2 : ℝ)).indicator 1
  obtain ⟨r, hr, hruniq⟩ :=
    P.isIntervalSubdivision.existsUnique_mem_Ioc (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [P.lowerStieltjesSum_def, Finset.sum_eq_single r]
  · have hinf : sInf (H '' Icc (P.pts r.castSucc) (P.pts r.succ)) = 0 :=
      csInf_indicator_one_eq_zero_of_exists_notMem ⟨le_rfl, P.pts_castSucc_le_succ r⟩
        (not_le.mpr hr.1)
    rw [hinf, zero_mul]
  · intro k _ hkr
    rw [indicator_Ici_half_pts_sub_eq_zero P hruniq hkr, mul_zero]
  · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs

/-- For every finite subdivision `P` of `[0, 1]`, the upper Darboux–Stieltjes sum of
`1_{[1/2, ∞)}` against itself equals `1`. -/
theorem upperStieltjesSum_indicator_Ici_half (P : IntervalSubdivision 0 1) :
    P.upperStieltjesSum ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1) = 1 := by
  let H : ℝ → ℝ := (Ici (1 / 2 : ℝ)).indicator 1
  obtain ⟨r, hr, hruniq⟩ :=
    P.isIntervalSubdivision.existsUnique_mem_Ioc (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [P.upperStieltjesSum_def, Finset.sum_eq_single r]
  · have hsup : sSup (H '' Icc (P.pts r.castSucc) (P.pts r.succ)) = 1 :=
      csSup_indicator_one_eq_one_of_exists_mem ⟨P.pts_castSucc_le_succ r, le_rfl⟩ hr.2
    have hinc : H (P.pts r.succ) - H (P.pts r.castSucc) = 1 := by
      dsimp only [H]
      rw [indicator_of_mem (mem_Ici.mpr hr.2), indicator_of_notMem (not_le.mpr hr.1), Pi.one_apply,
        sub_zero]
    rw [hsup, hinc, mul_one]
  · intro k _ hkr
    rw [indicator_Ici_half_pts_sub_eq_zero P hruniq hkr, mul_zero]
  · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs

/-- The lower Darboux–Stieltjes integral of `1_{[1/2, ∞)}` against itself on `[0, 1]` equals `0`. -/
theorem lowerRiemannStieltjesIntegral_indicator_Ici_half :
    lowerRiemannStieltjesIntegral
      ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1) 0 1 = 0 := by
  rw [lowerRiemannStieltjesIntegral_eq_sSup (by norm_num)
    isBoundedOnIcc_indicator_Ici_half monotoneOn_indicator_Ici_half]
  have hrng : (range fun P : IntervalSubdivision 0 1 ↦
      P.lowerStieltjesSum ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1)) =
      {0} := by
    ext y
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨P, hP⟩ ↦ hP.symm.trans (lowerStieltjesSum_indicator_Ici_half P),
      fun hy ↦ ⟨IntervalSubdivision.uniform (by norm_num) 1 Nat.one_pos,
        (lowerStieltjesSum_indicator_Ici_half _).trans hy.symm⟩⟩
  rw [hrng, csSup_singleton]

/-- The upper Darboux–Stieltjes integral of `1_{[1/2, ∞)}` against itself on `[0, 1]` equals `1`. -/
theorem upperRiemannStieltjesIntegral_indicator_Ici_half :
    upperRiemannStieltjesIntegral
      ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1) 0 1 = 1 := by
  rw [upperRiemannStieltjesIntegral_eq_sInf (by norm_num)
    isBoundedOnIcc_indicator_Ici_half monotoneOn_indicator_Ici_half]
  have hrng : (range fun P : IntervalSubdivision 0 1 ↦
      P.upperStieltjesSum ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1)) =
      {1} := by
    ext y
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨P, hP⟩ ↦ hP.symm.trans (upperStieltjesSum_indicator_Ici_half P),
      fun hy ↦ ⟨IntervalSubdivision.uniform (by norm_num) 1 Nat.one_pos,
        (upperStieltjesSum_indicator_Ici_half _).trans hy.symm⟩⟩
  rw [hrng, csInf_singleton]

/-- `1_{[1/2, ∞)}` is not Riemann–Stieltjes integrable with respect to itself on `[0, 1]`. -/
theorem not_riemannStieltjesIntegrableOn_indicator_Ici_half :
    ¬ RiemannStieltjesIntegrableOn
      ((Ici (1 / 2 : ℝ)).indicator 1) ((Ici (1 / 2 : ℝ)).indicator 1) 0 1 := by
  intro h
  have heq := (riemannStieltjesIntegrableOn_iff_lower_eq_upper (by norm_num)
    isBoundedOnIcc_indicator_Ici_half monotoneOn_indicator_Ici_half).mp h
  rw [lowerRiemannStieltjesIntegral_indicator_Ici_half,
    upperRiemannStieltjesIntegral_indicator_Ici_half] at heq
  norm_num at heq

end JumpCounterexample

end MeasureTheory

end
