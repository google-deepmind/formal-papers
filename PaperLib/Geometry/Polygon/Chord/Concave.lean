module

public import PaperLib.Geometry.Polygon.Chord.Quadratic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Jensen

/-!
# Lükő's Concave Step-Chord Inequality and Equality Characterizations

Guarded `WithBot ℝ` evaluation `Polygon.evalIoiWithBot` on `(0, ∞)` and Lükő's (1966) concave
step-chord inequality `Polygon.stepChordConcaveSumWithBot_le`, together with the sharp equality
characterizations for `5 ≤ n`, `2 ≤ k ≤ n / 2` (`Polygon.stepChordConcaveSumWithBot_eq_iff`) and
for `n = 4`, `k = 2` under strict concavity (`Polygon.stepChordConcaveSumWithBot_eq_iff_four_two`),
together with a regular pentagon example and a non-regular unit rhombus showing sharpness at
`n = 4, k = 2`.

## Main declarations

* `Polygon.evalIoiWithBot`, `Polygon.evalIoiWithBot_def`, `Polygon.evalIoiWithBot_of_pos`,
  `Polygon.evalIoiWithBot_of_nonpos_of_bddBelow`,
  `Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow`.
* `Polygon.stepChordConcaveSumWithBot`, `Polygon.stepChordConcaveSumWithBot_def`,
  `Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos`.
* `Polygon.stepChordConcaveSumWithBot_le`, `Polygon.stepChordConcaveSum_le_of_concaveOn`,
  `Polygon.stepChordConcaveSumWithBot_eq_iff`,
  `Polygon.stepChordConcaveSumWithBot_eq_iff_four_two`.
* `Polygon.stepChordSqSum_unitRegular_five_two`,
  `Polygon.planarUnitRhombus_eq_stepChordSqSum_four_two_and_not_isRegular`.

## References

* Shiu-Yuen Cheng, Zhongzi Wang, *Distributions of points on non-extensible closed curves in ℝ³
  realizing maximum energies*, arXiv:2306.10488 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Module Set Topology
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Polygon

/-! ### Section 1: Guarded Evaluation and Boundary Concave Extension -/

section GuardedEval

/-- Guarded evaluation of a function `g : ℝ → ℝ` on `(0, ∞)` in `WithBot ℝ`, sending `x ≤ 0` to
the right limit `sInf (g '' Set.Ioi 0)` when bounded below and to `⊥` otherwise. -/
noncomputable def evalIoiWithBot (g : ℝ → ℝ) (x : ℝ) : WithBot ℝ :=
  @ite _ (0 < x) (Classical.propDecidable _) (g x : WithBot ℝ)
    (@ite _ (BddBelow (g '' Set.Ioi 0)) (Classical.propDecidable _)
      ((sInf (g '' Set.Ioi 0) : ℝ) : WithBot ℝ) ⊥)

/-- Definitional unfolding of `Polygon.evalIoiWithBot`. -/
theorem evalIoiWithBot_def (g : ℝ → ℝ) (x : ℝ) :
    evalIoiWithBot g x =
      @ite _ (0 < x) (Classical.propDecidable _) (g x : WithBot ℝ)
        (@ite _ (BddBelow (g '' Set.Ioi 0)) (Classical.propDecidable _)
          ((sInf (g '' Set.Ioi 0) : ℝ) : WithBot ℝ) ⊥) := rfl

/-- On positive arguments `0 < x`, `Polygon.evalIoiWithBot g x` equals `(g x : WithBot ℝ)`. -/
@[simp, grind =]
theorem evalIoiWithBot_of_pos (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    evalIoiWithBot g x = (g x : WithBot ℝ) := by
  rw [evalIoiWithBot_def]
  simp [hx]

/-- On nonpositive arguments `x ≤ 0`, when `g '' Set.Ioi 0` is bounded below,
`Polygon.evalIoiWithBot g x` equals `((sInf (g '' Set.Ioi 0) : ℝ) : WithBot ℝ)`. -/
theorem evalIoiWithBot_of_nonpos_of_bddBelow (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0)
    (hbdd : BddBelow (g '' Set.Ioi 0)) :
    evalIoiWithBot g x = ((sInf (g '' Set.Ioi 0) : ℝ) : WithBot ℝ) := by
  rw [evalIoiWithBot_def]
  simp [not_lt.mpr hx, hbdd]

/-- On nonpositive arguments `x ≤ 0`, when `g '' Set.Ioi 0` is unbounded below,
`Polygon.evalIoiWithBot g x` equals `⊥`. -/
theorem evalIoiWithBot_of_nonpos_of_not_bddBelow (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0)
    (hnb : ¬ BddBelow (g '' Set.Ioi 0)) :
    evalIoiWithBot g x = ⊥ := by
  rw [evalIoiWithBot_def]
  simp [not_lt.mpr hx, hnb]

/-- Guarded `k`-step concave chord sum `∑ i, evalIoiWithBot g (dist (poly i) (poly^[k] i) ^ 2)`. -/
noncomputable def stepChordConcaveSumWithBot {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (poly : Polygon P n) (k : ℕ) (g : ℝ → ℝ) : WithBot ℝ :=
  ∑ i : Fin n, evalIoiWithBot g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2)

/-- Definitional unfolding of `Polygon.stepChordConcaveSumWithBot`. -/
theorem stepChordConcaveSumWithBot_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (poly : Polygon P n) (k : ℕ) (g : ℝ → ℝ) :
    poly.stepChordConcaveSumWithBot k g =
      ∑ i : Fin n, evalIoiWithBot g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) := rfl

/-- When all `k`-step chords are positive, `Polygon.stepChordConcaveSumWithBot` reduces to the
ordinary real sum coerced to `WithBot ℝ`. -/
theorem stepChordConcaveSumWithBot_eq_coe_of_pos {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (poly : Polygon P n) (k : ℕ) (g : ℝ → ℝ)
    (hpos : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i))) :
    poly.stepChordConcaveSumWithBot k g =
      ((∑ i : Fin n, g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) : ℝ) : WithBot ℝ) := by
  rw [stepChordConcaveSumWithBot_def]
  simp_rw [evalIoiWithBot_of_pos g (sq_pos_of_pos (hpos _)), WithBot.coe_sum]

private noncomputable def extendIoi (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then g x else sInf (g '' Set.Ioi 0)

private lemma extendIoi_of_pos (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : extendIoi g x = g x := by
  simp [extendIoi, hx]

private lemma extendIoi_zero (g : ℝ → ℝ) : extendIoi g 0 = sInf (g '' Set.Ioi 0) := by
  simp [extendIoi]

private lemma evalIoiWithBot_eq_coe_extendIoi {g : ℝ → ℝ} (hbdd : BddBelow (g '' Set.Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    evalIoiWithBot g x = ((extendIoi g x : ℝ) : WithBot ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [evalIoiWithBot_of_nonpos_of_bddBelow g le_rfl hbdd, extendIoi_zero]
  · rw [evalIoiWithBot_of_pos g hx_pos, extendIoi_of_pos g hx_pos]

private lemma monotoneOn_extendIoi {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioi 0))
    (hbdd : BddBelow (g '' Set.Ioi 0)) : MonotoneOn (extendIoi g) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact le_rfl
    · rw [extendIoi_zero, extendIoi_of_pos g hy_pos]
      exact csInf_le hbdd ⟨y, hy_pos, rfl⟩
  · rw [extendIoi_of_pos g hx_pos, extendIoi_of_pos g (hx_pos.trans_le hxy)]
    exact hg hx_pos (hx_pos.trans_le hxy) hxy

private lemma strictMonoOn_extendIoi {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0))
    (hbdd : BddBelow (g '' Set.Ioi 0)) : StrictMonoOn (extendIoi g) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [extendIoi_zero, extendIoi_of_pos g hxy]
    exact (csInf_le hbdd ⟨y / 2, half_pos hxy, rfl⟩).trans_lt
      (hg (half_pos hxy) hxy (half_lt_self hxy))
  · rw [extendIoi_of_pos g hx_pos, extendIoi_of_pos g (hx_pos.trans hxy)]
    exact hg hx_pos (hx_pos.trans hxy) hxy

private lemma extendIoi_concave_zero_left {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ioi 0) g)
    (hbdd : BddBelow (g '' Set.Ioi 0)) {y a b : ℝ} (hy_pos : 0 < y) (ha_pos : 0 < a)
    (hb_pos : 0 < b) (hab : a + b = 1) :
    a * extendIoi g 0 + b * extendIoi g y ≤ extendIoi g (b * y) := by
  rw [extendIoi_zero, extendIoi_of_pos g hy_pos, extendIoi_of_pos g (mul_pos hb_pos hy_pos)]
  by_contra hlt
  push Not at hlt
  set c := sInf (g '' Set.Ioi 0)
  set δ := a * c + b * g y - g (b * y)
  have hδ : 0 < δ := by linarith
  have hgy_ge : c ≤ g y := csInf_le hbdd ⟨y, hy_pos, rfl⟩
  have hby_lt_y : b * y < y := by nlinarith
  rcases eq_or_lt_of_le hgy_ge with hcy | hcy
  · have heps : b * y / 2 ∈ Set.Ioi (0 : ℝ) := half_pos (mul_pos hb_pos hy_pos)
    have hcle : c ≤ g (b * y / 2) := csInf_le hbdd ⟨_, heps, rfl⟩
    have hden : 0 < y - b * y / 2 := by linarith
    have hb2_ne : 2 - b ≠ 0 := by linarith
    let t₁ : ℝ := (y - b * y) / (y - b * y / 2)
    let t₂ : ℝ := (b * y / 2) / (y - b * y / 2)
    have ht1 : 0 ≤ t₁ := div_nonneg (by linarith) hden.le
    have ht2 : 0 ≤ t₂ := div_nonneg (by linarith [mul_pos hb_pos hy_pos]) hden.le
    have hts : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hden.ne', hb2_ne]; ring
    have hcomb : t₁ * (b * y / 2) + t₂ * y = b * y := by
      dsimp [t₁, t₂]; field_simp [hden.ne', hb2_ne]; ring
    have hconc := hg.2 heps hy_pos ht1 ht2 hts
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hmul : t₁ * c ≤ t₁ * g (b * y / 2) := mul_le_mul_of_nonneg_left hcle ht1
    have hc_le : c ≤ g (b * y) := by
      calc
        c = (t₁ + t₂) * c := by rw [hts, one_mul]
        _ = t₁ * c + t₂ * g y := by rw [add_mul, ← hcy]
        _ ≤ t₁ * g (b * y / 2) + t₂ * g y := by linarith
        _ ≤ g (b * y) := hconc
    have hlt' : g (b * y) < c := by
      calc
        g (b * y) < a * c + b * g y := hlt
        _ = (a + b) * c := by rw [← hcy]; ring
        _ = c := by rw [hab, one_mul]
    linarith
  · have hpos_gy : 0 < g y - c := sub_pos.mpr hcy
    set ε := min (b * y / 2) (y * δ / (2 * (a * (g y - c) + δ)))
    have hε_pos : 0 < ε := lt_min (half_pos (mul_pos hb_pos hy_pos))
      (div_pos (mul_pos hy_pos hδ) (by positivity))
    have hε_lt_by : ε < b * y :=
      (min_le_left _ _).trans_lt (half_lt_self (mul_pos hb_pos hy_pos))
    have hden : 0 < y - ε := by linarith
    let t₁ : ℝ := (y - b * y) / (y - ε)
    let t₂ : ℝ := (b * y - ε) / (y - ε)
    have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) hden.le
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) hden.le
    have hts : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hden.ne']; ring
    have hcomb : t₁ • ε + t₂ • y = b * y := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [t₁, t₂]; field_simp [hden.ne']; ring
    have hconc := hg.2 hε_pos hy_pos ht₁ ht₂ hts
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hcε : c ≤ g ε := csInf_le hbdd ⟨ε, hε_pos, rfl⟩
    have hgap : (a * ε / (y - ε)) * (g y - c) < δ := by
      have hε_ub : ε ≤ y * δ / (2 * (a * (g y - c) + δ)) := min_le_right _ _
      have h1 : ε * (2 * (a * (g y - c) + δ)) ≤ y * δ := (le_div_iff₀ (by positivity)).mp hε_ub
      have h2 : a * ε * (g y - c) < δ * (y - ε) := by
        have h3 : 2 * a * ε * (g y - c) + 2 * δ * ε ≤ y * δ := by linarith
        nlinarith [mul_pos hδ hε_pos, mul_pos ha_pos (mul_pos hε_pos hpos_gy)]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hden).mpr h2
    have hid : a * c + b * g y - (t₁ * c + t₂ * g y) = (a * ε / (y - ε)) * (g y - c) := by
      dsimp [t₁, t₂]; field_simp [hden.ne']; rw [show b = 1 - a by linarith]; ring
    have hmul : t₁ * c ≤ t₁ * g ε := mul_le_mul_of_nonneg_left hcε ht₁
    linarith

private lemma concaveOn_extendIoi {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ioi 0) g)
    (hbdd : BddBelow (g '' Set.Ioi 0)) : ConcaveOn ℝ (Set.Ici 0) (extendIoi g) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp only [mul_zero, add_zero, extendIoi_zero]
      rw [← add_mul, hab, one_mul]
    · rw [mul_zero, zero_add]
      exact extendIoi_concave_zero_left hg hbdd hy_pos ha_pos hb_pos hab
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [mul_zero, add_zero, add_comm (a * extendIoi g x)]
      exact extendIoi_concave_zero_left hg hbdd hx_pos hb_pos ha_pos (by linarith)
    · rw [extendIoi_of_pos g hx_pos, extendIoi_of_pos g hy_pos,
        extendIoi_of_pos g (add_pos (mul_pos ha_pos hx_pos) (mul_pos hb_pos hy_pos))]
      simpa only [smul_eq_mul] using hg.2 hx_pos hy_pos ha hb hab

end GuardedEval

/-! ### Section 2: Lükő's Concave Step-Chord Theorem -/

section LukoConcaveTheorems

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

private lemma luko_ratio_pos {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    0 < (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin : 0 < Real.sin (Real.pi / n) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))
  have hsink : 0 < Real.sin (k * Real.pi / n) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h2k : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
    have hle : (k : ℝ) * Real.pi / n ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hk_pos Real.pi_pos) hn_pos)
      (hle.trans_lt (by linarith [Real.pi_pos]))
  exact sq_pos_of_pos (div_pos hsink hsin)

private lemma stepChordConcaveSumWithBot_eq_bot_of_zero {n : ℕ} (poly : Polygon P n) (k : ℕ)
    {g : ℝ → ℝ} (hnb : ¬ BddBelow (g '' Set.Ioi 0)) {i : Fin n}
    (hi : dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2 = 0) :
    poly.stepChordConcaveSumWithBot k g = ⊥ := by
  have hbot : evalIoiWithBot g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) = ⊥ := by
    rw [hi]
    exact evalIoiWithBot_of_nonpos_of_not_bddBelow g le_rfl hnb
  rw [stepChordConcaveSumWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hbot,
    WithBot.bot_add]

private lemma stepChordConcaveSumWithBot_eq_coe_extendIoi {n : ℕ} (poly : Polygon P n) (k : ℕ)
    {g : ℝ → ℝ} (hbdd : BddBelow (g '' Set.Ioi 0)) :
    poly.stepChordConcaveSumWithBot k g =
      ((∑ i : Fin n, extendIoi g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) : ℝ) :
        WithBot ℝ) := by
  rw [stepChordConcaveSumWithBot_def]
  simp_rw [evalIoiWithBot_eq_coe_extendIoi hbdd (sq_nonneg _), WithBot.coe_sum]

include E in
private lemma jensen_avg_le_bound {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    {s : Set ℝ} {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ s f) (hf_mono : MonotoneOn f s)
    (hx_mem : ∀ i : Fin n, dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2 ∈ s)
    (havg_mem : (∑ i : Fin n, (n : ℝ)⁻¹ * dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ∈ s)
    (hM_mem : (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 ∈ s) :
    ∑ i : Fin n, f (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ≤
      (n : ℝ) * f ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : Fin n → ℝ := fun i ↦ dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2
  let M : ℝ := (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2
  have hjensen : (∑ i : Fin n, (n : ℝ)⁻¹ • f (x i)) ≤ f (∑ i : Fin n, (n : ℝ)⁻¹ • x i) :=
    hf_conc.le_map_sum (fun _ _ ↦ by positivity) (by simp [hn_pos.ne']) fun i _ ↦ hx_mem i
  have havg_le : ∑ i : Fin n, (n : ℝ)⁻¹ * x i ≤ M := by
    rw [← Finset.mul_sum]
    have hsq : ∑ i : Fin n, x i = poly.stepChordSqSum k := rfl
    rw [hsq]
    have hquad := stepChordSqSum_le_of_edgeLength_le_one (E := E) hn hk1 hk2 hedge
    rw [mul_comm _ (n : ℝ)] at hquad
    exact (inv_mul_le_iff₀ hn_pos).mpr hquad
  have hmono_le : f (∑ i : Fin n, (n : ℝ)⁻¹ * x i) ≤ f M := hf_mono havg_mem hM_mem havg_le
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ f M := by
    rw [Finset.mul_sum]
    simpa [smul_eq_mul] using hjensen.trans hmono_le
  exact (inv_mul_le_iff₀ hn_pos).mp hsum_le

include E in
private lemma stepChordSqSum_eq_of_sum_eq {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    {s : Set ℝ} {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ s f) (hf_smono : StrictMonoOn f s)
    (hx_mem : ∀ i : Fin n, dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2 ∈ s)
    (havg_mem : (∑ i : Fin n, (n : ℝ)⁻¹ * dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ∈ s)
    (hM_mem : (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 ∈ s)
    (heq : ∑ i : Fin n, f (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) =
      (n : ℝ) * f ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2)) :
    poly.stepChordSqSum k = (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : Fin n → ℝ := fun i ↦ dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2
  let M : ℝ := (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2
  have hjensen : (∑ i : Fin n, (n : ℝ)⁻¹ • f (x i)) ≤ f (∑ i : Fin n, (n : ℝ)⁻¹ • x i) :=
    hf_conc.le_map_sum (fun _ _ ↦ by positivity) (by simp [hn_pos.ne']) fun i _ ↦ hx_mem i
  have havg_le : ∑ i : Fin n, (n : ℝ)⁻¹ * x i ≤ M := by
    rw [← Finset.mul_sum]
    have hsq : ∑ i : Fin n, x i = poly.stepChordSqSum k := rfl
    rw [hsq]
    have hquad := stepChordSqSum_le_of_edgeLength_le_one (E := E) hn hk1 hk2 hedge
    rw [mul_comm _ (n : ℝ)] at hquad
    exact (inv_mul_le_iff₀ hn_pos).mpr hquad
  have hf_eq : f (∑ i : Fin n, (n : ℝ)⁻¹ * x i) = f M := by
    have h1 : f M = ∑ i : Fin n, (n : ℝ)⁻¹ * f (x i) := by
      rw [← Finset.mul_sum, heq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have h2 : f (∑ i : Fin n, (n : ℝ)⁻¹ * x i) ≤ f M := hf_smono.monotoneOn havg_mem hM_mem havg_le
    linarith [show ∑ i : Fin n, (n : ℝ)⁻¹ * f (x i) ≤ f (∑ i : Fin n, (n : ℝ)⁻¹ * x i) by
      simpa [smul_eq_mul] using hjensen]
  have havg : ∑ i : Fin n, (n : ℝ)⁻¹ * x i = M := (hf_smono.eq_iff_eq havg_mem hM_mem).mp hf_eq
  rw [← Finset.mul_sum] at havg
  have hsq : ∑ i : Fin n, x i = poly.stepChordSqSum k := rfl
  rw [hsq] at havg
  exact ((inv_mul_eq_iff_eq_mul₀ hn_pos.ne').mp havg).trans (mul_comm _ _)

include E in
private lemma stepChordSqSum_eq_of_concaveSumWithBot_eq {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    {g : ℝ → ℝ} (hg_smono : StrictMonoOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g)
    (heq : poly.stepChordConcaveSumWithBot k g =
      (((n : ℝ) * g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) :
        WithBot ℝ)) :
    poly.stepChordSqSum k = (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2
  have hM_pos : 0 < M := luko_ratio_pos (by omega) hk1 hk2
  by_cases hbdd : BddBelow (g '' Set.Ioi 0)
  · rw [stepChordConcaveSumWithBot_eq_coe_extendIoi poly k hbdd, WithBot.coe_inj] at heq
    have heq' : ∑ i : Fin n, extendIoi g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) =
        (n : ℝ) * extendIoi g M := by
      rwa [extendIoi_of_pos g hM_pos]
    exact stepChordSqSum_eq_of_sum_eq (E := E) (by omega) hk1 hk2 hedge
      (concaveOn_extendIoi hg_conc hbdd) (strictMonoOn_extendIoi hg_smono hbdd)
      (fun i ↦ Set.mem_Ici.mpr (sq_nonneg _))
      (Set.mem_Ici.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
      (Set.mem_Ici.mpr hM_pos.le) heq'
  · have hpos_all : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i)) := fun i ↦ by
      by_contra hle
      have hi0 : dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2 = 0 := by
        rw [not_lt.mp hle |> le_antisymm <| dist_nonneg]; norm_num
      rw [stepChordConcaveSumWithBot_eq_bot_of_zero poly k hbdd hi0] at heq
      exact WithBot.bot_ne_coe heq
    rw [stepChordConcaveSumWithBot_eq_coe_of_pos poly k g hpos_all, WithBot.coe_inj] at heq
    exact stepChordSqSum_eq_of_sum_eq (E := E) (by omega) hk1 hk2 hedge hg_conc hg_smono
      (fun i ↦ sq_pos_of_pos (hpos_all i))
      (Finset.sum_pos (fun i _ ↦ mul_pos (inv_pos.mpr hn_pos) (sq_pos_of_pos (hpos_all i)))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
      hM_pos heq

include E in
/-- **Lükő's concave step-chord inequality (guarded in `WithBot ℝ`)**: for `4 ≤ n`,
`1 ≤ k ≤ n / 2`, `∀ i, poly.edgeLength i ≤ 1`, and `g : ℝ → ℝ` increasing and concave on
`(0, ∞)`, `poly.stepChordConcaveSumWithBot k g ≤ n * g ((sin (k * π / n) / sin (π / n)) ^ 2)`. -/
theorem stepChordConcaveSumWithBot_le {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot k g ≤
      (((n : ℝ) * g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) :
        WithBot ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2
  have hM_pos : 0 < M := luko_ratio_pos (by omega) hk1 hk2
  by_cases hbdd : BddBelow (g '' Set.Ioi 0)
  · rw [stepChordConcaveSumWithBot_eq_coe_extendIoi poly k hbdd, WithBot.coe_le_coe,
      ← extendIoi_of_pos g hM_pos]
    exact jensen_avg_le_bound (E := E) (by omega) hk1 hk2 hedge
      (concaveOn_extendIoi hg_conc hbdd) (monotoneOn_extendIoi hg_mono hbdd)
      (fun i ↦ Set.mem_Ici.mpr (sq_nonneg _))
      (Set.mem_Ici.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
      (Set.mem_Ici.mpr hM_pos.le)
  · by_cases hpos_all : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i))
    · rw [stepChordConcaveSumWithBot_eq_coe_of_pos poly k g hpos_all, WithBot.coe_le_coe]
      exact jensen_avg_le_bound (E := E) (by omega) hk1 hk2 hedge hg_conc hg_mono
        (fun i ↦ sq_pos_of_pos (hpos_all i))
        (Finset.sum_pos (fun i _ ↦ mul_pos (inv_pos.mpr hn_pos) (sq_pos_of_pos (hpos_all i)))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        hM_pos
    · push Not at hpos_all
      obtain ⟨i₀, hi₀⟩ := hpos_all
      have hi0_eq : dist (poly i₀) (poly ((finRotate n)^[k] i₀)) ^ 2 = 0 := by
        rw [le_antisymm hi₀ dist_nonneg]; norm_num
      rw [stepChordConcaveSumWithBot_eq_bot_of_zero poly k hbdd hi0_eq]
      exact bot_le

include E in
/-- Real-valued Lükő concave chord inequality under positive `k`-step chord lengths. -/
theorem stepChordConcaveSum_le_of_concaveOn {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    (hpos : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i)))
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ≤
      g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbot := stepChordConcaveSumWithBot_le (E := E) hn hk1 hk2 hedge hg_mono hg_conc
  rw [stepChordConcaveSumWithBot_eq_coe_of_pos poly k g hpos, WithBot.coe_le_coe] at hbot
  exact (inv_mul_le_iff₀ hn_pos).mpr hbot

include E in
/-- **Sharp Lükő Theorem II equality characterization (`5 ≤ n`, `2 ≤ k ≤ n / 2`)**:
for strictly increasing concave `g` on `(0, ∞)`, equality holds iff all edges have length `1` and
`poly` is an isometric image of `Polygon.unitRegular n 0 0`. -/
theorem stepChordConcaveSumWithBot_eq_iff {n k : ℕ} (hn : 5 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon P n} (hedge : ∀ i : Fin n, poly.edgeLength i ≤ 1)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot k g =
        (((n : ℝ) * g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) :
          WithBot ℝ) ↔
      (∀ i : Fin n, poly.edgeLength i = 1) ∧
        ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P, Isometry τ ∧ poly = (unitRegular n 0 0).map τ := by
  let M : ℝ := (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2
  have hM_pos : 0 < M := luko_ratio_pos (by omega) (by omega) hk2
  refine ⟨fun heq ↦ ?_, fun ⟨_, τ, hiso, hmap⟩ ↦ ?_⟩
  · have havg_eq := stepChordSqSum_eq_of_concaveSumWithBot_eq (E := E) (by omega) (by omega) hk2
      hedge hg_mono hg_conc heq
    obtain ⟨he1, τ, hmap⟩ :=
      (stepChordSqSum_eq_iff_exists_affineMap_unitRegular (by omega) hk1 hk2 hedge).mp havg_eq
    have he1' : ∀ i : Fin n, ((unitRegular n 0 0).map τ).edgeLength i = 1 :=
      fun i ↦ hmap ▸ he1 i
    exact ⟨he1, τ, isometry_of_isEquilateral_map_unitRegular hn he1', hmap⟩
  · subst hmap
    have hdist : ∀ i : Fin n,
        dist (((unitRegular n 0 0).map τ) i)
          (((unitRegular n 0 0).map τ) ((finRotate n)^[k] i)) ^ 2 = M := fun i ↦ by
      rw [map_apply, map_apply, hiso.dist_eq, dist_unitRegular_step (by omega) 0 0 k i, div_pow,
        sq_abs, ← div_pow]
    rw [stepChordConcaveSumWithBot_def]
    simp only [hdist, evalIoiWithBot_of_pos g hM_pos, Finset.sum_const, Finset.card_fin,
      ← WithBot.coe_nsmul, nsmul_eq_mul]
    rfl

private lemma sin_two_pi_div_four_ratio_sq :
    (Real.sin ((2 : ℕ) * Real.pi / (4 : ℕ)) / Real.sin (Real.pi / (4 : ℕ))) ^ 2 = 2 := by
  push_cast
  rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.sin_pi_div_four, one_div_div, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma four_two_all_diagonals_pos {poly : Polygon P 4} {g : ℝ → ℝ}
    (hg_sconc : StrictConcaveOn ℝ (Set.Ioi 0) g)
    (havg_eq : poly.stepChordSqSum 2 = 8)
    (heq : poly.stepChordConcaveSumWithBot 2 g = (((4 : ℝ) * g 2 : ℝ) : WithBot ℝ)) :
    ∀ i : Fin 4, 0 < dist (poly i) (poly ((finRotate 4)^[2] i)) ^ 2 := by
  let x : Fin 4 → ℝ := fun i ↦ dist (poly i) (poly ((finRotate 4)^[2] i)) ^ 2
  have hr0 : (finRotate 4)^[2] (0 : Fin 4) = 2 := by decide
  have hr1 : (finRotate 4)^[2] (1 : Fin 4) = 3 := by decide
  have hr2 : (finRotate 4)^[2] (2 : Fin 4) = 0 := by decide
  have hr3 : (finRotate 4)^[2] (3 : Fin 4) = 1 := by decide
  intro i
  by_contra hle
  have hi0 : x i = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
  have hbdd : BddBelow (g '' Set.Ioi 0) := by
    by_contra hnb
    rw [stepChordConcaveSumWithBot_eq_bot_of_zero poly 2 hnb hi0] at heq
    exact WithBot.bot_ne_coe heq
  have hx02 : x 0 = x 2 := by
    change dist (poly 0) (poly ((finRotate 4)^[2] 0)) ^ 2 =
      dist (poly 2) (poly ((finRotate 4)^[2] 2)) ^ 2
    rw [hr0, hr2, dist_comm]
  have hx13 : x 1 = x 3 := by
    change dist (poly 1) (poly ((finRotate 4)^[2] 1)) ^ 2 =
      dist (poly 3) (poly ((finRotate 4)^[2] 3)) ^ 2
    rw [hr1, hr3, dist_comm]
  have hsum8 : x 0 + x 1 + x 2 + x 3 = 8 := by
    simpa [x, stepChordSqSum_def, Fin.sum_univ_four, add_assoc] using havg_eq
  have hsum4 : x 0 + x 1 = 4 := by linarith
  have hx0_or_1 : x 0 = 0 ∨ x 1 = 0 := by
    fin_cases i
    · exact Or.inl hi0
    · exact Or.inr hi0
    · exact Or.inl (hx02.trans hi0)
    · exact Or.inr (hx13.trans hi0)
  have hconc := concaveOn_extendIoi hg_sconc.concaveOn hbdd
  have h13 : (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g 3 < g 2 := by
    have h := hg_sconc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (3 : ℝ) ∈ Set.Ioi 0)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 by norm_num] at h
    simpa [smul_eq_mul] using h
  have h24 : (1 / 2 : ℝ) * g 2 + (1 / 2 : ℝ) * g 4 < g 3 := by
    have h := hg_sconc.2 (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 3 by norm_num] at h
    simpa [smul_eq_mul] using h
  have hc2 : (1 / 2 : ℝ) * sInf (g '' Set.Ioi 0) + (1 / 2 : ℝ) * g 2 ≤ g 1 := by
    have h := hconc.2 (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul, extendIoi_zero, extendIoi_of_pos g (by norm_num : (0 : ℝ) < 2),
      extendIoi_of_pos g (by norm_num : (0 : ℝ) < 1)] using h
  have hc_lt : sInf (g '' Set.Ioi 0) + g 4 < 2 * g 2 := by linarith
  have hext_sum : ∑ j : Fin 4, extendIoi g (x j) = 4 * g 2 := by
    have h1 := stepChordConcaveSumWithBot_eq_coe_extendIoi poly 2 hbdd
    have hx_eq : ∀ j : Fin 4, dist (poly j) (poly ((finRotate 4)^[2] j)) ^ 2 = x j := fun _ ↦ rfl
    simp_rw [hx_eq] at h1
    rw [h1, WithBot.coe_inj] at heq
    exact heq
  rw [Fin.sum_univ_four, ← hx02, ← hx13] at hext_sum
  rcases hx0_or_1 with hx00 | hx10
  · have hx14 : x 1 = 4 := by linarith
    rw [hx00, hx14, extendIoi_zero, extendIoi_of_pos g (by norm_num)] at hext_sum
    linarith
  · have hx04 : x 0 = 4 := by linarith
    rw [hx10, hx04, extendIoi_zero, extendIoi_of_pos g (by norm_num)] at hext_sum
    linarith

private lemma isometry_unitRegular_four_of_diag_eq_two {τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P}
    (he0 : ((unitRegular 4 0 0).map τ).edgeLength 0 = 1)
    (hx0 : dist (((unitRegular 4 0 0).map τ) 0)
      (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] 0)) ^ 2 = 2)
    (hx1 : dist (((unitRegular 4 0 0).map τ) 1)
      (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] 1)) ^ 2 = 2) :
    Isometry τ := by
  let u₀ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let u₁ : E := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hR4 : unitRegularRadius 4 = 1 / Real.sqrt 2 := by
    rw [unitRegularRadius_def, show Real.pi / (4 : ℕ) = Real.pi / 4 by norm_num,
      Real.sin_pi_div_four]
    field_simp
  have hv0 : unitRegular 4 0 0 0 =
      (1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext c; fin_cases c <;> simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply]
  have hv1 : unitRegular 4 0 0 1 =
      (1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    have hc1 : Real.cos (2 * Real.pi / 4) = 0 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hs1 : Real.sin (2 * Real.pi / 4) = 1 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ext c; fin_cases c
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hc1]
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hs1]
  have hv2 : unitRegular 4 0 0 2 =
      (-1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    have hc2 : Real.cos (2 * Real.pi * 2 / 4) = -1 := by
      rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi]
    have hs2 : Real.sin (2 * Real.pi * 2 / 4) = 0 := by
      rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.sin_pi]
    ext c; fin_cases c
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hc2,
        show (Real.sqrt 2)⁻¹ * -1 = -1 / Real.sqrt 2 by ring]
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hs2]
  have hv3 : unitRegular 4 0 0 3 =
      (-1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    have hc3 : Real.cos (2 * Real.pi * 3 / 4) = 0 := by
      rw [show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hs3 : Real.sin (2 * Real.pi * 3 / 4) = -1 := by
      rw [show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    ext c; fin_cases c
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hc3]
    · simp [unitRegular_def, regular_apply, hR4, EuclideanSpace.basisFun_apply, hs3,
        show (Real.sqrt 2)⁻¹ * -1 = -1 / Real.sqrt 2 by ring]
  have hdx0 : dist (((unitRegular 4 0 0).map τ) 0)
      (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] 0)) ^ 2 = 2 * ‖u₀‖ ^ 2 := by
    rw [show (finRotate 4)^[2] (0 : Fin 4) = 2 by decide, dist_comm, dist_eq_norm_vsub E,
      map_apply, map_apply, ← AffineMap.linear_apply_vsub, vsub_eq_sub, hv2, hv0]
    rw [show (-1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
        (1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 =
        (-(Real.sqrt 2)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 by
        rw [← sub_smul]; congr 1
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; linarith,
      map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
      Real.sq_sqrt (by norm_num)]
  have hdx1 : dist (((unitRegular 4 0 0).map τ) 1)
      (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] 1)) ^ 2 = 2 * ‖u₁‖ ^ 2 := by
    rw [show (finRotate 4)^[2] (1 : Fin 4) = 3 by decide, dist_comm, dist_eq_norm_vsub E,
      map_apply, map_apply, ← AffineMap.linear_apply_vsub, vsub_eq_sub, hv3, hv1]
    rw [show (-1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 -
        (1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 =
        (-(Real.sqrt 2)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
        rw [← sub_smul]; congr 1
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; linarith,
      map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
      Real.sq_sqrt (by norm_num)]
  have hu0_sq : ‖u₀‖ ^ 2 = 1 := by linarith
  have hu1_sq : ‖u₁‖ ^ 2 = 1 := by linarith
  have he0_sq : ((unitRegular 4 0 0).map τ).edgeLength 0 ^ 2 = 1 := by rw [he0, one_pow]
  rw [edgeLength_eq_norm_edgeVec, edgeVec_def, show finRotate 4 0 = 1 by decide,
    map_apply, map_apply, ← AffineMap.linear_apply_vsub, vsub_eq_sub, hv1, hv0] at he0_sq
  simp only [map_sub, map_smul, ← real_inner_self_eq_norm_sq] at he0_sq
  rw [show τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0) = u₀ from rfl,
    show τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1) = u₁ from rfl] at he0_sq
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm u₀ u₁,
    hu0_sq, hu1_sq] at he0_sq
  have hsq2 : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hu01 : ⟪u₀, u₁⟫ = 0 := by
    rw [show 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * 1 - 1 / Real.sqrt 2 * ⟪u₀, u₁⟫) -
        1 / Real.sqrt 2 * (1 / Real.sqrt 2 * ⟪u₀, u₁⟫ - 1 / Real.sqrt 2 * 1) =
        (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (2 - 2 * ⟪u₀, u₁⟫) by ring] at he0_sq
    rw [hsq2] at he0_sq
    linarith
  have hu10 : ⟪u₁, u₀⟫ = 0 := (real_inner_comm u₀ u₁).trans hu01
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [dist_eq_norm_vsub E, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
    ← AffineMap.linear_apply_vsub]
  set v : EuclideanSpace ℝ (Fin 2) := p -ᵥ q
  have hv_exp : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply]
  have hnorm_sq : ‖τ.linear v‖ ^ 2 = ‖v‖ ^ 2 := by
    conv_lhs => rw [hv_exp, map_add, map_smul, map_smul]
    change ‖v 0 • u₀ + v 1 • u₁‖ ^ 2 = ‖v‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hu0_sq, hu1_sq, hu01, hu10]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

include E in
/-- **Sharp Lükő Theorem II equality characterization at `n = 4, k = 2`**: for increasing and
*strictly* concave `g` on `(0, ∞)`, equality holds iff all edges have length `1` and `poly` is
an isometric image of `Polygon.unitRegular 4 0 0`. -/
theorem stepChordConcaveSumWithBot_eq_iff_four_two {poly : Polygon P 4}
    (hedge : ∀ i : Fin 4, poly.edgeLength i ≤ 1) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_sconc : StrictConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot 2 g =
        (((4 : ℝ) * g ((Real.sin (2 * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) :
          WithBot ℝ) ↔
      (∀ i : Fin 4, poly.edgeLength i = 1) ∧
        ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] P, Isometry τ ∧ poly = (unitRegular 4 0 0).map τ := by
  have hM2 : (Real.sin (2 * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2 = 2 := by
    simpa using sin_two_pi_div_four_ratio_sq
  have hM2' : (Real.sin ((2 : ℕ) * Real.pi / (4 : ℕ)) / Real.sin (Real.pi / (4 : ℕ))) ^ 2 = 2 :=
    sin_two_pi_div_four_ratio_sq
  have hg_smono : StrictMonoOn g (Set.Ioi 0) := fun a ha b hb hab ↦ by
    refine lt_of_le_of_ne (hg_mono ha hb hab.le) fun heq ↦ ?_
    let c := b + 1
    have hc : c ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by dsimp [c]; linarith [Set.mem_Ioi.mp hb])
    have hac : a ≠ c := by dsimp [c]; linarith
    have hden : 0 < c - a := by dsimp [c]; linarith
    let t₁ : ℝ := (c - b) / (c - a)
    let t₂ : ℝ := (b - a) / (c - a)
    have ht₁ : 0 < t₁ := div_pos (by dsimp [c]; linarith) hden
    have ht₂ : 0 < t₂ := div_pos (by linarith) hden
    have hts : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hden.ne']; ring
    have hcomb : t₁ • a + t₂ • c = b := by
      rw [smul_eq_mul, smul_eq_mul]; dsimp [t₁, t₂]; field_simp [hden.ne']; ring
    have hsc := hg_sconc.2 ha hc hac ht₁ ht₂ hts
    rw [hcomb] at hsc
    simp only [smul_eq_mul] at hsc
    have hbc : g b ≤ g c := hg_mono hb hc (by dsimp [c]; linarith)
    have hge : g b ≤ t₁ * g a + t₂ * g c := by
      calc
        g b = (t₁ + t₂) * g b := by rw [hts, one_mul]
        _ = t₁ * g a + t₂ * g b := by rw [add_mul, heq]
        _ ≤ t₁ * g a + t₂ * g c := by gcongr
    linarith
  rw [hM2]
  refine ⟨fun heq ↦ ?_, fun ⟨_, τ, hiso, hmap⟩ ↦ ?_⟩
  · have hquad_eq : poly.stepChordSqSum 2 =
        (Real.sin ((2 : ℕ) * Real.pi / (4 : ℕ)) / Real.sin (Real.pi / (4 : ℕ))) ^ 2 * (4 : ℕ) :=
      stepChordSqSum_eq_of_concaveSumWithBot_eq (E := E) (by decide : 4 ≤ 4) (by decide : 1 ≤ 2)
        (by decide : 2 ≤ 4 / 2) hedge hg_smono hg_sconc.concaveOn (by rwa [hM2'])
    have havg_eq : poly.stepChordSqSum 2 = 8 := by
      rw [hM2'] at hquad_eq
      norm_num at hquad_eq
      exact hquad_eq
    obtain ⟨he1, τ, hmap⟩ :=
      (stepChordSqSum_eq_iff_exists_affineMap_unitRegular (by decide : 4 ≤ 4)
        (by decide : 2 ≤ 2) (by decide : 2 ≤ 4 / 2) hedge).mp hquad_eq
    subst hmap
    let x : Fin 4 → ℝ := fun i ↦
      dist (((unitRegular 4 0 0).map τ) i)
        (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] i)) ^ 2
    have hpos_all : ∀ i : Fin 4, 0 < x i := four_two_all_diagonals_pos hg_sconc havg_eq heq
    have hcoe : ((unitRegular 4 0 0).map τ).stepChordConcaveSumWithBot 2 g =
        ((∑ i : Fin 4, g (x i) : ℝ) : WithBot ℝ) := by
      rw [stepChordConcaveSumWithBot_def]
      simp_rw [show ∀ i : Fin 4,
          dist (((unitRegular 4 0 0).map τ) i)
            (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] i)) ^ 2 = x i from fun _ ↦ rfl,
        evalIoiWithBot_of_pos g (hpos_all _), WithBot.coe_sum]
    rw [hcoe, WithBot.coe_inj] at heq
    have hsj_eq : (∑ i ∈ (Finset.univ : Finset (Fin 4)), (4 : ℝ)⁻¹ • g (x i)) =
        g (∑ i ∈ (Finset.univ : Finset (Fin 4)), (4 : ℝ)⁻¹ • x i) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, heq]
      change (4 : ℝ)⁻¹ * (4 * g 2) = g ((4 : ℝ)⁻¹ * ((unitRegular 4 0 0).map τ).stepChordSqSum 2)
      rw [havg_eq, show (4 : ℝ)⁻¹ * (4 * g 2) = g 2 by ring,
        show (4 : ℝ)⁻¹ * 8 = 2 by norm_num]
    have hall_eq : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
        x j = ∑ i ∈ (Finset.univ : Finset (Fin 4)), (4 : ℝ)⁻¹ • x i :=
      (hg_sconc.map_sum_eq_iff
        (fun _ _ ↦ (by norm_num : (0 : ℝ) < 4⁻¹)) (by norm_num) (fun i _ ↦ hpos_all i)).mp
        hsj_eq.symm
    have hx_const : ∀ i : Fin 4, x i = 2 := fun i ↦ by
      have h0 : x i = x 0 := by
        rw [hall_eq i (Finset.mem_univ i), hall_eq 0 (Finset.mem_univ 0)]
      have hsum8 : x 0 + x 1 + x 2 + x 3 = 8 := by
        simpa [x, stepChordSqSum_def, Fin.sum_univ_four, add_assoc] using havg_eq
      rw [hall_eq 1 (Finset.mem_univ 1), hall_eq 2 (Finset.mem_univ 2),
        hall_eq 3 (Finset.mem_univ 3), ← hall_eq 0 (Finset.mem_univ 0)] at hsum8
      linarith
    exact ⟨he1, τ, isometry_unitRegular_four_of_diag_eq_two (he1 0) (hx_const 0) (hx_const 1), rfl⟩
  · subst hmap
    have hdist : ∀ i : Fin 4,
        dist (((unitRegular 4 0 0).map τ) i)
          (((unitRegular 4 0 0).map τ) ((finRotate 4)^[2] i)) ^ 2 = 2 := fun i ↦ by
      rw [map_apply, map_apply, hiso.dist_eq, dist_unitRegular_step (by decide) 0 0 2 i, div_pow,
        sq_abs, ← div_pow]
      simpa using sin_two_pi_div_four_ratio_sq
    rw [stepChordConcaveSumWithBot_def]
    simp only [hdist, evalIoiWithBot_of_pos g (by norm_num : (0 : ℝ) < 2), Finset.sum_const,
      Finset.card_fin, ← WithBot.coe_nsmul, nsmul_eq_mul]
    push_cast
    rfl

end LukoConcaveTheorems

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `Polygon.unitRegular 5 0 0` attains exact Lükő quadratic equality at
`k = 2`. -/
theorem stepChordSqSum_unitRegular_five_two :
    (unitRegular 5 0 0).stepChordSqSum 2 =
      (Real.sin ((2 : ℕ) * Real.pi / (5 : ℕ)) / Real.sin (Real.pi / (5 : ℕ))) ^ 2 * (5 : ℕ) :=
  stepChordSqSum_unitRegular (by decide) 0 0 2

/-- Sharpness witness at `n = 4, k = 2`: the unit-edge rational rhombus with vertices
`(0, 0), (1, 0), (8/5, 4/5), (3/5, 4/5)` attains quadratic equality for `g = id` while failing to
be regular. -/
theorem planarUnitRhombus_eq_stepChordSqSum_four_two_and_not_isRegular :
    let rhombus : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      ⟨![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[3 / 5, 4 / 5]]⟩
    (∀ i : Fin 4, rhombus.edgeLength i = 1) ∧
      rhombus.stepChordSqSum 2 =
        (Real.sin ((2 : ℕ) * Real.pi / (4 : ℕ)) / Real.sin (Real.pi / (4 : ℕ))) ^ 2 * (4 : ℕ) ∧
      ¬ rhombus.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  intro rhombus
  have he : ∀ i : Fin 4, rhombus.edgeLength i = 1 := fun i ↦ by
    have hsq : rhombus.edgeLength i ^ 2 = 1 ^ 2 := by
      rw [edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            finRotate_apply, Fin.reduceAdd, rhombus, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          norm_num
    exact (sq_eq_sq₀ (rhombus.edgeLength_nonneg i) zero_le_one).mp hsq
  have hsum : rhombus.stepChordSqSum 2 =
      (Real.sin ((2 : ℕ) * Real.pi / (4 : ℕ)) / Real.sin (Real.pi / (4 : ℕ))) ^ 2 * (4 : ℕ) := by
    rw [sin_two_pi_div_four_ratio_sq, stepChordSqSum_def, Fin.sum_univ_four]
    have hd : ∀ i : Fin 4, dist (rhombus i) (rhombus ((finRotate 4)^[2] i)) ^ 2 =
        ![(16 / 5 : ℝ), 4 / 5, 16 / 5, 4 / 5] i := fun i ↦ by
      fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Nat.iterate, finRotate_apply, Fin.reduceAdd, rhombus, dist_eq_norm,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num
    simp_rw [hd]
    norm_num
  have hnot : ¬ rhombus.IsRegular EuclideanGeometry.stdPlaneOrientation := by
    intro hreg
    have hcosph : rhombus.IsCospherical := by
      rcases isRegular_iff_exists_regular.mp hreg with
        ⟨c, r, θ₀, _, h⟩ | ⟨c, r, θ₀, _, h⟩
      · rw [h]; exact isCospherical_regular 4 c r θ₀
      · rw [← isCospherical_reverse_iff, h]; exact isCospherical_regular 4 c r θ₀
    rw [isCospherical_iff, EuclideanGeometry.cospherical_iff_exists_sphere] at hcosph
    obtain ⟨s, hs⟩ := hcosph
    have h0 : dist (rhombus 0) s.center ^ 2 = s.radius ^ 2 := by
      rw [EuclideanGeometry.mem_sphere.mp (hs (rhombus.apply_mem_vertexSet 0))]
    have h1 : dist (rhombus 1) s.center ^ 2 = s.radius ^ 2 := by
      rw [EuclideanGeometry.mem_sphere.mp (hs (rhombus.apply_mem_vertexSet 1))]
    have h2 : dist (rhombus 2) s.center ^ 2 = s.radius ^ 2 := by
      rw [EuclideanGeometry.mem_sphere.mp (hs (rhombus.apply_mem_vertexSet 2))]
    have h3 : dist (rhombus 3) s.center ^ 2 = s.radius ^ 2 := by
      rw [EuclideanGeometry.mem_sphere.mp (hs (rhombus.apply_mem_vertexSet 3))]
    simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rhombus,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    linarith
  exact ⟨he, hsum, hnot⟩

end Witnesses

end Polygon
