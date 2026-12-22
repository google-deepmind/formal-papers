module

public import PaperLib.Algebra.ClusterScattering.HyperplaneChamber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cone Coboundary Theorem via 1-Parameter Rational Sweep

This module proves the **Cone Coboundary Theorem** (`exists_coboundary_on_cone`): any antisymmetric
1-cochain `ω : Chamber A d → Chamber A d → ℚ` on a finite hyperplane arrangement satisfying the
local `VertexCocycle` vanishing condition around every cone point is an exact coboundary
`φ σ₂ - φ σ₁ = ω σ₁ σ₂` on `InCone A d C`.

The key step is triangle additivity (`triangle_pathSum_eq`), proved by a 1-parameter rational
sweep `q_τ = (1 - τ) q₁ + τ q₂` across finitely many rational critical parameters.

## Main declarations

- `TauCeti.VertexCocycle`, `TauCeti.pathSum_eq_of_vertexCocycle`
- `TauCeti.segSubWalk`, `TauCeti.pathWalls_segSubWalk`, `TauCeti.pathSum_segSubWalk_full`,
  `TauCeti.pathSum_segSubWalk_split`
- `TauCeti.triangle_pathSum_eq`, `TauCeti.exists_coboundary_on_cone`
-/

@[expose] public section

namespace TauCeti

section ChamberCoboundarySection

private theorem sign_transfer_pos {c x y : ℚ} (hc : c ≠ 0) (hx : 0 < x)
    (hsame : (0 < c * y → 0 < c * x) ∧ (c * y < 0 → c * x < 0)) (hy : c * y ≠ 0) : 0 < y := by
  by_contra hle; push Not at hle
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hcx := mul_neg_of_neg_of_pos hc_neg hx
    linarith [hsame.1 (lt_of_le_of_ne (mul_nonneg_of_nonpos_of_nonpos hc_neg.le hle) hy.symm)]
  · have hcx := mul_pos hc_pos hx
    linarith [hsame.2 (lt_of_le_of_ne (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle) hy)]

private theorem sign_transfer_neg {c x y : ℚ} (hc : c ≠ 0) (hx : x < 0)
    (hsame : (0 < c * y → 0 < c * x) ∧ (c * y < 0 → c * x < 0)) (hy : c * y ≠ 0) : y < 0 := by
  by_contra hle; push Not at hle
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hcx := mul_pos_of_neg_of_neg hc_neg hx
    linarith [hsame.2 (lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg hc_neg.le hle) hy)]
  · have hcx := mul_neg_of_pos_of_neg hc_pos hx
    linarith [hsame.1 (lt_of_le_of_ne (mul_nonneg hc_pos.le hle) hy.symm)]

private theorem sign_transfer_pos_fwd {c x y : ℚ} (hc : c ≠ 0) (hx : 0 < x)
    (hsame : (0 < c * x → 0 < c * y) ∧ (c * x < 0 → c * y < 0)) : 0 < y := by
  by_contra hle; push Not at hle
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · linarith [hsame.2 (mul_neg_of_neg_of_pos hc_neg hx),
      mul_nonneg_of_nonpos_of_nonpos hc_neg.le hle]
  · linarith [hsame.1 (mul_pos hc_pos hx), mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle]

private theorem one_lt_of_one_sub_mul_neg {u x : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : 1 - u * x < 0) : 1 < x := by
  have hx : 0 < x := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hu0 hle]
  linarith [mul_lt_mul_of_pos_right hu1 hx]

/-! ### 2. 1-Parameter Rational Sweep and the Cone Coboundary Theorem -/

/-- Local vertex cocycle condition on `InCone A d C`: every closed chamber walk in `C` whose
crossed walls all pass through a common point `v` in `ConeCond C d` has zero `pathSum`. -/
def VertexCocycle {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (ω : Chamber A d → Chamber A d → ℚ) : Prop :=
  ∀ (v : I → ℚ), ConeCond C d v →
    ∀ (σ : Chamber A d) (p : ChamberPath A d C σ σ),
      (∀ a ∈ pathWalls p, dotQ d a v = 0) → pathSum ω p = 0

/-- Two chamber paths whose crossed walls all contain a common cone point `v` have equal `pathSum`
under `VertexCocycle`. -/
theorem pathSum_eq_of_vertexCocycle {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {ω : Chamber A d → Chamber A d → ℚ}
    (hsym : ∀ σ₁ σ₂, ω σ₁ σ₂ = -ω σ₂ σ₁) (hvc : VertexCocycle A d C ω)
    {v : I → ℚ} (hv : ConeCond C d v) {σ₁ σ₂ : Chamber A d}
    (p₁ p₂ : ChamberPath A d C σ₁ σ₂)
    (h₁ : ∀ a ∈ pathWalls p₁, dotQ d a v = 0) (h₂ : ∀ a ∈ pathWalls p₂, dotQ d a v = 0) :
    pathSum ω p₁ = pathSum ω p₂ := by
  have hloop := hvc v hv σ₁ (p₁.append p₂.reverse) fun a ha ↦ by
    rw [pathWalls_append, pathWalls_reverse, List.mem_append, List.mem_reverse] at ha
    exact ha.elim (h₁ a) (h₂ a)
  rw [pathSum_append, pathSum_reverse (fun σ₁ σ₂ _ _ _ _ ↦ hsym σ₂ σ₁)] at hloop; linarith

/-- Transporting the target chamber of a `ChamberPath` preserves `pathSum`. -/
theorem pathSum_eqRec_right {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ σ₂' : Chamber A d}
    (h : σ₂ = σ₂') (p : ChamberPath A d C σ₁ σ₂) :
    pathSum ω (h ▸ p) = pathSum ω p := by cases h; rfl

/-- Transporting the source chamber of a `ChamberPath` preserves `pathSum`. -/
theorem pathSum_eqRec_left {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₁' σ₂ : Chamber A d}
    (h : σ₁ = σ₁') (p : ChamberPath A d C σ₁ σ₂) :
    pathSum ω (h ▸ p) = pathSum ω p := by cases h; rfl

/-- Transporting the source chamber of a `ChamberPath` preserves `pathWalls`. -/
theorem pathWalls_eqRec_left {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₁' σ₂ : Chamber A d}
    (h : σ₁ = σ₁') (p : ChamberPath A d C σ₁ σ₂) :
    pathWalls (h ▸ p) = pathWalls p := by cases h; rfl

/-- Transporting both endpoints of a `ChamberPath` preserves `pathSum`. -/
theorem pathSum_eqRec_both {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₁' σ₂ σ₂' : Chamber A d}
    (h₁ : σ₁ = σ₁') (h₂ : σ₂ = σ₂') (p : ChamberPath A d C σ₁ σ₂) :
    pathSum ω (h₁ ▸ h₂ ▸ p) = pathSum ω p := by cases h₁; cases h₂; rfl

/-- A `ChamberPath` with empty `pathWalls` has identical endpoints and zero `pathSum`. -/
theorem eq_and_pathSum_zero_of_pathWalls_nil {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ : Chamber A d}
    (p : ChamberPath A d C σ₁ σ₂) (h : pathWalls p = []) :
    σ₁ = σ₂ ∧ pathSum ω p = 0 := by
  cases p with
  | nil _ _ => exact ⟨rfl, rfl⟩
  | cons _ _ _ => simp [pathWalls_cons] at h

/-- A `ChamberPath` crossing a single wall has `pathSum` equal to `ω` on its endpoints. -/
theorem pathSum_eq_of_pathWalls_singleton {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ : Chamber A d}
    {a : I → ℕ} (p : ChamberPath A d C σ₁ σ₂) (h : pathWalls p = [a]) :
    pathSum ω p = ω σ₁ σ₂ := by
  cases p with
  | nil _ _ => simp [pathWalls_nil] at h
  | cons _ _ rest =>
    simp only [pathWalls_cons, List.cons.injEq] at h
    obtain ⟨rfl, hsum⟩ := eq_and_pathSum_zero_of_pathWalls_nil ω rest h.2
    simp [pathSum_cons, hsum]

private theorem list_eq_filter_append_filter_of_pairwise {α : Type*} (f : α → ℚ) (c : ℚ) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ f a < f b) → (∀ a ∈ l, f a ≠ c) →
      l = l.filter (fun a ↦ decide (f a < c)) ++ l.filter (fun a ↦ decide (c < f a))
  | [], _, _ => rfl
  | x :: xs, hpw, hne => by
    rw [List.pairwise_cons] at hpw
    have ih := list_eq_filter_append_filter_of_pairwise f c hpw.2
      (fun a ha ↦ hne a (List.mem_cons_of_mem x ha))
    rcases lt_or_gt_of_ne (hne x (List.mem_cons_self ..)) with hlt | hgt
    · simp only [List.filter_cons, hlt, decide_true, ↓reduceIte,
        not_lt.mpr hlt.le, decide_false, Bool.false_eq_true, List.cons_append]
      congr 1
    · have hfl : xs.filter (fun a ↦ decide (f a < c)) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha ↦ by
          simp [not_lt.mpr (lt_trans hgt (hpw.1 a ha)).le]
      have hfr : xs.filter (fun a ↦ decide (c < f a)) = xs :=
        List.filter_eq_self.mpr fun a ha ↦ by simp [lt_trans hgt (hpw.1 a ha)]
      simp only [List.filter_cons, not_lt.mpr hgt.le, decide_false, Bool.false_eq_true,
        ↓reduceIte, hgt, decide_true, hfl, hfr, List.nil_append]

private theorem list_eq_of_mem_iff_of_pairwise_asym {α : Type*} {R : α → α → Prop}
    (hirrefl : ∀ a, ¬R a a) (hasym : ∀ a b, R a b → ¬R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => absurd ((hmem y).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, hmem => absurd ((hmem x).mp (List.mem_cons_self ..)) List.not_mem_nil
  | x :: xs, y :: ys, h1, h2, hmem => by
    rw [List.pairwise_cons] at h1 h2
    have hxy : x = y := by
      by_contra hne
      have hx : x ∈ ys := (List.mem_cons.mp ((hmem x).mp (List.mem_cons_self ..))).resolve_left hne
      have hy : y ∈ xs :=
        (List.mem_cons.mp ((hmem y).mpr (List.mem_cons_self ..))).resolve_left (Ne.symm hne)
      exact hasym x y (h1.1 y hy) (h2.1 x hx)
    subst hxy; congr 1
    refine list_eq_of_mem_iff_of_pairwise_asym hirrefl hasym h1.2 h2.2 fun a ↦ ?_
    by_cases h : a = x
    · subst h
      exact ⟨fun hm ↦ absurd (h1.1 a hm) (hirrefl a), fun hm ↦ absurd (h2.1 a hm) (hirrefl a)⟩
    · simpa [List.mem_cons, h] using hmem a

/-- Sub-walk of a generic straight-line segment `[q₁, q₂]` restricted to `[t₀, t₁] ⊆ [0, 1]`. -/
noncomputable def segSubWalk {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    {t₀ t₁ : ℚ} (ht₀0 : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hp₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (hp₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0) :
    ChamberPath A d C (chamberOfPoint A d hp₀) (chamberOfPoint A d hp₁) :=
  walkSeg A d C q₁ q₂ hc₁ hc₂
    ((segWalls A d q₁ q₂).filter (fun a ↦ decide (t₀ < crossTime d q₁ q₂ a ∧
      crossTime d q₁ q₂ a < t₁)))
    t₀ t₁ ht₀0 ht₀₁ ht₁1 hp₀ hp₁
    (fun a ha ↦ by
      obtain ⟨hmem, hcond⟩ := List.mem_filter.mp ha
      obtain ⟨haA, h0, _⟩ := (mem_segWalls_iff hgen a).mp hmem
      simp only [decide_eq_true_eq] at hcond
      have hdiff : dotQ d a q₁ ≠ dotQ d a q₂ := fun heq ↦ by
        rw [crossTime_def, heq, sub_self, div_zero] at h0; exact lt_irrefl 0 h0
      exact ⟨haA, hcond.1, hcond.2, hdiff⟩)
    ((pairwise_segWalls A d q₁ q₂).filter _)
    (fun a ha t ht0 ht1 hzero ↦ by
      have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := fun h0 ↦ by
        rw [dotQ_seg_eq, h0, mul_zero, sub_zero] at hzero; exact hgen.1 a ha hzero
      have hteq : crossTime d q₁ q₂ a = t := by
        rw [dotQ_seg_eq] at hzero; rw [crossTime_def]; field_simp; linarith
      refine List.mem_filter.mpr
        ⟨(mem_segWalls_iff hgen a).mpr ⟨ha, by linarith, by linarith⟩, by simp [hteq, ht0, ht1]⟩)

/-- The crossed walls of `segSubWalk` are the segment walls with crossing time in `(t₀, t₁)`. -/
theorem pathWalls_segSubWalk {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    {t₀ t₁ : ℚ} (ht₀0 : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hp₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (hp₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0) :
    pathWalls (segSubWalk A d C hgen hc₁ hc₂ ht₀0 ht₀₁ ht₁1 hp₀ hp₁) =
      (segWalls A d q₁ q₂).filter
        (fun a ↦ decide (t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁)) :=
  pathWalls_walkSeg ..

/-- On the full interval `[0, 1]`, `segSubWalk` has the same `pathSum` as `segPath`. -/
theorem pathSum_segSubWalk_full {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (ω : Chamber A d → Chamber A d → ℚ) {q₁ q₂ : I → ℚ}
    (hgen : SegGeneric A d q₁ q₂) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    (hp₀ : ∀ a ∈ A, dotQ d a ((1 - (0 : ℚ)) • q₁ + (0 : ℚ) • q₂) ≠ 0)
    (hp₁ : ∀ a ∈ A, dotQ d a ((1 - (1 : ℚ)) • q₁ + (1 : ℚ) • q₂) ≠ 0) :
    pathSum ω (segSubWalk A d C hgen hc₁ hc₂ le_rfl zero_le_one le_rfl hp₀ hp₁) =
      pathSum ω (segPath A d C hgen hc₁ hc₂) := by
  have hch0 : chamberOfPoint A d hp₀ = chamberOfPoint A d hgen.1 := by ext a ha; simp [ha]
  have hch1 : chamberOfPoint A d hp₁ = chamberOfPoint A d hgen.2.1 := by ext a ha; simp [ha]
  have hwalls : pathWalls (hch0 ▸ hch1 ▸ segSubWalk A d C hgen hc₁ hc₂
      le_rfl zero_le_one le_rfl hp₀ hp₁) = pathWalls (segPath A d C hgen hc₁ hc₂) := by
    rw [pathWalls_eqRec_both, pathWalls_segSubWalk, pathWalls_segPath, List.filter_eq_self]
    intro a ha; have h := (mem_segWalls_iff hgen a).mp ha; simp [h.2.1, h.2.2]
  have heq := pathSum_eq_of_pathWalls_eq ω _ _ hwalls
  rwa [pathSum_eqRec_both] at heq

/-- `pathSum` of `segSubWalk` depends only on the values of its rational endpoint parameters. -/
theorem pathSum_segSubWalk_eq_of_eq {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (ω : Chamber A d → Chamber A d → ℚ) {q₁ q₂ : I → ℚ}
    (hgen : SegGeneric A d q₁ q₂) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    {t₀ t₀' t₁ t₁' : ℚ} (ht₀ : t₀ = t₀') (ht₁ : t₁ = t₁')
    (ht₀0 : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hp₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (hp₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0)
    (ht₀'0 : 0 ≤ t₀') (ht₀'₁ : t₀' ≤ t₁') (ht₁'1 : t₁' ≤ 1)
    (hp₀' : ∀ a ∈ A, dotQ d a ((1 - t₀') • q₁ + t₀' • q₂) ≠ 0)
    (hp₁' : ∀ a ∈ A, dotQ d a ((1 - t₁') • q₁ + t₁' • q₂) ≠ 0) :
    pathSum ω (segSubWalk A d C hgen hc₁ hc₂ ht₀0 ht₀₁ ht₁1 hp₀ hp₁) =
      pathSum ω (segSubWalk A d C hgen hc₁ hc₂ ht₀'0 ht₀'₁ ht₁'1 hp₀' hp₁') := by
  subst ht₀; subst ht₁; rfl

/-- Splitting a generic segment sub-walk at an interior off-wall parameter `tm` adds `pathSum`s. -/
theorem pathSum_segSubWalk_split {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (ω : Chamber A d → Chamber A d → ℚ) {q₁ q₂ : I → ℚ}
    (hgen : SegGeneric A d q₁ q₂) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    {t₀ tm t₁ : ℚ} (ht₀0 : 0 ≤ t₀) (ht₀m : t₀ ≤ tm) (htm₁ : tm ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hp₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (hpm : ∀ a ∈ A, dotQ d a ((1 - tm) • q₁ + tm • q₂) ≠ 0)
    (hp₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0) :
    pathSum ω (segSubWalk A d C hgen hc₁ hc₂ ht₀0 (le_trans ht₀m htm₁) ht₁1 hp₀ hp₁) =
      pathSum ω (segSubWalk A d C hgen hc₁ hc₂ ht₀0 ht₀m (le_trans htm₁ ht₁1) hp₀ hpm) +
      pathSum ω (segSubWalk A d C hgen hc₁ hc₂ (le_trans ht₀0 ht₀m) htm₁ ht₁1 hpm hp₁) := by
  set p := segSubWalk A d C hgen hc₁ hc₂ ht₀0 (le_trans ht₀m htm₁) ht₁1 hp₀ hp₁
  set p₁ := segSubWalk A d C hgen hc₁ hc₂ ht₀0 ht₀m (le_trans htm₁ ht₁1) hp₀ hpm
  set p₂ := segSubWalk A d C hgen hc₁ hc₂ (le_trans ht₀0 ht₀m) htm₁ ht₁1 hpm hp₁
  have hwalls : pathWalls p = pathWalls (p₁.append p₂) := by
    rw [pathWalls_append, pathWalls_segSubWalk, pathWalls_segSubWalk, pathWalls_segSubWalk]
    have hpw := (pairwise_segWalls A d q₁ q₂).filter
      (fun a ↦ decide (t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁))
    have hne : ∀ a ∈ (segWalls A d q₁ q₂).filter
        (fun a ↦ decide (t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁)),
        crossTime d q₁ q₂ a ≠ tm := by
      intro a ha heq
      obtain ⟨haA, h0, _⟩ := (mem_segWalls_iff hgen a).mp (List.mem_filter.mp ha).1
      have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := fun hzero ↦ by
        rw [crossTime_def, hzero, div_zero] at h0; exact lt_irrefl 0 h0
      apply hpm a haA; rw [dotQ_seg_eq, ← heq, crossTime_def]; field_simp; ring
    rw [list_eq_filter_append_filter_of_pairwise (crossTime d q₁ q₂) tm hpw hne]
    congr 1
    · rw [List.filter_filter]
      refine List.filter_congr fun a _ ↦ ?_
      by_cases h2 : crossTime d q₁ q₂ a < tm
      · simp [h2, lt_of_lt_of_le h2 htm₁]
      · simp [h2]
    · rw [List.filter_filter]
      refine List.filter_congr fun a _ ↦ ?_
      by_cases h1 : tm < crossTime d q₁ q₂ a
      · simp [h1, lt_of_le_of_lt ht₀m h1]
      · simp [h1]
  rw [pathSum_eq_of_pathWalls_eq ω p (p₁.append p₂) hwalls, pathSum_append]

private theorem affine_same_sign_of_no_root {c₀ c₁ τ₁ τ₂ : ℚ} (hle : τ₁ ≤ τ₂)
    (hne : ∀ τ, τ₁ ≤ τ → τ ≤ τ₂ → c₀ + τ * c₁ ≠ 0) :
    0 < c₀ + τ₁ * c₁ ↔ 0 < c₀ + τ₂ * c₁ := by
  constructor
  · intro h1; by_contra h2
    have h2lt : c₀ + τ₂ * c₁ < 0 := lt_of_le_of_ne (not_lt.mp h2) (hne τ₂ hle le_rfl)
    have hc1_neg : c₁ < 0 := by nlinarith
    exact hne (-c₀ / c₁) (by rw [le_div_iff_of_neg hc1_neg]; linarith)
      (by rw [div_le_iff_of_neg hc1_neg]; linarith) (by field_simp [hc1_neg.ne]; ring)
  · intro h2; by_contra h1
    have h1lt : c₀ + τ₁ * c₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) (hne τ₁ le_rfl hle)
    have hc1_pos : 0 < c₁ := by nlinarith
    exact hne (-c₀ / c₁) (by rw [le_div_iff₀ hc1_pos]; linarith)
      (by rw [div_le_iff₀ hc1_pos]; linarith) (by field_simp [hc1_pos.ne']; ring)

private theorem segSubWalk_sum_partition {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (ω : Chamber A d → Chamber A d → ℚ) {q₁ q₂ : I → ℚ}
    (hgen : SegGeneric A d q₁ q₂) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) :
    ∀ (r : ℕ) (u : Fin (r + 1) → ℚ)
      (h0 : 0 ≤ u 0) (hmono : ∀ j : Fin r, u j.castSucc ≤ u j.succ) (h1 : u (Fin.last r) ≤ 1)
      (hp : ∀ j : Fin (r + 1), ∀ a ∈ A, dotQ d a ((1 - u j) • q₁ + u j • q₂) ≠ 0),
      pathSum ω (segSubWalk A d C hgen hc₁ hc₂ h0
        (by
          have hle : ∀ k : Fin (r + 1), u 0 ≤ u k := fun k ↦ by
            induction k using Fin.induction with
            | zero => exact le_rfl
            | succ k ih => exact le_trans ih (hmono k)
          exact hle (Fin.last r)) h1 (hp 0) (hp (Fin.last r))) =
        ∑ j : Fin r, pathSum ω (segSubWalk A d C hgen hc₁ hc₂
          (by
            have hle : ∀ k : Fin (r + 1), u 0 ≤ u k := fun k ↦ by
              induction k using Fin.induction with
              | zero => exact le_rfl
              | succ k ih => exact le_trans ih (hmono k)
            exact le_trans h0 (hle j.castSucc))
          (hmono j)
          (by
            have hle : ∀ k : Fin (r + 1), u k ≤ u (Fin.last r) := fun k ↦ by
              induction k using Fin.reverseInduction with
              | last => exact le_rfl
              | cast k ih => exact le_trans (hmono k) ih
            exact le_trans (hle j.succ) h1)
          (hp j.castSucc) (hp j.succ))
  | 0, u, h0, _, h1, hp => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hnil : pathWalls (segSubWalk A d C hgen hc₁ hc₂ h0 le_rfl h1 (hp 0) (hp 0)) = [] := by
      rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
      intro a _; simp only [decide_eq_true_eq, not_and, not_lt]; exact le_of_lt
    exact (eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil).2
  | r + 1, u, h0, hmono, h1, hp => by
    have hle_last : ∀ k : Fin (r + 2), u k ≤ u (Fin.last (r + 1)) := fun k ↦ by
      induction k using Fin.reverseInduction with
      | last => exact le_rfl
      | cast k ih => exact le_trans (hmono k) ih
    have hle_zero : ∀ k : Fin (r + 2), u 0 ≤ u k := fun k ↦ by
      induction k using Fin.induction with
      | zero => exact le_rfl
      | succ k ih => exact le_trans ih (hmono k)
    rw [pathSum_segSubWalk_split A d C ω hgen hc₁ hc₂ h0 (hle_zero (Fin.last r).castSucc)
      (hmono (Fin.last r)) h1 (hp 0) (hp (Fin.last r).castSucc) (hp (Fin.last (r + 1))),
      Fin.sum_univ_castSucc]
    congr 1
    exact segSubWalk_sum_partition A d C ω hgen hc₁ hc₂ r (fun j ↦ u j.castSucc) h0
      (fun j ↦ hmono j.castSucc) (le_trans (hle_last (Fin.last r).castSucc) h1)
      (fun j ↦ hp j.castSucc)

private theorem exists_sep_partition (ts : List ℚ) (hts_pw : ts.Pairwise (· < ·))
    (hts_bounds : ∀ t ∈ ts, 0 < t ∧ t < 1) :
    ∃ u : Fin (ts.length + 1) → ℚ,
      u 0 = 0 ∧
      (∀ j : Fin ts.length, u j.castSucc < ts[j.val] ∧ ts[j.val] < u j.succ) ∧
      (∀ j : Fin ts.length, u j.castSucc < u j.succ) ∧
      (∀ {i j : Fin (ts.length + 1)}, i ≤ j → u i ≤ u j) ∧
      (∀ j : Fin (ts.length + 1), 0 ≤ u j ∧ u j < 1) := by
  let r : ℕ := ts.length
  let u : Fin (r + 1) → ℚ := fun j ↦
    if h0 : j.val = 0 then 0
    else if hr : j.val < r then (ts[j.val - 1]'(by omega) + ts[j.val]'hr) / 2
    else (ts[r - 1]'(by omega) + 1) / 2
  have hu_0 : u 0 = 0 := by simp [u]
  have hu_sep : ∀ j : Fin r, u j.castSucc < ts[j.val] ∧ ts[j.val] < u j.succ := by
    intro j
    have hj_lt : j.val < r := j.isLt
    have hts_j := hts_bounds ts[j.val] (List.getElem_mem hj_lt)
    constructor
    · by_cases h0 : j.val = 0
      · simp only [u, Fin.val_castSucc, h0, ↓reduceDIte]; simpa [h0] using hts_j.1
      · simp only [u, Fin.val_castSucc, h0, ↓reduceDIte, hj_lt]
        linarith [(List.pairwise_iff_getElem.mp hts_pw) (j.val - 1) j.val (by omega) hj_lt
          (by omega)]
    · by_cases hs : j.val + 1 < r
      · simp only [u, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, hs, Nat.add_sub_cancel]
        linarith [(List.pairwise_iff_getElem.mp hts_pw) j.val (j.val + 1) hj_lt hs (by omega)]
      · have heq : j.val = r - 1 := by omega
        simp only [u, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, hs, ← heq]
        linarith
  have hu_mono : ∀ j : Fin r, u j.castSucc < u j.succ :=
    fun j ↦ lt_trans (hu_sep j).1 (hu_sep j).2
  have hu_le : ∀ {i j : Fin (r + 1)}, i ≤ j → u i ≤ u j := by
    intro i j hij
    induction j using Fin.induction with
    | zero => rw [Fin.le_zero_iff.mp hij]
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Fin.le_castSucc_iff.mpr hlt)) (hu_mono k).le
  have hu_bounds : ∀ j : Fin (r + 1), 0 ≤ u j ∧ u j < 1 := by
    intro j
    refine ⟨hu_0 ▸ hu_le (Fin.zero_le j), ?_⟩
    by_cases h0 : j.val = 0
    · simp only [u, h0, ↓reduceDIte]; exact zero_lt_one
    · by_cases hr : j.val < r
      · simp only [u, h0, hr, ↓reduceDIte]
        linarith [(hts_bounds ts[j.val - 1] (List.getElem_mem (by omega))).2,
          (hts_bounds ts[j.val] (List.getElem_mem hr)).2]
      · simp only [u, h0, hr, ↓reduceDIte]
        linarith [(hts_bounds ts[r - 1] (List.getElem_mem (by omega))).2]
  exact ⟨u, hu_0, hu_sep, hu_mono, hu_le, hu_bounds⟩

private theorem exists_sweep_delta {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {q₀ q₁ q₂ : I → ℚ}
    {qτ : ℚ → I → ℚ} (hqτ_def : ∀ τ, qτ τ = (1 - τ) • q₁ + τ • q₂)
    {r : ℕ} (u : Fin (r + 1) → ℚ) (crit : Finset ℚ)
    (τ₀ : ℚ) (hτ₀0 : 0 < τ₀) (hτ₀1 : τ₀ < 1) (εmax : ℚ) (hεmax : 0 < εmax)
    (hp_ne : ∀ j : Fin (r + 1), ∀ a ∈ A, dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) ≠ 0) :
    ∃ δ : ℚ, 0 < δ ∧ δ < εmax ∧ 0 < τ₀ - δ ∧ τ₀ + δ < 1 ∧
      (∀ τ, |τ - τ₀| = δ → τ ∉ crit) ∧
      (∀ (τ : ℚ), |τ - τ₀| = δ → ∀ j : Fin (r + 1), ∀ a ∈ A,
        (0 < dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) →
          0 < dotQ d a ((1 - u j) • q₀ + u j • qτ τ)) ∧
        (dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) < 0 →
          dotQ d a ((1 - u j) • q₀ + u j • qτ τ) < 0)) ∧
      (∀ (τ : ℚ), |τ - τ₀| = δ → ∀ a ∈ A, dotQ d a (qτ τ₀) ≠ 0 →
        (0 < dotQ d a (qτ τ₀) → 0 < dotQ d a (qτ τ)) ∧
        (dotQ d a (qτ τ₀) < 0 → dotQ d a (qτ τ) < 0)) := by
  classical
  let pPt : Fin (r + 1) → ℚ → I → ℚ := fun j τ ↦ (1 - u j) • q₀ + u j • qτ τ
  have hp_val : ∀ j a τ,
      dotQ d a (pPt j τ) = dotQ d a (pPt j τ₀) +
        (τ - τ₀) * (u j * (dotQ d a q₂ - dotQ d a q₁)) := fun j a τ ↦ by
    simp only [pPt, hqτ_def, dotQ_seg_eq]; ring
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := exists_small_pos_for_bounds (Finset.univ ×ˢ A)
    (fun ja : Fin (r + 1) × (I → ℕ) ↦ |dotQ d ja.2 (pPt ja.1 τ₀)|)
    (fun ja ↦ u ja.1 * (dotQ d ja.2 q₂ - dotQ d ja.2 q₁))
    (fun ja hja ↦ abs_pos.mpr (hp_ne ja.1 ja.2 (Finset.mem_product.mp hja).2))
  let Ane : Finset (I → ℕ) := A.filter (fun a ↦ dotQ d a (qτ τ₀) ≠ 0)
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := exists_small_pos_for_bounds Ane
    (fun a ↦ |dotQ d a (qτ τ₀)|) (fun a ↦ dotQ d a q₂ - dotQ d a q₁)
    (fun a ha ↦ abs_pos.mpr (Finset.mem_filter.mp ha).2)
  let critOther : Finset ℚ := crit.erase τ₀
  obtain ⟨δ₃, hδ₃, hbd₃⟩ := exists_small_pos_for_bounds critOther
    (fun τ ↦ |τ - τ₀|) (fun _ ↦ 1)
    (fun τ hτ ↦ abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hτ).1))
  set M := min (min (min εmax (min τ₀ (1 - τ₀))) (min δ₁ δ₂)) δ₃
  set δ : ℚ := M / 2
  have hM_pos : 0 < M :=
    lt_min (lt_min (lt_min hεmax (lt_min hτ₀0 (by linarith))) (lt_min hδ₁ hδ₂)) hδ₃
  have hδ_pos : 0 < δ := half_pos hM_pos
  have hδ_lt_M : δ < M := half_lt_self hM_pos
  have hδ_lt_εmax : δ < εmax := lt_of_lt_of_le hδ_lt_M
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hδ_lt_τ₀ : δ < τ₀ := lt_of_lt_of_le hδ_lt_M
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hδ_lt_1τ₀ : δ < 1 - τ₀ := lt_of_lt_of_le hδ_lt_M
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_lt_of_le hδ_lt_M
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_lt_δ₂ : δ < δ₂ := lt_of_lt_of_le hδ_lt_M
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ_lt_δ₃ : δ < δ₃ := lt_of_lt_of_le hδ_lt_M (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_lt_εmax, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro τ hτ hmem
    have hne : τ ≠ τ₀ := fun heq ↦ by rw [heq, sub_self, abs_zero] at hτ; linarith
    have hb := hbd₃ τ (Finset.mem_erase.mpr ⟨hne, hmem⟩)
    simp only [abs_one, mul_one] at hb; linarith
  · intro τ hτ j a ha
    have hb := hbd₁ (j, a) (Finset.mem_product.mpr ⟨Finset.mem_univ j, ha⟩)
    have hlt : |(τ - τ₀) * (u j * (dotQ d a q₂ - dotQ d a q₁))| < |dotQ d a (pPt j τ₀)| := by
      rw [abs_mul, hτ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ_lt_δ₁.le (abs_nonneg _)) hb
    have hlt := abs_lt.mp hlt; have hv := hp_val j a τ
    exact ⟨fun h ↦ by rw [abs_of_pos h] at hlt; linarith,
      fun h ↦ by rw [abs_of_neg h] at hlt; linarith⟩
  · intro τ hτ a ha hne
    have hb := hbd₂ a (Finset.mem_filter.mpr ⟨ha, hne⟩)
    have hval : dotQ d a (qτ τ) = dotQ d a (qτ τ₀) + (τ - τ₀) * (dotQ d a q₂ - dotQ d a q₁) := by
      simp only [hqτ_def, dotQ_seg_eq]; ring
    have hlt : |(τ - τ₀) * (dotQ d a q₂ - dotQ d a q₁)| < |dotQ d a (qτ τ₀)| := by
      rw [abs_mul, hτ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ_lt_δ₂.le (abs_nonneg _)) hb
    have hlt := abs_lt.mp hlt
    exact ⟨fun h ↦ by rw [abs_of_pos h] at hlt; linarith,
      fun h ↦ by rw [abs_of_neg h] at hlt; linarith⟩

private theorem sweep_subinterval_vanish {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {q₀ : I → ℚ}
    (hq₀ : ∀ a ∈ A, dotQ d a q₀ ≠ 0) {qτ : ℚ → I → ℚ}
    {s : (I → ℕ) → ℚ → ℚ}
    (hdot_seg : ∀ a ∈ A, ∀ t τ,
      dotQ d a ((1 - t) • q₀ + t • qτ τ) = dotQ d a q₀ * (1 - t * s a τ))
    (hcross_eq : ∀ a ∈ A, ∀ τ, crossTime d q₀ (qτ τ) a = (s a τ)⁻¹)
    (hcross_iff : ∀ a ∈ A, ∀ τ,
      (0 < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) ↔ 1 < s a τ)
    {τ₀ τ : ℚ} {ts : List ℚ}
    (hts_mem : ∀ a ∈ A, 1 < s a τ₀ → (s a τ₀)⁻¹ ∈ ts)
    {u : Fin (ts.length + 1) → ℚ}
    (hu_sep : ∀ j : Fin ts.length, u j.castSucc < ts[j.val] ∧ ts[j.val] < u j.succ)
    (hu_le : ∀ {i j : Fin (ts.length + 1)}, i ≤ j → u i ≤ u j)
    (hu_bounds : ∀ j : Fin (ts.length + 1), 0 ≤ u j ∧ u j < 1)
    (hp_ne : ∀ j : Fin (ts.length + 1), ∀ a ∈ A,
      dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) ≠ 0)
    (hp_same : ∀ j : Fin (ts.length + 1), ∀ a ∈ A,
      (0 < dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) →
        0 < dotQ d a ((1 - u j) • q₀ + u j • qτ τ)) ∧
      (dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) < 0 →
        dotQ d a ((1 - u j) • q₀ + u j • qτ τ) < 0))
    (hg : SegGeneric A d q₀ (qτ τ)) (j : Fin ts.length) (a : I → ℕ)
    (ha : a ∈ (segWalls A d q₀ (qτ τ)).filter (fun b ↦
      decide (u j.castSucc < crossTime d q₀ (qτ τ) b ∧
        crossTime d q₀ (qτ τ) b < u j.succ))) :
    dotQ d a ((1 - ts[j.val]) • q₀ + ts[j.val] • qτ τ₀) = 0 := by
  obtain ⟨hmem, hcond⟩ := List.mem_filter.mp ha
  obtain ⟨haA, hcr⟩ := (mem_segWalls_iff hg a).mp hmem
  simp only [decide_eq_true_eq] at hcond
  have hsa_τ : 1 < s a τ := (hcross_iff a haA τ).mp hcr
  rw [hcross_eq a haA τ] at hcond
  have hspos_τ : 0 < s a τ := lt_trans zero_lt_one hsa_τ
  have h1_pos : 0 < 1 - u j.castSucc * s a τ := by
    have : u j.castSucc * s a τ < 1 := by
      rw [← lt_div_iff₀ hspos_τ, one_div]; exact hcond.1
    linarith
  have h2_neg : 1 - u j.succ * s a τ < 0 := by
    have : 1 < u j.succ * s a τ := by
      rw [← div_lt_iff₀ hspos_τ, one_div]; exact hcond.2
    linarith
  have hsign0 : 0 < 1 - u j.castSucc * s a τ₀ ∧ 1 - u j.succ * s a τ₀ < 0 := by
    have hs1 := hp_same j.castSucc a haA
    have hs2 := hp_same j.succ a haA
    have hne1 := hp_ne j.castSucc a haA; have hne2 := hp_ne j.succ a haA
    simp only [hdot_seg a haA] at hs1 hs2 hne1 hne2
    exact ⟨sign_transfer_pos (hq₀ a haA) h1_pos hs1 hne1,
      sign_transfer_neg (hq₀ a haA) h2_neg hs2 hne2⟩
  have huj_succ := hu_bounds j.succ
  have hsa₀ : 1 < s a τ₀ := one_lt_of_one_sub_mul_neg huj_succ.1 huj_succ.2 hsign0.2
  obtain ⟨m, hm, htsm⟩ := List.getElem_of_mem (hts_mem a haA hsa₀)
  have hlo : u j.castSucc < ts[m] := by
    rw [htsm, ← one_div, lt_div_iff₀ (lt_trans zero_lt_one hsa₀)]; linarith
  have hhi : ts[m] < u j.succ := by
    rw [htsm, ← one_div, div_lt_iff₀ (lt_trans zero_lt_one hsa₀)]; linarith
  have hmj : m = j.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (⟨m, hm⟩ : Fin ts.length).succ ≤ j.castSucc := by simp [Fin.le_def]; omega
      linarith [lt_of_lt_of_le (hu_sep ⟨m, hm⟩).2 (hu_le hle)]
    · have hle : j.succ ≤ (⟨m, hm⟩ : Fin ts.length).castSucc := by simp [Fin.le_def]; omega
      linarith [lt_of_le_of_lt (hu_le hle) (hu_sep ⟨m, hm⟩).1]
  have htsj : ts[j.val] = (s a τ₀)⁻¹ := by subst hmj; exact htsm
  rw [hdot_seg a haA ts[j.val] τ₀, htsj, inv_mul_cancel₀ (lt_trans zero_lt_one hsa₀).ne',
    sub_self, mul_zero]

private theorem sweep_tail_no_cross {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {q₀ : I → ℚ}
    (hq₀ : ∀ a ∈ A, dotQ d a q₀ ≠ 0) {qτ : ℚ → I → ℚ}
    {s : (I → ℕ) → ℚ → ℚ}
    (hdot_seg : ∀ a ∈ A, ∀ t τ,
      dotQ d a ((1 - t) • q₀ + t • qτ τ) = dotQ d a q₀ * (1 - t * s a τ))
    (hcross_eq : ∀ a ∈ A, ∀ τ, crossTime d q₀ (qτ τ) a = (s a τ)⁻¹)
    (hcross_iff : ∀ a ∈ A, ∀ τ,
      (0 < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) ↔ 1 < s a τ)
    (hs1_iff : ∀ a ∈ A, ∀ τ, s a τ = 1 ↔ dotQ d a (qτ τ) = 0)
    {τ₀ τ : ℚ} {ts : List ℚ}
    (hts_mem : ∀ a ∈ A, 1 < s a τ₀ → (s a τ₀)⁻¹ ∈ ts)
    {u : Fin (ts.length + 1) → ℚ}
    (hu_sep : ∀ j : Fin ts.length, u j.castSucc < ts[j.val] ∧ ts[j.val] < u j.succ)
    (hu_le : ∀ {i j : Fin (ts.length + 1)}, i ≤ j → u i ≤ u j)
    (hu_bounds : ∀ j : Fin (ts.length + 1), 0 ≤ u j ∧ u j < 1)
    (hp_ne : ∀ a ∈ A, dotQ d a ((1 - u (Fin.last ts.length)) • q₀ +
      u (Fin.last ts.length) • qτ τ₀) ≠ 0)
    (hp_same : ∀ a ∈ A,
      (0 < dotQ d a ((1 - u (Fin.last ts.length)) • q₀ + u (Fin.last ts.length) • qτ τ₀) →
        0 < dotQ d a ((1 - u (Fin.last ts.length)) • q₀ + u (Fin.last ts.length) • qτ τ)) ∧
      (dotQ d a ((1 - u (Fin.last ts.length)) • q₀ + u (Fin.last ts.length) • qτ τ₀) < 0 →
        dotQ d a ((1 - u (Fin.last ts.length)) • q₀ + u (Fin.last ts.length) • qτ τ) < 0))
    (hq_same : ∀ a ∈ A, dotQ d a (qτ τ₀) ≠ 0 →
      (0 < dotQ d a (qτ τ₀) → 0 < dotQ d a (qτ τ)) ∧
      (dotQ d a (qτ τ₀) < 0 → dotQ d a (qτ τ) < 0))
    {a : I → ℕ} (ha : a ∈ A) (hne1 : s a τ₀ ≠ 1) :
    ¬(u (Fin.last ts.length) < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) := by
  rintro ⟨hlo, hhi⟩
  have hsa_τ : 1 < s a τ := (hcross_iff a ha τ).mp
    ⟨lt_of_le_of_lt (hu_bounds (Fin.last ts.length)).1 hlo, hhi⟩
  rw [hcross_eq a ha τ] at hlo
  have h1_pos : 0 < 1 - u (Fin.last ts.length) * s a τ := by
    have : u (Fin.last ts.length) * s a τ < 1 := by
      rw [← lt_div_iff₀ (lt_trans zero_lt_one hsa_τ), one_div]; exact hlo
    linarith
  have h2_neg : 1 - s a τ < 0 := by linarith
  have hq₀_ne : dotQ d a (qτ τ₀) ≠ 0 := fun hz ↦ hne1 ((hs1_iff a ha τ₀).mpr hz)
  have ha0 := hq₀ a ha
  have h1_same : 0 < 1 - u (Fin.last ts.length) * s a τ₀ := by
    have hs1 := hp_same a ha; have hne1' := hp_ne a ha
    simp only [hdot_seg a ha] at hs1 hne1'
    exact sign_transfer_pos ha0 h1_pos hs1 hne1'
  have h2_same : 1 - s a τ₀ < 0 := by
    have h2τ : dotQ d a (qτ τ) = dotQ d a q₀ * (1 - s a τ) := by simpa using hdot_seg a ha 1 τ
    have h2₀ : dotQ d a (qτ τ₀) = dotQ d a q₀ * (1 - s a τ₀) := by simpa using hdot_seg a ha 1 τ₀
    have hs2 := hq_same a ha hq₀_ne
    rw [h2₀, h2τ] at hs2
    exact sign_transfer_neg ha0 h2_neg hs2 (h2₀ ▸ hq₀_ne)
  have hsa₀ : 1 < s a τ₀ := by linarith
  obtain ⟨m, hm, htsm⟩ := List.getElem_of_mem (hts_mem a ha hsa₀)
  have hlt_u : (s a τ₀)⁻¹ < u (Fin.last ts.length) :=
    htsm ▸ lt_of_lt_of_le (hu_sep ⟨m, hm⟩).2 (hu_le (Fin.le_last _))
  have : 1 < u (Fin.last ts.length) * s a τ₀ := by
    rw [← div_lt_iff₀ (lt_trans zero_lt_one hsa₀), one_div]; exact hlt_u
  linarith

private theorem sweep_tail_filter_cases {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {q₀ : I → ℚ}
    (hq₀ : ∀ a ∈ A, dotQ d a q₀ ≠ 0) {qτ : ℚ → I → ℚ}
    {s : (I → ℕ) → ℚ → ℚ}
    (hdot_seg : ∀ a ∈ A, ∀ t τ,
      dotQ d a ((1 - t) • q₀ + t • qτ τ) = dotQ d a q₀ * (1 - t * s a τ))
    (hcross_eq : ∀ a ∈ A, ∀ τ, crossTime d q₀ (qτ τ) a = (s a τ)⁻¹)
    (hcross_iff : ∀ a ∈ A, ∀ τ,
      (0 < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) ↔ 1 < s a τ)
    {τ₀ τ uLast : ℚ} (hu0 : 0 ≤ uLast) (hu1 : uLast < 1)
    {aStar : I → ℕ} (haStar : aStar ∈ A) (hsStar : s aStar τ₀ = 1)
    (huniq : ∀ a ∈ A, s a τ₀ = 1 → a = aStar)
    (htail_no_cross : ∀ a ∈ A, s a τ₀ ≠ 1 →
      ¬(uLast < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1))
    (hp_same : (0 < dotQ d aStar ((1 - uLast) • q₀ + uLast • qτ τ₀) →
        0 < dotQ d aStar ((1 - uLast) • q₀ + uLast • qτ τ)) ∧
      (dotQ d aStar ((1 - uLast) • q₀ + uLast • qτ τ₀) < 0 →
        dotQ d aStar ((1 - uLast) • q₀ + uLast • qτ τ) < 0))
    (hg : SegGeneric A d q₀ (qτ τ)) :
    let ws := (segWalls A d q₀ (qτ τ)).filter
      (fun a ↦ decide (uLast < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1))
    (s aStar τ < 1 → ws = []) ∧ (1 < s aStar τ → ws = [aStar]) := by
  set ws := (segWalls A d q₀ (qτ τ)).filter
    (fun a ↦ decide (uLast < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1))
  constructor
  · intro hlt1
    rw [List.filter_eq_nil_iff]
    intro a ha; simp only [decide_eq_true_eq]
    have haA := ((mem_segWalls_iff hg a).mp ha).1
    by_cases h1 : s a τ₀ = 1
    · have heq := huniq a haA h1; subst heq
      intro ⟨hlo, hhi⟩
      linarith [(hcross_iff a haA τ).mp ⟨lt_of_le_of_lt hu0 hlo, hhi⟩]
    · exact htail_no_cross a haA h1
  · intro hgt1
    refine list_eq_of_mem_iff_of_pairwise_asym
      (R := fun a b ↦ crossTime d q₀ (qτ τ) a < crossTime d q₀ (qτ τ) b)
      (fun _ ↦ lt_irrefl _) (fun _ _ h ↦ lt_asymm h)
      ((pairwise_segWalls A d q₀ (qτ τ)).filter _)
      (List.pairwise_singleton _ _) fun a ↦ ?_
    rw [List.mem_singleton, List.mem_filter, mem_segWalls_iff hg, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨haA, _⟩, hcr⟩
      by_cases h1 : s a τ₀ = 1
      · exact huniq a haA h1
      · exact absurd hcr (htail_no_cross a haA h1)
    · rintro ha_eq; rw [ha_eq]
      have hcr := (hcross_iff aStar haStar τ).mpr hgt1
      refine ⟨⟨haStar, hcr⟩, ?_, hcr.2⟩
      rw [hcross_eq aStar haStar τ]
      have h1_pos0 : 0 < 1 - uLast * s aStar τ₀ := by rw [hsStar, mul_one]; linarith
      have h1_pos : 0 < 1 - uLast * s aStar τ := by
        simp only [hdot_seg aStar haStar] at hp_same
        exact sign_transfer_pos_fwd (hq₀ aStar haStar) h1_pos0 hp_same
      rw [← one_div, lt_div_iff₀ (lt_trans zero_lt_one hgt1)]; linarith

private theorem sweep_jump_at_crit {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    {ω : Chamber A d → Chamber A d → ℚ}
    (hsym : ∀ σ₁ σ₂, ω σ₁ σ₂ = -ω σ₂ σ₁) (hvc : VertexCocycle A d C ω)
    {q₀ q₁ q₂ : I → ℚ}
    (hc₀ : ConeCond C d q₀) (h01 : SegGeneric A d q₀ q₁) (h12 : SegGeneric A d q₁ q₂)
    {qτ : ℚ → I → ℚ} (hqτ_def : ∀ τ, qτ τ = (1 - τ) • q₁ + τ • q₂)
    (hqτ_0 : qτ 0 = q₁) (hqτ_cone : ∀ τ, 0 ≤ τ → τ ≤ 1 → ConeCond C d (qτ τ))
    {sInit sSlope : (I → ℕ) → ℚ} {s : (I → ℕ) → ℚ → ℚ}
    (hs_aff : ∀ a ∈ A, ∀ τ, s a τ = sInit a + τ * sSlope a)
    (hdot_seg : ∀ a ∈ A, ∀ t τ,
      dotQ d a ((1 - t) • q₀ + t • qτ τ) = dotQ d a q₀ * (1 - t * s a τ))
    (hcross_eq : ∀ a ∈ A, ∀ τ, crossTime d q₀ (qτ τ) a = (s a τ)⁻¹)
    (hcross_iff : ∀ a ∈ A, ∀ τ,
      (0 < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) ↔ 1 < s a τ)
    (hgen_iff : ∀ τ, SegGeneric A d q₀ (qτ τ) ↔
      (∀ a ∈ A, s a τ ≠ 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a τ ≠ s b τ))
    (hs1_iff : ∀ a ∈ A, ∀ τ, s a τ = 1 ↔ dotQ d a (qτ τ) = 0)
    (crit : Finset ℚ) (τ₀ : ℚ) (hτ₀0 : 0 < τ₀) (hτ₀1 : τ₀ < 1)
    (εmax : ℚ) (hεmax : 0 < εmax) :
    ∃ δ : ℚ, 0 < δ ∧ δ < εmax ∧ 0 < τ₀ - δ ∧ τ₀ + δ < 1 ∧
      τ₀ - δ ∉ crit ∧ τ₀ + δ ∉ crit ∧
      ∀ (hgenM : SegGeneric A d q₀ (qτ (τ₀ - δ)))
        (hgenP : SegGeneric A d q₀ (qτ (τ₀ + δ)))
        (hcM : ConeCond C d (qτ (τ₀ - δ))) (hcP : ConeCond C d (qτ (τ₀ + δ))),
        ((∀ a ∈ A, s a τ₀ ≠ 1) →
          chamberOfPoint A d hgenM.2.1 = chamberOfPoint A d hgenP.2.1 ∧
          pathSum ω (segPath A d C hgenP hc₀ hcP) = pathSum ω (segPath A d C hgenM hc₀ hcM)) ∧
        ((∃ a ∈ A, s a τ₀ = 1) →
          pathSum ω (segPath A d C hgenP hc₀ hcP) =
            pathSum ω (segPath A d C hgenM hc₀ hcM) +
            ω (chamberOfPoint A d hgenM.2.1) (chamberOfPoint A d hgenP.2.1)) := by
  classical
  let Scross : Finset ℚ := (A.filter (fun a ↦ 1 < s a τ₀)).image (fun a ↦ (s a τ₀)⁻¹)
  let ts : List ℚ := Scross.sort (· ≤ ·)
  have hts_pw : ts.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort Scross (· ≤ ·)
    have hnd : ts.Pairwise (· ≠ ·) := Finset.sort_nodup Scross (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    exact fun i j hi hj hij ↦ lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hts_mem : ∀ a ∈ A, 1 < s a τ₀ → (s a τ₀)⁻¹ ∈ ts := fun a ha hsa ↦
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hsa⟩, rfl⟩)
  have hts_bounds : ∀ t ∈ ts, 0 < t ∧ t < 1 := fun t ht ↦ by
    rcases Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp ht) with ⟨a, ha, rfl⟩
    have hgt : 1 < s a τ₀ := (Finset.mem_filter.mp ha).2
    exact ⟨inv_pos.mpr (lt_trans zero_lt_one hgt), inv_lt_one_of_one_lt₀ hgt⟩
  obtain ⟨u, hu_0, hu_sep, hu_mono, hu_le, hu_bounds⟩ := exists_sep_partition ts hts_pw hts_bounds
  have hu_not_cross : ∀ j : Fin (ts.length + 1), ∀ a ∈ A, 1 - u j * s a τ₀ ≠ 0 := by
    intro j a ha hzero
    have huj := hu_bounds j
    by_cases h0 : u j = 0
    · rw [h0, zero_mul, sub_zero] at hzero; exact one_ne_zero hzero
    · have hsa : 1 < s a τ₀ := by
        have hmul : u j * s a τ₀ = 1 := by linarith
        have hspos : 0 < s a τ₀ := by
          by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos huj.1 hle]
        linarith [mul_lt_mul_of_pos_right huj.2 hspos]
      obtain ⟨m, hm, htsm⟩ := List.getElem_of_mem (hts_mem a ha hsa)
      have hinv : u j = ts[m] := by
        rw [htsm]; field_simp [(lt_trans zero_lt_one hsa).ne']; linarith
      by_cases hjm : j.val ≤ m
      · linarith [lt_of_le_of_lt (hu_le (show j ≤ ⟨m, by omega⟩ from hjm)) (hu_sep ⟨m, hm⟩).1]
      · have hle : (⟨m, hm⟩ : Fin ts.length).succ ≤ j := by simp [Fin.le_def]; omega
        linarith [lt_of_lt_of_le (hu_sep ⟨m, hm⟩).2 (hu_le hle)]
  have hp_ne : ∀ j : Fin (ts.length + 1), ∀ a ∈ A,
      dotQ d a ((1 - u j) • q₀ + u j • qτ τ₀) ≠ 0 := fun j a ha ↦ by
    rw [hdot_seg a ha (u j) τ₀]; exact mul_ne_zero (h01.1 a ha) (hu_not_cross j a ha)
  obtain ⟨δ, hδ_pos, hδ_lt_εmax, hM_pos, hP_lt1, hnot_crit_pm, hp_same, hq_same⟩ :=
    exists_sweep_delta hqτ_def u crit τ₀ hτ₀0 hτ₀1 εmax hεmax hp_ne
  refine ⟨δ, hδ_pos, hδ_lt_εmax, hM_pos, hP_lt1,
    hnot_crit_pm (τ₀ - δ) (by rw [show τ₀ - δ - τ₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]),
    hnot_crit_pm (τ₀ + δ) (by rw [show τ₀ + δ - τ₀ = δ by ring, abs_of_pos hδ_pos]), ?_⟩
  intro hgenM hgenP hcM hcP
  set τM := τ₀ - δ
  set τP := τ₀ + δ
  have hτM_abs : |τM - τ₀| = δ := by rw [show τM - τ₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
  have hτP_abs : |τP - τ₀| = δ := by rw [show τP - τ₀ = δ by ring, abs_of_pos hδ_pos]
  have hpM : ∀ j : Fin (ts.length + 1), ∀ a ∈ A,
      dotQ d a ((1 - u j) • q₀ + u j • qτ τM) ≠ 0 := fun j a ha ↦
    (lt_or_gt_of_ne (hp_ne j a ha)).elim
      (fun h ↦ ((hp_same τM hτM_abs j a ha).2 h).ne)
      (fun h ↦ ((hp_same τM hτM_abs j a ha).1 h).ne')
  have hpP : ∀ j : Fin (ts.length + 1), ∀ a ∈ A,
      dotQ d a ((1 - u j) • q₀ + u j • qτ τP) ≠ 0 := fun j a ha ↦
    (lt_or_gt_of_ne (hp_ne j a ha)).elim
      (fun h ↦ ((hp_same τP hτP_abs j a ha).2 h).ne)
      (fun h ↦ ((hp_same τP hτP_abs j a ha).1 h).ne')
  have hch_eq : ∀ j : Fin (ts.length + 1),
      chamberOfPoint A d (hpM j) = chamberOfPoint A d (hpP j) := by
    intro j; ext a ha
    rw [chamberOfPoint_sign (hpM j) ha, chamberOfPoint_sign (hpP j) ha]
    rcases lt_or_gt_of_ne (hp_ne j a ha) with hlt | hgt
    · simp only [not_lt.mpr ((hp_same τM hτM_abs j a ha).2 hlt).le,
        not_lt.mpr ((hp_same τP hτP_abs j a ha).2 hlt).le]
    · simp only [(hp_same τM hτM_abs j a ha).1 hgt, (hp_same τP hτP_abs j a ha).1 hgt]
  have hsub_eq : ∀ j : Fin ts.length,
      pathSum ω (segSubWalk A d C hgenM hc₀ hcM
        (hu_bounds j.castSucc).1 (hu_mono j).le (hu_bounds j.succ).2.le
        (hpM j.castSucc) (hpM j.succ)) =
      pathSum ω (segSubWalk A d C hgenP hc₀ hcP
        (hu_bounds j.castSucc).1 (hu_mono j).le (hu_bounds j.succ).2.le
        (hpP j.castSucc) (hpP j.succ)) := by
    intro j
    have hts_j := hts_bounds ts[j.val] (List.getElem_mem j.isLt)
    have hv_cone : ConeCond C d ((1 - ts[j.val]) • q₀ + ts[j.val] • qτ τ₀) :=
      coneCond_convex hc₀ (hqτ_cone τ₀ hτ₀0.le hτ₀1.le) hts_j.1.le hts_j.2.le
    set pM := segSubWalk A d C hgenM hc₀ hcM
      (hu_bounds j.castSucc).1 (hu_mono j).le (hu_bounds j.succ).2.le
      (hpM j.castSucc) (hpM j.succ)
    set pP := segSubWalk A d C hgenP hc₀ hcP
      (hu_bounds j.castSucc).1 (hu_mono j).le (hu_bounds j.succ).2.le
      (hpP j.castSucc) (hpP j.succ)
    have heq := pathSum_eq_of_vertexCocycle hsym hvc hv_cone
      (hch_eq j.castSucc ▸ hch_eq j.succ ▸ pM) pP
      (fun a ha ↦ by
        rw [pathWalls_eqRec_both, pathWalls_segSubWalk] at ha
        exact sweep_subinterval_vanish h01.1 hdot_seg hcross_eq hcross_iff hts_mem
          hu_sep hu_le hu_bounds hp_ne (hp_same τM hτM_abs) hgenM j a ha)
      (fun a ha ↦ by
        rw [pathWalls_segSubWalk] at ha
        exact sweep_subinterval_vanish h01.1 hdot_seg hcross_eq hcross_iff hts_mem
          hu_sep hu_le hu_bounds hp_ne (hp_same τP hτP_abs) hgenP j a ha)
    rwa [pathSum_eqRec_both] at heq
  have hp0M : ∀ a ∈ A, dotQ d a ((1 - (0 : ℚ)) • q₀ + (0 : ℚ) • qτ τM) ≠ 0 := by simpa using hgenM.1
  have hp1M : ∀ a ∈ A, dotQ d a ((1 - (1 : ℚ)) • q₀ + (1 : ℚ) • qτ τM) ≠ 0 := by
    simpa using hgenM.2.1
  have hp0P : ∀ a ∈ A, dotQ d a ((1 - (0 : ℚ)) • q₀ + (0 : ℚ) • qτ τP) ≠ 0 := by simpa using hgenP.1
  have hp1P : ∀ a ∈ A, dotQ d a ((1 - (1 : ℚ)) • q₀ + (1 : ℚ) • qτ τP) ≠ 0 := by
    simpa using hgenP.2.1
  have hpuM := hpM (Fin.last ts.length)
  have hpuP := hpP (Fin.last ts.length)
  have hprefix_eq :
      pathSum ω (segSubWalk A d C hgenM hc₀ hcM le_rfl (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le hp0M hpuM) =
      pathSum ω (segSubWalk A d C hgenP hc₀ hcP le_rfl (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le hp0P hpuP) := by
    rw [pathSum_segSubWalk_eq_of_eq A d C ω hgenM hc₀ hcM hu_0.symm rfl
        le_rfl (hu_bounds (Fin.last ts.length)).1 (hu_bounds (Fin.last ts.length)).2.le hp0M hpuM
        (hu_bounds 0).1 (hu_le (Fin.zero_le _)) (hu_bounds (Fin.last ts.length)).2.le
        (hpM 0) hpuM,
      pathSum_segSubWalk_eq_of_eq A d C ω hgenP hc₀ hcP hu_0.symm rfl
        le_rfl (hu_bounds (Fin.last ts.length)).1 (hu_bounds (Fin.last ts.length)).2.le hp0P hpuP
        (hu_bounds 0).1 (hu_le (Fin.zero_le _)) (hu_bounds (Fin.last ts.length)).2.le
        (hpP 0) hpuP,
      segSubWalk_sum_partition A d C ω hgenM hc₀ hcM ts.length u (hu_bounds 0).1
        (fun j ↦ (hu_mono j).le) (hu_bounds (Fin.last ts.length)).2.le hpM,
      segSubWalk_sum_partition A d C ω hgenP hc₀ hcP ts.length u (hu_bounds 0).1
        (fun j ↦ (hu_mono j).le) (hu_bounds (Fin.last ts.length)).2.le hpP]
    exact Finset.sum_congr rfl fun j _ ↦ hsub_eq j
  have htail_ncM : ∀ a ∈ A, s a τ₀ ≠ 1 →
      ¬(u (Fin.last ts.length) < crossTime d q₀ (qτ τM) a ∧ crossTime d q₀ (qτ τM) a < 1) :=
    fun a ha hne1 ↦ sweep_tail_no_cross h01.1 hdot_seg hcross_eq hcross_iff hs1_iff hts_mem
      hu_sep hu_le hu_bounds (hp_ne (Fin.last ts.length))
      (hp_same τM hτM_abs (Fin.last ts.length)) (hq_same τM hτM_abs) ha hne1
  have htail_ncP : ∀ a ∈ A, s a τ₀ ≠ 1 →
      ¬(u (Fin.last ts.length) < crossTime d q₀ (qτ τP) a ∧ crossTime d q₀ (qτ τP) a < 1) :=
    fun a ha hne1 ↦ sweep_tail_no_cross h01.1 hdot_seg hcross_eq hcross_iff hs1_iff hts_mem
      hu_sep hu_le hu_bounds (hp_ne (Fin.last ts.length))
      (hp_same τP hτP_abs (Fin.last ts.length)) (hq_same τP hτP_abs) ha hne1
  have hsplitM : pathSum ω (segPath A d C hgenM hc₀ hcM) =
      pathSum ω (segSubWalk A d C hgenM hc₀ hcM le_rfl (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le hp0M hpuM) +
      pathSum ω (segSubWalk A d C hgenM hc₀ hcM (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le le_rfl hpuM hp1M) := by
    rw [← pathSum_segSubWalk_full A d C ω hgenM hc₀ hcM hp0M hp1M]
    exact pathSum_segSubWalk_split A d C ω hgenM hc₀ hcM le_rfl (hu_bounds (Fin.last ts.length)).1
      (hu_bounds (Fin.last ts.length)).2.le le_rfl hp0M hpuM hp1M
  have hsplitP : pathSum ω (segPath A d C hgenP hc₀ hcP) =
      pathSum ω (segSubWalk A d C hgenP hc₀ hcP le_rfl (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le hp0P hpuP) +
      pathSum ω (segSubWalk A d C hgenP hc₀ hcP (hu_bounds (Fin.last ts.length)).1
        (hu_bounds (Fin.last ts.length)).2.le le_rfl hpuP hp1P) := by
    rw [← pathSum_segSubWalk_full A d C ω hgenP hc₀ hcP hp0P hp1P]
    exact pathSum_segSubWalk_split A d C ω hgenP hc₀ hcP le_rfl (hu_bounds (Fin.last ts.length)).1
      (hu_bounds (Fin.last ts.length)).2.le le_rfl hp0P hpuP hp1P
  have hch1M : chamberOfPoint A d hp1M = chamberOfPoint A d hgenM.2.1 := by ext a ha; simp [ha]
  have hch1P : chamberOfPoint A d hp1P = chamberOfPoint A d hgenP.2.1 := by ext a ha; simp [ha]
  set tailM := segSubWalk A d C hgenM hc₀ hcM (hu_bounds (Fin.last ts.length)).1
    (hu_bounds (Fin.last ts.length)).2.le le_rfl hpuM hp1M
  set tailP := segSubWalk A d C hgenP hc₀ hcP (hu_bounds (Fin.last ts.length)).1
    (hu_bounds (Fin.last ts.length)).2.le le_rfl hpuP hp1P
  constructor
  · intro hno1
    have hnilM : pathWalls tailM = [] := by
      rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
      intro a ha; simp only [decide_eq_true_eq]
      exact htail_ncM a ((mem_segWalls_iff hgenM a).mp ha).1
        (hno1 a ((mem_segWalls_iff hgenM a).mp ha).1)
    have hnilP : pathWalls tailP = [] := by
      rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
      intro a ha; simp only [decide_eq_true_eq]
      exact htail_ncP a ((mem_segWalls_iff hgenP a).mp ha).1
        (hno1 a ((mem_segWalls_iff hgenP a).mp ha).1)
    obtain ⟨heqM, hsumM⟩ := eq_and_pathSum_zero_of_pathWalls_nil ω tailM hnilM
    obtain ⟨heqP, hsumP⟩ := eq_and_pathSum_zero_of_pathWalls_nil ω tailP hnilP
    exact ⟨by rw [← hch1M, ← heqM, hch_eq (Fin.last ts.length), heqP, hch1P],
      by rw [hsplitM, hsplitP, hprefix_eq, hsumM, hsumP]⟩
  · rintro ⟨aStar, haStar, hsStar⟩
    have huniq : ∀ a ∈ A, s a τ₀ = 1 → a = aStar := by
      intro a ha hsa
      have hza := (hs1_iff a ha τ₀).mp hsa; have hzs := (hs1_iff aStar haStar τ₀).mp hsStar
      have hdiff_a : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := fun h0 ↦ by
        simp only [hqτ_def, dotQ_seg_eq] at hza; rw [h0, mul_zero, sub_zero] at hza
        exact h12.1 a ha hza
      have hdiff_s : dotQ d aStar q₁ - dotQ d aStar q₂ ≠ 0 := fun h0 ↦ by
        simp only [hqτ_def, dotQ_seg_eq] at hzs; rw [h0, mul_zero, sub_zero] at hzs
        exact h12.1 aStar haStar hzs
      have hca : crossTime d q₁ q₂ a = τ₀ := by
        simp only [hqτ_def, dotQ_seg_eq] at hza; rw [crossTime_def]; field_simp [hdiff_a]; linarith
      have hcs : crossTime d q₁ q₂ aStar = τ₀ := by
        simp only [hqτ_def, dotQ_seg_eq] at hzs; rw [crossTime_def]; field_simp [hdiff_s]; linarith
      exact crossTime_inj_of_segGeneric h12 ha haStar
        (by rw [hca]; exact ⟨hτ₀0, hτ₀1⟩) (by rw [hcs]; exact ⟨hτ₀0, hτ₀1⟩) (by rw [hca, hcs])
    have hsl_ne : sSlope aStar ≠ 0 := fun hz ↦ by
      have h0 := hs_aff aStar haStar 0; have ht := hs_aff aStar haStar τ₀
      rw [hz, mul_zero, add_zero] at h0 ht
      exact ((hgen_iff 0).mp (by rw [hqτ_0]; exact h01)).1 aStar haStar (by linarith)
    have haStar_val : ∀ τ, s aStar τ = 1 + (τ - τ₀) * sSlope aStar := fun τ ↦ by
      linarith [hs_aff aStar haStar τ, hs_aff aStar haStar τ₀]
    have htlM := sweep_tail_filter_cases h01.1 hdot_seg hcross_eq hcross_iff
      (hu_bounds (Fin.last ts.length)).1 (hu_bounds (Fin.last ts.length)).2
      haStar hsStar huniq htail_ncM (hp_same τM hτM_abs (Fin.last ts.length) aStar haStar) hgenM
    have htlP := sweep_tail_filter_cases h01.1 hdot_seg hcross_eq hcross_iff
      (hu_bounds (Fin.last ts.length)).1 (hu_bounds (Fin.last ts.length)).2
      haStar hsStar huniq htail_ncP (hp_same τP hτP_abs (Fin.last ts.length) aStar haStar) hgenP
    rcases lt_or_gt_of_ne hsl_ne with hsl_neg | hsl_pos
    · have hsM : 1 < s aStar τM := by
        rw [haStar_val τM, show τM - τ₀ = -δ by ring]
        linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hδ_pos) hsl_neg]
      have hsP : s aStar τP < 1 := by
        rw [haStar_val τP, show τP - τ₀ = δ by ring]
        linarith [mul_neg_of_pos_of_neg hδ_pos hsl_neg]
      have hwsM : pathWalls tailM = [aStar] := by rw [pathWalls_segSubWalk]; exact htlM.2 hsM
      have hwsP : pathWalls tailP = [] := by rw [pathWalls_segSubWalk]; exact htlP.1 hsP
      have hsumM := pathSum_eq_of_pathWalls_singleton ω tailM hwsM
      obtain ⟨heqP, hsumP⟩ := eq_and_pathSum_zero_of_pathWalls_nil ω tailP hwsP
      have hu_eq : chamberOfPoint A d hpuM = chamberOfPoint A d hgenP.2.1 := by
        rw [hch_eq (Fin.last ts.length), heqP, hch1P]
      rw [hsplitM, hsplitP, hprefix_eq, hsumM.trans (congrArg₂ ω hu_eq hch1M), hsumP,
        hsym (chamberOfPoint A d hgenM.2.1) (chamberOfPoint A d hgenP.2.1)]; ring
    · have hsM : s aStar τM < 1 := by
        rw [haStar_val τM, show τM - τ₀ = -δ by ring]
        linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ_pos) hsl_pos]
      have hsP : 1 < s aStar τP := by
        rw [haStar_val τP, show τP - τ₀ = δ by ring]
        linarith [mul_pos hδ_pos hsl_pos]
      have hwsM : pathWalls tailM = [] := by rw [pathWalls_segSubWalk]; exact htlM.1 hsM
      have hwsP : pathWalls tailP = [aStar] := by rw [pathWalls_segSubWalk]; exact htlP.2 hsP
      obtain ⟨heqM, hsumM⟩ := eq_and_pathSum_zero_of_pathWalls_nil ω tailM hwsM
      have hsumP := pathSum_eq_of_pathWalls_singleton ω tailP hwsP
      have hu_eq : chamberOfPoint A d hpuP = chamberOfPoint A d hgenM.2.1 := by
        rw [← hch_eq (Fin.last ts.length), heqM, hch1M]
      rw [hsplitM, hsplitP, hprefix_eq, hsumM, hsumP.trans (congrArg₂ ω hu_eq hch1P)]; ring

/-- Triangle additivity of `segPath` sums under the local `VertexCocycle` condition, proved by a
1-parameter rational sweep `q_τ = (1 - τ) q₁ + τ q₂` across finitely many rational critical
parameters. -/
theorem triangle_pathSum_eq {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    {ω : Chamber A d → Chamber A d → ℚ}
    (hsym : ∀ σ₁ σ₂, ω σ₁ σ₂ = -ω σ₂ σ₁) (hvc : VertexCocycle A d C ω)
    {q₀ q₁ q₂ : I → ℚ}
    (hc₀ : ConeCond C d q₀) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    (h01 : SegGeneric A d q₀ q₁) (h02 : SegGeneric A d q₀ q₂) (h12 : SegGeneric A d q₁ q₂) :
    pathSum ω (segPath A d C h02 hc₀ hc₂) =
      pathSum ω (segPath A d C h01 hc₀ hc₁) + pathSum ω (segPath A d C h12 hc₁ hc₂) := by
  classical
  let qτ : ℚ → I → ℚ := fun τ ↦ (1 - τ) • q₁ + τ • q₂
  have hqτ_0 : qτ 0 = q₁ := by simp [qτ]
  have hqτ_1 : qτ 1 = q₂ := by simp [qτ]
  have hqτ_cone : ∀ τ, 0 ≤ τ → τ ≤ 1 → ConeCond C d (qτ τ) :=
    fun τ h0 h1 ↦ coneCond_convex hc₁ hc₂ h0 h1
  let sInit : (I → ℕ) → ℚ := fun a ↦ 1 - dotQ d a q₁ / dotQ d a q₀
  let sSlope : (I → ℕ) → ℚ := fun a ↦ (dotQ d a q₁ - dotQ d a q₂) / dotQ d a q₀
  let s : (I → ℕ) → ℚ → ℚ := fun a τ ↦ 1 - dotQ d a (qτ τ) / dotQ d a q₀
  have hs_aff : ∀ a ∈ A, ∀ τ, s a τ = sInit a + τ * sSlope a := by
    intro a ha τ
    have h0 := h01.1 a ha
    simp only [s, sInit, sSlope, qτ, dotQ_seg_eq]
    field_simp [h0]; ring
  have hdot_seg : ∀ a ∈ A, ∀ t τ,
      dotQ d a ((1 - t) • q₀ + t • qτ τ) = dotQ d a q₀ * (1 - t * s a τ) := by
    intro a ha t τ
    have h0 := h01.1 a ha
    simp only [s, dotQ_seg_eq]
    field_simp [h0]
  have hcross_eq : ∀ a ∈ A, ∀ τ, crossTime d q₀ (qτ τ) a = (s a τ)⁻¹ := by
    intro a ha τ
    have h0 := h01.1 a ha
    rw [crossTime_def]
    by_cases heq : dotQ d a q₀ = dotQ d a (qτ τ)
    · rw [← heq, sub_self, div_zero]
      simp [s, ← heq, div_self h0]
    · have hsub : dotQ d a q₀ - dotQ d a (qτ τ) ≠ 0 := sub_ne_zero.mpr heq
      simp only [s]
      field_simp [h0, hsub]
  have hcross_iff : ∀ a ∈ A, ∀ τ,
      (0 < crossTime d q₀ (qτ τ) a ∧ crossTime d q₀ (qτ τ) a < 1) ↔ 1 < s a τ := by
    intro a ha τ
    rw [hcross_eq a ha τ]
    constructor
    · rintro ⟨hpos, hlt⟩
      have hspos : 0 < s a τ := inv_pos.mp hpos
      exact (inv_lt_one_iff₀.mp hlt).resolve_left (not_le.mpr hspos)
    · intro hgt
      have hspos : 0 < s a τ := lt_trans zero_lt_one hgt
      exact ⟨inv_pos.mpr hspos, inv_lt_one_of_one_lt₀ hgt⟩
  have hgen_iff : ∀ τ, SegGeneric A d q₀ (qτ τ) ↔
      (∀ a ∈ A, s a τ ≠ 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a τ ≠ s b τ) := by
    intro τ
    constructor
    · intro hg
      refine ⟨fun a ha h1 ↦ ?_, fun a ha b hb hne heq ↦ ?_⟩
      · have h0 := h01.1 a ha
        simp only [s] at h1
        have : dotQ d a (qτ τ) = 0 := by
          have : dotQ d a (qτ τ) / dotQ d a q₀ = 0 := by linarith
          exact (div_eq_zero_iff.mp this).resolve_right h0
        exact hg.2.1 a ha this
      · have ha0 := h01.1 a ha
        have hb0 := h01.1 b hb
        simp only [s] at heq
        apply hg.2.2 a ha b hb hne
        have : dotQ d a (qτ τ) / dotQ d a q₀ = dotQ d b (qτ τ) / dotQ d b q₀ := by linarith
        rw [div_eq_div_iff ha0 hb0] at this
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h01.1, fun a ha hzero ↦ h1 a ha (by simp [s, hzero]), fun a ha b hb hne heq ↦ ?_⟩
      apply h2 a ha b hb hne
      have ha0 := h01.1 a ha
      have hb0 := h01.1 b hb
      simp only [s]
      have : dotQ d a (qτ τ) / dotQ d a q₀ = dotQ d b (qτ τ) / dotQ d b q₀ := by
        rw [div_eq_div_iff ha0 hb0]; linarith
      linarith
  have hs1_iff : ∀ a ∈ A, ∀ τ, s a τ = 1 ↔ dotQ d a (qτ τ) = 0 := by
    intro a ha τ
    have h0 := h01.1 a ha
    simp only [s]
    constructor
    · intro h; exact (div_eq_zero_iff.mp (by linarith)).resolve_right h0
    · intro h; simp [h]
  -- Finite set of critical parameters in `(0, 1)`
  let crit1 : Finset ℚ :=
    (A.filter (fun a ↦ sSlope a ≠ 0)).image (fun a ↦ (1 - sInit a) / sSlope a)
  let crit2 : Finset ℚ :=
    ((A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2 ∧ sSlope p.1 ≠ sSlope p.2)).image
      (fun p ↦ (sInit p.2 - sInit p.1) / (sSlope p.1 - sSlope p.2))
  let crit : Finset ℚ := (crit1 ∪ crit2).filter (fun τ ↦ 0 < τ ∧ τ < 1)
  have hnot_crit_gen : ∀ τ, 0 ≤ τ → τ ≤ 1 → τ ∉ crit → SegGeneric A d q₀ (qτ τ) := by
    intro τ h0 h1 hnc
    by_cases hτ0 : τ = 0
    · subst hτ0; rw [hqτ_0]; exact h01
    by_cases hτ1 : τ = 1
    · subst hτ1; rw [hqτ_1]; exact h02
    have h0lt : 0 < τ := lt_of_le_of_ne h0 (Ne.symm hτ0)
    have h1lt : τ < 1 := lt_of_le_of_ne h1 hτ1
    rw [hgen_iff]
    refine ⟨fun a ha hs1 ↦ hnc ?_, fun a ha b hb hne hseq ↦ hnc ?_⟩
    · have h0_ne : s a 0 ≠ 1 := ((hgen_iff 0).mp (by rw [hqτ_0]; exact h01)).1 a ha
      have hsl : sSlope a ≠ 0 := by
        intro hz
        have h' := hs_aff a ha τ
        have h0' := hs_aff a ha 0
        rw [hz, mul_zero, add_zero] at h' h0'
        exact h0_ne (by linarith)
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left crit2
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hsl⟩, ?_⟩), h0lt, h1lt⟩
      have h' := hs_aff a ha τ
      field_simp [hsl]; linarith
    · have h0_ne : s a 0 ≠ s b 0 := ((hgen_iff 0).mp (by rw [hqτ_0]; exact h01)).2 a ha b hb hne
      have hsl : sSlope a ≠ sSlope b := by
        intro hz
        have ha' := hs_aff a ha τ; have hb' := hs_aff b hb τ
        have ha0 := hs_aff a ha 0; have hb0 := hs_aff b hb 0
        rw [hz] at ha'
        simp only [zero_mul, add_zero] at ha0 hb0
        exact h0_ne (by linarith)
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right crit1
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne, hsl⟩, ?_⟩), h0lt, h1lt⟩
      have ha' := hs_aff a ha τ; have hb' := hs_aff b hb τ
      have hsub : sSlope a - sSlope b ≠ 0 := sub_ne_zero.mpr hsl
      field_simp [hsub]; linarith
  -- Lemma A: on a closed interval `[α, β] ⊆ [0, 1]` disjoint from `crit`, `segPath` sum is constant
  have hconst_interval : ∀ {α β : ℚ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
      (hdisj : ∀ τ, α ≤ τ → τ ≤ β → τ ∉ crit),
      (∀ a ∈ A, 0 < dotQ d a (qτ α) ↔ 0 < dotQ d a (qτ β)) ∧
      pathSum ω (segPath A d C (hnot_crit_gen α hα0 (le_trans hαβ hβ1) (hdisj α le_rfl hαβ))
        hc₀ (hqτ_cone α hα0 (le_trans hαβ hβ1))) =
      pathSum ω (segPath A d C (hnot_crit_gen β (le_trans hα0 hαβ) hβ1 (hdisj β hαβ le_rfl))
        hc₀ (hqτ_cone β (le_trans hα0 hαβ) hβ1)) := by
    intro α β hα0 hαβ hβ1 hdisj
    have hgen_α := hnot_crit_gen α hα0 (le_trans hαβ hβ1) (hdisj α le_rfl hαβ)
    have hgen_β := hnot_crit_gen β (le_trans hα0 hαβ) hβ1 (hdisj β hαβ le_rfl)
    have hdot_same : ∀ a ∈ A, 0 < dotQ d a (qτ α) ↔ 0 < dotQ d a (qτ β) := by
      intro a ha
      have haff : ∀ τ, dotQ d a (qτ τ) = dotQ d a q₁ + τ * (dotQ d a q₂ - dotQ d a q₁) := fun τ ↦ by
        simp only [qτ, dotQ_seg_eq]; ring
      rw [haff α, haff β]
      refine affine_same_sign_of_no_root hαβ fun τ h1 h2 ↦ ?_
      rw [← haff τ]
      exact (hnot_crit_gen τ (le_trans hα0 h1) (le_trans h2 hβ1) (hdisj τ h1 h2)).2.1 a ha
    have hs1_same : ∀ a ∈ A, 1 < s a α ↔ 1 < s a β := by
      intro a ha
      have h := affine_same_sign_of_no_root (c₀ := sInit a - 1) (c₁ := sSlope a) hαβ
        fun τ h1 h2 ↦ by
        have hg := (hgen_iff τ).mp (hnot_crit_gen τ (le_trans hα0 h1) (le_trans h2 hβ1)
          (hdisj τ h1 h2))
        have hne := hg.1 a ha
        have ha' := hs_aff a ha τ
        intro hz; exact hne (by linarith)
      have hα' := hs_aff a ha α; have hβ' := hs_aff a ha β
      constructor
      · intro hlt; have := h.mp (by linarith); linarith
      · intro hlt; have := h.mpr (by linarith); linarith
    have hs_order : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (s b α < s a α ↔ s b β < s a β) := by
      intro a ha b hb hne
      have h := affine_same_sign_of_no_root (c₀ := sInit a - sInit b)
        (c₁ := sSlope a - sSlope b) hαβ fun τ h1 h2 ↦ by
          have hg := (hgen_iff τ).mp (hnot_crit_gen τ (le_trans hα0 h1) (le_trans h2 hβ1)
            (hdisj τ h1 h2))
          have hne' := hg.2 a ha b hb hne
          have ha' := hs_aff a ha τ; have hb' := hs_aff b hb τ
          intro hz; exact hne' (by linarith)
      have haα := hs_aff a ha α; have hbα := hs_aff b hb α
      have haβ := hs_aff a ha β; have hbβ := hs_aff b hb β
      constructor
      · intro hlt; have := h.mp (by linarith); linarith
      · intro hlt; have := h.mpr (by linarith); linarith
    refine ⟨hdot_same, ?_⟩
    have hch : chamberOfPoint A d hgen_α.2.1 = chamberOfPoint A d hgen_β.2.1 := by
      ext a ha
      rw [chamberOfPoint_sign hgen_α.2.1 ha, chamberOfPoint_sign hgen_β.2.1 ha]
      simp [hdot_same a ha]
    have hwalls_eq : segWalls A d q₀ (qτ α) = segWalls A d q₀ (qτ β) := by
      have hpw_α := pairwise_segWalls A d q₀ (qτ α)
      have hpw_β := pairwise_segWalls A d q₀ (qτ β)
      have hpw_β' : (segWalls A d q₀ (qτ β)).Pairwise
          (fun a b ↦ crossTime d q₀ (qτ α) a < crossTime d q₀ (qτ α) b) := by
        rw [List.pairwise_iff_getElem] at hpw_β ⊢
        intro i j hi hj hij
        have hlt_β := hpw_β i j hi hj hij
        set a := (segWalls A d q₀ (qτ β))[i]
        set b := (segWalls A d q₀ (qτ β))[j]
        have ha_m := (mem_segWalls_iff hgen_β a).mp (List.getElem_mem hi)
        have hb_m := (mem_segWalls_iff hgen_β b).mp (List.getElem_mem hj)
        have hne : a ≠ b := fun heq ↦ lt_irrefl _ (heq ▸ hlt_β)
        have hsa_β : 1 < s a β := (hcross_iff a ha_m.1 β).mp ha_m.2
        have hsb_β : 1 < s b β := (hcross_iff b hb_m.1 β).mp hb_m.2
        have hsa_α : 1 < s a α := (hs1_same a ha_m.1).mpr hsa_β
        have hsb_α : 1 < s b α := (hs1_same b hb_m.1).mpr hsb_β
        rw [hcross_eq a ha_m.1 β, hcross_eq b hb_m.1 β] at hlt_β
        rw [hcross_eq a ha_m.1 α, hcross_eq b hb_m.1 α]
        have hsb_lt_a_β : s b β < s a β :=
          (inv_lt_inv₀ (lt_trans zero_lt_one hsa_β) (lt_trans zero_lt_one hsb_β)).mp hlt_β
        have hsb_lt_a_α : s b α < s a α := (hs_order a ha_m.1 b hb_m.1 hne).mpr hsb_lt_a_β
        exact (inv_lt_inv₀ (lt_trans zero_lt_one hsa_α) (lt_trans zero_lt_one hsb_α)).mpr hsb_lt_a_α
      refine list_eq_of_mem_iff_of_pairwise_asym
        (R := fun a b ↦ crossTime d q₀ (qτ α) a < crossTime d q₀ (qτ α) b)
        (fun _ ↦ lt_irrefl _) (fun _ _ h ↦ lt_asymm h) hpw_α hpw_β' fun a ↦ ?_
      rw [mem_segWalls_iff hgen_α, mem_segWalls_iff hgen_β]
      constructor
      · rintro ⟨ha, hcr⟩
        exact ⟨ha, (hcross_iff a ha β).mpr ((hs1_same a ha).mp ((hcross_iff a ha α).mp hcr))⟩
      · rintro ⟨ha, hcr⟩
        exact ⟨ha, (hcross_iff a ha α).mpr ((hs1_same a ha).mpr ((hcross_iff a ha β).mp hcr))⟩
    have hEq := pathSum_eq_of_pathWalls_eq ω
      (hch ▸ segPath A d C hgen_α hc₀ (hqτ_cone α hα0 (le_trans hαβ hβ1)))
      (segPath A d C hgen_β hc₀ (hqτ_cone β (le_trans hα0 hαβ) hβ1))
      (by rw [pathWalls_eqRec_right, pathWalls_segPath, pathWalls_segPath, hwalls_eq])
    rwa [pathSum_eqRec_right] at hEq
  -- Lemma B: jump formula across any single parameter `τ₀ ∈ (0, 1)`
  have hjump := fun τ₀ hτ₀0 hτ₀1 εmax hεmax ↦
    sweep_jump_at_crit hsym hvc hc₀ h01 h12 (fun _ ↦ rfl) hqτ_0 hqτ_cone
      hs_aff hdot_seg hcross_eq hcross_iff hgen_iff hs1_iff crit τ₀ hτ₀0 hτ₀1 εmax hεmax
  -- Telescope across critical values by strong induction on `(crit.filter (α < · < β)).card`
  have htelescope : ∀ (n : ℕ) (α β : ℚ) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
      (hα_nc : α ∉ crit) (hβ_nc : β ∉ crit)
      (hcard : (crit.filter (fun τ ↦ α < τ ∧ τ < β)).card = n),
      let hgenα := hnot_crit_gen α hα0 (le_trans hαβ hβ1) hα_nc
      let hgenβ := hnot_crit_gen β (le_trans hα0 hαβ) hβ1 hβ_nc
      pathSum ω (segPath A d C hgenβ hc₀ (hqτ_cone β (le_trans hα0 hαβ) hβ1)) -
        pathSum ω (segPath A d C hgenα hc₀ (hqτ_cone α hα0 (le_trans hαβ hβ1))) =
      pathSum ω (segSubWalk A d C h12 hc₁ hc₂ hα0 hαβ hβ1 hgenα.2.1 hgenβ.2.1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro α β hα0 hαβ hβ1 hα_nc hβ_nc hcard
      set S := crit.filter (fun τ ↦ α < τ ∧ τ < β)
      by_cases hS : S.Nonempty
      · set τ₀ := S.min' hS
        have hτ₀_mem : τ₀ ∈ S := Finset.min'_mem S hS
        have hτ₀_crit : τ₀ ∈ crit := (Finset.mem_filter.mp hτ₀_mem).1
        have hτ₀_ab : α < τ₀ ∧ τ₀ < β := (Finset.mem_filter.mp hτ₀_mem).2
        have hτ₀_01 : 0 < τ₀ ∧ τ₀ < 1 := (Finset.mem_filter.mp hτ₀_crit).2
        have hτ₀_min : ∀ τ ∈ S, τ₀ ≤ τ := fun τ hτ ↦ Finset.min'_le S τ hτ
        -- Choose `εmax > 0` strictly below `τ₀ - α`, `β - τ₀`, and all `τ - τ₀` for `τ ∈ S \ {τ₀}`
        obtain ⟨ε₁, hε₁, hbd_S⟩ := exists_small_pos_for_bounds (S.erase τ₀)
          (fun τ ↦ τ - τ₀) (fun _ ↦ 1) (fun τ hτ ↦ by
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hτ
            have hle := hτ₀_min τ hmem
            linarith [lt_of_le_of_ne hle (Ne.symm hne)])
        set εmax := min (min (τ₀ - α) (β - τ₀)) ε₁
        have hεmax : 0 < εmax := lt_min (lt_min (by linarith) (by linarith)) hε₁
        obtain ⟨δ, hδ, hδ_max, hM0, hP1, hM_nc, hP_nc, hjp⟩ :=
          hjump τ₀ hτ₀_01.1 hτ₀_01.2 εmax hεmax
        set τM := τ₀ - δ
        set τP := τ₀ + δ
        have hαM : α < τM := by
          have : δ < τ₀ - α := lt_of_lt_of_le hδ_max (le_trans (min_le_left _ _) (min_le_left _ _))
          linarith
        have hPβ : τP < β := by
          have : δ < β - τ₀ := lt_of_lt_of_le hδ_max (le_trans (min_le_left _ _) (min_le_right _ _))
          linarith
        have hMP : τM < τP := by linarith
        have hgenα := hnot_crit_gen α hα0 (le_trans hαβ hβ1) hα_nc
        have hgenM := hnot_crit_gen τM hM0.le (by linarith) hM_nc
        have hgenP := hnot_crit_gen τP (by linarith) hP1.le hP_nc
        have hgenβ := hnot_crit_gen β (le_trans hα0 hαβ) hβ1 hβ_nc
        -- Part 1: `[α, τM]` contains no `crit`
        have hdisj1 : ∀ τ, α ≤ τ → τ ≤ τM → τ ∉ crit := by
          intro τ h1 h2 hc
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact hα_nc hc
          · have hmemS : τ ∈ S := Finset.mem_filter.mpr ⟨hc, hlt, by linarith⟩
            linarith [hτ₀_min τ hmemS]
        have hpart1_sum := (hconst_interval hα0 hαM.le (by linarith) hdisj1).2
        have hpart1_walk : pathSum ω (segSubWalk A d C h12 hc₁ hc₂ hα0 hαM.le (by linarith)
            hgenα.2.1 hgenM.2.1) = 0 := by
          have hnil : pathWalls (segSubWalk A d C h12 hc₁ hc₂ hα0 hαM.le (by linarith)
              hgenα.2.1 hgenM.2.1) = [] := by
            rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
            intro a ha
            simp only [decide_eq_true_eq, not_and, not_lt]
            intro hlo
            by_contra hhi; push Not at hhi
            have haA := ((mem_segWalls_iff h12 a).mp ha).1
            have hcr := ((mem_segWalls_iff h12 a).mp ha).2
            have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
              intro hz; rw [crossTime_def, hz, div_zero] at hcr; exact lt_irrefl 0 hcr.1
            set t := crossTime d q₁ q₂ a
            have hzt : dotQ d a (qτ t) = 0 := by
              simp only [qτ, dotQ_seg_eq, t]; rw [crossTime_def]; field_simp [hdiff]; ring
            exact (hnot_crit_gen t (by linarith) (by linarith) (hdisj1 t hlo.le hhi.le)).2.1
              a haA hzt
          exact (eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil).2
        -- Part 2: `[τM, τP]` has unique possible critical value `τ₀`
        have honly_τ₀ : ∀ τ, τM ≤ τ → τ ≤ τP → τ ∈ crit → τ = τ₀ := by
          intro τ h1 h2 hc
          have hmemS : τ ∈ S := Finset.mem_filter.mpr ⟨hc, by linarith, by linarith⟩
          by_contra hne
          have hb := hbd_S τ (Finset.mem_erase.mpr ⟨hne, hmemS⟩)
          simp only [abs_one, mul_one] at hb
          have hδε : δ < ε₁ := lt_of_lt_of_le hδ_max (min_le_right _ _)
          linarith
        have hpart2 :
            pathSum ω (segPath A d C hgenP hc₀ (hqτ_cone τP (by linarith) hP1.le)) -
              pathSum ω (segPath A d C hgenM hc₀ (hqτ_cone τM hM0.le (by linarith))) =
            pathSum ω (segSubWalk A d C h12 hc₁ hc₂ hM0.le hMP.le hP1.le hgenM.2.1 hgenP.2.1) := by
          have hjp' := hjp hgenM hgenP (hqτ_cone τM hM0.le (by linarith))
            (hqτ_cone τP (by linarith) hP1.le)
          by_cases hex : ∃ a ∈ A, s a τ₀ = 1
          · obtain ⟨aStar, haStar, hsStar⟩ := hex
            have hsum_jp := hjp'.2 ⟨aStar, haStar, hsStar⟩
            have hza : dotQ d aStar (qτ τ₀) = 0 := (hs1_iff aStar haStar τ₀).mp hsStar
            have hdiff : dotQ d aStar q₁ - dotQ d aStar q₂ ≠ 0 := by
              intro h0; simp only [qτ, dotQ_seg_eq] at hza; rw [h0, mul_zero, sub_zero] at hza
              exact h12.1 aStar haStar hza
            have hcr_a : crossTime d q₁ q₂ aStar = τ₀ := by
              simp only [qτ, dotQ_seg_eq] at hza; rw [crossTime_def]; field_simp [hdiff]; linarith
            have hws_sng : pathWalls (segSubWalk A d C h12 hc₁ hc₂ hM0.le hMP.le hP1.le
                hgenM.2.1 hgenP.2.1) = [aStar] := by
              rw [pathWalls_segSubWalk]
              refine list_eq_of_mem_iff_of_pairwise_asym
                (R := fun a b ↦ crossTime d q₁ q₂ a < crossTime d q₁ q₂ b)
                (fun _ ↦ lt_irrefl _) (fun _ _ h ↦ lt_asymm h)
                ((pairwise_segWalls A d q₁ q₂).filter _)
                (List.pairwise_singleton _ _) fun a ↦ ?_
              rw [List.mem_singleton, List.mem_filter, mem_segWalls_iff h12, decide_eq_true_eq]
              constructor
              · rintro ⟨⟨haA, hcr⟩, hlo, hhi⟩
                have hd_a : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
                  intro hz; rw [crossTime_def, hz, div_zero] at hcr; exact lt_irrefl 0 hcr.1
                set t := crossTime d q₁ q₂ a
                have hzt : dotQ d a (qτ t) = 0 := by
                  simp only [qτ, dotQ_seg_eq, t]; rw [crossTime_def]; field_simp [hd_a]; ring
                have ht_crit : t ∈ crit := by
                  by_contra hnc
                  exact (hnot_crit_gen t hcr.1.le hcr.2.le hnc).2.1 a haA hzt
                have ht_eq : t = τ₀ := honly_τ₀ t hlo.le hhi.le ht_crit
                exact crossTime_inj_of_segGeneric h12 haA haStar hcr
                  (by rw [hcr_a]; exact hτ₀_01) (by rw [hcr_a]; exact ht_eq)
              · rintro ha_eq
                rw [ha_eq]
                exact ⟨⟨haStar, by rw [hcr_a]; exact hτ₀_01⟩,
                  by rw [hcr_a]; linarith, by rw [hcr_a]; linarith⟩
            rw [pathSum_eq_of_pathWalls_singleton ω _ hws_sng, hsum_jp]; ring
          · push Not at hex
            have hsum_jp := (hjp'.1 hex).2
            have hnil : pathWalls (segSubWalk A d C h12 hc₁ hc₂ hM0.le hMP.le hP1.le
                hgenM.2.1 hgenP.2.1) = [] := by
              rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
              intro a ha
              simp only [decide_eq_true_eq]
              rintro ⟨hlo, hhi⟩
              obtain ⟨haA, hcr⟩ := (mem_segWalls_iff h12 a).mp ha
              have hd_a : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
                intro hz; rw [crossTime_def, hz, div_zero] at hcr; exact lt_irrefl 0 hcr.1
              set t := crossTime d q₁ q₂ a
              have hzt : dotQ d a (qτ t) = 0 := by
                simp only [qτ, dotQ_seg_eq, t]; rw [crossTime_def]; field_simp [hd_a]; ring
              have ht_crit : t ∈ crit := by
                by_contra hnc
                exact (hnot_crit_gen t hcr.1.le hcr.2.le hnc).2.1 a haA hzt
              have ht_eq : t = τ₀ := honly_τ₀ t hlo.le hhi.le ht_crit
              rw [ht_eq] at hzt
              exact hex a haA ((hs1_iff a haA τ₀).mpr hzt)
            rw [(eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil).2, hsum_jp, sub_self]
        -- Part 3: `[τP, β]` has strictly fewer critical points
        set S' := crit.filter (fun τ ↦ τP < τ ∧ τ < β)
        have hS'_sub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hc, by linarith, h2⟩
          · have hmem : τ₀ ∈ S' := heq ▸ hτ₀_mem
            linarith [(Finset.mem_filter.mp hmem).2.1]
        have hcard_lt : S'.card < n := hcard ▸ Finset.card_lt_card hS'_sub
        have hpart3 := ih S'.card hcard_lt τP β (by linarith) hPβ.le hβ1 hP_nc hβ_nc rfl
        have hsp1 := pathSum_segSubWalk_split A d C ω h12 hc₁ hc₂ hα0 hαM.le (by linarith) hβ1
          hgenα.2.1 hgenM.2.1 hgenβ.2.1
        have hsp2 := pathSum_segSubWalk_split A d C ω h12 hc₁ hc₂ hM0.le hMP.le hPβ.le hβ1
          hgenM.2.1 hgenP.2.1 hgenβ.2.1
        linarith
      · -- Base case: no critical values in `(α, β)`
        have hdisj : ∀ τ, α ≤ τ → τ ≤ β → τ ∉ crit := by
          intro τ h1 h2 hc
          rcases eq_or_lt_of_le h1 with rfl | hlt1
          · exact hα_nc hc
          rcases eq_or_lt_of_le h2 with rfl | hlt2
          · exact hβ_nc hc
          exact hS ⟨τ, Finset.mem_filter.mpr ⟨hc, hlt1, hlt2⟩⟩
        have hgenα := hnot_crit_gen α hα0 (le_trans hαβ hβ1) hα_nc
        have hgenβ := hnot_crit_gen β (le_trans hα0 hαβ) hβ1 hβ_nc
        have hconst := (hconst_interval hα0 hαβ hβ1 hdisj).2
        have hnil : pathWalls (segSubWalk A d C h12 hc₁ hc₂ hα0 hαβ hβ1
            hgenα.2.1 hgenβ.2.1) = [] := by
          rw [pathWalls_segSubWalk, List.filter_eq_nil_iff]
          intro a ha
          simp only [decide_eq_true_eq]
          rintro ⟨hlo, hhi⟩
          obtain ⟨haA, hcr⟩ := (mem_segWalls_iff h12 a).mp ha
          have hd_a : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
            intro hz; rw [crossTime_def, hz, div_zero] at hcr; exact lt_irrefl 0 hcr.1
          set t := crossTime d q₁ q₂ a
          have hzt : dotQ d a (qτ t) = 0 := by
            simp only [qτ, dotQ_seg_eq, t]; rw [crossTime_def]; field_simp [hd_a]; ring
          exact (hnot_crit_gen t hcr.1.le hcr.2.le (hdisj t hlo.le hhi.le)).2.1 a haA hzt
        dsimp only
        rw [(eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil).2, hconst, sub_self]
  -- Instantiate `α = 0, β = 1`
  have h0_nc : (0 : ℚ) ∉ crit := fun h ↦ lt_irrefl 0 (Finset.mem_filter.mp h).2.1
  have h1_nc : (1 : ℚ) ∉ crit := fun h ↦ lt_irrefl 1 (Finset.mem_filter.mp h).2.2
  have htel := htelescope _ 0 1 le_rfl zero_le_one le_rfl h0_nc h1_nc rfl
  have hgen0 := hnot_crit_gen 0 le_rfl zero_le_one h0_nc
  have hgen1 := hnot_crit_gen 1 zero_le_one le_rfl h1_nc
  have hseg0 : pathSum ω (segPath A d C hgen0 hc₀ (hqτ_cone 0 le_rfl zero_le_one)) =
      pathSum ω (segPath A d C h01 hc₀ hc₁) := by
    have hch : chamberOfPoint A d hgen0.2.1 = chamberOfPoint A d h01.2.1 := by
      ext a ha; simp [ha, qτ]
    have hws : pathWalls (hch ▸ segPath A d C hgen0 hc₀ (hqτ_cone 0 le_rfl zero_le_one)) =
        pathWalls (segPath A d C h01 hc₀ hc₁) := by
      rw [pathWalls_eqRec_right, pathWalls_segPath, pathWalls_segPath, hqτ_0]
    have heq := pathSum_eq_of_pathWalls_eq ω _ _ hws
    rwa [pathSum_eqRec_right] at heq
  have hseg1 : pathSum ω (segPath A d C hgen1 hc₀ (hqτ_cone 1 zero_le_one le_rfl)) =
      pathSum ω (segPath A d C h02 hc₀ hc₂) := by
    have hch : chamberOfPoint A d hgen1.2.1 = chamberOfPoint A d h02.2.1 := by
      ext a ha; simp [ha, qτ]
    have hws : pathWalls (hch ▸ segPath A d C hgen1 hc₀ (hqτ_cone 1 zero_le_one le_rfl)) =
        pathWalls (segPath A d C h02 hc₀ hc₂) := by
      rw [pathWalls_eqRec_right, pathWalls_segPath, pathWalls_segPath, hqτ_1]
    have heq := pathSum_eq_of_pathWalls_eq ω _ _ hws
    rwa [pathSum_eqRec_right] at heq
  have hfull := pathSum_segSubWalk_full A d C ω h12 hc₁ hc₂ hgen0.2.1 hgen1.2.1
  linarith

/-- Cone Coboundary Theorem: any antisymmetric 1-cochain `ω` satisfying the local `VertexCocycle`
condition on `InCone A d C` admits a global potential `φ : Chamber A d → ℚ` such that
`φ σ₂ - φ σ₁ = ω σ₁ σ₂` across every adjacent pair in `InCone A d C`. -/
theorem exists_coboundary_on_cone {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, IsPrimVec a)
    {ω : Chamber A d → Chamber A d → ℚ}
    (hsym : ∀ σ₁ σ₂, ω σ₁ σ₂ = -ω σ₂ σ₁) (hvc : VertexCocycle A d C ω) :
    ∃ φ : Chamber A d → ℚ, ∀ σ₁ σ₂ : Chamber A d,
      InCone A d C σ₁ → InCone A d C σ₂ → (∃ a, AdjacentSymm A d a σ₁ σ₂) →
      φ σ₂ - φ σ₁ = ω σ₁ σ₂ := by
  classical
  by_cases hne : ∃ σ₀ : Chamber A d, InCone A d C σ₀
  · obtain ⟨σ₀, q₀, hq₀_ch, hq₀_c⟩ := hne
    have hq₀_ne : ∀ a ∈ A, dotQ d a q₀ ≠ 0 := fun a ha ↦ inChamber_ne_zero hq₀_ch ha
    have hpick : ∀ σ : Chamber A d, InCone A d C σ →
        ∃ q : I → ℚ, InChamber A d σ q ∧ ConeCond C d q ∧ SegGeneric A d q₀ q := by
      intro σ hσ
      obtain ⟨q, hq_ch, hq_c, hgen⟩ := exists_segGeneric_perturb_finset hd hA {q₀}
        (fun x hx a ha ↦ by rw [Finset.mem_singleton.mp hx]; exact hq₀_ne a ha) hσ
      exact ⟨q, hq_ch, hq_c, hgen q₀ (Finset.mem_singleton_self q₀)⟩
    let φ : Chamber A d → ℚ := fun σ ↦
      if hσ : InCone A d C σ then
        let spec := Classical.choose_spec (hpick σ hσ)
        pathSum ω (segPath A d C spec.2.2 hq₀_c spec.2.1)
      else 0
    -- Independence of chosen representative point inside `σ`
    have hindep : ∀ {σ : Chamber A d} {q₁ q₂ : I → ℚ}
        (hq₁ : InChamber A d σ q₁) (hq₂ : InChamber A d σ q₂)
        (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
        (h01 : SegGeneric A d q₀ q₁) (h02 : SegGeneric A d q₀ q₂),
        pathSum ω (segPath A d C h01 hq₀_c hc₁) = pathSum ω (segPath A d C h02 hq₀_c hc₂) := by
      intro σ q₁ q₂ hq₁ hq₂ hc₁ hc₂ h01 h02
      obtain ⟨q₃, hq₃, hc₃, hgen3⟩ := exists_segGeneric_perturb_finset hd hA {q₀, q₁, q₂}
        (fun x hx a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq₀_ne a ha
          · exact inChamber_ne_zero hq₁ ha
          · exact inChamber_ne_zero hq₂ ha)
        ⟨q₁, hq₁, hc₁⟩
      have h03 := hgen3 q₀ (by simp)
      have h13 := hgen3 q₁ (by simp)
      have h23 := hgen3 q₂ (by simp)
      have ht1 := triangle_pathSum_eq hsym hvc hq₀_c hc₁ hc₃ h01 h03 h13
      have ht2 := triangle_pathSum_eq hsym hvc hq₀_c hc₂ hc₃ h02 h03 h23
      have hnil13 : pathWalls (segPath A d C h13 hc₁ hc₃) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        obtain ⟨haA, hne_s⟩ := (mem_pathWalls_segPath_iff A d C h13 hc₁ hc₃ a).mp ha
        rw [← eq_chamberOfPoint_of_inChamber hq₁, ← eq_chamberOfPoint_of_inChamber hq₃] at hne_s
        exact hne_s rfl
      have hnil23 : pathWalls (segPath A d C h23 hc₂ hc₃) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        obtain ⟨haA, hne_s⟩ := (mem_pathWalls_segPath_iff A d C h23 hc₂ hc₃ a).mp ha
        rw [← eq_chamberOfPoint_of_inChamber hq₂, ← eq_chamberOfPoint_of_inChamber hq₃] at hne_s
        exact hne_s rfl
      rw [(eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil13).2, add_zero] at ht1
      rw [(eq_and_pathSum_zero_of_pathWalls_nil ω _ hnil23).2, add_zero] at ht2
      linarith
    refine ⟨φ, fun σ₁ σ₂ h₁ h₂ ⟨a, hadj⟩ ↦ ?_⟩
    obtain ⟨q₁, hq₁, hc₁, h01⟩ := hpick σ₁ h₁
    obtain ⟨q₂, hq₂, hc₂, hgen2⟩ := exists_segGeneric_perturb_finset hd hA {q₀, q₁}
      (fun x hx b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hq₀_ne b hb
        · exact inChamber_ne_zero hq₁ hb)
      h₂
    have h02 := hgen2 q₀ (by simp)
    have h12 := hgen2 q₁ (by simp)
    have hφ₁ : φ σ₁ = pathSum ω (segPath A d C h01 hq₀_c hc₁) := by
      simp only [φ, h₁, ↓reduceDIte]
      have spec := Classical.choose_spec (hpick σ₁ h₁)
      exact hindep spec.1 hq₁ spec.2.1 hc₁ spec.2.2 h01
    have hφ₂ : φ σ₂ = pathSum ω (segPath A d C h02 hq₀_c hc₂) := by
      simp only [φ, h₂, ↓reduceDIte]
      have spec := Classical.choose_spec (hpick σ₂ h₂)
      exact hindep spec.1 hq₂ spec.2.1 hc₂ spec.2.2 h02
    have htri := triangle_pathSum_eq hsym hvc hq₀_c hc₁ hc₂ h01 h02 h12
    have hch1 : chamberOfPoint A d h12.1 = σ₁ := (eq_chamberOfPoint_of_inChamber hq₁).symm
    have hch2 : chamberOfPoint A d h12.2.1 = σ₂ := (eq_chamberOfPoint_of_inChamber hq₂).symm
    have hws12 : pathWalls (segPath A d C h12 hc₁ hc₂) = [a] := by
      have hnd := nodup_pathWalls_segPath A d C h12 hc₁ hc₂
      have hmem : ∀ b, b ∈ pathWalls (segPath A d C h12 hc₁ hc₂) ↔ b = a := by
        intro b
        rw [mem_pathWalls_segPath_iff, hch1, hch2]
        constructor
        · rintro ⟨hbA, hne_s⟩
          by_contra hne
          rcases hadj with h | h
          · exact hne_s (h.2.2.2 b hbA hne)
          · exact hne_s (h.2.2.2 b hbA hne).symm
        · rintro rfl
          rcases hadj with h | h
          · exact ⟨h.1, by rw [h.2.1, h.2.2.1]; decide⟩
          · exact ⟨h.1, by rw [h.2.1, h.2.2.1]; decide⟩
      cases hpw : pathWalls (segPath A d C h12 hc₁ hc₂) with
      | nil =>
        have : a ∈ ([] : List (I → ℕ)) := hpw ▸ (hmem a).mpr rfl
        simp at this
      | cons x xs =>
        have hx : x = a := (hmem x).mp (by rw [hpw]; exact List.mem_cons_self ..)
        subst hx
        have hxs : xs = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro y hy
          have hya : y = x := (hmem y).mp (by rw [hpw]; exact List.mem_cons_of_mem x hy)
          subst hya
          rw [hpw, List.nodup_cons] at hnd
          exact hnd.1 hy
        rw [hxs]
    have hsum12 : pathSum ω (segPath A d C h12 hc₁ hc₂) = ω σ₁ σ₂ := by
      rw [pathSum_eq_of_pathWalls_singleton ω (segPath A d C h12 hc₁ hc₂) hws12, hch1, hch2]
    linarith
  · refine ⟨fun _ ↦ 0, fun σ₁ _ h₁ _ _ ↦ absurd ⟨σ₁, h₁⟩ hne⟩

end ChamberCoboundarySection

end TauCeti
