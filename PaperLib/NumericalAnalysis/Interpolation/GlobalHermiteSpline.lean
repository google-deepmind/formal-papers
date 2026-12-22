module

public import PaperLib.NumericalAnalysis.Interpolation.HermiteSpline
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Global Piecewise-Cubic Hermite Splines and Uniqueness

Global assembly, `C¹` regularity, nodal interpolation, global uniqueness, linear isomorphism with
`(Fin (m + 1) → E) × (Fin (m + 1) → E)`, and sharpness witnesses for piecewise-cubic Hermite
splines on strict finite interval subdivisions in a real normed vector space `E`.

## Main declarations

* `HermiteSpline.hasDerivAt_if_le`, `HermiteSpline.deriv_if_le`, `HermiteSpline.contDiff_if_le`.
* `HermiteSpline.hermiteCubicSpline`, `HermiteSpline.hermiteCubicSplineDeriv`,
  `HermiteSpline.hermiteCubicSpline_of_le_first`, `HermiteSpline.hermiteCubicSpline_of_last_lt`,
  `HermiteSpline.hermiteCubicSpline_eq_piece`, `HermiteSpline.contDiff_hermiteCubicSpline`,
  `HermiteSpline.deriv_hermiteCubicSpline_eq_pieceDeriv`,
  `HermiteSpline.derivWithin_hermiteCubicSpline_Icc_eq_pieceDeriv`,
  `HermiteSpline.hermiteCubicSpline_knot`, `HermiteSpline.deriv_hermiteCubicSpline_knot`,
  `HermiteSpline.derivWithin_hermiteCubicSpline_Icc_knot`.
* `HermiteSpline.hermiteCubicSpline_const`, `HermiteSpline.hermiteCubicSpline_affine`,
  `HermiteSpline.IsPiecewiseCubicSplineOn`,
  `HermiteSpline.isPiecewiseCubicSplineOn_hermiteCubicSpline`,
  `HermiteSpline.eqOn_hermiteCubicSpline_of_isPiecewiseCubicSplineOn`,
  `HermiteSpline.hermiteCubicSpline_eq_zero_on_Icc_iff`,
  `HermiteSpline.piecewiseCubicSplineSubmodule`, `HermiteSpline.hermiteCubicSplineEquiv`,
  `HermiteSpline.finrank_piecewiseCubicSplineSubmodule`.
* `HermiteSpline.sharpnessSpline`, `HermiteSpline.not_differentiableAt_deriv_sharpnessSpline_one`,
  `HermiteSpline.not_contDiffOn_two_sharpnessSpline_Icc`,
  `HermiteSpline.sharpnessSpline_right_endpoint_nonuniqueness`.

## References

* Wenqiang Yang, Wenyuan Wu, Robert M. Corless, *Optimal Solution of Linear Ordinary
  Differential Equations by Conjugate Gradient Method*, arXiv:1805.01085 (2018) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

namespace HermiteSpline

private lemma eqOn_extend_subtype_of_eq {E : Type*} [Zero E] {a b : ℝ} {u : Set.Icc a b → E}
    {f : ℝ → E} (huf : ∀ t : Set.Icc a b, u t = f t.val) :
    Set.EqOn (Function.extend Subtype.val u 0) f (Set.Icc a b) := fun r hr ↦ by
  change Function.extend Subtype.val u 0 (⟨r, hr⟩ : Set.Icc a b).val = f r
  rw [Subtype.val_injective.extend_apply, huf ⟨r, hr⟩]

/-! ### 1. Two-Piece Vector-Valued `C¹` Gluing -/

section Gluing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-piece `HasDerivAt` gluing across `c : ℝ` for `C¹` maps with matching value and slope. -/
theorem hasDerivAt_if_le {f g : ℝ → E} {c : ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f c = g c) (hderiv : deriv f c = deriv g c) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ c then f s else g s)
      (if t ≤ c then deriv f t else deriv g t) t := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  rcases lt_trichotomy t c with ht | htc | ht
  · rw [ite_eq_left ht.le]
    exact (hf_diff t).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun _ hs ↦ ite_eq_left (le_of_lt hs))
  · subst htc; rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (deriv f t) (Set.Iic t) t :=
      (hf_diff t).hasDerivAt.hasDerivWithinAt.congr (fun _ hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (deriv f t) (Set.Ici t) t := by
      rw [hderiv]
      refine (hg_diff t).hasDerivAt.hasDerivWithinAt.congr (fun s hs ↦ ?_)
        (by rw [ite_eq_left le_rfl, hval])
      rcases eq_or_lt_of_le hs with hst | hts
      · rw [← hst, ite_eq_left le_rfl, hval]
      · exact ite_eq_right (not_le.mpr hts)
    have hU := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
  · rw [ite_eq_right (not_le.mpr ht)]
    exact (hg_diff t).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hs ↦ ite_eq_right (not_le.mpr hs))

/-- Pointwise derivative of a `C¹` two-piece gluing `t ↦ if t ≤ c then f t else g t`. -/
theorem deriv_if_le {f g : ℝ → E} {c : ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f c = g c) (hderiv : deriv f c = deriv g c) (t : ℝ) :
    deriv (fun s ↦ if s ≤ c then f s else g s) t = if t ≤ c then deriv f t else deriv g t :=
  (hasDerivAt_if_le hf hg hval hderiv t).deriv

/-- **Two-piece vector-valued `C¹` gluing**: if `f, g : ℝ → E` are `C¹` on `ℝ` and satisfy
`f c = g c` and `deriv f c = deriv g c`, then `t ↦ if t ≤ c then f t else g t` is `C¹`. -/
theorem contDiff_if_le {f g : ℝ → E} {c : ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f c = g c) (hderiv : deriv f c = deriv g c) :
    ContDiff ℝ 1 (fun t ↦ if t ≤ c then f t else g t) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_if_le hf hg hval hderiv t).differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ if t ≤ c then f t else g t) =
      fun t ↦ if t ≤ c then deriv f t else deriv g t from
    funext fun t ↦ deriv_if_le hf hg hval hderiv t]
  refine hf.continuous_deriv_one.if (fun t ht ↦ ?_) hg.continuous_deriv_one
  have htc : t = c := by change t ∈ frontier (Set.Iic c) at ht; simpa [frontier_Iic] using ht
  exact htc ▸ hderiv

end Gluing

/-! ### 2. Global Hermite Cubic Spline and Derivative Profile -/

section GlobalSpline
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def hermiteCubicSplineAux :
    {m : ℕ} → (Fin (m + 1) → ℝ) → (Fin (m + 1) → E) → (Fin (m + 1) → E) → ℝ → E
  | 0, s, x, dx, t => x 0 + (t - s 0) • dx 0
  | m + 1, s, x, dx, t =>
    let lastCast : Fin (m + 2) := (Fin.last m).castSucc
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    if t ≤ s lastCast then
      hermiteCubicSplineAux (s ∘ Fin.castSucc) (x ∘ Fin.castSucc) (dx ∘ Fin.castSucc) t
    else if t ≤ s lastIdx then
      hermiteCubicPiece (s lastCast) (s lastIdx)
        (x lastCast) (dx lastCast) (x lastIdx) (dx lastIdx) t
    else x lastIdx + (t - s lastIdx) • dx lastIdx

private def hermiteCubicSplineDerivAux :
    {m : ℕ} → (Fin (m + 1) → ℝ) → (Fin (m + 1) → E) → (Fin (m + 1) → E) → ℝ → E
  | 0, _, _, dx, _ => dx 0
  | m + 1, s, x, dx, t =>
    let lastCast : Fin (m + 2) := (Fin.last m).castSucc
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    if t ≤ s lastCast then
      hermiteCubicSplineDerivAux (s ∘ Fin.castSucc) (x ∘ Fin.castSucc) (dx ∘ Fin.castSucc) t
    else if t ≤ s lastIdx then
      hermiteCubicPieceDeriv (s lastCast) (s lastIdx)
        (x lastCast) (dx lastCast) (x lastIdx) (dx lastIdx) t
    else dx lastIdx

/-- **Global piecewise-cubic Hermite spline** associated with knots `s : Fin (m + 1) → ℝ`, nodal
values `x : Fin (m + 1) → E`, and nodal slopes `dx : Fin (m + 1) → E`. -/
def hermiteCubicSpline {m : ℕ} (s : Fin (m + 1) → ℝ) (x dx : Fin (m + 1) → E) (t : ℝ) : E :=
  if t ≤ s 0 then x 0 + (t - s 0) • dx 0
  else if s (Fin.last m) < t then x (Fin.last m) + (t - s (Fin.last m)) • dx (Fin.last m)
  else hermiteCubicSplineAux s x dx t

/-- **Global analytic derivative profile** of `hermiteCubicSpline`. -/
def hermiteCubicSplineDeriv {m : ℕ} (s : Fin (m + 1) → ℝ) (x dx : Fin (m + 1) → E) (t : ℝ) : E :=
  if t ≤ s 0 then dx 0
  else if s (Fin.last m) < t then dx (Fin.last m)
  else hermiteCubicSplineDerivAux s x dx t

private lemma hermiteCubicSplineAux_of_le_first {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) (x dx : Fin (m + 1) → E) {t : ℝ} (ht : t ≤ s 0) :
    hermiteCubicSplineAux s x dx t = x 0 + (t - s 0) • dx 0 ∧
      hermiteCubicSplineDerivAux s x dx t = dx 0 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hle : t ≤ s (Fin.last m).castSucc := ht.trans (hs (Fin.zero_le _))
    rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_left hle, ite_eq_left hle]
    exact ih (hs.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
      (x ∘ Fin.castSucc) (dx ∘ Fin.castSucc) ht

private lemma hermiteCubicSplineAux_of_last_lt {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) (x dx : Fin (m + 1) → E) {t : ℝ} (ht : s (Fin.last m) < t) :
    hermiteCubicSplineAux s x dx t =
        x (Fin.last m) + (t - s (Fin.last m)) • dx (Fin.last m) ∧
      hermiteCubicSplineDerivAux s x dx t = dx (Fin.last m) := by
  cases m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m =>
    have h1 : ¬ t ≤ s (Fin.last m).castSucc := not_le.mpr
      ((hs (Fin.castSucc_le_succ (Fin.last m))).trans_lt (by simpa only [Fin.succ_last] using ht))
    have h2 : ¬ t ≤ s (Fin.last (m + 1)) := not_le.mpr ht
    rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h1, ite_eq_right h2]
    exact ⟨rfl, rfl⟩

private lemma hermiteCubicSpline_eq_aux {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : Monotone s)
    (x dx : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSpline s x dx t = hermiteCubicSplineAux s x dx t ∧
      hermiteCubicSplineDeriv s x dx t = hermiteCubicSplineDerivAux s x dx t := by
  rw [hermiteCubicSpline, hermiteCubicSplineDeriv]; split_ifs with h1 h2
  · have h := hermiteCubicSplineAux_of_le_first hs x dx h1; exact ⟨h.1.symm, h.2.symm⟩
  · have h := hermiteCubicSplineAux_of_last_lt hs x dx h2; exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨rfl, rfl⟩

private lemma hermiteCubicSplineAux_last {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) :
    hermiteCubicSplineAux s x dx (s (Fin.last m)) = x (Fin.last m) ∧
      hermiteCubicSplineDerivAux s x dx (s (Fin.last m)) = dx (Fin.last m) := by
  cases m with
  | zero => simp [hermiteCubicSplineAux, hermiteCubicSplineDerivAux]
  | succ m =>
    have hlt : s (Fin.last m).castSucc < s (Fin.last (m + 1)) := by
      simpa only [Fin.succ_last] using hs (Fin.last m).castSucc_lt_succ
    rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_right (not_le.mpr hlt),
      ite_eq_left le_rfl, ite_eq_right (not_le.mpr hlt), ite_eq_left le_rfl]
    exact ⟨hermiteCubicPiece_right hlt _ _ _ _, hermiteCubicPieceDeriv_right hlt _ _ _ _⟩

private lemma hermiteCubicSplineAux_contDiff_and_deriv {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : StrictMono s) (x dx : Fin (m + 1) → E) :
    ContDiff ℝ 1 (hermiteCubicSplineAux s x dx) ∧
      ∀ t : ℝ, deriv (hermiteCubicSplineAux s x dx) t = hermiteCubicSplineDerivAux s x dx t := by
  induction m with
  | zero =>
    refine ⟨by change ContDiff ℝ 1 (fun t ↦ x 0 + (t - s 0) • dx 0); fun_prop, fun t ↦ ?_⟩
    have hsub : HasDerivAt (fun r : ℝ ↦ r - s 0) 1 t := (hasDerivAt_id' t).sub_const (s 0)
    have hd := (hasDerivAt_const t (x 0)).add ((hsub.smul_const (dx 0)).congr_deriv (one_smul ℝ _))
    exact hd.deriv.trans (zero_add _)
  | succ m ih =>
    let s' := s ∘ Fin.castSucc; let x' := x ∘ Fin.castSucc; let dx' := dx ∘ Fin.castSucc
    have hs' : StrictMono s' := hs.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    obtain ⟨ih_cd, ih_deriv⟩ := ih hs' x' dx'
    let c₁ : ℝ := s (Fin.last m).castSucc; let c₂ : ℝ := s (Fin.last (m + 1))
    have hc : c₁ < c₂ := by
      simpa only [c₁, c₂, Fin.succ_last] using hs (Fin.last m).castSucc_lt_succ
    let P := hermiteCubicSplineAux s' x' dx'
    let Q := hermiteCubicPiece c₁ c₂ (x (Fin.last m).castSucc)
      (dx (Fin.last m).castSucc) (x (Fin.last (m + 1))) (dx (Fin.last (m + 1)))
    let R : ℝ → E := fun t ↦ x (Fin.last (m + 1)) + (t - c₂) • dx (Fin.last (m + 1))
    let tail : ℝ → E := fun t ↦ if t ≤ c₂ then Q t else R t
    have hQ_cd : ContDiff ℝ 1 Q := (contDiff_hermiteCubicPiece c₁ c₂ _ _ _ _).of_le le_top
    have hR_cd : ContDiff ℝ 1 R := by dsimp only [R]; fun_prop
    have hR_deriv : ∀ t : ℝ, deriv R t = dx (Fin.last (m + 1)) := fun t ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - c₂) 1 t := (hasDerivAt_id' t).sub_const c₂
      exact ((hasDerivAt_const t _).add
        ((hsub.smul_const _).congr_deriv (one_smul ℝ _))).deriv.trans (zero_add _)
    have htail_val : Q c₂ = R c₂ := by
      simp only [Q, R, sub_self, zero_smul, add_zero]; exact hermiteCubicPiece_right hc _ _ _ _
    have htail_deriv : deriv Q c₂ = deriv R c₂ := by rw [deriv_hermiteCubicPiece_right hc, hR_deriv]
    have htail_cd : ContDiff ℝ 1 tail := contDiff_if_le hQ_cd hR_cd htail_val htail_deriv
    have htail_d : ∀ t : ℝ, deriv tail t = if t ≤ c₂ then deriv Q t else deriv R t :=
      deriv_if_le hQ_cd hR_cd htail_val htail_deriv
    have hP_val : P c₁ = tail c₁ := by
      dsimp only [P, tail, Q, s', x', dx', c₁]; rw [ite_eq_left hc.le, hermiteCubicPiece_left]
      exact (hermiteCubicSplineAux_last hs' x' dx').1
    have hP_deriv : deriv P c₁ = deriv tail c₁ := by
      rw [ih_deriv c₁, htail_d c₁, ite_eq_left hc.le, deriv_hermiteCubicPiece_left hc]
      exact (hermiteCubicSplineAux_last hs' x' dx').2
    have hmain : hermiteCubicSplineAux s x dx = fun t ↦ if t ≤ c₁ then P t else tail t := rfl
    refine ⟨hmain ▸ contDiff_if_le ih_cd htail_cd hP_val hP_deriv, fun t ↦ ?_⟩
    rw [hmain, deriv_if_le ih_cd htail_cd hP_val hP_deriv t, ih_deriv t, htail_d t]
    by_cases h1 : t ≤ c₁
    · simp [hermiteCubicSplineDerivAux, c₁, h1, s', x', dx']
    · by_cases h2 : t ≤ c₂
      · simp [hermiteCubicSplineDerivAux, c₁, c₂, h1, h2, Q, deriv_hermiteCubicPiece hc]
      · simp [hermiteCubicSplineDerivAux, c₁, c₂, h1, h2, hR_deriv]

private lemma hermiteCubicSplineAux_eq_piece_and_deriv {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : StrictMono s) (x dx : Fin (m + 1) → E) (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    hermiteCubicSplineAux s x dx t =
        hermiteCubicPiece (s i.castSucc) (s i.succ) (x i.castSucc) (dx i.castSucc)
          (x i.succ) (dx i.succ) t ∧
      hermiteCubicSplineDerivAux s x dx t =
        hermiteCubicPieceDeriv (s i.castSucc) (s i.succ) (x i.castSucc) (dx i.castSucc)
          (x i.succ) (dx i.succ) t := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases (fun ht ↦ ?_) (fun k ht ↦ ?_) i ht
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_left le_rfl,
          ite_eq_left le_rfl]
        have hs' : StrictMono (s ∘ Fin.castSucc) :=
          hs.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
        have hl := hermiteCubicSplineAux_last hs' (x ∘ Fin.castSucc) (dx ∘ Fin.castSucc)
        exact ⟨hl.1.trans (hermiteCubicPiece_left _ _ _ _ _ _).symm,
          hl.2.trans (hermiteCubicPieceDeriv_left _ _ _ _ _ _).symm⟩
      · have hle : t ≤ s (Fin.last (m + 1)) := by simpa only [Fin.succ_last] using ht.2
        rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_right (not_le.mpr hlt),
          ite_eq_left hle, ite_eq_right (not_le.mpr hlt), ite_eq_left hle]
        refine ⟨?_, ?_⟩ <;> simp only [Fin.succ_last]
    · have hle : t ≤ s (Fin.last m).castSucc := ht.2.trans (hs.monotone (by
        rw [Fin.succ_castSucc]; exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.succ)))
      rw [hermiteCubicSplineAux, hermiteCubicSplineDerivAux, ite_eq_left hle, ite_eq_left hle]
      have hs' : StrictMono (s ∘ Fin.castSucc) :=
        hs.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
      have hk : t ∈ Set.Icc ((s ∘ Fin.castSucc) k.castSucc) ((s ∘ Fin.castSucc) k.succ) := by
        simpa only [Function.comp_apply, Fin.succ_castSucc] using ht
      simpa only [Function.comp_apply, Fin.succ_castSucc] using
        ih hs' (x ∘ Fin.castSucc) (dx ∘ Fin.castSucc) k hk

private lemma hermiteCubicSplineAux_add {m : ℕ} (s : Fin (m + 1) → ℝ)
    (x₁ dx₁ x₂ dx₂ : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSplineAux s (x₁ + x₂) (dx₁ + dx₂) t =
      hermiteCubicSplineAux s x₁ dx₁ t + hermiteCubicSplineAux s x₂ dx₂ t := by
  induction m with
  | zero => simp only [hermiteCubicSplineAux, Pi.add_apply]; module
  | succ m ih =>
    simp only [hermiteCubicSplineAux]; split_ifs
    · exact ih (s ∘ Fin.castSucc) _ _ _ _
    · exact hermiteCubicPiece_add _ _ _ _ _ _ _ _ _ _ t
    · simp only [Pi.add_apply]; module

private lemma hermiteCubicSplineAux_smul {m : ℕ} (s : Fin (m + 1) → ℝ) (c : ℝ)
    (x dx : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSplineAux s (c • x) (c • dx) t = c • hermiteCubicSplineAux s x dx t := by
  induction m with
  | zero => simp only [hermiteCubicSplineAux, Pi.smul_apply]; module
  | succ m ih =>
    simp only [hermiteCubicSplineAux]; split_ifs
    · exact ih (s ∘ Fin.castSucc) _ _
    · exact hermiteCubicPiece_smul _ _ c _ _ _ _ t
    · simp only [Pi.smul_apply]; module

private lemma hermiteCubicSplineAux_const {m : ℕ} (s : Fin (m + 1) → ℝ) (v : E) (t : ℝ) :
    hermiteCubicSplineAux s (fun _ ↦ v) 0 t = v := by
  induction m with
  | zero => simp [hermiteCubicSplineAux]
  | succ m ih =>
    simp only [hermiteCubicSplineAux]; split_ifs
    · exact ih (s ∘ Fin.castSucc)
    · exact hermiteCubicPiece_const _ _ v t
    · simp

/-! ### 3. Cellwise Formulas, Regularity, Nodal Interpolation, and Uniqueness -/

variable {m : ℕ}

/-- On `t ≤ s 0`, `hermiteCubicSpline s x dx t = x 0 + (t - s 0) • dx 0`. -/
theorem hermiteCubicSpline_of_le_first (s : Fin (m + 1) → ℝ) (x dx : Fin (m + 1) → E) {t : ℝ}
    (ht : t ≤ s 0) : hermiteCubicSpline s x dx t = x 0 + (t - s 0) • dx 0 := by
  rw [hermiteCubicSpline, ite_eq_left ht]

/-- On `t ≤ s 0`, `hermiteCubicSplineDeriv s x dx t = dx 0`. -/
theorem hermiteCubicSplineDeriv_of_le_first (s : Fin (m + 1) → ℝ) (x dx : Fin (m + 1) → E)
    {t : ℝ} (ht : t ≤ s 0) : hermiteCubicSplineDeriv s x dx t = dx 0 := by
  rw [hermiteCubicSplineDeriv, ite_eq_left ht]

/-- On `s (Fin.last m) < t` (`Monotone s`), `hermiteCubicSpline` equals the right tangent line. -/
theorem hermiteCubicSpline_of_last_lt {s : Fin (m + 1) → ℝ} (hs : Monotone s)
    (x dx : Fin (m + 1) → E) {t : ℝ} (ht : s (Fin.last m) < t) :
    hermiteCubicSpline s x dx t = x (Fin.last m) + (t - s (Fin.last m)) • dx (Fin.last m) := by
  rw [hermiteCubicSpline, ite_eq_right (not_le.mpr ((hs (Fin.zero_le _)).trans_lt ht)),
    ite_eq_left ht]

/-- On `s (Fin.last m) < t` (`Monotone s`), `hermiteCubicSplineDeriv s x dx t = dx (Fin.last m)`. -/
theorem hermiteCubicSplineDeriv_of_last_lt {s : Fin (m + 1) → ℝ} (hs : Monotone s)
    (x dx : Fin (m + 1) → E) {t : ℝ} (ht : s (Fin.last m) < t) :
    hermiteCubicSplineDeriv s x dx t = dx (Fin.last m) := by
  rw [hermiteCubicSplineDeriv, ite_eq_right (not_le.mpr ((hs (Fin.zero_le _)).trans_lt ht)),
    ite_eq_left ht]

/-- **Cellwise coincidence**: on `Set.Icc (s i.castSucc) (s i.succ)` (`StrictMono s`),
`hermiteCubicSpline s x dx` coincides with `hermiteCubicPiece`. -/
theorem hermiteCubicSpline_eq_piece {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    hermiteCubicSpline s x dx t = hermiteCubicPiece (s i.castSucc) (s i.succ)
      (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) t := by
  rw [(hermiteCubicSpline_eq_aux hs.monotone x dx t).1]
  exact (hermiteCubicSplineAux_eq_piece_and_deriv hs x dx i ht).1

/-- **Cellwise derivative profile coincidence**: on `Set.Icc (s i.castSucc) (s i.succ)`
(`StrictMono s`), `hermiteCubicSplineDeriv s x dx` coincides with `hermiteCubicPieceDeriv`. -/
theorem hermiteCubicSplineDeriv_eq_pieceDeriv {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    hermiteCubicSplineDeriv s x dx t = hermiteCubicPieceDeriv (s i.castSucc) (s i.succ)
      (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) t := by
  rw [(hermiteCubicSpline_eq_aux hs.monotone x dx t).2]
  exact (hermiteCubicSplineAux_eq_piece_and_deriv hs x dx i ht).2

/-- **Global `C¹` regularity**: for `StrictMono s`, `hermiteCubicSpline s x dx` is `C¹` on `ℝ`. -/
theorem contDiff_hermiteCubicSpline {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) : ContDiff ℝ 1 (hermiteCubicSpline s x dx) := by
  rw [show hermiteCubicSpline s x dx = hermiteCubicSplineAux s x dx from
    funext fun t ↦ (hermiteCubicSpline_eq_aux hs.monotone x dx t).1]
  exact (hermiteCubicSplineAux_contDiff_and_deriv hs x dx).1

/-- Relative `C¹` regularity (`ContDiffOn ℝ 1`) of `hermiteCubicSpline s x dx` on `Set.Icc a b`. -/
theorem contDiffOn_hermiteCubicSpline_Icc {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (a b : ℝ) :
    ContDiffOn ℝ 1 (hermiteCubicSpline s x dx) (Set.Icc a b) :=
  (contDiff_hermiteCubicSpline hs x dx).contDiffOn

/-- Global differentiability of `hermiteCubicSpline s x dx` on `ℝ`. -/
theorem differentiable_hermiteCubicSpline {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) : Differentiable ℝ (hermiteCubicSpline s x dx) :=
  (contDiff_hermiteCubicSpline hs x dx).differentiable (by simp)

/-- Global continuity of `hermiteCubicSpline s x dx` on `ℝ`. -/
theorem continuous_hermiteCubicSpline {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) : Continuous (hermiteCubicSpline s x dx) :=
  (contDiff_hermiteCubicSpline hs x dx).continuous

/-- Global pointwise `HasDerivAt` formula for `hermiteCubicSpline s x dx` (`StrictMono s`). -/
theorem hasDerivAt_hermiteCubicSpline {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (t : ℝ) :
    HasDerivAt (hermiteCubicSpline s x dx) (hermiteCubicSplineDeriv s x dx t) t := by
  have heq : hermiteCubicSpline s x dx = hermiteCubicSplineAux s x dx :=
    funext fun r ↦ (hermiteCubicSpline_eq_aux hs.monotone x dx r).1
  have hd : deriv (hermiteCubicSplineAux s x dx) t = hermiteCubicSplineDeriv s x dx t := by
    rw [(hermiteCubicSpline_eq_aux hs.monotone x dx t).2]
    exact (hermiteCubicSplineAux_contDiff_and_deriv hs x dx).2 t
  rw [heq, ← hd]
  exact ((hermiteCubicSplineAux_contDiff_and_deriv hs x dx).1.differentiable (by simp) t).hasDerivAt

/-- Exact global derivative `deriv (hermiteCubicSpline s x dx) t = hermiteCubicSplineDeriv ...`. -/
theorem deriv_hermiteCubicSpline {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (t : ℝ) :
    deriv (hermiteCubicSpline s x dx) t = hermiteCubicSplineDeriv s x dx t :=
  (hasDerivAt_hermiteCubicSpline hs x dx t).deriv

/-- Global continuity of `hermiteCubicSplineDeriv s x dx` on `ℝ`. -/
theorem continuous_hermiteCubicSplineDeriv {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) : Continuous (hermiteCubicSplineDeriv s x dx) := by
  rw [show hermiteCubicSplineDeriv s x dx = deriv (hermiteCubicSpline s x dx) from
    funext fun t ↦ (deriv_hermiteCubicSpline hs x dx t).symm]
  exact (contDiff_hermiteCubicSpline hs x dx).continuous_deriv_one

/-- Cellwise global derivative formula on `Set.Icc (s i.castSucc) (s i.succ)`. -/
theorem deriv_hermiteCubicSpline_eq_pieceDeriv {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    deriv (hermiteCubicSpline s x dx) t = hermiteCubicPieceDeriv (s i.castSucc) (s i.succ)
      (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) t := by
  rw [deriv_hermiteCubicSpline hs, hermiteCubicSplineDeriv_eq_pieceDeriv hs x dx i ht]

/-- Cellwise relative derivative on `Set.Icc a b` for a strict subdivision with `0 < m`. -/
theorem derivWithin_hermiteCubicSpline_Icc_eq_pieceDeriv {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m) (x dx : Fin (m + 1) → E)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    derivWithin (hermiteCubicSpline s x dx) (Set.Icc a b) t = hermiteCubicPieceDeriv
      (s i.castSucc) (s i.succ) (x i.castSucc) (dx i.castSucc) (x i.succ) (dx i.succ) t := by
  have ht_Icc : t ∈ Set.Icc a b :=
    ⟨(hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans ht.1,
      ht.2.trans (hs.isIntervalSubdivision.mem_Icc i.succ).2⟩
  rw [(differentiable_hermiteCubicSpline hs.strictMono x dx t).derivWithin
    (uniqueDiffOn_Icc (hs.lt_of_pos hm) t ht_Icc)]
  exact deriv_hermiteCubicSpline_eq_pieceDeriv hs.strictMono x dx i ht

/-- **Nodal value interpolation**: `hermiteCubicSpline s x dx (s j) = x j`. -/
theorem hermiteCubicSpline_knot {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (j : Fin (m + 1)) : hermiteCubicSpline s x dx (s j) = x j := by
  rw [(hermiteCubicSpline_eq_aux hs.monotone x dx (s j)).1]
  refine Fin.lastCases (hermiteCubicSplineAux_last hs x dx).1 (fun i ↦ ?_) j
  rw [(hermiteCubicSplineAux_eq_piece_and_deriv hs x dx i
    ⟨le_rfl, (hs i.castSucc_lt_succ).le⟩).1, hermiteCubicPiece_left]

/-- **Nodal derivative profile interpolation**: `hermiteCubicSplineDeriv s x dx (s j) = dx j`. -/
theorem hermiteCubicSplineDeriv_knot {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (j : Fin (m + 1)) : hermiteCubicSplineDeriv s x dx (s j) = dx j := by
  rw [(hermiteCubicSpline_eq_aux hs.monotone x dx (s j)).2]
  refine Fin.lastCases (hermiteCubicSplineAux_last hs x dx).2 (fun i ↦ ?_) j
  rw [(hermiteCubicSplineAux_eq_piece_and_deriv hs x dx i
    ⟨le_rfl, (hs i.castSucc_lt_succ).le⟩).2, hermiteCubicPieceDeriv_left]

/-- **Nodal derivative interpolation**: `deriv (hermiteCubicSpline s x dx) (s j) = dx j`. -/
theorem deriv_hermiteCubicSpline_knot {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (x dx : Fin (m + 1) → E) (j : Fin (m + 1)) :
    deriv (hermiteCubicSpline s x dx) (s j) = dx j := by
  rw [deriv_hermiteCubicSpline hs, hermiteCubicSplineDeriv_knot hs]

/-- **Nodal relative derivative interpolation on `[a, b]`** (`0 < m`). -/
theorem derivWithin_hermiteCubicSpline_Icc_knot {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    (x dx : Fin (m + 1) → E) (j : Fin (m + 1)) :
    derivWithin (hermiteCubicSpline s x dx) (Set.Icc a b) (s j) = dx j := by
  rw [(differentiable_hermiteCubicSpline hs.strictMono x dx (s j)).derivWithin
    (uniqueDiffOn_Icc (hs.lt_of_pos hm) (s j) (hs.isIntervalSubdivision.mem_Icc j))]
  exact deriv_hermiteCubicSpline_knot hs.strictMono x dx j

/-! ### 4. Linearity and Constant/Affine Reproduction -/

/-- Constant reproduction: `hermiteCubicSpline s (fun _ ↦ v) 0 t = v` for all `t : ℝ`. -/
theorem hermiteCubicSpline_const (s : Fin (m + 1) → ℝ) (v : E) (t : ℝ) :
    hermiteCubicSpline s (fun _ ↦ v) 0 t = v := by
  rw [hermiteCubicSpline]; split_ifs <;> simp [hermiteCubicSplineAux_const]

/-- Zero nodal data `(0, 0)` maps to `0` under `hermiteCubicSpline`. -/
@[simp, grind =] theorem hermiteCubicSpline_zero (s : Fin (m + 1) → ℝ) (t : ℝ) :
    hermiteCubicSpline s (0 : Fin (m + 1) → E) 0 t = 0 := hermiteCubicSpline_const s 0 t

/-- Additivity of `hermiteCubicSpline` in the nodal data `(x, dx)`. -/
theorem hermiteCubicSpline_add (s : Fin (m + 1) → ℝ) (x₁ dx₁ x₂ dx₂ : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSpline s (x₁ + x₂) (dx₁ + dx₂) t =
      hermiteCubicSpline s x₁ dx₁ t + hermiteCubicSpline s x₂ dx₂ t := by
  rw [hermiteCubicSpline, hermiteCubicSpline, hermiteCubicSpline]; split_ifs
  · simp only [Pi.add_apply]; module
  · simp only [Pi.add_apply]; module
  · exact hermiteCubicSplineAux_add s x₁ dx₁ x₂ dx₂ t

/-- Real scalar homogeneity of `hermiteCubicSpline` in the nodal data `(x, dx)`. -/
theorem hermiteCubicSpline_smul (s : Fin (m + 1) → ℝ) (c : ℝ) (x dx : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSpline s (c • x) (c • dx) t = c • hermiteCubicSpline s x dx t := by
  rw [hermiteCubicSpline, hermiteCubicSpline]; split_ifs
  · simp only [Pi.smul_apply]; module
  · simp only [Pi.smul_apply]; module
  · exact hermiteCubicSplineAux_smul s c x dx t

/-- Negation preservation of `hermiteCubicSpline` in the nodal data `(x, dx)`. -/
theorem hermiteCubicSpline_neg (s : Fin (m + 1) → ℝ) (x dx : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSpline s (-x) (-dx) t = -hermiteCubicSpline s x dx t := by
  simpa only [neg_one_smul] using hermiteCubicSpline_smul s (-1) x dx t

/-- Subtraction preservation of `hermiteCubicSpline` in the nodal data `(x, dx)`. -/
theorem hermiteCubicSpline_sub (s : Fin (m + 1) → ℝ) (x₁ dx₁ x₂ dx₂ : Fin (m + 1) → E) (t : ℝ) :
    hermiteCubicSpline s (x₁ - x₂) (dx₁ - dx₂) t =
      hermiteCubicSpline s x₁ dx₁ t - hermiteCubicSpline s x₂ dx₂ t := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hermiteCubicSpline_add, hermiteCubicSpline_neg,
    sub_eq_add_neg]

/-- Affine reproduction: on any strictly monotone knot sequence `s`, the Hermite cubic spline
interpolating `t ↦ v + (t - s 0) • w` reproduces `v + (t - s 0) • w` for all `t : ℝ`. -/
theorem hermiteCubicSpline_affine {s : Fin (m + 1) → ℝ} (hs : StrictMono s) (v w : E) (t : ℝ) :
    hermiteCubicSpline s (fun j ↦ v + (s j - s 0) • w) (fun _ ↦ w) t = v + (t - s 0) • w := by
  rcases le_or_gt t (s 0) with h0 | h0
  · rw [hermiteCubicSpline_of_le_first s _ _ h0]; simp
  rcases lt_or_ge (s (Fin.last m)) t with hl | hl
  · rw [hermiteCubicSpline_of_last_lt hs.monotone _ _ hl]; module
  have hsub : Order.IsIntervalSubdivision s (s 0) (s (Fin.last m)) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hs.monotone, rfl, rfl⟩
  have hm : 0 < m := hsub.pos_of_lt (h0.trans_le hl)
  have ht_mem : t ∈ Set.Icc (s 0) (s (Fin.last m)) := ⟨h0.le, hl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ hm, Set.mem_iUnion] at ht_mem
  obtain ⟨i, hi⟩ := ht_mem
  rw [hermiteCubicSpline_eq_piece hs _ _ i hi]
  have heq : v + (s i.succ - s 0) • w =
      (v + (s i.castSucc - s 0) • w) + (s i.succ - s i.castSucc) • w := by module
  rw [heq, hermiteCubicPiece_affine (hs i.castSucc_lt_succ)]; module

/-! ### 5. Piecewise-Cubic `C¹` Spline Space and Linear Isomorphism -/

/-- A curve `f : ℝ → E` is a **`C¹` piecewise-cubic spline on `[a, b]` subordinate to `s`** if `f`
is `ContDiffOn ℝ 1` on `Set.Icc a b` and agrees with a cubic vector-valued polynomial on every
closed cell `Set.Icc (s i.castSucc) (s i.succ)`. -/
def IsPiecewiseCubicSplineOn (s : Fin (m + 1) → ℝ) (a b : ℝ) (f : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 f (Set.Icc a b) ∧
    ∀ i : Fin m, ∃ p : ℝ → E, IsCubicVecPoly p ∧ Set.EqOn f p (Set.Icc (s i.castSucc) (s i.succ))

/-- Definitional expansion of `IsPiecewiseCubicSplineOn`. -/
theorem isPiecewiseCubicSplineOn_def (s : Fin (m + 1) → ℝ) (a b : ℝ) (f : ℝ → E) :
    IsPiecewiseCubicSplineOn s a b f = (ContDiffOn ℝ 1 f (Set.Icc a b) ∧
      ∀ i : Fin m, ∃ p : ℝ → E,
        IsCubicVecPoly p ∧ Set.EqOn f p (Set.Icc (s i.castSucc) (s i.succ))) := by rfl

/-- Characterization of `IsPiecewiseCubicSplineOn`. -/
@[simp, grind =]
theorem isPiecewiseCubicSplineOn_iff {s : Fin (m + 1) → ℝ} {a b : ℝ} {f : ℝ → E} :
    IsPiecewiseCubicSplineOn s a b f ↔ ContDiffOn ℝ 1 f (Set.Icc a b) ∧
      ∀ i : Fin m, ∃ p : ℝ → E,
        IsCubicVecPoly p ∧ Set.EqOn f p (Set.Icc (s i.castSucc) (s i.succ)) := by rfl

/-- The zero curve `0 : ℝ → E` satisfies `IsPiecewiseCubicSplineOn s a b`. -/
theorem IsPiecewiseCubicSplineOn.zero (s : Fin (m + 1) → ℝ) (a b : ℝ) :
    IsPiecewiseCubicSplineOn s a b (0 : ℝ → E) :=
  ⟨contDiffOn_const, fun _ ↦ ⟨0, IsCubicVecPoly.zero, fun _ _ ↦ rfl⟩⟩

/-- Pointwise sum preserves `IsPiecewiseCubicSplineOn s a b`. -/
theorem IsPiecewiseCubicSplineOn.add {s : Fin (m + 1) → ℝ} {a b : ℝ} {f g : ℝ → E}
    (hf : IsPiecewiseCubicSplineOn s a b f) (hg : IsPiecewiseCubicSplineOn s a b g) :
    IsPiecewiseCubicSplineOn s a b (f + g) := by
  refine ⟨hf.1.add hg.1, fun i ↦ ?_⟩
  obtain ⟨p, hp, hfp⟩ := hf.2 i; obtain ⟨q, hq, hgq⟩ := hg.2 i
  exact ⟨fun t ↦ p t + q t, hp.add hq, fun t ht ↦ by simp [hfp ht, hgq ht]⟩

/-- Real scalar multiplication preserves `IsPiecewiseCubicSplineOn s a b`. -/
theorem IsPiecewiseCubicSplineOn.smul {s : Fin (m + 1) → ℝ} {a b : ℝ} {f : ℝ → E}
    (hf : IsPiecewiseCubicSplineOn s a b f) (c : ℝ) :
    IsPiecewiseCubicSplineOn s a b (c • f) := by
  refine ⟨hf.1.const_smul c, fun i ↦ ?_⟩
  obtain ⟨p, hp, hfp⟩ := hf.2 i
  exact ⟨fun t ↦ c • p t, hp.smul c, fun t ht ↦ by simp [hfp ht]⟩

/-- Pointwise negation preserves `IsPiecewiseCubicSplineOn s a b`. -/
theorem IsPiecewiseCubicSplineOn.neg {s : Fin (m + 1) → ℝ} {a b : ℝ} {f : ℝ → E}
    (hf : IsPiecewiseCubicSplineOn s a b f) : IsPiecewiseCubicSplineOn s a b (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

/-- Pointwise difference preserves `IsPiecewiseCubicSplineOn s a b`. -/
theorem IsPiecewiseCubicSplineOn.sub {s : Fin (m + 1) → ℝ} {a b : ℝ} {f g : ℝ → E}
    (hf : IsPiecewiseCubicSplineOn s a b f) (hg : IsPiecewiseCubicSplineOn s a b g) :
    IsPiecewiseCubicSplineOn s a b (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Every global Hermite cubic spline `hermiteCubicSpline s x dx` on a strict interval
subdivision `s` of `[a, b]` satisfies `IsPiecewiseCubicSplineOn s a b`. -/
theorem isPiecewiseCubicSplineOn_hermiteCubicSpline {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (x dx : Fin (m + 1) → E) :
    IsPiecewiseCubicSplineOn s a b (hermiteCubicSpline s x dx) :=
  ⟨contDiffOn_hermiteCubicSpline_Icc hs.strictMono x dx a b, fun i ↦
    ⟨hermiteCubicPiece (s i.castSucc) (s i.succ) (x i.castSucc) (dx i.castSucc)
        (x i.succ) (dx i.succ),
      isCubicVecPoly_hermiteCubicPiece _ _ _ _ _ _,
      fun _ ht ↦ hermiteCubicSpline_eq_piece hs.strictMono x dx i ht⟩⟩

/-- **Global uniqueness on `[a, b]`**: any curve `f` satisfying `IsPiecewiseCubicSplineOn s a b f`
on a strict interval subdivision of `[a, b]` with `0 < m` and matching nodal values `x` and
relative derivatives `dx` on `Set.Icc a b` coincides on `Set.Icc a b` with
`hermiteCubicSpline s x dx`. -/
theorem eqOn_hermiteCubicSpline_of_isPiecewiseCubicSplineOn {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m) {f : ℝ → E}
    {x dx : Fin (m + 1) → E} (hf : IsPiecewiseCubicSplineOn s a b f)
    (hx : ∀ j : Fin (m + 1), f (s j) = x j)
    (hdx : ∀ j : Fin (m + 1), derivWithin f (Set.Icc a b) (s j) = dx j) :
    Set.EqOn f (hermiteCubicSpline s x dx) (Set.Icc a b) := by
  intro t ht
  rw [← hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hm, Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht; obtain ⟨p, hp, hfp⟩ := hf.2 i
  have hlt : s i.castSucc < s i.succ := hs.apply_castSucc_lt_succ i
  have hsub : Set.Icc (s i.castSucc) (s i.succ) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hs.isIntervalSubdivision.mem_Icc i.succ).2
  have hf_diff : DifferentiableOn ℝ f (Set.Icc a b) := hf.1.differentiableOn one_ne_zero
  have hd_left : derivWithin f (Set.Icc (s i.castSucc) (s i.succ)) (s i.castSucc) =
      dx i.castSucc := by
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hlt (s i.castSucc) (Set.left_mem_Icc.mpr hlt.le))
      (hf_diff _ (hs.isIntervalSubdivision.mem_Icc i.castSucc)), hdx i.castSucc]
  have hd_right : derivWithin f (Set.Icc (s i.castSucc) (s i.succ)) (s i.succ) = dx i.succ := by
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hlt (s i.succ) (Set.right_mem_Icc.mpr hlt.le))
      (hf_diff _ (hs.isIntervalSubdivision.mem_Icc i.succ)), hdx i.succ]
  rw [eqOn_hermiteCubicPiece_of_isCubicVecPoly hlt hp hfp (hx i.castSucc) hd_left
    (hx i.succ) hd_right hi, hermiteCubicSpline_eq_piece hs.strictMono x dx i hi]

/-- **Injectivity on `[a, b]`**: for a strict interval subdivision of `[a, b]` with `0 < m`,
`hermiteCubicSpline s x dx` vanishes identically on `Set.Icc a b` iff `x = 0 ∧ dx = 0`. -/
theorem hermiteCubicSpline_eq_zero_on_Icc_iff {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m) {x dx : Fin (m + 1) → E} :
    (∀ t ∈ Set.Icc a b, hermiteCubicSpline s x dx t = 0) ↔ x = 0 ∧ dx = 0 := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨hx, hdx⟩ t _ ↦ by
      rw [hx, hdx, hermiteCubicSpline_zero]⟩
  · rw [← hermiteCubicSpline_knot hs.strictMono x dx j]
    exact h (s j) (hs.isIntervalSubdivision.mem_Icc j)
  · rw [← derivWithin_hermiteCubicSpline_Icc_knot hs hm x dx j,
      derivWithin_congr h (h (s j) (hs.isIntervalSubdivision.mem_Icc j)),
      derivWithin_fun_const, Pi.zero_apply]

/-- The real vector subspace of `Set.Icc a b → E` consisting of restrictions of `C¹`
piecewise-cubic splines subordinate to `s : Fin (m + 1) → ℝ`. -/
def piecewiseCubicSplineSubmodule (s : Fin (m + 1) → ℝ) (a b : ℝ) :
    Submodule ℝ (Set.Icc a b → E) where
  carrier := {u | ∃ f : ℝ → E, IsPiecewiseCubicSplineOn s a b f ∧ ∀ t : Set.Icc a b, u t = f t}
  zero_mem' := ⟨0, IsPiecewiseCubicSplineOn.zero s a b, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, hfu⟩ ⟨g, hg, hgu⟩; exact ⟨f + g, hf.add hg, fun t ↦ by simp [hfu t, hgu t]⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hfu⟩; exact ⟨c • f, hf.smul c, fun t ↦ by simp [hfu t]⟩

/-- Definitional characterization of membership in `piecewiseCubicSplineSubmodule s a b`. -/
@[simp, grind =] theorem mem_piecewiseCubicSplineSubmodule_iff {s : Fin (m + 1) → ℝ} {a b : ℝ}
    {u : Set.Icc a b → E} : u ∈ piecewiseCubicSplineSubmodule s a b ↔
      ∃ f : ℝ → E, IsPiecewiseCubicSplineOn s a b f ∧ ∀ t : Set.Icc a b, u t = f t := by rfl

/-- **Canonical `ℝ`-linear isomorphism** between `(Fin (m + 1) → E) × (Fin (m + 1) → E)` and
`piecewiseCubicSplineSubmodule (E := E) s a b` on a strict interval subdivision with `0 < m`. -/
def hermiteCubicSplineEquiv {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m) :
    ((Fin (m + 1) → E) × (Fin (m + 1) → E)) ≃ₗ[ℝ]
      piecewiseCubicSplineSubmodule (E := E) s a b where
  toFun p := ⟨fun t ↦ hermiteCubicSpline s p.1 p.2 t.val,
    ⟨hermiteCubicSpline s p.1 p.2, isPiecewiseCubicSplineOn_hermiteCubicSpline hs p.1 p.2,
      fun _ ↦ rfl⟩⟩
  map_add' p q := by ext t; exact hermiteCubicSpline_add s p.1 p.2 q.1 q.2 t.val
  map_smul' c p := by ext t; exact hermiteCubicSpline_smul s c p.1 p.2 t.val
  invFun u :=
    (fun j ↦ (u : Set.Icc a b → E) ⟨s j, hs.isIntervalSubdivision.mem_Icc j⟩,
      fun j ↦ derivWithin (Function.extend Subtype.val (u : Set.Icc a b → E) 0)
        (Set.Icc a b) (s j))
  left_inv p := by
    refine Prod.ext (funext fun j ↦ hermiteCubicSpline_knot hs.strictMono p.1 p.2 j)
      (funext fun j ↦ ?_)
    dsimp only
    have heq := eqOn_extend_subtype_of_eq (a := a) (b := b)
      (f := hermiteCubicSpline s p.1 p.2) (fun _ ↦ rfl)
    rw [derivWithin_congr heq (heq (hs.isIntervalSubdivision.mem_Icc j)),
      derivWithin_hermiteCubicSpline_Icc_knot hs hm p.1 p.2 j]
  right_inv u := by
    ext t; rcases u with ⟨u, f, hf, huf⟩
    have heq := eqOn_extend_subtype_of_eq huf
    have hx : ∀ j, f (s j) = u ⟨s j, hs.isIntervalSubdivision.mem_Icc j⟩ :=
      fun j ↦ (huf ⟨s j, hs.isIntervalSubdivision.mem_Icc j⟩).symm
    have hdx : ∀ j, derivWithin f (Set.Icc a b) (s j) =
        derivWithin (Function.extend Subtype.val u 0) (Set.Icc a b) (s j) := fun j ↦
      (derivWithin_congr heq (heq (hs.isIntervalSubdivision.mem_Icc j))).symm
    exact
      (eqOn_hermiteCubicSpline_of_isPiecewiseCubicSplineOn hs hm hf hx hdx t.property).symm.trans
      (huf t).symm

/-- Evaluation of `hermiteCubicSplineEquiv` at `p = (x, dx)` and `t : Set.Icc a b`. -/
@[simp] theorem hermiteCubicSplineEquiv_apply {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    (p : (Fin (m + 1) → E) × (Fin (m + 1) → E)) (t : Set.Icc a b) :
    (hermiteCubicSplineEquiv (E := E) hs hm p : Set.Icc a b → E) t =
      hermiteCubicSpline s p.1 p.2 t.val := by rfl

/-- Evaluation of `(hermiteCubicSplineEquiv hs hm).symm` at `u`. -/
@[simp] theorem hermiteCubicSplineEquiv_symm_apply {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    (u : piecewiseCubicSplineSubmodule (E := E) s a b) :
    (hermiteCubicSplineEquiv (E := E) hs hm).symm u =
      (fun j ↦ (u : Set.Icc a b → E) ⟨s j, hs.isIntervalSubdivision.mem_Icc j⟩,
        fun j ↦ derivWithin (Function.extend Subtype.val (u : Set.Icc a b → E) 0)
          (Set.Icc a b) (s j)) := by rfl

/-- On any ambient curve `f : ℝ → E` agreeing with `u` on `Set.Icc a b`, `(hermiteCubicSplineEquiv
hs hm).symm u` evaluates to the nodal values and relative derivatives of `f`. -/
theorem hermiteCubicSplineEquiv_symm_apply_of_eq {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m)
    {u : piecewiseCubicSplineSubmodule (E := E) s a b} {f : ℝ → E}
    (huf : ∀ t : Set.Icc a b, (u : Set.Icc a b → E) t = f t.val) :
    (hermiteCubicSplineEquiv (E := E) hs hm).symm u =
      (fun j ↦ f (s j), fun j ↦ derivWithin f (Set.Icc a b) (s j)) := by
  have heq := eqOn_extend_subtype_of_eq huf
  rw [hermiteCubicSplineEquiv_symm_apply]
  exact Prod.ext (funext fun j ↦ huf ⟨s j, hs.isIntervalSubdivision.mem_Icc j⟩)
    (funext fun j ↦ derivWithin_congr heq (heq (hs.isIntervalSubdivision.mem_Icc j)))

/-- **Dimension formula**: when `E` is finite dimensional over `ℝ`, the `C¹` piecewise-cubic
spline space on a strict interval subdivision with `0 < m` cells has real dimension
`2 * (m + 1) * Module.finrank ℝ E`. -/
theorem finrank_piecewiseCubicSplineSubmodule [Module.Finite ℝ E] {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hm : 0 < m) :
    Module.finrank ℝ (piecewiseCubicSplineSubmodule (E := E) s a b) =
      2 * (m + 1) * Module.finrank ℝ E := by
  rw [← (hermiteCubicSplineEquiv (E := E) hs hm).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

end GlobalSpline

/-! ### 6. Regularity and Endpoint-Omission Sharpness Witnesses -/

section Sharpness

/-- The uniform three-knot strict interval subdivision `![0, 1, 2]` of `[0, 2]`. -/
theorem isStrictIntervalSubdivision_zero_one_two :
    Order.IsStrictIntervalSubdivision ![(0 : ℝ), 1, 2] 0 2 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
    rfl, rfl⟩
  fin_cases i <;> norm_num

/-- Scalar Hermite cubic spline witness on `![0, 1, 2]` with nodal values `![0, 0, 1]` and zero
nodal slopes `![0, 0, 0]`. -/
def sharpnessSpline : ℝ → ℝ := hermiteCubicSpline ![(0 : ℝ), 1, 2] ![0, 0, 1] ![0, 0, 0]

theorem sharpnessSpline_def :
    sharpnessSpline = hermiteCubicSpline ![(0 : ℝ), 1, 2] ![0, 0, 1] ![0, 0, 0] := by rfl

/-- `sharpnessSpline` is globally `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_sharpnessSpline : ContDiff ℝ 1 sharpnessSpline :=
  contDiff_hermiteCubicSpline isStrictIntervalSubdivision_zero_one_two.strictMono _ _

/-- `sharpnessSpline` belongs to `IsPiecewiseCubicSplineOn ![0, 1, 2] 0 2`. -/
theorem isPiecewiseCubicSplineOn_sharpnessSpline :
    IsPiecewiseCubicSplineOn ![(0 : ℝ), 1, 2] 0 2 sharpnessSpline :=
  isPiecewiseCubicSplineOn_hermiteCubicSpline isStrictIntervalSubdivision_zero_one_two _ _

private lemma deriv_sharpnessSpline_eq_zero_on_Icc :
    Set.EqOn (deriv sharpnessSpline) 0 (Set.Icc (0 : ℝ) 1) := fun _ ht ↦ by
  rw [sharpnessSpline_def,
    deriv_hermiteCubicSpline_eq_pieceDeriv isStrictIntervalSubdivision_zero_one_two.strictMono
      ![(0 : ℝ), 0, 1] ![0, 0, 0] (0 : Fin 2) ht]
  simp [hermiteCubicPieceDeriv_def]

private lemma deriv_sharpnessSpline_eq_quad_on_Icc :
    ∀ t ∈ Set.Icc (1 : ℝ) 2,
      deriv sharpnessSpline t = -6 * (t - 1) ^ 2 + 6 * (t - 1) := fun t ht ↦ by
  rw [sharpnessSpline_def,
    deriv_hermiteCubicSpline_eq_pieceDeriv isStrictIntervalSubdivision_zero_one_two.strictMono
      ![(0 : ℝ), 0, 1] ![0, 0, 0] (1 : Fin 2) ht]
  norm_num [hermiteCubicPieceDeriv_def, NumericalAnalysis.hermiteH01Deriv_apply]

/-- Left-hand second derivative of `sharpnessSpline` at the interior knot `1` equals `0`. -/
theorem derivWithin_deriv_sharpnessSpline_left :
    derivWithin (deriv sharpnessSpline) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
  rw [derivWithin_congr deriv_sharpnessSpline_eq_zero_on_Icc
      (deriv_sharpnessSpline_eq_zero_on_Icc (Set.right_mem_Icc.mpr zero_le_one)),
    derivWithin_zero, Pi.zero_apply]

/-- Right-hand second derivative of `sharpnessSpline` at the interior knot `1` equals `6`. -/
theorem derivWithin_deriv_sharpnessSpline_right :
    derivWithin (deriv sharpnessSpline) (Set.Icc (1 : ℝ) 2) 1 = 6 := by
  have hq : HasDerivAt (fun t : ℝ ↦ -6 * (t - 1) ^ 2 + 6 * (t - 1)) 6 1 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 1 := (hasDerivAt_id' (1 : ℝ)).sub_const 1
    exact (((hsub.pow 2).const_mul (-6 : ℝ)).add (hsub.const_mul (6 : ℝ))).congr_deriv
      (by norm_num)
  rw [derivWithin_congr deriv_sharpnessSpline_eq_quad_on_Icc
      (deriv_sharpnessSpline_eq_quad_on_Icc 1 (Set.left_mem_Icc.mpr (by norm_num))),
    hq.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) 1
      (Set.left_mem_Icc.mpr (by norm_num)))]

/-- `deriv sharpnessSpline` is not differentiable at the interior knot `1`. -/
theorem not_differentiableAt_deriv_sharpnessSpline_one :
    ¬ DifferentiableAt ℝ (deriv sharpnessSpline) 1 := by
  intro hd
  have hL := hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (Set.right_mem_Icc.mpr zero_le_one))
  have hR := hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 (Set.left_mem_Icc.mpr (by norm_num)))
  have h06 : (0 : ℝ) = 6 := by
    rw [← derivWithin_deriv_sharpnessSpline_left, hL, ← hR,
      derivWithin_deriv_sharpnessSpline_right]
  norm_num at h06

/-- `sharpnessSpline` is not `C²` (`ContDiffOn ℝ 2`) on `Set.Icc 0 2`. -/
theorem not_contDiffOn_two_sharpnessSpline_Icc :
    ¬ ContDiffOn ℝ 2 sharpnessSpline (Set.Icc (0 : ℝ) 2) := by
  intro h2
  have h1 : ContDiffOn ℝ 1 (deriv sharpnessSpline) (Set.Ioo (0 : ℝ) 2) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (h2.mono Set.Ioo_subset_Icc_self)).2.2
  exact not_differentiableAt_deriv_sharpnessSpline_one
    ((h1.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨zero_lt_one, by norm_num⟩))

/-- `sharpnessSpline` is not globally `C²` (`ContDiff ℝ 2`) on `ℝ`. -/
theorem not_contDiff_two_sharpnessSpline : ¬ ContDiff ℝ 2 sharpnessSpline :=
  fun h ↦ not_contDiffOn_two_sharpnessSpline_Icc h.contDiffOn

/-- **Right-endpoint omission non-uniqueness witness**: both `sharpnessSpline` and `0` belong to
`IsPiecewiseCubicSplineOn ![0, 1, 2] 0 2` and agree in value and `derivWithin ... (Set.Icc 0 2)`
at `j = 0` and `j = 1`, yet `sharpnessSpline 2 = 1 ≠ 0`. -/
theorem sharpnessSpline_right_endpoint_nonuniqueness :
    IsPiecewiseCubicSplineOn ![(0 : ℝ), 1, 2] 0 2 sharpnessSpline ∧
      IsPiecewiseCubicSplineOn ![(0 : ℝ), 1, 2] 0 2 (0 : ℝ → ℝ) ∧
      (∀ j : Fin 2,
        sharpnessSpline (![(0 : ℝ), 1, 2] j.castSucc) = 0 ∧
        derivWithin sharpnessSpline (Set.Icc (0 : ℝ) 2) (![(0 : ℝ), 1, 2] j.castSucc) = 0 ∧
        (0 : ℝ → ℝ) (![(0 : ℝ), 1, 2] j.castSucc) = 0 ∧
        derivWithin (0 : ℝ → ℝ) (Set.Icc (0 : ℝ) 2) (![(0 : ℝ), 1, 2] j.castSucc) = 0) ∧
      sharpnessSpline 2 = 1 ∧ sharpnessSpline 2 ≠ (0 : ℝ → ℝ) 2 := by
  have hs := isStrictIntervalSubdivision_zero_one_two
  have h2 : sharpnessSpline 2 = 1 :=
    sharpnessSpline_def ▸ hermiteCubicSpline_knot hs.strictMono ![(0 : ℝ), 0, 1] ![0, 0, 0] 2
  refine ⟨isPiecewiseCubicSplineOn_sharpnessSpline, IsPiecewiseCubicSplineOn.zero _ 0 2,
    fun j ↦ ?_, h2, by rw [h2]; simp⟩
  have h0 : ![(0 : ℝ), 0, 1] j.castSucc = 0 := by fin_cases j <;> rfl
  have hd0 : ![(0 : ℝ), 0, 0] j.castSucc = 0 := by fin_cases j <;> rfl
  exact ⟨by simpa [sharpnessSpline_def, h0] using
      hermiteCubicSpline_knot hs.strictMono ![(0 : ℝ), 0, 1] ![0, 0, 0] j.castSucc,
    by simpa [sharpnessSpline_def, hd0] using
      derivWithin_hermiteCubicSpline_Icc_knot hs (by decide) ![(0 : ℝ), 0, 1] ![0, 0, 0] j.castSucc,
    rfl, by rw [derivWithin_zero, Pi.zero_apply]⟩

/-- General right-endpoint parameterization on `![0, 1, 2]`: for every `(c, d) : ℝ × ℝ`, the
spline with nodal values `![0, 0, c]` and slopes `![0, 0, d]` vanishes with its derivative at
`0` and `1` while realizing `(c, d)` at `2`. -/
theorem hermiteCubicSpline_right_endpoint_prescribed (c d : ℝ) :
    let u := hermiteCubicSpline ![(0 : ℝ), 1, 2] ![0, 0, c] ![0, 0, d]
    IsPiecewiseCubicSplineOn ![(0 : ℝ), 1, 2] 0 2 u ∧
      u 0 = 0 ∧ derivWithin u (Set.Icc 0 2) 0 = 0 ∧ u 1 = 0 ∧ derivWithin u (Set.Icc 0 2) 1 = 0 ∧
      u 2 = c ∧ derivWithin u (Set.Icc 0 2) 2 = d := by
  intro u; have hs := isStrictIntervalSubdivision_zero_one_two
  exact ⟨isPiecewiseCubicSplineOn_hermiteCubicSpline hs _ _,
    hermiteCubicSpline_knot hs.strictMono _ _ 0,
    derivWithin_hermiteCubicSpline_Icc_knot hs (by decide) _ _ 0,
    hermiteCubicSpline_knot hs.strictMono _ _ 1,
    derivWithin_hermiteCubicSpline_Icc_knot hs (by decide) _ _ 1,
    hermiteCubicSpline_knot hs.strictMono _ _ 2,
    derivWithin_hermiteCubicSpline_Icc_knot hs (by decide) _ _ 2⟩

end Sharpness

end HermiteSpline
