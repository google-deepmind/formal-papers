module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Integral.RieszThorin

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Discrete `ℓ^p` Norms on Finite Types and Finite-Set Riesz–Thorin Interpolation

We define the real-valued discrete `ℓ^p` norm `MeasureTheory.finiteLpNorm` on any finite type `α`
as `(eLpNorm f p Measure.count).toReal` over the discrete measurable space `⊤`, prove its basic
norm and monotonicity API, establish explicit finite-sum, supremum, indicator, and product
identities, prove the finite-set `ℓ^p` embedding inequalities (Folland Propositions 6.11–6.12),
and deduce the finite-set complex and dominated Riesz–Thorin interpolation theorems
(Grafakos Theorem 1.3.4) from `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`.

## Main declarations

- `MeasureTheory.finiteLpNorm`, `MeasureTheory.finiteLpNorm_def`: discrete `ℓ^p` norm on a finite
  type and its definitional characterization.
- `MeasureTheory.finiteLpNorm_nonneg`, `MeasureTheory.finiteLpNorm_zero`,
  `MeasureTheory.finiteLpNorm_norm`, `MeasureTheory.finiteLpNorm_abs`,
  `MeasureTheory.finiteLpNorm_neg`, `MeasureTheory.finiteLpNorm_smul`,
  `MeasureTheory.finiteLpNorm_add_le`, `MeasureTheory.finiteLpNorm_mono_of_le`: basic seminorm
  and monotonicity properties.
- `MeasureTheory.finiteLpNorm_eq_sum_rpow`, `MeasureTheory.finiteLpNorm_rpow_eq_sum`,
  `MeasureTheory.finiteLpNorm_one`, `MeasureTheory.finiteLpNorm_two_sq`,
  `MeasureTheory.finiteLpNorm_top_eq_iSup`, `MeasureTheory.finiteLpNorm_top_le_iff`,
  `MeasureTheory.norm_apply_le_finiteLpNorm_top`, `MeasureTheory.finiteLpNorm_indicator_finset`,
  `MeasureTheory.finiteLpNorm_indicator_finset_complex`, `MeasureTheory.finiteLpNorm_prod`:
  explicit finite-sum, supremum, indicator, and iterated product formulas.
- `MeasureTheory.finiteLpNorm_le_of_le`, `MeasureTheory.finiteLpNorm_le_card_rpow_mul`:
  finite-set `ℓ^p` embedding inequalities.
- `MeasureTheory.finiteLpNorm_rieszThorin`, `MeasureTheory.finiteLpNorm_rieszThorin_dom`:
  finite-set Riesz–Thorin complex and dominated interpolation inequalities.

## References

* Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue, *Horizontal Kakeya maximal operators
  in finite Heisenberg groups: Exact exponents and applications*, arXiv:2603.02111 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open scoped ENNReal NNReal

section Basic

/-- Real-valued discrete `ℓ^p` norm `(eLpNorm f p Measure.count).toReal` on a finite type `α`
equipped with the discrete measurable space `⊤`. -/
@[nolint unusedArguments]
noncomputable def finiteLpNorm {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (f : α → E) : ℝ :=
  let _ : MeasurableSpace α := ⊤
  (eLpNorm f p (Measure.count : Measure α)).toReal

private lemma eLpNorm_count_ne_top {α E : Type*} [Finite α] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (f : α → E) :
    @eLpNorm α E _ _ ⊤ f p (@Measure.count α ⊤) ≠ ∞ := by
  let _ : MeasurableSpace α := ⊤
  exact (eLpNorm_count_lt_top_of_lt fun _ ↦ eNorm_lt_top).ne

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E]

/-- Definitional characterization of `MeasureTheory.finiteLpNorm`. -/
theorem finiteLpNorm_def (p : ℝ≥0∞) (f : α → E) :
    finiteLpNorm p f = (@eLpNorm α E _ _ ⊤ f p (@Measure.count α ⊤)).toReal := by
  rw [finiteLpNorm]

private lemma ofReal_finiteLpNorm (p : ℝ≥0∞) (f : α → E) :
    ENNReal.ofReal (finiteLpNorm p f) = @eLpNorm α E _ _ ⊤ f p (@Measure.count α ⊤) := by
  rw [finiteLpNorm_def, ENNReal.ofReal_toReal (eLpNorm_count_ne_top p f)]

/-- `MeasureTheory.finiteLpNorm` is always nonnegative. -/
@[simp]
theorem finiteLpNorm_nonneg (p : ℝ≥0∞) (f : α → E) : 0 ≤ finiteLpNorm p f :=
  ENNReal.toReal_nonneg

/-- The discrete `ℓ^p` norm of the zero function vanishes. -/
@[simp]
theorem finiteLpNorm_zero (p : ℝ≥0∞) : finiteLpNorm p (0 : α → E) = 0 := by
  let _ : MeasurableSpace α := ⊤
  simp [finiteLpNorm_def]

/-- Taking pointwise norms preserves `MeasureTheory.finiteLpNorm`. -/
@[simp]
theorem finiteLpNorm_norm (p : ℝ≥0∞) (f : α → E) :
    finiteLpNorm p (fun x ↦ ‖f x‖) = finiteLpNorm p f := by
  let _ : MeasurableSpace α := ⊤
  simp only [finiteLpNorm_def]
  rw [eLpNorm_norm f .of_discrete]

/-- Taking pointwise absolute values preserves `MeasureTheory.finiteLpNorm` on `ℝ`-valued
functions. -/
@[simp]
theorem finiteLpNorm_abs (p : ℝ≥0∞) (f : α → ℝ) :
    finiteLpNorm p (fun x ↦ |f x|) = finiteLpNorm p f := by
  simpa only [Real.norm_eq_abs] using finiteLpNorm_norm p f

/-- Negation preserves `MeasureTheory.finiteLpNorm`. -/
@[simp]
theorem finiteLpNorm_neg (p : ℝ≥0∞) (f : α → E) :
    finiteLpNorm p (-f) = finiteLpNorm p f := by
  let _ : MeasurableSpace α := ⊤
  simp [finiteLpNorm_def]

/-- Positive homogeneity of `MeasureTheory.finiteLpNorm` under scalar multiplication. -/
theorem finiteLpNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (p : ℝ≥0∞) (c : 𝕜) (f : α → E) :
    finiteLpNorm p (c • f) = ‖c‖ * finiteLpNorm p f := by
  let _ : MeasurableSpace α := ⊤
  simp only [finiteLpNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Triangle inequality (Minkowski's inequality) for `MeasureTheory.finiteLpNorm` when `1 ≤ p`. -/
theorem finiteLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : α → E) :
    finiteLpNorm p (f + g) ≤ finiteLpNorm p f + finiteLpNorm p g := by
  let _ : MeasurableSpace α := ⊤
  have hle : eLpNorm (f + g) p (Measure.count : Measure α) ≤
      eLpNorm f p Measure.count + eLpNorm g p Measure.count := eLpNorm_add_le hp
  have hfin := ENNReal.add_ne_top.2 ⟨eLpNorm_count_ne_top p f, eLpNorm_count_ne_top p g⟩
  simpa only [finiteLpNorm_def, ENNReal.toReal_add (eLpNorm_count_ne_top p f)
    (eLpNorm_count_ne_top p g)] using ENNReal.toReal_mono hfin hle

/-- Pointwise norm domination implies monotonicity of `MeasureTheory.finiteLpNorm`. -/
theorem finiteLpNorm_mono_of_le {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : α → E} {g : α → F} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    finiteLpNorm p f ≤ finiteLpNorm p g := by
  let _ : MeasurableSpace α := ⊤
  exact ENNReal.toReal_mono (eLpNorm_count_ne_top p g) (eLpNorm_mono .of_discrete h)

end Basic

section Formulas

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E]

/-- Explicit finite-sum formula for `MeasureTheory.finiteLpNorm` at finite positive exponents. -/
theorem finiteLpNorm_eq_sum_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    finiteLpNorm p f = (∑ x : α, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  let _ : MeasurableSpace α := ⊤
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [finiteLpNorm_def, eLpNorm_count_eq_tsum hp0 hp, tsum_fintype]
  have hterm : ∀ x : α, ‖f x‖ₑ ^ p.toReal = ENNReal.ofReal (‖f x‖ ^ p.toReal) := fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Raising `MeasureTheory.finiteLpNorm` to the `p`-th power gives the sum of `p`-th powers. -/
theorem finiteLpNorm_rpow_eq_sum {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    finiteLpNorm p f ^ p.toReal = ∑ x : α, ‖f x‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [finiteLpNorm_eq_sum_rpow hp0 hp,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- The discrete `ℓ^1` norm equals the sum of pointwise norms. -/
theorem finiteLpNorm_one (f : α → E) : finiteLpNorm 1 f = ∑ x : α, ‖f x‖ := by
  simpa using finiteLpNorm_eq_sum_rpow one_ne_zero ENNReal.one_ne_top f

/-- The squared discrete `ℓ^2` norm equals the sum of squared pointwise norms. -/
theorem finiteLpNorm_two_sq (f : α → E) : finiteLpNorm 2 f ^ 2 = ∑ x : α, ‖f x‖ ^ 2 := by
  simpa using finiteLpNorm_rpow_eq_sum (p := 2) two_ne_zero ENNReal.ofNat_ne_top f

/-- The discrete `ℓ^∞` norm equals the supremum of pointwise norms. -/
theorem finiteLpNorm_top_eq_iSup (f : α → E) : finiteLpNorm ∞ f = ⨆ x : α, ‖f x‖ := by
  rcases isEmpty_or_nonempty α with h_empty | h_nonempty
  · rw [Real.iSup_of_isEmpty, Subsingleton.elim f 0, finiteLpNorm_zero]
  · let _ : MeasurableSpace α := ⊤
    have hbdd : BddAbove (Set.range fun x : α ↦ ‖f x‖) := (Set.finite_range _).bddAbove
    rw [finiteLpNorm_def, eLpNorm_count_top]
    refine le_antisymm ?_ ?_
    · refine ENNReal.toReal_le_of_le_ofReal (Real.iSup_nonneg fun _ ↦ norm_nonneg _) ?_
      refine iSup_le fun x ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd x)
    · refine ciSup_le fun x ↦ ?_
      have hfin : (⨆ i : α, ‖f i‖ₑ) ≠ ∞ := by
        simpa [eLpNorm_count_top] using eLpNorm_count_ne_top ∞ f
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hfin (le_iSup (fun i ↦ ‖f i‖ₑ) x)

/-- Characterization of upper bounds on the discrete `ℓ^∞` norm when `0 ≤ M`. -/
theorem finiteLpNorm_top_le_iff {M : ℝ} (hM : 0 ≤ M) (f : α → E) :
    finiteLpNorm ∞ f ≤ M ↔ ∀ x : α, ‖f x‖ ≤ M := by
  rw [finiteLpNorm_top_eq_iSup]
  rcases isEmpty_or_nonempty α with h_empty | h_nonempty
  · simp [hM]
  · exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- Every pointwise norm is bounded above by the discrete `ℓ^∞` norm. -/
theorem norm_apply_le_finiteLpNorm_top (f : α → E) (x : α) :
    ‖f x‖ ≤ finiteLpNorm ∞ f :=
  (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg ∞ f) f).1 le_rfl x

/-- Discrete `ℓ^p` norm of the real-valued indicator of a `Finset`. -/
theorem finiteLpNorm_indicator_finset {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset α)
    [DecidablePred (· ∈ s)] (hs : s.Nonempty ∨ p ≠ ∞) :
    finiteLpNorm p (fun x ↦ if x ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) ^ (p⁻¹).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rcases hs with ⟨x₀, hx₀⟩ | hne
    · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
      refine le_antisymm ?_ ?_
      · refine (finiteLpNorm_top_le_iff zero_le_one _).2 fun x ↦ ?_
        split_ifs <;> simp
      · have h1 := norm_apply_le_finiteLpNorm_top (fun x ↦ if x ∈ s then (1 : ℝ) else 0) x₀
        simpa [hx₀] using h1
    · exact absurd rfl hne
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [finiteLpNorm_eq_sum_rpow hp0 hp_top, one_div, ← ENNReal.toReal_inv]
    congr 1
    have hterm : ∀ x : α, ‖if x ∈ s then (1 : ℝ) else 0‖ ^ p.toReal =
        if x ∈ s then (1 : ℝ) else 0 := fun x ↦ by
      split_ifs <;> simp [Real.zero_rpow hp_pos.ne']
    simp_rw [hterm, Finset.sum_boole]
    congr 2
    ext x
    simp

/-- Discrete `ℓ^p` norm of the complex-valued indicator of a `Finset`. -/
theorem finiteLpNorm_indicator_finset_complex {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset α)
    [DecidablePred (· ∈ s)] (hs : s.Nonempty ∨ p ≠ ∞) :
    finiteLpNorm p (fun x ↦ if x ∈ s then (1 : ℂ) else 0) = (s.card : ℝ) ^ (p⁻¹).toReal := by
  have hnorm : (fun x ↦ ‖if x ∈ s then (1 : ℂ) else 0‖) =
      fun x ↦ if x ∈ s then (1 : ℝ) else 0 := by
    ext x
    split_ifs <;> simp
  rw [← finiteLpNorm_norm, hnorm, finiteLpNorm_indicator_finset hp s hs]

/-- Iterated discrete `ℓ^p` norm on a finite product equals the joint discrete `ℓ^p` norm. -/
theorem finiteLpNorm_prod {β : Type*} [Fintype β] {p : ℝ≥0∞} (hp : 1 ≤ p) (f : α × β → E) :
    finiteLpNorm p (fun a : α ↦ finiteLpNorm p (fun b : β ↦ f (a, b))) = finiteLpNorm p f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp_rw [finiteLpNorm_top_eq_iSup,
      Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    rcases isEmpty_or_nonempty α with hα | hα
    · simp
    rcases isEmpty_or_nonempty β with hβ | hβ
    · simp
    have hbdd_ab : BddAbove (Set.range fun z : α × β ↦ ‖f z‖) := (Set.finite_range _).bddAbove
    have hbdd_a : BddAbove (Set.range fun a : α ↦ ⨆ b : β, ‖f (a, b)‖) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun a ↦ ciSup_le fun b ↦ le_ciSup hbdd_ab (a, b)
    · exact ciSup_le fun ⟨a, b⟩ ↦
        (le_ciSup (Set.finite_range _).bddAbove b).trans (le_ciSup hbdd_a a)
  · rw [finiteLpNorm_eq_sum_rpow hp0 hp_top, finiteLpNorm_eq_sum_rpow hp0 hp_top]
    congr 1
    have hinner : ∀ a : α, ‖finiteLpNorm p (fun b : β ↦ f (a, b))‖ ^ p.toReal =
        ∑ b : β, ‖f (a, b)‖ ^ p.toReal := fun a ↦ by
      rw [Real.norm_of_nonneg (finiteLpNorm_nonneg _ _), finiteLpNorm_rpow_eq_sum hp0 hp_top]
    simp_rw [hinner]
    exact (Fintype.sum_prod_type fun z : α × β ↦ ‖f z‖ ^ p.toReal).symm

end Formulas

section Embeddings

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E]

/-- Monotonicity of discrete `ℓ^p` norms in the exponent: for `1 ≤ r ≤ s`, `‖g‖_s ≤ ‖g‖_r`. -/
theorem finiteLpNorm_le_of_le {r s : ℝ≥0∞} (hr : 1 ≤ r) (hrs : r ≤ s) (g : α → E) :
    finiteLpNorm s g ≤ finiteLpNorm r g := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpt : ∀ x : α, ‖g x‖ ≤ finiteLpNorm r g := by
    intro x
    rcases eq_or_ne r ∞ with rfl | hr_top
    · exact norm_apply_le_finiteLpNorm_top g x
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      have hle : ‖g x‖ ^ r.toReal ≤ finiteLpNorm r g ^ r.toReal := by
        rw [finiteLpNorm_rpow_eq_sum hr0 hr_top]
        exact Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ x)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (finiteLpNorm_nonneg r g) hrpos).1 hle
  rcases eq_or_ne s ∞ with rfl | hs_top
  · exact (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg r g) g).2 hpt
  have hr_top : r ≠ ∞ := (lt_of_le_of_lt hrs (lt_top_iff_ne_top.2 hs_top)).ne
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (hr.trans hrs)).ne'
  have hrs_real : r.toReal ≤ s.toReal := ENNReal.toReal_mono hs_top hrs
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hspos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  rcases (finiteLpNorm_nonneg r g).eq_or_lt with hM0 | hMpos
  · have hg0 : ∀ x, ‖g x‖ = 0 := fun x ↦ le_antisymm (hpt x |>.trans hM0.symm.le) (norm_nonneg _)
    rw [← hM0, finiteLpNorm_eq_sum_rpow hs0 hs_top]
    simp [hg0, hspos.ne']
  · have hdiv_le_one : ∀ x : α, ‖g x‖ / finiteLpNorm r g ≤ 1 :=
      fun x ↦ (div_le_one hMpos).2 (hpt x)
    have hsum_le : ∑ x : α, (‖g x‖ / finiteLpNorm r g) ^ s.toReal ≤ 1 := calc
      ∑ x : α, (‖g x‖ / finiteLpNorm r g) ^ s.toReal
        ≤ ∑ x : α, (‖g x‖ / finiteLpNorm r g) ^ r.toReal := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : ‖g x‖ = 0
          · simp [hx, hrpos.ne', hspos.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge (div_pos (lt_of_le_of_ne (norm_nonneg _)
              (Ne.symm hx)) hMpos) (hdiv_le_one x) hrs_real
      _ = (∑ x : α, ‖g x‖ ^ r.toReal) / finiteLpNorm r g ^ r.toReal := by
          simp_rw [Real.div_rpow (norm_nonneg _) hMpos.le, Finset.sum_div]
      _ = 1 := by
          rw [← finiteLpNorm_rpow_eq_sum hr0 hr_top, div_self (Real.rpow_pos_of_pos hMpos _).ne']
    have hratio : (finiteLpNorm s g / finiteLpNorm r g) ^ s.toReal ≤ 1 := by
      rw [Real.div_rpow (finiteLpNorm_nonneg s g) hMpos.le, finiteLpNorm_rpow_eq_sum hs0 hs_top]
      simpa [Real.div_rpow (norm_nonneg _) hMpos.le, Finset.sum_div] using hsum_le
    have hle1 : finiteLpNorm s g / finiteLpNorm r g ≤ 1 := by
      rw [← Real.one_rpow s.toReal] at hratio
      exact (Real.rpow_le_rpow_iff (div_nonneg (finiteLpNorm_nonneg s g) hMpos.le)
        zero_le_one hspos).1 hratio
    exact (div_le_one hMpos).1 hle1

/-- Reverse finite-set `ℓ^p` embedding via Hölder's inequality: for `1 ≤ r ≤ s`,
`‖g‖_r ≤ |α|^{1/r - 1/s} ‖g‖_s`. -/
theorem finiteLpNorm_le_card_rpow_mul {r s : ℝ≥0∞} (hr : 1 ≤ r) (hrs : r ≤ s) (g : α → E) :
    finiteLpNorm r g ≤
      (Fintype.card α : ℝ) ^ ((r⁻¹).toReal - (s⁻¹).toReal) * finiteLpNorm s g := by
  let _ : MeasurableSpace α := ⊤
  have hle : eLpNorm g r (Measure.count : Measure α) ≤
      eLpNorm g s Measure.count * (Measure.count (Set.univ : Set α)) ^
        (1 / r.toReal - 1 / s.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrs .of_discrete
  have hfin : eLpNorm g s (Measure.count : Measure α) *
      (Measure.count (Set.univ : Set α)) ^ (1 / r.toReal - 1 / s.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top (eLpNorm_count_ne_top s g)
      (ENNReal.rpow_ne_top_of_nonneg (by
        rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
        have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
        exact sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hr0)
          (ENNReal.inv_strictAnti.antitone hrs)))
        (by simp [Measure.count_univ]))
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def, Measure.count_real_univ,
    Nat.card_eq_fintype_card, one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv] at hreal
  simpa only [finiteLpNorm_def, mul_comm] using hreal

end Embeddings

section RieszThorin

/-- Finite-set Riesz–Thorin complex interpolation theorem for `ℂ`-linear operators between finite
discrete `ℓ^p` spaces (`p₀, p₁ ∈ [0, ∞]` and `1 ≤ r₀, r₁ ≤ ∞`). -/
theorem finiteLpNorm_rieszThorin {α β : Type*} [Fintype α] [Fintype β]
    {T : (α → ℂ) →ₗ[ℂ] (β → ℂ)} {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : ∀ g, finiteLpNorm r₀ (T g) ≤ C₀ * finiteLpNorm p₀ g)
    (h₁ : ∀ g, finiteLpNorm r₁ (T g) ≤ C₁ * finiteLpNorm p₁ g) (f : α → ℂ) :
    finiteLpNorm r (T f) ≤ C₀ ^ (1 - θ) * C₁ ^ θ * finiteLpNorm p f := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hp_eq : p = p₀ := ENNReal.inv_strictAnti.injective (by simpa using hp)
    have hr_eq : r = r₀ := ENNReal.inv_strictAnti.injective (by simpa using hr)
    simpa [hp_eq, hr_eq] using h₀ f
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have hp_eq : p = p₁ := ENNReal.inv_strictAnti.injective (by simpa using hp)
    have hr_eq : r = r₁ := ENNReal.inv_strictAnti.injective (by simpa using hr)
    simpa [hp_eq, hr_eq] using h₁ f
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let T' : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[(Measure.count : Measure β)] ℂ) :=
    { toFun := fun s ↦ AEEqFun.mk (T ⇑s) .of_discrete
      map_add' := fun s₁ s₂ ↦ by
        apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_mk (T ⇑(s₁ + s₂)) .of_discrete,
          AEEqFun.coeFn_add (AEEqFun.mk (T ⇑s₁) .of_discrete) (AEEqFun.mk (T ⇑s₂) .of_discrete),
          AEEqFun.coeFn_mk (T ⇑s₁) .of_discrete,
          AEEqFun.coeFn_mk (T ⇑s₂) .of_discrete] with y h₁₂ hadd hy₁ hy₂
        rw [h₁₂, hadd, Pi.add_apply, hy₁, hy₂, FunLike.coe_add, map_add, Pi.add_apply]
      map_smul' := fun c s ↦ by
        apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_mk (T ⇑(c • s)) .of_discrete,
          AEEqFun.coeFn_smul c (AEEqFun.mk (T ⇑s) .of_discrete),
          AEEqFun.coeFn_mk (T ⇑s) .of_discrete] with y hcs hc hy
        rw [hcs, RingHom.id_apply, hc, Pi.smul_apply, hy, FunLike.coe_smul, map_smul,
          Pi.smul_apply] }
  let M₀ : ℝ≥0 := Real.toNNReal C₀
  let M₁ : ℝ≥0 := Real.toNNReal C₁
  have hM₀ : (M₀ : ℝ≥0∞) = ENNReal.ofReal C₀ := rfl
  have hM₁ : (M₁ : ℝ≥0∞) = ENNReal.ofReal C₁ := rfl
  have hT'_eLp : ∀ (q : ℝ≥0∞) (s : SimpleFunc α ℂ),
      eLpNorm ⇑(T' s) q (Measure.count : Measure β) = eLpNorm (T ⇑s) q Measure.count :=
    fun q s ↦ eLpNorm_congr_ae (AEEqFun.coeFn_mk (T ⇑s) .of_discrete)
  have h₀' : ∀ s : SimpleFunc α ℂ,
      eLpNorm ⇑(T' s) r₀ (Measure.count : Measure β) ≤
        M₀ * eLpNorm ⇑s p₀ (Measure.count : Measure α) := fun s ↦ by
    rw [hT'_eLp, hM₀, ← ofReal_finiteLpNorm, ← ofReal_finiteLpNorm, ← ENNReal.ofReal_mul hC₀]
    exact ENNReal.ofReal_le_ofReal (h₀ ⇑s)
  have h₁' : ∀ s : SimpleFunc α ℂ,
      eLpNorm ⇑(T' s) r₁ (Measure.count : Measure β) ≤
        M₁ * eLpNorm ⇑s p₁ (Measure.count : Measure α) := fun s ↦ by
    rw [hT'_eLp, hM₁, ← ofReal_finiteLpNorm, ← ofReal_finiteLpNorm, ← ENNReal.ofReal_mul hC₁]
    exact ENNReal.ofReal_le_ofReal (h₁ ⇑s)
  have h_interp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hr₀ hr₁ ⟨hθ0, hθ1⟩ hp hr h₀' h₁'
    (SimpleFunc.ofFinite f)
  have h_top : (↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
      eLpNorm ⇑(SimpleFunc.ofFinite f) p (Measure.count : Measure α)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (eLpNorm_count_ne_top p f)
  have h_real := ENNReal.toReal_mono h_top h_interp
  rw [hT'_eLp] at h_real
  have hf_coe : ⇑(SimpleFunc.ofFinite f) = f := rfl
  rw [hf_coe, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_rpow,
    NNReal.coe_rpow, Real.coe_toNNReal C₀ hC₀, Real.coe_toNNReal C₁ hC₁] at h_real
  exact h_real

/-- Dominated finite-set Riesz–Thorin interpolation for any map `M : (α → E) → (β → ℝ)`
pointwise dominated by a `ℂ`-linear operator `T` applied to `x ↦ (‖f x‖ : ℂ)`. -/
theorem finiteLpNorm_rieszThorin_dom {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] {M : (α → E) → (β → ℝ)}
    {T : (α → ℂ) →ₗ[ℂ] (β → ℂ)} {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : ∀ g, finiteLpNorm r₀ (T g) ≤ C₀ * finiteLpNorm p₀ g)
    (h₁ : ∀ g, finiteLpNorm r₁ (T g) ≤ C₁ * finiteLpNorm p₁ g)
    (hdom : ∀ f y, |M f y| ≤ ‖T (fun x ↦ (‖f x‖ : ℂ)) y‖) (f : α → E) :
    finiteLpNorm r (M f) ≤ C₀ ^ (1 - θ) * C₁ ^ θ * finiteLpNorm p f := by
  have h1 : finiteLpNorm r (M f) ≤ finiteLpNorm r (T (fun x ↦ (‖f x‖ : ℂ))) :=
    finiteLpNorm_mono_of_le fun y ↦ by simpa only [Real.norm_eq_abs] using hdom f y
  have h2 : finiteLpNorm r (T (fun x ↦ (‖f x‖ : ℂ))) ≤
      C₀ ^ (1 - θ) * C₁ ^ θ * finiteLpNorm p (fun x ↦ (‖f x‖ : ℂ)) :=
    finiteLpNorm_rieszThorin hr₀ hr₁ hθ hp hr hC₀ hC₁ h₀ h₁ (fun x ↦ (‖f x‖ : ℂ))
  have h3 : finiteLpNorm p (fun x ↦ (‖f x‖ : ℂ)) = finiteLpNorm p f := by
    rw [← finiteLpNorm_norm p (fun x ↦ (‖f x‖ : ℂ))]
    have hnorm : (fun x ↦ ‖(‖f x‖ : ℂ)‖) = fun x ↦ ‖f x‖ := by
      ext x
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hnorm, finiteLpNorm_norm]
  exact h1.trans (h2.trans_eq (by rw [h3]))

end RieszThorin

end MeasureTheory
