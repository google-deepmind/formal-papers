module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Compatible Couples of Finite `PiLp` Sequence Spaces, Duality, and Holmstedt Formulas

We construct the canonical compatible couple `TauCeti.seqCouple p₀ p₁ m` of finite sequence
spaces `(PiLp p₀ (fun _ : Fin m ↦ ℝ), PiLp p₁ (fun _ : Fin m ↦ ℝ))` embedded into `Fin m → ℝ`,
develop the complete API of its Peetre `K`-functional `TauCeti.seqKFunctional`, prove
Bergh–Löfström Theorem 2.7.1 duality for finite `PiLp` couples (including exact dual-norm `sSup`
identities), and prove Holmstedt's two-sided formulas for `(2, ⊤)` and `(1, 2)`.

## Main declarations

- `TauCeti.seqCouple`, `TauCeti.seqKFunctional`: canonical finite `PiLp` compatible couple and
  its `K`-functional API (`seqKFunctional_def`, `seqKFunctional_nonneg`, `seqKFunctional_zero`,
  `seqKFunctional_eq_zero_iff`, `seqKFunctional_smul`, `seqKFunctional_neg`,
  `seqKFunctional_add_le`, `seqKFunctional_mono`, `seqKFunctional_le`, `le_seqKFunctional_iff`,
  `seqKFunctional_lt_iff`, `seqKFunctional_comp_equiv`, `seqKFunctional_le_fst`,
  `seqKFunctional_le_snd`).
- `TauCeti.abs_dotProduct_le_seqKFunctional_mul_max`,
  `TauCeti.abs_dotProduct_le_max_mul_seqKFunctional`,
  `TauCeti.sSup_abs_dotProduct_seqKFunctional_eq_max`,
  `TauCeti.sSup_abs_dotProduct_max_eq_seqKFunctional`: Bergh–Löfström Theorem 2.7.1 duality for
  finite `PiLp` couples.
- `TauCeti.absDescSort`, `TauCeti.holmstedtTwoTopMin`,
  `TauCeti.holmstedtTwoTopMin_equiv_seqKFunctional`,
  `TauCeti.holmstedtOneTwoExpr`, `TauCeti.seqKFunctional_one_two_equiv`: antitone rearrangement
  and Holmstedt's two-sided `K`-functional equivalences for `(2, ⊤)` and `(1, 2)`.
- `TauCeti.absDescSort_fin3_witness`, `TauCeti.seqKFunctional_one_top_fin3_witness`,
  `TauCeti.sSup_abs_dotProduct_seqKFunctional_fin3_witness`, `TauCeti.holmstedt_fin3_witness`:
  concrete non-vacuity and duality witnesses on `Fin 3 → ℝ`.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace TauCeti

/-! ### 1. Finite Sequence Compatible Couple and `seqKFunctional` API -/

section SeqCouple

/-- Canonical compatible couple `(PiLp p₀ (Fin m → ℝ), PiLp p₁ (Fin m → ℝ))` inside
`Fin m → ℝ`. -/
def seqCouple (p₀ p₁ : ℝ≥0∞) (m : ℕ) :
    CompatibleCouple ℝ (PiLp p₀ (fun _ : Fin m ↦ ℝ)) (PiLp p₁ (fun _ : Fin m ↦ ℝ))
      (Fin m → ℝ) where
  embed₀ := (PiLp.continuousLinearEquiv p₀ ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap
  embed₁ := (PiLp.continuousLinearEquiv p₁ ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap
  embed₀_injective := (PiLp.continuousLinearEquiv p₀ ℝ (fun _ : Fin m ↦ ℝ)).injective
  embed₁_injective := (PiLp.continuousLinearEquiv p₁ ℝ (fun _ : Fin m ↦ ℝ)).injective

/-- Definitional unfolding of `TauCeti.seqCouple`. -/
theorem seqCouple_def (p₀ p₁ : ℝ≥0∞) (m : ℕ) :
    seqCouple p₀ p₁ m =
      ⟨(PiLp.continuousLinearEquiv p₀ ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap,
        (PiLp.continuousLinearEquiv p₁ ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap,
        (PiLp.continuousLinearEquiv p₀ ℝ (fun _ : Fin m ↦ ℝ)).injective,
        (PiLp.continuousLinearEquiv p₁ ℝ (fun _ : Fin m ↦ ℝ)).injective⟩ := rfl

@[simp, grind =]
theorem seqCouple_embed₀_apply (p₀ p₁ : ℝ≥0∞) {m : ℕ} (x : PiLp p₀ (fun _ : Fin m ↦ ℝ)) :
    (seqCouple p₀ p₁ m).embed₀ x = WithLp.ofLp x := rfl

@[simp, grind =]
theorem seqCouple_embed₁_apply (p₀ p₁ : ℝ≥0∞) {m : ℕ} (x : PiLp p₁ (fun _ : Fin m ↦ ℝ)) :
    (seqCouple p₀ p₁ m).embed₁ x = WithLp.ofLp x := rfl

/-- In the sum space of `seqCouple`, `WithLp.toLp p₀ a` and `WithLp.toLp p₁ a` coincide. -/
theorem seqCouple_fstToSum_toLp_eq_sndToSum_toLp (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p₁)] {m : ℕ} (a : Fin m → ℝ) :
    (seqCouple p₀ p₁ m).fstToSum (WithLp.toLp p₀ a) =
      (seqCouple p₀ p₁ m).sndToSum (WithLp.toLp p₁ a) :=
  (seqCouple p₀ p₁ m).sumSpace_ext (by simp)

/-- Sum-space decomposition `fstToSum x₀ + sndToSum x₁ = fstToSum (toLp p₀ a)` reduces to
coordinatewise addition `WithLp.ofLp x₀ + WithLp.ofLp x₁ = a`. -/
theorem seqCouple_fstToSum_add_sndToSum_eq_iff {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p₁)] {m : ℕ} (x₀ : PiLp p₀ (fun _ : Fin m ↦ ℝ))
    (x₁ : PiLp p₁ (fun _ : Fin m ↦ ℝ)) (a : Fin m → ℝ) :
    (seqCouple p₀ p₁ m).fstToSum x₀ + (seqCouple p₀ p₁ m).sndToSum x₁ =
        (seqCouple p₀ p₁ m).fstToSum (WithLp.toLp p₀ a) ↔
      WithLp.ofLp x₀ + WithLp.ofLp x₁ = a := by
  refine ⟨fun h ↦ by simpa [map_add] using congrArg (seqCouple p₀ p₁ m).sumSpaceEmbed h,
    fun h ↦ (seqCouple p₀ p₁ m).sumSpace_ext (by simpa [map_add] using h)⟩

/-- Peetre's `K`-functional on the finite sequence couple
`(PiLp p₀ (Fin m → ℝ), PiLp p₁ (Fin m → ℝ))` evaluated at `a : Fin m → ℝ`. -/
def seqKFunctional (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {m : ℕ} (t : ℝ)
    (a : Fin m → ℝ) : ℝ :=
  (seqCouple p₀ p₁ m).kFunctional t ((seqCouple p₀ p₁ m).fstToSum (WithLp.toLp p₀ a))

/-- Definitional unfolding of `TauCeti.seqKFunctional`. -/
theorem seqKFunctional_def (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {m : ℕ} (t : ℝ)
    (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t a =
      (seqCouple p₀ p₁ m).kFunctional t
        ((seqCouple p₀ p₁ m).fstToSum (WithLp.toLp p₀ a)) := rfl

section API

variable {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {m : ℕ} {s t : ℝ} {a : Fin m → ℝ}

/-- Every decomposition `b + c = a` upper-bounds `seqKFunctional p₀ p₁ t a` by
`‖WithLp.toLp p₀ b‖ + t * ‖WithLp.toLp p₁ c‖`. -/
theorem seqKFunctional_le (ht : 0 ≤ t) {b c : Fin m → ℝ} (hbc : b + c = a) :
    seqKFunctional p₀ p₁ t a ≤ ‖WithLp.toLp p₀ b‖ + t * ‖WithLp.toLp p₁ c‖ :=
  (seqCouple p₀ p₁ m).kFunctional_le ht (x₀ := WithLp.toLp p₀ b) (x₁ := WithLp.toLp p₁ c)
    ((seqCouple_fstToSum_add_sndToSum_eq_iff _ _ _).2 hbc)

/-- Lower-bound characterization of `seqKFunctional p₀ p₁ t a` over decompositions `b + c = a`. -/
theorem le_seqKFunctional_iff (ht : 0 ≤ t) {r : ℝ} :
    r ≤ seqKFunctional p₀ p₁ t a ↔
      ∀ b c : Fin m → ℝ, b + c = a → r ≤ ‖WithLp.toLp p₀ b‖ + t * ‖WithLp.toLp p₁ c‖ := by
  rw [seqKFunctional_def, CompatibleCouple.le_kFunctional_iff ht]
  exact ⟨fun h b c hbc ↦ h (WithLp.toLp p₀ b) (WithLp.toLp p₁ c)
      ((seqCouple_fstToSum_add_sndToSum_eq_iff _ _ _).2 hbc),
    fun h x₀ x₁ hx ↦ h (WithLp.ofLp x₀) (WithLp.ofLp x₁)
      ((seqCouple_fstToSum_add_sndToSum_eq_iff _ _ _).1 hx)⟩

/-- Strict upper-bound characterization of `seqKFunctional p₀ p₁ t a`. -/
theorem seqKFunctional_lt_iff (ht : 0 ≤ t) {r : ℝ} :
    seqKFunctional p₀ p₁ t a < r ↔
      ∃ b c : Fin m → ℝ, b + c = a ∧ ‖WithLp.toLp p₀ b‖ + t * ‖WithLp.toLp p₁ c‖ < r := by
  simp only [← not_le, le_seqKFunctional_iff ht, not_forall, exists_prop]

/-- Nonnegativity of `seqKFunctional p₀ p₁ t a` for `0 ≤ t`. -/
theorem seqKFunctional_nonneg (ht : 0 ≤ t) : 0 ≤ seqKFunctional p₀ p₁ t a :=
  CompatibleCouple.kFunctional_nonneg ht

@[simp, grind =]
theorem seqKFunctional_zero (ht : 0 ≤ t) :
    seqKFunctional p₀ p₁ t (0 : Fin m → ℝ) = 0 := by
  rw [seqKFunctional_def, WithLp.toLp_zero, map_zero, CompatibleCouple.kFunctional_zero ht]

/-- For `0 < t`, `seqKFunctional p₀ p₁ t a = 0` iff `a = 0`. -/
theorem seqKFunctional_eq_zero_iff (ht : 0 < t) :
    seqKFunctional p₀ p₁ t a = 0 ↔ a = 0 := by
  rw [seqKFunctional_def, CompatibleCouple.kFunctional_eq_zero_iff ht,
    (seqCouple p₀ p₁ m).fstToSum_injective.eq_iff' (map_zero _), WithLp.toLp_eq_zero]

/-- Absolute homogeneity `seqKFunctional p₀ p₁ t (c • a) = |c| * seqKFunctional p₀ p₁ t a`. -/
theorem seqKFunctional_smul (ht : 0 ≤ t) (c : ℝ) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (c • a) = |c| * seqKFunctional p₀ p₁ t a := by
  rw [seqKFunctional_def, WithLp.toLp_smul, map_smul, CompatibleCouple.kFunctional_smul ht,
    Real.norm_eq_abs, seqKFunctional_def]

@[simp, grind =]
theorem seqKFunctional_neg (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (-a) = seqKFunctional p₀ p₁ t a := by
  rw [← neg_one_smul ℝ a, seqKFunctional_smul ht, abs_neg, abs_one, one_mul]

/-- Subadditivity `seqKFunctional p₀ p₁ t (a + b) ≤ seqKFunctional p₀ p₁ t a + ...`. -/
theorem seqKFunctional_add_le (ht : 0 ≤ t) (a b : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (a + b) ≤
      seqKFunctional p₀ p₁ t a + seqKFunctional p₀ p₁ t b := by
  rw [seqKFunctional_def, WithLp.toLp_add, map_add]
  exact CompatibleCouple.kFunctional_add_le ht _ _

/-- Monotonicity of `seqKFunctional p₀ p₁ t a` in `t` on `[0, ∞)`. -/
theorem seqKFunctional_mono (hs : 0 ≤ s) (hst : s ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ s a ≤ seqKFunctional p₀ p₁ t a :=
  CompatibleCouple.kFunctional_mono hs hst _

/-- Endpoint bound `seqKFunctional p₀ p₁ t a ≤ ‖WithLp.toLp p₀ a‖`. -/
theorem seqKFunctional_le_fst (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t a ≤ ‖WithLp.toLp p₀ a‖ :=
  (seqKFunctional_le ht (b := a) (c := 0) (add_zero a)).trans_eq (by simp)

/-- Endpoint bound `seqKFunctional p₀ p₁ t a ≤ t * ‖WithLp.toLp p₁ a‖`. -/
theorem seqKFunctional_le_snd (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t a ≤ t * ‖WithLp.toLp p₁ a‖ :=
  (seqKFunctional_le ht (b := 0) (c := a) (zero_add a)).trans_eq (by simp)

/-- Diagonal evaluation `seqKFunctional p p t a = min 1 t * ‖WithLp.toLp p a‖` for `0 ≤ t`. -/
theorem seqKFunctional_diag (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p p t a = min 1 t * ‖WithLp.toLp p a‖ := by
  refine le_antisymm ?_ ((le_seqKFunctional_iff ht).2 fun b c hbc ↦ ?_)
  · rcases le_total 1 t with h | h
    · simpa [min_eq_left h] using seqKFunctional_le_fst (p₀ := p) (p₁ := p) ht a
    · simpa [min_eq_right h] using seqKFunctional_le_snd (p₀ := p) (p₁ := p) ht a
  · calc min 1 t * ‖WithLp.toLp p a‖
        ≤ min 1 t * (‖WithLp.toLp p b‖ + ‖WithLp.toLp p c‖) := by
          rw [← hbc, WithLp.toLp_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (le_min zero_le_one ht)
      _ = min 1 t * ‖WithLp.toLp p b‖ + min 1 t * ‖WithLp.toLp p c‖ := mul_add _ _ _
      _ ≤ ‖WithLp.toLp p b‖ + t * ‖WithLp.toLp p c‖ :=
          add_le_add (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

/-- Permutation invariance of `seqKFunctional` under any equivalence `e : Fin m ≃ Fin m`. -/
theorem seqKFunctional_comp_equiv (ht : 0 ≤ t) (e : Fin m ≃ Fin m) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (a ∘ e) = seqKFunctional p₀ p₁ t a := by
  refine le_antisymm ((le_seqKFunctional_iff ht).2 fun b c hbc ↦ ?_)
      ((le_seqKFunctional_iff ht).2 fun b c hbc ↦ ?_)
  · refine (seqKFunctional_le ht (b := b ∘ e) (c := c ∘ e) ?_).trans_eq ?_
    · ext i; exact congr_fun hbc (e i)
    · rw [PiLp.norm_toLp_comp_equiv, PiLp.norm_toLp_comp_equiv]
  · refine (seqKFunctional_le ht (b := b ∘ e.symm) (c := c ∘ e.symm) ?_).trans_eq ?_
    · ext i; simpa using congr_fun hbc (e.symm i)
    · rw [PiLp.norm_toLp_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- Sign-removal invariance `seqKFunctional p₀ p₁ t (fun i ↦ |a i|) = seqKFunctional p₀ p₁ t a`. -/
theorem seqKFunctional_abs (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (fun i ↦ |a i|) = seqKFunctional p₀ p₁ t a := by
  let s : Fin m → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
  have hs_abs (i : Fin m) : |s i| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul_a (i : Fin m) : s i * a i = |a i| := by
    dsimp [s]; split_ifs with h
    · exact (one_mul _).trans (abs_of_nonneg h).symm
    · exact (neg_one_mul _).trans (abs_of_neg (lt_of_not_ge h)).symm
  have hs_sq (i : Fin m) : s i * s i = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hnorm_s (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin m → ℝ) :
      ‖WithLp.toLp p (fun i ↦ s i * x i)‖ = ‖WithLp.toLp p x‖ := by
    rw [← PiLp.norm_norm (WithLp.toLp p x), ← PiLp.norm_norm (WithLp.toLp p (fun i ↦ s i * x i))]
    congr 1; ext i; simp [hs_abs i]
  refine le_antisymm ((le_seqKFunctional_iff ht).2 fun b c hbc ↦ ?_)
      ((le_seqKFunctional_iff ht).2 fun b c hbc ↦ ?_)
  · refine (seqKFunctional_le ht (b := fun i ↦ s i * b i) (c := fun i ↦ s i * c i) ?_).trans_eq
      (by rw [hnorm_s, hnorm_s])
    ext i; have hi : b i + c i = a i := congr_fun hbc i
    dsimp; rw [← mul_add, hi, hs_mul_a i]
  · refine (seqKFunctional_le ht (b := fun i ↦ s i * b i) (c := fun i ↦ s i * c i) ?_).trans_eq
      (by rw [hnorm_s, hnorm_s])
    ext i; have hi : b i + c i = |a i| := congr_fun hbc i
    dsimp
    calc s i * b i + s i * c i = s i * (b i + c i) := by ring
      _ = s i * |a i| := by rw [hi]
      _ = (s i * s i) * a i := by rw [← hs_mul_a i, mul_assoc]
      _ = a i := by rw [hs_sq i, one_mul]

end API

end SeqCouple

/-! ### 2. Bergh–Löfström Theorem 2.7.1 Duality for Finite `PiLp` Couples -/

section Duality

private lemma abs_dotProduct_le_norm_toLp_mul_norm_toLp {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [hpq : p.HolderConjugate q] {m : ℕ} (w y : Fin m → ℝ) :
    |dotProduct w y| ≤ ‖WithLp.toLp q w‖ * ‖WithLp.toLp p y‖ := by
  calc |dotProduct w y| = |∑ i : Fin m, w i * y i| := rfl
    _ ≤ ∑ i : Fin m, |w i * y i| := abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |w i| * |y i| := by simp_rw [abs_mul]
    _ ≤ ‖WithLp.toLp q w‖ * ‖WithLp.toLp p y‖ := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
        rw [PiLp.norm_eq_of_L1, sum_mul]
        refine sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, PiLp.toLp_apply, mul_comm (|w i|), mul_comm (|y i|)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ∞ y) i)
          (abs_nonneg _)
      · rcases eq_or_ne q ∞ with rfl | hq_top
        · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
          rw [PiLp.norm_eq_of_L1, mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, PiLp.toLp_apply]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ∞ w) i)
            (abs_nonneg _)
        · have hpqr := ENNReal.HolderConjugate.toReal_of_ne_top hq_top hp_top
          rw [PiLp.norm_eq_sum hpqr.pos, PiLp.norm_eq_sum hpqr.symm.pos]
          simpa [Real.norm_eq_abs, one_div] using Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
            hpqr (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

private lemma exists_norm_toLp_le_one_abs_dotProduct_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [hpq : p.HolderConjugate q] {m : ℕ} (w : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, ‖WithLp.toLp p y‖ ≤ 1 ∧ |dotProduct w y| = ‖WithLp.toLp q w‖ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, by rw [WithLp.toLp_zero, norm_zero]; exact zero_le_one,
      by rw [Subsingleton.elim w 0, dotProduct_zero, abs_zero, WithLp.toLp_zero, norm_zero]⟩
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    refine ⟨fun i ↦ if 0 ≤ w i then 1 else -1, ?_, ?_⟩
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      rw [PiLp.toLp_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
    · have hdot : dotProduct w (fun i ↦ if 0 ≤ w i then 1 else -1) = ∑ i : Fin m, |w i| :=
        sum_congr rfl fun i _ ↦ by
          dsimp; split_ifs with h
          · rw [mul_one, abs_of_nonneg h]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      rw [hdot, PiLp.norm_eq_of_L1, abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)]
      simp [Real.norm_eq_abs]
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
      obtain ⟨i₀, _, hi₀⟩ := exists_max_image Finset.univ (fun i ↦ |w i|) Finset.univ_nonempty
      let s₀ : ℝ := if 0 ≤ w i₀ then 1 else -1
      refine ⟨Pi.single i₀ s₀, ?_, ?_⟩
      · rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]
        dsimp [s₀]; split_ifs <;> norm_num
      · have hdot : dotProduct w (Pi.single i₀ s₀) = |w i₀| := by
          rw [dotProduct, Finset.sum_eq_single i₀]
          · simp only [Pi.single_eq_same, s₀]; split_ifs with h
            · rw [mul_one, abs_of_nonneg h]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (mem_univ i₀) h
        rw [hdot, abs_abs, PiLp.norm_eq_ciSup]
        refine le_antisymm ?_
          (ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using hi₀ i (mem_univ i))
        have hle := le_ciSup (Finite.bddAbove_range fun i ↦ ‖WithLp.toLp ∞ w i‖) i₀
        simpa [Real.norm_eq_abs] using hle
    · have hpqr := ENNReal.HolderConjugate.toReal_of_ne_top hq_top hp_top
      let f : Fin m → ℝ≥0 := fun i ↦ ⟨|w i|, abs_nonneg _⟩
      obtain ⟨⟨g, hg_mem, hg_eq⟩, _⟩ := NNReal.isGreatest_Lp Finset.univ f hpqr
      let y : Fin m → ℝ := fun i ↦ (if 0 ≤ w i then 1 else -1) * (g i : ℝ)
      refine ⟨y, ?_, ?_⟩
      · rw [PiLp.norm_eq_sum hpqr.symm.pos]
        have hsum : ∑ i : Fin m, ‖WithLp.toLp p y i‖ ^ p.toReal ≤ 1 := by
          have h1 : (∑ i : Fin m, (g i : ℝ) ^ p.toReal) ≤ 1 := by exact_mod_cast hg_mem
          refine h1.trans_eq' (sum_congr rfl fun i _ ↦ ?_)
          rw [PiLp.toLp_apply, Real.norm_eq_abs]
          have hy_abs : |y i| = (g i : ℝ) := by
            dsimp [y]; rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (g i))]; split_ifs <;> simp
          rw [hy_abs]
        exact Real.rpow_le_one (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum
          (one_div_nonneg.2 hpqr.symm.pos.le)
      · have hdot : dotProduct w y = ∑ i : Fin m, |w i| * (g i : ℝ) :=
          sum_congr rfl fun i _ ↦ by
            dsimp [y]; rw [← mul_assoc]; congr 1; split_ifs with h
            · rw [mul_one, abs_of_nonneg h]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
        have hsum_eq : ∑ i : Fin m, |w i| * (g i : ℝ) =
            (∑ i : Fin m, |w i| ^ q.toReal) ^ (1 / q.toReal) := by
          have h : ((∑ i : Fin m, f i * g i : ℝ≥0) : ℝ) =
              (((∑ i : Fin m, f i ^ q.toReal) ^ (1 / q.toReal) : ℝ≥0) : ℝ) :=
            congrArg NNReal.toReal hg_eq
          push_cast at h; exact h
        rw [hdot, hsum_eq, PiLp.norm_eq_sum hpqr.pos, abs_of_nonneg (Real.rpow_nonneg
          (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
        simp [Real.norm_eq_abs]

/-- **Bergh–Löfström Theorem 2.7.1 (dual pairing bound I):**
`|dotProduct w y| ≤ max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t) * seqKFunctional p₀ p₁ t y`. -/
theorem abs_dotProduct_le_max_mul_seqKFunctional
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] {m : ℕ} {t : ℝ} (ht : 0 < t)
    (w y : Fin m → ℝ) :
    |dotProduct w y| ≤
      max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t) * seqKFunctional p₀ p₁ t y := by
  let M : ℝ := max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t)
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · have hq0 : ‖WithLp.toLp q₀ w‖ = 0 :=
      le_antisymm ((le_max_left _ _).trans hM0.symm.le) (norm_nonneg _)
    have hw0 : w = 0 := WithLp.toLp_injective q₀ (norm_eq_zero.1 hq0)
    simp [hw0]
  · rw [mul_comm, ← div_le_iff₀ hMpos]
    refine (le_seqKFunctional_iff ht.le).2 fun b c hbc ↦ (div_le_iff₀ hMpos).2 ?_
    calc |dotProduct w y|
        = |dotProduct w b + dotProduct w c| := by rw [← hbc, dotProduct_add]
      _ ≤ |dotProduct w b| + |dotProduct w c| := abs_add_le _ _
      _ ≤ ‖WithLp.toLp q₀ w‖ * ‖WithLp.toLp p₀ b‖ +
            ‖WithLp.toLp q₁ w‖ * ‖WithLp.toLp p₁ c‖ :=
          add_le_add (abs_dotProduct_le_norm_toLp_mul_norm_toLp w b)
            (abs_dotProduct_le_norm_toLp_mul_norm_toLp w c)
      _ = ‖WithLp.toLp q₀ w‖ * ‖WithLp.toLp p₀ b‖ +
            (‖WithLp.toLp q₁ w‖ / t) * (t * ‖WithLp.toLp p₁ c‖) := by congr 1; field_simp
      _ ≤ M * ‖WithLp.toLp p₀ b‖ + M * (t * ‖WithLp.toLp p₁ c‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ht.le (norm_nonneg _)))
      _ = (‖WithLp.toLp p₀ b‖ + t * ‖WithLp.toLp p₁ c‖) * M := by ring

/-- **Bergh–Löfström Theorem 2.7.1 (dual pairing bound II):**
`|dotProduct w y| ≤ seqKFunctional q₀ q₁ t w * max ‖WithLp.toLp p₀ y‖ (‖WithLp.toLp p₁ y‖ / t)`. -/
theorem abs_dotProduct_le_seqKFunctional_mul_max
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] {m : ℕ} {t : ℝ} (ht : 0 < t)
    (w y : Fin m → ℝ) :
    |dotProduct w y| ≤
      seqKFunctional q₀ q₁ t w * max ‖WithLp.toLp p₀ y‖ (‖WithLp.toLp p₁ y‖ / t) := by
  rw [dotProduct_comm, mul_comm]
  exact abs_dotProduct_le_max_mul_seqKFunctional ht y w

/-- **Bergh–Löfström Theorem 2.7.1 (dual of the sum space):**
the dual norm of `w` with respect to `seqKFunctional p₀ p₁ t` equals
`max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t)`. -/
theorem sSup_abs_dotProduct_seqKFunctional_eq_max
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] {m : ℕ} {t : ℝ} (ht : 0 < t)
    (w : Fin m → ℝ) :
    sSup {r : ℝ | ∃ y : Fin m → ℝ, seqKFunctional p₀ p₁ t y ≤ 1 ∧ r = |dotProduct w y|} =
      max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t) := by
  let M : ℝ := max ‖WithLp.toLp q₀ w‖ (‖WithLp.toLp q₁ w‖ / t)
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  let S : Set ℝ := {r : ℝ | ∃ y : Fin m → ℝ, seqKFunctional p₀ p₁ t y ≤ 1 ∧ r = |dotProduct w y|}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp [seqKFunctional_zero ht.le], by simp⟩
  have hS_ub : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨y, hy, rfl⟩
    exact (abs_dotProduct_le_max_mul_seqKFunctional ht w y).trans (mul_le_of_le_one_right hM hy)
  have hS_bdd : BddAbove S := ⟨M, hS_ub⟩
  refine le_antisymm (csSup_le hS_ne hS_ub) (max_le ?_ ?_)
  · obtain ⟨y, hy_norm, hy_dot⟩ := exists_norm_toLp_le_one_abs_dotProduct_eq (p := p₀) (q := q₀) w
    simpa [hy_dot] using le_csSup hS_bdd ⟨y, (seqKFunctional_le_fst ht.le y).trans hy_norm, rfl⟩
  · obtain ⟨z, hz_norm, hz_dot⟩ := exists_norm_toLp_le_one_abs_dotProduct_eq (p := p₁) (q := q₁) w
    have hsmul : seqKFunctional p₀ p₁ t (t⁻¹ • z) ≤ 1 := by
      refine (seqKFunctional_le_snd ht.le (t⁻¹ • z)).trans ?_
      rwa [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht),
        ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    have hval : |dotProduct w (t⁻¹ • z)| = ‖WithLp.toLp q₁ w‖ / t := by
      rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, hz_dot, inv_mul_eq_div]
    have hle := le_csSup hS_bdd ⟨t⁻¹ • z, hsmul, rfl⟩
    rwa [hval] at hle

/-- **Bergh–Löfström Theorem 2.7.1 (dual of the intersection space):**
the dual norm of `w` with respect to `max ‖WithLp.toLp p₀ y‖ (‖WithLp.toLp p₁ y‖ / t)` equals
`seqKFunctional q₀ q₁ t w`. -/
theorem sSup_abs_dotProduct_max_eq_seqKFunctional
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] {m : ℕ} {t : ℝ} (ht : 0 < t)
    (w : Fin m → ℝ) :
    sSup {r : ℝ | ∃ y : Fin m → ℝ,
        max ‖WithLp.toLp p₀ y‖ (‖WithLp.toLp p₁ y‖ / t) ≤ 1 ∧ r = |dotProduct w y|} =
      seqKFunctional q₀ q₁ t w := by
  let S : Set ℝ := {r : ℝ | ∃ y : Fin m → ℝ,
    max ‖WithLp.toLp p₀ y‖ (‖WithLp.toLp p₁ y‖ / t) ≤ 1 ∧ r = |dotProduct w y|}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hK0 : 0 ≤ seqKFunctional q₀ q₁ t w := seqKFunctional_nonneg ht.le
  have hS_ub : ∀ r ∈ S, r ≤ seqKFunctional q₀ q₁ t w := by
    rintro r ⟨y, hy, rfl⟩
    exact (abs_dotProduct_le_seqKFunctional_mul_max ht w y).trans (mul_le_of_le_one_right hK0 hy)
  have hS_bdd : BddAbove S := ⟨seqKFunctional q₀ q₁ t w, hS_ub⟩
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  let X₀ := PiLp q₀ (fun _ : Fin m ↦ ℝ)
  let X₁ := PiLp q₁ (fun _ : Fin m ↦ ℝ)
  let E := WithLp 1 (X₀ × X₁)
  let addMap : E →ₗ[ℝ] (Fin m → ℝ) :=
    (PiLp.continuousLinearEquiv q₀ ℝ (fun _ : Fin m ↦ ℝ)).toLinearMap ∘ₗ
        WithLp.fstₗ 1 ℝ X₀ X₁ +
      t⁻¹ • ((PiLp.continuousLinearEquiv q₁ ℝ (fun _ : Fin m ↦ ℝ)).toLinearMap ∘ₗ
        WithLp.sndₗ 1 ℝ X₀ X₁)
  have haddMap (u : X₀) (v : X₁) :
      addMap (WithLp.toLp 1 (u, v)) = WithLp.ofLp u + t⁻¹ • WithLp.ofLp v := rfl
  let K : Submodule ℝ E := LinearMap.ker addMap
  have hzK (v : Fin m → ℝ) :
      WithLp.toLp 1 (WithLp.toLp q₀ v, -(t • WithLp.toLp q₁ v)) ∈ K := by
    change addMap _ = 0
    rw [haddMap, WithLp.ofLp_toLp, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_neg_cancel]
  let x : E := WithLp.toLp 1 (WithLp.toLp q₀ w, (0 : X₁))
  have hinfDist : Metric.infDist x (K : Set E) = seqKFunctional q₀ q₁ t w := by
    refine le_antisymm ?_ ((Metric.le_infDist K.nonempty).2 fun z hz ↦ ?_)
    · refine (le_seqKFunctional_iff ht.le).2 fun b c hbc ↦ ?_
      let z : E := WithLp.toLp 1 (WithLp.toLp q₀ c, -(t • WithLp.toLp q₁ c))
      have hdist : dist x z = ‖WithLp.toLp q₀ b‖ + t * ‖WithLp.toLp q₁ c‖ := by
        rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
        have hfst : (x - z).fst = WithLp.toLp q₀ b :=
          WithLp.ofLp_injective q₀ (sub_eq_of_eq_add hbc.symm)
        have hsnd : (x - z).snd = t • WithLp.toLp q₁ c := by
          rw [WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd, zero_sub, neg_neg]
        rw [hfst, hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact (Metric.infDist_le_dist_of_mem (hzK c)).trans_eq hdist
    · change addMap z = 0 at hz
      let b : Fin m → ℝ := w - WithLp.ofLp z.fst
      let c : Fin m → ℝ := -(t⁻¹ • WithLp.ofLp z.snd)
      have hbc : b + c = w := by
        ext i; have hi : WithLp.ofLp z.fst i + t⁻¹ * WithLp.ofLp z.snd i = 0 := congr_fun hz i
        simp [b, c]; linarith
      have hdist : dist x z = ‖WithLp.toLp q₀ b‖ + t * ‖WithLp.toLp q₁ c‖ := by
        rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
        have hfst : (x - z).fst = WithLp.toLp q₀ b := WithLp.ofLp_injective q₀ rfl
        have hsnd : (x - z).snd = t • WithLp.toLp q₁ c := by
          rw [WithLp.sub_snd, WithLp.toLp_snd, zero_sub]
          apply WithLp.ofLp_injective q₁
          rw [WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_toLp]
          dsimp [c]; rw [smul_neg, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        rw [hfst, hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact hdist ▸ seqKFunctional_le ht.le hbc
  obtain ⟨f, hfK, hf_norm, hfx⟩ := K.exists_dual_eq_infDist x
  let y : Fin m → ℝ := fun i ↦ f (WithLp.toLp 1 (PiLp.single q₀ i (1 : ℝ), (0 : X₁)))
  let inl₁ : X₀ →ₗ[ℝ] E :=
    (WithLp.linearEquiv 1 ℝ (X₀ × X₁)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ X₀ X₁
  have hf_fst (a : Fin m → ℝ) :
      f (WithLp.toLp 1 (WithLp.toLp q₀ a, (0 : X₁))) = dotProduct a y := by
    have ha_sum : WithLp.toLp q₀ a = ∑ i : Fin m, a i • PiLp.single q₀ i (1 : ℝ) := by
      apply PiLp.ext; intro j; simp [Pi.single_apply]
    have hsum : WithLp.toLp 1 (WithLp.toLp q₀ a, (0 : X₁)) =
        ∑ i : Fin m, a i • WithLp.toLp 1 (PiLp.single q₀ i (1 : ℝ), (0 : X₁)) := by
      change inl₁ (WithLp.toLp q₀ a) = ∑ i : Fin m, a i • inl₁ (PiLp.single q₀ i (1 : ℝ))
      rw [ha_sum, map_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
    rw [hsum, map_sum]; simp only [map_smul, smul_eq_mul, y, dotProduct]
  have hf_snd (a : Fin m → ℝ) :
      f (WithLp.toLp 1 ((0 : X₀), WithLp.toLp q₁ a)) = dotProduct a y / t := by
    let z : E := WithLp.toLp 1 (WithLp.toLp q₀ a, -(t • WithLp.toLp q₁ a))
    have hfz : f z = 0 := hfK z (hzK a)
    have hz_split : z = WithLp.toLp 1 (WithLp.toLp q₀ a, (0 : X₁)) -
        t • WithLp.toLp 1 ((0 : X₀), WithLp.toLp q₁ a) := by
      apply WithLp.ofLp_injective 1; apply Prod.ext <;> simp [z]
    rw [hz_split, map_sub, map_smul, smul_eq_mul, hf_fst a, sub_eq_zero] at hfz
    exact (eq_div_iff ht.ne').2 (by rw [mul_comm]; exact hfz.symm)
  have hy0 : ‖WithLp.toLp p₀ y‖ ≤ 1 := by
    obtain ⟨a₀, ha₀_norm, ha₀_dot⟩ :=
      exists_norm_toLp_le_one_abs_dotProduct_eq (p := q₀) (q := p₀) y
    have hle := f.le_opNorm (WithLp.toLp 1 (WithLp.toLp q₀ a₀, (0 : X₁)))
    rw [Real.norm_eq_abs, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero, add_zero, hf_fst a₀, dotProduct_comm, ha₀_dot] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)).trans
      ((one_mul _).trans_le ha₀_norm))
  have hy1 : ‖WithLp.toLp p₁ y‖ / t ≤ 1 := by
    obtain ⟨a₁, ha₁_norm, ha₁_dot⟩ :=
      exists_norm_toLp_le_one_abs_dotProduct_eq (p := q₁) (q := p₁) y
    have hle := f.le_opNorm (WithLp.toLp 1 ((0 : X₀), WithLp.toLp q₁ a₁))
    rw [Real.norm_eq_abs, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero, zero_add, hf_snd a₁, abs_div, abs_of_pos ht, dotProduct_comm, ha₁_dot] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)).trans
      ((one_mul _).trans_le ha₁_norm))
  have hval : |dotProduct w y| = seqKFunctional q₀ q₁ t w := by
    rw [← hf_fst w, hfx.trans hinfDist, abs_of_nonneg hK0]
  exact hval ▸ le_csSup hS_bdd ⟨y, max_le hy0 hy1, rfl⟩

end Duality

/-! ### 3. Decreasing Rearrangement and Holmstedt's Two-Sided Formulas -/

section Holmstedt

/-- Decreasing rearrangement of `fun i ↦ |a i|` on `Fin m`. -/
def absDescSort {m : ℕ} (a : Fin m → ℝ) : Fin m → ℝ :=
  (fun i ↦ |a i|) ∘ Tuple.sortDesc (fun i ↦ |a i|)

/-- Definitional unfolding of `TauCeti.absDescSort`. -/
theorem absDescSort_def {m : ℕ} (a : Fin m → ℝ) :
    absDescSort a = (fun i ↦ |a i|) ∘ Tuple.sortDesc (fun i ↦ |a i|) := rfl

@[simp, grind =]
theorem absDescSort_apply {m : ℕ} (a : Fin m → ℝ) (i : Fin m) :
    absDescSort a i = |a (Tuple.sortDesc (fun j ↦ |a j|) i)| := rfl

/-- `absDescSort a` is antitone (nonincreasing). -/
theorem antitone_absDescSort {m : ℕ} (a : Fin m → ℝ) : Antitone (absDescSort a) :=
  Tuple.antitone_sortDesc (fun i ↦ |a i|)

/-- `absDescSort a` is entrywise nonnegative. -/
theorem absDescSort_nonneg {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : 0 ≤ absDescSort a i :=
  abs_nonneg _

/-- Existence of a permutation `e : Fin m ≃ Fin m` realizing `absDescSort a`. -/
theorem exists_equiv_absDescSort {m : ℕ} (a : Fin m → ℝ) :
    ∃ e : Fin m ≃ Fin m, ∀ i, absDescSort a i = |a (e i)| :=
  ⟨Tuple.sortDesc (fun i ↦ |a i|), fun _ ↦ rfl⟩

/-- `seqKFunctional` is invariant under replacing `a` by `absDescSort a`. -/
theorem seqKFunctional_absDescSort (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (a : Fin m → ℝ) :
    seqKFunctional p₀ p₁ t (absDescSort a) = seqKFunctional p₀ p₁ t a := by
  rw [absDescSort_def, seqKFunctional_comp_equiv ht, seqKFunctional_abs ht]

/-- `PiLp` norms are invariant under replacing `a` by `absDescSort a`. -/
theorem norm_toLp_absDescSort (p : ℝ≥0∞) {m : ℕ} (a : Fin m → ℝ) :
    ‖WithLp.toLp p (absDescSort a)‖ = ‖WithLp.toLp p a‖ := by
  rw [absDescSort_def, PiLp.norm_toLp_comp_equiv, ← PiLp.norm_norm (WithLp.toLp p a)]
  rfl

/-- Holmstedt's minimum expression for the `(2, ⊤)` finite sequence couple. -/
def holmstedtTwoTopMin {m : ℕ} (t : ℝ) (a : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun r : Fin (m + 1) ↦
    √(∑ i : Fin m, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
      t * (if h : (r : ℕ) < m then |a ⟨r, h⟩| else 0)

/-- Definitional unfolding of `TauCeti.holmstedtTwoTopMin`. -/
theorem holmstedtTwoTopMin_def {m : ℕ} (t : ℝ) (a : Fin m → ℝ) :
    holmstedtTwoTopMin t a =
      Finset.univ.inf' Finset.univ_nonempty fun r : Fin (m + 1) ↦
        √(∑ i : Fin m, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
          t * (if h : (r : ℕ) < m then |a ⟨r, h⟩| else 0) := rfl

/-- **Holmstedt's two-sided formula for `(ℓ²_m, ℓ^∞_m)`**: for `0 ≤ t` and antitone
nonnegative `a : Fin m → ℝ`,
`(1 / 2) * holmstedtTwoTopMin t a ≤ seqKFunctional 2 ⊤ t a ≤ holmstedtTwoTopMin t a`. -/
theorem holmstedtTwoTopMin_equiv_seqKFunctional {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {a : Fin m → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    (1 / 2) * holmstedtTwoTopMin t a ≤ seqKFunctional 2 ⊤ t a ∧
      seqKFunctional 2 ⊤ t a ≤ holmstedtTwoTopMin t a := by
  refine ⟨?_, ?_⟩
  · refine (le_seqKFunctional_iff (p₀ := 2) (p₁ := ⊤) ht).2 fun b c hbc ↦ ?_
    rw [one_div, inv_mul_le_iff₀ zero_lt_two]
    let M : ℝ := ‖WithLp.toLp ⊤ c‖
    have hc_le (i : Fin m) : |c i| ≤ M := by
      simpa [Real.norm_eq_abs, M] using PiLp.norm_apply_le (WithLp.toLp ⊤ c) i
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 * M < a i
    let r : ℕ := S.card
    let rFin : Fin (m + 1) :=
      ⟨r, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩
    have hchar (i : Fin m) : (i : ℕ) < r ↔ 2 * M < a i := by
      simpa [S, r] using (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := i) (a := 2 * M) ha)
    have hinf : holmstedtTwoTopMin t a ≤
        √(∑ i : Fin m, if (i : ℕ) < r then a i ^ 2 else 0) +
          t * (if h : r < m then |a ⟨r, h⟩| else 0) := by
      rw [holmstedtTwoTopMin_def]
      exact Finset.inf'_le (fun s : Fin (m + 1) ↦
        √(∑ i : Fin m, if (i : ℕ) < (s : ℕ) then a i ^ 2 else 0) +
          t * (if h : (s : ℕ) < m then |a ⟨s, h⟩| else 0)) (Finset.mem_univ rFin)
    have hfst : √(∑ i : Fin m, if (i : ℕ) < r then a i ^ 2 else 0) ≤
        2 * ‖WithLp.toLp 2 b‖ := by
      have hsq : ∑ i : Fin m, (if (i : ℕ) < r then a i ^ 2 else 0) ≤
          ∑ i : Fin m, (2 * |b i|) ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have hgt : 2 * M < a i := (hchar i).1 hi
          have hab : a i ≤ 2 * |b i| := by
            have h1 : a i ≤ |b i| + |c i| := by
              rw [← congr_fun hbc i]; exact (le_abs_self _).trans (abs_add_le _ _)
            linarith [hc_le i]
          exact sq_le_sq' (by linarith [ha0 i, abs_nonneg (b i)]) hab
        · positivity
      calc √(∑ i : Fin m, if (i : ℕ) < r then a i ^ 2 else 0)
          ≤ √(∑ i : Fin m, (2 * |b i|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(4 * ∑ i : Fin m, |b i| ^ 2) := by
            congr 1; rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ = 2 * ‖WithLp.toLp 2 b‖ := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs]
    have hsnd : (if h : r < m then |a ⟨r, h⟩| else 0) ≤ 2 * M := by
      split_ifs with h
      · rw [abs_of_nonneg (ha0 ⟨r, h⟩)]
        exact le_of_not_gt (mt (hchar ⟨r, h⟩).2 (by simp))
      · exact mul_nonneg zero_le_two (norm_nonneg _)
    calc holmstedtTwoTopMin t a
        ≤ √(∑ i : Fin m, if (i : ℕ) < r then a i ^ 2 else 0) +
            t * (if h : r < m then |a ⟨r, h⟩| else 0) := hinf
      _ ≤ 2 * ‖WithLp.toLp 2 b‖ + t * (2 * M) :=
          add_le_add hfst (mul_le_mul_of_nonneg_left hsnd ht)
      _ = 2 * (‖WithLp.toLp 2 b‖ + t * ‖WithLp.toLp ⊤ c‖) := by ring
  · rw [holmstedtTwoTopMin_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_
    let thr : ℝ := if h : (r : ℕ) < m then a ⟨r, h⟩ else 0
    have hthr0 : 0 ≤ thr := by dsimp [thr]; split_ifs; exacts [ha0 _, le_rfl]
    have hthr_abs : |thr| = if h : (r : ℕ) < m then |a ⟨r, h⟩| else 0 := by
      dsimp [thr]; split_ifs <;> simp [abs_of_nonneg, ha0]
    let c : Fin m → ℝ := fun i ↦ if (i : ℕ) < (r : ℕ) then thr else a i
    let b : Fin m → ℝ := fun i ↦ a i - c i
    have hb_le : ‖WithLp.toLp 2 b‖ ≤
        √(∑ i : Fin m, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) := by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
      simp only [Real.norm_eq_abs, sq_abs]
      split_ifs with hi
      · have hle : thr ≤ a i := by
          dsimp [thr]; split_ifs; exacts [ha (Fin.mk_le_mk.2 hi.le), ha0 i]
        have hb0 : 0 ≤ b i := by simp only [b, c, hi, ↓reduceIte, sub_nonneg]; exact hle
        have hba : b i ≤ a i := by simp only [b, c, hi, ↓reduceIte]; linarith
        exact pow_le_pow_left₀ hb0 hba 2
      · simp [b, c, hi]
    have hc_le : ‖WithLp.toLp ⊤ c‖ ≤ if h : (r : ℕ) < m then |a ⟨r, h⟩| else 0 := by
      rw [PiLp.norm_eq_ciSup, ← hthr_abs, abs_of_nonneg hthr0]
      refine Real.iSup_le (fun i ↦ ?_) hthr0
      rw [PiLp.toLp_apply, Real.norm_eq_abs]; dsimp [c]; split_ifs with hi
      · exact (abs_of_nonneg hthr0).le
      · have hri : (r : ℕ) ≤ (i : ℕ) := le_of_not_gt hi
        have hai : a i ≤ thr := by
          dsimp [thr]; rw [dite_eq_left (lt_of_le_of_lt hri i.isLt)]; exact ha (Fin.mk_le_mk.2 hri)
        rwa [abs_of_nonneg (ha0 i)]
    exact (seqKFunctional_le ht (b := b) (c := c) (by ext i; simp [b])).trans
      (add_le_add hb_le (mul_le_mul_of_nonneg_left hc_le ht))

/-- Holmstedt's explicit expression for the `(1, 2)` finite sequence couple at parameter `√p`. -/
def holmstedtOneTwoExpr {m : ℕ} (p : ℝ) (a : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, if (i : ℕ) < Nat.floor p then absDescSort a i else 0) +
    √p * √(∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then absDescSort a i ^ 2 else 0)

/-- Definitional unfolding of `TauCeti.holmstedtOneTwoExpr`. -/
theorem holmstedtOneTwoExpr_def {m : ℕ} (p : ℝ) (a : Fin m → ℝ) :
    holmstedtOneTwoExpr p a =
      (∑ i : Fin m, if (i : ℕ) < Nat.floor p then absDescSort a i else 0) +
        √p * √(∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then absDescSort a i ^ 2 else 0) := rfl

private lemma card_filter_lt_le {m k : ℕ} :
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card ≤ k := by
  have hsub : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).image Fin.val ⊆ Finset.range k := by
    intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  calc (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card
      = ((Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

private lemma card_filter_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card = k := by
  have heq : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Holmstedt's two-sided formula for `(ℓ¹_m, ℓ²_m)` at parameter `√p`**: for `1 ≤ p` and
`a : Fin m → ℝ`,
`(1 / 4) * holmstedtOneTwoExpr p a ≤ seqKFunctional 1 2 (√p) a ≤ holmstedtOneTwoExpr p a`. -/
theorem seqKFunctional_one_two_equiv {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : Fin m → ℝ) :
    seqKFunctional 1 2 (√p) a ≤ holmstedtOneTwoExpr p a ∧
      (1 / 4) * holmstedtOneTwoExpr p a ≤ seqKFunctional 1 2 (√p) a := by
  let a' : Fin m → ℝ := absDescSort a
  have ha'_anti : Antitone a' := antitone_absDescSort a
  have ha'0 (i : Fin m) : 0 ≤ a' i := absDescSort_nonneg a i
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hsqrt : 0 ≤ √p := Real.sqrt_nonneg p
  let k : ℕ := Nat.floor p
  have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast hp)
  have hk_le : (k : ℝ) ≤ p := Nat.floor_le hp0
  have hp_lt : p < (k : ℝ) + 1 := Nat.lt_floor_add_one p
  have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  rw [← seqKFunctional_absDescSort 1 2 hsqrt a]
  refine ⟨?_, ?_⟩
  · let b : Fin m → ℝ := fun i ↦ if (i : ℕ) < k then a' i else 0
    let c : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then a' i else 0
    have hbc : b + c = a' := by
      ext i; dsimp [b, c]; by_cases hi : (i : ℕ) < k <;> simp [hi, not_le.2]
    have hb_norm : ‖WithLp.toLp 1 b‖ = ∑ i : Fin m, if (i : ℕ) < k then a' i else 0 := by
      rw [PiLp.norm_eq_of_L1]; refine sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, Real.norm_eq_abs]; dsimp [b]; split_ifs
      exacts [abs_of_nonneg (ha'0 i), abs_zero]
    have hc_norm : ‖WithLp.toLp 2 c‖ = √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0) := by
      rw [PiLp.norm_eq_of_L2]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; dsimp [c]; split_ifs <;> simp
    refine (seqKFunctional_le hsqrt hbc).trans_eq ?_
    rw [hb_norm, hc_norm, holmstedtOneTwoExpr_def]
  · refine (le_seqKFunctional_iff (p₀ := 1) (p₁ := 2) hsqrt).2 fun b c hbc ↦ ?_
    rw [one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    let K : ℝ := ‖WithLp.toLp 1 b‖ + √p * ‖WithLp.toLp 2 c‖
    have hK0 : 0 ≤ K := add_nonneg (norm_nonneg _) (mul_nonneg hsqrt (norm_nonneg _))
    let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k
    have hfirst : ∑ i : Fin m, (if (i : ℕ) < k then a' i else 0) ≤ K := by
      rw [← Finset.sum_filter]
      have ha_le : ∑ i ∈ s, a' i ≤ ∑ i ∈ s, |b i| + ∑ i ∈ s, |c i| := by
        rw [← Finset.sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have hi : b i + c i = a' i := congr_fun hbc i
        rw [← hi]; exact (le_abs_self _).trans (abs_add_le _ _)
      have hb_le : ∑ i ∈ s, |b i| ≤ ‖WithLp.toLp 1 b‖ := by
        rw [PiLp.norm_eq_of_L1]
        exact (sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans_eq
          (sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs])
      have hc_le : ∑ i ∈ s, |c i| ≤ √p * ‖WithLp.toLp 2 c‖ := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ 1) (fun i ↦ |c i|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        refine hcs.trans (mul_le_mul
          (Real.sqrt_le_sqrt ((by exact_mod_cast card_filter_lt_le : (s.card : ℝ) ≤ k).trans
            hk_le)) ?_ (Real.sqrt_nonneg _) hsqrt)
        rw [PiLp.norm_eq_of_L2]
        exact Real.sqrt_le_sqrt ((sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
          (sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]))
      exact ha_le.trans (add_le_add hb_le hc_le)
    have htail : √p * √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0) ≤ 3 * K := by
      by_cases hk_lt : k < m
      · let b' : Fin m → ℝ := fun i ↦ max 0 (min (b i) (a' i))
        let c' : Fin m → ℝ := fun i ↦ a' i - b' i
        have hb'0 (i : Fin m) : 0 ≤ b' i := le_max_left _ _
        have hc'0 (i : Fin m) : 0 ≤ c' i := sub_nonneg.2 (max_le (ha'0 i) (min_le_right _ _))
        have hb'_abs (i : Fin m) : |b' i| ≤ |b i| := by
          rw [abs_of_nonneg (hb'0 i)]
          exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
        have hc'_abs (i : Fin m) : |c' i| ≤ |c i| := by
          rw [abs_of_nonneg (hc'0 i)]
          have hi : c i = a' i - b i := eq_sub_of_add_eq' (congr_fun hbc i)
          dsimp [c', b']; rcases le_or_gt (b i) 0 with hb0 | hb0
          · rw [max_eq_left (min_le_of_left_le hb0), sub_zero]
            exact (show a' i ≤ c i by linarith).trans (le_abs_self _)
          · rcases le_or_gt (b i) (a' i) with hba | hba
            · rw [min_eq_left hba, max_eq_right hb0.le, ← hi]; exact le_abs_self _
            · rw [min_eq_right hba.le, max_eq_right (ha'0 i), sub_self]; exact abs_nonneg _
        have hk_bound : a' ⟨k, hk_lt⟩ ≤ K / k := by
          rw [le_div_iff₀ hk_real_pos, mul_comm,
            show (k : ℝ) * a' ⟨k, hk_lt⟩ = ∑ _i ∈ s, a' ⟨k, hk_lt⟩ by
              rw [Finset.sum_const, card_filter_lt_eq hk_lt.le, nsmul_eq_mul]]
          exact (sum_le_sum fun i hi ↦ ha'_anti (Fin.le_def.2
            (Finset.mem_filter.1 hi).2.le)).trans (by rw [Finset.sum_filter]; exact hfirst)
        let u : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then b' i else 0
        let v : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then c' i else 0
        have huv : u + v = fun i : Fin m ↦ if k ≤ (i : ℕ) then a' i else 0 := by
          ext i; dsimp [u, v, c']; split_ifs <;> ring
        have hmink : √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0) ≤
            ‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖ := by
          have hnorm_uv : ‖WithLp.toLp 2 (u + v)‖ =
              √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0) := by
            rw [PiLp.norm_eq_of_L2]; refine congrArg Real.sqrt (sum_congr rfl fun i _ ↦ ?_)
            rw [PiLp.toLp_apply, huv, Real.norm_eq_abs, sq_abs]
            by_cases hi : k ≤ (i : ℕ) <;> simp [hi]
          rw [← hnorm_uv, WithLp.toLp_add]; exact norm_add_le _ _
        have hv_le : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 c‖ :=
          PiLp.norm_mono fun i ↦ by
            rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_eq_abs, Real.norm_eq_abs]
            dsimp [v]; split_ifs; exacts [hc'_abs i, by simp]
        have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ K ^ 2 / k := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : Fin m, ‖WithLp.toLp 2 u i‖ ^ 2
              = ∑ i : Fin m, if k ≤ (i : ℕ) then b' i ^ 2 else 0 := sum_congr rfl fun i _ ↦ by
                  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; dsimp [u]; split_ifs <;> simp
            _ ≤ ∑ i : Fin m, if k ≤ (i : ℕ) then a' ⟨k, hk_lt⟩ * b' i else 0 :=
                  sum_le_sum fun i _ ↦ by
                    split_ifs with hi
                    · exact (sq (b' i)).symm ▸ mul_le_mul_of_nonneg_right ((max_le (ha'0 i)
                        (min_le_right _ _)).trans (ha'_anti (Fin.le_def.2 hi))) (hb'0 i)
                    · exact le_rfl
            _ = a' ⟨k, hk_lt⟩ * ∑ i : Fin m, if k ≤ (i : ℕ) then b' i else 0 := by
                  rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring
            _ ≤ (K / k) * ‖WithLp.toLp 1 b‖ := by
                  refine mul_le_mul hk_bound ?_ (sum_nonneg fun i _ ↦ by
                    split_ifs; exacts [hb'0 i, le_rfl]) (div_nonneg hK0 hk_real_pos.le)
                  rw [PiLp.norm_eq_of_L1]; refine sum_le_sum fun i _ ↦ ?_
                  rw [PiLp.toLp_apply, Real.norm_eq_abs]
                  split_ifs; exacts [(le_abs_self _).trans (hb'_abs i), abs_nonneg _]
            _ ≤ (K / k) * K := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
                  (mul_nonneg hsqrt (norm_nonneg _))) (div_nonneg hK0 hk_real_pos.le)
            _ = K ^ 2 / k := by ring
        have hu_le : √p * ‖WithLp.toLp 2 u‖ ≤ 2 * K := by
          have hu_sqrt : ‖WithLp.toLp 2 u‖ ≤ K / √k := by
            have h1 := Real.sqrt_le_sqrt hu_sq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg K),
              Real.sqrt_sq hK0] at h1
          have hp2k : p / k ≤ 2 := by
            rw [div_le_iff₀ hk_real_pos]; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk_pos]
          calc √p * ‖WithLp.toLp 2 u‖ ≤ √p * (K / √k) := mul_le_mul_of_nonneg_left hu_sqrt hsqrt
            _ = √(p / k) * K := by rw [Real.sqrt_div hp0]; ring
            _ ≤ √4 * K := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hK0
            _ = 2 * K := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        calc √p * √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0)
            ≤ √p * ‖WithLp.toLp 2 u‖ + √p * ‖WithLp.toLp 2 v‖ := by
                rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmink hsqrt
          _ ≤ 2 * K + √p * ‖WithLp.toLp 2 c‖ :=
              add_le_add hu_le (mul_le_mul_of_nonneg_left hv_le hsqrt)
          _ ≤ 2 * K + K := add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg _))
          _ = 3 * K := by ring
      · have hzero : ∑ i : Fin m, (if k ≤ (i : ℕ) then a' i ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            simp [show ¬ (k ≤ (i : ℕ)) from fun h ↦ hk_lt (lt_of_le_of_lt h i.isLt)]
        rw [hzero, Real.sqrt_zero, mul_zero]; exact mul_nonneg (by norm_num) hK0
    calc holmstedtOneTwoExpr p a
        = (∑ i : Fin m, if (i : ℕ) < k then a' i else 0) +
            √p * √(∑ i : Fin m, if k ≤ (i : ℕ) then a' i ^ 2 else 0) := rfl
      _ ≤ K + 3 * K := add_le_add hfirst htail
      _ = 4 * (‖WithLp.toLp 1 b‖ + √p * ‖WithLp.toLp 2 c‖) := by ring

end Holmstedt

/-! ### 4. Concrete Non-Vacuity and Duality Witnesses on `Fin 3 → ℝ` -/

section Witnesses

private lemma fin3_absDescSort_eq :
    absDescSort ![-4, 1, 3] = ![4, 3, 1] := by
  let a : Fin 3 → ℝ := ![-4, 1, 3]
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![0, 2, 1], invFun := ![0, 2, 1], left_inv := by decide, right_inv := by decide }
  have h1 : Antitone ((fun i ↦ |a i|) ∘ e) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a, e]; norm_num
  have h2 : (fun i ↦ |a i|) ∘ e = absDescSort a :=
    Tuple.unique_antitone h1 (Tuple.antitone_sortDesc _)
  ext i; have hi := congr_fun h2.symm i
  fin_cases i <;> simp [a, e] at hi ⊢ <;> linarith

/-- Active non-vacuity and permutation witness on `Fin 3 → ℝ`:
`absDescSort ![-4, 1, 3] = ![4, 3, 1]` and `seqKFunctional 1 2 1 ![-4, 1, 3]` is strictly positive
and invariant under `absDescSort`. -/
theorem absDescSort_fin3_witness :
    absDescSort ![-4, 1, 3] = ![4, 3, 1] ∧
      0 < seqKFunctional 1 2 1 ![-4, 1, 3] ∧
      seqKFunctional 1 2 1 (absDescSort ![-4, 1, 3]) =
        seqKFunctional 1 2 1 ![-4, 1, 3] := by
  refine ⟨fin3_absDescSort_eq, ?_, seqKFunctional_absDescSort 1 2 zero_le_one ![-4, 1, 3]⟩
  have hle : 1 ≤ seqKFunctional 1 2 1 ![-4, 1, 3] := by
    refine (le_seqKFunctional_iff zero_le_one).2 fun b c hbc ↦ ?_
    have h0 : b 0 + c 0 = -4 := by simpa using congr_fun hbc 0
    have hb0 : |b 0| ≤ ‖WithLp.toLp 1 b‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 1 b) 0
    have hc0 : |c 0| ≤ ‖WithLp.toLp 2 c‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 c) 0
    linarith [(show (4 : ℝ) = |(-4 : ℝ)| by norm_num).trans_le (h0 ▸ abs_add_le (b 0) (c 0))]
  linarith

/-- Exact computation and dual attainment witness on `Fin 3 → ℝ`:
`seqKFunctional 1 ⊤ 2 ![3, 2, 1] = 5` and the dual `sSup` over
`max ‖WithLp.toLp ∞ y‖ (‖WithLp.toLp 1 y‖ / 2) ≤ 1` equals `5`, attained explicitly at
`y = ![1, 1, 0]`. -/
theorem seqKFunctional_one_top_fin3_witness :
    seqKFunctional 1 ⊤ 2 ![3, 2, 1] = 5 ∧
      sSup {r : ℝ | ∃ y : Fin 3 → ℝ,
          max ‖WithLp.toLp ∞ y‖ (‖WithLp.toLp 1 y‖ / 2) ≤ 1 ∧
            r = |dotProduct ![3, 2, 1] y|} = 5 ∧
      max ‖WithLp.toLp ∞ (![1, 1, 0] : Fin 3 → ℝ)‖
          (‖WithLp.toLp 1 (![1, 1, 0] : Fin 3 → ℝ)‖ / 2) ≤ 1 ∧
      |dotProduct (![3, 2, 1] : Fin 3 → ℝ) ![1, 1, 0]| = 5 := by
  have hK : seqKFunctional 1 ⊤ 2 ![3, 2, 1] = 5 := by
    refine le_antisymm ?_ ((le_seqKFunctional_iff (by norm_num)).2 fun b c hbc ↦ ?_)
    · refine (seqKFunctional_le (by norm_num) (b := ![2, 1, 0]) (c := ![1, 1, 1])
        (by ext i; fin_cases i <;> norm_num)).trans_eq ?_
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_ciSup, Fin.sum_univ_three]
      have hsup : (⨆ i : Fin 3, ‖WithLp.toLp ⊤ (![1, 1, 1] : Fin 3 → ℝ) i‖) = 1 :=
        le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num)
          (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num))
      rw [hsup]; norm_num
    · have h0 : b 0 + c 0 = 3 := by simpa using congr_fun hbc 0
      have h1 : b 1 + c 1 = 2 := by simpa using congr_fun hbc 1
      have hc0 : |c 0| ≤ ‖WithLp.toLp ⊤ c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ c) 0
      have hc1 : |c 1| ≤ ‖WithLp.toLp ⊤ c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ c) 1
      have hb_sum : |b 0| + |b 1| ≤ ‖WithLp.toLp 1 b‖ := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
        linarith [abs_nonneg (b 2)]
      linarith [(le_abs_self (b 0 + c 0)).trans (abs_add_le (b 0) (c 0)),
        (le_abs_self (b 1 + c 1)).trans (abs_add_le (b 1) (c 1))]
  have hy_inf : ‖WithLp.toLp ∞ (![1, 1, 0] : Fin 3 → ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun i ↦ by fin_cases i <;> norm_num
  have hy_one : ‖WithLp.toLp 1 (![1, 1, 0] : Fin 3 → ℝ)‖ / 2 ≤ 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num
  refine ⟨hK, ?_, max_le hy_inf hy_one, by rw [dotProduct, Fin.sum_univ_three]; norm_num⟩
  rw [sSup_abs_dotProduct_max_eq_seqKFunctional (p₀ := ∞) (p₁ := 1) (q₀ := 1) (q₁ := ∞)
    (by norm_num) ![3, 2, 1], hK]

/-- Dual `sSup` witness on `Fin 3 → ℝ` for `(2, ⊤)` testing both branches of
`max ‖WithLp.toLp 2 w‖ (‖WithLp.toLp 1 w‖ / t)` on `w = ![3, 4, 0]`. -/
theorem sSup_abs_dotProduct_seqKFunctional_fin3_witness :
    sSup {r : ℝ | ∃ y : Fin 3 → ℝ, seqKFunctional 2 ⊤ 2 y ≤ 1 ∧ r = |dotProduct ![3, 4, 0] y|} =
        5 ∧
      sSup {r : ℝ | ∃ y : Fin 3 → ℝ, seqKFunctional 2 ⊤ 1 y ≤ 1 ∧ r = |dotProduct ![3, 4, 0] y|} =
        7 := by
  have h2 : ‖WithLp.toLp 2 (![3, 4, 0] : Fin 3 → ℝ)‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; norm_num [Real.norm_eq_abs]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : ‖WithLp.toLp 1 (![3, 4, 0] : Fin 3 → ℝ)‖ = 7 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [Real.norm_eq_abs]
  refine ⟨?_, ?_⟩ <;>
    · rw [sSup_abs_dotProduct_seqKFunctional_eq_max (p₀ := 2) (p₁ := ∞) (q₀ := 2) (q₁ := 1)
        (by norm_num), h2, h1]; norm_num

/-- Concrete Holmstedt two-sided witness on `Fin 3 → ℝ` for `(2, ⊤)` and `(1, 2)`, together with
exact diagonal evaluation on `![3, -4, 0]`. -/
theorem holmstedt_fin3_witness :
    ((1 / 2 : ℝ) * 4 ≤ seqKFunctional 2 ⊤ 1 ![4, 3, 1] ∧
        seqKFunctional 2 ⊤ 1 ![4, 3, 1] ≤ 4) ∧
      ((1 / 4 : ℝ) * (7 + √2) ≤ seqKFunctional 1 2 √2 ![-4, 1, 3] ∧
        seqKFunctional 1 2 √2 ![-4, 1, 3] ≤ 7 + √2) ∧
      seqKFunctional 2 2 (1 / 2) ![3, -4, 0] = 5 / 2 := by
  have ha : Antitone (![4, 3, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hmin : holmstedtTwoTopMin 1 ![4, 3, 1] = 4 := by
    rw [holmstedtTwoTopMin_def]
    refine le_antisymm ((Finset.inf'_le (f := fun r : Fin 4 ↦
        √(∑ i : Fin 3, if (i : ℕ) < (r : ℕ) then (![4, 3, 1] : Fin 3 → ℝ) i ^ 2 else 0) +
          1 * (if h : (r : ℕ) < 3 then |![4, 3, 1] ⟨r, h⟩| else 0))
        (Finset.mem_univ (0 : Fin 4))).trans_eq (by norm_num))
      (Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_)
    fin_cases r
    · norm_num
    · norm_num [Fin.sum_univ_three]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · simp only [Fin.sum_univ_three, Fin.val_two]; norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · simp only [Fin.sum_univ_three]
      have hsqrt : (4 : ℝ) ≤ √(4 ^ 2 + 3 ^ 2 + 1 ^ 2) :=
        (show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]).symm ▸
          Real.sqrt_le_sqrt (by norm_num)
      norm_num at hsqrt ⊢; linarith
  have h2top := holmstedtTwoTopMin_equiv_seqKFunctional zero_le_one ha
    (fun i ↦ by fin_cases i <;> norm_num)
  rw [hmin] at h2top
  have honeTwo := seqKFunctional_one_two_equiv (by norm_num : (1 : ℝ) ≤ 2) ![-4, 1, 3]
  have hexpr : holmstedtOneTwoExpr 2 ![-4, 1, 3] = 7 + √2 := by
    rw [holmstedtOneTwoExpr_def, fin3_absDescSort_eq, Fin.sum_univ_three, Fin.sum_univ_three,
      show Nat.floor (2 : ℝ) = 2 by norm_num]; norm_num
  rw [hexpr] at honeTwo
  have hdiag : seqKFunctional 2 2 (1 / 2) ![3, -4, 0] = 5 / 2 := by
    rw [seqKFunctional_diag 2 (by norm_num), min_eq_right (by norm_num), PiLp.norm_eq_of_L2,
      Fin.sum_univ_three]
    norm_num [Real.norm_eq_abs]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨h2top, ⟨honeTwo.2, honeTwo.1⟩, hdiag⟩

end Witnesses

end TauCeti
