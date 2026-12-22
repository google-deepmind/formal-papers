module

public import PaperLib.InformationTheory.Coding.PolarCode.ChannelPolarization

/-!
# BEC Polarization Polynomials, Exact Equivalence, and Path-Count Degradation

This module defines the algebraic reliability transforms `polarBecStep` ($Z_0(x) = 1 - (1 - x)^2$,
$Z_1(x) = x^2$) and iterated polynomials `polarBecPoly` for binary erasure channels under
Arıkan's polarization transforms, proves exact stochastic degradation equivalence
`polarChannel (becChannel ε h0 h1) α ≡ becChannel (polarBecPoly α ε)`, introduces the BEC
partial order `PolarBecLE`, establishes bitwise complementation self-duality, and proves universal
BMSC channel-degradation path-reordering bounds by bit counts under standard Lean axioms.

## Main declarations

* `InformationTheory.polarBecStep`, `InformationTheory.polarBecPoly`,
  `InformationTheory.PolarBecLE`:
  one-step BEC transforms $Z_0, Z_1$, iterated reliability polynomials $Z_\alpha(x)$, and the BEC
  partial order $\alpha \preceq_{\mathrm{BEC}} \gamma$.
* `InformationTheory.one_sub_polarBecPoly_eq`, `InformationTheory.polarBecPoly_bitInv`,
  `InformationTheory.polarBecPoly_replicate_true`,
  `InformationTheory.polarBecPoly_replicate_false`:
  complementation duality $1 - Z_\alpha(x) = Z_{\bar{\alpha}}(1 - x)$ and closed forms for
  homogeneous paths $1^n$ and $0^n$.
* `InformationTheory.polarChannel_becChannel_equiv`,
  `InformationTheory.bhattacharyyaCoeff_polarChannel_becChannel`,
  `InformationTheory.binaryErrorProb_polarChannel_becChannel`,
  `InformationTheory.binarySymmetricCapacity_polarChannel_becChannel`,
  `InformationTheory.polarBecLE_of_channelDegraded`,
  `InformationTheory.polarBecLE_iff_polarChannel_degraded`,
  `InformationTheory.polarBecLE_of_polarChannelLE`,
  `InformationTheory.polarBecLE_bitInv`:
  exact BEC polarization equivalence, parameter evaluations, degradation characterization of
  `PolarBecLE`, and self-duality under path inversion.
* `InformationTheory.polarChannel_degraded_zero_cons`,
  `InformationTheory.polarChannel_degraded_append_true`,
  `InformationTheory.polarChannel_degraded_count_lower`,
  `InformationTheory.polarChannel_degraded_count_upper`,
  `InformationTheory.polarChannel_degraded_rep_true_false_of_le`,
  `InformationTheory.polarChannel_degraded_rep_false_true_of_ge`:
  universal BMSC channel-degradation reordering lemmas and count-extremal bounds
  $W^{0^{n_0(\alpha)} 1^{n_1(\alpha)}} \preceq W^\alpha \preceq
  W^{1^{n_1(\alpha)} 0^{n_0(\alpha)}}$.

## References

* Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, et al., *New Partial Orders of Polar
  Codes for BMSC*, arXiv:2404.06736 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace InformationTheory

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma option_zmod2_cases :
    ∀ o : Option (ZMod 2), o = none ∨ o = some 0 ∨ o = some 1 := by
  decide

private lemma sum_zmod2_eq {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ u : ZMod 2, f u) = f 0 + f 1 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair h01]

private lemma ceq_fwd {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelEquiv W Q) : ChannelDegraded W Q :=
  (channelEquiv_def W Q ▸ h).1

private lemma ceq_bwd {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelEquiv W Q) : ChannelDegraded Q W :=
  (channelEquiv_def W Q ▸ h).2

/-! ### 1. BEC polarization maps, polynomials, and duality -/

section BecPoly

/-- One-step BEC Bhattacharyya transform: $Z_0(x) = 1 - (1 - x)^2$ for `false` and
$Z_1(x) = x^2$ for `true`. -/
def polarBecStep (b : Bool) (x : ℝ) : ℝ :=
  if b then x ^ 2 else 1 - (1 - x) ^ 2

/-- Definitional expansion of `InformationTheory.polarBecStep`. -/
theorem polarBecStep_def (b : Bool) (x : ℝ) :
    polarBecStep b x = if b then x ^ 2 else 1 - (1 - x) ^ 2 :=
  (rfl)

/-- `polarBecStep false x = 1 - (1 - x) ^ 2`. -/
@[simp, grind =]
theorem polarBecStep_false (x : ℝ) : polarBecStep false x = 1 - (1 - x) ^ 2 :=
  (rfl)

/-- `polarBecStep true x = x ^ 2`. -/
@[simp, grind =]
theorem polarBecStep_true (x : ℝ) : polarBecStep true x = x ^ 2 :=
  (rfl)

/-- `polarBecStep b 0 = 0` for every `b : Bool`. -/
@[simp, grind =]
theorem polarBecStep_zero (b : Bool) : polarBecStep b 0 = 0 := by
  cases b <;> norm_num

/-- `polarBecStep b 1 = 1` for every `b : Bool`. -/
@[simp, grind =]
theorem polarBecStep_one (b : Bool) : polarBecStep b 1 = 1 := by
  cases b <;> norm_num

/-- `polarBecStep b x` is nonnegative on `[0, 1]`. -/
theorem polarBecStep_nonneg (b : Bool) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polarBecStep b x := by
  cases b with
  | false => rw [polarBecStep_false]; nlinarith
  | true => rw [polarBecStep_true]; positivity

/-- `polarBecStep b x ≤ 1` on `[0, 1]`. -/
theorem polarBecStep_le_one (b : Bool) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    polarBecStep b x ≤ 1 := by
  cases b with
  | false => rw [polarBecStep_false]; nlinarith [sq_nonneg (1 - x)]
  | true => rw [polarBecStep_true]; nlinarith

/-- `polarBecStep b` is monotone on `[0, 1]`. -/
theorem polarBecStep_mono (b : Bool) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    polarBecStep b x ≤ polarBecStep b y := by
  cases b with
  | false =>
    rw [polarBecStep_false, polarBecStep_false]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ (1 - x) + (1 - y))]
  | true =>
    rw [polarBecStep_true, polarBecStep_true]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ x + y)]

/-- Complementation law for `polarBecStep`: `1 - polarBecStep b x = polarBecStep (!b) (1 - x)`. -/
theorem one_sub_polarBecStep (b : Bool) (x : ℝ) :
    1 - polarBecStep b x = polarBecStep (!b) (1 - x) := by
  cases b <;> simp

/-- Multi-step BEC Bhattacharyya polynomial $Z_\alpha(x)$, applying `polarBecStep` left-to-right
along `α : List Bool`. -/
def polarBecPoly : List Bool → ℝ → ℝ
  | [], x => x
  | b :: α, x => polarBecPoly α (polarBecStep b x)

/-- Evaluating `polarBecPoly` at the empty path yields the identity. -/
@[simp, grind =]
theorem polarBecPoly_nil (x : ℝ) : polarBecPoly [] x = x :=
  (rfl)

/-- Evaluating `polarBecPoly` at `b :: α` composes `polarBecStep b` before `polarBecPoly α`. -/
@[simp, grind =]
theorem polarBecPoly_cons (b : Bool) (α : List Bool) (x : ℝ) :
    polarBecPoly (b :: α) x = polarBecPoly α (polarBecStep b x) :=
  (rfl)

/-- Path concatenation law: `polarBecPoly (α ++ γ) x = polarBecPoly γ (polarBecPoly α x)`. -/
@[simp, grind =]
theorem polarBecPoly_append (α γ : List Bool) (x : ℝ) :
    polarBecPoly (α ++ γ) x = polarBecPoly γ (polarBecPoly α x) := by
  induction α generalizing x with
  | nil => simp
  | cons b α ih => simp [ih]

/-- `polarBecPoly α 0 = 0` for every path `α`. -/
@[simp, grind =]
theorem polarBecPoly_zero (α : List Bool) : polarBecPoly α 0 = 0 := by
  induction α with
  | nil => rfl
  | cons b α ih => simp [ih]

/-- `polarBecPoly α 1 = 1` for every path `α`. -/
@[simp, grind =]
theorem polarBecPoly_one (α : List Bool) : polarBecPoly α 1 = 1 := by
  induction α with
  | nil => rfl
  | cons b α ih => simp [ih]

/-- `polarBecPoly α x` is nonnegative on `[0, 1]`. -/
theorem polarBecPoly_nonneg (α : List Bool) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polarBecPoly α x := by
  induction α generalizing x with
  | nil => exact hx0
  | cons b α ih =>
    exact ih (polarBecStep_nonneg b hx0 hx1) (polarBecStep_le_one b hx0 hx1)

/-- `polarBecPoly α x ≤ 1` on `[0, 1]`. -/
theorem polarBecPoly_le_one (α : List Bool) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    polarBecPoly α x ≤ 1 := by
  induction α generalizing x with
  | nil => exact hx1
  | cons b α ih =>
    exact ih (polarBecStep_nonneg b hx0 hx1) (polarBecStep_le_one b hx0 hx1)

/-- `polarBecPoly α` is monotone on `[0, 1]`. -/
theorem polarBecPoly_mono (α : List Bool) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    polarBecPoly α x ≤ polarBecPoly α y := by
  induction α generalizing x y with
  | nil => exact hxy
  | cons b α ih =>
    have hx1 : x ≤ 1 := hxy.trans hy1
    have hy0 : 0 ≤ y := hx0.trans hxy
    exact ih (polarBecStep_nonneg b hx0 hx1) (polarBecStep_mono b hx0 hxy hy1)
      (polarBecStep_le_one b hy0 hy1)

/-- Duality law: $1 - Z_\alpha(x) = Z_{\bar{\alpha}}(1 - x)$. -/
theorem one_sub_polarBecPoly_eq (α : List Bool) (x : ℝ) :
    1 - polarBecPoly α x = polarBecPoly (α.map (!·)) (1 - x) := by
  induction α generalizing x with
  | nil => simp
  | cons b α ih => simp [ih, one_sub_polarBecStep]

/-- Bit-inverted BEC polynomial: $Z_{\bar{\alpha}}(x) = 1 - Z_\alpha(1 - x)$. -/
theorem polarBecPoly_bitInv (α : List Bool) (x : ℝ) :
    polarBecPoly (α.map (!·)) x = 1 - polarBecPoly α (1 - x) := by
  have h := one_sub_polarBecPoly_eq α (1 - x)
  rw [sub_sub_cancel] at h
  exact h.symm

/-- Closed form for all-down BEC polarization: $Z_{1^n}(x) = x^{2^n}$. -/
@[simp, grind =]
theorem polarBecPoly_replicate_true (n : ℕ) (x : ℝ) :
    polarBecPoly (List.replicate n true) x = x ^ (2 ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, polarBecPoly_cons, ih, polarBecStep_true, ← pow_mul,
      mul_comm 2 (2 ^ n), ← pow_succ]

/-- Closed form for all-up BEC polarization: $Z_{0^n}(x) = 1 - (1 - x)^{2^n}$. -/
@[simp, grind =]
theorem polarBecPoly_replicate_false (n : ℕ) (x : ℝ) :
    polarBecPoly (List.replicate n false) x = 1 - (1 - x) ^ (2 ^ n) := by
  have h := one_sub_polarBecPoly_eq (List.replicate n false) x
  have hmap : (List.replicate n false).map (!·) = List.replicate n true := by simp
  rw [hmap, polarBecPoly_replicate_true] at h
  linarith

end BecPoly

/-! ### 2. Exact BEC polarization equivalence and partial order -/

section BecEquiv

private lemma pmf_eq_of_toReal_eq {α : Type*} {p q : PMF α}
    (h : ∀ y : α, (p y).toReal = (q y).toReal) : p = q := by
  ext y
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y) (q.apply_ne_top y)).mp (h y)

private lemma toReal_bind_apply {α β : Type*} [Fintype α] (q : PMF α) (P : α → PMF β)
    (y : β) :
    ((q.bind P) y).toReal = ∑ z : α, (q z).toReal * (P z y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (q.apply_ne_top z) ((P z).apply_ne_top y)]
  exact Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul

private lemma toReal_map_apply {α β : Type*} [Fintype α] [DecidableEq β] (q : PMF α)
    (f : α → β) (y : β) :
    ((q.map f) y).toReal = ∑ z : α, if y = f z then (q z).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [q.apply_ne_top z]]
  exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp

private lemma toReal_becChannel_apply_some (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x y : ZMod 2) :
    (becChannel ε h0 h1 x (some y)).toReal = if y = x then 1 - ε else 0 := by
  rw [becChannel_apply_some]
  split_ifs
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr h1)
  · simp

private lemma toReal_becChannel_apply_none (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : ZMod 2) :
    (becChannel ε h0 h1 x none).toReal = ε := by
  rw [becChannel_apply_none, ENNReal.toReal_ofReal h0]

private def becUpCollapse : Option (ZMod 2) × Option (ZMod 2) → Option (ZMod 2)
  | (some a, some b) => some (a + b)
  | _ => none

private def becUpSplitAux (ε : ℝ) (o : Option (ZMod 2))
    (p : Option (ZMod 2) × Option (ZMod 2)) : ℝ :=
  match o, p with
  | some z, (some a, some b) => if (a = 0 ∧ b = z) ∨ (a = 1 ∧ b = z + 1) then 1 / 2 else 0
  | none, (none, none) => ε / (2 - ε)
  | none, (none, some _) => (1 - ε) / (2 * (2 - ε))
  | none, (some _, none) => (1 - ε) / (2 * (2 - ε))
  | _, _ => 0

private lemma becUpSplitAux_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o : Option (ZMod 2)) (p : Option (ZMod 2) × Option (ZMod 2)) :
    0 ≤ becUpSplitAux ε o p := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h2ε : (0 : ℝ) < 2 - ε := by linarith
  rcases o with _ | z <;> rcases p with ⟨_ | a, _ | b⟩ <;>
    simp only [becUpSplitAux]
  all_goals (try split_ifs) <;> positivity

private lemma becUpSplitAux_sum {ε : ℝ} (hε1 : ε ≤ 1) (o : Option (ZMod 2)) :
    ∑ p : Option (ZMod 2) × Option (ZMod 2), becUpSplitAux ε o p = 1 := by
  have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, sum_zmod2_eq, becUpSplitAux]
  rcases o with _ | z
  · field_simp [h2ε]; ring
  · rcases zmod2_cases z with rfl | rfl <;>
      simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
        show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

private def becUpSplit (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel (Option (ZMod 2)) (Option (ZMod 2) × Option (ZMod 2)) :=
  fun o ↦ PMF.ofFintype (fun p ↦ ENNReal.ofReal (becUpSplitAux ε o p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ becUpSplitAux_nonneg hε0 hε1 o p),
      becUpSplitAux_sum hε1 o, ENNReal.ofReal_one])

private lemma toReal_becUpSplit (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o : Option (ZMod 2)) (p : Option (ZMod 2) × Option (ZMod 2)) :
    (becUpSplit ε hε0 hε1 o p).toReal = becUpSplitAux ε o p := by
  simp [becUpSplit, ENNReal.toReal_ofReal (becUpSplitAux_nonneg hε0 hε1 o p)]

private lemma polarUpChannel_becChannel_equiv {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ChannelEquiv (polarUpChannel (becChannel ε hε0 hε1))
      (becChannel (polarBecStep false ε)
        (polarBecStep_nonneg false hε0 hε1) (polarBecStep_le_one false hε0 hε1)) := by
  have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
  have h42ε : (4 : ℝ) - ε * 2 ≠ 0 := by linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [channelEquiv_def, channelDegraded_def]
  constructor
  · refine ⟨becUpSplit ε hε0 hε1, fun x ↦ pmf_eq_of_toReal_eq fun ⟨y₁, y₂⟩ ↦ ?_⟩
    rw [toReal_bind_apply, Fintype.sum_option, sum_zmod2_eq]
    simp only [toReal_polarUpChannel_apply, toReal_becUpSplit, polarBecStep_false, becUpSplitAux]
    rcases option_zmod2_cases y₁ with rfl | rfl | rfl <;>
      rcases option_zmod2_cases y₂ with rfl | rfl | rfl <;>
      rcases zmod2_cases x with rfl | rfl <;>
      simp only [toReal_becChannel_apply_none, toReal_becChannel_apply_some, h01, h10, h11,
        ↓reduceIte, and_true, and_false, or_self, or_true, or_false, mul_zero, zero_mul,
        add_zero, zero_add] <;>
      (field_simp [h2ε, h42ε]; ring)
  · refine channelDegraded_of_map becUpCollapse fun x ↦ pmf_eq_of_toReal_eq fun o ↦ ?_
    rw [toReal_map_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_option, sum_zmod2_eq, becUpCollapse, toReal_polarUpChannel_apply,
      polarBecStep_false]
    rcases option_zmod2_cases o with rfl | rfl | rfl <;>
      rcases zmod2_cases x with rfl | rfl <;>
      simp only [toReal_becChannel_apply_none, toReal_becChannel_apply_some, h01, h10, h11,
        ↓reduceIte, Option.some.injEq, reduceCtorEq, mul_zero, zero_mul, add_zero, zero_add] <;>
      ring

private def becDownCollapse :
    Option (ZMod 2) × Option (ZMod 2) × ZMod 2 → Option (ZMod 2)
  | (none, none, _) => none
  | (_, some b, _) => some b
  | (some a, none, u₁) => some (a + u₁)

private def becDownSplitAux (ε : ℝ) (o : Option (ZMod 2))
    (p : Option (ZMod 2) × Option (ZMod 2) × ZMod 2) : ℝ :=
  match o, p with
  | none, (none, none, _) => 1 / 2
  | some z, (some a, some b, u₁) =>
      if b = z ∧ a = u₁ + z then (1 - ε) / (2 * (1 + ε)) else 0
  | some z, (some a, none, u₁) => if a = u₁ + z then ε / (2 * (1 + ε)) else 0
  | some z, (none, some b, _) => if b = z then ε / (2 * (1 + ε)) else 0
  | _, _ => 0

private lemma becDownSplitAux_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o : Option (ZMod 2)) (p : Option (ZMod 2) × Option (ZMod 2) × ZMod 2) :
    0 ≤ becDownSplitAux ε o p := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h1εp : (0 : ℝ) < 1 + ε := by linarith
  rcases o with _ | z <;> rcases p with ⟨_ | a, _ | b, u₁⟩ <;>
    simp only [becDownSplitAux]
  all_goals (try split_ifs) <;> positivity

private lemma becDownSplitAux_sum {ε : ℝ} (hε0 : 0 ≤ ε) (o : Option (ZMod 2)) :
    ∑ p : Option (ZMod 2) × Option (ZMod 2) × ZMod 2, becDownSplitAux ε o p = 1 := by
  have h1εp : (1 : ℝ) + ε ≠ 0 := by linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_zmod2_eq, becDownSplitAux]
  rcases o with _ | z
  · norm_num
  · rcases zmod2_cases z with rfl | rfl <;>
      simp only [add_zero, zero_add, h01, h10, h11, ↓reduceIte, and_self, and_false, and_true] <;>
      (field_simp [h1εp]; ring)

private def becDownSplit (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel (Option (ZMod 2)) (Option (ZMod 2) × Option (ZMod 2) × ZMod 2) :=
  fun o ↦ PMF.ofFintype (fun p ↦ ENNReal.ofReal (becDownSplitAux ε o p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ becDownSplitAux_nonneg hε0 hε1 o p),
      becDownSplitAux_sum hε0 o, ENNReal.ofReal_one])

private lemma toReal_becDownSplit (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o : Option (ZMod 2)) (p : Option (ZMod 2) × Option (ZMod 2) × ZMod 2) :
    (becDownSplit ε hε0 hε1 o p).toReal = becDownSplitAux ε o p := by
  simp [becDownSplit, ENNReal.toReal_ofReal (becDownSplitAux_nonneg hε0 hε1 o p)]

private lemma polarDownChannel_becChannel_equiv {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ChannelEquiv (polarDownChannel (becChannel ε hε0 hε1))
      (becChannel (polarBecStep true ε)
        (polarBecStep_nonneg true hε0 hε1) (polarBecStep_le_one true hε0 hε1)) := by
  have h1εp : (1 : ℝ) + ε ≠ 0 := by linarith
  have h22ε : (2 : ℝ) + ε * 2 ≠ 0 := by linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [channelEquiv_def, channelDegraded_def]
  constructor
  · refine ⟨becDownSplit ε hε0 hε1, fun x ↦ pmf_eq_of_toReal_eq fun ⟨y₁, y₂, u₁⟩ ↦ ?_⟩
    rw [toReal_bind_apply, Fintype.sum_option, sum_zmod2_eq]
    simp only [toReal_polarDownChannel_apply, toReal_becDownSplit, polarBecStep_true,
      becDownSplitAux]
    rcases option_zmod2_cases y₁ with rfl | rfl | rfl <;>
      rcases option_zmod2_cases y₂ with rfl | rfl | rfl <;>
      rcases zmod2_cases u₁ with rfl | rfl <;>
      rcases zmod2_cases x with rfl | rfl <;>
      simp only [toReal_becChannel_apply_none, toReal_becChannel_apply_some, h01, h10, h11,
        ↓reduceIte, add_zero, zero_add, and_self, and_false, and_true, mul_zero, zero_mul] <;>
      (first | ring1 | (field_simp [h1εp, h22ε]; ring))
  · refine channelDegraded_of_map becDownCollapse fun x ↦ pmf_eq_of_toReal_eq fun o ↦ ?_
    rw [toReal_map_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_zmod2_eq, becDownCollapse,
      toReal_polarDownChannel_apply, polarBecStep_true]
    rcases option_zmod2_cases o with rfl | rfl | rfl <;>
      rcases zmod2_cases x with rfl | rfl <;>
      simp only [toReal_becChannel_apply_none, toReal_becChannel_apply_some, h01, h10, h11,
        ↓reduceIte, add_zero, zero_add, Option.some.injEq, reduceCtorEq, mul_zero, zero_mul] <;>
      ring

private lemma polarChannel_equiv_of_equiv {Y₁ Y₂ : Type*}
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelEquiv W Q) (α : List Bool) :
    ChannelEquiv (polarChannel W α) (polarChannel Q α) := by
  rw [channelEquiv_def] at h ⊢
  exact ⟨polarChannel_degraded_mono α h.1, polarChannel_degraded_mono α h.2⟩

/-- Exact BEC polarization equivalence: starting from `becChannel ε h0 h1`, the synthesized polar
channel `polarChannel (becChannel ε h0 h1) α` is stochastically degradation-equivalent to
`becChannel (polarBecPoly α ε)`. -/
theorem polarChannel_becChannel_equiv {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (α : List Bool) :
    ChannelEquiv (polarChannel (becChannel ε hε0 hε1) α)
      (becChannel (polarBecPoly α ε)
        (polarBecPoly_nonneg α hε0 hε1) (polarBecPoly_le_one α hε0 hε1)) := by
  induction α generalizing ε with
  | nil =>
    change ChannelEquiv (polarChannel (becChannel ε hε0 hε1) []) (becChannel ε hε0 hε1)
    rw [polarChannel_nil]
    exact channelEquiv_refl _
  | cons b α ih =>
    have hb : ChannelEquiv (polarChannel (becChannel ε hε0 hε1) [b])
        (becChannel (polarBecStep b ε)
          (polarBecStep_nonneg b hε0 hε1) (polarBecStep_le_one b hε0 hε1)) := by
      cases b with
      | false =>
        rw [polarChannel_singleton_false]
        exact polarUpChannel_becChannel_equiv hε0 hε1
      | true =>
        rw [polarChannel_singleton_true]
        exact polarDownChannel_becChannel_equiv hε0 hε1
    have hcon : ChannelEquiv (polarChannel (becChannel ε hε0 hε1) (b :: α))
        (polarChannel (polarChannel (becChannel ε hε0 hε1) [b]) α) :=
      polarChannel_append_equiv (becChannel ε hε0 hε1) [b] α
    have hstep := polarChannel_equiv_of_equiv hb α
    exact channelEquiv_trans (channelEquiv_trans hcon hstep)
      (ih (polarBecStep_nonneg b hε0 hε1) (polarBecStep_le_one b hε0 hε1))

/-- Exact Bhattacharyya parameter of a polarized BEC:
$Z(\mathrm{BEC}(\varepsilon)^\alpha) = Z_\alpha(\varepsilon)$. -/
@[simp, grind =]
theorem bhattacharyyaCoeff_polarChannel_becChannel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α : List Bool) :
    bhattacharyyaCoeff (polarChannel (becChannel ε hε0 hε1) α) 0 1 = polarBecPoly α ε := by
  have heq := polarChannel_becChannel_equiv hε0 hε1 α
  have h1 := bhattacharyyaCoeff_le_of_channelDegraded (ceq_fwd heq) 0 1
  have h2 := bhattacharyyaCoeff_le_of_channelDegraded (ceq_bwd heq) 0 1
  rw [bhattacharyyaCoeff_becChannel] at h1 h2
  exact le_antisymm h2 h1

/-- Exact uniform-prior bit-error probability of a polarized BEC:
$P_e(\mathrm{BEC}(\varepsilon)^\alpha) = Z_\alpha(\varepsilon) / 2$. -/
@[simp, grind =]
theorem binaryErrorProb_polarChannel_becChannel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α : List Bool) :
    binaryErrorProb (polarChannel (becChannel ε hε0 hε1) α) = polarBecPoly α ε / 2 := by
  have heq := polarChannel_becChannel_equiv hε0 hε1 α
  have h1 := binaryErrorProb_le_of_channelDegraded (ceq_fwd heq)
  have h2 := binaryErrorProb_le_of_channelDegraded (ceq_bwd heq)
  rw [binaryErrorProb_becChannel] at h1 h2
  exact le_antisymm h2 h1

/-- Exact symmetric capacity of a polarized BEC:
$I(\mathrm{BEC}(\varepsilon)^\alpha) = 1 - Z_\alpha(\varepsilon)$. -/
@[simp, grind =]
theorem binarySymmetricCapacity_polarChannel_becChannel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α : List Bool) :
    binarySymmetricCapacity (polarChannel (becChannel ε hε0 hε1) α) = 1 - polarBecPoly α ε := by
  have heq := polarChannel_becChannel_equiv hε0 hε1 α
  have h1 := binarySymmetricCapacity_le_of_channelDegraded (ceq_fwd heq)
  have h2 := binarySymmetricCapacity_le_of_channelDegraded (ceq_bwd heq)
  rw [binarySymmetricCapacity_becChannel] at h1 h2
  exact le_antisymm h1 h2

/-- Binary erasure channel partial order: `α ⪯_BEC γ` iff `polarBecPoly γ x ≤ polarBecPoly α x`
for every erasure probability `x ∈ [0, 1]`. -/
def PolarBecLE (α γ : List Bool) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → polarBecPoly γ x ≤ polarBecPoly α x

/-- Definitional expansion of `InformationTheory.PolarBecLE`. -/
theorem polarBecLE_def (α γ : List Bool) :
    PolarBecLE α γ = (∀ x : ℝ, 0 ≤ x → x ≤ 1 → polarBecPoly γ x ≤ polarBecPoly α x) :=
  (rfl)

/-- Reflexivity of `InformationTheory.PolarBecLE`. -/
@[refl, simp]
theorem polarBecLE_refl (α : List Bool) : PolarBecLE α α :=
  fun _ _ _ ↦ le_rfl

/-- Transitivity of `InformationTheory.PolarBecLE`. -/
theorem polarBecLE_trans {α β γ : List Bool} (h₁ : PolarBecLE α β) (h₂ : PolarBecLE β γ) :
    PolarBecLE α γ :=
  fun x hx0 hx1 ↦ (h₂ x hx0 hx1).trans (h₁ x hx0 hx1)

/-- Right-concatenation monotonicity for `PolarBecLE`:
if `α ⪯_BEC γ`, then `α ++ τ ⪯_BEC γ ++ τ`. -/
theorem polarBecLE_append_right {α γ : List Bool} (h : PolarBecLE α γ) (τ : List Bool) :
    PolarBecLE (α ++ τ) (γ ++ τ) := by
  intro x hx0 hx1
  rw [polarBecPoly_append, polarBecPoly_append]
  exact polarBecPoly_mono τ (polarBecPoly_nonneg γ hx0 hx1) (h x hx0 hx1)
    (polarBecPoly_le_one α hx0 hx1)

/-- Left-concatenation monotonicity for `PolarBecLE`:
if `α ⪯_BEC γ`, then `τ ++ α ⪯_BEC τ ++ γ`. -/
theorem polarBecLE_append_left {α γ : List Bool} (h : PolarBecLE α γ) (τ : List Bool) :
    PolarBecLE (τ ++ α) (τ ++ γ) := by
  intro x hx0 hx1
  rw [polarBecPoly_append, polarBecPoly_append]
  exact h (polarBecPoly τ x) (polarBecPoly_nonneg τ hx0 hx1) (polarBecPoly_le_one τ hx0 hx1)

/-- Any degradation relation holding on all BECs implies `PolarBecLE`. -/
theorem polarBecLE_of_channelDegraded {α γ : List Bool}
    (h : ∀ {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      ChannelDegraded (polarChannel (becChannel ε hε0 hε1) α)
        (polarChannel (becChannel ε hε0 hε1) γ)) :
    PolarBecLE α γ := by
  intro x hx0 hx1
  have hz := bhattacharyyaCoeff_le_of_channelDegraded (h hx0 hx1) 0 1
  rwa [bhattacharyyaCoeff_polarChannel_becChannel, bhattacharyyaCoeff_polarChannel_becChannel] at hz

/-- `PolarBecLE α γ` holds if and only if `BEC(ε)^α ⪯ BEC(ε)^γ` for every `ε ∈ [0, 1]`. -/
theorem polarBecLE_iff_polarChannel_degraded {α γ : List Bool} :
    PolarBecLE α γ ↔
      ∀ {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
        ChannelDegraded (polarChannel (becChannel ε hε0 hε1) α)
          (polarChannel (becChannel ε hε0 hε1) γ) := by
  refine ⟨fun h ε hε0 hε1 ↦ ?_, polarBecLE_of_channelDegraded⟩
  have h1 := ceq_fwd (polarChannel_becChannel_equiv hε0 hε1 α)
  have h2 := ceq_bwd (polarChannel_becChannel_equiv hε0 hε1 γ)
  have hbec : ChannelDegraded
      (becChannel (polarBecPoly α ε)
        (polarBecPoly_nonneg α hε0 hε1) (polarBecPoly_le_one α hε0 hε1))
      (becChannel (polarBecPoly γ ε)
        (polarBecPoly_nonneg γ hε0 hε1) (polarBecPoly_le_one γ hε0 hε1)) :=
    (channelDegraded_becChannel_iff _ _ _ _).mpr (h ε hε0 hε1)
  exact channelDegraded_trans h1 (channelDegraded_trans hbec h2)

/-- Soundness of the universal polar partial order for `PolarBecLE`:
`PolarChannelLE n i j → PolarBecLE (polarFinToPath n i) (polarFinToPath n j)`. -/
theorem polarBecLE_of_polarChannelLE {n : ℕ} {i j : Fin (2 ^ n)} (h : PolarChannelLE n i j) :
    PolarBecLE (polarFinToPath n i) (polarFinToPath n j) :=
  polarBecLE_of_channelDegraded fun hε0 hε1 ↦
    polarChannel_degraded_of_polarChannelLE (becChannel _ hε0 hε1) h

/-- Self-duality of `PolarBecLE` under bitwise complementation:
`α ⪯_BEC γ ↔ γ.map (!·) ⪯_BEC α.map (!·)`. -/
theorem polarBecLE_bitInv {α γ : List Bool} :
    PolarBecLE α γ ↔ PolarBecLE (γ.map (!·)) (α.map (!·)) := by
  constructor
  · intro h x hx0 hx1
    rw [polarBecPoly_bitInv, polarBecPoly_bitInv]
    linarith [h (1 - x) (sub_nonneg.mpr hx1) (by linarith)]
  · intro h x hx0 hx1
    have h1 := h (1 - x) (sub_nonneg.mpr hx1) (by linarith)
    rw [polarBecPoly_bitInv, polarBecPoly_bitInv, sub_sub_cancel] at h1
    linarith

end BecEquiv

/-! ### 3. Universal channel-degradation path reordering and count bounds -/

section CountReordering

private lemma polarChannel_degraded_zero_one_swap {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    ChannelDegraded (polarChannel W (false :: true :: α))
      (polarChannel W (true :: false :: α)) := by
  change ChannelDegraded (polarChannel W ([false, true] ++ α))
    (polarChannel W ([true, false] ++ α))
  exact channelDegraded_trans (ceq_fwd (polarChannel_append_equiv W [false, true] α))
    (channelDegraded_trans
      (polarChannel_degraded_mono α (polarUpDown_degraded_polarDownUp W))
      (ceq_bwd (polarChannel_append_equiv W [true, false] α)))

/-- Moving an initial up-step `false` to the end improves the synthesized channel:
$W^{0\alpha} \preceq W^{\alpha 0}$. -/
theorem polarChannel_degraded_zero_cons {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α : List Bool) :
    ChannelDegraded (polarChannel W (false :: α)) (polarChannel W (α ++ [false])) := by
  induction α generalizing Y W with
  | nil => exact channelDegraded_refl _
  | cons b α ih =>
    cases b with
    | false =>
      have ihu := ih (polarUpChannel W)
      rw [← polarChannel_cons_false W (false :: α),
        ← polarChannel_cons_false W (α ++ [false])] at ihu
      rw [List.cons_append]
      exact ihu
    | true =>
      have ihd := ih (polarDownChannel W)
      rw [← polarChannel_cons_true W (false :: α),
        ← polarChannel_cons_true W (α ++ [false])] at ihd
      rw [List.cons_append]
      exact channelDegraded_trans (polarChannel_degraded_zero_one_swap W α) ihd

/-- Moving a trailing down-step `true` to the front improves the synthesized channel:
$W^{\alpha 1} \preceq W^{1\alpha}$. -/
theorem polarChannel_degraded_append_true {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α : List Bool) :
    ChannelDegraded (polarChannel W (α ++ [true])) (polarChannel W (true :: α)) := by
  induction α generalizing Y W with
  | nil => exact channelDegraded_refl _
  | cons b α ih =>
    cases b with
    | false =>
      have ihu := ih (polarUpChannel W)
      rw [← polarChannel_cons_false W (α ++ [true]),
        ← polarChannel_cons_false W (true :: α)] at ihu
      rw [List.cons_append]
      exact channelDegraded_trans ihu (polarChannel_degraded_zero_one_swap W α)
    | true =>
      have ihd := ih (polarDownChannel W)
      rw [← polarChannel_cons_true W (α ++ [true]),
        ← polarChannel_cons_true W (true :: α)] at ihd
      rw [List.cons_append]
      exact ihd

/-- Count-based lower bound in channel degradation:
$W^{0^{n_0(\alpha)} 1^{n_1(\alpha)}} \preceq W^\alpha$. -/
theorem polarChannel_degraded_count_lower {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α : List Bool) :
    ChannelDegraded
      (polarChannel W (List.replicate (α.count false) false ++ List.replicate (α.count true) true))
      (polarChannel W α) := by
  induction α generalizing Y W with
  | nil => exact channelDegraded_refl _
  | cons b α ih =>
    cases b with
    | false =>
      have h0 : (false :: α).count false = α.count false + 1 := by simp
      have h1 : (false :: α).count true = α.count true := by simp
      rw [h0, h1, List.replicate_succ, List.cons_append]
      have ihu := ih (polarUpChannel W)
      rwa [← polarChannel_cons_false W _, ← polarChannel_cons_false W α] at ihu
    | true =>
      have h0 : (true :: α).count false = α.count false := by simp
      have h1 : (true :: α).count true = α.count true + 1 := by simp
      rw [h0, h1, List.replicate_succ', ← List.append_assoc]
      have ihd := ih (polarDownChannel W)
      rw [← polarChannel_cons_true W _, ← polarChannel_cons_true W α] at ihd
      exact channelDegraded_trans (polarChannel_degraded_append_true W _) ihd

/-- Count-based upper bound in channel degradation:
$W^\alpha \preceq W^{1^{n_1(\alpha)} 0^{n_0(\alpha)}}$. -/
theorem polarChannel_degraded_count_upper {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α : List Bool) :
    ChannelDegraded (polarChannel W α)
      (polarChannel W (List.replicate (α.count true) true ++
        List.replicate (α.count false) false)) := by
  induction α generalizing Y W with
  | nil => exact channelDegraded_refl _
  | cons b α ih =>
    cases b with
    | false =>
      have h0 : (false :: α).count false = α.count false + 1 := by simp
      have h1 : (false :: α).count true = α.count true := by simp
      rw [h0, h1, List.replicate_succ', ← List.append_assoc]
      have ihu := ih (polarUpChannel W)
      rw [← polarChannel_cons_false W α, ← polarChannel_cons_false W _] at ihu
      exact channelDegraded_trans ihu (polarChannel_degraded_zero_cons W _)
    | true =>
      have h0 : (true :: α).count false = α.count false := by simp
      have h1 : (true :: α).count true = α.count true + 1 := by simp
      rw [h0, h1, List.replicate_succ, List.cons_append]
      have ihd := ih (polarDownChannel W)
      rwa [← polarChannel_cons_true W α, ← polarChannel_cons_true W _] at ihd

private lemma polarChannel_degraded_rep_false_rep_true {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) (k : ℕ) :
    ChannelDegraded (polarChannel W (List.replicate k false))
      (polarChannel W (List.replicate k true)) := by
  induction k generalizing Y W with
  | zero => exact channelDegraded_refl _
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    have hstep : ChannelDegraded (polarChannel (polarUpChannel W) (List.replicate k false))
        (polarChannel (polarDownChannel W) (List.replicate k false)) :=
      polarChannel_degraded_mono (List.replicate k false)
        (polarUpChannel_degraded_polarDownChannel W)
    rw [← polarChannel_cons_false W _, ← polarChannel_cons_true W _] at hstep
    have ihd := ih (polarDownChannel W)
    rw [← polarChannel_cons_true W _, ← polarChannel_cons_true W _] at ihd
    exact channelDegraded_trans hstep ihd

/-- Homogeneous block degradation monotonicity: if $a + b = c + d$ and $a \le c$, then
$W^{1^a 0^b} \preceq W^{1^c 0^d}$. -/
theorem polarChannel_degraded_rep_true_false_of_le {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) {a b c d : ℕ} (hlen : a + b = c + d) (hle : a ≤ c) :
    ChannelDegraded (polarChannel W (List.replicate a true ++ List.replicate b false))
      (polarChannel W (List.replicate c true ++ List.replicate d false)) := by
  let k : ℕ := c - a
  have hc : c = a + k := by omega
  have hb : b = k + d := by omega
  rw [hc, hb, List.replicate_add, List.replicate_add, List.append_assoc (List.replicate a true)]
  refine channelDegraded_trans
    (ceq_fwd (polarChannel_append_equiv W (List.replicate a true) _))
    (channelDegraded_trans ?_
      (ceq_bwd (polarChannel_append_equiv W (List.replicate a true) _)))
  exact channelDegraded_trans
    (ceq_fwd (polarChannel_append_equiv (polarChannel W (List.replicate a true))
      (List.replicate k false) (List.replicate d false)))
    (channelDegraded_trans
      (polarChannel_degraded_mono (List.replicate d false)
        (polarChannel_degraded_rep_false_rep_true (polarChannel W (List.replicate a true)) k))
      (ceq_bwd (polarChannel_append_equiv (polarChannel W (List.replicate a true))
        (List.replicate k true) (List.replicate d false))))

/-- Reverse homogeneous block degradation monotonicity: if $a + b = c + d$ and $c \le a$, then
$W^{0^a 1^b} \preceq W^{0^c 1^d}$. -/
theorem polarChannel_degraded_rep_false_true_of_ge {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) {a b c d : ℕ} (hlen : a + b = c + d) (hle : c ≤ a) :
    ChannelDegraded (polarChannel W (List.replicate a false ++ List.replicate b true))
      (polarChannel W (List.replicate c false ++ List.replicate d true)) := by
  let k : ℕ := a - c
  have ha : a = c + k := by omega
  have hd : d = k + b := by omega
  rw [ha, hd, List.replicate_add, List.replicate_add, List.append_assoc (List.replicate c false)]
  refine channelDegraded_trans
    (ceq_fwd (polarChannel_append_equiv W (List.replicate c false) _))
    (channelDegraded_trans ?_
      (ceq_bwd (polarChannel_append_equiv W (List.replicate c false) _)))
  exact channelDegraded_trans
    (ceq_fwd (polarChannel_append_equiv (polarChannel W (List.replicate c false))
      (List.replicate k false) (List.replicate b true)))
    (channelDegraded_trans
      (polarChannel_degraded_mono (List.replicate b true)
        (polarChannel_degraded_rep_false_rep_true (polarChannel W (List.replicate c false)) k))
      (ceq_bwd (polarChannel_append_equiv (polarChannel W (List.replicate c false))
        (List.replicate k true) (List.replicate b true))))

end CountReordering

end InformationTheory

end
