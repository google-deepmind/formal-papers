module

public import PaperLib.Dynamics.ConformalIFS.Basic

import Mathlib.Analysis.Subadditive

/-!
# Topological Pressure and Similarity Specialization for Conformal IFS

This module develops topological pressure, the finiteness parameter, similarity specializations,
and concrete non-vacuity witnesses for countable conformal iterated function systems (CIFSs):

1. **Level-$n$ pressure sums**: `Dynamics.cifsPressureSum` (summed over
   `{w : Word ι // w.length = n}` in `ℝ≥0∞` so divergent series evaluate to `⊤`),
   antitonicity in `t`, submultiplicativity, BDP supermultiplicativity, positivity, and the `⊤`-
   and finiteness-propagation dichotomies.
2. **Topological pressure and finiteness parameter**: `Dynamics.cifsPressure` in `EReal`,
   Fekete convergence `Dynamics.IsConformalIFS.tendsto_cifsPressure`, subadditive upper bound
   `Dynamics.IsConformalIFS.cifsPressure_le_div`, antitonicity and quantitative contraction gap
   `Dynamics.IsConformalIFS.cifsPressure_le_add_mul_log`, strict antitonicity where finite,
   `cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top`, `cifsPressure_lt_zero_iff_summable_word`,
   and `Dynamics.cifsFinitenessParam`.
3. **Similarity specialization and non-vacuity witnesses**:
   `Dynamics.IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity`,
   `Dynamics.IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity_summable`,
   middle-thirds Cantor witnesses `Dynamics.cifsPressure_cantor`,
   `Dynamics.cifsPressure_cantor_one_lt_zero`, `Dynamics.not_cifsPressure_cantor_zero_le_zero`, and
   infinite-alphabet witness `Dynamics.IsConformalIFS.cifsPressure_eq_top_zero_of_infinite`.

## Main declarations

- `Dynamics.cifsPressureSum`, `Dynamics.cifsPressureSum_def`, `Dynamics.cifsPressureSum_zero`,
  `Dynamics.cifsPressureSum_one`: level-$n$ pressure sums in `ℝ≥0∞`.
- `Dynamics.IsConformalIFS.cifsPressureSum_antitone_in_t`, `cifsPressureSum_add_le`,
  `le_cifsPressureSum_add`, `cifsPressureSum_pos`, `cifsPressureSum_eq_top_of_one_eq_top`,
  `cifsPressureSum_lt_top_of_one_lt_top`: monotonicity, multiplicativity, and `⊤`-dichotomy.
- `Dynamics.cifsPressure`, `Dynamics.cifsPressure_def`, `Dynamics.cifsFinitenessParam`,
  `Dynamics.cifsFinitenessParam_def`, `Dynamics.cifsFinitenessParam_le_of_pressure_lt_top`:
  topological pressure in `EReal` and finiteness parameter in `ℝ≥0∞`.
- `Dynamics.IsConformalIFS.tendsto_cifsPressure`, `cifsPressure_le_div`, `cifsPressure_antitone`,
  `cifsPressure_le_add_mul_log`, `cifsPressure_strictAnti_of_lt_top`,
  `cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top`,
  `tsum_cifsPressureSum_lt_top_of_pressure_lt_zero`,
  `cifsPressure_lt_zero_iff_summable_word`: Fekete convergence, rate of decrease, and
  word-summability equivalence.
- `Dynamics.IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity`,
  `cifsPressure_eq_log_tsum_of_similarity_summable`: similarity CIFS pressure formulas.
- `Dynamics.cifsPressure_cantor`, `Dynamics.cifsPressure_cantor_one_lt_zero`,
  `Dynamics.not_cifsPressure_cantor_zero_le_zero`,
  `Dynamics.IsConformalIFS.cifsPressure_eq_top_zero_of_infinite`: non-vacuity witnesses.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Level-$n$ Pressure Sums and Basic Multiplicativity -/

section PressureSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The level-$n$ topological pressure sum
`∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (derivSupNorm S V w.1 ^ t)` in `ℝ≥0∞`.
Using `ℝ≥0∞` over the exact length-$n$ word subtype avoids totalized `ℝ`-`tsum` defaults so
divergent series evaluate to `⊤`. -/
noncomputable def cifsPressureSum
    (S : ι → E → E) (V : Set E) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (derivSupNorm S V w.val ^ t)

/-- Definitional unfolding of `Dynamics.cifsPressureSum`. -/
lemma cifsPressureSum_def (S : ι → E → E) (V : Set E) (n : ℕ) (t : ℝ) :
    cifsPressureSum S V n t =
      ∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (derivSupNorm S V w.val ^ t) := rfl

private lemma ennreal_tsum_mul_tsum {α β : Type*}
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 :=
  calc (∑' a, f a) * (∑' b, g b) = ∑' a, f a * (∑' b, g b) := ENNReal.tsum_mul_right.symm
    _ = ∑' a, ∑' b, f a * g b := by simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' p : α × β, f p.1 * g p.2 := (tsum_prod (f := fun a b ↦ f a * g b)).symm

private def wordLengthZeroEquiv (ι : Type*) : {w : Word ι // w.length = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl⟩
  left_inv w := Subtype.ext (List.length_eq_zero_iff.mp w.property).symm
  right_inv _ := rfl

private def wordLengthOneEquiv (ι : Type*) : {w : Word ι // w.length = 1} ≃ ι where
  toFun w := w.val.head (by intro h; have hw := w.property; simp [h] at hw)
  invFun i := ⟨[i], rfl⟩
  left_inv w := by rcases w with ⟨l, hl⟩; match l, hl with | [a], _ => rfl
  right_inv _ := rfl

private def wordLengthAddEquiv (ι : Type*) (m n : ℕ) :
    {w : Word ι // w.length = m + n} ≃
      {u : Word ι // u.length = m} × {v : Word ι // v.length = n} where
  toFun w := (⟨w.val.take m, by simp [w.property]⟩, ⟨w.val.drop m, by simp [w.property]⟩)
  invFun p := ⟨p.1.val ++ p.2.val, by simp [p.1.property, p.2.property]⟩
  left_inv w := Subtype.ext (List.take_append_drop m w.val)
  right_inv p := by ext <;> simp [p.1.property]

private def wordLengthSuccEquiv (ι : Type*) (n : ℕ) :
    {w : Word ι // w.length = n + 1} ≃ ι × {u : Word ι // u.length = n} where
  toFun w := (w.val.head (by intro h; have hw := w.property; simp [h] at hw),
    ⟨w.val.tail, by simp [List.length_tail, w.property]⟩)
  invFun p := ⟨p.1 :: p.2.val, by simp [p.2.property]⟩
  left_inv w := by rcases w with ⟨l, hl⟩; cases l with | nil => simp at hl | cons _ _ => rfl
  right_inv _ := by ext <;> rfl

private def wordSigmaEquiv (ι : Type*) :
    Word ι ≃ Σ n : ℕ, {w : Word ι // w.length = n} where
  toFun w := ⟨w.length, ⟨w, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨n, ⟨w, rfl⟩⟩; rfl

/-- At level `0`, `cifsPressureSum S V 0 t = 1` whenever `E` is nontrivial and `V` is nonempty. -/
@[simp]
theorem cifsPressureSum_zero [Nontrivial E] (S : ι → E → E) {V : Set E} (hV : V.Nonempty)
    (t : ℝ) : cifsPressureSum S V 0 t = 1 := by
  rw [cifsPressureSum_def, ← (wordLengthZeroEquiv ι).symm.tsum_eq
    (fun w : {w : Word ι // w.length = 0} ↦ ENNReal.ofReal (derivSupNorm S V w.val ^ t))]
  simp [wordLengthZeroEquiv, derivSupNorm_nil S hV]

/-- At level `1`, `cifsPressureSum S V 1 t` equals
`∑' i : ι, ENNReal.ofReal (derivSupNorm S V [i] ^ t)`. -/
theorem cifsPressureSum_one (S : ι → E → E) (V : Set E) (t : ℝ) :
    cifsPressureSum S V 1 t = ∑' i : ι, ENNReal.ofReal (derivSupNorm S V [i] ^ t) := by
  rw [cifsPressureSum_def, ← (wordLengthOneEquiv ι).symm.tsum_eq
    (fun w : {w : Word ι // w.length = 1} ↦ ENNReal.ofReal (derivSupNorm S V w.val ^ t))]; rfl

private lemma cifsPressureSum_split (S : ι → E → E) (V : Set E) (m n : ℕ) (t : ℝ) :
    cifsPressureSum S V (m + n) t =
      ∑' p : {u : Word ι // u.length = m} × {v : Word ι // v.length = n},
        ENNReal.ofReal (derivSupNorm S V (p.1.val ++ p.2.val) ^ t) := by
  rw [cifsPressureSum_def, ← (wordLengthAddEquiv ι m n).symm.tsum_eq
    (fun w : {w : Word ι // w.length = m + n} ↦ ENNReal.ofReal (derivSupNorm S V w.val ^ t))]; rfl

end PressureSum

section PressureSumCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma derivSupNorm_le_one (h : IsConformalIFS S X V) (w : Word ι) :
    derivSupNorm S V w ≤ 1 := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  exact (h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le) w).trans
    (pow_le_one₀ hξ.1.le hξ.2.le)

/-- For a CIFS on a nontrivial space, `t ↦ cifsPressureSum S V n t` is antitone on `ℝ`. -/
theorem IsConformalIFS.cifsPressureSum_antitone_in_t [Nontrivial E] (h : IsConformalIFS S X V)
    (n : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cifsPressureSum S V n t₂ ≤ cifsPressureSum S V n t₁ :=
  tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge (h.derivSupNorm_pos w.val) (derivSupNorm_le_one h w.val) ht)

private lemma ofReal_bdp_mul_eq {K u v t : ℝ} (hK : 0 < K) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal (K ^ (-t)) * (ENNReal.ofReal (u ^ t) * ENNReal.ofReal (v ^ t)) =
      ENNReal.ofReal ((K⁻¹ * u * v) ^ t) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu t),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le (-t)), ← Real.mul_rpow hu hv,
    Real.rpow_neg hK.le, ← Real.inv_rpow hK.le,
    ← Real.mul_rpow (inv_nonneg.mpr hK.le) (mul_nonneg hu hv), ← mul_assoc]

/-- Submultiplicativity of `cifsPressureSum` for `t ≥ 0`:
`cifsPressureSum S V (m + n) t ≤ cifsPressureSum S V m t * cifsPressureSum S V n t`. -/
theorem IsConformalIFS.cifsPressureSum_add_le (h : IsConformalIFS S X V) (m n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    cifsPressureSum S V (m + n) t ≤ cifsPressureSum S V m t * cifsPressureSum S V n t := by
  rw [cifsPressureSum_split, cifsPressureSum_def, cifsPressureSum_def, ennreal_tsum_mul_tsum]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (derivSupNorm_nonneg S V u.val) t),
    ← Real.mul_rpow (derivSupNorm_nonneg S V u.val) (derivSupNorm_nonneg S V v.val)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (derivSupNorm_nonneg S V _) (h.derivSupNorm_append_le u.val v.val) ht)

/-- BDP supermultiplicativity of `cifsPressureSum` for `t ≥ 0`:
`ENNReal.ofReal (K ^ (-t)) * (cifsPressureSum S V m t * cifsPressureSum S V n t) ≤
  cifsPressureSum S V (m + n) t`. -/
theorem IsConformalIFS.le_cifsPressureSum_add (h : IsConformalIFS S X V) {K : ℝ} (hK : 0 < K)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (K ^ (-t)) * (cifsPressureSum S V m t * cifsPressureSum S V n t) ≤
      cifsPressureSum S V (m + n) t := by
  rw [cifsPressureSum_def, cifsPressureSum_def, ennreal_tsum_mul_tsum, ← ENNReal.tsum_mul_left,
    cifsPressureSum_split]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [ofReal_bdp_mul_eq hK (derivSupNorm_nonneg S V u.val) (derivSupNorm_nonneg S V v.val)]
  have hnn : 0 ≤ K⁻¹ * derivSupNorm S V u.val * derivSupNorm S V v.val := by
    have := derivSupNorm_nonneg S V u.val; have := derivSupNorm_nonneg S V v.val; positivity
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hnn (h.le_derivSupNorm_append hK hbdp u.val v.val) ht)

private lemma cifsPressureSum_mul_le_add_of_neg [Nontrivial E] (h : IsConformalIFS S X V)
    (m n : ℕ) {t : ℝ} (ht : t < 0) :
    cifsPressureSum S V m t * cifsPressureSum S V n t ≤ cifsPressureSum S V (m + n) t := by
  rw [cifsPressureSum_def, cifsPressureSum_def, ennreal_tsum_mul_tsum, cifsPressureSum_split]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (derivSupNorm_nonneg S V u.val) t),
    ← Real.mul_rpow (derivSupNorm_nonneg S V u.val) (derivSupNorm_nonneg S V v.val)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (h.derivSupNorm_pos (u.val ++ v.val)) (h.derivSupNorm_append_le u.val v.val) ht.le)

private lemma cifsPressureSum_add_le_of_neg [Nontrivial E] (h : IsConformalIFS S X V)
    {K : ℝ} (hK : 0 < K)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    (m n : ℕ) {t : ℝ} (ht : t < 0) :
    cifsPressureSum S V (m + n) t ≤
      ENNReal.ofReal (K ^ (-t)) * (cifsPressureSum S V m t * cifsPressureSum S V n t) := by
  rw [cifsPressureSum_split, cifsPressureSum_def, cifsPressureSum_def, ennreal_tsum_mul_tsum,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  rw [ofReal_bdp_mul_eq hK (derivSupNorm_nonneg S V u.val) (derivSupNorm_nonneg S V v.val)]
  have hpos := mul_pos (mul_pos (inv_pos.mpr hK) (h.derivSupNorm_pos u.val))
      (h.derivSupNorm_pos v.val)
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hpos (h.le_derivSupNorm_append hK hbdp u.val v.val) ht.le)

/-- For a CIFS on a nontrivial space, `cifsPressureSum S V n t` is strictly positive for all
`n : ℕ` and `t : ℝ`. -/
theorem IsConformalIFS.cifsPressureSum_pos [Nontrivial E] (h : IsConformalIFS S X V)
    (n : ℕ) (t : ℝ) : 0 < cifsPressureSum S V n t := by
  obtain ⟨i₀⟩ := h.nonempty_index
  let w₀ : {w : Word ι // w.length = n} := ⟨List.replicate n i₀, List.length_replicate⟩
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (h.derivSupNorm_pos w₀.val) t)).trans_le
    (le_tsum (fun w : {w : Word ι // w.length = n} ↦
      ENNReal.ofReal (derivSupNorm S V w.val ^ t)) w₀)

/-- `⊤`-propagation for `cifsPressureSum`: if `cifsPressureSum S V 1 t = ⊤`, then
`cifsPressureSum S V n t = ⊤` for all `n ≥ 1`. -/
theorem IsConformalIFS.cifsPressureSum_eq_top_of_one_eq_top [Nontrivial E]
    (h : IsConformalIFS S X V) {t : ℝ} (h1 : cifsPressureSum S V 1 t = ⊤) :
    ∀ n : ℕ, 1 ≤ n → cifsPressureSum S V n t = ⊤ := by
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => exact h1
  | succ m _ =>
    have hm_pos := (h.cifsPressureSum_pos (m + 1) t).ne'
    rcases le_or_gt 0 t with ht | ht
    · obtain ⟨K, hK1, hbdp⟩ := h.bdp; have hK := zero_lt_one.trans_le hK1
      exact eq_top_iff.mpr ((by rw [h1, ENNReal.mul_top hm_pos, ENNReal.mul_top
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hK (-t))).ne'] : ENNReal.ofReal (K ^ (-t)) *
        (cifsPressureSum S V (m + 1) t * cifsPressureSum S V 1 t) = ⊤) ▸
          h.le_cifsPressureSum_add hK hbdp (m + 1) 1 ht)
    · exact eq_top_iff.mpr ((by rw [h1, ENNReal.mul_top hm_pos] :
        cifsPressureSum S V (m + 1) t * cifsPressureSum S V 1 t = ⊤) ▸
          cifsPressureSum_mul_le_add_of_neg h (m + 1) 1 ht)

/-- Finiteness propagation for `cifsPressureSum`: if `cifsPressureSum S V 1 t < ⊤`, then
`cifsPressureSum S V n t < ⊤` for all `n : ℕ`. -/
theorem IsConformalIFS.cifsPressureSum_lt_top_of_one_lt_top [Nontrivial E]
    (h : IsConformalIFS S X V) {t : ℝ} (h1 : cifsPressureSum S V 1 t < ⊤) :
    ∀ n : ℕ, cifsPressureSum S V n t < ⊤ := by
  intro n; induction n with
  | zero => simp [cifsPressureSum_zero S h.nonempty_V]
  | succ n ih =>
    rcases le_or_gt 0 t with ht | ht
    · exact (h.cifsPressureSum_add_le n 1 ht).trans_lt (ENNReal.mul_lt_top ih h1)
    · obtain ⟨K, hK1, hbdp⟩ := h.bdp
      exact (cifsPressureSum_add_le_of_neg h (zero_lt_one.trans_le hK1) hbdp n 1 ht).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ih h1))

end PressureSumCIFS

/-! ### Section 2: Topological Pressure, Fekete Convergence, and Finiteness Parameter -/

section PressureDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- Topological pressure `P(t) ∈ EReal` of a family `S : ι → E → E` on `V`, defined as the
extended-real lower limit of `n⁻¹ log (cifsPressureSum S V n t)` as `n → ∞`, guarding
`0` (`⊥`) and `⊤` against Mathlib's `ENNReal.toReal ⊤ = 0` and `Real.log 0 = 0` totalizations.
-/
noncomputable def cifsPressure (S : ι → E → E) (V : Set E) (t : ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦
    if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
    else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
    else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `Dynamics.cifsPressure`. -/
lemma cifsPressure_def (S : ι → E → E) (V : Set E) (t : ℝ) :
    cifsPressure S V t = Filter.liminf (fun n : ℕ ↦
      if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
      else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
      else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal))
      Filter.atTop := rfl

/-- The finiteness parameter `θ = inf { t ≥ 0 : P(t) < ⊤ }` in `ℝ≥0∞`. -/
noncomputable def cifsFinitenessParam (S : ι → E → E) (V : Set E) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : cifsPressure S V t < ⊤), (t : ℝ≥0∞)

/-- Definitional unfolding of `Dynamics.cifsFinitenessParam`. -/
lemma cifsFinitenessParam_def (S : ι → E → E) (V : Set E) :
    cifsFinitenessParam S V =
      ⨅ (t : ℝ≥0) (_ : cifsPressure S V t < ⊤), (t : ℝ≥0∞) := rfl

/-- Any `t : ℝ≥0` with `cifsPressure S V t < ⊤` bounds `cifsFinitenessParam S V` above. -/
theorem cifsFinitenessParam_le_of_pressure_lt_top (S : ι → E → E) (V : Set E) {t : ℝ≥0}
    (ht : cifsPressure S V t < ⊤) :
    cifsFinitenessParam S V ≤ (t : ℝ≥0∞) := iInf₂_le t ht

end PressureDef

section PressureCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma cifsPressureSum_single_ge_pow [Nontrivial E] (h : IsConformalIFS S X V)
    (t : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c ^ n) ≤ cifsPressureSum S V n t := by
  obtain ⟨i₀⟩ := h.nonempty_index; obtain ⟨K, hK1, hbdp⟩ := h.bdp
  have hK := zero_lt_one.trans_le hK1
  have h1_i0 : ENNReal.ofReal (derivSupNorm S V [i₀] ^ t) ≤ cifsPressureSum S V 1 t := by
    rw [cifsPressureSum_one]
    exact le_tsum (fun i : ι ↦ ENNReal.ofReal (derivSupNorm S V [i] ^ t)) i₀
  let q : ℝ := K ^ (-max t 0); have hq_pos : 0 < q := Real.rpow_pos_of_pos hK _
  have hq_le1 : q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK1 (neg_nonpos.mpr (le_max_right _ _))
  refine ⟨q * derivSupNorm S V [i₀] ^ t,
    mul_pos hq_pos (Real.rpow_pos_of_pos (h.derivSupNorm_pos [i₀]) t), fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    simpa using (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (Real.rpow_pos_of_pos (h.derivSupNorm_pos [i₀]) t).le hq_le1)).trans h1_i0
  | succ m ih =>
    have hnn1 : 0 ≤ (q * derivSupNorm S V [i₀] ^ t) ^ (m + 1) :=
      pow_nonneg (mul_nonneg hq_pos.le (Real.rpow_nonneg (derivSupNorm_nonneg S V [i₀]) t)) _
    rw [show (q * derivSupNorm S V [i₀] ^ t) ^ (m + 1 + 1) =
        q * ((q * derivSupNorm S V [i₀] ^ t) ^ (m + 1) * derivSupNorm S V [i₀] ^ t) by ring,
      ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_mul hnn1]
    have hmul := mul_le_mul (ih (by omega)) h1_i0 zero_le zero_le
    rcases le_or_gt 0 t with ht | ht
    · exact (mul_le_mul_of_nonneg_left hmul zero_le).trans
        ((by simp [q, max_eq_left ht] : q = K ^ (-t)) ▸
          h.le_cifsPressureSum_add hK hbdp (m + 1) 1 ht)
    · simp only [show q = 1 by simp [q, max_eq_right ht.le],
        ENNReal.ofReal_one, one_mul] at hmul ⊢
      exact hmul.trans (cifsPressureSum_mul_le_add_of_neg h (m + 1) 1 ht)

private lemma subadditive_log_cifsPressureSum [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (ht : 0 ≤ t) (h1 : cifsPressureSum S V 1 t < ⊤) :
    Subadditive (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal) := fun m n ↦ by
  have hfin : ∀ k, cifsPressureSum S V k t ≠ ⊤ :=
    fun k ↦ (h.cifsPressureSum_lt_top_of_one_lt_top h1 k).ne
  have hpos : ∀ k, 0 < (cifsPressureSum S V k t).toReal :=
    fun k ↦ ENNReal.toReal_pos (h.cifsPressureSum_pos k t).ne' (hfin k)
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  exact Real.log_le_log (hpos (m + n)) (by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin m) (hfin n))
      (h.cifsPressureSum_add_le m n ht))

private lemma bddBelow_log_cifsPressureSum_div [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (h1 : cifsPressureSum S V 1 t < ⊤) :
    BddBelow (range fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)) := by
  obtain ⟨c, hc, hc_le⟩ := cifsPressureSum_single_ge_pow h t
  refine ⟨min 0 (Real.log c), ?_⟩; rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hcn : c ^ n ≤ (cifsPressureSum S V n t).toReal := by
      have htr := ENNReal.toReal_mono (h.cifsPressureSum_lt_top_of_one_lt_top h1 n).ne (hc_le n hn1)
      rwa [ENNReal.toReal_ofReal (pow_nonneg hc.le n)] at htr
    have hlog : (n : ℝ) * Real.log c ≤ Real.log (cifsPressureSum S V n t).toReal := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hc n) hcn
    exact (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by linarith))

private lemma tendsto_cifsPressure_of_one_lt_top [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (h1 : cifsPressureSum S V 1 t < ⊤) :
    ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)) atTop (𝓝 L) := by
  rcases le_or_gt 0 t with ht | ht
  · have hu := subadditive_log_cifsPressureSum h ht h1
    exact ⟨hu.lim, hu.tendsto_lim (bddBelow_log_cifsPressureSum_div h h1)⟩
  · obtain ⟨K, hK1, hbdp⟩ := h.bdp; have hK := zero_lt_one.trans_le hK1
    let C : ℝ := K ^ (-t); have hC1 : 1 ≤ C := Real.one_le_rpow hK1 (neg_nonneg.mpr ht.le)
    have hCpos : 0 < C := zero_lt_one.trans_le hC1
    let v : ℕ → ℝ := fun n ↦ Real.log C + Real.log (cifsPressureSum S V n t).toReal
    have hv : Subadditive v := fun m n ↦ by
      have hfin : ∀ k, cifsPressureSum S V k t ≠ ⊤ :=
        fun k ↦ (h.cifsPressureSum_lt_top_of_one_lt_top h1 k).ne
      have hpos : ∀ k, 0 < (cifsPressureSum S V k t).toReal :=
        fun k ↦ ENNReal.toReal_pos (h.cifsPressureSum_pos k t).ne' (hfin k)
      have hle : (cifsPressureSum S V (m + n) t).toReal ≤
          C * ((cifsPressureSum S V m t).toReal * (cifsPressureSum S V n t).toReal) := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
          (ENNReal.mul_ne_top (hfin m) (hfin n))) (cifsPressureSum_add_le_of_neg h hK hbdp m n ht)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le] at this
      have hlog := Real.log_le_log (hpos (m + n)) hle
      rw [Real.log_mul hCpos.ne' (mul_pos (hpos m) (hpos n)).ne',
        Real.log_mul (hpos m).ne' (hpos n).ne'] at hlog; dsimp only [v]; linarith
    have hbdd : BddBelow (range fun n : ℕ ↦ v n / (n : ℝ)) := by
      obtain ⟨M, hM⟩ := bddBelow_log_cifsPressureSum_div h h1; refine ⟨min 0 M, ?_⟩
      rintro _ ⟨n, rfl⟩; rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have := div_nonneg (Real.log_nonneg hC1) (Nat.cast_nonneg n)
        have hMn : M ≤ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) := hM ⟨n, rfl⟩
        dsimp only [v]; rw [add_div]; linarith [min_le_right (0 : ℝ) M]
    refine ⟨hv.lim, ?_⟩
    have h0 : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [v, add_div] using (hv.tendsto_lim hbdd).sub h0

/-- **Fekete Convergence for Topological Pressure**: for any CIFS on a nontrivial space and
any `t : ℝ`, the normalized level-$n$ pressure sequence converges in `EReal` to
`cifsPressure S V t`. -/
theorem IsConformalIFS.tendsto_cifsPressure [Nontrivial E] (h : IsConformalIFS S X V)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
      else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
      else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (cifsPressure S V t)) := by
  by_cases h1 : cifsPressureSum S V 1 t = ⊤
  · have htend : Tendsto (fun n : ℕ ↦
        if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
        else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (⊤ : EReal)) := tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [h.cifsPressureSum_eq_top_of_one_eq_top h1 n hn])
    simpa [cifsPressure_def, htend.liminf_eq] using htend
  · have h1lt : cifsPressureSum S V 1 t < ⊤ := lt_top_iff_ne_top.mpr h1
    obtain ⟨L, hL⟩ := tendsto_cifsPressure_of_one_lt_top h h1lt
    have htend : Tendsto (fun n : ℕ ↦
        if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
        else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (L : EReal)) := (continuous_coe_real_ereal.continuousAt.tendsto.comp hL).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n _
          simp [(h.cifsPressureSum_pos n t).ne',
            (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne])
    simpa [cifsPressure_def, htend.liminf_eq] using htend

private lemma cifsPressure_eq_top_of_one_eq_top [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (h1 : cifsPressureSum S V 1 t = ⊤) : cifsPressure S V t = ⊤ :=
  tendsto_nhds_unique (h.tendsto_cifsPressure t) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [h.cifsPressureSum_eq_top_of_one_eq_top h1 n hn]))

private lemma cifsPressure_eq_coe_of_one_lt_top [Nontrivial E] (h : IsConformalIFS S X V)
    {t L : ℝ} (h1 : cifsPressureSum S V 1 t < ⊤)
    (hL : Tendsto (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ))
      atTop (𝓝 L)) : cifsPressure S V t = (L : EReal) :=
  tendsto_nhds_unique (h.tendsto_cifsPressure t)
    ((continuous_coe_real_ereal.continuousAt.tendsto.comp hL).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n _
      simp [(h.cifsPressureSum_pos n t).ne', (h.cifsPressureSum_lt_top_of_one_lt_top h1 n).ne]))

/-- Subadditive upper bound
`cifsPressure S V t ≤ ((Real.log (cifsPressureSum S V n t).toReal / n : ℝ) : EReal)` for
`t ≥ 0` and `n ≥ 1` whenever `cifsPressureSum S V 1 t < ⊤`. -/
theorem IsConformalIFS.cifsPressure_le_div [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (ht : 0 ≤ t) (h1 : cifsPressureSum S V 1 t < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    cifsPressure S V t ≤
      ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal) := by
  have hu := subadditive_log_cifsPressureSum h ht h1
  have hbdd := bddBelow_log_cifsPressureSum_div h h1
  rw [cifsPressure_eq_coe_of_one_lt_top h h1 (hu.tendsto_lim hbdd), EReal.coe_le_coe_iff]
  exact hu.lim_le_div hbdd (Nat.ne_of_gt hn)

/-- Topological pressure `t ↦ cifsPressure S V t` is antitone on `ℝ`. -/
theorem IsConformalIFS.cifsPressure_antitone [Nontrivial E] (h : IsConformalIFS S X V)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) : cifsPressure S V t₂ ≤ cifsPressure S V t₁ := by
  refine le_of_tendsto_of_tendsto (h.tendsto_cifsPressure t₂) (h.tendsto_cifsPressure t₁) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hsum := h.cifsPressureSum_antitone_in_t n ht
  by_cases h1 : cifsPressureSum S V n t₁ = ⊤
  · simp [h1]
  · have h2 : cifsPressureSum S V n t₂ ≠ ⊤ := (hsum.trans_lt (lt_top_iff_ne_top.mpr h1)).ne
    simp only [h1, h2, (h.cifsPressureSum_pos n t₁).ne', (h.cifsPressureSum_pos n t₂).ne',
      ↓reduceIte, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (ENNReal.toReal_pos (h.cifsPressureSum_pos n t₂).ne' h2) (ENNReal.toReal_mono h1 hsum))
      (Nat.cast_nonneg n)

/-- Quantitative contraction gap for topological pressure: whenever
`‖fderiv ℝ (S i) x‖ ≤ ξ` on `V` and `t₁ ≤ t₂`,
`cifsPressure S V t₂ ≤ cifsPressure S V t₁ + ((t₂ - t₁) * Real.log ξ)`. -/
theorem IsConformalIFS.cifsPressure_le_add_mul_log [Nontrivial E] (h : IsConformalIFS S X V)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ_bound : ∀ i, ∀ y ∈ V, ‖fderiv ℝ (S i) y‖ ≤ ξ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cifsPressure S V t₂ ≤
      cifsPressure S V t₁ + (((t₂ - t₁) * Real.log ξ : ℝ) : EReal) := by
  by_cases h1 : cifsPressureSum S V 1 t₁ = ⊤
  · rw [cifsPressure_eq_top_of_one_eq_top h h1, EReal.top_add_coe]; exact le_top
  · have h1lt := lt_top_iff_ne_top.mpr h1
    have h2lt := (h.cifsPressureSum_antitone_in_t 1 ht).trans_lt h1lt
    have hsum_le : ∀ n : ℕ, cifsPressureSum S V n t₂ ≤
        ENNReal.ofReal ((ξ ^ (t₂ - t₁)) ^ n) * cifsPressureSum S V n t₁ := fun n ↦ by
      rw [cifsPressureSum_def, cifsPressureSum_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hξ.le _) n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdw := (h.derivSupNorm_le_pow hξ.le hξ_bound w.val).trans_eq (by rw [w.property])
      have hrpow : derivSupNorm S V w.val ^ (t₂ - t₁) ≤ (ξ ^ (t₂ - t₁)) ^ n :=
        (Real.rpow_le_rpow (derivSupNorm_nonneg S V w.val) hdw (sub_nonneg.mpr ht)).trans_eq (by
          rw [← Real.rpow_natCast ξ n, ← Real.rpow_mul hξ.le, mul_comm, Real.rpow_mul hξ.le,
            Real.rpow_natCast])
      calc derivSupNorm S V w.val ^ t₂
          = derivSupNorm S V w.val ^ (t₂ - t₁) * derivSupNorm S V w.val ^ t₁ := by
            rw [← Real.rpow_add (h.derivSupNorm_pos w.val), sub_add_cancel]
        _ ≤ (ξ ^ (t₂ - t₁)) ^ n * derivSupNorm S V w.val ^ t₁ :=
            mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (derivSupNorm_nonneg S V w.val) t₁)
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        (if cifsPressureSum S V n t₁ = ⊤ then (⊤ : EReal)
        else if cifsPressureSum S V n t₁ = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum S V n t₁).toReal / (n : ℝ) : ℝ) : EReal)) +
          (((t₂ - t₁) * Real.log ξ : ℝ) : EReal))
        atTop (𝓝 (cifsPressure S V t₁ + (((t₂ - t₁) * Real.log ξ : ℝ) : EReal))) :=
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot ((t₂ - t₁) * Real.log ξ)))
        (Or.inr (EReal.coe_ne_top ((t₂ - t₁) * Real.log ξ)))).tendsto.comp
        ((h.tendsto_cifsPressure t₁).prodMk_nhds
          (tendsto_const_nhds (x := (((t₂ - t₁) * Real.log ξ : ℝ) : EReal))))
    refine le_of_tendsto_of_tendsto (h.tendsto_cifsPressure t₂) hlim_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 := (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
    have hn2 := (h.cifsPressureSum_lt_top_of_one_lt_top h2lt n).ne
    have hn1_0 := (h.cifsPressureSum_pos n t₁).ne'
    have hn2_0 := (h.cifsPressureSum_pos n t₂).ne'
    simp only [hn1, hn2, hn1_0, hn2_0, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have htr : (cifsPressureSum S V n t₂).toReal ≤
        (ξ ^ (t₂ - t₁)) ^ n * (cifsPressureSum S V n t₁).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn1) (hsum_le n)
      rwa [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (Real.rpow_nonneg hξ.le _) n)] at this
    have hlog := Real.log_le_log (ENNReal.toReal_pos hn2_0 hn2) htr
    rw [Real.log_mul (pow_pos (Real.rpow_pos_of_pos hξ _) n).ne'
      (ENNReal.toReal_pos hn1_0 hn1).ne', Real.log_pow, Real.log_rpow hξ] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    have heq : (Real.log (cifsPressureSum S V n t₁).toReal / (n : ℝ) +
        (t₂ - t₁) * Real.log ξ) * (n : ℝ) =
        (n : ℝ) * ((t₂ - t₁) * Real.log ξ) +
          Real.log (cifsPressureSum S V n t₁).toReal := by
      field_simp [hn_pos.ne']; ring
    linarith

/-- Strict antitonicity of topological pressure whenever `cifsPressure S V t₁ < ⊤`. -/
theorem IsConformalIFS.cifsPressure_strictAnti_of_lt_top [Nontrivial E] (h : IsConformalIFS S X V)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (h1 : cifsPressure S V t₁ < ⊤) :
    cifsPressure S V t₂ < cifsPressure S V t₁ := by
  obtain ⟨ξ, hξI, hξ⟩ := h.contraction_lt_one
  have hle := h.cifsPressure_le_add_mul_log hξI.1 (fun i y hy ↦ (hξ i y hy).le) ht.le
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ht) (Real.log_neg hξI.1 hξI.2)
  have hbot : cifsPressure S V t₁ ≠ ⊥ := by
    intro hbot
    have h1_lt : cifsPressureSum S V 1 t₁ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop; rw [cifsPressure_eq_top_of_one_eq_top h htop] at hbot; exact top_ne_bot hbot
    obtain ⟨L, hL⟩ := tendsto_cifsPressure_of_one_lt_top h h1_lt
    rw [cifsPressure_eq_coe_of_one_lt_top h h1_lt hL] at hbot; exact EReal.coe_ne_bot L hbot
  lift cifsPressure S V t₁ to ℝ using ⟨h1.ne, hbot⟩ with p hp
  calc cifsPressure S V t₂ ≤ (p : EReal) + (((t₂ - t₁) * Real.log ξ : ℝ) : EReal) := hle
    _ = ((p + (t₂ - t₁) * Real.log ξ : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ < (p : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Characterization of finite topological pressure: `cifsPressure S V t < ⊤` if and only if the
level-`1` pressure sum `cifsPressureSum S V 1 t` is finite. -/
theorem IsConformalIFS.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top [Nontrivial E]
    (h : IsConformalIFS S X V) (t : ℝ) :
    cifsPressure S V t < ⊤ ↔ cifsPressureSum S V 1 t < ⊤ := by
  constructor
  · intro hlt; by_contra hnot; rw [not_lt, top_le_iff] at hnot
    exact hlt.ne (cifsPressure_eq_top_of_one_eq_top h hnot)
  · intro h1lt; obtain ⟨L, hL⟩ := tendsto_cifsPressure_of_one_lt_top h h1lt
    rw [cifsPressure_eq_coe_of_one_lt_top h h1lt hL]; exact EReal.coe_lt_top L

private lemma exists_r_lt_one_cifsPressureSum_le [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (hlt : cifsPressure S V t < 0) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N,
      cifsPressureSum S V n t ≤ ENNReal.ofReal (r ^ n) := by
  have h1lt := (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mp
    (hlt.trans (EReal.coe_lt_top 0))
  obtain ⟨L, hL⟩ := tendsto_cifsPressure_of_one_lt_top h h1lt
  have hL0 : L < 0 := by
    rw [cifsPressure_eq_coe_of_one_lt_top h h1lt hL] at hlt; exact EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨N, hN⟩ := ((hL.eventually (gt_mem_nhds (by linarith : L < L / 2))).and
    (eventually_ge_atTop 1)).exists_forall_of_atTop
  let r : ℝ := Real.exp (L / 2)
  refine ⟨r, ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    N + 1, fun n hn ↦ ?_⟩
  have hlog := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).mp (hN n (by omega)).1.le
  have hpos_tr := ENNReal.toReal_pos (h.cifsPressureSum_pos n t).ne'
    (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
  have hexp : (cifsPressureSum S V n t).toReal ≤ r ^ n := by
    calc (cifsPressureSum S V n t).toReal
        = Real.exp (Real.log (cifsPressureSum S V n t).toReal) := (Real.exp_log hpos_tr).symm
      _ ≤ Real.exp ((n : ℝ) * (L / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = r ^ n := by dsimp [r]; rw [← Real.exp_natCast_mul]
  exact (ENNReal.ofReal_toReal (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal hexp)

/-- Whenever `cifsPressure S V t < 0`, the level sums decay geometrically and
`∑' n : ℕ, cifsPressureSum S V n t < ⊤`. -/
theorem IsConformalIFS.tsum_cifsPressureSum_lt_top_of_pressure_lt_zero [Nontrivial E]
    (h : IsConformalIFS S X V) {t : ℝ} (hlt : cifsPressure S V t < 0) :
    ∑' n : ℕ, cifsPressureSum S V n t < ⊤ := by
  have h1lt := (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mp
    (hlt.trans (EReal.coe_lt_top 0))
  obtain ⟨r, ⟨hr0, hr1⟩, N, hN⟩ := exists_r_lt_one_cifsPressureSum_le h hlt
  have htail : ∑' n : ℕ, cifsPressureSum S V (n + N) t < ⊤ := by
    refine (tsum_le_tsum fun n ↦ hN (n + N) (Nat.le_add_left N n)).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr0 _)
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective N))]
    exact ENNReal.ofReal_lt_top
  rw [← (CompleteLattice.summable
    (f := fun n ↦ cifsPressureSum S V (n + N) t)).sum_add_tsum_nat_add']
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr fun i _ ↦ h.cifsPressureSum_lt_top_of_one_lt_top h1lt i, htail⟩

/-- Exact word-summability equivalence: `cifsPressure S V t < 0` if and only if
`∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ t) < ⊤`. -/
theorem IsConformalIFS.cifsPressure_lt_zero_iff_summable_word [Nontrivial E]
    (h : IsConformalIFS S X V) (t : ℝ) :
    cifsPressure S V t < 0 ↔
      ∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ t) < ⊤ := by
  have heq : ∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ t) =
      ∑' n : ℕ, cifsPressureSum S V n t := by
    rw [← (wordSigmaEquiv ι).symm.tsum_eq
      (fun w : Word ι ↦ ENNReal.ofReal (derivSupNorm S V w ^ t)), tsum_sigma']; rfl
  rw [heq]; refine ⟨h.tsum_cifsPressureSum_lt_top_of_pressure_lt_zero, fun hsum ↦ ?_⟩
  by_contra hge; push Not at hge
  have h1lt : cifsPressureSum S V 1 t < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun n : ℕ ↦ cifsPressureSum S V n t) 1) hsum
  rcases le_or_gt t 0 with ht | ht
  · obtain ⟨i₀⟩ := h.nonempty_index
    have hge1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ cifsPressureSum S V n t := fun n ↦ by
      let w₀ : {w : Word ι // w.length = n} := ⟨List.replicate n i₀, List.length_replicate⟩
      exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (h.derivSupNorm_pos w₀.val)
          (derivSupNorm_le_one h w₀.val) ht)).trans
        (le_tsum (fun w : {w : Word ι // w.length = n} ↦
          ENNReal.ofReal (derivSupNorm S V w.val ^ t)) w₀)
    exact hsum.ne (eq_top_iff.mpr ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      one_ne_zero).symm.trans_le (tsum_le_tsum hge1)))
  · have hge1 :
        ∀ n : ℕ, 1 ≤ n → (1 : ℝ≥0∞) ≤ cifsPressureSum S V n t := fun n hn ↦ by
      have h0le := hge.trans (h.cifsPressure_le_div ht.le h1lt hn)
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0le
      have hlog0 : 0 ≤ Real.log (cifsPressureSum S V n t).toReal :=
        (div_nonneg_iff.mp h0le).elim (fun ⟨a, _⟩ ↦ a) fun ⟨_, b⟩ ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
      have htr1 : 1 ≤ (cifsPressureSum S V n t).toReal := by
        simpa [Real.exp_log (ENNReal.toReal_pos (h.cifsPressureSum_pos n t).ne'
          (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne)] using Real.exp_le_exp.mpr hlog0
      exact (ENNReal.ofReal_one.symm ▸ ENNReal.ofReal_le_ofReal htr1).trans_eq
        (ENNReal.ofReal_toReal (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne)
    have htail : ∑' n : ℕ, cifsPressureSum S V (n + 1) t = ⊤ := eq_top_iff.mpr
      ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.trans_le
        (tsum_le_tsum (fun n ↦ hge1 (n + 1) (by omega))))
    exact hsum.ne (by
      rw [← (CompleteLattice.summable
        (f := fun n ↦ cifsPressureSum S V (n + 1) t)).sum_add_tsum_nat_add', htail, add_top])

end PressureCIFS

/-! ### Section 3: Similarity CIFS Specialization -/

section SimilarityCIFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma derivSupNorm_eq_wordProd_of_similarity [Nontrivial E] (h : IsConformalIFS S X V)
    {c : ι → ℝ} (hsim : ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ = c i)
    (w : Word ι) :
    derivSupNorm S V w = wordProd c w := by
  have h_pt : ∀ x ∈ V, ‖fderiv ℝ (wordMap S w) x‖ = wordProd c w := by
    induction w with
    | nil => intro x _; simp [wordMap_nil, wordProd_nil]
    | cons i u ih =>
      intro x hx; change ‖fderiv ℝ (wordMap S ([i] ++ u)) x‖ = wordProd c (i :: u)
      rw [h.norm_fderiv_wordMap_append [i] u hx, wordMap_singleton,
        hsim i _ (h.wordMap_mapsTo_V u hx), ih x hx, wordProd_cons]
  have _ : Nonempty V := h.nonempty_V.to_subtype; rw [derivSupNorm_def]
  simp_rw [show ∀ x : V, ‖fderiv ℝ (wordMap S w) x.val‖ = wordProd c w from
    fun x ↦ h_pt x.val x.property]
  exact ciSup_const

private lemma cifsPressureSum_eq_pow_of_similarity [Nontrivial E] (h : IsConformalIFS S X V)
    {c : ι → ℝ} (hsim : ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ = c i)
    (n : ℕ) (t : ℝ) :
    cifsPressureSum S V n t = (∑' i : ι, ENNReal.ofReal (c i ^ t)) ^ n := by
  have hc_nn : ∀ i : ι, 0 ≤ c i := fun i ↦ by
    obtain ⟨x, hx⟩ := h.nonempty_V; rw [← hsim i x hx]; exact norm_nonneg _
  induction n with
  | zero => rw [cifsPressureSum_zero S h.nonempty_V, pow_zero]
  | succ n ih =>
    rw [cifsPressureSum_def, ← (wordLengthSuccEquiv ι n).symm.tsum_eq
      (fun w : {w : Word ι // w.length = n + 1} ↦ ENNReal.ofReal (derivSupNorm S V w.val ^ t))]
    have heq : (fun p : ι × {u : Word ι // u.length = n} ↦
          ENNReal.ofReal (derivSupNorm S V ((wordLengthSuccEquiv ι n).symm p).val ^ t)) =
        fun p : ι × {u : Word ι // u.length = n} ↦
          ENNReal.ofReal (c p.1 ^ t) * ENNReal.ofReal (derivSupNorm S V p.2.val ^ t) := by
      ext ⟨i, u⟩; dsimp [wordLengthSuccEquiv]
      rw [derivSupNorm_eq_wordProd_of_similarity h hsim (i :: u.val),
        derivSupNorm_eq_wordProd_of_similarity h hsim u.val, wordProd_cons,
        Real.mul_rpow (hc_nn i) (wordProd_nonneg hc_nn u.val),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hc_nn i) t)]
    rw [heq, ← ennreal_tsum_mul_tsum (fun i ↦ ENNReal.ofReal (c i ^ t))
      (fun u : {u : Word ι // u.length = n} ↦ ENNReal.ofReal (derivSupNorm S V u.val ^ t)),
      ← cifsPressureSum_def, ih, pow_succ']

/-- Exact topological pressure formula for a similarity CIFS (`‖fderiv ℝ (S i) x‖ = c i`
constant on `V`), guarded in `ℝ≥0∞` so divergent series evaluate to `⊤`. -/
theorem IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity [Nontrivial E]
    (h : IsConformalIFS S X V) {c : ι → ℝ}
    (hsim : ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ = c i) (t : ℝ) :
    cifsPressure S V t =
      if ∑' i : ι, ENNReal.ofReal (c i ^ t) = ⊤ then ⊤
      else ((Real.log (∑' i : ι, ENNReal.ofReal (c i ^ t)).toReal : ℝ) : EReal) := by
  let Z : ℝ≥0∞ := ∑' i : ι, ENNReal.ofReal (c i ^ t)
  have h1 : cifsPressureSum S V 1 t = Z := by
    simpa [Z] using cifsPressureSum_eq_pow_of_similarity h hsim 1 t
  by_cases htop : Z = ⊤
  · rw [show (∑' i : ι, ENNReal.ofReal (c i ^ t)) = ⊤ from htop]
    simp [cifsPressure_eq_top_of_one_eq_top h (h1.trans htop)]
  · have hZ_ne : ∑' i : ι, ENNReal.ofReal (c i ^ t) ≠ ⊤ := htop
    simp only [hZ_ne, ↓reduceIte]
    refine tendsto_nhds_unique (h.tendsto_cifsPressure t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_sum := cifsPressureSum_eq_pow_of_similarity h hsim n t
    have hnet : cifsPressureSum S V n t ≠ ⊤ := by rw [hn_sum]; exact ENNReal.pow_ne_top htop
    simp only [hnet, (h.cifsPressureSum_pos n t).ne', ↓reduceIte]
    rw [hn_sum, ENNReal.toReal_pow, Real.log_pow]
    congr 1; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-- Summable real-series form of `IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity`. -/
theorem IsConformalIFS.cifsPressure_eq_log_tsum_of_similarity_summable [Nontrivial E]
    (h : IsConformalIFS S X V) {c : ι → ℝ}
    (hsim : ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ = c i) {t : ℝ}
    (hs : Summable fun i : ι ↦ c i ^ t) :
    cifsPressure S V t = ((Real.log (∑' i : ι, c i ^ t) : ℝ) : EReal) := by
  have hc_nn : ∀ i : ι, 0 ≤ c i := fun i ↦ by
    obtain ⟨x, hx⟩ := h.nonempty_V; rw [← hsim i x hx]; exact norm_nonneg _
  have hof : ∑' i : ι, ENNReal.ofReal (c i ^ t) = ENNReal.ofReal (∑' i : ι, c i ^ t) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (hc_nn i) t) hs).symm
  rw [h.cifsPressure_eq_log_tsum_of_similarity hsim t, hof]
  split_ifs with h_eq
  · exact absurd h_eq ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ Real.rpow_nonneg (hc_nn i) t)]

end SimilarityCIFS

/-! ### Section 4: Non-Vacuity Witnesses -/

section NonVacuity

private lemma fderiv_cantor_norm (b : Bool) (x : ℝ) :
    ‖fderiv ℝ (fun y : ℝ ↦ if b then y / 3 + 2 / 3 else y / 3) x‖ = (3⁻¹ : ℝ) := by
  let S : Bool → ℝ → ℝ := fun b x ↦ if b then x / 3 + 2 / 3 else x / 3
  let c : Bool → ℝ := fun b ↦ if b then 2 / 3 else 0
  have hSc : ∀ y, S b y = y / 3 + c b := fun y ↦ by cases b <;> simp [S, c]
  have hSf : HasFDerivAt (S b) ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
    (((hasFDerivAt_id x).const_smul (3⁻¹ : ℝ)).add_const (c b)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hSc]; simp [div_eq_inv_mul])
  change ‖fderiv ℝ (S b) x‖ = 3⁻¹
  rw [hSf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (by norm_num)]

/-- Exact topological pressure of the middle-thirds Cantor CIFS:
`cifsPressure S V t = ((Real.log 2 - t * Real.log 3 : ℝ) : EReal)`. -/
theorem cifsPressure_cantor (t : ℝ) :
    cifsPressure (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) t = ((Real.log 2 - t * Real.log 3 : ℝ) : EReal) := by
  rw [isConformalIFS_cantor.cifsPressure_eq_log_tsum_of_similarity_summable
    (c := fun _ : Bool ↦ (3⁻¹ : ℝ)) (fun b x _ ↦ fderiv_cantor_norm b x)
    Summable.of_finite]
  congr 1; rw [tsum_fintype, Fintype.sum_bool, ← two_mul, Real.log_mul (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3⁻¹) t).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 3⁻¹), Real.log_inv]; ring

/-- Positive non-vacuity witness for `cifsPressure < 0`: on the middle-thirds Cantor CIFS at
`t = 1`, `cifsPressure S V 1 < 0`. -/
theorem cifsPressure_cantor_one_lt_zero :
    cifsPressure (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) 1 < 0 := by
  rw [cifsPressure_cantor 1, ← EReal.coe_zero, EReal.coe_lt_coe_iff, one_mul, sub_lt_zero]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Negative non-vacuity witness for `cifsPressure ≤ 0`: on the middle-thirds Cantor CIFS at
`t = 0`, `¬ cifsPressure S V 0 ≤ 0`. -/
theorem not_cifsPressure_cantor_zero_le_zero :
    ¬ cifsPressure (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Ioo (-1 / 2 : ℝ) (3 / 2)) 0 ≤ 0 := by
  rw [cifsPressure_cantor 0, zero_mul, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, not_le]
  exact Real.log_pos (by norm_num)

/-- Infinite-alphabet witness: whenever `ι` is infinite and `t ≤ 0`, `cifsPressure S V t = ⊤`
(in particular `cifsPressure S V 0 = ⊤`). -/
theorem IsConformalIFS.cifsPressure_eq_top_zero_of_infinite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ι : Type*} [Infinite ι]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) {t : ℝ} (ht : t ≤ 0) :
    cifsPressure S V t = ⊤ := by
  have h1 : cifsPressureSum S V 1 t = ⊤ := by
    rw [cifsPressureSum_one, eq_top_iff]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ι) one_ne_zero).symm.trans_le
      (tsum_le_tsum fun i : ι ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (h.derivSupNorm_pos [i])
          (derivSupNorm_le_one h [i]) ht))
  exact cifsPressure_eq_top_of_one_eq_top h h1

end NonVacuity

end Dynamics
