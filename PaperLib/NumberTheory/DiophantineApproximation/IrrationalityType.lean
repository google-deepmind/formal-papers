module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Transcendental.LinearFormCriterion

/-!
# Irrationality Type and Dirichlet Denominator Windows

This module defines the irrationality type set `Real.irrationalityTypeSet` and the predicate
`Real.IsIrrationalOfType` measuring the supremum of exponents $\delta \in \mathbb{R}$ satisfying
$\liminf_{q \to \infty} q^\delta \|q\alpha\|_{\mathbb{Z}} = 0$, bridges irrationality type
exactly to Layer 2 `TauCeti.irrationalityExponent` and Layer 3 `Real.HasIrrationalityExponentBound`,
and proves Dirichlet denominator-window rational approximations for irrationals of finite type
(in particular type $1$).

## Main declarations

- `Real.irrationalityTypeSet`, `Real.irrationalityTypeSet_def`, `Real.mem_irrationalityTypeSet`,
  `Real.mem_irrationalityTypeSet_iff`, `Real.irrationalityTypeSet_anti`,
  `Real.irrationalityTypeSet_nonempty`: the set of exponents $\delta \in \mathbb{R}$ with
  $\liminf_{q \to \infty} q^\delta \|q\alpha\|_{\mathbb{Z}} = 0$, its $\varepsilon$-$N$
  characterization, downward closure, and nonemptiness.
- `Real.IsIrrationalOfType`, `Real.isIrrationalOfType_def`, `Real.isIrrationalOfType_iff`,
  `Real.IsIrrationalOfType.irrational`, `Real.IsIrrationalOfType.one_le`,
  `Real.IsIrrationalOfType.unique`: the predicate that $\alpha$ is irrational of type $t \ge 1$
  and its basic API.
- `Real.liouvilleWith_add_one_of_mem_irrationalityTypeSet`,
  `Real.mem_irrationalityTypeSet_of_liouvilleWith`,
  `Real.isIrrationalOfType_iff_irrationalityExponent_eq`,
  `Real.IsIrrationalOfType.hasIrrationalityExponentBound`,
  `Real.IsIrrationalOfType.not_liouville`,
  `Real.isIrrationalOfType_one_iff_hasIrrationalityExponentBound`,
  `Real.isIrrationalOfType_one_of_isAlgebraic`, `Real.ae_isIrrationalOfType_one`: exact bridges
  to `LiouvilleWith`, `TauCeti.irrationalityExponent`, `Real.HasIrrationalityExponentBound`,
  Roth's theorem for algebraic irrationals, and full Lebesgue measure of type $1$ irrationals.
- `Real.isIrrationalOfType_sqrt_two`, `Real.not_isIrrationalOfType_ratCast`,
  `Real.not_isIrrationalOfType_of_lt_one`, `Real.not_isIrrationalOfType_liouvilleNumber`:
  non-vacuity and non-tautology witnesses.
- `Real.exists_coprime_rat_approx_of_isIrrationalOfType`,
  `Real.exists_coprime_rat_approx_of_isIrrationalOfType_one`,
  `Real.exists_coprime_rat_approx_sq_of_isIrrationalOfType_one`: Dirichlet denominator-window
  theorems producing coprime approximations $a/q$ with $Q^{1/t - \varepsilon} \le q \le Q$
  (and $Q^{1 - \varepsilon} \le q \le Q$ for type $1$) and $|\alpha - a/q| \le 1/(q Q) \le 1/q^2$.
-/

public section

open Filter
open scoped ENNReal

namespace Real

/-! ### Irrationality type set and predicate -/

/-- The set of real exponents $\delta \in \mathbb{R}$ for which
$\liminf_{q \to \infty} q^\delta \|q\alpha\|_{\mathbb{Z}} = 0$, evaluated in
$\mathbb{R}_{\ge 0}^\infty$ via `ENNReal.ofReal` so the limit inferior is always well-defined. -/
noncomputable def irrationalityTypeSet (α : ℝ) : Set ℝ :=
  {δ : ℝ | Filter.liminf (fun q : ℕ ↦ ENNReal.ofReal ((q : ℝ) ^ δ * distInt ((q : ℝ) * α)))
    Filter.atTop = 0}

/-- Definitional equality for `Real.irrationalityTypeSet`. -/
theorem irrationalityTypeSet_def (α : ℝ) :
    irrationalityTypeSet α =
      {δ : ℝ | Filter.liminf (fun q : ℕ ↦ ENNReal.ofReal ((q : ℝ) ^ δ * distInt ((q : ℝ) * α)))
        Filter.atTop = 0} := by
  rfl

/-- Membership characterization of `Real.irrationalityTypeSet`. -/
@[simp, grind =]
theorem mem_irrationalityTypeSet (α δ : ℝ) :
    δ ∈ irrationalityTypeSet α ↔
      Filter.liminf (fun q : ℕ ↦ ENNReal.ofReal ((q : ℝ) ^ δ * distInt ((q : ℝ) * α)))
        Filter.atTop = 0 := by
  rfl

/-- Explicit $\varepsilon$-$N$ characterization of `Real.irrationalityTypeSet`: an exponent
$\delta \in \mathbb{R}$ belongs to `Real.irrationalityTypeSet α` if and only if for every
$\varepsilon > 0$ and $N \in \mathbb{N}$ there exists $q \ge \max(N, 1)$ with
$q^\delta \|q\alpha\|_{\mathbb{Z}} < \varepsilon$. -/
theorem mem_irrationalityTypeSet_iff (α δ : ℝ) :
    δ ∈ irrationalityTypeSet α ↔
      ∀ ε > 0, ∀ N : ℕ, ∃ q ≥ N, 1 ≤ q ∧ (q : ℝ) ^ δ * distInt ((q : ℝ) * α) < ε := by
  rw [mem_irrationalityTypeSet, ← nonpos_iff_eq_zero, Filter.liminf_le_iff]
  constructor
  · intro h ε hε N
    have hfreq : ∃ᶠ q : ℕ in atTop,
        ENNReal.ofReal ((q : ℝ) ^ δ * distInt ((q : ℝ) * α)) < ENNReal.ofReal ε :=
      h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨q, hq, hlt⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
    exact ⟨q, le_trans (le_max_left N 1) hq, le_trans (le_max_right N 1) hq,
      (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt⟩
  · intro h b hb
    rw [Filter.frequently_atTop]
    intro N
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact ⟨N, le_rfl, ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
      obtain ⟨q, hqN, _, hlt⟩ := h b.toReal hpos N
      refine ⟨q, hqN, ?_⟩
      simpa [ENNReal.ofReal_toReal hb_top] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt

/-- Downward closure of `Real.irrationalityTypeSet`: if $\delta_2$ belongs to
`Real.irrationalityTypeSet α` and $\delta_1 \le \delta_2$, then $\delta_1$ also belongs to
`Real.irrationalityTypeSet α`. -/
theorem irrationalityTypeSet_anti {α δ₁ δ₂ : ℝ} (h : δ₂ ∈ irrationalityTypeSet α)
    (hle : δ₁ ≤ δ₂) : δ₁ ∈ irrationalityTypeSet α := by
  rw [mem_irrationalityTypeSet_iff] at h ⊢
  intro ε hε N
  obtain ⟨q, hqN, hq1, hlt⟩ := h ε hε N
  refine ⟨q, hqN, hq1, lt_of_le_of_lt ?_ hlt⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) hle) (distInt_nonneg _)

/-- A real number $\alpha \in \mathbb{R}$ is irrational of type $t \ge 1$ if $\alpha$ is irrational,
$1 \le t$, the set `Real.irrationalityTypeSet α` is bounded above, and its supremum equals $t$. -/
def IsIrrationalOfType (α t : ℝ) : Prop :=
  Irrational α ∧ 1 ≤ t ∧ BddAbove (irrationalityTypeSet α) ∧ sSup (irrationalityTypeSet α) = t

/-- Definitional equality for `Real.IsIrrationalOfType`. -/
theorem isIrrationalOfType_def (α t : ℝ) :
    IsIrrationalOfType α t =
      (Irrational α ∧ 1 ≤ t ∧ BddAbove (irrationalityTypeSet α) ∧
        sSup (irrationalityTypeSet α) = t) := by
  rfl

/-- Unfolding equivalence for `Real.IsIrrationalOfType`. -/
@[simp, grind =]
theorem isIrrationalOfType_iff (α t : ℝ) :
    IsIrrationalOfType α t ↔
      Irrational α ∧ 1 ≤ t ∧ BddAbove (irrationalityTypeSet α) ∧
        sSup (irrationalityTypeSet α) = t := by
  rfl

/-- Any real number satisfying `Real.IsIrrationalOfType α t` is irrational. -/
theorem IsIrrationalOfType.irrational {α t : ℝ} (h : IsIrrationalOfType α t) : Irrational α :=
  h.1

/-- Any real type $t$ satisfying `Real.IsIrrationalOfType α t` satisfies $1 \le t$. -/
theorem IsIrrationalOfType.one_le {α t : ℝ} (h : IsIrrationalOfType α t) : 1 ≤ t :=
  h.2.1

/-- The irrationality type of a real number, when it exists, is unique. -/
theorem IsIrrationalOfType.unique {α t₁ t₂ : ℝ} (h₁ : IsIrrationalOfType α t₁)
    (h₂ : IsIrrationalOfType α t₂) : t₁ = t₂ :=
  h₁.2.2.2.symm.trans h₂.2.2.2

/-! ### Bridges to `LiouvilleWith`, `TauCeti.irrationalityExponent`, and Roth's theorem -/

/-- For an irrational real number $\alpha$, every $\delta \in \mathrm{irrationalityTypeSet}(\alpha)$
yields `LiouvilleWith (δ + 1) α`. -/
theorem liouvilleWith_add_one_of_mem_irrationalityTypeSet {α δ : ℝ} (hα : Irrational α)
    (hδ : δ ∈ irrationalityTypeSet α) : LiouvilleWith (δ + 1) α := by
  rw [mem_irrationalityTypeSet_iff] at hδ
  refine ⟨1, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  obtain ⟨q, hqN, hq1, hlt⟩ := hδ 1 zero_lt_one N
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  refine ⟨q, hqN, round ((q : ℝ) * α), ?_, ?_⟩
  · exact_mod_cast hα.ne_rat ((round ((q : ℝ) * α) : ℚ) / (q : ℚ))
  · have habs : |α - (round ((q : ℝ) * α) : ℝ) / (q : ℝ)| = distInt ((q : ℝ) * α) / (q : ℝ) := by
      rw [distInt_def, eq_div_iff hq_pos.ne']
      calc |α - (round ((q : ℝ) * α) : ℝ) / (q : ℝ)| * (q : ℝ)
          = |α - (round ((q : ℝ) * α) : ℝ) / (q : ℝ)| * |(q : ℝ)| := by rw [abs_of_pos hq_pos]
        _ = |(α - (round ((q : ℝ) * α) : ℝ) / (q : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
        _ = |(q : ℝ) * α - round ((q : ℝ) * α)| := by congr 1; field_simp [hq_pos.ne']
    rw [habs, Real.rpow_add_one hq_pos.ne', div_lt_div_iff₀ hq_pos (by positivity)]
    have hmul : distInt ((q : ℝ) * α) * (q : ℝ) ^ δ < 1 := by simpa [mul_comm] using hlt
    nlinarith

/-- If $\alpha$ satisfies `LiouvilleWith p α` and $\delta + 1 < p$, then
$\delta \in \mathrm{irrationalityTypeSet}(\alpha)$. -/
theorem mem_irrationalityTypeSet_of_liouvilleWith {α δ p : ℝ} (hp : LiouvilleWith p α)
    (hlt : δ + 1 < p) : δ ∈ irrationalityTypeSet α := by
  rw [mem_irrationalityTypeSet_iff]
  obtain ⟨C, hC_pos, hC⟩ := hp.exists_pos
  intro ε hε N
  have hdiff : 0 < p - (δ + 1) := sub_pos.mpr hlt
  have hlarge : ∀ᶠ q : ℕ in atTop, C / ε < (q : ℝ) ^ (p - (δ + 1)) :=
    ((tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (C / ε))
  obtain ⟨q, ⟨hqN, hqC⟩, hq1, m, _, happrox⟩ :=
    (((eventually_ge_atTop N).and hlarge).and_frequently hC).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  refine ⟨q, hqN, hq1, ?_⟩
  have hdist : distInt ((q : ℝ) * α) ≤ (q : ℝ) * |α - (m : ℝ) / (q : ℝ)| := by
    calc distInt ((q : ℝ) * α)
        ≤ |(q : ℝ) * α - (m : ℝ)| := distInt_le_abs_sub_int _ m
      _ = |(q : ℝ) * (α - (m : ℝ) / (q : ℝ))| := by
        congr 1; field_simp [hq_pos.ne']
      _ = (q : ℝ) * |α - (m : ℝ) / (q : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  have hpow : (q : ℝ) ^ δ * (q : ℝ) / (q : ℝ) ^ p = ((q : ℝ) ^ (p - (δ + 1)))⁻¹ := by
    rw [← Real.rpow_add_one hq_pos.ne', ← Real.rpow_sub hq_pos, ← Real.rpow_neg hq_pos.le,
      neg_sub]
  have hCε : C * ((q : ℝ) ^ (p - (δ + 1)))⁻¹ < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hq_pos _)]
    exact (div_lt_iff₀ hε).mp hqC |>.trans_eq (mul_comm _ _)
  calc (q : ℝ) ^ δ * distInt ((q : ℝ) * α)
      ≤ (q : ℝ) ^ δ * ((q : ℝ) * |α - (m : ℝ) / (q : ℝ)|) :=
        mul_le_mul_of_nonneg_left hdist (Real.rpow_nonneg hq_pos.le _)
    _ < (q : ℝ) ^ δ * ((q : ℝ) * (C / (q : ℝ) ^ p)) := by
        gcongr
    _ = C * ((q : ℝ) ^ δ * (q : ℝ) / (q : ℝ) ^ p) := by ring
    _ = C * ((q : ℝ) ^ (p - (δ + 1)))⁻¹ := by rw [hpow]
    _ < ε := hCε

/-- For every real number $\alpha$, `Real.irrationalityTypeSet α` is nonempty (containing all
$\delta < 0$). -/
theorem irrationalityTypeSet_nonempty (α : ℝ) : (irrationalityTypeSet α).Nonempty :=
  ⟨-1, mem_irrationalityTypeSet_of_liouvilleWith (liouvilleWith_one α) (by norm_num)⟩

/-- Exact equivalence between `Real.IsIrrationalOfType α t` and the Layer 2 irrationality exponent
identity `TauCeti.irrationalityExponent α = ENNReal.ofReal (t + 1)` for irrational $\alpha$ and
$t \ge 1$. -/
theorem isIrrationalOfType_iff_irrationalityExponent_eq (α t : ℝ) :
    IsIrrationalOfType α t ↔
      Irrational α ∧ 1 ≤ t ∧ TauCeti.irrationalityExponent α = ENNReal.ofReal (t + 1) := by
  rw [isIrrationalOfType_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun ht ↦ ?_
  have ht1_pos : 0 < t + 1 := by linarith
  have hne : (irrationalityTypeSet α).Nonempty := irrationalityTypeSet_nonempty α
  constructor
  · rintro ⟨hbdd, hsSup⟩
    refine le_antisymm ?_ ?_
    · rw [TauCeti.irrationalityExponent_le_iff]
      intro p hp
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hgt
      have hmem : (t + (p - 1)) / 2 ∈ irrationalityTypeSet α :=
        mem_irrationalityTypeSet_of_liouvilleWith hp (by linarith)
      have hle : (t + (p - 1)) / 2 ≤ t := (le_csSup hbdd hmem).trans_eq hsSup
      linarith
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hc_top : c ≠ ⊤ := ne_top_of_lt hc
      have hc_lt : c.toReal < t + 1 := (ENNReal.lt_ofReal_iff_toReal_lt hc_top).mp hc
      have hlt_sSup : c.toReal - 1 < sSup (irrationalityTypeSet α) := by linarith
      obtain ⟨δ, hδ, hcδ⟩ := (lt_csSup_iff hbdd hne).mp hlt_sSup
      have hL : LiouvilleWith (δ + 1) α :=
        liouvilleWith_add_one_of_mem_irrationalityTypeSet hα hδ
      have hδ1_pos : 0 < δ + 1 := by linarith [ENNReal.toReal_nonneg (a := c)]
      have hc_lt_δ : c < ENNReal.ofReal (δ + 1) := by
        rw [← ENNReal.ofReal_toReal hc_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ1_pos).mpr (by linarith)
      exact hc_lt_δ.trans_le (TauCeti.le_irrationalityExponent_of_liouvilleWith hL)
  · intro hexp
    have hupper : t ∈ upperBounds (irrationalityTypeSet α) := by
      intro δ hδ
      have hle : ENNReal.ofReal (δ + 1) ≤ ENNReal.ofReal (t + 1) := by
        rw [← hexp]
        exact TauCeti.le_irrationalityExponent_of_liouvilleWith
          (liouvilleWith_add_one_of_mem_irrationalityTypeSet hα hδ)
      linarith [(ENNReal.ofReal_le_ofReal_iff ht1_pos.le).mp hle]
    have hbdd : BddAbove (irrationalityTypeSet α) := ⟨t, hupper⟩
    refine ⟨hbdd, le_antisymm (csSup_le hne hupper) ?_⟩
    by_contra! hlt
    let δ : ℝ := (sSup (irrationalityTypeSet α) + t) / 2
    let p : ℝ := (δ + 1 + (t + 1)) / 2
    have hp_lt : ENNReal.ofReal p < TauCeti.irrationalityExponent α := by
      rw [hexp]
      exact (ENNReal.ofReal_lt_ofReal_iff ht1_pos).mpr (by dsimp [p, δ]; linarith)
    have hL : LiouvilleWith p α := TauCeti.liouvilleWith_of_lt_irrationalityExponent hp_lt
    have hmem : δ ∈ irrationalityTypeSet α :=
      mem_irrationalityTypeSet_of_liouvilleWith hL (by dsimp [p, δ]; linarith)
    have hle : δ ≤ sSup (irrationalityTypeSet α) := le_csSup hbdd hmem
    dsimp [δ] at hle
    linarith

/-- Every irrational number of type $t$ satisfies `Real.HasIrrationalityExponentBound α (t + 1)`. -/
theorem IsIrrationalOfType.hasIrrationalityExponentBound {α t : ℝ}
    (h : IsIrrationalOfType α t) : HasIrrationalityExponentBound α (t + 1) := by
  rw [hasIrrationalityExponentBound_iff_irrationalityExponent_le]
  exact ((isIrrationalOfType_iff_irrationalityExponent_eq α t).mp h).2.2.le

/-- No irrational number of finite type $t$ is a Liouville number. -/
theorem IsIrrationalOfType.not_liouville {α t : ℝ} (h : IsIrrationalOfType α t) :
    ¬ Liouville α :=
  h.hasIrrationalityExponentBound.not_liouville

/-- Exact equivalence between type $1$ irrationality and irrationality together with
`Real.HasIrrationalityExponentBound α 2`. -/
theorem isIrrationalOfType_one_iff_hasIrrationalityExponentBound (α : ℝ) :
    IsIrrationalOfType α 1 ↔ Irrational α ∧ HasIrrationalityExponentBound α 2 := by
  rw [isIrrationalOfType_iff_irrationalityExponent_eq,
    hasIrrationalityExponentBound_iff_irrationalityExponent_le]
  refine and_congr_right fun hα ↦ ?_
  have htwo_le : (2 : ℝ≥0∞) ≤ TauCeti.irrationalityExponent α :=
    (TauCeti.two_le_irrationalityExponent_iff α).mpr hα
  have h11 : ENNReal.ofReal ((1 : ℝ) + 1) = (2 : ℝ≥0∞) := by norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h11, h2]
  exact ⟨fun ⟨_, heq⟩ ↦ heq.le, fun hle ↦ ⟨le_rfl, le_antisymm hle htwo_le⟩⟩

/-- By Roth's theorem (`TauCeti`), every algebraic irrational real number is of type $1$. -/
theorem isIrrationalOfType_one_of_isAlgebraic {α : ℝ} (hα : Irrational α)
    (halg : IsAlgebraic ℚ α) : IsIrrationalOfType α 1 :=
  (isIrrationalOfType_one_iff_hasIrrationalityExponentBound α).mpr
    ⟨hα, hasIrrationalityExponentBound_of_isAlgebraic halg⟩

/-- Almost every real number (with respect to Lebesgue measure) is an irrational number of
type $1$. -/
theorem ae_isIrrationalOfType_one : ∀ᵐ α : ℝ, IsIrrationalOfType α 1 := by
  filter_upwards [TauCeti.ae_irrationalityExponent_eq_two] with α hα
  have hirr : Irrational α := (TauCeti.two_le_irrationalityExponent_iff α).mp hα.ge
  refine (isIrrationalOfType_iff_irrationalityExponent_eq α 1).mpr ⟨hirr, le_rfl, ?_⟩
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hα

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Concrete positive witness: $\sqrt{2}$ is an irrational number of type $1$. -/
theorem isIrrationalOfType_sqrt_two : IsIrrationalOfType √2 1 :=
  (isIrrationalOfType_one_iff_hasIrrationalityExponentBound √2).mpr
    ⟨irrational_sqrt_two, hasIrrationalityExponentBound_sqrt_two⟩

/-- Negative witness on rationals: no rational number satisfies `Real.IsIrrationalOfType`. -/
theorem not_isIrrationalOfType_ratCast (q : ℚ) (t : ℝ) : ¬ IsIrrationalOfType (q : ℝ) t :=
  fun h ↦ q.not_irrational h.irrational

/-- Negative witness for sub-unit types: no real number satisfies `Real.IsIrrationalOfType α t`
when $t < 1$. -/
theorem not_isIrrationalOfType_of_lt_one {α t : ℝ} (ht : t < 1) : ¬ IsIrrationalOfType α t :=
  fun h ↦ not_lt_of_ge h.one_le ht

/-- Concrete transcendental negative witness: the base-$2$ Liouville constant fails
`Real.IsIrrationalOfType` for every real type $t$. -/
theorem not_isIrrationalOfType_liouvilleNumber (t : ℝ) :
    ¬ IsIrrationalOfType (liouvilleNumber 2) t :=
  fun h ↦ h.not_liouville (by simpa using liouville_liouvilleNumber (m := 2) le_rfl)

/-! ### Dirichlet denominator-window theorems -/

private lemma exists_coprime_rat_approx_dirichlet (α : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ Q ∧ |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  have hn_pos : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq1
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hQ_lt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_natCast] using r.reduced
  refine ⟨r.num, r.den, hq1, hcop,
    (by exact_mod_cast hr_den : (r.den : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans (Nat.floor_le hQ_pos.le), ?_⟩
  rw [← Rat.cast_def]
  refine hr_approx.trans ?_
  rw [one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

/-- Dirichlet denominator-window theorem for irrationals of finite type $t \ge 1$: for every
$\varepsilon > 0$ there exists $Q_0 \ge 1$ such that for all $Q \ge Q_0$ there exist coprime
$a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $1 \le q$, $Q^{1/t - \varepsilon} \le q \le Q$,
and $|\alpha - a / q| \le 1 / (q Q)$. -/
theorem exists_coprime_rat_approx_of_isIrrationalOfType {α t ε : ℝ}
    (hα : IsIrrationalOfType α t) (hε : 0 < ε) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        Q ^ (1 / t - ε) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧
        |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  have ht : 1 ≤ t := hα.one_le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  by_cases hε_ge : 1 / t ≤ ε
  · refine ⟨1, le_rfl, fun Q hQ ↦ ?_⟩
    obtain ⟨a, q, hq1, hcop, hqQ, happrox⟩ := exists_coprime_rat_approx_dirichlet α hQ
    have hpow_le_one : Q ^ (1 / t - ε) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hQ (show 1 / t - ε ≤ 0 by linarith)
    exact ⟨a, q, hq1, hcop, hpow_le_one.trans (by exact_mod_cast hq1), hqQ, happrox⟩
  · push Not at hε_ge
    have hγ_pos : 0 < 1 / t - ε := sub_pos.mpr hε_ge
    let δ : ℝ := 1 / (1 / t - ε) - t
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      rw [sub_pos, lt_div_iff₀ hγ_pos]
      have hmul : (1 / t - ε) * t = 1 - ε * t := by field_simp [ht_pos.ne']
      nlinarith
    obtain ⟨M, _, hM⟩ := hα.hasIrrationalityExponentBound δ hδ_pos
    let Q₀ : ℝ := max 1 (1 + ∑ k ∈ Finset.Icc 1 ⌊M⌋₊, (distInt ((k : ℝ) * α))⁻¹)
    refine ⟨Q₀, le_max_left _ _, fun Q hQ ↦ ?_⟩
    have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ1
    obtain ⟨a, q, hq1, hcop, hqQ, happrox⟩ := exists_coprime_rat_approx_dirichlet α hQ1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hM_le_q : M ≤ (q : ℝ) := by
      by_contra! hq_lt_M
      have hq_mem : q ∈ Finset.Icc 1 ⌊M⌋₊ :=
        Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_lt_M.le⟩
      have hdist_pos : 0 < distInt ((q : ℝ) * α) := by
        refine lt_of_le_of_ne (distInt_nonneg _) fun h0 ↦ ?_
        obtain ⟨m, hm⟩ := distInt_eq_zero_iff.mp h0.symm
        exact hα.irrational.ne_rat ((m : ℚ) / (q : ℚ)) <| by
          push_cast
          exact (eq_div_iff hq_pos.ne').mpr (by linarith)
      have hinv_le : (distInt ((q : ℝ) * α))⁻¹ ≤
          ∑ k ∈ Finset.Icc 1 ⌊M⌋₊, (distInt ((k : ℝ) * α))⁻¹ :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (distInt ((k : ℝ) * α))⁻¹)
          (fun k _ ↦ inv_nonneg.mpr (distInt_nonneg _)) hq_mem
      have hinv_lt_Q : (distInt ((q : ℝ) * α))⁻¹ < Q :=
        lt_of_le_of_lt hinv_le (lt_of_lt_of_le (lt_one_add _) ((le_max_right _ _).trans hQ))
      have h1Q_lt : 1 / Q < distInt ((q : ℝ) * α) := by
        rw [one_div, inv_lt_comm₀ hQ_pos hdist_pos]
        exact hinv_lt_Q
      have hdist_le : distInt ((q : ℝ) * α) ≤ 1 / Q := by
        calc distInt ((q : ℝ) * α)
            ≤ |(q : ℝ) * α - (a : ℝ)| := distInt_le_abs_sub_int _ a
          _ = (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| := by
            calc |(q : ℝ) * α - (a : ℝ)|
                = |(q : ℝ) * (α - (a : ℝ) / (q : ℝ))| := by congr 1; field_simp [hq_pos.ne']
              _ = |(q : ℝ)| * |α - (a : ℝ) / (q : ℝ)| := abs_mul _ _
              _ = (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
          _ ≤ (q : ℝ) * (1 / ((q : ℝ) * Q)) := mul_le_mul_of_nonneg_left happrox hq_pos.le
          _ = 1 / Q := by field_simp [hq_pos.ne', hQ_pos.ne']
      linarith
    have hne : ((a : ℤ) : ℝ) / ((q : ℤ) : ℝ) ≠ α := by
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
        (hα.irrational.ne_rat ((a : ℚ) / (q : ℚ))).symm
    have hlow := hM a (q : ℤ) (by exact_mod_cast hM_le_q) hne
    rw [Int.cast_natCast] at hlow
    have hlt : (q : ℝ) ^ (-(t + 1) - δ) < 1 / ((q : ℝ) * Q) := hlow.trans_le happrox
    have hQ_lt : Q < (q : ℝ) ^ (t + δ) := by
      have hqpow_pos : 0 < (q : ℝ) ^ (t + 1 + δ) := Real.rpow_pos_of_pos hq_pos _
      rw [show -(t + 1) - δ = -(t + 1 + δ) by ring, Real.rpow_neg hq_pos.le, one_div,
        inv_lt_inv₀ hqpow_pos (mul_pos hq_pos hQ_pos)] at hlt
      have hsplit : (q : ℝ) ^ (t + 1 + δ) = (q : ℝ) * (q : ℝ) ^ (t + δ) := by
        rw [show t + 1 + δ = (t + δ) + 1 by ring, Real.rpow_add_one hq_pos.ne', mul_comm]
      rw [hsplit] at hlt
      exact lt_of_mul_lt_mul_left hlt hq_pos.le
    have htd : t + δ = 1 / (1 / t - ε) := by dsimp [δ]; ring
    have hpow_lt : Q ^ (1 / t - ε) < (q : ℝ) := by
      have h1 := Real.rpow_lt_rpow hQ_pos.le (htd ▸ hQ_lt) hγ_pos
      rwa [← Real.rpow_mul hq_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h1
    exact ⟨a, q, hq1, hcop, hpow_lt.le, hqQ, happrox⟩

/-- Dirichlet denominator-window theorem for irrationals of type $1$: for every $\varepsilon > 0$
there exists $Q_0 \ge 1$ such that for all $Q \ge Q_0$ there exist coprime $a \in \mathbb{Z}$ and
$q \in \mathbb{N}$ with $1 \le q$, $Q^{1 - \varepsilon} \le q \le Q$, and
$|\alpha - a / q| \le 1 / (q Q)$. -/
theorem exists_coprime_rat_approx_of_isIrrationalOfType_one {α ε : ℝ}
    (hα : IsIrrationalOfType α 1) (hε : 0 < ε) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        Q ^ (1 - ε) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧
        |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  simpa [div_one] using exists_coprime_rat_approx_of_isIrrationalOfType hα hε

/-- Quadratic-denominator corollary of the Dirichlet denominator-window theorem for irrationals of
type $1$: for every $\varepsilon > 0$ there exists $Q_0 \ge 1$ such that for all $Q \ge Q_0$ there
exist coprime $a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $1 \le q$,
$Q^{1 - \varepsilon} \le q \le Q$, and $|\alpha - a / q| \le 1 / q^2$. -/
theorem exists_coprime_rat_approx_sq_of_isIrrationalOfType_one {α ε : ℝ}
    (hα : IsIrrationalOfType α 1) (hε : 0 < ε) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        Q ^ (1 - ε) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧
        |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨Q₀, hQ₀, h⟩ := exists_coprime_rat_approx_of_isIrrationalOfType_one hα hε
  refine ⟨Q₀, hQ₀, fun Q hQ ↦ ?_⟩
  obtain ⟨a, q, hq1, hcop, hlow, hup, happrox⟩ := h Q hQ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ_pos : 0 < Q := zero_lt_one.trans_le (hQ₀.trans hQ)
  refine ⟨a, q, hq1, hcop, hlow, hup, happrox.trans ?_⟩
  rw [one_div_le_one_div (by positivity) (by positivity), sq]
  exact mul_le_mul_of_nonneg_left hup hq_pos.le

end Real
