module

public import PaperLib.Analysis.Matrix.OperatorMean.OperatorMonotone

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator Mean Functions and Donoghue's Finite-Dimensional Interpolation Theorem

Kubo–Ando operator mean functions `Matrix.IsOperatorMean`, matrix and Hilbert-space operator means
`Matrix.operatorMean` and `LinearMap.operatorMean`, Donoghue's finite-dimensional quadratic
interpolation theorem in matrix, diagonal-weight, linear-map, and Hilbert-space forms, concrete
operator mean witnesses, and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.IsOperatorMean`, `Matrix.isOperatorMean_def`, `Matrix.isOperatorMean_iff`,
  `Matrix.IsOperatorMean.isOperatorMonotone_representingFun`, `Matrix.IsOperatorMean.diag_eq`,
  `Matrix.IsOperatorMean.homog`, `Matrix.IsOperatorMean.concaveOn`,
  `Matrix.IsOperatorMean.symm_le_arithMean`.
- `Matrix.operatorMean`, `Matrix.operatorMean_def`, `Matrix.operatorMean_one_left`,
  `Matrix.operatorMean_zero_right`, `Matrix.isHermitian_operatorMean`,
  `Matrix.posSemidef_operatorMean`, `Matrix.IsOperatorMean.operatorMean_self`,
  `Matrix.operatorMean_eq_mul_cfc_inv_mul`, `Matrix.IsOperatorMean.operatorMean_diagonal`.
- `Matrix.IsOperatorMean.donoghue_interpolation`,
  `Matrix.IsOperatorMean.donoghue_interpolation_diagonal`,
  `Matrix.IsOperatorMean.donoghue_interpolation_linearMap`,
  `Matrix.IsOperatorMean.donoghue_interpolation_hilbert`.
- `LinearMap.operatorMean`, `LinearMap.operatorMean_def`, `LinearMap.operatorMean_one_left`.
- `Matrix.isOperatorMean_leftTrivial`, `Matrix.isOperatorMean_rightTrivial`,
  `Matrix.isOperatorMean_affine`, `Matrix.isOperatorMean_arithMean`,
  `Matrix.isOperatorMean_geomMean`, `Matrix.isOperatorMean_logMeanExt`,
  `Matrix.not_isOperatorMonotone_sq`, `Matrix.not_conjTranspose_mul_cfc_le_of_neg_at_zero`,
  `Matrix.operatorMean_geomMean_fin_two_witness`.

## References

* Florentin Münch, Melchior Wirth, Haonan Zhang, *Intertwining Curvature Bounds for Graphs and
  Quantum Markov Semigroups*, arXiv:2401.05179 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Operator Mean Functions and Donoghue's Finite-Dimensional Interpolation Theorem -/

namespace Matrix

section OperatorMeans

/-- A function `Λ : ℝ → ℝ → ℝ` is an **operator mean function** (in the Kubo–Ando sense) if it
is nonnegative and continuous on `[0, ∞)²` and `Λ s t = s * h (t / s)` on `(0, ∞)²` for an
operator monotone `h : (0, ∞) → (0, ∞)` with `h 1 = 1`. -/
def IsOperatorMean (Λ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ Λ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, 0 ≤ Λ s t) ∧
    ∃ h : ℝ → ℝ, IsOperatorMonotoneOnPos h ∧ (∀ t > 0, 0 < h t) ∧ h 1 = 1 ∧
      ∀ s > 0, ∀ t > 0, Λ s t = s * h (t / s)

/-- Definitional expansion of `Matrix.IsOperatorMean`. -/
theorem isOperatorMean_def (Λ : ℝ → ℝ → ℝ) :
    IsOperatorMean Λ ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ Λ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, 0 ≤ Λ s t) ∧
        ∃ h : ℝ → ℝ, IsOperatorMonotoneOnPos h ∧ (∀ t > 0, 0 < h t) ∧ h 1 = 1 ∧
          ∀ s > 0, ∀ t > 0, Λ s t = s * h (t / s) := Iff.rfl

@[simp, grind =] theorem isOperatorMean_iff (Λ : ℝ → ℝ → ℝ) :
    IsOperatorMean Λ ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ Λ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, 0 ≤ Λ s t) ∧
        ∃ h : ℝ → ℝ, IsOperatorMonotoneOnPos h ∧ (∀ t > 0, 0 < h t) ∧ h 1 = 1 ∧
          ∀ s > 0, ∀ t > 0, Λ s t = s * h (t / s) := Iff.rfl

/-- Joint continuity of an operator mean function on `[0, ∞) × [0, ∞)`. -/
theorem IsOperatorMean.continuousOn {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Λ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := hΛ.1

/-- Nonnegativity of an operator mean function on `[0, ∞) × [0, ∞)`. -/
theorem IsOperatorMean.nonneg {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ Λ s t := hΛ.2.1 s hs t ht

/-- Continuity of the canonical representing function `t ↦ Λ 1 t` on `[0, ∞)`. -/
theorem IsOperatorMean.continuousOn_representingFun {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) :
    ContinuousOn (fun t : ℝ ↦ Λ 1 t) (Set.Ici 0) :=
  hΛ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ ht ↦ ⟨zero_le_one, ht⟩

/-- Normalization `Λ 1 1 = 1` of an operator mean function. -/
theorem IsOperatorMean.representingFun_one {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) :
    Λ 1 1 = 1 := by
  obtain ⟨h, -, -, hh1, hrep⟩ := hΛ.2.2
  rw [hrep 1 zero_lt_one 1 zero_lt_one, div_one, one_mul, hh1]

/-- Strict positivity `0 < Λ 1 t` for `t > 0`. -/
theorem IsOperatorMean.representingFun_pos {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {t : ℝ}
    (ht : 0 < t) : 0 < Λ 1 t := by
  obtain ⟨h, -, hpos, -, hrep⟩ := hΛ.2.2
  rw [hrep 1 zero_lt_one t ht, div_one, one_mul]; exact hpos t ht

/-- Nonnegativity `0 ≤ Λ 1 t` for `t ≥ 0`. -/
theorem IsOperatorMean.representingFun_nonneg {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ Λ 1 t := hΛ.nonneg zero_le_one ht

/-- Operator monotonicity of the representing function `t ↦ Λ 1 t` on `(0, ∞)`. -/
theorem IsOperatorMean.isOperatorMonotoneOnPos_representingFun {Λ : ℝ → ℝ → ℝ}
    (hΛ : IsOperatorMean Λ) : IsOperatorMonotoneOnPos (fun t : ℝ ↦ Λ 1 t) := by
  obtain ⟨h, hh_mono, -, -, hrep⟩ := hΛ.2.2
  exact hh_mono.congr_Ioi fun t ht ↦ by rw [hrep 1 zero_lt_one t ht, div_one, one_mul]

/-- Operator monotonicity of the representing function `t ↦ Λ 1 t` on all of `[0, ∞)`. -/
theorem IsOperatorMean.isOperatorMonotone_representingFun {Λ : ℝ → ℝ → ℝ}
    (hΛ : IsOperatorMean Λ) : IsOperatorMonotone (fun t : ℝ ↦ Λ 1 t) :=
  isOperatorMonotone_of_continuousOn hΛ.continuousOn_representingFun
    hΛ.isOperatorMonotoneOnPos_representingFun

private lemma tendsto_nhdsWithin_Ici_prod {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hf0 : f 0 = a) (hg0 : g 0 = b)
    (hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ f ε ∧ 0 ≤ g ε) :
    Tendsto (fun ε : ℝ ↦ (f ε, g ε)) (𝓝[>] 0) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (a, b)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [hf0, hg0] using (hf.prodMk hg).tendsto.mono_left nhdsWithin_le_nhds) hmem

/-- Scaling relation `Λ s t = s * Λ 1 (t / s)` valid for all `s > 0` and `t ≥ 0`. -/
theorem IsOperatorMean.mul_representingFun {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) : Λ s t = s * Λ 1 (t / s) := by
  obtain ⟨h, -, -, -, hrep⟩ := hΛ.2.2
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [zero_div]
    have ht1 : Tendsto (fun u : ℝ ↦ Λ s u) (𝓝[>] 0) (𝓝 (Λ s 0)) :=
      (hΛ.continuousOn (s, 0) ⟨hs.le, le_rfl⟩).tendsto.comp <|
        tendsto_nhdsWithin_Ici_prod continuousAt_const continuousAt_id rfl rfl
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using ⟨hs.le, hu.le⟩)
    have hlim : Tendsto (fun u : ℝ ↦ u / s) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun u : ℝ ↦ u / s) 0 := (continuous_id.div_const s).continuousAt
      simpa only [zero_div] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun u : ℝ ↦ u / s) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using div_nonneg hu.le hs.le)
    refine tendsto_nhds_unique ht1
      ((((hΛ.continuousOn_representingFun 0 le_rfl).tendsto.comp hdiv).const_mul s).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Function.comp_apply]
    rw [hrep s hs u hu, hrep 1 zero_lt_one (u / s) (div_pos hu hs), div_one, one_mul]
  · rw [hrep s hs t ht0, hrep 1 zero_lt_one (t / s) (div_pos ht0 hs), div_one, one_mul]

/-- Idempotence on the diagonal: `Λ s s = s` for all `s ≥ 0`. -/
theorem IsOperatorMean.diag_eq {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {s : ℝ} (hs : 0 ≤ s) :
    Λ s s = s := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · have ht1 : Tendsto (fun u : ℝ ↦ Λ u u) (𝓝[>] 0) (𝓝 (Λ 0 0)) :=
      (hΛ.continuousOn (0, 0) ⟨le_rfl, le_rfl⟩).tendsto.comp <|
        tendsto_nhdsWithin_Ici_prod continuousAt_id continuousAt_id rfl rfl
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using ⟨hu.le, hu.le⟩)
    refine tendsto_nhds_unique ht1
      ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [hΛ.mul_representingFun hu hu.le, div_self hu.ne', hΛ.representingFun_one, mul_one]; rfl
  · rw [hΛ.mul_representingFun hs0 hs0.le, div_self hs0.ne', hΛ.representingFun_one, mul_one]

/-- Positive $1$-homogeneity: `Λ (c * s) (c * t) = c * Λ s t` for all `c, s, t ≥ 0`. -/
theorem IsOperatorMean.homog {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {c s t : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) : Λ (c * s) (c * t) = c * Λ s t := by
  rcases eq_or_lt_of_le hc with rfl | hc0; · simp [hΛ.diag_eq le_rfl]
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [mul_zero]
    have ht1 : Tendsto (fun u : ℝ ↦ Λ (c * u) (c * t)) (𝓝[>] 0) (𝓝 (Λ 0 (c * t))) :=
      (hΛ.continuousOn (0, c * t) ⟨le_rfl, mul_nonneg hc0.le ht⟩).tendsto.comp <|
        tendsto_nhdsWithin_Ici_prod (continuousAt_const.mul continuousAt_id) continuousAt_const
          (mul_zero c) rfl
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using
            ⟨mul_nonneg hc0.le hu.le, mul_nonneg hc0.le ht⟩)
    have ht2 : Tendsto (fun u : ℝ ↦ c * Λ u t) (𝓝[>] 0) (𝓝 (c * Λ 0 t)) :=
      ((hΛ.continuousOn (0, t) ⟨le_rfl, ht⟩).tendsto.comp <|
        tendsto_nhdsWithin_Ici_prod continuousAt_id continuousAt_const rfl rfl
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using
            ⟨hu.le, ht⟩)).const_mul c
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [hΛ.mul_representingFun (mul_pos hc0 hu) (mul_nonneg hc0.le ht),
      hΛ.mul_representingFun hu ht, mul_div_mul_left _ _ hc0.ne', mul_assoc]
  · rw [hΛ.mul_representingFun (mul_pos hc0 hs0) (mul_nonneg hc0.le ht),
      hΛ.mul_representingFun hs0 ht, mul_div_mul_left _ _ hc0.ne', mul_assoc]

/-- Joint concavity of an operator mean function on `[0, ∞) × [0, ∞)`. -/
theorem IsOperatorMean.concaveOn {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) :
    ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (fun p : ℝ × ℝ ↦ Λ p.1 p.2) := by
  have hpos : ∀ {s₁ t₁ s₂ t₂ a b : ℝ}, 0 < s₁ → 0 ≤ t₁ → 0 < s₂ → 0 ≤ t₂ →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a * Λ s₁ t₁ + b * Λ s₂ t₂ ≤ Λ (a * s₁ + b * s₂) (a * t₁ + b * t₂) := by
    intro s₁ t₁ s₂ t₂ a b hs₁ ht₁ hs₂ ht₂ ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp only [zero_mul, one_mul, zero_add, le_rfl]
    rcases eq_or_lt_of_le hb with rfl | hb0
    · obtain rfl : a = 1 := by linarith
      simp only [one_mul, zero_mul, add_zero, le_rfl]
    have hden : 0 < a * s₁ + b * s₂ := add_pos (mul_pos ha0 hs₁) (mul_pos hb0 hs₂)
    set μ := a * s₁ / (a * s₁ + b * s₂); set ν := b * s₂ / (a * s₁ + b * s₂)
    have hconc := (hΛ.isOperatorMonotone_representingFun.scalar_concaveOn
      hΛ.continuousOn_representingFun).2 (div_nonneg ht₁ hs₁.le) (div_nonneg ht₂ hs₂.le)
      (div_nonneg (mul_nonneg ha0.le hs₁.le) hden.le)
      (div_nonneg (mul_nonneg hb0.le hs₂.le) hden.le) (by rw [← add_div, div_self hden.ne'])
    have hmul := mul_le_mul_of_nonneg_left hconc hden.le
    have harg : μ * (t₁ / s₁) + ν * (t₂ / s₂) = (a * t₁ + b * t₂) / (a * s₁ + b * s₂) := by
      dsimp only [μ, ν]; field_simp [hs₁.ne', hs₂.ne', hden.ne']
    have hlhs : (a * s₁ + b * s₂) * (μ * Λ 1 (t₁ / s₁) + ν * Λ 1 (t₂ / s₂)) =
        a * Λ s₁ t₁ + b * Λ s₂ t₂ := by
      rw [hΛ.mul_representingFun hs₁ ht₁, hΛ.mul_representingFun hs₂ ht₂]
      dsimp only [μ, ν]; field_simp [hden.ne']
    have hrhs : (a * s₁ + b * s₂) * Λ 1 (μ * (t₁ / s₁) + ν * (t₂ / s₂)) =
        Λ (a * s₁ + b * s₂) (a * t₁ + b * t₂) := by
      rw [harg, hΛ.mul_representingFun hden
        (add_nonneg (mul_nonneg ha0.le ht₁) (mul_nonneg hb0.le ht₂))]
    dsimp only [smul_eq_mul] at hmul; rw [hlhs, hrhs] at hmul; exact hmul
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ a b ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hs₁' : 0 ≤ s₁ := hs₁; have hs₂' : 0 ≤ s₂ := hs₂
  have ht₁' : 0 ≤ t₁ := ht₁; have ht₂' : 0 ≤ t₂ := ht₂
  have hlim : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      Tendsto (fun ε : ℝ ↦ Λ (s + ε) t) (𝓝[>] 0) (𝓝 (Λ s t)) := fun {s t} hs ht ↦
    (hΛ.continuousOn (s, t) ⟨hs, ht⟩).tendsto.comp <|
      tendsto_nhdsWithin_Ici_prod (continuousAt_const.add continuousAt_id) continuousAt_const
        (add_zero s) rfl
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact ⟨by dsimp only [Pi.add_apply, id_eq]; linarith, ht⟩)
  have ht_rhs : Tendsto (fun ε : ℝ ↦ Λ (a * (s₁ + ε) + b * (s₂ + ε)) (a * t₁ + b * t₂))
      (𝓝[>] 0) (𝓝 (Λ (a * s₁ + b * s₂) (a * t₁ + b * t₂))) :=
    (hΛ.continuousOn (a * s₁ + b * s₂, a * t₁ + b * t₂)
      ⟨add_nonneg (mul_nonneg ha hs₁') (mul_nonneg hb hs₂'),
        add_nonneg (mul_nonneg ha ht₁') (mul_nonneg hb ht₂')⟩).tendsto.comp <|
      tendsto_nhdsWithin_Ici_prod
        ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
        continuousAt_const (by simp) rfl
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            refine ⟨add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_),
              add_nonneg (mul_nonneg ha ht₁') (mul_nonneg hb ht₂')⟩ <;>
              · dsimp only [Pi.add_apply, id_eq]; linarith)
  refine le_of_tendsto_of_tendsto (((hlim hs₁' ht₁').const_mul a).add
    ((hlim hs₂' ht₂').const_mul b)) ht_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hpos (by linarith) ht₁' (by linarith) ht₂' ha hb hab

/-- Symmetric arithmetic mean upper bound: `(Λ a b + Λ b a) / 2 ≤ (a + b) / 2` for `a, b ≥ 0`. -/
theorem IsOperatorMean.symm_le_arithMean {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (Λ a b + Λ b a) / 2 ≤ (a + b) / 2 := by
  have hconc := hΛ.concaveOn.2 (⟨ha, hb⟩ : (a, b) ∈ Set.Ici 0 ×ˢ Set.Ici 0)
    (⟨hb, ha⟩ : (b, a) ∈ Set.Ici 0 ×ˢ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    show (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * a = (a + b) / 2 by ring,
    hΛ.diag_eq (by linarith)] at hconc; linarith

/-- The Kubo–Ando matrix operator mean
`CFC.sqrt A * cfc (fun t ↦ Λ 1 t) ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A`. -/
def operatorMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ → ℝ → ℝ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt A * cfc (fun t ↦ Λ 1 t) ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

/-- Definitional expansion of `Matrix.operatorMean`. -/
theorem operatorMean_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ → ℝ → ℝ) (A B : Matrix ι ι ℂ) :
    operatorMean Λ A B =
      CFC.sqrt A * cfc (fun t ↦ Λ 1 t) ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := rfl

@[simp, grind =] theorem operatorMean_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ → ℝ → ℝ) (B : Matrix ι ι ℂ) : operatorMean Λ 1 B = cfc (fun t ↦ Λ 1 t) B := by
  simp [operatorMean_def]

@[simp, grind =] theorem operatorMean_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : ℝ → ℝ → ℝ} {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    operatorMean Λ A 0 = Λ 1 0 • A := by
  rw [operatorMean_def, Matrix.mul_zero, Matrix.zero_mul, cfc_apply_zero,
    Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- `Matrix.operatorMean Λ A B` is always Hermitian. -/
theorem isHermitian_operatorMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ → ℝ → ℝ) (A B : Matrix ι ι ℂ) : (operatorMean Λ A B).IsHermitian := by
  have hS : (CFC.sqrt A).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  simpa only [operatorMean_def, hS.eq] using isHermitian_conjTranspose_mul_mul (CFC.sqrt A)
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))

/-- For an operator mean function `Λ` and PSD `B`, `operatorMean Λ A B` is PSD. -/
theorem posSemidef_operatorMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ}
    (hB : B.PosSemidef) : (operatorMean Λ A B).PosSemidef := by
  have hS : (CFC.sqrt A).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hX : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
    simpa only [hS.inv.eq] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
  have hcfc : (cfc (fun t ↦ Λ 1 t) ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)).PosSemidef := by
    rw [← nonneg_iff_posSemidef]
    exact cfc_nonneg fun t ht ↦ hΛ.representingFun_nonneg (spectrum_nonneg_of_nonneg hX.nonneg ht)
  simpa only [operatorMean_def, hS.eq] using hcfc.conjTranspose_mul_mul_same (CFC.sqrt A)

/-- Self-idempotence of `Matrix.operatorMean`: `operatorMean Λ A A = A`. -/
theorem IsOperatorMean.operatorMean_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    operatorMean Λ A A = A := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hconj : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
    nth_rw 2 [← hsq]; simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    exact Matrix.mul_inv_of_invertible (CFC.sqrt A)
  rw [operatorMean_def, hconj, cfc_apply_one, hΛ.representingFun_one, map_one, Matrix.mul_one, hsq]

/-- For commuting `A.PosDef` and `B.PosSemidef`, `operatorMean Λ A B = A * cfc (Λ 1) (A⁻¹ * B)`. -/
theorem operatorMean_eq_mul_cfc_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ → ℝ → ℝ) {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef)
    (hcomm : Commute A B) : operatorMean Λ A B = A * cfc (fun t ↦ Λ 1 t) (A⁻¹ * B) := by
  have hS_psd : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_def : (CFC.sqrt A).PosDef := isStrictlyPositive_iff_posDef.mp hA.isStrictlyPositive.sqrt
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible (CFC.sqrt A) := hS_def.isUnit.invertible
  have hS_comm : CFC.sqrt A * B = B * CFC.sqrt A := by
    rw [cfc_sqrt_eq_cfc_real hA.posSemidef]
    exact hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hcomm.eq Real.sqrt
  have hS_inv_eq : (CFC.sqrt A)⁻¹ = cfc (fun x ↦ (Real.sqrt x)⁻¹) A := by
    rw [cfc_sqrt_eq_cfc_real hA.posSemidef, Matrix.nonsing_inv_eq_ringInverse]
    exact (cfc_inv Real.sqrt A (fun x hx ↦
        (Real.sqrt_pos.mpr (hA.isStrictlyPositive.spectrum_pos hx)).ne')
      (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint).symm
  have hS_inv_comm : (CFC.sqrt A)⁻¹ * B = B * (CFC.sqrt A)⁻¹ := by
    rw [hS_inv_eq]; exact hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hcomm.eq _
  have hconj_eq : (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ = A⁻¹ * B := by
    rw [Matrix.mul_assoc, ← hS_inv_comm, ← Matrix.mul_assoc, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hS_comm_AB : CFC.sqrt A * (A⁻¹ * B) = (A⁻¹ * B) * CFC.sqrt A := by
    have hcommA : CFC.sqrt A * A = A * CFC.sqrt A := by
      rw [cfc_sqrt_eq_cfc_real hA.posSemidef]
      exact hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian rfl Real.sqrt
    have hS_inv_A : CFC.sqrt A * A⁻¹ = A⁻¹ * CFC.sqrt A := by
      calc CFC.sqrt A * A⁻¹ = A⁻¹ * (A * CFC.sqrt A) * A⁻¹ := by
            simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = A⁻¹ * (CFC.sqrt A * A) * A⁻¹ := by rw [hcommA]
        _ = A⁻¹ * CFC.sqrt A := by
            simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    calc CFC.sqrt A * (A⁻¹ * B) = (CFC.sqrt A * A⁻¹) * B := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B * CFC.sqrt A) := by rw [hS_inv_A, Matrix.mul_assoc, hS_comm]
      _ = A⁻¹ * B * CFC.sqrt A := by simp only [Matrix.mul_assoc]
  have hAB_herm : (A⁻¹ * B).IsHermitian := by
    rw [← hconj_eq]
    simpa only [hS_psd.isHermitian.inv.eq] using
      isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hB.isHermitian
  rw [operatorMean_def, hconj_eq, Matrix.mul_assoc,
    hAB_herm.cfc_mul_eq_mul_cfc hAB_herm hS_comm_AB.symm (fun t ↦ Λ 1 t),
    ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

private lemma cfc_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (diagonal (fun i ↦ (d i : ℂ))) = diagonal (fun i ↦ (f (d i) : ℂ)) := by
  have hD : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hdiag : ∀ (v : ι → ℝ) (j : ι),
      (diagonal (fun i ↦ (v i : ℂ))).toEuclideanLin ((EuclideanSpace.basisFun ι ℂ).toBasis j) =
        (v j : ℂ) • (EuclideanSpace.basisFun ι ℂ).toBasis j := fun v j ↦ by
    apply WithLp.ofLp_injective 2; ext i
    simp only [toLpLin_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
      Pi.single_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun ι ℂ).toBasis.ext fun j ↦ ?_
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag d j), hdiag]; rfl

/-- Diagonal evaluation of `Matrix.operatorMean`: for `a > 0` and `b ≥ 0`,
`operatorMean Λ (diagonal a) (diagonal b) = diagonal (fun i ↦ Λ (a i) (b i))`. -/
theorem IsOperatorMean.operatorMean_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 ≤ b i) :
    operatorMean Λ (diagonal (fun i ↦ (a i : ℂ))) (diagonal (fun i ↦ (b i : ℂ))) =
      diagonal (fun i ↦ (Λ (a i) (b i) : ℂ)) := by
  have hA : (diagonal (fun i ↦ (a i : ℂ))).PosDef :=
    PosDef.diagonal fun i ↦ by rw [Complex.pos_iff]; exact ⟨ha i, rfl⟩
  have hB : (diagonal (fun i ↦ (b i : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]; exact ⟨hb i, rfl⟩
  have hcomm : Commute (diagonal (fun i ↦ (a i : ℂ))) (diagonal (fun i ↦ (b i : ℂ))) := by
    simp only [Commute, SemiconjBy, diagonal_mul_diagonal]; congr 1; ext i; ring
  have hinv_eq : (diagonal (fun i ↦ (a i : ℂ)))⁻¹ = diagonal (fun i ↦ ((a i)⁻¹ : ℂ)) := by
    apply Matrix.inv_eq_right_inv; rw [diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha i).ne')]
    · simp [h]
  rw [operatorMean_eq_mul_cfc_inv_mul Λ hA hB hcomm, hinv_eq, diagonal_mul_diagonal,
    show (fun i ↦ ((a i)⁻¹ : ℂ) * (b i : ℂ)) = fun i ↦ ((b i / a i : ℝ) : ℂ) by
      ext i; simp [div_eq_inv_mul, mul_comm],
    cfc_diagonal_ofReal, diagonal_mul_diagonal]
  congr 1; ext i; rw [← Complex.ofReal_mul, hΛ.mul_representingFun (ha i) (hb i)]

/-- **Donoghue's Finite-Dimensional Interpolation Theorem (Matrix Form)**. -/
theorem IsOperatorMean.donoghue_interpolation {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ)
    {A₁ B₁ : Matrix ι₁ ι₁ ℂ} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosSemidef)
    {A₂ B₂ : Matrix ι₂ ι₂ ℂ} (hA₂ : A₂.PosDef) (hB₂ : B₂.PosSemidef)
    {T : Matrix ι₂ ι₁ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hAT : Tᴴ * A₂ * T ≤ c • A₁) (hBT : Tᴴ * B₂ * T ≤ c • B₁) :
    Tᴴ * operatorMean Λ A₂ B₂ * T ≤ c • operatorMean Λ A₁ B₁ := by
  rcases eq_or_lt_of_le hc with rfl | hc0
  · have hT0 : T = 0 := by
      have heq0 : Tᴴ * A₂ * T = 0 := le_antisymm
        (by simpa only [zero_smul] using hAT) (hA₂.posSemidef.conjTranspose_mul_mul_same T).nonneg
      ext i j
      have hvec : star (T *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ A₂ *ᵥ (T *ᵥ Pi.single j (1 : ℂ)) = 0 := by
        have hq : star (Pi.single j (1 : ℂ)) ⬝ᵥ (Tᴴ * A₂ * T) *ᵥ Pi.single j 1 = 0 := by
          simp [heq0]
        simpa only [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star] using hq
      have hTj : T *ᵥ Pi.single j (1 : ℂ) = 0 := by
        by_contra hne; exact (hA₂.dotProduct_mulVec_pos hne).ne' hvec
      simpa [mulVec_single, col_apply] using congrFun hTj i
    simp [hT0]
  · set S₁ := CFC.sqrt A₁; set S₂ := CFC.sqrt A₂
    have hS₁_def : S₁.PosDef := isStrictlyPositive_iff_posDef.mp hA₁.isStrictlyPositive.sqrt
    have hS₂_def : S₂.PosDef := isStrictlyPositive_iff_posDef.mp hA₂.isStrictlyPositive.sqrt
    let _ : Invertible S₁ := hS₁_def.isUnit.invertible
    let _ : Invertible S₂ := hS₂_def.isUnit.invertible
    have hS₁_herm := hS₁_def.isHermitian; have hS₂_herm := hS₂_def.isHermitian
    have hS₁_sq : S₁ * S₁ = A₁ := CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg
    have hS₂_sq : S₂ * S₂ = A₂ := CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg
    set S : Matrix ι₂ ι₁ ℂ := (Real.sqrt c)⁻¹ • (S₂ * T * S₁⁻¹)
    have hS_adj : Sᴴ = (Real.sqrt c)⁻¹ • (S₁⁻¹ * Tᴴ * S₂) := by
      simp only [S, conjTranspose_smul, conjTranspose_mul, hS₂_herm.eq, hS₁_herm.inv.eq,
        Matrix.mul_assoc, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.star_def,
        RCLike.conj_ofReal]
    have hinv_sq : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hc0.le]
    have hS_contr : Sᴴ * S ≤ 1 := by
      have h1 : Sᴴ * S = c⁻¹ • (S₁⁻¹ * (Tᴴ * A₂ * T) * S₁⁻¹) := by
        calc Sᴴ * S = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) •
              ((S₁⁻¹ * Tᴴ * S₂) * (S₂ * T * S₁⁻¹)) := by
              simp only [hS_adj, S, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = c⁻¹ • (S₁⁻¹ * (Tᴴ * A₂ * T) * S₁⁻¹) := by
              rw [hinv_sq, ← hS₂_sq]; simp only [Matrix.mul_assoc]
      have hconj := (Matrix.le_iff.mp hAT).conjTranspose_mul_mul_same S₁⁻¹
      rw [hS₁_herm.inv.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.le_iff] at hconj
      have hS₁_conj : S₁⁻¹ * A₁ * S₁⁻¹ = 1 := by
        calc S₁⁻¹ * A₁ * S₁⁻¹ = S₁⁻¹ * (S₁ * S₁) * S₁⁻¹ := by rw [hS₁_sq]
          _ = (S₁⁻¹ * S₁) * (S₁ * S₁⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      rw [hS₁_conj] at hconj; rw [h1]
      have hsc := smul_le_smul_of_nonneg_left hconj (inv_nonneg.mpr hc0.le)
      simpa only [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] using hsc
    set X₂ : Matrix ι₂ ι₂ ℂ := S₂⁻¹ * B₂ * S₂⁻¹; set X₁ : Matrix ι₁ ι₁ ℂ := S₁⁻¹ * B₁ * S₁⁻¹
    have hX₂_psd : X₂.PosSemidef := by
      simpa only [hS₂_herm.inv.eq] using hB₂.conjTranspose_mul_mul_same S₂⁻¹
    have hX₁_psd : X₁.PosSemidef := by
      simpa only [hS₁_herm.inv.eq] using hB₁.conjTranspose_mul_mul_same S₁⁻¹
    have hSX : Sᴴ * X₂ * S ≤ X₁ := by
      have h1 : Sᴴ * X₂ * S = c⁻¹ • (S₁⁻¹ * (Tᴴ * B₂ * T) * S₁⁻¹) := by
        calc Sᴴ * X₂ * S = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) •
              ((S₁⁻¹ * Tᴴ * S₂) * (S₂⁻¹ * B₂ * S₂⁻¹) * (S₂ * T * S₁⁻¹)) := by
              dsimp only [X₂]; simp only [hS_adj, S, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = c⁻¹ • (S₁⁻¹ * (Tᴴ * ((S₂ * S₂⁻¹) * B₂ * (S₂⁻¹ * S₂)) * T) * S₁⁻¹) := by
              rw [hinv_sq]; simp only [Matrix.mul_assoc]
          _ = c⁻¹ • (S₁⁻¹ * (Tᴴ * B₂ * T) * S₁⁻¹) := by
              rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
                Matrix.one_mul, Matrix.mul_one]
      have hconj := (Matrix.le_iff.mp hBT).conjTranspose_mul_mul_same S₁⁻¹
      rw [hS₁_herm.inv.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.le_iff] at hconj
      rw [h1]
      have hsc := smul_le_smul_of_nonneg_left hconj (inv_nonneg.mpr hc0.le)
      simpa only [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] using hsc
    have hhan :=
      hΛ.isOperatorMonotone_representingFun.conjTranspose_mul_cfc_le_cfc_conjTranspose_mul
        hΛ.continuousOn_representingFun (hΛ.representingFun_nonneg le_rfl) hX₂_psd hS_contr
    have hcomb := hhan.trans (hΛ.isOperatorMonotone_representingFun.monotoneOn
      (hX₂_psd.conjTranspose_mul_mul_same S) hX₁_psd hSX)
    have hconj_S₁ := (Matrix.le_iff.mp hcomb).conjTranspose_mul_mul_same S₁
    rw [hS₁_herm.eq, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at hconj_S₁
    have hscaled := smul_le_smul_of_nonneg_left hconj_S₁ hc0.le
    have hLHS : c • (S₁ * (Sᴴ * cfc (fun t ↦ Λ 1 t) X₂ * S) * S₁) =
        Tᴴ * operatorMean Λ A₂ B₂ * T := by
      have hS_mul : S * S₁ = (Real.sqrt c)⁻¹ • (S₂ * T) := by
        simp only [S, Matrix.smul_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
          Matrix.mul_one]
      have hS₁_mul : S₁ * Sᴴ = (Real.sqrt c)⁻¹ • (Tᴴ * S₂) := by
        simp only [hS_adj, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
          Matrix.one_mul]
      rw [show S₁ * (Sᴴ * cfc (fun t ↦ Λ 1 t) X₂ * S) * S₁ =
          (S₁ * Sᴴ) * cfc (fun t ↦ Λ 1 t) X₂ * (S * S₁) by simp only [Matrix.mul_assoc],
        hS₁_mul, hS_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
        show c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) = 1 by
          rw [hinv_sq, mul_inv_cancel₀ hc0.ne'], one_smul]
      simp only [operatorMean_def, X₂, S₂, Matrix.mul_assoc]
    rwa [hLHS] at hscaled

private lemma re_dotProduct_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (v : ι → ℂ) :
    RCLike.re (star v ⬝ᵥ diagonal (fun i ↦ (w i : ℂ)) *ᵥ v) = ∑ i, w i * ‖v i‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  change RCLike.re ((RCLike.ofReal (w i) : ℂ) * RCLike.ofReal (‖v i‖ ^ 2)) = w i * ‖v i‖ ^ 2
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma conjTranspose_diagonal_mul_le_smul_diagonal_iff {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (T : Matrix ι₂ ι₁ ℂ) (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ y, 0 ≤ w₂ y) :
    Tᴴ * diagonal (fun y ↦ (w₂ y : ℂ)) * T ≤ c • diagonal (fun x ↦ (w₁ x : ℂ)) ↔
      ∀ ξ : ι₁ → ℂ, ∑ y, w₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ c * ∑ x, w₁ x * ‖ξ x‖ ^ 2 := by
  have hD₁ : (diagonal (fun x ↦ (w₁ x : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro x; rw [Complex.nonneg_iff]; exact ⟨hw₁ x, rfl⟩
  have hD₂ : (diagonal (fun y ↦ (w₂ y : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro y; rw [Complex.nonneg_iff]; exact ⟨hw₂ y, rfl⟩
  have hH : (c • diagonal (fun x ↦ (w₁ x : ℂ)) -
      Tᴴ * diagonal (fun y ↦ (w₂ y : ℂ)) * T).IsHermitian :=
    (hD₁.smul hc).isHermitian.sub (hD₂.conjTranspose_mul_mul_same T).isHermitian
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec, and_iff_right hH]
  refine forall_congr' fun ξ ↦ ?_
  have hq2 : RCLike.re (star ξ ⬝ᵥ (Tᴴ * diagonal (fun y ↦ (w₂ y : ℂ)) * T) *ᵥ ξ) =
      ∑ y, w₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 := by
    have heq : star ξ ⬝ᵥ (Tᴴ * diagonal (fun y ↦ (w₂ y : ℂ)) * T) *ᵥ ξ =
        star (T *ᵥ ξ) ⬝ᵥ diagonal (fun y ↦ (w₂ y : ℂ)) *ᵥ (T *ᵥ ξ) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
    rw [heq]; exact re_dotProduct_diagonal_mulVec _ _
  have hq1 : RCLike.re (star ξ ⬝ᵥ (c • diagonal (fun x ↦ (w₁ x : ℂ))) *ᵥ ξ) =
      c * ∑ x, w₁ x * ‖ξ x‖ ^ 2 := by
    rw [smul_mulVec, dotProduct_smul, RCLike.smul_re]
    exact congrArg (c * ·) (re_dotProduct_diagonal_mulVec _ _)
  rw [RCLike.nonneg_iff, and_iff_left (hH.im_star_dotProduct_mulVec_self ξ),
    sub_mulVec, dotProduct_sub, map_sub, hq1, hq2, sub_nonneg]

open scoped Matrix.Norms.L2Operator in
/-- **Donoghue's Finite-Dimensional Interpolation Theorem (Diagonal-Weight Matrix Form)**. -/
theorem IsOperatorMean.donoghue_interpolation_diagonal {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ)
    {a₁ b₁ : ι₁ → ℝ} (ha₁ : ∀ x, 0 ≤ a₁ x) (hb₁ : ∀ x, 0 ≤ b₁ x)
    {a₂ b₂ : ι₂ → ℝ} (ha₂ : ∀ y, 0 ≤ a₂ y) (hb₂ : ∀ y, 0 ≤ b₂ y)
    (T : Matrix ι₂ ι₁ ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hAT : ∀ ξ : ι₁ → ℂ, ∑ y, a₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ c * ∑ x, a₁ x * ‖ξ x‖ ^ 2)
    (hBT : ∀ ξ : ι₁ → ℂ, ∑ y, b₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ c * ∑ x, b₁ x * ‖ξ x‖ ^ 2) :
    ∀ ξ : ι₁ → ℂ,
      ∑ y, Λ (a₂ y) (b₂ y) * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ c * ∑ x, Λ (a₁ x) (b₁ x) * ‖ξ x‖ ^ 2 := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc0
  · intro ξ; rw [zero_mul]
    have hzero : ∀ y, Λ (a₂ y) (b₂ y) * ‖(T *ᵥ ξ) y‖ ^ 2 = 0 := fun y ↦ by
      by_cases hy : (T *ᵥ ξ) y = 0; · simp [hy]
      have hnorm_pos : 0 < ‖(T *ᵥ ξ) y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
      have hAy0 : a₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ 0 := (Finset.single_le_sum
        (f := fun j ↦ a₂ j * ‖(T *ᵥ ξ) j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (ha₂ j) (sq_nonneg _)) (Finset.mem_univ y)).trans
        (by simpa only [zero_mul] using hAT ξ)
      have hBy0 : b₂ y * ‖(T *ᵥ ξ) y‖ ^ 2 ≤ 0 := (Finset.single_le_sum
        (f := fun j ↦ b₂ j * ‖(T *ᵥ ξ) j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (hb₂ j) (sq_nonneg _)) (Finset.mem_univ y)).trans
        (by simpa only [zero_mul] using hBT ξ)
      rw [show a₂ y = 0 by exact le_antisymm (by nlinarith [ha₂ y]) (ha₂ y),
        show b₂ y = 0 by exact le_antisymm (by nlinarith [hb₂ y]) (hb₂ y),
        hΛ.diag_eq le_rfl, zero_mul]
    simp [hzero]
  · set K : ℝ := c⁻¹ * (‖T‖ ^ 2 + 1); have hK_pos : 0 < K := by positivity
    have hT_norm : ∀ ξ : ι₁ → ℂ, ∑ y, ‖(T *ᵥ ξ) y‖ ^ 2 ≤ (‖T‖ ^ 2 + 1) * ∑ x, ‖ξ x‖ ^ 2 := by
      intro ξ; let u : EuclideanSpace ℂ ι₁ := WithLp.toLp 2 ξ
      have hsq : ‖(EuclideanSpace.equiv ι₂ ℂ).symm (T *ᵥ u.ofLp)‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg u))).mpr
          (T.l2_opNorm_mulVec u)
      have hlhs : ‖(EuclideanSpace.equiv ι₂ ℂ).symm (T *ᵥ u.ofLp)‖ ^ 2 =
          ∑ y, ‖(T *ᵥ ξ) y‖ ^ 2 := by
        simpa [u] using EuclideanSpace.norm_sq_eq ((EuclideanSpace.equiv ι₂ ℂ).symm (T *ᵥ ξ))
      have hrhs : ‖u‖ ^ 2 = ∑ x, ‖ξ x‖ ^ 2 := by simpa [u] using EuclideanSpace.norm_sq_eq u
      rw [hlhs, mul_pow, hrhs] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hstep : ∀ {ε : ℝ}, 0 < ε → ∀ ξ : ι₁ → ℂ,
        ∑ y, Λ (a₂ y + ε) (b₂ y) * ‖(T *ᵥ ξ) y‖ ^ 2 ≤
          c * ∑ x, Λ (a₁ x + K * ε) (b₁ x) * ‖ξ x‖ ^ 2 := by
      intro ε hε
      have hA₁ : (diagonal (fun x ↦ ((a₁ x + K * ε : ℝ) : ℂ))).PosDef := PosDef.diagonal fun x ↦ by
        rw [Complex.pos_iff]; exact ⟨add_pos_of_nonneg_of_pos (ha₁ x) (mul_pos hK_pos hε), rfl⟩
      have hA₂ : (diagonal (fun y ↦ ((a₂ y + ε : ℝ) : ℂ))).PosDef := PosDef.diagonal fun y ↦ by
        rw [Complex.pos_iff]; exact ⟨add_pos_of_nonneg_of_pos (ha₂ y) hε, rfl⟩
      have hB₁ : (diagonal (fun x ↦ (b₁ x : ℂ))).PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro x; rw [Complex.nonneg_iff]; exact ⟨hb₁ x, rfl⟩
      have hB₂ : (diagonal (fun y ↦ (b₂ y : ℂ))).PosSemidef := by
        rw [posSemidef_diagonal_iff]; intro y; rw [Complex.nonneg_iff]; exact ⟨hb₂ y, rfl⟩
      have hAT_mat : Tᴴ * diagonal (fun y ↦ ((a₂ y + ε : ℝ) : ℂ)) * T ≤
          c • diagonal (fun x ↦ ((a₁ x + K * ε : ℝ) : ℂ)) := by
        rw [conjTranspose_diagonal_mul_le_smul_diagonal_iff T _ _ c hc0.le
          (fun x ↦ add_nonneg (ha₁ x) (mul_nonneg hK_pos.le hε.le))
          (fun y ↦ add_nonneg (ha₂ y) hε.le)]
        intro ξ; have hcK : c * K = ‖T‖ ^ 2 + 1 := by dsimp only [K]; field_simp [hc0.ne']
        calc ∑ y, (a₂ y + ε) * ‖(T *ᵥ ξ) y‖ ^ 2
            = (∑ y, a₂ y * ‖(T *ᵥ ξ) y‖ ^ 2) + ε * ∑ y, ‖(T *ᵥ ξ) y‖ ^ 2 := by
              simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ c * (∑ x, a₁ x * ‖ξ x‖ ^ 2) + ε * ((‖T‖ ^ 2 + 1) * ∑ x, ‖ξ x‖ ^ 2) :=
              add_le_add (hAT ξ) (mul_le_mul_of_nonneg_left (hT_norm ξ) hε.le)
          _ = c * ∑ x, a₁ x * ‖ξ x‖ ^ 2 + (c * K) * ε * ∑ x, ‖ξ x‖ ^ 2 := by rw [hcK]; ring
          _ = c * ∑ x, (a₁ x + K * ε) * ‖ξ x‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hinterp := hΛ.donoghue_interpolation hA₁ hB₁ hA₂ hB₂ hc0.le hAT_mat
        ((conjTranspose_diagonal_mul_le_smul_diagonal_iff T b₁ b₂ c hc0.le hb₁ hb₂).mpr hBT)
      rw [hΛ.operatorMean_diagonal (fun x ↦ add_pos_of_nonneg_of_pos (ha₁ x) (mul_pos hK_pos hε))
          hb₁,
        hΛ.operatorMean_diagonal (fun y ↦ add_pos_of_nonneg_of_pos (ha₂ y) hε) hb₂,
        conjTranspose_diagonal_mul_le_smul_diagonal_iff T _ _ c hc0.le
          (fun x ↦ hΛ.nonneg (add_nonneg (ha₁ x) (mul_nonneg hK_pos.le hε.le)) (hb₁ x))
          (fun y ↦ hΛ.nonneg (add_nonneg (ha₂ y) hε.le) (hb₂ y))] at hinterp
      exact hinterp
    intro ξ
    have ht_lhs : Tendsto (fun ε : ℝ ↦ ∑ y, Λ (a₂ y + ε) (b₂ y) * ‖(T *ᵥ ξ) y‖ ^ 2)
        (𝓝[>] 0) (𝓝 (∑ y, Λ (a₂ y) (b₂ y) * ‖(T *ᵥ ξ) y‖ ^ 2)) :=
      tendsto_finsetSum Finset.univ fun y _ ↦
        ((hΛ.continuousOn (a₂ y, b₂ y) ⟨ha₂ y, hb₂ y⟩).tendsto.comp <|
          tendsto_nhdsWithin_Ici_prod (continuousAt_const.add continuousAt_id) continuousAt_const
            (add_zero (a₂ y)) rfl
            (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                exact ⟨by dsimp only [Pi.add_apply, id_eq]; linarith [ha₂ y], hb₂ y⟩)).mul_const _
    have ht_rhs : Tendsto (fun ε : ℝ ↦ c * ∑ x, Λ (a₁ x + K * ε) (b₁ x) * ‖ξ x‖ ^ 2)
        (𝓝[>] 0) (𝓝 (c * ∑ x, Λ (a₁ x) (b₁ x) * ‖ξ x‖ ^ 2)) :=
      (tendsto_finsetSum Finset.univ fun x _ ↦
        ((hΛ.continuousOn (a₁ x, b₁ x) ⟨ha₁ x, hb₁ x⟩).tendsto.comp <|
          tendsto_nhdsWithin_Ici_prod (f := fun ε : ℝ ↦ a₁ x + K * ε) (g := fun _ : ℝ ↦ b₁ x)
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) continuousAt_const
            (by ring) rfl
            (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
              ⟨add_nonneg (ha₁ x) (mul_nonneg hK_pos.le hε.le), hb₁ x⟩)).mul_const _).const_mul c
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hstep hε ξ

/-- **Donoghue's Finite-Dimensional Interpolation Theorem (Linear-Map Diagonal-Weight Form)**. -/
theorem IsOperatorMean.donoghue_interpolation_linearMap {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ)
    {a₁ b₁ : ι₁ → ℝ} (ha₁ : ∀ x, 0 ≤ a₁ x) (hb₁ : ∀ x, 0 ≤ b₁ x)
    {a₂ b₂ : ι₂ → ℝ} (ha₂ : ∀ y, 0 ≤ a₂ y) (hb₂ : ∀ y, 0 ≤ b₂ y)
    (T : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) {c : ℝ} (hc : 0 ≤ c)
    (hAT : ∀ ξ : ι₁ → ℂ, ∑ y, a₂ y * ‖T ξ y‖ ^ 2 ≤ c * ∑ x, a₁ x * ‖ξ x‖ ^ 2)
    (hBT : ∀ ξ : ι₁ → ℂ, ∑ y, b₂ y * ‖T ξ y‖ ^ 2 ≤ c * ∑ x, b₁ x * ‖ξ x‖ ^ 2) :
    ∀ ξ : ι₁ → ℂ,
      ∑ y, Λ (a₂ y) (b₂ y) * ‖T ξ y‖ ^ 2 ≤ c * ∑ x, Λ (a₁ x) (b₁ x) * ‖ξ x‖ ^ 2 := by
  classical
  let Tmat : Matrix ι₂ ι₁ ℂ := LinearMap.toMatrix' T
  have hTmat : ∀ ξ : ι₁ → ℂ, Tmat *ᵥ ξ = T ξ := fun ξ ↦ by
    have h := DFunLike.congr_fun (LinearMap.mulVecLin_toMatrix' T) ξ
    simpa only [Tmat, Matrix.mulVecLin_apply] using h
  simpa only [hTmat] using hΛ.donoghue_interpolation_diagonal ha₁ hb₁ ha₂ hb₂ Tmat hc
    (fun ξ ↦ by simpa only [hTmat] using hAT ξ) (fun ξ ↦ by simpa only [hTmat] using hBT ξ)

end OperatorMeans

end Matrix

/-! ### Hilbert-Space Operator Mean and Donoghue Interpolation -/

namespace LinearMap

lemma isPositive_cfc_conj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A B : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) (f : ℝ → ℝ) :
    (hA.isSymmetric.cfc f ∘ₗ B ∘ₗ hA.isSymmetric.cfc f).IsPositive := by
  have hadj : (hA.isSymmetric.cfc f).adjoint = hA.isSymmetric.cfc f :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (hA.isSymmetric.isSymmetric_cfc f)
  have h := hB.adjoint_conj (hA.isSymmetric.cfc f); rwa [hadj] at h

/-- The Kubo–Ando operator mean of two positive operators `A, B : H →ₗ[ℂ] H` on a
finite-dimensional complex inner product space (and `0` outside `A.IsPositive ∧ B.IsPositive`). -/
noncomputable def operatorMean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (Λ : ℝ → ℝ → ℝ) (A B : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := by
  classical
  exact if h : A.IsPositive ∧ B.IsPositive then
    let sqrtA := h.1.isSymmetric.cfc Real.sqrt
    let invSqrtA := h.1.isSymmetric.cfc (fun x ↦ (Real.sqrt x)⁻¹)
    let hX : (invSqrtA ∘ₗ B ∘ₗ invSqrtA).IsPositive :=
      isPositive_cfc_conj h.1 h.2 (fun x ↦ (Real.sqrt x)⁻¹)
    sqrtA ∘ₗ (hX.isSymmetric.cfc (fun t ↦ Λ 1 t)) ∘ₗ sqrtA
  else 0

/-- Definitional expansion of `LinearMap.operatorMean` on positive operators `A` and `B`. -/
theorem operatorMean_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (Λ : ℝ → ℝ → ℝ) {A B : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    operatorMean Λ A B =
      let sqrtA := hA.isSymmetric.cfc Real.sqrt
      let invSqrtA := hA.isSymmetric.cfc (fun x ↦ (Real.sqrt x)⁻¹)
      let hX : (invSqrtA ∘ₗ B ∘ₗ invSqrtA).IsPositive :=
        isPositive_cfc_conj hA hB (fun x ↦ (Real.sqrt x)⁻¹)
      sqrtA ∘ₗ (hX.isSymmetric.cfc (fun t ↦ Λ 1 t)) ∘ₗ sqrtA := by
  classical
  simp [operatorMean, hA, hB]

@[simp, grind =]
theorem operatorMean_one_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (Λ : ℝ → ℝ → ℝ) {B : H →ₗ[ℂ] H} (hB : B.IsPositive) :
    operatorMean Λ 1 B = hB.isSymmetric.cfc (fun t ↦ Λ 1 t) := by
  rw [operatorMean_def Λ LinearMap.isPositive_one hB]
  have heig_one : ∀ μ : ℝ, Module.End.HasEigenvalue (1 : H →ₗ[ℂ] H) (μ : ℂ) → μ = 1 := by
    intro μ hμ; obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
    have hx' : (μ : ℂ) • x = x := by simpa using (Module.End.mem_eigenspace_iff.mp hx).symm
    have hsmul : ((μ - 1 : ℂ)) • x = 0 := by rw [sub_smul, one_smul, hx', sub_self]
    exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hx0))
  have h1 : LinearMap.isPositive_one.isSymmetric.cfc Real.sqrt = (1 : H →ₗ[ℂ] H) := by
    rw [LinearMap.isPositive_one.isSymmetric.cfc_congr (f := Real.sqrt) (g := fun _ ↦ 1)
      fun μ hμ ↦ by simp [heig_one μ hμ]]; exact LinearMap.isPositive_one.isSymmetric.cfc_one
  have h2 : LinearMap.isPositive_one.isSymmetric.cfc (fun x ↦ (Real.sqrt x)⁻¹) =
      (1 : H →ₗ[ℂ] H) := by
    rw [LinearMap.isPositive_one.isSymmetric.cfc_congr (f := fun x ↦ (Real.sqrt x)⁻¹)
      (g := fun _ ↦ 1) fun μ hμ ↦ by simp [heig_one μ hμ]]
    exact LinearMap.isPositive_one.isSymmetric.cfc_one
  simp only [h1, h2]; rfl

end LinearMap

namespace Matrix

private lemma posDef_toMatrix_of_re_inner_pos {H : Type*} {d : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis (Fin d) ℂ H) {A : H →ₗ[ℂ] H}
    (hA : A.IsPositive) (hA_pos : ∀ x : H, x ≠ 0 → 0 < RCLike.re ⟪x, A x⟫_ℂ) :
    (LinearMap.toMatrix b.toBasis b.toBasis A).PosDef := by
  have hpsd : (LinearMap.toMatrix b.toBasis b.toBasis A).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  let x : H := b.repr.symm (WithLp.toLp 2 v)
  have hx : x ≠ 0 := fun h0 ↦ hv <| by
    have h1 := congrArg (fun y : H ↦ (b.repr y).ofLp) h0; simpa [x] using h1
  have hbrepr : ∀ y : H, ⇑(b.toBasis.repr y) = (b.repr y).ofLp := fun y ↦ by
    ext i; exact b.coe_toBasis_repr_apply y i
  have heq : (star v ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis A) *ᵥ v).re =
      RCLike.re ⟪x, A x⟫_ℂ := by
    have hAx : (LinearMap.toMatrix b.toBasis b.toBasis A) *ᵥ v = (b.repr (A x)).ofLp := by
      have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A x
      rw [hbrepr x, hbrepr (A x)] at h
      simpa [x] using h
    have hx_eq : v = (b.repr x).ofLp := by simp [x]
    rw [hAx, hx_eq, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp (b.repr x).ofLp
      (b.repr (A x)).ofLp, WithLp.toLp_ofLp, WithLp.toLp_ofLp, b.repr.inner_map_map]; rfl
  rw [Complex.pos_iff, heq]
  exact ⟨hA_pos x hx, (hpsd.isHermitian.im_star_dotProduct_mulVec_self v).symm⟩

private lemma toMatrix_operatorMean_eq {H : Type*} {d : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin d) ℂ H)
    (Λ : ℝ → ℝ → ℝ) {A B : H →ₗ[ℂ] H} (hA : A.IsPositive)
    (hA_def : (LinearMap.toMatrix b.toBasis b.toBasis A).PosDef) (hB : B.IsPositive) :
    LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.operatorMean Λ A B) =
      operatorMean Λ (LinearMap.toMatrix b.toBasis b.toBasis A)
        (LinearMap.toMatrix b.toBasis b.toBasis B) := by
  let MA := LinearMap.toMatrix b.toBasis b.toBasis A
  rw [LinearMap.operatorMean_def Λ hA hB, operatorMean_def,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    toMatrix_cfc_eq b hA.isSymmetric Real.sqrt,
    toMatrix_cfc_eq b (LinearMap.isPositive_cfc_conj hA hB _).isSymmetric (fun t ↦ Λ 1 t),
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    toMatrix_cfc_eq b hA.isSymmetric (fun x ↦ (Real.sqrt x)⁻¹)]
  have hsqrt : cfc Real.sqrt MA = CFC.sqrt MA := (cfc_sqrt_eq_cfc_real hA_def.posSemidef).symm
  have hinv_sqrt : cfc (fun x ↦ (Real.sqrt x)⁻¹) MA = (CFC.sqrt MA)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hsqrt]
    exact cfc_inv Real.sqrt MA (fun x hx ↦
        (Real.sqrt_pos.mpr (hA_def.isStrictlyPositive.spectrum_pos hx)).ne')
      (MA.finite_real_spectrum.continuousOn _) hA_def.isHermitian.isSelfAdjoint
  dsimp only [MA] at hsqrt hinv_sqrt; rw [hsqrt, hinv_sqrt]; simp only [Matrix.mul_assoc]

/-- **Donoghue's Finite-Dimensional Interpolation Theorem (Hilbert-Space Form)**. -/
theorem IsOperatorMean.donoghue_interpolation_hilbert {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {Λ : ℝ → ℝ → ℝ} (hΛ : IsOperatorMean Λ)
    {A₁ B₁ : H₁ →ₗ[ℂ] H₁} (hA₁ : A₁.IsPositive)
    (hA₁_pos : ∀ x : H₁, x ≠ 0 → 0 < RCLike.re ⟪x, A₁ x⟫_ℂ) (hB₁ : B₁.IsPositive)
    {A₂ B₂ : H₂ →ₗ[ℂ] H₂} (hA₂ : A₂.IsPositive)
    (hA₂_pos : ∀ y : H₂, y ≠ 0 → 0 < RCLike.re ⟪y, A₂ y⟫_ℂ) (hB₂ : B₂.IsPositive)
    {T : H₁ →ₗ[ℂ] H₂} {c : ℝ} (hc : 0 ≤ c)
    (hAT : T.adjoint ∘ₗ A₂ ∘ₗ T ≤ (c : ℂ) • A₁)
    (hBT : T.adjoint ∘ₗ B₂ ∘ₗ T ≤ (c : ℂ) • B₁) :
    T.adjoint ∘ₗ LinearMap.operatorMean Λ A₂ B₂ ∘ₗ T ≤
      (c : ℂ) • LinearMap.operatorMean Λ A₁ B₁ := by
  let b₁ := stdOrthonormalBasis ℂ H₁; let b₂ := stdOrthonormalBasis ℂ H₂
  let MA₁ := LinearMap.toMatrix b₁.toBasis b₁.toBasis A₁
  let MB₁ := LinearMap.toMatrix b₁.toBasis b₁.toBasis B₁
  let MA₂ := LinearMap.toMatrix b₂.toBasis b₂.toBasis A₂
  let MB₂ := LinearMap.toMatrix b₂.toBasis b₂.toBasis B₂
  let MT := LinearMap.toMatrix b₁.toBasis b₂.toBasis T
  have hMA₁ : MA₁.PosDef := posDef_toMatrix_of_re_inner_pos b₁ hA₁ hA₁_pos
  have hMB₁ : MB₁.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b₁).mpr hB₁
  have hMA₂ : MA₂.PosDef := posDef_toMatrix_of_re_inner_pos b₂ hA₂ hA₂_pos
  have hMB₂ : MB₂.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b₂).mpr hB₂
  have hle_iff : ∀ P Q : H₁ →ₗ[ℂ] H₁, P ≤ Q ↔
      LinearMap.toMatrix b₁.toBasis b₁.toBasis P ≤ LinearMap.toMatrix b₁.toBasis b₁.toBasis Q :=
    fun P Q ↦ by rw [LinearMap.le_def, Matrix.le_iff, ← map_sub, LinearMap.posSemidef_toMatrix_iff]
  have hAT_mat : MTᴴ * MA₂ * MT ≤ c • MA₁ := by
    rw [hle_iff, toMatrix_adjoint_comp_comp b₁ b₂ T A₂, map_smul, Complex.coe_smul] at hAT
    exact hAT
  have hBT_mat : MTᴴ * MB₂ * MT ≤ c • MB₁ := by
    rw [hle_iff, toMatrix_adjoint_comp_comp b₁ b₂ T B₂, map_smul, Complex.coe_smul] at hBT
    exact hBT
  have hinterp := hΛ.donoghue_interpolation hMA₁ hMB₁ hMA₂ hMB₂ hc hAT_mat hBT_mat
  rw [hle_iff, toMatrix_adjoint_comp_comp b₁ b₂ T _,
    toMatrix_operatorMean_eq b₂ Λ hA₂ hMA₂ hB₂, map_smul,
    toMatrix_operatorMean_eq b₁ Λ hA₁ hMA₁ hB₁, Complex.coe_smul]
  exact hinterp

/-! ### Concrete Operator Mean Witnesses -/

/-- The left-trivial mean `Λ(s, t) = s` is an operator mean function. -/
theorem isOperatorMean_leftTrivial : IsOperatorMean (fun s _ ↦ s) :=
  ⟨continuous_fst.continuousOn, fun _ hs _ _ ↦ hs,
    fun _ ↦ 1, isOperatorMonotoneOnPos_const 1, fun _ _ ↦ zero_lt_one, rfl,
    fun s _ _ _ ↦ (mul_one s).symm⟩

/-- The right-trivial mean `Λ(s, t) = t` is an operator mean function. -/
theorem isOperatorMean_rightTrivial : IsOperatorMean (fun _ t ↦ t) :=
  ⟨continuous_snd.continuousOn, fun _ _ _ ht ↦ ht,
    id, isOperatorMonotoneOnPos_id, fun _ ht ↦ ht, rfl,
    fun _ hs _ _ ↦ (mul_div_cancel₀ _ hs.ne').symm⟩

/-- Every affine combination `Λ(s, t) = α * s + (1 - α) * t` (`α ∈ [0, 1]`) is an operator mean.
-/
theorem isOperatorMean_affine {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsOperatorMean (fun s t ↦ α * s + (1 - α) * t) := by
  refine ⟨(continuousOn_const.mul continuous_fst.continuousOn).add
      (continuousOn_const.mul continuous_snd.continuousOn),
    fun s hs t ht ↦ add_nonneg (mul_nonneg h0 hs) (mul_nonneg (sub_nonneg.mpr h1) ht),
    fun t ↦ α + (1 - α) * t,
    (isOperatorMonotoneOnPos_const α).add
      (isOperatorMonotoneOnPos_id.const_mul (sub_nonneg.mpr h1)),
    fun t ht ↦ ?_, by ring, fun s hs t _ ↦ ?_⟩
  · rcases eq_or_lt_of_le h0 with rfl | hα0; · linarith
    linarith [mul_nonneg (sub_nonneg.mpr h1) ht.le]
  · field_simp [hs.ne']

/-- The arithmetic mean `Λ(s, t) = (s + t) / 2` is an operator mean function. -/
theorem isOperatorMean_arithMean : IsOperatorMean (fun s t ↦ (s + t) / 2) := by
  have h := isOperatorMean_affine (α := 1 / 2) (by norm_num) (by norm_num)
  rwa [show (fun s t : ℝ ↦ (1 / 2 : ℝ) * s + (1 - 1 / 2) * t) = fun s t ↦ (s + t) / 2 by
    ext s t; ring] at h

/-- The geometric mean `Λ(s, t) = √(s * t)` is an operator mean function. -/
theorem isOperatorMean_geomMean : IsOperatorMean (fun s t ↦ Real.sqrt (s * t)) := by
  refine ⟨(Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd)).continuousOn,
    fun _ _ _ _ ↦ Real.sqrt_nonneg _,
    Real.sqrt, isOperatorMonotone_sqrt.isOperatorMonotoneOnPos,
    fun _ ht ↦ Real.sqrt_pos.mpr ht, Real.sqrt_one, fun s hs t ht ↦ ?_⟩
  calc Real.sqrt (s * t)
      = Real.sqrt (s * s * (t / s)) := by rw [mul_assoc, mul_div_cancel₀ _ hs.ne']
    _ = Real.sqrt (s ^ 2) * Real.sqrt (t / s) := by rw [← sq, Real.sqrt_mul (sq_nonneg s)]
    _ = s * Real.sqrt (t / s) := by rw [Real.sqrt_sq hs.le]

/-- The extended classical logarithmic mean `Real.logMeanExt` is an operator mean function. -/
theorem isOperatorMean_logMeanExt : IsOperatorMean Real.logMeanExt := by
  refine ⟨Real.continuousOn_logMeanExt, fun s _ t _ ↦ Real.logMeanExt_nonneg s t,
    fun t ↦ Real.logMean 1 t, isOperatorMonotoneOnPos_logMean_one,
    fun _ ht ↦ Real.logMean_pos zero_lt_one ht, Real.logMean_self 1, fun s hs t ht ↦ ?_⟩
  rw [Real.logMeanExt_of_pos hs ht]
  have hmul := Real.logMean_mul_left hs zero_lt_one (div_pos ht hs)
  rwa [mul_one, mul_div_cancel₀ _ hs.ne'] at hmul

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

/-- Sharpness witness: `t ↦ t ^ 2` is not operator monotone on `Fin 2` PD matrices. -/
theorem not_isOperatorMonotoneOnPos_sq : ¬ IsOperatorMonotoneOnPos (fun t : ℝ ↦ t ^ 2) := by
  intro hsq
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  have hA : A.PosDef := by
    have hL : IsUnit L := by
      rw [Matrix.isUnit_iff_isUnit_det]; have hdet : L.det = 1 := by simp [L, det_fin_two]
      rw [hdet]; exact isUnit_one
    have hLL : Lᴴ * L = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, A, Matrix.mul_apply, Fin.sum_univ_two];
        norm_num
    exact hLL ▸ PosDef.conjTranspose_mul_self L (Matrix.mulVec_injective_of_isUnit hL)
  have hle : A ≤ B := by
    rw [Matrix.le_iff]
    have hsub : B - A = Matrix.vecMulVec ![1, 0] (star ![1, (0 : ℂ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.vecMulVec_apply]; norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hle)
  have h2 := hsq 2 A B hA hB hle
  rw [cfc_pow_id A 2 hA.isHermitian.isSelfAdjoint,
    cfc_pow_id B 2 hB.isHermitian.isSelfAdjoint] at h2
  have hv := (Matrix.le_iff.mp h2).re_dotProduct_nonneg ![(1 : ℂ), -2]
  have hdiff : B ^ (2 : ℕ) - A ^ (2 : ℕ) = Matrix.of ![![(3 : ℂ), 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, sq] <;> norm_num
  have hval : star ![(1 : ℂ), -2] ⬝ᵥ ((B ^ (2 : ℕ) - A ^ (2 : ℕ)) *ᵥ ![(1 : ℂ), -2]) =
      (-1 : ℂ) := by
    rw [hdiff]; simp [dotProduct, mulVec, Fin.sum_univ_two, map_ofNat]; norm_num
  rw [hval] at hv; norm_num at hv

/-- Sharpness witness: `t ↦ t ^ 2` is not operator monotone on positive semidefinite matrices. -/
theorem not_isOperatorMonotone_sq : ¬ IsOperatorMonotone (fun t : ℝ ↦ t ^ 2) :=
  fun h ↦ not_isOperatorMonotoneOnPos_sq h.isOperatorMonotoneOnPos

/-- Sharpness witness for `0 ≤ f 0` in Hansen's contraction inequality (`f = -1`, `C = 0`, `A = 1`).
-/
theorem not_conjTranspose_mul_cfc_le_of_neg_at_zero :
    let f : ℝ → ℝ := fun _ ↦ -1
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 0
    IsOperatorMonotone f ∧ ContinuousOn f (Set.Ici 0) ∧ A.PosSemidef ∧ Cᴴ * C ≤ 1 ∧
      ¬ (Cᴴ * cfc f A * C ≤ cfc f (Cᴴ * A * C)) := by
  intro f A C
  refine ⟨isOperatorMonotone_const (-1), continuousOn_const, PosSemidef.one, by simp [C], ?_⟩
  intro hle
  simp only [C, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, cfc_apply_zero,
    Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at hle
  have h0 := hle.re_dotProduct_nonneg ![(1 : ℂ), 0]
  simp [f, dotProduct, mulVec] at h0; norm_num at h0

/-- Non-vacuity witness on `Fin 2`: geometric operator mean and Donoghue interpolation on
non-diagonal positive definite `2 × 2` matrices (`A = [[2, 1], [1, 2]]`, `B = 2 • 1`) compressed by
a non-diagonal contraction `T = (1/3) • [[1, 1], [0, 1]]`. -/
theorem operatorMean_geomMean_fin_two_witness :
    let Λ : ℝ → ℝ → ℝ := fun s t ↦ Real.sqrt (s * t)
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℝ) • Matrix.of ![![1, 1], ![0, 1]]
    IsOperatorMean Λ ∧ A.PosDef ∧ B.PosDef ∧
      Tᴴ * operatorMean Λ A B * T ≤ operatorMean Λ A B := by
  intro Λ A B T
  have h1_le_A : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A := by
    rw [Matrix.le_iff]
    have hsub : A - 1 = Matrix.vecMulVec ![1, 1] (star ![1, (1 : ℂ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply] <;> norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hA : A.PosDef := by
    simpa only [add_sub_cancel] using (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).add_posSemidef
      (Matrix.le_iff.mp h1_le_A)
  have hA_le_3 : A ≤ (3 : ℝ) • 1 := by
    rw [Matrix.le_iff]
    have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        Matrix.vecMulVec ![1, -1] (star ![1, (-1 : ℂ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.vecMulVec_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosDef := (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).smul (by norm_num)
  have hTT : Tᴴ * T ≤ (1 / 3 : ℝ) • 1 := by
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    have hEE : Eᴴ * E ≤ (3 : ℝ) • 1 := by
      rw [Matrix.le_iff]
      have hstar : star ![1, (-1 : ℂ)] = ![1, (-1 : ℂ)] := by ext i; fin_cases i <;> simp
      have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Eᴴ * E =
          Matrix.vecMulVec ![1, -1] (star ![1, (-1 : ℂ)]) + diagonal ![(1 : ℂ), 0] := by
        rw [hstar]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [E, Matrix.mul_apply, Fin.sum_univ_two,
            RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> norm_num
      rw [hsub]; refine (Matrix.posSemidef_vecMulVec_self_star _).add ?_
      rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
    have hT_eq : Tᴴ * T = (1 / 9 : ℝ) • (Eᴴ * E) := by
      simp only [T, E, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; norm_num
    rw [hT_eq]
    have hsc := smul_le_smul_of_nonneg_left hEE (by norm_num : (0 : ℝ) ≤ 1 / 9)
    simpa only [smul_smul, show (1 / 9 : ℝ) * 3 = 1 / 3 by norm_num] using hsc
  have hAT : Tᴴ * A * T ≤ (1 : ℝ) • A := by
    have h1 : Tᴴ * A * T ≤ Tᴴ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * T := by
      rw [Matrix.le_iff, show Tᴴ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * T - Tᴴ * A * T =
          Tᴴ * ((3 : ℝ) • 1 - A) * T by rw [Matrix.mul_sub, Matrix.sub_mul]]
      exact (Matrix.le_iff.mp hA_le_3).conjTranspose_mul_mul_same T
    have h2 : Tᴴ * ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * T = (3 : ℝ) • (Tᴴ * T) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h3 := smul_le_smul_of_nonneg_left hTT (by norm_num : (0 : ℝ) ≤ 3)
    rw [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul] at h3
    exact (h1.trans_eq h2).trans (h3.trans (by simpa only [one_smul] using h1_le_A))
  have hBT : Tᴴ * B * T ≤ (1 : ℝ) • B := by
    have h1 : Tᴴ * B * T = (2 : ℝ) • (Tᴴ * T) := by
      simp only [B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [h1, one_smul]
    have h2 := smul_le_smul_of_nonneg_left hTT (by norm_num : (0 : ℝ) ≤ 2)
    have h3 : (2 : ℝ) • ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ B := by
      rw [smul_smul, Matrix.le_iff]
      have hsub : B - ((2 : ℝ) * (1 / 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [B]; rw [← sub_smul]; congr 1; norm_num
      rw [hsub]; exact (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).posSemidef.smul (by norm_num)
    exact h2.trans h3
  have hinterp := isOperatorMean_geomMean.donoghue_interpolation hA hB.posSemidef hA hB.posSemidef
    zero_le_one hAT hBT
  rw [one_smul] at hinterp; exact ⟨isOperatorMean_geomMean, hA, hB, hinterp⟩

end Matrix

