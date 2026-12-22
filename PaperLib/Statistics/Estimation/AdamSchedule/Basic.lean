/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Contractive

/-!
# Contractive Quantizers, Ternary Quantization, and Adam Hyperparameter Schedules

Foundational definitions and properties for finite-dictionary scaling quantizers, linearly
contractive quantization operators, coordinatewise ternary quantization in Euclidean space, and
adaptive moment (Adam) hyperparameter and step-size schedules:

- **Finite-dictionary scaling quantizers (`Statistics.IsQuantizer`)**: operators of the form
  `Q x = α x • β x` where `β` takes values in a finite dictionary `M`.
- **Linearly contractive quantizers (`Statistics.IsContractiveQuantizer`)**: operators with
  contraction parameter `0 < δ` satisfying `‖x - Q x‖ ≤ (1 - δ) * ‖x‖`, together with the upper
  bound `δ ≤ 1` on nontrivial spaces, output norm bound `‖Q x‖ ≤ (2 - δ) * ‖x‖`, non-contraction
  witnesses for `1 < δ` and the constant zero map, and a bridge to
  `Optimization.IsDetContractiveCompressor` with parameter `1 - (1 - δ) ^ 2`.
- **Coordinate `ℓ^∞` norm and ternary quantizer (`Statistics.coordInfNorm`,
  `Statistics.ternarySign`, `Statistics.ternaryQuantizer`)**: measurable coordinatewise ternary
  quantizer mapping each coordinate to `±‖x‖_∞` or `0` depending on `±‖x‖_∞ / 2`, proved to be a
  finite-dictionary scaling quantizer and `(1 - √(1 - 1 / d))`-contractive on
  `EuclideanSpace ℝ (Fin d)` for `d ≥ 1`.
- **Adam hyperparameter schedules (`Statistics.AdamSchedule`)**: admissible hyperparameter bundles
  `(α, β, θ, θ', ε)` with decaying schedules `α_t = α / √t` and `θ_t = 1 - θ / t`, ratio
  `γ = β ^ 2 / θ' ∈ [0, 1)`, cutoff index `N`, and product constant `C_1` satisfying
  `C_1 * θ' ^ (t - i) ≤ ∏ j ∈ Finset.Ioc i t, θ_j`.
- **Unified step schedules (`Statistics.StepSchedule`)**: shared interface instantiated by both the
  decaying schedule `AdamSchedule.decaySchedule` (`α / √t`, `1 - θ / t`) and the constant-horizon
  schedule `AdamSchedule.constSchedule` (`α / √T`, `1 - θ / T`), together with an unconditional
  non-degenerate witness (`Statistics.exists_adamSchedule_nontrivial`).

All declarations are proved under standard Lean axioms.

## Main definitions

- `Statistics.IsQuantizer`, `Statistics.IsContractiveQuantizer`
- `Statistics.coordInfNorm`, `Statistics.ternarySign`, `Statistics.ternaryQuantizer`
- `Statistics.AdamSchedule`, `Statistics.AdamSchedule.alphaAt`, `Statistics.AdamSchedule.thetaAt`,
  `Statistics.AdamSchedule.thetaOne`, `Statistics.AdamSchedule.gamma`,
  `Statistics.AdamSchedule.cutoffN`, `Statistics.AdamSchedule.constC1`
- `Statistics.StepSchedule`, `Statistics.AdamSchedule.decaySchedule`,
  `Statistics.AdamSchedule.constSchedule`

## Main results

- `Statistics.IsContractiveQuantizer.le_one`, `Statistics.IsContractiveQuantizer.norm_apply_le`,
  `Statistics.IsContractiveQuantizer.to_isDetContractiveCompressor`,
  `Statistics.isContractiveQuantizer_id`, `Statistics.not_isContractiveQuantizer_of_one_lt`,
  `Statistics.not_isContractiveQuantizer_zero`
- `Statistics.coordInfNorm_sq_ge_norm_sq_div`, `Statistics.measurable_coordInfNorm`,
  `Statistics.isQuantizer_ternaryQuantizer`, `Statistics.measurable_ternaryQuantizer`,
  `Statistics.isContractiveQuantizer_ternaryQuantizer`
- `Statistics.AdamSchedule.alphaAt_div_sqrt_one_sub_thetaAt`,
  `Statistics.AdamSchedule.thetaAt_lt_θ'_of_le_cutoffN`,
  `Statistics.AdamSchedule.θ'_le_thetaAt_of_cutoffN_lt`,
  `Statistics.AdamSchedule.constC1_mul_θ'_pow_le_prod`,
  `Statistics.exists_adamSchedule_nontrivial`

## References

- Diederik P. Kingma and Jimmy Ba, *Adam: A Method for Stochastic Optimization*,
  International Conference on Learning Representations (ICLR) (2015).
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  ISBN 978-0-521-83378-3 (2004).
* Congliang Chen, Li Shen, Haozhi Huang, Wei Liu, *Quantized Adam with Error Feedback*,
  arXiv:2004.14180 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Statistics

/-! ### Finite-Dictionary and Contractive Quantization Operators -/

/-- A map `Q : E → E` is a finite-dictionary scaling quantizer if there exist a finite dictionary
`M : Set E`, a scaling function `α : E → ℝ`, and a selector `β : E → E` with `Set.range β ⊆ M`
such that `Q x = α x • β x` for all `x`. -/
@[expose]
def IsQuantizer {E : Type*} [SMul ℝ E] (Q : E → E) : Prop :=
  ∃ (M : Set E) (α : E → ℝ) (β : E → E), M.Finite ∧ Set.range β ⊆ M ∧ ∀ x, Q x = α x • β x

/-- Definitional unfolding of `Statistics.IsQuantizer`. -/
theorem isQuantizer_def {E : Type*} [SMul ℝ E] (Q : E → E) :
    IsQuantizer Q =
      (∃ (M : Set E) (α : E → ℝ) (β : E → E),
        M.Finite ∧ Set.range β ⊆ M ∧ ∀ x, Q x = α x • β x) := rfl

/-- The constant zero map `fun _ : E ↦ 0` is a quantizer. -/
theorem isQuantizer_zero {E : Type*} [Zero E] [SMulZeroClass ℝ E] :
    IsQuantizer (fun _ : E ↦ (0 : E)) :=
  ⟨{(0 : E)}, fun _ ↦ 0, fun _ ↦ 0, Set.finite_singleton 0,
    by rintro _ ⟨_, rfl⟩; simp, fun _ ↦ (smul_zero (0 : ℝ)).symm⟩

/-- A map `Q : E → E` satisfies the linear contraction condition with parameter `δ` if `0 < δ` and
`‖x - Q x‖ ≤ (1 - δ) * ‖x‖` for all `x : E`. Note that this predicate captures only the norm
contraction property (independent of `IsQuantizer`); see `to_isDetContractiveCompressor` for the
relation to `Optimization.IsDetContractiveCompressor`. -/
@[expose]
def IsContractiveQuantizer {E : Type*} [SeminormedAddCommGroup E] (Q : E → E) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖

/-- Definitional unfolding of `Statistics.IsContractiveQuantizer`. -/
theorem isContractiveQuantizer_def {E : Type*} [SeminormedAddCommGroup E] (Q : E → E) (δ : ℝ) :
    IsContractiveQuantizer Q δ = (0 < δ ∧ ∀ x, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖) := rfl

/-- Characterization of `Statistics.IsContractiveQuantizer` by positivity of `δ` and the
pointwise linear contraction inequality. -/
theorem isContractiveQuantizer_iff {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ} :
    IsContractiveQuantizer Q δ ↔ 0 < δ ∧ ∀ x, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ := Iff.rfl

namespace IsContractiveQuantizer

/-- Strict positivity of the contraction parameter `δ`. -/
theorem pos {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) : 0 < δ := h.1

/-- Pointwise contraction bound `‖x - Q x‖ ≤ (1 - δ) * ‖x‖`. -/
theorem apply {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) (x : E) : ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ := h.2 x

/-- On any nontrivial normed space, the contraction parameter satisfies `δ ≤ 1`. -/
theorem le_one {E : Type*} [NormedAddCommGroup E] [Nontrivial E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) : δ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnn : 0 ≤ (1 - δ) * ‖x‖ := (norm_nonneg _).trans (h.apply x)
  linarith [nonneg_of_mul_nonneg_left hnn hpos]

/-- Upper bound on the quantized output norm: `‖Q x‖ ≤ (2 - δ) * ‖x‖`. -/
theorem norm_apply_le {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) (x : E) : ‖Q x‖ ≤ (2 - δ) * ‖x‖ := by
  have htri : ‖Q x‖ ≤ ‖x - Q x‖ + ‖x‖ := by
    calc ‖Q x‖ = ‖x - (x - Q x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - Q x‖ := norm_sub_le _ _
      _ = ‖x - Q x‖ + ‖x‖ := add_comm _ _
  linarith [h.apply x]

/-- Bridge from linear contractive quantizers with parameter `δ` to
`Optimization.IsDetContractiveCompressor` with parameter `1 - (1 - δ) ^ 2`. -/
theorem to_isDetContractiveCompressor {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) :
    Optimization.IsDetContractiveCompressor Q (1 - (1 - δ) ^ 2) := by
  intro u
  rw [norm_sub_rev]
  have h1 : 0 ≤ ‖u - Q u‖ := norm_nonneg _
  have h2 := sq_le_sq' (by linarith [h.apply u]) (h.apply u)
  nlinarith [norm_nonneg u]

end IsContractiveQuantizer

/-- The identity map is a `1`-contractive quantizer. -/
theorem isContractiveQuantizer_id {E : Type*} [SeminormedAddCommGroup E] :
    IsContractiveQuantizer (id : E → E) 1 :=
  ⟨by norm_num, fun x ↦ by simp⟩

/-- No operator on a nontrivial normed space is a contractive quantizer for `1 < δ`. -/
theorem not_isContractiveQuantizer_of_one_lt {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    (Q : E → E) {δ : ℝ} (hδ : 1 < δ) : ¬ IsContractiveQuantizer Q δ :=
  fun hQ ↦ not_le_of_gt hδ hQ.le_one

/-- The constant zero map is never a contractive quantizer on a nontrivial normed space. -/
theorem not_isContractiveQuantizer_zero {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {δ : ℝ} : ¬ IsContractiveQuantizer (fun _ : E ↦ (0 : E)) δ := by
  intro hQ
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : ‖x‖ ≤ (1 - δ) * ‖x‖ := by simpa using hQ.apply x
  have hlt : (1 - δ) * ‖x‖ < 1 * ‖x‖ := mul_lt_mul_of_pos_right (by linarith [hQ.pos]) hpos
  linarith

/-! ### Coordinate `ℓ^∞` Norm and Ternary Quantizer -/

/-- Coordinate `ℓ^∞` norm on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def coordInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin d ↦ |x i|)

/-- Definitional unfolding of `Statistics.coordInfNorm`. -/
theorem coordInfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordInfNorm x = Finset.univ.fold max 0 (fun i : Fin d ↦ |x i|) := rfl

/-- Nonnegativity of `Statistics.coordInfNorm`. -/
theorem coordInfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ coordInfNorm x := by
  classical
  rw [coordInfNorm_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every coordinate magnitude is bounded above by `Statistics.coordInfNorm`. -/
theorem abs_apply_le_coordInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ coordInfNorm x := by
  classical
  rw [coordInfNorm_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- In nonempty dimension `d ≥ 1`, some coordinate attains `Statistics.coordInfNorm`. -/
theorem exists_abs_eq_coordInfNorm {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, |x i| = coordInfNorm x := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |x j|) hne
  have hfold : coordInfNorm x ≤ |x i| := by
    rw [coordInfNorm_def]
    refine (Finset.fold_max_le (c := |x i|)).2 ⟨abs_nonneg _, fun j _ ↦ hi j (Finset.mem_univ j)⟩
  exact ⟨i, le_antisymm (abs_apply_le_coordInfNorm x i) hfold⟩

/-- Lower bound relating the squared `ℓ^∞` norm and the squared Euclidean norm:
`‖x‖ ^ 2 / d ≤ (coordInfNorm x) ^ 2`. -/
theorem coordInfNorm_sq_ge_norm_sq_div {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 / (d : ℝ) ≤ (coordInfNorm x) ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [div_le_iff₀ hd, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (x i) ^ 2
      ≤ ∑ _i : Fin d, (coordInfNorm x) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_coordInfNorm x i) 2
    _ = (coordInfNorm x) ^ 2 * (d : ℝ) := by simp [mul_comm]

/-- Borel measurability of `Statistics.coordInfNorm`. -/
theorem measurable_coordInfNorm {d : ℕ} :
    Measurable (coordInfNorm (d := d)) := by
  classical
  have hfold : ∀ s : Finset (Fin d),
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ s.fold max (0 : ℝ) (fun i ↦ |x i|)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      simp only [Finset.fold_insert has]
      have ha : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x a|) :=
        continuous_abs.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
      exact ha.max ih
  have hfun : (coordInfNorm (d := d)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Finset.univ.fold max (0 : ℝ) (fun i ↦ |x i|) :=
    funext coordInfNorm_def
  rw [hfun]
  exact hfold Finset.univ

/-- Coordinatewise ternary sign selector mapping each coordinate to `1` above `‖x‖_∞ / 2`,
`-1` below `-‖x‖_∞ / 2`, and `0` on `[-‖x‖_∞ / 2, ‖x‖_∞ / 2]`. -/
@[expose]
def ternarySign {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if coordInfNorm x / 2 < x i then 1
    else if x i < -(coordInfNorm x / 2) then -1
    else 0

/-- Coordinate evaluation of `Statistics.ternarySign`. -/
theorem ternarySign_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ternarySign x i =
      if coordInfNorm x / 2 < x i then 1
      else if x i < -(coordInfNorm x / 2) then -1
      else 0 := rfl

/-- Coordinatewise ternary quantization operator `Q x = ‖x‖_∞ • ternarySign x` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def ternaryQuantizer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  coordInfNorm x • ternarySign x

/-- Definitional unfolding of `Statistics.ternaryQuantizer`. -/
theorem ternaryQuantizer_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ternaryQuantizer x = coordInfNorm x • ternarySign x := rfl

/-- Coordinate evaluation of `Statistics.ternaryQuantizer`. -/
theorem ternaryQuantizer_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ternaryQuantizer x i =
      if coordInfNorm x / 2 < x i then coordInfNorm x
      else if x i < -(coordInfNorm x / 2) then -coordInfNorm x
      else 0 := by
  simp only [ternaryQuantizer_def, PiLp.smul_apply, smul_eq_mul, ternarySign_apply]
  split_ifs <;> ring

/-- `Statistics.ternaryQuantizer` is a finite-dictionary scaling quantizer with dictionary
`{-1, 0, 1} ^ d`. -/
theorem isQuantizer_ternaryQuantizer {d : ℕ} :
    IsQuantizer (ternaryQuantizer (d := d)) := by
  let M : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∀ i : Fin d, v i = -1 ∨ v i = 0 ∨ v i = 1}
  have hMfin : M.Finite := by
    let f : (Fin d → ({-1, 0, 1} : Set ℝ)) → EuclideanSpace ℝ (Fin d) :=
      fun g ↦ WithLp.toLp 2 fun i ↦ (g i).val
    have hsub : M ⊆ Set.range f := by
      intro v hv
      refine ⟨fun i ↦ ⟨v i, ?_⟩, ?_⟩
      · simpa using hv i
      · ext i; rfl
    have hfin : Finite ({-1, 0, 1} : Set ℝ) :=
      Set.Finite.to_subtype (by simp : ({-1, 0, 1} : Set ℝ).Finite)
    exact (Set.finite_range f).subset hsub
  refine ⟨M, coordInfNorm, ternarySign, hMfin, ?_, fun x ↦ rfl⟩
  rintro _ ⟨x, rfl⟩ i
  rw [ternarySign_apply]
  split_ifs <;> simp

/-- Borel measurability of `Statistics.ternaryQuantizer`. -/
theorem measurable_ternaryQuantizer {d : ℕ} :
    Measurable (ternaryQuantizer (d := d)) := by
  have hm_coord : ∀ i : Fin d,
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ternaryQuantizer x i) := by
    intro i
    have hx : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ coordInfNorm x / 2) :=
      measurable_coordInfNorm.div_const 2
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | coordInfNorm x / 2 < x i} :=
      measurableSet_lt hm hx
    have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i < -(coordInfNorm x / 2)} :=
      measurableSet_lt hx hm.neg
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ternaryQuantizer x i) =
        fun x ↦ if coordInfNorm x / 2 < x i then coordInfNorm x
          else if x i < -(coordInfNorm x / 2) then -coordInfNorm x else 0 := by
      ext x; exact ternaryQuantizer_apply x i
    rw [hfun]
    exact Measurable.ite h1 measurable_coordInfNorm
      (Measurable.ite h2 measurable_coordInfNorm.neg measurable_const)
  have hpi : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ ternaryQuantizer x i) :=
    measurable_pi_iff.mpr hm_coord
  exact (WithLp.measurable_toLp 2 (∀ _ : Fin d, ℝ)).comp hpi

private lemma ternaryQuantizer_zero {d : ℕ} :
    ternaryQuantizer (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  rw [ternaryQuantizer_apply]
  have hc0 : coordInfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [coordInfNorm_def]
    exact le_antisymm
      ((Finset.fold_max_le (c := (0 : ℝ))).2 ⟨le_rfl, fun _ _ ↦ by simp⟩)
      (coordInfNorm_nonneg 0)
  simp [hc0]

private lemma ternaryQuantizer_coord_sub_sq_le {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (x j - ternaryQuantizer x j) ^ 2 ≤ (x j) ^ 2 := by
  rw [ternaryQuantizer_apply]
  have hbd : |x j| ≤ coordInfNorm x := abs_apply_le_coordInfNorm x j
  split_ifs with h1 h2
  · nlinarith [abs_le.mp hbd]
  · nlinarith [abs_le.mp hbd]
  · simp

/-- On `EuclideanSpace ℝ (Fin d)` with `d ≥ 1`, `Statistics.ternaryQuantizer` is a linearly
contractive quantizer with parameter `δ = 1 - √(1 - 1 / d) > 0`. -/
theorem isContractiveQuantizer_ternaryQuantizer {d : ℕ} [NeZero d] :
    IsContractiveQuantizer (ternaryQuantizer (d := d)) (1 - Real.sqrt (1 - (1 : ℝ) / d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hsub_lt : 1 - (1 : ℝ) / d < 1 := sub_lt_self 1 (one_div_pos.mpr hd_pos)
  have hsub_nonneg : 0 ≤ 1 - (1 : ℝ) / d := by
    rw [sub_nonneg, div_le_one hd_pos]
    exact hd_ge_one
  refine ⟨sub_pos.mpr ((Real.sqrt_lt hsub_nonneg zero_le_one).mpr (by rw [one_pow]; exact hsub_lt)),
    fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ternaryQuantizer_zero]
  -- Step 1: Identify a coordinate `i₀` attaining `coordInfNorm x > 0`, where the error vanishes.
  obtain ⟨i₀, hi₀⟩ := exists_abs_eq_coordInfNorm x
  have hcoord_pos : 0 < coordInfNorm x := by
    rw [← hi₀]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by ext j; exact h j)
    exact (abs_pos.mpr hj).trans_le (hi₀ ▸ abs_apply_le_coordInfNorm x j)
  have hi₀_zero : x i₀ - ternaryQuantizer x i₀ = 0 := by
    rw [ternaryQuantizer_apply]
    rcases le_or_gt 0 (x i₀) with hge | hlt
    · have hval : x i₀ = coordInfNorm x := by simpa [abs_of_nonneg hge] using hi₀
      have hgt : coordInfNorm x / 2 < x i₀ := by linarith
      split_ifs; linarith
    · have hval : x i₀ = -coordInfNorm x := by
        have := hi₀; rw [abs_of_neg hlt] at this; linarith
      have hn1 : ¬ (coordInfNorm x / 2 < x i₀) := by linarith
      have hn2 : x i₀ < -(coordInfNorm x / 2) := by linarith
      split_ifs; linarith
  -- Step 2: Bound the squared Euclidean error via `coordInfNorm_sq_ge_norm_sq_div`.
  have hsq : ‖x - ternaryQuantizer x‖ ^ 2 ≤ (1 - (1 : ℝ) / d) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ j : Fin d, (x j - ternaryQuantizer x j) ^ 2 ≤
        ∑ j : Fin d, (x j) ^ 2 - (coordInfNorm x) ^ 2 := by
      have hsplit : ∑ j : Fin d, (x j - ternaryQuantizer x j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i₀, (x j - ternaryQuantizer x j) ^ 2 +
            (x i₀ - ternaryQuantizer x i₀) ^ 2 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i₀)).symm
      have hsplit2 : ∑ j : Fin d, (x j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2 + (x i₀) ^ 2 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i₀)).symm
      rw [hsplit, hi₀_zero, sq, mul_zero, add_zero, hsplit2]
      have herase : ∑ j ∈ Finset.univ.erase i₀, (x j - ternaryQuantizer x j) ^ 2 ≤
          ∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ ternaryQuantizer_coord_sub_sq_le x j
      have hi₀sq : (x i₀) ^ 2 = (coordInfNorm x) ^ 2 := by rw [← sq_abs, hi₀]
      linarith
    have hnorms : (coordInfNorm x) ^ 2 ≥ ‖x‖ ^ 2 / (d : ℝ) :=
      coordInfNorm_sq_ge_norm_sq_div x
    rw [← EuclideanSpace.real_norm_sq_eq] at hsum
    have hsum' : ∑ j : Fin d, ((x - ternaryQuantizer x) j) ^ 2 ≤
        ‖x‖ ^ 2 - (coordInfNorm x) ^ 2 := by
      simpa [PiLp.sub_apply] using hsum
    calc ∑ j : Fin d, ((x - ternaryQuantizer x) j) ^ 2
        ≤ ‖x‖ ^ 2 - (coordInfNorm x) ^ 2 := hsum'
      _ ≤ ‖x‖ ^ 2 - ‖x‖ ^ 2 / (d : ℝ) := sub_le_sub_left hnorms _
      _ = (1 - (1 : ℝ) / d) * ‖x‖ ^ 2 := by ring
  -- Step 3: Take nonnegative square roots to recover the linear contraction bound.
  have hsqrt : ‖x - ternaryQuantizer x‖ ≤ Real.sqrt (1 - (1 : ℝ) / d) * ‖x‖ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hsub_nonneg,
      Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  simpa [sub_sub_cancel] using hsqrt

/-! ### Adam Hyperparameter Schedule -/

/-- Hyperparameter bundle for adaptive moment (Adam) schedules with step size `α > 0`, momentum
bound `β ∈ [0, 1)`, second-moment decay parameter `θ ∈ (0, 1)`, comparison threshold
`θ' ∈ (β ^ 2, 1)`, and numerical stability offset `ε > 0`. -/
@[ext]
structure AdamSchedule where
  /-- Base step size `α > 0`. -/
  α : ℝ
  /-- Momentum upper bound `β ∈ [0, 1)`. -/
  β : ℝ
  /-- Second-moment decay rate parameter `θ ∈ (0, 1)` (`θ_t = 1 - θ / t`). -/
  θ : ℝ
  /-- Comparison decay threshold `θ' ∈ (β ^ 2, 1)`. -/
  θ' : ℝ
  /-- Numerical stability offset `ε > 0`. -/
  ε : ℝ
  /-- Strict positivity `0 < α`. -/
  α_pos : 0 < α
  /-- Nonnegativity `0 ≤ β`. -/
  β_nonneg : 0 ≤ β
  /-- Strict upper bound `β < 1`. -/
  β_lt_one : β < 1
  /-- Strict positivity `0 < θ`. -/
  θ_pos : 0 < θ
  /-- Strict upper bound `θ < 1`. -/
  θ_lt_one : θ < 1
  /-- Threshold condition `β ^ 2 < θ'`. -/
  θ'_gt_sq : β ^ 2 < θ'
  /-- Strict upper bound `θ' < 1`. -/
  θ'_lt_one : θ' < 1
  /-- Strict positivity `0 < ε`. -/
  ε_pos : 0 < ε

namespace AdamSchedule

/-- Decaying learning rate `α_t = α / √t`. -/
@[expose]
def alphaAt (cfg : AdamSchedule) (t : ℕ) : ℝ :=
  cfg.α / Real.sqrt t

/-- Definitional unfolding of `Statistics.AdamSchedule.alphaAt`. -/
theorem alphaAt_def (cfg : AdamSchedule) (t : ℕ) :
    cfg.alphaAt t = cfg.α / Real.sqrt t := rfl

/-- Positivity of `cfg.alphaAt t` for `1 ≤ t`. -/
theorem alphaAt_pos (cfg : AdamSchedule) {t : ℕ} (ht : 1 ≤ t) : 0 < cfg.alphaAt t :=
  div_pos cfg.α_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))

/-- Antitonicity of `cfg.alphaAt` on `1 ≤ i ≤ t`. -/
theorem alphaAt_antitone (cfg : AdamSchedule) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    cfg.alphaAt t ≤ cfg.alphaAt i := by
  apply div_le_div_of_nonneg_left cfg.α_pos.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi))
  exact Real.sqrt_le_sqrt (by exact_mod_cast hit)

/-- Second-moment exponential moving average parameter `θ_t = 1 - θ / t`. -/
@[expose]
def thetaAt (cfg : AdamSchedule) (t : ℕ) : ℝ :=
  1 - cfg.θ / t

/-- Definitional unfolding of `Statistics.AdamSchedule.thetaAt`. -/
theorem thetaAt_def (cfg : AdamSchedule) (t : ℕ) :
    cfg.thetaAt t = 1 - cfg.θ / t := rfl

/-- Initial value `θ_1 = 1 - θ`. -/
@[expose]
def thetaOne (cfg : AdamSchedule) : ℝ :=
  1 - cfg.θ

/-- Definitional unfolding of `Statistics.AdamSchedule.thetaOne`. -/
theorem thetaOne_def (cfg : AdamSchedule) : cfg.thetaOne = 1 - cfg.θ := rfl

/-- Evaluation of `cfg.thetaAt` at `t = 1`. -/
@[simp]
theorem thetaAt_one (cfg : AdamSchedule) : cfg.thetaAt 1 = cfg.thetaOne := by
  simp [thetaAt, thetaOne]

/-- Positivity of `cfg.thetaOne`. -/
theorem thetaOne_pos (cfg : AdamSchedule) : 0 < cfg.thetaOne :=
  sub_pos.mpr cfg.θ_lt_one

/-- Strict upper bound `cfg.thetaOne < 1`. -/
theorem thetaOne_lt_one (cfg : AdamSchedule) : cfg.thetaOne < 1 :=
  sub_lt_self 1 cfg.θ_pos

/-- Lower bound `cfg.thetaOne ≤ cfg.thetaAt t` for `1 ≤ t`. -/
theorem thetaOne_le_thetaAt (cfg : AdamSchedule) {t : ℕ} (ht : 1 ≤ t) :
    cfg.thetaOne ≤ cfg.thetaAt t := by
  rw [thetaOne, thetaAt]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  linarith [div_le_self cfg.θ_pos.le ht']

/-- Positivity of `cfg.thetaAt t` for `1 ≤ t`. -/
theorem thetaAt_pos (cfg : AdamSchedule) {t : ℕ} (ht : 1 ≤ t) : 0 < cfg.thetaAt t :=
  cfg.thetaOne_pos.trans_le (cfg.thetaOne_le_thetaAt ht)

/-- Strict upper bound `cfg.thetaAt t < 1` for `1 ≤ t`. -/
theorem thetaAt_lt_one (cfg : AdamSchedule) {t : ℕ} (ht : 1 ≤ t) : cfg.thetaAt t < 1 := by
  rw [thetaAt]
  exact sub_lt_self 1 (div_pos cfg.θ_pos (Nat.cast_pos.mpr ht))

/-- Monotonicity of `cfg.thetaAt` on `1 ≤ i ≤ t`. -/
theorem thetaAt_mono (cfg : AdamSchedule) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    cfg.thetaAt i ≤ cfg.thetaAt t := by
  rw [thetaAt, thetaAt]
  have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hit' : (i : ℝ) ≤ t := by exact_mod_cast hit
  linarith [div_le_div_of_nonneg_left cfg.θ_pos.le hi' hit']

/-- Complement identity `1 - cfg.thetaAt t = cfg.θ / t`. -/
theorem one_sub_thetaAt (cfg : AdamSchedule) (t : ℕ) :
    1 - cfg.thetaAt t = cfg.θ / t := by
  rw [thetaAt]; ring

/-- Step-size ratio invariance `cfg.alphaAt t / √(1 - cfg.thetaAt t) = cfg.α / √cfg.θ` for
`1 ≤ t`. -/
theorem alphaAt_div_sqrt_one_sub_thetaAt (cfg : AdamSchedule) {t : ℕ} (ht : 1 ≤ t) :
    cfg.alphaAt t / Real.sqrt (1 - cfg.thetaAt t) = cfg.α / Real.sqrt cfg.θ := by
  rw [alphaAt, one_sub_thetaAt cfg t]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [Real.sqrt_div cfg.θ_pos.le]
  have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  field_simp

/-- Strict positivity of `cfg.θ'`. -/
theorem θ'_pos (cfg : AdamSchedule) : 0 < cfg.θ' :=
  (sq_nonneg cfg.β).trans_lt cfg.θ'_gt_sq

/-- Ratio `γ = β ^ 2 / θ' ∈ [0, 1)`. -/
@[expose]
def gamma (cfg : AdamSchedule) : ℝ :=
  cfg.β ^ 2 / cfg.θ'

/-- Definitional unfolding of `Statistics.AdamSchedule.gamma`. -/
theorem gamma_def (cfg : AdamSchedule) : cfg.gamma = cfg.β ^ 2 / cfg.θ' := rfl

/-- Nonnegativity of `cfg.gamma`. -/
theorem gamma_nonneg (cfg : AdamSchedule) : 0 ≤ cfg.gamma :=
  div_nonneg (sq_nonneg _) cfg.θ'_pos.le

/-- Strict upper bound `cfg.gamma < 1`. -/
theorem gamma_lt_one (cfg : AdamSchedule) : cfg.gamma < 1 := by
  rw [gamma, div_lt_one cfg.θ'_pos]
  exact cfg.θ'_gt_sq

/-- Strict positivity of `1 - cfg.gamma`. -/
theorem one_sub_gamma_pos (cfg : AdamSchedule) : 0 < 1 - cfg.gamma :=
  sub_pos.mpr cfg.gamma_lt_one

/-- Strict upper bound `√cfg.gamma < 1`. -/
theorem sqrt_gamma_lt_one (cfg : AdamSchedule) : Real.sqrt cfg.gamma < 1 :=
  (Real.sqrt_lt cfg.gamma_nonneg zero_le_one).mpr (by simpa using cfg.gamma_lt_one)

/-- Strict positivity of `1 - √cfg.gamma`. -/
theorem one_sub_sqrt_gamma_pos (cfg : AdamSchedule) : 0 < 1 - Real.sqrt cfg.gamma :=
  sub_pos.mpr cfg.sqrt_gamma_lt_one

/-- Cutoff index `N = max {j ≥ 1 | θ_j < θ'}` (with `0` when the set is empty). -/
@[expose]
def cutoffN (cfg : AdamSchedule) : ℕ :=
  ⌈cfg.θ / (1 - cfg.θ')⌉₊ - 1

/-- Definitional unfolding of `Statistics.AdamSchedule.cutoffN`. -/
theorem cutoffN_def (cfg : AdamSchedule) :
    cfg.cutoffN = ⌈cfg.θ / (1 - cfg.θ')⌉₊ - 1 := rfl

/-- Below and at `cfg.cutoffN`, `cfg.thetaAt j < cfg.θ'` for `1 ≤ j`. -/
theorem thetaAt_lt_θ'_of_le_cutoffN (cfg : AdamSchedule) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ cfg.cutoffN) : cfg.thetaAt j < cfg.θ' := by
  have hxpos : 0 < cfg.θ / (1 - cfg.θ') := div_pos cfg.θ_pos (sub_pos.mpr cfg.θ'_lt_one)
  have hceil_pos : 1 ≤ ⌈cfg.θ / (1 - cfg.θ')⌉₊ := Nat.ceil_pos.mpr hxpos
  rw [cutoffN_def] at hjN
  have hj_lt : (j : ℝ) < cfg.θ / (1 - cfg.θ') := by
    have h1 : (j : ℝ) ≤ (⌈cfg.θ / (1 - cfg.θ')⌉₊ : ℝ) - 1 := by
      have : j + 1 ≤ ⌈cfg.θ / (1 - cfg.θ')⌉₊ := by omega
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ⌈cfg.θ / (1 - cfg.θ')⌉₊ := by exact_mod_cast this
      push_cast at hcast
      linarith
    linarith [Nat.ceil_lt_add_one hxpos.le]
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  rw [thetaAt, sub_lt_comm, lt_div_iff₀ hjpos]
  rw [lt_div_iff₀ (sub_pos.mpr cfg.θ'_lt_one), mul_comm] at hj_lt
  exact hj_lt

/-- Strictly beyond `cfg.cutoffN`, `cfg.θ' ≤ cfg.thetaAt j`. -/
theorem θ'_le_thetaAt_of_cutoffN_lt (cfg : AdamSchedule) {j : ℕ}
    (hjN : cfg.cutoffN < j) : cfg.θ' ≤ cfg.thetaAt j := by
  have hxpos : 0 < cfg.θ / (1 - cfg.θ') := div_pos cfg.θ_pos (sub_pos.mpr cfg.θ'_lt_one)
  rw [cutoffN_def] at hjN
  have hj_ge : cfg.θ / (1 - cfg.θ') ≤ j := by
    have h1 : ⌈cfg.θ / (1 - cfg.θ')⌉₊ ≤ j := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hjpos : (0 : ℝ) < j := hxpos.trans_le hj_ge
  rw [thetaAt, le_sub_comm, div_le_iff₀ hjpos]
  rw [div_le_iff₀ (sub_pos.mpr cfg.θ'_lt_one), mul_comm] at hj_ge
  exact hj_ge

/-- Product ratio constant `C_1 = ∏ j ∈ Finset.Icc 1 cfg.cutoffN, cfg.thetaAt j / cfg.θ'`. -/
@[expose]
def constC1 (cfg : AdamSchedule) : ℝ :=
  ∏ j ∈ Finset.Icc 1 cfg.cutoffN, cfg.thetaAt j / cfg.θ'

/-- Definitional unfolding of `Statistics.AdamSchedule.constC1`. -/
theorem constC1_def (cfg : AdamSchedule) :
    cfg.constC1 = ∏ j ∈ Finset.Icc 1 cfg.cutoffN, cfg.thetaAt j / cfg.θ' := rfl

/-- Strict positivity of `cfg.constC1`. -/
theorem constC1_pos (cfg : AdamSchedule) : 0 < cfg.constC1 := by
  rw [constC1]
  refine Finset.prod_pos fun j hj ↦ ?_
  exact div_pos (cfg.thetaAt_pos (Finset.mem_Icc.mp hj).1) cfg.θ'_pos

private lemma prod_thetaAt_div_θ'_le_one (cfg : AdamSchedule) {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 cfg.cutoffN) :
    ∏ j ∈ s, cfg.thetaAt j / cfg.θ' ≤ 1 := by
  refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · exact (div_pos (cfg.thetaAt_pos (Finset.mem_Icc.mp (hs hj)).1) cfg.θ'_pos).le
  · rw [div_le_one cfg.θ'_pos]
    have hj' := Finset.mem_Icc.mp (hs hj)
    exact (cfg.thetaAt_lt_θ'_of_le_cutoffN hj'.1 hj'.2).le

/-- Upper bound `cfg.constC1 ≤ 1`. -/
theorem constC1_le_one (cfg : AdamSchedule) : cfg.constC1 ≤ 1 := by
  rw [constC1]
  exact prod_thetaAt_div_θ'_le_one cfg Finset.Subset.rfl

/-- Exponential comparison bound `cfg.constC1 * cfg.θ' ^ (t - i) ≤ ∏ j ∈ Ioc i t, θ_j` for
all `1 ≤ i`. -/
theorem constC1_mul_θ'_pow_le_prod (cfg : AdamSchedule) {i t : ℕ} (hi : 1 ≤ i) :
    cfg.constC1 * cfg.θ' ^ (t - i) ≤ ∏ j ∈ Finset.Ioc i t, cfg.thetaAt j := by
  have hdiv : ∏ j ∈ Finset.Ioc i t, (cfg.thetaAt j / cfg.θ') =
      (∏ j ∈ Finset.Ioc i t, cfg.thetaAt j) / cfg.θ' ^ (t - i) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ioc]
  have hge : cfg.constC1 ≤ ∏ j ∈ Finset.Ioc i t, (cfg.thetaAt j / cfg.θ') := by
    classical
    let A := Finset.Ioc i t ∩ Finset.Icc 1 cfg.cutoffN
    let B := Finset.Ioc i t \ Finset.Icc 1 cfg.cutoffN
    have hsplit : ∏ j ∈ Finset.Ioc i t, (cfg.thetaAt j / cfg.θ') =
        (∏ j ∈ A, (cfg.thetaAt j / cfg.θ')) * (∏ j ∈ B, (cfg.thetaAt j / cfg.θ')) :=
      (Finset.prod_inter_mul_prod_sdiff (Finset.Ioc i t) (Finset.Icc 1 cfg.cutoffN) _).symm
    -- Step 1: Factors inside the cutoff `Icc 1 cutoffN` missing from `A` are in `(0, 1]`.
    have hA : cfg.constC1 ≤ ∏ j ∈ A, (cfg.thetaAt j / cfg.θ') := by
      rw [constC1]
      have hsub : A ⊆ Finset.Icc 1 cfg.cutoffN := Finset.inter_subset_right
      rw [← Finset.prod_sdiff hsub]
      have hdiff : ∏ j ∈ Finset.Icc 1 cfg.cutoffN \ A, (cfg.thetaAt j / cfg.θ') ≤ 1 :=
        prod_thetaAt_div_θ'_le_one cfg Finset.sdiff_subset
      have hA_nn : 0 ≤ ∏ j ∈ A, (cfg.thetaAt j / cfg.θ') :=
        Finset.prod_nonneg fun j hj ↦
          (div_pos (cfg.thetaAt_pos (Finset.mem_Icc.mp (hsub hj)).1) cfg.θ'_pos).le
      calc (∏ j ∈ Finset.Icc 1 cfg.cutoffN \ A, cfg.thetaAt j / cfg.θ') *
              ∏ j ∈ A, cfg.thetaAt j / cfg.θ'
          ≤ 1 * ∏ j ∈ A, cfg.thetaAt j / cfg.θ' :=
            mul_le_mul_of_nonneg_right hdiff hA_nn
        _ = ∏ j ∈ A, cfg.thetaAt j / cfg.θ' := one_mul _
    -- Step 2: Factors in `B` lie strictly above `cutoffN`, hence each ratio is at least `1`.
    have hB_ge : ∀ j ∈ B, 1 ≤ cfg.thetaAt j / cfg.θ' := by
      intro j hj
      have hj_ioc : j ∈ Finset.Ioc i t := (Finset.mem_sdiff.mp hj).1
      have hj_nmem : j ∉ Finset.Icc 1 cfg.cutoffN := (Finset.mem_sdiff.mp hj).2
      have hj1 : 1 ≤ j := hi.trans (Finset.mem_Ioc.mp hj_ioc).1.le
      have hj_gt : cfg.cutoffN < j := by
        by_contra hle
        exact hj_nmem (Finset.mem_Icc.mpr ⟨hj1, not_lt.mp hle⟩)
      rw [one_le_div cfg.θ'_pos]
      exact cfg.θ'_le_thetaAt_of_cutoffN_lt hj_gt
    have hB : 1 ≤ ∏ j ∈ B, (cfg.thetaAt j / cfg.θ') :=
      Finset.one_le_prod₀ hB_ge
    rw [hsplit]
    calc cfg.constC1 ≤ ∏ j ∈ A, (cfg.thetaAt j / cfg.θ') := hA
      _ = (∏ j ∈ A, (cfg.thetaAt j / cfg.θ')) * 1 := (mul_one _).symm
      _ ≤ (∏ j ∈ A, (cfg.thetaAt j / cfg.θ')) * (∏ j ∈ B, (cfg.thetaAt j / cfg.θ')) :=
        mul_le_mul_of_nonneg_left hB (cfg.constC1_pos.le.trans hA)
  rw [hdiv, le_div_iff₀ (pow_pos cfg.θ'_pos _)] at hge
  exact hge

end AdamSchedule

/-! ### Unified Step Schedule (Decaying and Constant-Horizon Instantiations) -/

/-- Unified schedule abstraction for adaptive moment optimization, capturing both decaying step
schedules `(α / √t, 1 - θ / t)` and constant-horizon schedules `(α / √T, 1 - θ / T)`. -/
structure StepSchedule (cfg : AdamSchedule) where
  /-- Step size sequence `α_t`. -/
  alphaSeq : ℕ → ℝ
  /-- Second-moment exponential moving average decay sequence `θ_t`. -/
  thetaSeq : ℕ → ℝ
  /-- First-moment exponential moving average decay sequence `β_t`. -/
  betaSeq : ℕ → ℝ
  /-- Strict positivity of `alphaSeq t` for `1 ≤ t`. -/
  alphaSeq_pos : ∀ t ≥ 1, 0 < alphaSeq t
  /-- Antitonicity of `alphaSeq` on `1 ≤ i ≤ t`. -/
  alphaSeq_antitone : ∀ i t, 1 ≤ i → i ≤ t → alphaSeq t ≤ alphaSeq i
  /-- Uniform lower bound `cfg.thetaOne ≤ thetaSeq t` for `1 ≤ t`. -/
  thetaSeq_ge_thetaOne : ∀ t ≥ 1, cfg.thetaOne ≤ thetaSeq t
  /-- Strict upper bound `thetaSeq t < 1` for `1 ≤ t`. -/
  thetaSeq_lt_one : ∀ t ≥ 1, thetaSeq t < 1
  /-- Monotonicity of `thetaSeq` on `1 ≤ i ≤ t`. -/
  thetaSeq_mono : ∀ i t, 1 ≤ i → i ≤ t → thetaSeq i ≤ thetaSeq t
  /-- Nonnegativity of `betaSeq t` for `1 ≤ t`. -/
  betaSeq_nonneg : ∀ t ≥ 1, 0 ≤ betaSeq t
  /-- Uniform upper bound `betaSeq t ≤ cfg.β` for `1 ≤ t`. -/
  betaSeq_le : ∀ t ≥ 1, betaSeq t ≤ cfg.β
  /-- Normalized step-size ratio bound `alphaSeq t / √(1 - thetaSeq t) ≤ cfg.α / √cfg.θ`. -/
  alpha_div_sqrt_one_sub_theta_le :
    ∀ t ≥ 1, alphaSeq t / Real.sqrt (1 - thetaSeq t) ≤ cfg.α / Real.sqrt cfg.θ
  /-- Exponential product lower bound `cfg.constC1 * cfg.θ' ^ (t - i) ≤ ∏ j ∈ Ioc i t, θ_j`. -/
  constC1_mul_θ'_pow_le_prod :
    ∀ i t, 1 ≤ i → i ≤ t → cfg.constC1 * cfg.θ' ^ (t - i) ≤ ∏ j ∈ Finset.Ioc i t, thetaSeq j

namespace StepSchedule

/-- Strict positivity of `s.thetaSeq t` for `1 ≤ t`. -/
theorem thetaSeq_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    0 < s.thetaSeq t :=
  cfg.thetaOne_pos.trans_le (s.thetaSeq_ge_thetaOne t ht)

/-- Strict positivity of `1 - s.thetaSeq t` for `1 ≤ t`. -/
theorem one_sub_thetaSeq_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    0 < 1 - s.thetaSeq t :=
  sub_pos.mpr (s.thetaSeq_lt_one t ht)

/-- Strict upper bound `s.betaSeq t < 1` for `1 ≤ t`. -/
theorem betaSeq_lt_one {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    s.betaSeq t < 1 :=
  (s.betaSeq_le t ht).trans_lt cfg.β_lt_one

/-- Strict positivity of `1 - s.betaSeq t` for `1 ≤ t`. -/
theorem one_sub_betaSeq_pos {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    0 < 1 - s.betaSeq t :=
  sub_pos.mpr (s.betaSeq_lt_one ht)

/-- Lower bound `1 - cfg.β ≤ 1 - s.betaSeq t` for `1 ≤ t`. -/
theorem one_sub_betaSeq_ge {cfg : AdamSchedule} (s : StepSchedule cfg) {t : ℕ} (ht : 1 ≤ t) :
    1 - cfg.β ≤ 1 - s.betaSeq t :=
  sub_le_sub_left (s.betaSeq_le t ht) 1

end StepSchedule

namespace AdamSchedule

/-- Standard decaying schedule with `α_t = α / √t`, `θ_t = 1 - θ / t`, and `β_t ∈ [0, β]`. -/
@[expose]
def decaySchedule (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) : StepSchedule cfg where
  alphaSeq := cfg.alphaAt
  thetaSeq := cfg.thetaAt
  betaSeq := β_seq
  alphaSeq_pos _ ht := cfg.alphaAt_pos ht
  alphaSeq_antitone _ _ hi hit := cfg.alphaAt_antitone hi hit
  thetaSeq_ge_thetaOne _ ht := cfg.thetaOne_le_thetaAt ht
  thetaSeq_lt_one _ ht := cfg.thetaAt_lt_one ht
  thetaSeq_mono _ _ hi hit := cfg.thetaAt_mono hi hit
  betaSeq_nonneg := hβ0
  betaSeq_le := hβ1
  alpha_div_sqrt_one_sub_theta_le _ ht := (cfg.alphaAt_div_sqrt_one_sub_thetaAt ht).le
  constC1_mul_θ'_pow_le_prod _ _ hi _ := cfg.constC1_mul_θ'_pow_le_prod hi

/-- Step-size projection of `Statistics.AdamSchedule.decaySchedule`. -/
@[simp]
theorem decaySchedule_alphaSeq (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.decaySchedule β_seq hβ0 hβ1).alphaSeq = cfg.alphaAt := rfl

/-- Second-moment decay projection of `Statistics.AdamSchedule.decaySchedule`. -/
@[simp]
theorem decaySchedule_thetaSeq (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.decaySchedule β_seq hβ0 hβ1).thetaSeq = cfg.thetaAt := rfl

/-- First-moment decay projection of `Statistics.AdamSchedule.decaySchedule`. -/
@[simp]
theorem decaySchedule_betaSeq (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.decaySchedule β_seq hβ0 hβ1).betaSeq = β_seq := rfl

/-- Constant-horizon schedule with `α_t = α / √T` and `θ_t = 1 - θ / T`, assuming `1 ≤ T` and
`θ' ≤ 1 - θ / T`. -/
@[expose]
def constSchedule (cfg : AdamSchedule) (T : ℕ) (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    StepSchedule cfg where
  alphaSeq _ := cfg.α / Real.sqrt T
  thetaSeq _ := 1 - cfg.θ / T
  betaSeq := β_seq
  alphaSeq_pos _ _ := div_pos cfg.α_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT1))
  alphaSeq_antitone _ _ _ _ := le_rfl
  thetaSeq_ge_thetaOne _ _ := cfg.thetaOne_le_thetaAt hT1
  thetaSeq_lt_one _ _ := cfg.thetaAt_lt_one hT1
  thetaSeq_mono _ _ _ _ := le_rfl
  betaSeq_nonneg := hβ0
  betaSeq_le := hβ1
  alpha_div_sqrt_one_sub_theta_le _ _ := by
    have heq : (cfg.α / Real.sqrt T) / Real.sqrt (1 - (1 - cfg.θ / T)) =
        cfg.α / Real.sqrt cfg.θ := by
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      rw [sub_sub_cancel, Real.sqrt_div cfg.θ_pos.le]
      have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      field_simp
    exact heq.le
  constC1_mul_θ'_pow_le_prod i t _ _ := by
    rw [Finset.prod_const, Nat.card_Ioc]
    calc cfg.constC1 * cfg.θ' ^ (t - i)
        ≤ 1 * cfg.θ' ^ (t - i) :=
          mul_le_mul_of_nonneg_right cfg.constC1_le_one (pow_nonneg cfg.θ'_pos.le _)
      _ = cfg.θ' ^ (t - i) := one_mul _
      _ ≤ (1 - cfg.θ / T) ^ (t - i) := pow_le_pow_left₀ cfg.θ'_pos.le hTθ _

/-- Step-size projection of `Statistics.AdamSchedule.constSchedule`. -/
@[simp]
theorem constSchedule_alphaSeq (cfg : AdamSchedule) (T : ℕ) (hT1 : 1 ≤ T)
    (hTθ : cfg.θ' ≤ 1 - cfg.θ / T) (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t)
    (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1).alphaSeq = fun _ ↦ cfg.α / Real.sqrt T := rfl

/-- Second-moment decay projection of `Statistics.AdamSchedule.constSchedule`. -/
@[simp]
theorem constSchedule_thetaSeq (cfg : AdamSchedule) (T : ℕ) (hT1 : 1 ≤ T)
    (hTθ : cfg.θ' ≤ 1 - cfg.θ / T) (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t)
    (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1).thetaSeq = fun _ ↦ 1 - cfg.θ / T := rfl

/-- First-moment decay projection of `Statistics.AdamSchedule.constSchedule`. -/
@[simp]
theorem constSchedule_betaSeq (cfg : AdamSchedule) (T : ℕ) (hT1 : 1 ≤ T)
    (hTθ : cfg.θ' ≤ 1 - cfg.θ / T) (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t)
    (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1).betaSeq = β_seq := rfl

end AdamSchedule

/-- Unconditional concrete non-vacuity witness for `Statistics.AdamSchedule` and
`Statistics.StepSchedule` with `α = 1 / 2`, `β = 1 / 2`, `θ = 1 / 2`, `θ' = 3 / 4`, and `ε = 1`,
yielding `cutoffN = 1`, `constC1 = 2 / 3`, and `gamma = 1 / 3`. -/
theorem exists_adamSchedule_nontrivial :
    ∃ cfg : AdamSchedule, cfg.cutoffN = 1 ∧ cfg.constC1 = 2 / 3 ∧ cfg.gamma = 1 / 3 ∧
      Nonempty (StepSchedule cfg) := by
  let cfg : AdamSchedule :=
    { α := 1 / 2
      β := 1 / 2
      θ := 1 / 2
      θ' := 3 / 4
      ε := 1
      α_pos := by norm_num
      β_nonneg := by norm_num
      β_lt_one := by norm_num
      θ_pos := by norm_num
      θ_lt_one := by norm_num
      θ'_gt_sq := by norm_num
      θ'_lt_one := by norm_num
      ε_pos := by norm_num }
  have hN : cfg.cutoffN = 1 := by
    rw [AdamSchedule.cutoffN_def]
    have hdiv : cfg.θ / (1 - cfg.θ') = (2 : ℝ) := by dsimp [cfg]; norm_num
    rw [hdiv]
    norm_num
  have hC1 : cfg.constC1 = 2 / 3 := by
    rw [AdamSchedule.constC1_def, hN, Finset.Icc_self, Finset.prod_singleton,
      AdamSchedule.thetaAt_def]
    dsimp [cfg]
    norm_num
  have hgamma : cfg.gamma = 1 / 3 := by
    rw [AdamSchedule.gamma_def]
    dsimp [cfg]
    norm_num
  have hs : StepSchedule cfg :=
    cfg.decaySchedule (fun _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by dsimp [cfg]; norm_num)
  exact ⟨cfg, hN, hC1, hgamma, ⟨hs⟩⟩

end Statistics
