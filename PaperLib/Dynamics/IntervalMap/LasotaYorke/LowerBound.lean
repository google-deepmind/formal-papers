module

public import PaperLib.Dynamics.Ergodic.Exactness

/-!
# Lasota–Mackey Lower-Bound Asymptotic Stability and Perron–Frobenius Exactness

Abstract $L^1$ Markov operators on general measure spaces, the Lasota–Mackey lower-bound
asymptotic stability theorem, and the Perron–Frobenius duality bridge to Rokhlin exactness
and uniqueness of absolutely continuous invariant probability measures:

1. **Abstract $L^1$ Markov operators (`MeasureTheory.IsMarkovOp`)**: integrability-preserving,
   a.e. linear, positivity-preserving, integral-preserving operators on `(X, μ)`, with
   congruence, monotonicity, iterate closure, and $L^1$-contraction.
2. **Lasota–Mackey lower-bound asymptotic stability**: asymptotic minorization by an integrable
   `h` with `0 < ∫ x, h x ∂μ` yields `∫ |(P^[n] u) x| ∂μ → 0` for mean-zero integrable `u`,
   $L^1$ convergence to any unit-integral fixed point, and uniqueness of fixed points up to scalar.
3. **Perron–Frobenius duality bridge**: on a $\sigma$-finite space `(X, μ)`, duality with a
   measurable map `T` and $L^1$ stability toward a nonnegative fixed probability density `fStar`
   imply uniform total-variation convergence of pushforwards, Rokhlin exactness `IsExact T ν`,
   and uniqueness of invariant probability measures `ρ ≪ μ`.
4. **Non-vacuity and separation witnesses** on `(Bool, Measure.count)`.

## Main declarations

* `MeasureTheory.IsMarkovOp`, `MeasureTheory.isMarkovOp_def`, `MeasureTheory.isMarkovOp_iff`,
  `MeasureTheory.IsMarkovOp.integrable`, `MeasureTheory.IsMarkovOp.add`,
  `MeasureTheory.IsMarkovOp.smul`, `MeasureTheory.IsMarkovOp.nonneg`,
  `MeasureTheory.IsMarkovOp.integral_eq`, `MeasureTheory.IsMarkovOp.neg`,
  `MeasureTheory.IsMarkovOp.sub`, `MeasureTheory.IsMarkovOp.mono`,
  `MeasureTheory.IsMarkovOp.congr_ae`, `MeasureTheory.isMarkovOp_id`,
  `MeasureTheory.IsMarkovOp.comp`, `MeasureTheory.IsMarkovOp.iterate`,
  `MeasureTheory.IsMarkovOp.iterate_congr_ae_fixed`, `MeasureTheory.IsMarkovOp.abs_le`,
  `MeasureTheory.IsMarkovOp.integral_abs_le`,
  `MeasureTheory.IsMarkovOp.antitone_integral_abs_iterate`.
* `MeasureTheory.IsMarkovOp.tendsto_integral_abs_iterate_zero_of_lowerBound`,
  `MeasureTheory.IsMarkovOp.tendsto_integral_abs_iterate_sub_of_fixed`,
  `MeasureTheory.IsMarkovOp.ae_eq_mul_of_fixed`.
* `MeasureTheory.IsMarkovOp.setIntegral_iterate_eq_preimage`,
  `MeasureTheory.isProbabilityMeasure_withDensity_of_nonneg_integral_eq_one`,
  `MeasureTheory.measurePreserving_withDensity_of_perronFrobenius_fixed`,
  `MeasureTheory.tendsto_map_iterate_real_uniform_of_perronFrobenius`,
  `MeasureTheory.isExact_withDensity_of_perronFrobenius`,
  `MeasureTheory.eq_withDensity_of_measurePreserving_of_perronFrobenius`.
* `MeasureTheory.isMarkovOp_boolAverage`, `MeasureTheory.exists_lowerBound_boolAverage`,
  `MeasureTheory.not_isMarkovOp_two_smul_bool`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Abstract $L^1$ Markov operators -/

section MarkovOp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P Q : (X → ℝ) → (X → ℝ)}

/-- An operator `P : (X → ℝ) → (X → ℝ)` is an **$L^1$ Markov operator** with respect to `μ` if it
preserves `μ`-integrability, is additive and `ℝ`-homogeneous modulo `μ`-null sets on integrable
functions, preserves almost-everywhere nonnegativity on integrable functions, and preserves the
Bochner integral of integrable functions. -/
def IsMarkovOp (μ : Measure X) (P : (X → ℝ) → (X → ℝ)) : Prop :=
  (∀ f, Integrable f μ → Integrable (P f) μ) ∧
  (∀ f g, Integrable f μ → Integrable g μ → P (f + g) =ᵐ[μ] P f + P g) ∧
  (∀ (c : ℝ) f, Integrable f μ → P (c • f) =ᵐ[μ] c • P f) ∧
  (∀ f, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ P f x) ∧
  (∀ f, Integrable f μ → ∫ x, P f x ∂μ = ∫ x, f x ∂μ)

/-- Definitional equality unfolding `MeasureTheory.IsMarkovOp`. -/
lemma isMarkovOp_def (μ : Measure X) (P : (X → ℝ) → (X → ℝ)) :
    IsMarkovOp μ P = ((∀ f, Integrable f μ → Integrable (P f) μ) ∧
      (∀ f g, Integrable f μ → Integrable g μ → P (f + g) =ᵐ[μ] P f + P g) ∧
      (∀ (c : ℝ) f, Integrable f μ → P (c • f) =ᵐ[μ] c • P f) ∧
      (∀ f, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ P f x) ∧
      (∀ f, Integrable f μ → ∫ x, P f x ∂μ = ∫ x, f x ∂μ)) := rfl

/-- Logical characterization of `MeasureTheory.IsMarkovOp`. -/
@[simp, grind =]
lemma isMarkovOp_iff {μ : Measure X} {P : (X → ℝ) → (X → ℝ)} :
    IsMarkovOp μ P ↔ (∀ f, Integrable f μ → Integrable (P f) μ) ∧
      (∀ f g, Integrable f μ → Integrable g μ → P (f + g) =ᵐ[μ] P f + P g) ∧
      (∀ (c : ℝ) f, Integrable f μ → P (c • f) =ᵐ[μ] c • P f) ∧
      (∀ f, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ P f x) ∧
      (∀ f, Integrable f μ → ∫ x, P f x ∂μ = ∫ x, f x ∂μ) := Iff.rfl

lemma IsMarkovOp.integrable (hP : IsMarkovOp μ P) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (P f) μ := hP.1 f hf

lemma IsMarkovOp.add (hP : IsMarkovOp μ P) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : P (f + g) =ᵐ[μ] P f + P g := hP.2.1 f g hf hg

lemma IsMarkovOp.smul (hP : IsMarkovOp μ P) (c : ℝ) {f : X → ℝ} (hf : Integrable f μ) :
    P (c • f) =ᵐ[μ] c • P f := hP.2.2.1 c f hf

lemma IsMarkovOp.nonneg (hP : IsMarkovOp μ P) {f : X → ℝ}
    (hf : Integrable f μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) : ∀ᵐ x ∂μ, 0 ≤ P f x := hP.2.2.2.1 f hf hnn

lemma IsMarkovOp.integral_eq (hP : IsMarkovOp μ P) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, P f x ∂μ = ∫ x, f x ∂μ := hP.2.2.2.2 f hf

lemma IsMarkovOp.neg (hP : IsMarkovOp μ P) {f : X → ℝ} (hf : Integrable f μ) :
    P (-f) =ᵐ[μ] -P f := by
  rw [show -f = (-1 : ℝ) • f by ext x; simp]
  filter_upwards [hP.smul (-1 : ℝ) hf] with x hx; simpa using hx

lemma IsMarkovOp.sub (hP : IsMarkovOp μ P) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : P (f - g) =ᵐ[μ] P f - P g := by
  rw [sub_eq_add_neg]
  filter_upwards [hP.add hf hg.neg, hP.neg hg] with x hadd hneg
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hadd hneg ⊢; linarith

lemma IsMarkovOp.mono (hP : IsMarkovOp μ P) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : ∀ᵐ x ∂μ, f x ≤ g x) :
    ∀ᵐ x ∂μ, P f x ≤ P g x := by
  filter_upwards [hP.nonneg (hg.sub hf) (hle.mono fun _ hx ↦ sub_nonneg.mpr hx),
    hP.sub hg hf] with x hnn hsub
  rw [hsub] at hnn; exact sub_nonneg.mp hnn

lemma IsMarkovOp.congr_ae (hP : IsMarkovOp μ P) {f g : X → ℝ}
    (hfg : f =ᵐ[μ] g) (hf : Integrable f μ) : P f =ᵐ[μ] P g := by
  have hg : Integrable g μ := hf.congr hfg
  filter_upwards [hP.mono hf hg (hfg.mono fun _ hx ↦ hx.le),
    hP.mono hg hf (hfg.mono fun _ hx ↦ hx.ge)] with _ h1 h2
  exact le_antisymm h1 h2

/-- The identity operator on `X → ℝ` is an $L^1$ Markov operator. -/
theorem isMarkovOp_id (μ : Measure X) : IsMarkovOp μ (id : (X → ℝ) → (X → ℝ)) :=
  ⟨fun _ hf ↦ hf, fun _ _ _ _ ↦ EventuallyEq.rfl, fun _ _ _ ↦ EventuallyEq.rfl,
    fun _ _ hnn ↦ hnn, fun _ _ ↦ rfl⟩

/-- The composition of two $L^1$ Markov operators is an $L^1$ Markov operator. -/
theorem IsMarkovOp.comp (hP : IsMarkovOp μ P) (hQ : IsMarkovOp μ Q) :
    IsMarkovOp μ (P ∘ Q) :=
  ⟨fun _ hf ↦ hP.integrable (hQ.integrable hf),
    fun _ _ hf hg ↦ (hP.congr_ae (hQ.add hf hg) (hQ.integrable (hf.add hg))).trans
      (hP.add (hQ.integrable hf) (hQ.integrable hg)),
    fun c _ hf ↦ (hP.congr_ae (hQ.smul c hf) (hQ.integrable (hf.smul c))).trans
      (hP.smul c (hQ.integrable hf)),
    fun _ hf hnn ↦ hP.nonneg (hQ.integrable hf) (hQ.nonneg hf hnn),
    fun _ hf ↦ (hP.integral_eq (hQ.integrable hf)).trans (hQ.integral_eq hf)⟩

/-- Every natural iterate `P^[n]` of an $L^1$ Markov operator is an $L^1$ Markov operator. -/
theorem IsMarkovOp.iterate (hP : IsMarkovOp μ P) (n : ℕ) : IsMarkovOp μ (P^[n]) := by
  induction n with
  | zero => exact isMarkovOp_id μ
  | succ n ih => rw [Function.iterate_succ']; exact hP.comp ih

lemma IsMarkovOp.iterate_congr_ae_fixed (hP : IsMarkovOp μ P) {f : X → ℝ}
    (hf : Integrable f μ) (hfix : P f =ᵐ[μ] f) (n : ℕ) : P^[n] f =ᵐ[μ] f := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP.congr_ae ih ((hP.iterate n).integrable hf)).trans hfix

lemma IsMarkovOp.abs_le (hP : IsMarkovOp μ P) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, |P f x| ≤ P (fun y ↦ |f y|) x := by
  filter_upwards [hP.mono hf hf.abs (Eventually.of_forall fun x ↦ le_abs_self (f x)),
    hP.mono hf.neg hf.abs (Eventually.of_forall fun x ↦ neg_le_abs (f x)),
    hP.neg hf] with x hx1 hx2 hneg
  rw [hneg, Pi.neg_apply] at hx2
  by_cases h0 : 0 ≤ P f x
  · rwa [abs_of_nonneg h0]
  · rwa [abs_of_neg (lt_of_not_ge h0)]

/-- Every $L^1$ Markov operator is an $L^1$ contraction: `∫ |P f| ≤ ∫ |f|`. -/
theorem IsMarkovOp.integral_abs_le (hP : IsMarkovOp μ P) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, |P f x| ∂μ ≤ ∫ x, |f x| ∂μ :=
  (integral_mono_ae (hP.integrable hf).abs (hP.integrable hf.abs) (hP.abs_le hf)).trans_eq
    (hP.integral_eq hf.abs)

/-- Along iterates of an $L^1$ Markov operator, `n ↦ ∫ |(P^[n] u) x| ∂μ` is antitone. -/
theorem IsMarkovOp.antitone_integral_abs_iterate (hP : IsMarkovOp μ P) {u : X → ℝ}
    (hu : Integrable u μ) : Antitone (fun n : ℕ ↦ ∫ x, |(P^[n] u) x| ∂μ) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']; exact hP.integral_abs_le ((hP.iterate n).integrable hu)

end MarkovOp

/-! ### 2. Lasota–Mackey lower-bound asymptotic stability theorem -/

section LowerBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : (X → ℝ) → (X → ℝ)}

private lemma integral_abs_sub_eq {a h : X → ℝ} (ha : Integrable a μ) (hh : Integrable h μ) :
    ∫ x, |a x - h x| ∂μ =
      (∫ x, a x ∂μ - ∫ x, h x ∂μ) + 2 * ∫ x, max (h x - a x) 0 ∂μ := by
  have hpt : ∀ x, |a x - h x| = (a x - h x) + 2 * max (h x - a x) 0 := fun x ↦ by
    rcases le_total (a x) (h x) with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]; ring
  have hah : Integrable (fun x ↦ a x - h x) μ := ha.sub hh
  have hmax : Integrable (fun x ↦ max (h x - a x) 0) μ := (hh.sub ha).pos_part
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add hah (hmax.const_mul 2), integral_sub ha hh, integral_const_mul]

private lemma integral_abs_sub_le_of_lowerBound {a b h : X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hh : Integrable h μ) :
    ∫ x, |a x - b x| ∂μ ≤
      (∫ x, a x ∂μ - ∫ x, h x ∂μ) + 2 * ∫ x, max (h x - a x) 0 ∂μ +
        ((∫ x, b x ∂μ - ∫ x, h x ∂μ) + 2 * ∫ x, max (h x - b x) 0 ∂μ) := by
  have hah : Integrable (fun x ↦ |a x - h x|) μ := (ha.sub hh).abs
  have hbh : Integrable (fun x ↦ |b x - h x|) μ := (hb.sub hh).abs
  have hle : ∫ x, |a x - b x| ∂μ ≤ ∫ x, (|a x - h x| + |b x - h x|) ∂μ :=
    integral_mono (ha.sub hb).abs (hah.add hbh) fun x ↦ by
      rw [show a x - b x = (a x - h x) - (b x - h x) by ring]; exact abs_sub _ _
  rwa [integral_add hah hbh, integral_abs_sub_eq ha hh, integral_abs_sub_eq hb hh] at hle

private lemma IsMarkovOp.integral_abs_sub_le_approx (hQ : IsMarkovOp μ P) {f₁ f₂ g₁ g₂ : X → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) :
    ∫ x, |P (f₁ - f₂) x| ∂μ ≤
      ∫ x, |f₁ x - g₁ x| ∂μ + ∫ x, |P g₁ x - P g₂ x| ∂μ + ∫ x, |f₂ x - g₂ x| ∂μ := by
  have ht1 : Integrable (fun x ↦ |P (f₁ - g₁) x|) μ := (hQ.integrable (hf₁.sub hg₁)).abs
  have ht2 : Integrable (fun x ↦ |P g₁ x - P g₂ x|) μ :=
    ((hQ.integrable hg₁).sub (hQ.integrable hg₂)).abs
  have ht3 : Integrable (fun x ↦ |P (f₂ - g₂) x|) μ := (hQ.integrable (hf₂.sub hg₂)).abs
  have ht12 : Integrable (fun x ↦ |P (f₁ - g₁) x| + |P g₁ x - P g₂ x|) μ := ht1.add ht2
  have htri : ∀ᵐ x ∂μ,
      |P (f₁ - f₂) x| ≤ |P (f₁ - g₁) x| + |P g₁ x - P g₂ x| + |P (f₂ - g₂) x| := by
    filter_upwards [hQ.sub hf₁ hf₂, hQ.sub hf₁ hg₁, hQ.sub hf₂ hg₂] with x h12 h1 h2
    rw [h12, h1, h2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      show P f₁ x - P f₂ x = (P f₁ x - P g₁ x) + (P g₁ x - P g₂ x) - (P f₂ x - P g₂ x) by ring]
    linarith [abs_sub ((P f₁ x - P g₁ x) + (P g₁ x - P g₂ x)) (P f₂ x - P g₂ x),
      abs_add_le (P f₁ x - P g₁ x) (P g₁ x - P g₂ x)]
  have hint := integral_mono_ae (hQ.integrable (hf₁.sub hf₂)).abs
    (show Integrable (fun x ↦ |P (f₁ - g₁) x| + |P g₁ x - P g₂ x| + |P (f₂ - g₂) x|) μ from
      ht12.add ht3) htri
  rw [integral_add ht12 ht3, integral_add ht1 ht2] at hint
  have h1 : ∫ x, |P (f₁ - g₁) x| ∂μ ≤ ∫ x, |f₁ x - g₁ x| ∂μ := hQ.integral_abs_le (hf₁.sub hg₁)
  have h2 : ∫ x, |P (f₂ - g₂) x| ∂μ ≤ ∫ x, |f₂ x - g₂ x| ∂μ := hQ.integral_abs_le (hf₂.sub hg₂)
  linarith

private lemma exists_density_sub_of_integral_zero {v : X → ℝ} (hv_int : Integrable v μ)
    (hv_zero : ∫ x, v x ∂μ = 0) (hv_pos : 0 < ∫ x, |v x| ∂μ) :
    ∃ f₁ f₂ : X → ℝ, Integrable f₁ μ ∧ Integrable f₂ μ ∧
      (∀ᵐ x ∂μ, 0 ≤ f₁ x) ∧ (∀ᵐ x ∂μ, 0 ≤ f₂ x) ∧
      ∫ x, f₁ x ∂μ = 1 ∧ ∫ x, f₂ x ∂μ = 1 ∧
      v = ((∫ x, |v x| ∂μ) / 2) • (f₁ - f₂) := by
  let vPos : X → ℝ := fun x ↦ max (v x) 0
  let vNeg : X → ℝ := fun x ↦ max (-v x) 0
  have hv_sub : ∀ x, vPos x - vNeg x = v x := fun x ↦ by
    rcases le_total (v x) 0 with hx | hx
    · simp only [vPos, vNeg, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · simp only [vPos, vNeg, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  have hv_add : ∀ x, vPos x + vNeg x = |v x| := fun x ↦ by
    dsimp only [vPos, vNeg]
    rcases le_total (v x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring
  have hint_sub : ∫ x, vPos x ∂μ - ∫ x, vNeg x ∂μ = 0 :=
    (integral_sub hv_int.pos_part hv_int.neg_part).symm.trans <|
      (integral_congr_ae (Eventually.of_forall hv_sub)).trans hv_zero
  have hint_add : ∫ x, vPos x ∂μ + ∫ x, vNeg x ∂μ = ∫ x, |v x| ∂μ :=
    (integral_add hv_int.pos_part hv_int.neg_part).symm.trans <|
      integral_congr_ae (Eventually.of_forall hv_add)
  let c : ℝ := (∫ x, |v x| ∂μ) / 2
  have hc_pos : 0 < c := half_pos hv_pos
  refine ⟨c⁻¹ • vPos, c⁻¹ • vNeg, hv_int.pos_part.smul c⁻¹, hv_int.neg_part.smul c⁻¹,
    Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (le_max_right _ _),
    Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (le_max_right _ _),
    ?_, ?_, ?_⟩
  · rw [show (∫ x, (c⁻¹ • vPos) x ∂μ) = c⁻¹ * ∫ x, vPos x ∂μ from integral_const_mul _ _,
      show ∫ x, vPos x ∂μ = c by dsimp only [c]; linarith, inv_mul_cancel₀ hc_pos.ne']
  · rw [show (∫ x, (c⁻¹ • vNeg) x ∂μ) = c⁻¹ * ∫ x, vNeg x ∂μ from integral_const_mul _ _,
      show ∫ x, vNeg x ∂μ = c by dsimp only [c]; linarith, inv_mul_cancel₀ hc_pos.ne']
  · ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, one_mul, hv_sub]

/-- **Lasota–Mackey lower-bound asymptotic stability theorem** on a general measure space `(X, μ)`.
Suppose `P` is an $L^1$ Markov operator and `h : X → ℝ` is an integrable function with
`0 < ∫ x, h x ∂μ` such that every probability density `f` can be approximated arbitrarily closely
in $L^1(\mu)$ by a unit-integral integrable function `g` with
`∫ x, max (h x - (P^[n] g) x) 0 ∂μ → 0`. Then `∫ x, |(P^[n] u) x| ∂μ → 0` for every integrable
`u : X → ℝ` with `∫ x, u x ∂μ = 0`.

Note that almost-everywhere nonnegativity of `h` and `g` is not needed once `0 < ∫ x, h x ∂μ`
and `∫ x, g x ∂μ = 1` are assumed, so this theorem strictly generalizes the nonnegative
lower-bound formulation. -/
theorem IsMarkovOp.tendsto_integral_abs_iterate_zero_of_lowerBound (hP : IsMarkovOp μ P)
    {h : X → ℝ} (hh_int : Integrable h μ) (hh_pos : 0 < ∫ x, h x ∂μ)
    (hlb : ∀ f : X → ℝ, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∫ x, f x ∂μ = 1 →
      ∀ ε > 0, ∃ g : X → ℝ, Integrable g μ ∧ ∫ x, g x ∂μ = 1 ∧
        ∫ x, |f x - g x| ∂μ < ε ∧
        Tendsto (fun n : ℕ ↦ ∫ x, max (h x - (P^[n] g) x) 0 ∂μ) atTop (𝓝 0))
    {u : X → ℝ} (hu : Integrable u μ) (hu0 : ∫ x, u x ∂μ = 0) :
    Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] u) x| ∂μ) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ ∫ x, |(P^[n] u) x| ∂μ
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have ha_bdd : BddBelow (range a) := ⟨0, forall_mem_range.mpr ha_nonneg⟩
  let L : ℝ := ⨅ n, a n
  have ha_tendsto : Tendsto a atTop (𝓝 L) :=
    tendsto_atTop_ciInf (hP.antitone_integral_abs_iterate hu) ha_bdd
  suffices hL_zero : L = 0 by simpa only [hL_zero] using ha_tendsto
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne (le_ciInf ha_nonneg) (Ne.symm hL_ne)
  let δ : ℝ := ∫ x, h x ∂μ
  let η : ℝ := min 1 (L * δ / (3 * L + 5))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (mul_pos hL_pos hh_pos) (by linarith))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a m < L + η := exists_lt_of_ciInf_lt (lt_add_of_pos_right L hη_pos)
  let v : X → ℝ := P^[m] u
  have hv_abs_ge : L ≤ ∫ x, |v x| ∂μ := ciInf_le ha_bdd m
  obtain ⟨f₁, f₂, hf₁_int, hf₂_int, hf₁_nn, hf₂_nn, hf₁_one, hf₂_one, hv_eq⟩ :=
    exists_density_sub_of_integral_zero ((hP.iterate m).integrable hu)
      (((hP.iterate m).integral_eq hu).trans hu0) (hL_pos.trans_le hv_abs_ge)
  let c : ℝ := (∫ x, |v x| ∂μ) / 2
  have hc_pos : 0 < c := half_pos (hL_pos.trans_le hv_abs_ge)
  obtain ⟨g₁, hg₁_int, hg₁_one, hg₁_dist, hg₁_lim⟩ := hlb f₁ hf₁_int hf₁_nn hf₁_one η hη_pos
  obtain ⟨g₂, hg₂_int, hg₂_one, hg₂_dist, hg₂_lim⟩ := hlb f₂ hf₂_int hf₂_nn hf₂_one η hη_pos
  obtain ⟨k, hk₁, hk₂⟩ := (((tendsto_order.mp hg₁_lim).2 η hη_pos).and
    ((tendsto_order.mp hg₂_lim).2 η hη_pos)).exists
  have hPk : IsMarkovOp μ (P^[k]) := hP.iterate k
  have hg₁₂_bd : ∫ x, |(P^[k] g₁) x - (P^[k] g₂) x| ∂μ ≤ 2 * (1 - δ) + 4 * η := by
    have hle := integral_abs_sub_le_of_lowerBound
      (hPk.integrable hg₁_int) (hPk.integrable hg₂_int) hh_int
    rw [hPk.integral_eq hg₁_int, hPk.integral_eq hg₂_int, hg₁_one, hg₂_one] at hle; linarith
  have hakm_eq : a (k + m) = c * ∫ x, |(P^[k] (f₁ - f₂)) x| ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae <| (hPk.smul c (hf₁_int.sub hf₂_int)).mono fun x hx ↦ ?_
    dsimp only [a]
    rw [Function.iterate_add_apply, hv_eq, show (∫ x, |P^[m] u x| ∂μ) / 2 = c from rfl, hx,
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos]
  have happrox := hPk.integral_abs_sub_le_approx hf₁_int hf₂_int hg₁_int hg₂_int
  have hL_le : L ≤ (2 * c) * (1 - δ + 3 * η) := by
    have : L ≤ a (k + m) := ciInf_le ha_bdd (k + m); nlinarith
  have h2c_lt : 2 * c < L + η := by dsimp only [c, a, v] at hm ⊢; linarith
  by_cases hsign : 1 - δ + 3 * η ≤ 0
  · nlinarith
  · push Not at hsign
    have hprod_le := hL_le.trans (mul_le_mul_of_nonneg_right h2c_lt.le hsign.le)
    have hη_mul : η * (3 * L + 5) ≤ L * δ :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 3 * L + 5)).mp (min_le_right _ _)
    have hstrict := mul_lt_mul_of_pos_left
      (show 3 * L + 1 - δ + 3 * η < 3 * L + 5 by have : η ≤ 1 := min_le_left _ _; linarith) hη_pos
    nlinarith

/-- Under the Lasota–Mackey lower-bound hypothesis, if `fStar` is a unit-integral almost-everywhere
fixed point of `P`, then `P^[n] f` converges in $L^1(\mu)$ to `(∫ y, f y ∂μ) • fStar` for every
integrable `f : X → ℝ`. -/
theorem IsMarkovOp.tendsto_integral_abs_iterate_sub_of_fixed (hP : IsMarkovOp μ P)
    {h : X → ℝ} (hh_int : Integrable h μ) (hh_pos : 0 < ∫ x, h x ∂μ)
    (hlb : ∀ f : X → ℝ, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∫ x, f x ∂μ = 1 →
      ∀ ε > 0, ∃ g : X → ℝ, Integrable g μ ∧ ∫ x, g x ∂μ = 1 ∧
        ∫ x, |f x - g x| ∂μ < ε ∧
        Tendsto (fun n : ℕ ↦ ∫ x, max (h x - (P^[n] g) x) 0 ∂μ) atTop (𝓝 0))
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hfStar_one : ∫ x, fStar x ∂μ = 1)
    (hfix : P fStar =ᵐ[μ] fStar) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] f) x - (∫ y, f y ∂μ) * fStar x| ∂μ) atTop (𝓝 0) := by
  let c : ℝ := ∫ y, f y ∂μ
  have hu_zero : ∫ x, (f - c • fStar) x ∂μ = 0 := by
    change ∫ x, (f x - c * fStar x) ∂μ = 0
    rw [integral_sub hf (hfStar.const_mul c), integral_const_mul, hfStar_one]; dsimp only [c]; ring
  have hlim := hP.tendsto_integral_abs_iterate_zero_of_lowerBound hh_int hh_pos hlb
    (hf.sub (hfStar.smul c)) hu_zero
  refine hlim.congr fun n ↦ integral_congr_ae ?_
  filter_upwards [(hP.iterate n).sub hf (hfStar.smul c), (hP.iterate n).smul c hfStar,
    hP.iterate_congr_ae_fixed hfStar hfix n] with x hsub hsmul hiter
  change |(P^[n] (f - c • fStar)) x| = |(P^[n] f) x - c * fStar x|
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hiter]

/-- **Uniqueness of fixed points up to scalar** under the Lasota–Mackey lower-bound hypothesis:
every integrable fixed point `g` of `P` equals `(∫ y, g y ∂μ) • fStar` almost everywhere. -/
theorem IsMarkovOp.ae_eq_mul_of_fixed (hP : IsMarkovOp μ P)
    {h : X → ℝ} (hh_int : Integrable h μ) (hh_pos : 0 < ∫ x, h x ∂μ)
    (hlb : ∀ f : X → ℝ, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → ∫ x, f x ∂μ = 1 →
      ∀ ε > 0, ∃ g : X → ℝ, Integrable g μ ∧ ∫ x, g x ∂μ = 1 ∧
        ∫ x, |f x - g x| ∂μ < ε ∧
        Tendsto (fun n : ℕ ↦ ∫ x, max (h x - (P^[n] g) x) 0 ∂μ) atTop (𝓝 0))
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hfStar_one : ∫ x, fStar x ∂μ = 1)
    (hfix : P fStar =ᵐ[μ] fStar) {g : X → ℝ} (hg : Integrable g μ) (hg_fix : P g =ᵐ[μ] g) :
    g =ᵐ[μ] fun x ↦ (∫ y, g y ∂μ) * fStar x := by
  let c : ℝ := ∫ y, g y ∂μ
  have hlim := hP.tendsto_integral_abs_iterate_sub_of_fixed hh_int hh_pos hlb
    hfStar hfStar_one hfix hg
  have hconst : ∀ n : ℕ,
      ∫ x, |(P^[n] g) x - c * fStar x| ∂μ = ∫ x, |g x - c * fStar x| ∂μ := fun n ↦
    integral_congr_ae <| (hP.iterate_congr_ae_fixed hg hg_fix n).mono fun x hx ↦ by
      dsimp only; rw [hx]
  have hint_zero : ∫ x, |g x - c * fStar x| ∂μ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    (hg.sub (hfStar.const_mul c)).abs).mp hint_zero] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end LowerBound

/-! ### 3. Perron–Frobenius duality bridge to Rokhlin exactness and unique ACIM -/

section PerronFrobenius

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma withDensity_ofReal_apply {f : X → ℝ} (hf : Integrable f μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) {B : Set X} (hB : MeasurableSet B) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) B = ENNReal.ofReal (∫ x in B, f x ∂μ) :=
  (withDensity_apply _ hB).trans
    (ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hnn)).symm

private lemma withDensity_ofReal_real_apply {f : X → ℝ} (hf : Integrable f μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) {B : Set X} (hB : MeasurableSet B) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real B = ∫ x in B, f x ∂μ := by
  rw [measureReal_def, withDensity_ofReal_apply hf hnn hB,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hnn))]

/-- Perron–Frobenius duality iterates along `P^[n]` and `T^[n]` for every `n : ℕ`. -/
theorem IsMarkovOp.setIntegral_iterate_eq_preimage {P : (X → ℝ) → (X → ℝ)} (hP : IsMarkovOp μ P)
    {T : X → X} (hT : Measurable T)
    (hPF : ∀ f, Integrable f μ → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫ x in B, P f x ∂μ = ∫ x in T ⁻¹' B, f x ∂μ)
    (n : ℕ) {f : X → ℝ} (hf : Integrable f μ) {B : Set X} (hB : MeasurableSet B) :
    ∫ x in B, (P^[n] f) x ∂μ = ∫ x in T^[n] ⁻¹' B, f x ∂μ := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hPF (P^[n] f) ((hP.iterate n).integrable hf) hB,
      ih (hT hB), Function.iterate_succ', preimage_comp]

/-- A nonnegative integrable function `fStar` with `∫ x, fStar x ∂μ = 1` defines a probability
measure `μ.withDensity (fun x ↦ ENNReal.ofReal (fStar x))`. -/
theorem isProbabilityMeasure_withDensity_of_nonneg_integral_eq_one {fStar : X → ℝ}
    (hfStar : Integrable fStar μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ fStar x) (hone : ∫ x, fStar x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)) :=
  ⟨by rw [withDensity_ofReal_apply hfStar hnn MeasurableSet.univ, setIntegral_univ, hone,
        ENNReal.ofReal_one]⟩

/-- If `P` satisfies Perron–Frobenius duality with respect to a measurable map `T` and `fStar` is a
nonnegative integrable fixed point of `P`, then `T` preserves
`μ.withDensity (fun x ↦ ENNReal.ofReal (fStar x))`. -/
theorem measurePreserving_withDensity_of_perronFrobenius_fixed {P : (X → ℝ) → (X → ℝ)}
    {T : X → X} (hT : Measurable T)
    (hPF : ∀ f, Integrable f μ → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫ x in B, P f x ∂μ = ∫ x in T ⁻¹' B, f x ∂μ)
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ fStar x)
    (hfix : P fStar =ᵐ[μ] fStar) :
    MeasurePreserving T (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)) := by
  refine ⟨hT, ?_⟩
  ext B hB
  rw [Measure.map_apply hT hB, withDensity_ofReal_apply hfStar hnn (hT hB),
    withDensity_ofReal_apply hfStar hnn hB, ← hPF fStar hfStar hB]
  exact congrArg ENNReal.ofReal (integral_congr_ae (ae_restrict_of_ae hfix))

/-- Under Perron–Frobenius duality and $L^1$ asymptotic stability toward a nonnegative integrable
density `fStar`, the pushforwards `(ρ.map (T^[n])).real B` converge uniformly over all measurable
sets `B` to `(μ.withDensity (fun x ↦ ENNReal.ofReal (fStar x))).real B` for every probability
measure `ρ ≪ μ`. -/
theorem tendsto_map_iterate_real_uniform_of_perronFrobenius [SigmaFinite μ]
    {P : (X → ℝ) → (X → ℝ)} (hP : IsMarkovOp μ P) {T : X → X} (hT : Measurable T)
    (hPF : ∀ f, Integrable f μ → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫ x in B, P f x ∂μ = ∫ x in T ⁻¹' B, f x ∂μ)
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ fStar x)
    (hstab : ∀ f, Integrable f μ →
      Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] f) x - (∫ y, f y ∂μ) * fStar x| ∂μ) atTop (𝓝 0))
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hρμ : ρ ≪ μ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set X⦄, MeasurableSet B →
      |(ρ.map (T^[n])).real B - (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)).real B| < ε := by
  intro ε hε
  let g : X → ℝ := fun x ↦ (ρ.rnDeriv μ x).toReal
  have hg_int : Integrable g μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ρ Set.univ))
  have hg_one : ∫ x, g x ∂μ = 1 := by rw [Measure.integral_toReal_rnDeriv hρμ, probReal_univ]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] g) x - fStar x| ∂μ) atTop (𝓝 0) := by
    simpa only [hg_one, one_mul] using hstab g hg_int
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨N, fun n hn B hB ↦ ?_⟩
  have hdiff : (ρ.map (T^[n])).real B - (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)).real B =
      ∫ x in B, ((P^[n] g) x - fStar x) ∂μ := by
    rw [measureReal_def, Measure.map_apply (hT.iterate n) hB, ← measureReal_def,
      ← Measure.setIntegral_toReal_rnDeriv hρμ,
      ← hP.setIntegral_iterate_eq_preimage hT hPF n hg_int hB,
      withDensity_ofReal_real_apply hfStar hnn hB,
      integral_sub ((hP.iterate n).integrable hg_int).integrableOn hfStar.integrableOn]
  calc |(ρ.map (T^[n])).real B - (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)).real B|
      ≤ ∫ x in B, |(P^[n] g) x - fStar x| ∂μ := by
        rw [hdiff, ← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ (P^[n] g) x - fStar x) (μ := μ.restrict B)
    _ ≤ ∫ x, |(P^[n] g) x - fStar x| ∂μ :=
        setIntegral_le_integral (((hP.iterate n).integrable hg_int).sub hfStar).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ < ε := hN n hn

/-- **Rokhlin exactness from Perron–Frobenius asymptotic stability.** If `P` is an asymptotically
stable $L^1$ Markov operator dual to `T` on a $\sigma$-finite space `(X, μ)` and `fStar` is a
nonnegative fixed probability density, then `T` is exact with respect to
`μ.withDensity (fun x ↦ ENNReal.ofReal (fStar x))`. -/
theorem isExact_withDensity_of_perronFrobenius [SigmaFinite μ]
    {P : (X → ℝ) → (X → ℝ)} (hP : IsMarkovOp μ P) {T : X → X} (hT : Measurable T)
    (hPF : ∀ f, Integrable f μ → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫ x in B, P f x ∂μ = ∫ x in T ⁻¹' B, f x ∂μ)
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ fStar x)
    (hone : ∫ x, fStar x ∂μ = 1) (hfix : P fStar =ᵐ[μ] fStar)
    (hstab : ∀ f, Integrable f μ →
      Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] f) x - (∫ y, f y ∂μ) * fStar x| ∂μ) atTop (𝓝 0)) :
    IsExact T (μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)) := by
  have := isProbabilityMeasure_withDensity_of_nonneg_integral_eq_one hfStar hnn hone
  have hmp := measurePreserving_withDensity_of_perronFrobenius_fixed hT hPF hfStar hnn hfix
  refine (hmp.isExact_tfae.out 1 3).mpr fun ρ hρp hρν ↦ ?_
  have := hρp
  exact tendsto_map_iterate_real_uniform_of_perronFrobenius hP hT hPF hfStar hnn hstab
    (hρν.trans (withDensity_absolutelyContinuous μ _))

/-- **Uniqueness of absolutely continuous invariant probability measures from Perron–Frobenius
asymptotic stability.** Any `T`-invariant probability measure `ρ ≪ μ` coincides with
`μ.withDensity (fun x ↦ ENNReal.ofReal (fStar x))`. -/
theorem eq_withDensity_of_measurePreserving_of_perronFrobenius [SigmaFinite μ]
    {P : (X → ℝ) → (X → ℝ)} (hP : IsMarkovOp μ P) {T : X → X}
    (hPF : ∀ f, Integrable f μ → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫ x in B, P f x ∂μ = ∫ x in T ⁻¹' B, f x ∂μ)
    {fStar : X → ℝ} (hfStar : Integrable fStar μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ fStar x)
    (hstab : ∀ f, Integrable f μ →
      Tendsto (fun n : ℕ ↦ ∫ x, |(P^[n] f) x - (∫ y, f y ∂μ) * fStar x| ∂μ) atTop (𝓝 0))
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hρμ : ρ ≪ μ)
    (hρT : MeasurePreserving T ρ ρ) :
    ρ = μ.withDensity fun x ↦ ENNReal.ofReal (fStar x) := by
  let ν : Measure X := μ.withDensity fun x ↦ ENNReal.ofReal (fStar x)
  have : IsFiniteMeasure ν :=
    ⟨by rw [show ν Set.univ = ENNReal.ofReal (∫ x in Set.univ, fStar x ∂μ) from
          withDensity_ofReal_apply hfStar hnn MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hunif := tendsto_map_iterate_real_uniform_of_perronFrobenius hP hρT.measurable hPF
    hfStar hnn hstab hρμ
  ext B hB
  have hreal : ρ.real B = ν.real B := sub_eq_zero.mp <| abs_eq_zero.mp <|
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; obtain ⟨N, hN⟩ := hunif ε hε
      have hbd := (hN N le_rfl hB).le; rwa [(hρT.iterate N).map_eq] at hbd) (abs_nonneg _)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ B) (measure_ne_top ν B)] at hreal

end PerronFrobenius

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

/-- **Positive witness on `Bool`**: the uniform averaging operator
`P f _ := (f true + f false) / 2` is an $L^1$ Markov operator for `Measure.count` on `Bool`. -/
theorem isMarkovOp_boolAverage :
    IsMarkovOp (Measure.count : Measure Bool) (fun f (_ : Bool) ↦ (f true + f false) / 2) :=
  ⟨fun _ _ ↦ Integrable.of_finite,
    fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring,
    fun _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    fun _ _ hnn ↦ by rw [Measure.ae_count_iff] at hnn ⊢; intro _; linarith [hnn true, hnn false],
    fun _ _ ↦ by simp only [integral_count, Fintype.sum_bool]; ring⟩

/-- **Lower-bound witness on `Bool`**: the uniform averaging operator
`P f _ := (f true + f false) / 2` satisfies the Lasota–Mackey lower-bound condition with
`h _ := 1 / 2`. -/
theorem exists_lowerBound_boolAverage :
    ∃ h : Bool → ℝ,
      Integrable h (Measure.count : Measure Bool) ∧
      (∀ᵐ b ∂(Measure.count : Measure Bool), 0 ≤ h b) ∧
      0 < ∫ b, h b ∂(Measure.count : Measure Bool) ∧
      ∀ f : Bool → ℝ, Integrable f (Measure.count : Measure Bool) →
        (∀ᵐ b ∂(Measure.count : Measure Bool), 0 ≤ f b) →
        ∫ b, f b ∂(Measure.count : Measure Bool) = 1 →
        ∀ ε > 0, ∃ g : Bool → ℝ, Integrable g (Measure.count : Measure Bool) ∧
          (∀ᵐ b ∂(Measure.count : Measure Bool), 0 ≤ g b) ∧
          ∫ b, g b ∂(Measure.count : Measure Bool) = 1 ∧
          ∫ b, |f b - g b| ∂(Measure.count : Measure Bool) < ε ∧
          Tendsto (fun n : ℕ ↦
            ∫ b, max (h b - ((fun u (_ : Bool) ↦ (u true + u false) / 2)^[n] g) b) 0
              ∂(Measure.count : Measure Bool)) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ (1 : ℝ) / 2, Integrable.of_finite, Eventually.of_forall fun _ ↦ by norm_num,
    by simp only [integral_count, Fintype.sum_bool]; norm_num, fun f hf hnn hone ε hε ↦ ?_⟩
  refine ⟨f, hf, hnn, hone, by simpa using hε, tendsto_const_nhds.congr' ?_⟩
  have hiter : ∀ k : ℕ,
      ((fun u (_ : Bool) ↦ (u true + u false) / 2)^[k + 1] f) = fun _ ↦ (1 : ℝ) / 2 := fun k ↦ by
    induction k with
    | zero =>
      ext _; simp only [integral_count, Fintype.sum_bool] at hone
      change (f true + f false) / 2 = 1 / 2; linarith
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext _; norm_num
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [hiter k]

/-- **Negative witness on `Bool`**: multiplication by `2` fails to preserve integrals and is
therefore not an $L^1$ Markov operator for `Measure.count` on `Bool`. -/
theorem not_isMarkovOp_two_smul_bool :
    ¬ IsMarkovOp (Measure.count : Measure Bool) (fun f ↦ (2 : ℝ) • f) := fun hP ↦ by
  have hint := hP.integral_eq (f := fun _ : Bool ↦ (1 : ℝ)) Integrable.of_finite
  simp only [Pi.smul_apply, smul_eq_mul, integral_count, Fintype.sum_bool] at hint
  norm_num at hint

end Witnesses

end MeasureTheory
