module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.ProgressivePass

/-!
# Progressive Basis Construction (Pass 1 Inductive Step and Full-Rank Completion)

This module completes Pass 1 of the Breuillard–Green–Tao progressive basis construction:
* `Group.IsStepGood`: bounded-scale rational-torsion coset representability predicate in `Q_n`,
  combining `E_y`-power representability below scale `R_thr` with `E = 1` telescoping steps.
* `Group.isGoodElt_of_isStepGood`: in a step-`s` nilpotent Gleason ball quotient, `IsStepGood`
  below `ρ_new` lifts via `exists_mul_pow_eq_mul_prod_pow` to `IsGoodElt` with exponent `E_new`.
* `Group.ProgressiveStage.step`: advances a `ProgressiveStage F ρ k` (`k < d`) to `k + 1`.
* `Group.FiniteGleasonFrame.exists_progressiveStage`: builds a full-rank
  `ProgressiveStage F ρ (Module.finrank ℝ (LieSpace M.D))`.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

section StepGoodHelpers

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Any group homomorphism commutes with `evalOrderedBox`. -/
theorem map_evalOrderedBox {G H : Type*} [Group G] [Group H] (f : G →* H) {r : ℕ}
    (u : Fin r → G) (n : Fin r → ℤ) :
    f (evalOrderedBox u n) = evalOrderedBox (f ∘ u) n := by
  simp only [evalOrderedBox_def, map_list_prod, List.map_ofFn, Function.comp_def, map_zpow]

/-- Two-part step-representability predicate in `Q_n`: `q = a * h` where `a` has norm
`< R_thr` and `≤ ν(q)` and satisfies `IsGoodElt ... E_y C_y a`, while `h = a⁻¹ * q` lies in
`noncommProgression uq (C_h * ν(q) / ν(u i))`. -/
def IsStepGood {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (R_thr : ℝ) (E_y : ℕ) (C_y C_h : ℝ)
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) : Prop :=
  ∃ a : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
    quotGleasonNorm B hBinv ρ a < R_thr ∧
    IsGoodElt hBinv ρ u hu E_y C_y a ∧
    quotGleasonNorm B hBinv ρ a ≤ quotGleasonNorm B hBinv ρ q ∧
    a⁻¹ * q ∈ noncommProgression
      (fun i ↦ (QuotientGroup.mk ⟨u i, hu i⟩ :
        gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ))
      (fun i ↦ C_h * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i))

/-- `1` always satisfies `IsStepGood` when `0 < R_thr`. -/
theorem isStepGood_one {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    {R_thr : ℝ} (hR : 0 < R_thr) (E_y : ℕ) (C_y C_h : ℝ) :
    IsStepGood hBinv ρ u hu R_thr E_y C_y C_h 1 := by
  refine ⟨1, by simpa only [quotGleasonNorm_one] using hR, ?_, le_rfl, ?_⟩
  · rw [isGoodElt_iff]
    rw [one_pow, quotGleasonNorm_one, mul_zero]
    exact one_mem_noncommProgression _ fun _ ↦ by simp
  · rw [inv_one, mul_one, quotGleasonNorm_one, mul_zero]
    exact one_mem_noncommProgression _ fun _ ↦ by simp

/-- Any `q` below `R_thr` satisfying `IsGoodElt ... E_y C_y q` satisfies `IsStepGood`. -/
theorem isStepGood_of_isGoodElt_of_lt {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B)
    (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    {u : Fin k → G} {hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ}
    {R_thr : ℝ} {E_y : ℕ} {C_y C_h : ℝ} (hCh : 0 ≤ C_h)
    {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hqR : quotGleasonNorm B hBinv ρ q < R_thr)
    (hqg : IsGoodElt hBinv ρ u hu E_y C_y q) :
    IsStepGood hBinv ρ u hu R_thr E_y C_y C_h q := by
  refine ⟨q, hqR, hqg, le_rfl, ?_⟩
  rw [inv_mul_cancel]
  exact one_mem_noncommProgression _ fun i ↦
    div_nonneg (mul_nonneg hCh (quotGleasonNorm_nonneg _)) (gleasonNorm_nonneg _ _)

/-- Halving closure of `IsStepGood` with `C_h = 2 * C_step`: if `q * z` has norm `< ν(q) / 2`
and satisfies `IsStepGood` while `z⁻¹ ∈ P_k(C_step * ν(q) / ν(u i))`, then `q` satisfies
`IsStepGood`. -/
theorem isStepGood_of_halving {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    {u : Fin k → G} {hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ}
    (hupos : ∀ i, 0 < gleasonNorm B (u i))
    {R_thr : ℝ} {E_y : ℕ} {C_y C_step : ℝ} (hCstep : 0 < C_step)
    {q z : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hz_inv : z⁻¹ ∈ noncommProgression
      (fun i ↦ (QuotientGroup.mk ⟨u i, hu i⟩ :
        gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ))
      (fun i ↦ C_step * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i)))
    (hy_lt : quotGleasonNorm B hBinv ρ (q * z) < (1 / 2) * quotGleasonNorm B hBinv ρ q)
    (hy_good : IsStepGood hBinv ρ u hu R_thr E_y C_y (2 * C_step) (q * z)) :
    IsStepGood hBinv ρ u hu R_thr E_y C_y (2 * C_step) q := by
  obtain ⟨a, haR, hag, ha_le, hay⟩ := hy_good
  have hq_nn : 0 ≤ quotGleasonNorm B hBinv ρ q := quotGleasonNorm_nonneg _
  have hy_le_q : quotGleasonNorm B hBinv ρ (q * z) ≤ quotGleasonNorm B hBinv ρ q := by linarith
  refine ⟨a, haR, hag, ha_le.trans hy_le_q, ?_⟩
  have hprod : a⁻¹ * q = (a⁻¹ * (q * z)) * z⁻¹ := by group
  rw [hprod]
  have hmul := mul_mem_noncommProgression_add hay hz_inv
  refine noncommProgression_mono_scale _ (fun i ↦ ?_) hmul
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (hupos i))
  nlinarith

/-- Pointwise lifting of `IsStepGood` to `IsGoodElt`: in a step-`s` nilpotent quotient `Q`,
below `ρ_new`, every `IsStepGood` element has `q ^ E_new ∈ P_k(C_prev_new * ν(q) / ν(u i))`. -/
theorem isGoodElt_of_isStepGood {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B)
    {δ cConj cComm ρ : ℝ} [(gleasonCoreIn B hBinv ρ).Normal]
    (hcConj : 0 ≤ cConj) (hcComm : 0 ≤ cComm)
    {k : ℕ} (hk : 0 < k) {u : Fin k → G} {hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ}
    (hupos : ∀ i, 0 < gleasonNorm B (u i))
    {E_0 E_y E_new : ℕ} (hE0_div_Ey : E_0 ∣ E_y) (hEy_div_Enew : E_y ∣ E_new)
    {C_0 C_y C_h w0_norm R_mult ρ_new : ℝ}
    (hC0 : 0 < C_0) (hCy : 0 < C_y) (hw0_pos : 0 < w0_norm) (hR_ge : 1 ≤ R_mult)
    {L_2 : List (FreeGroup (Fin 2))} {C_L2 R_L2 : ℕ}
    (hmul2 : ∀ a b : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
      (a * b) ^ E_new = a ^ E_new * b ^ E_new *
        (L_2.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E_y).prod)
    (hL2_bd : ∀ a b : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
      (R_L2 : ℝ) * (quotGleasonNorm B hBinv ρ a + quotGleasonNorm B hBinv ρ b) < δ →
      ∀ w ∈ L_2, quotGleasonNorm B hBinv ρ (FreeGroup.lift ![a, b] w) ≤
        (C_L2 : ℝ) * cConj * cComm *
          quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ b)
    (hρ_δ : 3 * (R_L2 : ℝ) * ρ_new < δ)
    (hρ_comm : 2 * (C_L2 : ℝ) * cConj * cComm * R_mult * ρ_new < 1)
    (hmin0 : ∀ z : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
      quotGleasonNorm B hBinv ρ z < w0_norm →
      z ^ E_0 ∈ noncommProgression
        (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l, hu l⟩ :
          gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ)) ⟨0, hk⟩)
        (fun l ↦ C_0 * quotGleasonNorm B hBinv ρ z / gleasonNorm B (u (tailIdx ⟨0, hk⟩ l))))
    {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hqρ : quotGleasonNorm B hBinv ρ q < ρ_new)
    (hqg : IsStepGood hBinv ρ u hu (R_mult * w0_norm) E_y C_y C_h q) :
    IsGoodElt hBinv ρ u hu E_new
      (((E_new / E_y : ℕ) : ℝ) * C_y + (E_new : ℝ) * C_h +
        (L_2.length : ℝ) * ((E_y / E_0 : ℕ) : ℝ) * C_0) q := by
  let Q := gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ
  let uq : Fin k → Q := fun i ↦ QuotientGroup.mk ⟨u i, hu i⟩
  obtain ⟨a, haR, hag, ha_le, hah⟩ := hqg
  let h : Q := a⁻¹ * q
  have hq_eq : q = a * h := by dsimp only [h]; group
  have hh_le : quotGleasonNorm B hBinv ρ h ≤ 2 * quotGleasonNorm B hBinv ρ q := by
    have htri := quotGleasonNorm_mul_le (B := B) (hBinv := hBinv) (ρ := ρ) a⁻¹ q
    rw [quotGleasonNorm_inv] at htri
    linarith
  have haE_mem : a ^ E_new ∈ noncommProgression uq
      (fun i ↦ (((E_new / E_y : ℕ) : ℝ) * C_y) * quotGleasonNorm B hBinv ρ q /
        gleasonNorm B (u i)) := by
    have hpow : a ^ E_new = (a ^ E_y) ^ (E_new / E_y) := by
      rw [← pow_mul, Nat.mul_div_cancel' hEy_div_Enew]
    rw [hpow]
    have hm := pow_mem_noncommProgression_mul hag (E_new / E_y)
    refine noncommProgression_mono_scale uq (fun i ↦ ?_) hm
    have h1 : ((E_new / E_y : ℕ) : ℝ) * (C_y * quotGleasonNorm B hBinv ρ a /
        gleasonNorm B (u i)) =
        (((E_new / E_y : ℕ) : ℝ) * C_y) * quotGleasonNorm B hBinv ρ a /
        gleasonNorm B (u i) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha_le (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hCy)))
      (le_of_lt (hupos i))
  have hhE_mem : h ^ E_new ∈ noncommProgression uq
      (fun i ↦ ((E_new : ℝ) * C_h) * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i)) := by
    have hm := pow_mem_noncommProgression_mul hah E_new
    refine noncommProgression_mono_scale uq (fun i ↦ ?_) hm
    have : (E_new : ℝ) * (C_h * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i)) =
        ((E_new : ℝ) * C_h) * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i) := by ring
    linarith
  have hL_mem : ∀ x ∈ L_2.map (fun w ↦ (FreeGroup.lift ![a, h] w) ^ E_y),
      x ∈ noncommProgression uq
        (fun i ↦ (((E_y / E_0 : ℕ) : ℝ) * C_0) * quotGleasonNorm B hBinv ρ q /
          gleasonNorm B (u i)) := by
    intro x hx
    obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp hx
    let c : Q := FreeGroup.lift ![a, h] w
    have hsm_ah : (R_L2 : ℝ) *
        (quotGleasonNorm B hBinv ρ a + quotGleasonNorm B hBinv ρ h) < δ := by
      have hsum : quotGleasonNorm B hBinv ρ a + quotGleasonNorm B hBinv ρ h ≤
          3 * quotGleasonNorm B hBinv ρ q := by linarith
      have h1 : (R_L2 : ℝ) * (quotGleasonNorm B hBinv ρ a + quotGleasonNorm B hBinv ρ h) ≤
          3 * (R_L2 : ℝ) * quotGleasonNorm B hBinv ρ q := by
        have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg R_L2)
        linarith
      have h2 : 3 * (R_L2 : ℝ) * quotGleasonNorm B hBinv ρ q ≤ 3 * (R_L2 : ℝ) * ρ_new :=
        mul_le_mul_of_nonneg_left (le_of_lt hqρ) (by positivity)
      linarith
    have hc_le : quotGleasonNorm B hBinv ρ c ≤
        (C_L2 : ℝ) * cConj * cComm *
          quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ h :=
      hL2_bd a h hsm_ah w hwL
    have hcc_nn : 0 ≤ (C_L2 : ℝ) * cConj * cComm := by positivity
    have hq_nn : 0 ≤ quotGleasonNorm B hBinv ρ q := quotGleasonNorm_nonneg _
    have hc_lt_w0 : quotGleasonNorm B hBinv ρ c < w0_norm := by
      have h1 : quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ h ≤
          (R_mult * w0_norm) * (2 * ρ_new) := by
        have hhh : quotGleasonNorm B hBinv ρ h ≤ 2 * ρ_new := by linarith
        exact mul_le_mul (le_of_lt haR) hhh (quotGleasonNorm_nonneg _)
          (mul_nonneg (by linarith) (le_of_lt hw0_pos))
      have h2 : quotGleasonNorm B hBinv ρ c ≤
          (C_L2 : ℝ) * cConj * cComm * (R_mult * w0_norm * (2 * ρ_new)) := by
        have := mul_le_mul_of_nonneg_left h1 hcc_nn
        linarith
      have h3 : (C_L2 : ℝ) * cConj * cComm * (R_mult * w0_norm * (2 * ρ_new)) =
          (2 * (C_L2 : ℝ) * cConj * cComm * R_mult * ρ_new) * w0_norm := by ring
      have h4 : (2 * (C_L2 : ℝ) * cConj * cComm * R_mult * ρ_new) * w0_norm < 1 * w0_norm :=
        mul_lt_mul_of_pos_right hρ_comm hw0_pos
      linarith
    have hc_le_q : quotGleasonNorm B hBinv ρ c ≤ quotGleasonNorm B hBinv ρ q := by
      have h1 : quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ h ≤
          ρ_new * (2 * quotGleasonNorm B hBinv ρ q) := by
        have ha_lt_ρ : quotGleasonNorm B hBinv ρ a ≤ ρ_new := le_trans ha_le (le_of_lt hqρ)
        exact mul_le_mul ha_lt_ρ hh_le (quotGleasonNorm_nonneg _)
          (le_trans (quotGleasonNorm_nonneg _) ha_lt_ρ)
      have h2 : (C_L2 : ℝ) * cConj * cComm * (ρ_new * (2 * quotGleasonNorm B hBinv ρ q)) =
          (2 * (C_L2 : ℝ) * cConj * cComm * ρ_new) * quotGleasonNorm B hBinv ρ q := by ring
      have hfac1 : 2 * (C_L2 : ℝ) * cConj * cComm * ρ_new ≤ 1 := by
        have hρ_nn : 0 ≤ ρ_new := le_trans hq_nn (le_of_lt hqρ)
        have hmul_R : 2 * (C_L2 : ℝ) * cConj * cComm * ρ_new ≤
            2 * (C_L2 : ℝ) * cConj * cComm * R_mult * ρ_new := by
          have := mul_le_mul_of_nonneg_left hR_ge
            (by positivity : 0 ≤ 2 * (C_L2 : ℝ) * cConj * cComm)
          have := mul_le_mul_of_nonneg_right this hρ_nn
          linarith
        linarith
      have h3 : (C_L2 : ℝ) * cConj * cComm *
          quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ h ≤
          (2 * (C_L2 : ℝ) * cConj * cComm * ρ_new) * quotGleasonNorm B hBinv ρ q := by
        have := mul_le_mul_of_nonneg_left h1 hcc_nn
        linarith
      have h4 := mul_le_mul_of_nonneg_right hfac1 hq_nn
      linarith
    have hcE0_tail := hmin0 c hc_lt_w0
    have hcE0 : c ^ E_0 ∈ noncommProgression uq
        (fun i ↦ C_0 * quotGleasonNorm B hBinv ρ c / gleasonNorm B (u i)) :=
      noncommProgression_tailGen_subset uq ⟨0, hk⟩
        (fun i ↦ div_nonneg (mul_nonneg (le_of_lt hC0) (quotGleasonNorm_nonneg _))
          (le_of_lt (hupos i)))
        (fun _ ↦ le_rfl) hcE0_tail
    have hpow_c : c ^ E_y = (c ^ E_0) ^ (E_y / E_0) := by
      rw [← pow_mul, Nat.mul_div_cancel' hE0_div_Ey]
    change c ^ E_y ∈ _
    rw [hpow_c]
    have hm := pow_mem_noncommProgression_mul hcE0 (E_y / E_0)
    refine noncommProgression_mono_scale uq (fun i ↦ ?_) hm
    have h1 : ((E_y / E_0 : ℕ) : ℝ) *
        (C_0 * quotGleasonNorm B hBinv ρ c / gleasonNorm B (u i)) =
        (((E_y / E_0 : ℕ) : ℝ) * C_0) * quotGleasonNorm B hBinv ρ c / gleasonNorm B (u i) := by
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_le_q (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC0)))
      (le_of_lt (hupos i))
  have hprod_L := list_prod_mem_noncommProgression_mul hL_mem
  rw [List.length_map] at hprod_L
  rw [isGoodElt_iff]
  rw [show q ^ E_new = (a * h) ^ E_new from congrArg (· ^ E_new) hq_eq, hmul2 a h]
  have h12 := mul_mem_noncommProgression_add haE_mem hhE_mem
  have h123 := mul_mem_noncommProgression_add h12 hprod_L
  refine noncommProgression_mono_scale uq (fun i ↦ ?_) h123
  have : (((E_new / E_y : ℕ) : ℝ) * C_y) * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i) +
      ((E_new : ℝ) * C_h) * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i) +
      (L_2.length : ℝ) *
        ((((E_y / E_0 : ℕ) : ℝ) * C_0) * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i)) =
      (((E_new / E_y : ℕ) : ℝ) * C_y + (E_new : ℝ) * C_h +
        (L_2.length : ℝ) * ((E_y / E_0 : ℕ) : ℝ) * C_0) *
        quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i) := by ring
  linarith

end StepGoodHelpers

/-! ### Pass 1 Inductive Step and Full-Rank Stage Existence -/

section ProgressiveInduction

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Base step `0 → 1` of Pass 1. -/
theorem ProgressiveStage.step_zero {F : FiniteGleasonFrame S} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ)
    (h0d : 0 < Module.finrank ℝ (LieSpace M.D)) :
    Nonempty (ProgressiveStage F ρ 1) := by
  let st0 := progressiveStageZero F ρ
  obtain ⟨w_new, hw_pos, hw_lim, _, _, hw_min⟩ :=
    st0.exists_minimal_bad_elt hρ_pos hρ_le h0d (E_new := 1) le_rfl (C_new := 1) one_pos
      hρ_pos le_rfl
  obtain ⟨X₀, hX₀_ne, _, hw_X⟩ :=
    F.exists_oneParam_of_gleasonNorm_tendsto_zero hw_pos hw_lim
  have hli1 : LinearIndependent ℝ (Fin.cons X₀ (Fin.elim0 : Fin 0 → LieSpace M.D)) := by
    refine linearIndependent_finCons linearIndependent_empty_type ?_
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
    exact hX₀_ne
  refine ⟨{
    u := consSeq w_new Fin.elim0
    X := Fin.cons X₀ Fin.elim0
    hli := hli1
    hu_pos := fun i ↦ Fin.cases hw_pos (fun j ↦ Fin.elim0 j) i
    hu_lim := fun i ↦ Fin.cases hw_lim (fun j ↦ Fin.elim0 j) i
    hu_X := fun i ↦ Fin.cases hw_X (fun j ↦ Fin.elim0 j) i
    cRaw := 0
    hC_raw := le_rfl
    hraw := Filter.Eventually.of_forall fun _ _ _ _ i j hij ↦ False.elim (by omega)
    w := consSeq w_new Fin.elim0
    hw_pos := fun i ↦ Fin.cases hw_pos (fun j ↦ Fin.elim0 j) i
    hw_lim := fun i ↦ Fin.cases hw_lim (fun j ↦ Fin.elim0 j) i
    mPow := Fin.cons 1 Fin.elim0
    hM_pow := fun i ↦ Fin.cases le_rfl (fun j ↦ Fin.elim0 j) i
    hu_eq_pow := fun i n ↦ Fin.cases (by simp) (fun j ↦ Fin.elim0 j) i
    hmono_w := fun i j hij ↦ False.elim (by omega)
    ePrev := Fin.cons 1 Fin.elim0
    hE_prev := fun i ↦ Fin.cases le_rfl (fun j ↦ Fin.elim0 j) i
    hE_div := fun _ j ↦ Fin.cases dvd_rfl (fun l ↦ Fin.elim0 l) j
    hE_last := fun _ ↦ rfl
    cPrev := Fin.cons 1 Fin.elim0
    hC_prev := fun i ↦ Fin.cases one_pos (fun j ↦ Fin.elim0 j) i
    hmin := fun j ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) j
  }⟩
  refine hw_min.mono fun n hn hBinv _ hu_mem q hqlt ↦ ?_
  have hgood := hn hBinv (fun i ↦ Fin.elim0 i) q hqlt
  rw [isGoodElt_iff] at hgood
  have hprog : noncommProgression
      (tailGen (fun l : Fin 1 ↦ (QuotientGroup.mk
        ⟨consSeq w_new Fin.elim0 l n, hu_mem l⟩ :
        gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) 0)
      (fun l ↦ 1 * quotGleasonNorm (S.B n) hBinv ρ q /
        gleasonNorm (S.B n) (consSeq w_new Fin.elim0 (tailIdx 0 l) n)) =
      noncommProgression
        (fun i : Fin 0 ↦ (QuotientGroup.mk ⟨st0.u i n, Fin.elim0 i⟩ :
          gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
        (fun i : Fin 0 ↦ 1 * quotGleasonNorm (S.B n) hBinv ρ q /
          gleasonNorm (S.B n) (st0.u i n)) :=
    noncommProgression_congr_fin (by simp)
      (fun l ↦ Fin.elim0 (l.cast (by simp)))
      (fun l ↦ Fin.elim0 (l.cast (by simp)))
  simpa only [Fin.cons_zero, hprog] using hgood

/-- Inductive step `k → k + 1` of Pass 1 for `k ≥ 1`. -/
theorem ProgressiveStage.step_pos {F : FiniteGleasonFrame S} {ρ : ℝ} {s : ℕ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ)
    (hnilQ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
        IsNilpotentOfStep (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s)
    {k : ℕ} (hk : 0 < k) (st : ProgressiveStage F ρ k)
    (hkd : k < Module.finrank ℝ (LieSpace M.D)) :
    Nonempty (ProgressiveStage F ρ (k + 1)) := by
  classical
  let E_0 : ℕ := st.ePrev ⟨0, hk⟩
  have hE0 : 1 ≤ E_0 := st.hE_prev ⟨0, hk⟩
  let C_0 : ℝ := st.cPrev ⟨0, hk⟩
  have hC0 : 0 < C_0 := st.hC_prev ⟨0, hk⟩
  obtain ⟨C_ord, hC_ord_ge, hord_u⟩ := st.exists_ord_bound hk
  obtain ⟨M_div, C_step, hM_div, hC_step, hred_p1⟩ :=
    F.exists_small_word_p_one st.hli st.hu_pos st.hu_lim st.hu_X
  have hMdivR : (1 : ℝ) ≤ (M_div : ℝ) := by exact_mod_cast hM_div
  let R_mult : ℝ := (M_div : ℝ) * C_ord
  have hR_ge : 1 ≤ R_mult := by
    dsimp only [R_mult]; nlinarith
  let ε_red : ℝ := 1 / (2 * R_mult)
  have hε_red : 0 < ε_red := by dsimp only [ε_red]; positivity
  obtain ⟨Q_k, C_q, hQ_k, hC_q, hred_Q⟩ :=
    F.exists_small_word_uniform_Q st.hli st.hu_pos st.hu_lim st.hu_X
      (by linarith : 0 < C_ord) hε_red
  obtain ⟨E_1, L_1, hE1, hE0_div_E1, hL1_lcs, hmul1⟩ :=
    exists_mul_pow_eq_mul_prod_pow s E_0 hE0
  obtain ⟨C_L1, R_L1, hR_L1, hL1_bd⟩ := exists_quotGleasonNorm_list_eval_comm_le hL1_lcs
  let P_fac : ℕ := (Q_k ^ k).factorial
  have hP_fac : 1 ≤ P_fac := Nat.factorial_pos _
  let E_y : ℕ := P_fac * E_1
  have hEy : 1 ≤ E_y := Nat.mul_pos hP_fac hE1
  have hE0_div_Ey : E_0 ∣ E_y := dvd_trans hE0_div_E1 (dvd_mul_left E_1 P_fac)
  let C_y1 : ℝ := ((E_1 / E_0 : ℕ) : ℝ) * C_0 + (E_1 : ℝ) * C_q + (L_1.length : ℝ) * C_0
  let C_y : ℝ := max (((E_y / E_0 : ℕ) : ℝ) * C_0) ((P_fac : ℝ) * C_y1) + 1
  have hCy_pos : 0 < C_y := by
    have h1 : 0 ≤ ((E_y / E_0 : ℕ) : ℝ) * C_0 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC0)
    have h2 : ((E_y / E_0 : ℕ) : ℝ) * C_0 ≤
        max (((E_y / E_0 : ℕ) : ℝ) * C_0) ((P_fac : ℝ) * C_y1) := le_max_left _ _
    dsimp only [C_y]; linarith
  let C_h : ℝ := 2 * C_step
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; linarith
  obtain ⟨E_new, L_2, hEnew, hEy_div_Enew, hL2_lcs, hmul2⟩ :=
    exists_mul_pow_eq_mul_prod_pow s E_y hEy
  obtain ⟨C_L2, R_L2, hR_L2, hL2_bd⟩ := exists_quotGleasonNorm_list_eval_comm_le hL2_lcs
  let ρ_new : ℝ := min ρ
    (min (F.δ / (4 * (R_L2 : ℝ)))
      (1 / (2 * (C_L2 : ℝ) * F.cConj * F.cComm * R_mult + 1)))
  have hρ_new_pos : 0 < ρ_new := by
    have hR2 : (0 : ℝ) < (R_L2 : ℝ) := by exact_mod_cast hR_L2
    have h1 : 0 < F.δ / (4 * (R_L2 : ℝ)) := by have := F.δ_pos; positivity
    have h2 : 0 < 2 * (C_L2 : ℝ) * F.cConj * F.cComm * R_mult + 1 := by
      have := le_trans zero_le_one F.cConj_ge_one
      have := le_of_lt F.cComm_pos
      positivity
    dsimp only [ρ_new]
    exact lt_min hρ_pos (lt_min h1 (one_div_pos.mpr h2))
  have hρ_new_le : ρ_new ≤ ρ := min_le_left _ _
  have hρ_δ : 3 * (R_L2 : ℝ) * ρ_new < F.δ := by
    have hR2 : (0 : ℝ) < (R_L2 : ℝ) := by exact_mod_cast hR_L2
    have hle : ρ_new ≤ F.δ / (4 * (R_L2 : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : 3 * (R_L2 : ℝ) * ρ_new ≤ 3 * (R_L2 : ℝ) * (F.δ / (4 * (R_L2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : 3 * (R_L2 : ℝ) * (F.δ / (4 * (R_L2 : ℝ))) = (3 / 4) * F.δ := by
      field_simp [ne_of_gt hR2]
    linarith [F.δ_pos]
  have hρ_comm : 2 * (C_L2 : ℝ) * F.cConj * F.cComm * R_mult * ρ_new < 1 := by
    have hD : 0 < 2 * (C_L2 : ℝ) * F.cConj * F.cComm * R_mult + 1 := by
      have := le_trans zero_le_one F.cConj_ge_one
      have := le_of_lt F.cComm_pos
      positivity
    have hle : ρ_new ≤ 1 / (2 * (C_L2 : ℝ) * F.cConj * F.cComm * R_mult + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ hD).mp hle
    nlinarith
  let C_prev_new : ℝ := ((E_new / E_y : ℕ) : ℝ) * C_y + (E_new : ℝ) * C_h +
    (L_2.length : ℝ) * ((E_y / E_0 : ℕ) : ℝ) * C_0
  have hC_prev_new_pos : 0 < C_prev_new := by
    have h1 : 0 ≤ ((E_new / E_y : ℕ) : ℝ) * C_y :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hCy_pos)
    have h2 : 0 < (E_new : ℝ) * C_h := mul_pos (by exact_mod_cast hEnew) hCh_pos
    have h3 : 0 ≤ (L_2.length : ℝ) * ((E_y / E_0 : ℕ) : ℝ) * C_0 := by positivity
    dsimp only [C_prev_new]; linarith
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, 0 < gleasonNorm (S.B n) (st.u i n) :=
    Filter.eventually_all.mpr st.hu_pos
  have hu_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, gleasonNorm (S.B n) (st.u i n) < ρ := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact ((Metric.tendsto_nhds.mp (st.hu_lim i)) ρ hρ_pos).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  -- Step 1: pointwise lift from IsStepGood below ρ_new to IsGoodElt (E_new, C_prev_new)
  have hstep_to_good : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
        quotGleasonNorm (S.B n) hBinv ρ q < ρ_new →
        IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
          (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h q →
        IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_prev_new q := by
    refine (F.escape_sum.and (F.conj_le.and (F.comm_le.and (hnilQ.and
        (hu_pos_all.and ((st.hw_pos ⟨0, hk⟩).and (st.hmin ⟨0, hk⟩))))))).mono
      fun n ⟨hδn, hconjn, hcommn, hniln, huposn, hw0pos, hmin0n⟩
        hBinv _ hu_mem q hqρ hqg ↦ ?_
    exact isGoodElt_of_isStepGood hBinv
      (le_trans zero_le_one F.cConj_ge_one) (le_of_lt F.cComm_pos)
      hk huposn hE0_div_Ey hEy_div_Enew hC0 hCy_pos hw0pos hR_ge
      (hmul2 _ (hniln hBinv))
      (fun a b hsm w hw ↦ hL2_bd (seq.G n) hBinv
        (le_trans zero_le_one F.cConj_ge_one) (le_of_lt F.cComm_pos)
        hδn hconjn hcommn a b hsm w hw)
      hρ_δ hρ_comm (hmin0n hBinv hu_mem) hqρ hqg
  -- Step 2: pick an outside direction v and show it fails IsStepGood a.e.
  obtain ⟨v, Y_v, hv_pos, hv_lim, hYv_not, hv_Y⟩ :=
    F.exists_infinitesimal_dir_outside (span_range_ne_top_of_lt_finrank st.X hkd)
  have hv_lt_ρnew : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (v n) < ρ_new :=
    ((Metric.tendsto_nhds.mp hv_lim) ρ_new hρ_new_pos).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  have hv_not_step : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
        ¬ IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
          (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h
          (QuotientGroup.mk ⟨v n, hv_mem⟩) := by
    by_contra hnot
    have hstep_v : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
          IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
            (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h
            (QuotientGroup.mk ⟨v n, hv_mem⟩) :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
    have hgood_v : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
          IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_prev_new
            (QuotientGroup.mk ⟨v n, hv_mem⟩) := by
      refine (hstep_v.and (hv_lt_ρnew.and hstep_to_good)).mono
        fun n ⟨⟨hBinv, hinst, hu_mem, hv_mem, hsg⟩, hvρ, hlift⟩ ↦ ?_
      let _ := hinst
      have hqvρ : quotGleasonNorm (S.B n) hBinv ρ
          (QuotientGroup.mk ⟨v n, hv_mem⟩) < ρ_new := by
        rwa [quotGleasonNorm_mk]
      exact ⟨hBinv, hinst, hu_mem, hv_mem, hlift hBinv hu_mem _ hqvρ hsg⟩
    have hspan := F.mem_span_of_pow_mem_noncommProgression_of_raw_upperTriangular
      st.hu_pos st.hu_lim st.hu_X hv_pos hv_lim hv_Y st.hC_raw hC_prev_new_pos hEnew
      st.hraw hgood_v
    exact hYv_not hspan
  -- Step 3: choose minimal-norm witness w_new failing IsStepGood below ρ_new
  have hex_min : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ g : seq.G n,
        0 < gleasonNorm (S.B n) g ∧
        gleasonNorm (S.B n) g ≤ gleasonNorm (S.B n) (v n) ∧
        gleasonNorm (S.B n) g < ρ_new ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ),
          ¬ IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
            (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h
            (QuotientGroup.mk ⟨g, hg_mem⟩)) ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) g →
          IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
            (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h q) := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (hu_lt_ρ.and
        ((st.hw_pos ⟨0, hk⟩).and (hv_lt_ρnew.and hv_not_step)))))).mono
      fun n ⟨⟨hBfin, _, hBinv⟩, hδn, hconjn, huρ, hw0pos, hvρ, hvbad⟩ ↦ ?_
    let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := normal_gleasonCoreIn hρ_le hδn hconjn
    have hu_mem0 : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
      fun i ↦ Subgroup.subset_closure (huρ i)
    have hv_mem0 : v n ∈ gleasonBallSubgroup (S.B n) ρ :=
      Subgroup.subset_closure (lt_of_lt_of_le hvρ hρ_new_le)
    let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
    let R_thr := R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)
    have hRthr_pos : 0 < R_thr := mul_pos (by linarith) hw0pos
    let S_bad : Set Q :=
      {q : Q | quotGleasonNorm (S.B n) hBinv ρ q < ρ_new ∧
        ¬ IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem0 R_thr E_y C_y C_h q}
    have hSfin : S_bad.Finite :=
      (finite_quotGleasonBall hBfin hBinv hρ_le hδn).subset fun _ hq ↦
        lt_of_lt_of_le hq.1 hρ_new_le
    let qv : Q := QuotientGroup.mk ⟨v n, hv_mem0⟩
    have hqv_mem : qv ∈ hSfin.toFinset :=
      hSfin.mem_toFinset.mpr ⟨by simpa [qv] using hvρ, hvbad hBinv hu_mem0 hv_mem0⟩
    obtain ⟨qmin, hqmin_mem, hqmin_le⟩ :=
      Finset.exists_min_image hSfin.toFinset (quotGleasonNorm (S.B n) hBinv ρ) ⟨qv, hqv_mem⟩
    have hqmin_spec := hSfin.mem_toFinset.mp hqmin_mem
    obtain ⟨g_sub, hg_eq⟩ := QuotientGroup.mk_surjective qmin
    have hnorm_eq : gleasonNorm (S.B n) g_sub.val = quotGleasonNorm (S.B n) hBinv ρ qmin := by
      rw [← hg_eq, quotGleasonNorm_mk]
    have hqmin_ne1 : qmin ≠ 1 := by
      intro h1
      apply hqmin_spec.2
      rw [h1]
      exact isStepGood_one hBinv ρ _ hu_mem0 hRthr_pos E_y C_y C_h
    have hg_pos : 0 < gleasonNorm (S.B n) g_sub.val := by
      rw [hnorm_eq]
      exact lt_of_le_of_ne (quotGleasonNorm_nonneg _)
        (Ne.symm (mt (quotGleasonNorm_eq_zero_iff qmin).mp hqmin_ne1))
    have hg_le_v : gleasonNorm (S.B n) g_sub.val ≤ gleasonNorm (S.B n) (v n) := by
      rw [hnorm_eq]
      exact (hqmin_le qv hqv_mem).trans_eq (quotGleasonNorm_mk ⟨v n, hv_mem0⟩)
    refine ⟨g_sub.val, hg_pos, hg_le_v, hnorm_eq.symm ▸ hqmin_spec.1, ?_, ?_⟩
    · intro hBinv' _ hu_mem' hg_mem'
      have hq_same : (QuotientGroup.mk ⟨g_sub.val, hg_mem'⟩ : Q) = qmin := by rw [← hg_eq]
      simpa only [hq_same] using hqmin_spec.2
    · intro hBinv' _ hu_mem' q hqlt
      by_contra hbad_q
      have hq_lt_ρnew : quotGleasonNorm (S.B n) hBinv ρ q < ρ_new :=
        lt_trans hqlt (hnorm_eq.symm ▸ hqmin_spec.1)
      have hq_in : q ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr ⟨hq_lt_ρnew, hbad_q⟩
      have hle := hqmin_le q hq_in
      linarith
  let w_new : ∀ n, seq.G n := fun n ↦
    if h : ∃ g : seq.G n,
        0 < gleasonNorm (S.B n) g ∧
        gleasonNorm (S.B n) g ≤ gleasonNorm (S.B n) (v n) ∧
        gleasonNorm (S.B n) g < ρ_new ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ),
          ¬ IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
            (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h
            (QuotientGroup.mk ⟨g, hg_mem⟩)) ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) g →
          IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
            (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h q)
    then h.choose else 1
  have hw_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      0 < gleasonNorm (S.B n) (w_new n) ∧
      gleasonNorm (S.B n) (w_new n) ≤ gleasonNorm (S.B n) (v n) ∧
      gleasonNorm (S.B n) (w_new n) < ρ_new ∧
      (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (hg_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ),
        ¬ IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
          (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h
          (QuotientGroup.mk ⟨w_new n, hg_mem⟩)) ∧
      (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
        quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (w_new n) →
        IsStepGood hBinv ρ (fun i ↦ st.u i n) hu_mem
          (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) E_y C_y C_h q) :=
    hex_min.mono fun n hn ↦ by
      simpa only [w_new, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
  have hw_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w_new n) :=
    hw_ev.mono fun _ h ↦ h.1
  have hw_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (w_new n))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hv_sm := (Metric.tendsto_nhds.mp hv_lim) ε hε
    refine (hw_ev.and hv_sm).mono fun n ⟨⟨_, hle, _, _, _⟩, hvn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hvn ⊢
    exact lt_of_le_of_lt hle hvn
  have hw_lt_ρnew : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w_new n) < ρ_new :=
    hw_ev.mono fun _ h ↦ h.2.2.1
  have hw_bad := hw_ev.mono fun _ h ↦ h.2.2.2.1
  have hw_min := hw_ev.mono fun _ h ↦ h.2.2.2.2
  -- Step 4: monotonicity ν(st.w 0 n) ≤ ν(w_new n) a.e.
  have hw0_le_wnew : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) ≤ gleasonNorm (S.B n) (w_new n) := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (hu_lt_ρ.and (hu_pos_all.and
        ((st.hw_pos ⟨0, hk⟩).and ((st.hmin ⟨0, hk⟩).and (hw_lt_ρnew.and hw_bad)))))))).mono
      fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, huρ, huposn, hw0pos, hmin0n, hwρ, hwbadn⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := normal_gleasonCoreIn hρ_le hδn hconjn
    have hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
      fun i ↦ Subgroup.subset_closure (huρ i)
    have hw_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ :=
      Subgroup.subset_closure (lt_of_lt_of_le hwρ hρ_new_le)
    let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
    let uq : Fin k → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
    let qw : Q := QuotientGroup.mk ⟨w_new n, hw_mem⟩
    have hqw_lt : quotGleasonNorm (S.B n) hBinv ρ qw <
        gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
      rwa [quotGleasonNorm_mk]
    have hE0_tail := hmin0n hBinv hu_mem qw hqw_lt
    have hE0_mem : qw ^ E_0 ∈ noncommProgression uq
        (fun i ↦ C_0 * quotGleasonNorm (S.B n) hBinv ρ qw / gleasonNorm (S.B n) (st.u i n)) :=
      noncommProgression_tailGen_subset uq ⟨0, hk⟩
        (fun i ↦ div_nonneg (mul_nonneg (le_of_lt hC0) (quotGleasonNorm_nonneg _))
          (le_of_lt (huposn i)))
        (fun _ ↦ le_rfl) hE0_tail
    have hEy_mem : IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_y C_y qw := by
      rw [isGoodElt_iff]
      have hpow : qw ^ E_y = (qw ^ E_0) ^ (E_y / E_0) := by
        rw [← pow_mul, Nat.mul_div_cancel' hE0_div_Ey]
      rw [hpow]
      have hm := pow_mem_noncommProgression_mul hE0_mem (E_y / E_0)
      refine noncommProgression_mono_scale uq (fun i ↦ ?_) hm
      have hC_le : ((E_y / E_0 : ℕ) : ℝ) * C_0 ≤ C_y := by
        have := le_max_left (((E_y / E_0 : ℕ) : ℝ) * C_0) ((P_fac : ℝ) * C_y1)
        dsimp only [C_y]; linarith
      have h1 : ((E_y / E_0 : ℕ) : ℝ) *
          (C_0 * quotGleasonNorm (S.B n) hBinv ρ qw / gleasonNorm (S.B n) (st.u i n)) =
          (((E_y / E_0 : ℕ) : ℝ) * C_0) * quotGleasonNorm (S.B n) hBinv ρ qw /
            gleasonNorm (S.B n) (st.u i n) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (quotGleasonNorm_nonneg _)) (le_of_lt (huposn i))
    have hqw_lt_R : quotGleasonNorm (S.B n) hBinv ρ qw <
        R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
      have : gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) ≤
          R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by nlinarith
      linarith
    exact hwbadn hBinv hu_mem hw_mem
      (isStepGood_of_isGoodElt_of_lt hBinv ρ (le_of_lt hCh_pos) hqw_lt_R hEy_mem)
  -- Step 5: extract one-parameter direction Y_new of w_new and prove Y_new ∉ span(st.X)
  obtain ⟨Y_new, -, -, hw_Y⟩ :=
    F.exists_oneParam_of_gleasonNorm_tendsto_zero hw_pos hw_lim
  have hY_not : Y_new ∉ Submodule.span ℝ (Set.range st.X) := by
    intro hY_mem
    have hsplit : (∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (w_new n) < R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) ∨
        (∀ᶠ n in (ultraFilter : Filter ℕ),
          R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) ≤ gleasonNorm (S.B n) (w_new n)) :=
      Ultrafilter.eventually_or.mp (Filter.Eventually.of_forall fun n ↦ lt_or_ge _ _)
    rcases hsplit with hcase1 | hcase2
    · -- Case 1: ν(w_new) < R_mult * ν(st.w 0)
      have hu_le_w : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (st.u i n) ≤ C_ord * gleasonNorm (S.B n) (w_new n) := fun i ↦
        ((hord_u i).and hw0_le_wnew).mono fun n ⟨h1, h2⟩ ↦
          h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      obtain ⟨p, q_fn, hp_ge, hp_le, hq_bd, hr_lt⟩ :=
        hred_Q w_new Y_new hw_pos hw_lim hw_Y hY_mem hu_le_w
      have hq_bd_all := Filter.eventually_all.mpr hq_bd
      have hsmall_L1 : ∀ᶠ n in (ultraFilter : Filter ℕ),
          (R_L1 : ℝ) * (2 + (Q_k ^ k : ℝ)) * gleasonNorm (S.B n) (w_new n) < F.δ ∧
          (C_L1 : ℝ) * F.cConj * F.cComm * (1 + (Q_k ^ k : ℝ)) *
            gleasonNorm (S.B n) (w_new n) < 1 := by
        let K1 : ℝ := (R_L1 : ℝ) * (2 + (Q_k ^ k : ℝ)) + 1
        let K2 : ℝ := (C_L1 : ℝ) * F.cConj * F.cComm * (1 + (Q_k ^ k : ℝ)) + 1
        have hK1 : 0 < K1 := by dsimp only [K1]; positivity
        have hK2 : 0 < K2 := by
          have := le_trans zero_le_one F.cConj_ge_one
          have := le_of_lt F.cComm_pos
          dsimp only [K2]; positivity
        have h1 := (Metric.tendsto_nhds.mp hw_lim) (F.δ / K1) (div_pos F.δ_pos hK1)
        have h2 := (Metric.tendsto_nhds.mp hw_lim) (1 / K2) (one_div_pos.mpr hK2)
        refine (h1.and h2).mono fun n ⟨h1n, h2n⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at h1n h2n
        have ha := (lt_div_iff₀' hK1).mp h1n
        have hb := (lt_div_iff₀' hK2).mp h2n
        dsimp only [K1, K2] at ha hb
        exact ⟨by nlinarith [gleasonNorm_nonneg (S.B n) (w_new n)],
          by nlinarith [gleasonNorm_nonneg (S.B n) (w_new n)]⟩
      have hfalse : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
        refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (F.comm_le.and (hnilQ.and
            (hu_lt_ρ.and (hu_pos_all.and ((st.hw_pos ⟨0, hk⟩).and ((st.hmin ⟨0, hk⟩).and
              (hw_pos.and (hw_lt_ρnew.and (hw_bad.and (hcase1.and
                (hq_bd_all.and (hr_lt.and hsmall_L1))))))))))))))).mono
          fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, hcommn, hniln, huρ, huposn, hw0pos, hmin0n,
            hwposn, hwρ, hwbadn, hltR, hqbdn, hrltn, hsm1⟩ ↦ ?_
        let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := normal_gleasonCoreIn hρ_le hδn hconjn
        have hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
          fun i ↦ Subgroup.subset_closure (huρ i)
        have hw_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ :=
          Subgroup.subset_closure (lt_of_lt_of_le hwρ hρ_new_le)
        let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
        let uq : Fin k → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
        let qw : Q := QuotientGroup.mk ⟨w_new n, hw_mem⟩
        let z_inv : Q := evalOrderedBox uq (fun i ↦ -q_fn i n)
        let r : Q := qw ^ p * z_inv
        let h_q : Q := z_inv⁻¹
        have hqp_eq : qw ^ p = r * h_q := by dsimp only [r, h_q]; group
        have hsub_r : (⟨w_new n, hw_mem⟩ : gleasonBallSubgroup (S.B n) ρ) ^ p *
            evalOrderedBox (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
              (fun i ↦ -q_fn i n) =
            ⟨w_new n ^ p * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod,
              Subgroup.mul_mem _ (Subgroup.pow_mem _ hw_mem p)
                (Subgroup.list_prod_mem _ fun x hx ↦ by
                  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
                  exact Subgroup.zpow_mem _ (hu_mem i) _)⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_mul, Subgroup.coe_pow]
          congr 1
          exact map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ _
        have hr_norm : quotGleasonNorm (S.B n) hBinv ρ r =
            gleasonNorm (S.B n)
              (w_new n ^ p * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod) := by
          have hr_mk : r = QuotientGroup.mk
              ((⟨w_new n, hw_mem⟩ : gleasonBallSubgroup (S.B n) ρ) ^ p *
                evalOrderedBox
                  (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
                  (fun i ↦ -q_fn i n)) := by
            let π := QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)
            change (π ⟨w_new n, hw_mem⟩) ^ p *
                evalOrderedBox (π ∘ fun i ↦ ⟨st.u i n, hu_mem i⟩)
                (fun i ↦ -q_fn i n) = π _
            rw [map_mul, map_pow, map_evalOrderedBox]
          rw [hr_mk, hsub_r, quotGleasonNorm_mk]
        have hr_lt_eps : quotGleasonNorm (S.B n) hBinv ρ r <
            ε_red * gleasonNorm (S.B n) (w_new n) := by rwa [hr_norm]
        have hr_lt_w0 : quotGleasonNorm (S.B n) hBinv ρ r <
            gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
          have h1 : ε_red * gleasonNorm (S.B n) (w_new n) <
              ε_red * (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) :=
            mul_lt_mul_of_pos_left hltR hε_red
          have h2 : ε_red * (R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n)) =
              (1 / 2) * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
            dsimp only [ε_red]; field_simp [show R_mult ≠ 0 by linarith]
          linarith
        have hr_lt_wnew : quotGleasonNorm (S.B n) hBinv ρ r < gleasonNorm (S.B n) (w_new n) := by
          have hε1 : ε_red ≤ 1 := by
            dsimp only [ε_red]; rw [div_le_one (by linarith)]; linarith
          have := mul_le_mul_of_nonneg_right hε1 (le_of_lt hwposn)
          linarith
        have hhq_le : quotGleasonNorm (S.B n) hBinv ρ h_q ≤
            (1 + (Q_k ^ k : ℝ)) * gleasonNorm (S.B n) (w_new n) := by
          have heq : h_q = r⁻¹ * qw ^ p := by dsimp only [r, h_q]; group
          rw [heq]
          have htri :=
            quotGleasonNorm_mul_le (B := S.B n) (hBinv := hBinv) (ρ := ρ) r⁻¹ (qw ^ p)
          rw [quotGleasonNorm_inv] at htri
          have hp_bd := quotGleasonNorm_pow_le (B := S.B n) (hBinv := hBinv) (ρ := ρ) qw p
          rw [quotGleasonNorm_mk] at hp_bd
          have hpR : (p : ℝ) ≤ (Q_k ^ k : ℝ) := by exact_mod_cast hp_le
          have := mul_le_mul_of_nonneg_right hpR (le_of_lt hwposn)
          linarith
        have hhq_mem : h_q ∈ noncommProgression uq
            (fun i ↦ C_q * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) := by
          dsimp only [h_q]
          rw [← inv_noncommProgression uq]
          refine Set.inv_mem_inv.mpr
            (evalOrderedBox_mem_noncommProgression_of_abs_le uq fun i ↦ ?_)
          rw [Int.cast_neg, abs_neg, le_div_iff₀ (huposn i)]
          exact hqbdn i
        have hrE0 : r ^ E_0 ∈ noncommProgression uq
            (fun i ↦ C_0 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) := by
          have ht := hmin0n hBinv hu_mem r hr_lt_w0
          have hm := noncommProgression_tailGen_subset uq ⟨0, hk⟩
            (fun i ↦ div_nonneg (mul_nonneg (le_of_lt hC0) (quotGleasonNorm_nonneg _))
              (le_of_lt (huposn i))) (fun _ ↦ le_rfl) ht
          exact noncommProgression_mono_scale uq (fun i ↦ div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_of_lt hr_lt_wnew) (le_of_lt hC0))
            (le_of_lt (huposn i))) hm
        have hrE1 : r ^ E_1 ∈ noncommProgression uq
            (fun i ↦ (((E_1 / E_0 : ℕ) : ℝ) * C_0) * gleasonNorm (S.B n) (w_new n) /
              gleasonNorm (S.B n) (st.u i n)) := by
          have hpow : r ^ E_1 = (r ^ E_0) ^ (E_1 / E_0) := by
            rw [← pow_mul, Nat.mul_div_cancel' hE0_div_E1]
          rw [hpow]
          refine noncommProgression_mono_scale uq (fun i ↦ ?_)
            (pow_mem_noncommProgression_mul hrE0 (E_1 / E_0))
          have : ((E_1 / E_0 : ℕ) : ℝ) *
              (C_0 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) =
              (((E_1 / E_0 : ℕ) : ℝ) * C_0) * gleasonNorm (S.B n) (w_new n) /
              gleasonNorm (S.B n) (st.u i n) := by ring
          linarith
        have hhE1 : h_q ^ E_1 ∈ noncommProgression uq
            (fun i ↦ ((E_1 : ℝ) * C_q) * gleasonNorm (S.B n) (w_new n) /
              gleasonNorm (S.B n) (st.u i n)) := by
          refine noncommProgression_mono_scale uq (fun i ↦ ?_)
            (pow_mem_noncommProgression_mul hhq_mem E_1)
          have : (E_1 : ℝ) *
              (C_q * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) =
              ((E_1 : ℝ) * C_q) * gleasonNorm (S.B n) (w_new n) /
                gleasonNorm (S.B n) (st.u i n) := by
            ring
          linarith
        have hL1_mem : ∀ x ∈ L_1.map (fun w ↦ (FreeGroup.lift ![r, h_q] w) ^ E_0),
            x ∈ noncommProgression uq
              (fun i ↦ C_0 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) := by
          intro x hx
          obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp hx
          let c : Q := FreeGroup.lift ![r, h_q] w
          have hsm_rh : (R_L1 : ℝ) * (quotGleasonNorm (S.B n) hBinv ρ r +
              quotGleasonNorm (S.B n) hBinv ρ h_q) < F.δ := by
            have hsum : quotGleasonNorm (S.B n) hBinv ρ r +
                quotGleasonNorm (S.B n) hBinv ρ h_q ≤
                (2 + (Q_k ^ k : ℝ)) * gleasonNorm (S.B n) (w_new n) := by linarith
            have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg R_L1)
            linarith [hsm1.1]
          have hc_le : quotGleasonNorm (S.B n) hBinv ρ c ≤
              (C_L1 : ℝ) * F.cConj * F.cComm *
                quotGleasonNorm (S.B n) hBinv ρ r * quotGleasonNorm (S.B n) hBinv ρ h_q :=
            hL1_bd (seq.G n) hBinv (le_trans zero_le_one F.cConj_ge_one) (le_of_lt F.cComm_pos)
              hδn hconjn hcommn r h_q hsm_rh w hwL
          have hcc_nn : 0 ≤ (C_L1 : ℝ) * F.cConj * F.cComm := by
            have := le_trans zero_le_one F.cConj_ge_one
            have := le_of_lt F.cComm_pos
            positivity
          have hc_le_r : quotGleasonNorm (S.B n) hBinv ρ c ≤
              quotGleasonNorm (S.B n) hBinv ρ r := by
            have h1 : (C_L1 : ℝ) * F.cConj * F.cComm * quotGleasonNorm (S.B n) hBinv ρ r *
                quotGleasonNorm (S.B n) hBinv ρ h_q ≤
                ((C_L1 : ℝ) * F.cConj * F.cComm * (1 + (Q_k ^ k : ℝ)) *
                  gleasonNorm (S.B n) (w_new n)) * quotGleasonNorm (S.B n) hBinv ρ r := by
              have hmul := mul_le_mul_of_nonneg_left hhq_le
                (mul_nonneg hcc_nn (quotGleasonNorm_nonneg r))
              linarith
            have h2 := mul_le_mul_of_nonneg_right (le_of_lt hsm1.2) (quotGleasonNorm_nonneg r)
            linarith
          have hc_lt_w0 : quotGleasonNorm (S.B n) hBinv ρ c <
              gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) :=
            lt_of_le_of_lt hc_le_r hr_lt_w0
          have hc_le_wnew : quotGleasonNorm (S.B n) hBinv ρ c ≤ gleasonNorm (S.B n) (w_new n) :=
            hc_le_r.trans (le_of_lt hr_lt_wnew)
          have ht := hmin0n hBinv hu_mem c hc_lt_w0
          have hm := noncommProgression_tailGen_subset uq ⟨0, hk⟩
            (fun i ↦ div_nonneg (mul_nonneg (le_of_lt hC0) (quotGleasonNorm_nonneg _))
              (le_of_lt (huposn i))) (fun _ ↦ le_rfl) ht
          exact noncommProgression_mono_scale uq (fun i ↦ div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc_le_wnew (le_of_lt hC0)) (le_of_lt (huposn i))) hm
        have hL1_prod := list_prod_mem_noncommProgression_mul hL1_mem
        rw [List.length_map] at hL1_prod
        have hqpE1 : qw ^ (p * E_1) ∈ noncommProgression uq
            (fun i ↦ C_y1 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) := by
          rw [pow_mul, hqp_eq, hmul1 Q (hniln hBinv) r h_q]
          have h123 := mul_mem_noncommProgression_add
            (mul_mem_noncommProgression_add hrE1 hhE1) hL1_prod
          refine noncommProgression_mono_scale uq (fun i ↦ ?_) h123
          have : (((E_1 / E_0 : ℕ) : ℝ) * C_0) * gleasonNorm (S.B n) (w_new n) /
                gleasonNorm (S.B n) (st.u i n) +
              ((E_1 : ℝ) * C_q) * gleasonNorm (S.B n) (w_new n) /
                gleasonNorm (S.B n) (st.u i n) +
              (L_1.length : ℝ) *
                (C_0 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) =
              C_y1 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n) := by
            dsimp only [C_y1]; ring
          linarith
        have hEy_good : IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_y C_y qw := by
          rw [isGoodElt_iff]
          have hp_dvd : p ∣ P_fac := Nat.dvd_factorial hp_ge hp_le
          have hpow : qw ^ E_y = (qw ^ (p * E_1)) ^ (P_fac / p) := by
            rw [← pow_mul]
            congr 1
            calc E_y = (p * (P_fac / p)) * E_1 := by rw [Nat.mul_div_cancel' hp_dvd]
              _ = (p * E_1) * (P_fac / p) := by ring
          rw [hpow, quotGleasonNorm_mk]
          refine noncommProgression_mono_scale uq (fun i ↦ ?_)
            (pow_mem_noncommProgression_mul hqpE1 (P_fac / p))
          have hdiv_le : ((P_fac / p : ℕ) : ℝ) ≤ (P_fac : ℝ) := by
            exact_mod_cast Nat.div_le_self P_fac p
          have hCy1_nn : 0 ≤ C_y1 := by
            dsimp only [C_y1]; positivity
          have hC_le : ((P_fac / p : ℕ) : ℝ) * C_y1 ≤ C_y := by
            have h1 := mul_le_mul_of_nonneg_right hdiv_le hCy1_nn
            have h2 := le_max_right (((E_y / E_0 : ℕ) : ℝ) * C_0) ((P_fac : ℝ) * C_y1)
            dsimp only [C_y]; linarith
          have h1 : ((P_fac / p : ℕ) : ℝ) *
              (C_y1 * gleasonNorm (S.B n) (w_new n) / gleasonNorm (S.B n) (st.u i n)) =
              (((P_fac / p : ℕ) : ℝ) * C_y1) * gleasonNorm (S.B n) (w_new n) /
                gleasonNorm (S.B n) (st.u i n) := by ring
          rw [h1]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (le_of_lt hwposn)) (le_of_lt (huposn i))
        have hqw_lt_R : quotGleasonNorm (S.B n) hBinv ρ qw <
            R_mult * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
          rwa [quotGleasonNorm_mk]
        exact hwbadn hBinv hu_mem hw_mem
          (isStepGood_of_isGoodElt_of_lt hBinv ρ (le_of_lt hCh_pos) hqw_lt_R hEy_good)
      exact (Ultrafilter.neBot _).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
    · -- Case 2: R_mult * ν(st.w 0) ≤ ν(w_new), so p = 1 halving applies directly!
      have hu_small : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (st.u i n) ≤ (1 / (M_div : ℝ)) * gleasonNorm (S.B n) (w_new n) :=
        fun i ↦ ((hord_u i).and hcase2).mono fun n ⟨h1, h2⟩ ↦ by
          have hMpos : (0 : ℝ) < (M_div : ℝ) := by linarith
          have h3 : (M_div : ℝ) * gleasonNorm (S.B n) (st.u i n) ≤
              gleasonNorm (S.B n) (w_new n) := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hMpos)
            dsimp only [R_mult] at h2
            linarith
          have h4 := (le_div_iff₀' hMpos).mpr h3
          simpa [one_div, div_eq_inv_mul] using h4
      obtain ⟨q_fn, hq_bd, hy_lt⟩ :=
        hred_p1 w_new Y_new hw_pos hw_lim hw_Y hY_mem hu_small
      have hq_bd_all := Filter.eventually_all.mpr hq_bd
      have hfalse : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
        refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (hu_lt_ρ.and (hu_pos_all.and
            (hw_pos.and (hw_lt_ρnew.and (hw_bad.and (hw_min.and (hq_bd_all.and hy_lt)))))))))).mono
          fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, huρ, huposn, hwposn, hwρ, hwbadn, hwminn,
            hqbdn, hyltn⟩ ↦ ?_
        let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := normal_gleasonCoreIn hρ_le hδn hconjn
        have hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
          fun i ↦ Subgroup.subset_closure (huρ i)
        have hw_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ :=
          Subgroup.subset_closure (lt_of_lt_of_le hwρ hρ_new_le)
        let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
        let uq : Fin k → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
        let qw : Q := QuotientGroup.mk ⟨w_new n, hw_mem⟩
        let z : Q := evalOrderedBox uq (fun i ↦ -q_fn i n)
        have hsub_y : (⟨w_new n, hw_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
            evalOrderedBox (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
              (fun i ↦ -q_fn i n) =
            ⟨w_new n * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod,
              Subgroup.mul_mem _ hw_mem
                (Subgroup.list_prod_mem _ fun x hx ↦ by
                  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
                  exact Subgroup.zpow_mem _ (hu_mem i) _)⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_mul]
          congr 1
          exact map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ _
        have hy_norm : quotGleasonNorm (S.B n) hBinv ρ (qw * z) =
            gleasonNorm (S.B n) (w_new n * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod) := by
          have hy_mk : qw * z = QuotientGroup.mk
              ((⟨w_new n, hw_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
                evalOrderedBox
                  (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
                  (fun i ↦ -q_fn i n)) := by
            let π := QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)
            change π ⟨w_new n, hw_mem⟩ *
                evalOrderedBox (π ∘ fun i ↦ ⟨st.u i n, hu_mem i⟩)
                (fun i ↦ -q_fn i n) = π _
            rw [map_mul, map_evalOrderedBox]
          rw [hy_mk, hsub_y, quotGleasonNorm_mk]
        have hy_lt_half : quotGleasonNorm (S.B n) hBinv ρ (qw * z) <
            (1 / 2) * quotGleasonNorm (S.B n) hBinv ρ qw := by
          rw [hy_norm, quotGleasonNorm_mk]; exact hyltn
        have hy_lt_w : quotGleasonNorm (S.B n) hBinv ρ (qw * z) <
            gleasonNorm (S.B n) (w_new n) := by
          rw [hy_norm]; linarith
        have hy_step := hwminn hBinv hu_mem (qw * z) hy_lt_w
        have hz_inv : z⁻¹ ∈ noncommProgression uq
            (fun i ↦ C_step * quotGleasonNorm (S.B n) hBinv ρ qw /
              gleasonNorm (S.B n) (st.u i n)) := by
          rw [← inv_noncommProgression uq, quotGleasonNorm_mk]
          refine Set.inv_mem_inv.mpr
            (evalOrderedBox_mem_noncommProgression_of_abs_le uq fun i ↦ ?_)
          rw [Int.cast_neg, abs_neg, le_div_iff₀ (huposn i)]
          exact hqbdn i
        exact hwbadn hBinv hu_mem hw_mem
          (isStepGood_of_halving hBinv ρ huposn hC_step hz_inv hy_lt_half hy_step)
      exact (Ultrafilter.neBot _).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
  -- Step 6: commutator power lifting and rescaled one-parameter direction for w_new ^ M_new
  have hdiv_all : ∀ j : Fin k, st.ePrev j ∣ E_new := fun j ↦
    dvd_trans (st.hE_div hk j) (dvd_trans hE0_div_Ey hEy_div_Enew)
  obtain ⟨M_new, C_raw_new, hM_new, hC_raw_new, hraw_new⟩ :=
    st.exists_raw_upperTriangular_cons hρ_pos hnilQ hw_lim hEnew hdiv_all
  obtain ⟨hu0_pos, hu0_lim, _, c_pow, hc_pow_pos, hu0_X⟩ :=
    F.exists_oneParam_pow_smul hw_pos hw_lim hw_Y hM_new
  have hX0_not : c_pow • Y_new ∉ Submodule.span ℝ (Set.range st.X) := by
    intro hmem
    have h1 := Submodule.smul_mem _ c_pow⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pow_pos), one_smul] at h1
    exact hY_not h1
  -- Step 7: assemble ProgressiveStage F ρ (k + 1)
  refine ⟨{
    u := consSeq (fun m ↦ w_new m ^ M_new) st.u
    X := Fin.cons (c_pow • Y_new) st.X
    hli := linearIndependent_finCons st.hli hX0_not
    hu_pos := fun i ↦ Fin.cases hu0_pos st.hu_pos i
    hu_lim := fun i ↦ Fin.cases hu0_lim st.hu_lim i
    hu_X := fun i ↦ Fin.cases hu0_X st.hu_X i
    cRaw := C_raw_new
    hC_raw := hC_raw_new
    hraw := hraw_new
    w := consSeq w_new st.w
    hw_pos := fun j ↦ Fin.cases hw_pos st.hw_pos j
    hw_lim := fun j ↦ Fin.cases hw_lim st.hw_lim j
    mPow := Fin.cons M_new st.mPow
    hM_pow := fun j ↦ Fin.cases hM_new st.hM_pow j
    hu_eq_pow := fun j n ↦ Fin.cases rfl (fun j' ↦ st.hu_eq_pow j' n) j
    hmono_w := fun i j hij ↦ ?_
    ePrev := Fin.cons E_new st.ePrev
    hE_prev := fun j ↦ Fin.cases hEnew st.hE_prev j
    hE_div := fun _ j ↦ Fin.cases dvd_rfl hdiv_all j
    hE_last := fun _ ↦ ?_
    cPrev := Fin.cons C_prev_new st.cPrev
    hC_prev := fun j ↦ Fin.cases hC_prev_new_pos st.hC_prev j
    hmin := fun j ↦ ?_
  }⟩
  · -- hmono_w
    refine Fin.cases ?_ (fun j' ↦ ?_) j hij
    · intro hlt; exact False.elim (Fin.not_lt_zero i hlt)
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro _
        have hj'_le_0 : ∀ᶠ n in (ultraFilter : Filter ℕ),
            gleasonNorm (S.B n) (st.w j' n) ≤ gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
          by_cases h0 : j' = ⟨0, hk⟩
          · subst h0; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
          · exact st.hmono_w ⟨0, hk⟩ j'
              (show (0 : ℕ) < j'.val from Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz))
        exact (hj'_le_0.and hw0_le_wnew).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
      · intro hij'
        exact st.hmono_w i' j' (Fin.succ_lt_succ_iff.mp hij')
  · -- hE_last
    have hidx : (⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) one_pos⟩ : Fin (k + 1)) =
        (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).succ := by
      apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hidx, Fin.cons_succ]
    exact st.hE_last hk
  · -- hmin
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · refine (hw_lt_ρnew.and (hw_min.and hstep_to_good)).mono
        fun n ⟨hwρ, hwminn, hliftn⟩ hBinv _ hu_mem q hqlt ↦ ?_
      let hu_st : ∀ l : Fin k, st.u l n ∈ gleasonBallSubgroup (S.B n) ρ :=
        fun l ↦ hu_mem l.succ
      have hqlt' : quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (w_new n) := hqlt
      have hsg := hwminn hBinv hu_st q hqlt'
      have hgood := hliftn hBinv hu_st q (lt_trans hqlt' hwρ) hsg
      rw [isGoodElt_iff] at hgood
      have hrank : (k + 1) - ((0 : Fin (k + 1)).val + 1) = k := by simp
      have hprog : noncommProgression
          (tailGen (fun l : Fin (k + 1) ↦ (QuotientGroup.mk
            ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u l n, hu_mem l⟩ :
            gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) 0)
          (fun l ↦ C_prev_new * quotGleasonNorm (S.B n) hBinv ρ q /
            gleasonNorm (S.B n)
              (consSeq (fun m ↦ w_new m ^ M_new) st.u (tailIdx 0 l) n)) =
          noncommProgression
            (fun l : Fin k ↦ (QuotientGroup.mk ⟨st.u l n, hu_st l⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
            (fun l : Fin k ↦ C_prev_new * quotGleasonNorm (S.B n) hBinv ρ q /
              gleasonNorm (S.B n) (st.u l n)) :=
        noncommProgression_congr_fin hrank
          (fun l ↦ by simp only [tailGen_apply, tailIdx_zero_cast]; rfl)
          (fun l ↦ by simp only [tailIdx_zero_cast, consSeq_succ])
      simpa only [Fin.cons_zero, hprog] using hgood
    · refine (st.hmin j').mono fun n hminn hBinv _ hu_mem q hqlt ↦ ?_
      let hu_st : ∀ l : Fin k, st.u l n ∈ gleasonBallSubgroup (S.B n) ρ :=
        fun l ↦ hu_mem l.succ
      have hprev := hminn hBinv hu_st q hqlt
      have hrank : (k + 1) - (j'.succ.val + 1) = k - (j'.val + 1) := by
        simp only [Fin.val_succ]; omega
      have hprog : noncommProgression
          (tailGen (fun l : Fin (k + 1) ↦ (QuotientGroup.mk
            ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u l n, hu_mem l⟩ :
            gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j'.succ)
          (fun l ↦ st.cPrev j' * quotGleasonNorm (S.B n) hBinv ρ q /
            gleasonNorm (S.B n)
              (consSeq (fun m ↦ w_new m ^ M_new) st.u (tailIdx j'.succ l) n)) =
          noncommProgression
            (tailGen (fun l : Fin k ↦ (QuotientGroup.mk ⟨st.u l n, hu_st l⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j')
            (fun l ↦ st.cPrev j' * quotGleasonNorm (S.B n) hBinv ρ q /
              gleasonNorm (S.B n) (st.u (tailIdx j' l) n)) :=
        noncommProgression_congr_fin hrank
          (fun l ↦ by simp only [tailGen_apply, tailIdx_finSucc_cast]; rfl)
          (fun l ↦ by simp only [tailIdx_finSucc_cast, consSeq_succ])
      simpa only [Fin.cons_succ, hprog] using hprev

/-- Combined Pass 1 inductive step `k → k + 1`. -/
theorem ProgressiveStage.step {F : FiniteGleasonFrame S} {ρ : ℝ} {s : ℕ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ)
    (hnilQ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
        IsNilpotentOfStep (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s)
    {k : ℕ} (st : ProgressiveStage F ρ k)
    (hkd : k < Module.finrank ℝ (LieSpace M.D)) :
    Nonempty (ProgressiveStage F ρ (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ProgressiveStage.step_zero hρ_pos hρ_le hkd
  · exact st.step_pos hρ_pos hρ_le hnilQ hk hkd

/-- **Pass 1 Completion**: inside any step-`s` nilpotent Gleason ball quotient `Q_n`
(`0 < ρ ≤ F.δ`), there exists a full-rank
`ProgressiveStage F ρ (Module.finrank ℝ (LieSpace M.D))`. -/
theorem FiniteGleasonFrame.exists_progressiveStage (F : FiniteGleasonFrame S) {ρ : ℝ} {s : ℕ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ)
    (hnilQ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
        IsNilpotentOfStep (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s) :
    Nonempty (ProgressiveStage F ρ (Module.finrank ℝ (LieSpace M.D))) := by
  have hrec : ∀ k : ℕ, k ≤ Module.finrank ℝ (LieSpace M.D) →
      Nonempty (ProgressiveStage F ρ k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨progressiveStageZero F ρ⟩
    | succ k ih =>
      intro hk
      obtain ⟨st⟩ := ih (Nat.le_of_succ_le hk)
      exact st.step hρ_pos hρ_le hnilQ hk
  exact hrec _ le_rfl

end ProgressiveInduction

end Group
