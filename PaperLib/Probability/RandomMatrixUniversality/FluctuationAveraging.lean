module

public import PaperLib.Probability.RandomMatrixUniversality.LoneIndexExpansion

/-!
# Fluctuation Averaging for Wigner Resolvent Diagonal Inverses

This module proves the Benaych-Georges–Knowles (2016) Appendix B fluctuation averaging bound for
the row/column fluctuations `Q_i ((G_{ii})⁻¹)` of a Hermitian Wigner matrix on the product space
`Measure.pi μ`.

## Main Results
* `ProbabilityTheory.integral_norm_avg_rowColFluct_invDiag_pow_le`: `2p`-th moment bound
  `∫ ‖N⁻¹ ∑_i Q_i ((G_{ii})⁻¹)‖^(2p) ≤ C_good * Φ^(4p) + C_bad * P(Ξᶜ)^(1 / (4p))`.
* `ProbabilityTheory.measureReal_gt_avg_rowColFluct_invDiag_le`: Markov tail corollary.
-/

open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

variable {N : ℕ}

/-! ### Per-Factor `L^{2p}` Bounds on the Good and Bad Events -/

private lemma pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    a ^ m + b ^ m ≤ (a + b) ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n' =>
      have hih := ih (by omega)
      have ha1 : a ^ (n' + 1) ≤ (a + b) ^ (n' + 1) :=
        pow_le_pow_left₀ ha (by linarith) _
      have hb1 : b ^ (n' + 1) ≤ (a + b) ^ (n' + 1) :=
        pow_le_pow_left₀ hb (by linarith) _
      rw [pow_succ a, pow_succ b, pow_succ (a + b)]
      nlinarith

private lemma norm_atoms_prod_on_good {p : ℕ} {z : ℂ} (hz : 0 < z.im)
    {c₀ B_diag A_bd Φ : ℝ} (hc₀ : 0 < c₀) (hB : 1 ≤ B_diag) (hΦ0 : 0 < Φ)
    (hsmall : (2 : ℝ) ^ (2 * p + 1) * Φ ≤ c₀ / 4)
    {x : UpperIdx N → ℂ} (hx : x ∈ diagOffGoodEvent N z c₀ B_diag A_bd Φ)
    (atoms : List (ResAtom N)) (hwf : ∀ a ∈ atoms, AtomWF (2 * p) a) :
    let B_atom := max (max (B_diag + c₀ / 8) (2 / c₀)) ((2 : ℝ) ^ (2 * p))
    ‖(atoms.map (evalAtom z x)).prod‖ ≤
      B_atom ^ atoms.length * Φ ^ (atoms.countP isOffDiagAtom) := by
  intro B_atom
  have hB_atom1 : 1 ≤ B_atom := le_trans (by linarith : (1 : ℝ) ≤ B_diag + c₀ / 8)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [diagOffGoodEvent_def] at hx
  have hdiag : ∀ a : Fin N, c₀ ≤ ‖(hermOfUpper x - z • 1)⁻¹ a a‖ := fun a ↦ by
    have := (hx.1 a).1; rwa [minorResEntry_empty] at this
  have hoff : ∀ a b : Fin N, a ≠ b → ‖(hermOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ := fun a b hab ↦ by
    have := hx.2 a b hab; rwa [minorResEntry_empty] at this
  have hatom (a : ResAtom N) (ha : AtomWF (2 * p) a) :
      ‖evalAtom z x a‖ ≤ B_atom * (if isOffDiagAtom a then Φ else 1) := by
    cases a with
    | entry T u v =>
      have hcard : T.card ≤ 2 * p := ha.2.2
      have hsmT : (2 : ℝ) ^ T.card * Φ ≤ c₀ / 4 := by
        have h2le : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ (2 * p + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have hmb := minorResEntry_bounds_of_base (isHermitian_hermOfUpper x) hz.ne' hc₀ hΦ0.le
        hdiag hoff T hsmT
      rw [evalAtom_entry]
      by_cases huv : u ≠ v
      · have his : isOffDiagAtom (.entry T u v) = true := by
          rw [isOffDiagAtom_entry]; simp [huv]
        simp only [his, ↓reduceIte]
        have h1 := hmb.1 u v ha.1 ha.2.1 huv
        have h2 : (2 : ℝ) ^ T.card ≤ B_atom :=
          le_trans (pow_le_pow_right₀ (by norm_num) hcard) (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hΦ0.le)
      · push Not at huv; subst huv
        have his : isOffDiagAtom (.entry T u u) = false := by
          rw [isOffDiagAtom_entry]; simp
        simp only [his, Bool.false_eq_true, ↓reduceIte, mul_one]
        have hshift := hmb.2.1 u ha.1
        have hbase : ‖(hermOfUpper x - z • 1)⁻¹ u u‖ ≤ B_diag := by
          have := (hx.1 u).2.1; rwa [minorResEntry_empty] at this
        have h4le : ((4 : ℝ) ^ T.card - 1) * (2 * Φ ^ 2 / c₀) ≤ c₀ / 8 := by
          have h4eq : (4 : ℝ) ^ T.card = ((2 : ℝ) ^ T.card) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hsq : ((2 : ℝ) ^ T.card * Φ) ^ 2 ≤ (c₀ / 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsmT 2
          have h4Φ : (4 : ℝ) ^ T.card * Φ ^ 2 ≤ c₀ ^ 2 / 16 := by
            rw [h4eq, ← mul_pow]; linarith
          have hsub : ((4 : ℝ) ^ T.card - 1) * (2 * Φ ^ 2 / c₀) ≤
              (4 : ℝ) ^ T.card * (2 * Φ ^ 2 / c₀) := by
            nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Φ)) hc₀.le]
          have hcalc : (4 : ℝ) ^ T.card * (2 * Φ ^ 2 / c₀) =
              ((4 : ℝ) ^ T.card * Φ ^ 2) * (2 / c₀) := by ring
          have hbound : ((4 : ℝ) ^ T.card * Φ ^ 2) * (2 / c₀) ≤ (c₀ ^ 2 / 16) * (2 / c₀) :=
            mul_le_mul_of_nonneg_right h4Φ (by positivity)
          have hsimp : (c₀ ^ 2 / 16) * (2 / c₀) = c₀ / 8 := by field_simp [hc₀.ne']; ring
          linarith
        have htri : ‖minorResEntry (hermOfUpper x) z T u u‖ ≤
            ‖minorResEntry (hermOfUpper x) z T u u - (hermOfUpper x - z • 1)⁻¹ u u‖ +
              ‖(hermOfUpper x - z • 1)⁻¹ u u‖ := by
          have := norm_add_le (minorResEntry (hermOfUpper x) z T u u -
            (hermOfUpper x - z • 1)⁻¹ u u) ((hermOfUpper x - z • 1)⁻¹ u u)
          simpa only [sub_add_cancel] using this
        exact (htri.trans (by linarith)).trans
          (le_trans (le_max_left _ _) (le_max_left _ _))
    | invDiag T u =>
      have hcard : T.card ≤ 2 * p := ha.2
      have hsmT : (2 : ℝ) ^ T.card * Φ ≤ c₀ / 4 := by
        have h2le : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ (2 * p + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have hmb := minorResEntry_bounds_of_base (isHermitian_hermOfUpper x) hz.ne' hc₀ hΦ0.le
        hdiag hoff T hsmT
      have his : isOffDiagAtom (.invDiag T u) = false := rfl
      simp only [evalAtom_invDiag, his, Bool.false_eq_true, ↓reduceIte, mul_one, norm_inv]
      have hge := hmb.2.2 u ha.1
      have hinv_le : ‖minorResEntry (hermOfUpper x) z T u u‖⁻¹ ≤ (c₀ / 2)⁻¹ :=
        inv_anti₀ (by linarith) hge
      have h2c : (c₀ / 2)⁻¹ = 2 / c₀ := by field_simp [hc₀.ne']
      rw [h2c] at hinv_le
      exact hinv_le.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  induction atoms with
  | nil => simp
  | cons a rest ih =>
    have ha := hatom a (hwf a (List.mem_cons_self ..))
    have hrest := ih fun b hb ↦ hwf b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, List.countP_cons]
    have hmul := mul_le_mul ha hrest (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    cases isOffDiagAtom a <;> simp [pow_succ] <;> ring

/-- Atom-level bound constant on the good event `diagOffGoodEvent`. -/
noncomputable def fluctAtomBound (p : ℕ) (c₀ B_diag : ℝ) : ℝ :=
  max (max (B_diag + c₀ / 8) (2 / c₀)) ((2 : ℝ) ^ (2 * p))

/-- Definitional expansion of `ProbabilityTheory.fluctAtomBound`. -/
@[simp] theorem fluctAtomBound_def (p : ℕ) (c₀ B_diag : ℝ) :
    fluctAtomBound p c₀ B_diag = max (max (B_diag + c₀ / 8) (2 / c₀)) ((2 : ℝ) ^ (2 * p)) := rfl

/-- Good-event factor moment constant for fluctuation averaging. -/
noncomputable def fluctGoodConst (p : ℕ) (M c₀ B_diag C_im : ℝ) : ℝ :=
  max (2 * fluctAtomBound p c₀ B_diag ^ (1 + 8 * p))
    (1 + fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p)

/-- Definitional expansion of `ProbabilityTheory.fluctGoodConst`. -/
@[simp] theorem fluctGoodConst_def (p : ℕ) (M c₀ B_diag C_im : ℝ) :
    fluctGoodConst p M c₀ B_diag C_im =
      max (2 * fluctAtomBound p c₀ B_diag ^ (1 + 8 * p))
        (1 + fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p) := rfl

/-- Bad-event deterministic `L^{4p}` factor constant for fluctuation averaging. -/
noncomputable def fluctBadConst (p : ℕ) (z : ℂ) (M : ℝ) : ℝ :=
  2 * atomGlobalScale z M ^ (1 + 8 * p)

/-- Definitional expansion of `ProbabilityTheory.fluctBadConst`. -/
@[simp] theorem fluctBadConst_def (p : ℕ) (z : ℂ) (M : ℝ) :
    fluctBadConst p z M = 2 * atomGlobalScale z M ^ (1 + 8 * p) := rfl

private lemma factor_L2p_bound {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ u, ∫ c : ℂ, c ∂μ u = 0)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {c₀ B_diag A_bd Φ C_im : ℝ}
    (hc₀ : 0 < c₀) (hB : 1 ≤ B_diag) (hA : 0 ≤ A_bd) (hΦ0 : 0 < Φ)
    (hCim : 1 ≤ C_im) (hsmall : (2 : ℝ) ^ (2 * p + 1) * Φ ≤ c₀ / 4)
    (hscale : (N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ C_im * Φ ^ 2)
    {f : ResFactor N} (hwf : FactorWF (2 * p) f)
    (hinv : factorInvCount f ≤ 4 * p + 1) (hlen : factorAtomLen f ≤ 1 + 8 * p) :
    ∫ x, ‖evalFactor μ z f x‖ ^ (2 * p) ∂Measure.pi μ ≤
      (fluctGoodConst p M c₀ B_diag C_im * Φ ^ (factorEffDeg f) +
        fluctBadConst p z M *
          ((Measure.pi μ).real (diagOffGoodEvent N z c₀ B_diag A_bd Φ)ᶜ) ^
            (1 / (4 * p : ℝ))) ^ (2 * p) := by
  let B_atom := fluctAtomBound p c₀ B_diag
  let C_good := fluctGoodConst p M c₀ B_diag C_im
  let C_bad := fluctBadConst p z M
  let Ξ := diagOffGoodEvent N z c₀ B_diag A_bd Φ
  change ∫ x, ‖evalFactor μ z f x‖ ^ (2 * p) ∂Measure.pi μ ≤
    (C_good * Φ ^ (factorEffDeg f) +
      C_bad * ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ))) ^ (2 * p)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hΞ_meas : MeasurableSet Ξ := measurableSet_diagOffGoodEvent N z c₀ B_diag A_bd Φ
  have hB_atom1 : 1 ≤ B_atom := le_trans (by linarith : (1 : ℝ) ≤ B_diag + c₀ / 8)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCgood_pos : 0 ≤ C_good :=
    le_trans (by positivity) (le_max_left _ _)
  have hW1 : 1 ≤ atomGlobalScale z M := one_le_atomGlobalScale hz hM
  have hCbad_pos : 0 ≤ C_bad := by dsimp only [C_bad, fluctBadConst]; positivity
  have hP0 : 0 ≤ (Measure.pi μ).real Ξᶜ := measureReal_nonneg
  have hfac4p := evalFactor_L4p_L2p (μ := μ) hp hM hN hlp hmom hz hwf hinv hlen
  have hpow_bad : (C_bad * ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ))) ^ (2 * p) =
      C_bad ^ (2 * p) * Real.sqrt ((Measure.pi μ).real Ξᶜ) := by
    rw [mul_pow, ← Real.rpow_natCast (((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ))),
      ← Real.rpow_mul hP0, Real.sqrt_eq_rpow]
    congr 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hp0]; ring
  suffices hsplit : ∫ x, ‖evalFactor μ z f x‖ ^ (2 * p) ∂Measure.pi μ ≤
      (C_good * Φ ^ (factorEffDeg f)) ^ (2 * p) +
        C_bad ^ (2 * p) * Real.sqrt ((Measure.pi μ).real Ξᶜ) by
    rw [← hpow_bad] at hsplit
    exact hsplit.trans (pow_add_pow_le_add_pow (by positivity) (by positivity) (by omega))
  rcases f with ⟨i, c, kind⟩
  cases kind with
  | expanded s atoms =>
    rw [factorWF_expanded] at hwf
    simp only [factorInvCount_expanded] at hinv
    simp only [factorAtomLen_expanded] at hlen
    simp only [factorEffDeg_expanded]
    have hb4p := evalBody_L4p_bound (μ := μ) hp hM hN hlp hmom hz
      ((factorWF_expanded (2 * p) i c s atoms).mpr hwf) hinv hlen
    have hb2p_int : Integrable (fun x ↦ ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ^ (2 * p))
        (Measure.pi μ) := by
      refine ((integrable_const (1 : ℝ)).add hb4p.1).mono'
        ((measurable_evalBody z _).norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      by_cases h1 : ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ≤ 1
      · linarith [pow_le_one₀ (norm_nonneg _) h1 (n := 2 * p),
          pow_nonneg (norm_nonneg (evalBody z x ⟨i, c, .expanded s atoms⟩)) (4 * p)]
      · push Not at h1
        linarith [pow_le_pow_right₀ h1.le (show 2 * p ≤ 4 * p by omega)]
    have hfl := integral_norm_rowColFluct_pow_le (μ := μ) i (k := 2 * p) (by omega)
      (measurable_evalBody z ⟨i, c, .expanded s atoms⟩).stronglyMeasurable hb2p_int
    have hnorm_eq (x : UpperIdx N → ℂ) :
        ‖evalFactor μ z ⟨i, c, .expanded s atoms⟩ x‖ =
          ‖rowColFluct μ i (fun y ↦ evalBody z y ⟨i, c, .expanded s atoms⟩) x‖ := by
      rw [evalFactor_def, norm_conjBool]
    simp_rw [hnorm_eq]
    refine hfl.2.trans ?_
    let g (x : UpperIdx N → ℂ) : ℝ := ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ^ (2 * p)
    have hg_sq : Integrable (fun x ↦ g x ^ 2) (Measure.pi μ) := by
      convert hb4p.1 using 1; ext x; simp only [g, ← pow_mul]; congr 1; ring
    have hgood_int : Integrable (Ξ.indicator g) (Measure.pi μ) := hb2p_int.indicator hΞ_meas
    have hbad := integral_indicator_compl_pow_le hΞ_meas
      (fun x ↦ pow_nonneg (norm_nonneg _) _) hb2p_int.aestronglyMeasurable hg_sq
    have hdecom : (fun x ↦ ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ^ (2 * p)) =
        fun x ↦ Ξ.indicator g x + Ξᶜ.indicator g x := funext fun x ↦ by
      by_cases hx : x ∈ Ξ
      · simp [g, Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · simp [g, Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
    rw [hdecom, integral_add hgood_int hbad.1, mul_add]
    have hpart1 : (2 : ℝ) ^ (2 * p) * ∫ x, Ξ.indicator g x ∂Measure.pi μ ≤
        (C_good * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) := by
      have hpt (x : UpperIdx N → ℂ) : Ξ.indicator g x ≤
          (B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) := by
        by_cases hx : x ∈ Ξ
        · rw [Set.indicator_of_mem hx]
          have hprod := norm_atoms_prod_on_good hz hc₀ hB hΦ0 hsmall hx atoms hwf.2.1
          have hBpow : B_atom ^ atoms.length ≤ B_atom ^ (1 + 8 * p) :=
            pow_le_pow_right₀ hB_atom1 hlen
          have hbody : ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ≤
              B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom := by
            rw [evalBody_expanded, norm_mul, hwf.1, one_mul]
            exact hprod.trans (mul_le_mul_of_nonneg_right hBpow (by positivity))
          exact pow_le_pow_left₀ (norm_nonneg _) hbody _
        · rw [Set.indicator_of_notMem hx]; positivity
      have hint_le : ∫ x, Ξ.indicator g x ∂Measure.pi μ ≤
          (B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) := by
        calc ∫ x, Ξ.indicator g x ∂Measure.pi μ
            ≤ ∫ _x, (B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p)
                ∂Measure.pi μ := integral_mono hgood_int (integrable_const _) hpt
          _ = _ := by rw [integral_const, probReal_univ, one_smul]
      calc (2 : ℝ) ^ (2 * p) * ∫ x, Ξ.indicator g x ∂Measure.pi μ
          ≤ (2 : ℝ) ^ (2 * p) *
              (B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (2 * B_atom ^ (1 + 8 * p) * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ (C_good * Φ ^ atoms.countP isOffDiagAtom) ^ (2 * p) :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _
    have hpart2 : (2 : ℝ) ^ (2 * p) * ∫ x, Ξᶜ.indicator g x ∂Measure.pi μ ≤
        C_bad ^ (2 * p) * Real.sqrt ((Measure.pi μ).real Ξᶜ) := by
      have hsq_le : ∫ x, g x ^ 2 ∂Measure.pi μ ≤
          (atomGlobalScale z M ^ (2 * p * (1 + 8 * p))) ^ 2 := by
        have hrew : (fun x ↦ g x ^ 2) =
            fun x ↦ ‖evalBody z x ⟨i, c, .expanded s atoms⟩‖ ^ (4 * p) := by
          ext x; simp only [g, ← pow_mul]; congr 1; ring
        rw [hrew]
        exact hb4p.2.1.trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hsqrt_le : Real.sqrt (∫ x, g x ^ 2 ∂Measure.pi μ) ≤
          atomGlobalScale z M ^ (2 * p * (1 + 8 * p)) :=
        (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      calc (2 : ℝ) ^ (2 * p) * ∫ x, Ξᶜ.indicator g x ∂Measure.pi μ
          ≤ (2 : ℝ) ^ (2 * p) *
              (Real.sqrt (∫ x, g x ^ 2 ∂Measure.pi μ) * Real.sqrt ((Measure.pi μ).real Ξᶜ)) :=
            mul_le_mul_of_nonneg_left hbad.2 (by positivity)
        _ ≤ (2 : ℝ) ^ (2 * p) *
              (atomGlobalScale z M ^ (2 * p * (1 + 8 * p)) *
                Real.sqrt ((Measure.pi μ).real Ξᶜ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by positivity)
        _ = C_bad ^ (2 * p) * Real.sqrt ((Measure.pi μ).real Ξᶜ) := by
            simp only [C_bad, fluctBadConst_def, mul_pow, ← pow_mul]
            rw [← mul_assoc]
            congr 2; ring
    exact add_le_add hpart1 hpart2
  | base T =>
    rw [factorWF_base] at hwf
    simp only [factorEffDeg_base, pow_one]
    let E_good : Set (UpperIdx N → ℂ) :=
      {x | ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
          (minorResEntry (hermOfUpper x) z (insert i T) k k).im ≤
        (N : ℝ) * A_bd + ((insert i T).card : ℝ) / z.im}
    have hE_meas : MeasurableSet E_good :=
      measurableSet_le (Finset.measurable_sum _ fun k _ ↦
        Complex.continuous_im.measurable.comp
          (measurable_minorResEntry_hermOfUpper z (insert i T) k k)) measurable_const
    have hΞ_sub : Ξ ⊆ E_good := by
      intro x hx
      change x ∈ diagOffGoodEvent N z c₀ B_diag A_bd Φ at hx
      rw [diagOffGoodEvent_def] at hx
      have htr := norm_sum_minorResEntry_sub_le (isHermitian_hermOfUpper x) hz (insert i T)
      have hsum_eq : ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
            (minorResEntry (hermOfUpper x) z (insert i T) k k).im =
          (∑ k : Fin N, minorResEntry (hermOfUpper x) z (insert i T) k k).im := by
        rw [Complex.im_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hkI : k ∈ insert i T :=
          not_not.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [minorResEntry_of_mem_left _ _ hkI]
      have him_base : (∑ k : Fin N, (hermOfUpper x - z • 1)⁻¹ k k).im ≤ (N : ℝ) * A_bd := by
        rw [Complex.im_sum]
        calc ∑ k : Fin N, ((hermOfUpper x - z • 1)⁻¹ k k).im
            ≤ ∑ _k : Fin N, A_bd := Finset.sum_le_sum fun k _ ↦ by
              have := (hx.1 k).2.2; rwa [minorResEntry_empty] at this
          _ = (N : ℝ) * A_bd := by simp
      have him_diff : (∑ k : Fin N, minorResEntry (hermOfUpper x) z (insert i T) k k).im -
            (∑ k : Fin N, (hermOfUpper x - z • 1)⁻¹ k k).im ≤ ((insert i T).card : ℝ) / z.im := by
        have h1 : |((∑ k : Fin N, (hermOfUpper x - z • 1)⁻¹ k k) -
              ∑ k : Fin N, minorResEntry (hermOfUpper x) z (insert i T) k k).im| ≤
            ‖(∑ k : Fin N, (hermOfUpper x - z • 1)⁻¹ k k) -
              ∑ k : Fin N, minorResEntry (hermOfUpper x) z (insert i T) k k‖ :=
          Complex.abs_im_le_norm _
        rw [Complex.sub_im] at h1
        linarith [(abs_le.mp h1).1]
      change ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
        (minorResEntry (hermOfUpper x) z (insert i T) k k).im ≤ _
      linarith
    have hE_ind : ∀ x x' : UpperIdx N → ℂ,
        (rowColEquiv N i x).2 = (rowColEquiv N i x').2 → (x ∈ E_good ↔ x' ∈ E_good) := by
      intro x x' heq
      have hpt_eq : ∀ q : UpperIdx N, ¬ rowColPred i q → x q = x' q :=
        fun q hq ↦ congrFun heq ⟨q, hq⟩
      have hsum_eq : ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
            (minorResEntry (hermOfUpper x) z (insert i T) k k).im =
          ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
            (minorResEntry (hermOfUpper x') z (insert i T) k k).im := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hind := indepOfRowCol_minorResEntry (N := N) z (Finset.mem_insert_self i T) k k
        rw [(indepOfRowCol_def i _).mp hind x x' hpt_eq]
      simp only [E_good, Set.mem_ofPred_eq, hsum_eq]
    let g (x : UpperIdx N → ℂ) : ℝ := ‖evalFactor μ z ⟨i, c, .base T⟩ x‖ ^ (2 * p)
    have hg_sq : Integrable (fun x ↦ g x ^ 2) (Measure.pi μ) := by
      convert hfac4p.1 using 1; ext x; simp only [g, ← pow_mul]; congr 1; ring
    have hgood_int : Integrable (E_good.indicator g) (Measure.pi μ) := hfac4p.2.2.indicator hE_meas
    have hbad := integral_indicator_compl_pow_le hE_meas
      (fun x ↦ pow_nonneg (norm_nonneg _) _) hfac4p.2.2.aestronglyMeasurable hg_sq
    have hdecom : (fun x ↦ ‖evalFactor μ z ⟨i, c, .base T⟩ x‖ ^ (2 * p)) =
        fun x ↦ E_good.indicator g x + E_goodᶜ.indicator g x := funext fun x ↦ by
      by_cases hx : x ∈ E_good
      · simp [g, Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · simp [g, Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
    rw [hdecom, integral_add hgood_int hbad.1]
    have hpart1 : ∫ x, E_good.indicator g x ∂Measure.pi μ ≤ (C_good * Φ) ^ (2 * p) := by
      have hmpe := measurePreserving_rowColEquiv μ i
      let G := fun u : ({q : UpperIdx N // rowColPred i q} → ℂ) ×
          ({q : UpperIdx N // ¬ rowColPred i q} → ℂ) ↦
        E_good.indicator g ((rowColEquiv N i).symm u)
      have hG_int : Integrable G ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
        (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
          (by simpa [G, Function.comp_def] using hgood_int)
      have hrew : ∫ x, E_good.indicator g x ∂Measure.pi μ =
          ∫ y, (∫ w, G (w, y) ∂rowColInMeasure μ i) ∂rowColOutMeasure μ i := by
        have h1 : ∫ x, E_good.indicator g x ∂Measure.pi μ =
            ∫ u, G u ∂((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) := by
          have hmap := hmpe.integral_comp (rowColEquiv N i).measurableEmbedding G
          simpa [G, Function.comp_def] using hmap
        rw [h1, integral_prod_symm G hG_int]
      have hinner (y : {q : UpperIdx N // ¬ rowColPred i q} → ℂ) :
          ∫ w, G (w, y) ∂rowColInMeasure μ i ≤
            fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p * Φ ^ (2 * p) := by
        let x0 := (rowColEquiv N i).symm (0, y)
        have hsnd (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
            (rowColEquiv N i ((rowColEquiv N i).symm (w, y))).2 = (rowColEquiv N i x0).2 := by
          simp [x0]
        by_cases hx0 : x0 ∈ E_good
        · have hmem (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
              (rowColEquiv N i).symm (w, y) ∈ E_good := (hE_ind _ _ (hsnd w)).mpr hx0
          have hGw (w : {q : UpperIdx N // rowColPred i q} → ℂ) :
              G (w, y) = ‖rowColFluct μ i (fun y' ↦ (minorResEntry (hermOfUpper y') z T i i)⁻¹)
                ((rowColEquiv N i).symm (w, (rowColEquiv N i x0).2))‖ ^ (2 * p) := by
            simp only [G, Set.indicator_of_mem (hmem w), g, evalFactor_def, norm_conjBool,
              evalBody_base]
            simp [x0]
          simp_rw [hGw]
          have hexp_eq : 2 * (4 * p * (4 * p + 1)) = 8 * p * (4 * p + 1) := by ring
          have hstats (u : UpperIdx N) :=
            mom_le_of_higher (N := N) (m := 2 * p) (r := 4 * p * (4 * p + 1)) (by omega)
              (by nlinarith) hN (by rw [hexp_eq]; exact hlp u) (by rw [hexp_eq]; exact hmom u)
          have hmom_bd := rowColExp_norm_fluct_invDiag_pow_le (μ := μ) hp (M := 1 + M)
            (by linarith) hN hmean
            (fun u ↦ by convert (hstats u).1 using 2; omega)
            (fun u ↦ by convert (hstats u).2 using 1; congr 1; ext c; congr 1; ring)
            hz hwf.1 x0
          refine hmom_bd.trans ?_
          have hcard_le : ((insert i T).card : ℝ) ≤ (2 * p + 1 : ℝ) := by
            have hc : (insert i T).card ≤ 2 * p + 1 :=
              (Finset.card_insert_le i T).trans (Nat.add_le_add_right hwf.2 1)
            exact_mod_cast hc
          have hx0' : ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
                (minorResEntry (hermOfUpper x0) z (insert i T) k k).im ≤
              (N : ℝ) * A_bd + (2 * p + 1 : ℝ) / z.im :=
            hx0.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hcard_le hz.le))
          have hbase_le : (N : ℝ)⁻¹ +
              (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
                (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) /
                ((N : ℝ) ^ 2 * z.im) ≤ (2 * p + 2 : ℝ) * C_im * Φ ^ 2 := by
            have h1 : (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
                  (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) /
                  ((N : ℝ) ^ 2 * z.im) ≤
                A_bd / ((N : ℝ) * z.im) + (2 * p + 1 : ℝ) * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
              calc (∑ k ∈ Finset.univ.filter (· ∉ insert i T),
                    (minorResEntry (hermOfUpper x0) z (insert i T) k k).im) /
                    ((N : ℝ) ^ 2 * z.im)
                  ≤ ((N : ℝ) * A_bd + (2 * p + 1 : ℝ) / z.im) / ((N : ℝ) ^ 2 * z.im) :=
                    div_le_div_of_nonneg_right hx0' (by positivity)
                _ = A_bd / ((N : ℝ) * z.im) + (2 * p + 1 : ℝ) * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
                    field_simp [hNpos.ne', hz.ne']
            have h2 : (N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) +
                (2 * p + 1 : ℝ) * ((N : ℝ) * z.im)⁻¹ ^ 2 ≤
                (2 * p + 2 : ℝ) * ((N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) +
                  ((N : ℝ) * z.im)⁻¹ ^ 2) := by
              nlinarith [inv_nonneg.mpr hNpos.le,
                div_nonneg hA (mul_nonneg hNpos.le hz.le),
                sq_nonneg ((N : ℝ) * z.im)⁻¹]
            nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : (0 : ℝ) ≤ 2 * p + 2)]
          have hpow := pow_le_pow_left₀ (by
            have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
                (minorResEntry (hermOfUpper x0) z (insert i T) k k).im :=
              Finset.sum_nonneg fun k hk ↦
                (im_minorResEntry_self_pos (isHermitian_hermOfUpper x0) hz
                  (Finset.mem_filter.mp hk).2).le
            positivity) hbase_le p
          calc fluctMomentConst p (1 + M) * _ ^ p
              ≤ fluctMomentConst p (1 + M) * ((2 * p + 2 : ℝ) * C_im * Φ ^ 2) ^ p :=
                mul_le_mul_of_nonneg_left hpow (fluctMomentConst_nonneg p (by linarith))
            _ = fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p * Φ ^ (2 * p) := by
                rw [mul_pow, ← pow_mul, mul_comm 2 p, mul_assoc]
        · have hG0 : (fun w ↦ G (w, y)) = fun _ ↦ 0 := funext fun w ↦ by
            have hn : (rowColEquiv N i).symm (w, y) ∉ E_good :=
              fun h ↦ hx0 ((hE_ind _ _ (hsnd w)).mp h)
            simp [G, Set.indicator_of_notMem hn]
          rw [hG0, integral_zero]
          have := fluctMomentConst_nonneg p (by linarith : 0 ≤ 1 + M)
          positivity
      rw [hrew]
      have hconst_bd : fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p * Φ ^ (2 * p) ≤
          (C_good * Φ) ^ (2 * p) := by
        have hfl_nn : 0 ≤ fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p := by
          have := fluctMomentConst_nonneg p (by linarith : 0 ≤ 1 + M)
          positivity
        have h1 : 1 + fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p ≤ C_good :=
          le_max_right _ _
        have h1C : 1 ≤ C_good := by linarith
        have hpowC : fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p ≤ C_good ^ (2 * p) :=
          (by linarith : _ ≤ C_good).trans (le_self_pow₀ h1C (by omega))
        rw [mul_pow C_good Φ]
        exact mul_le_mul_of_nonneg_right hpowC (by positivity)
      calc ∫ y, (∫ w, G (w, y) ∂rowColInMeasure μ i) ∂rowColOutMeasure μ i
          ≤ ∫ _y, (fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p * Φ ^ (2 * p))
              ∂rowColOutMeasure μ i :=
            integral_mono hG_int.integral_prod_right (integrable_const _) hinner
        _ = fluctMomentConst p (1 + M) * ((2 * p + 2) * C_im) ^ p * Φ ^ (2 * p) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ (C_good * Φ) ^ (2 * p) := hconst_bd
    have hpart2 : ∫ x, E_goodᶜ.indicator g x ∂Measure.pi μ ≤
        C_bad ^ (2 * p) * Real.sqrt ((Measure.pi μ).real Ξᶜ) := by
      have hsq_le : ∫ x, g x ^ 2 ∂Measure.pi μ ≤ (C_bad ^ (2 * p)) ^ 2 := by
        have hrew : (fun x ↦ g x ^ 2) = fun x ↦ ‖evalFactor μ z ⟨i, c, .base T⟩ x‖ ^ (4 * p) := by
          ext x; simp only [g, ← pow_mul]; congr 1; ring
        rw [hrew]
        exact hfac4p.2.1.trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hsqrt_le : Real.sqrt (∫ x, g x ^ 2 ∂Measure.pi μ) ≤ C_bad ^ (2 * p) :=
        (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      have hP_le : (Measure.pi μ).real E_goodᶜ ≤ (Measure.pi μ).real Ξᶜ :=
        measureReal_mono (Set.compl_subset_compl.mpr hΞ_sub)
      exact hbad.2.trans (mul_le_mul hsqrt_le (Real.sqrt_le_sqrt hP_le)
        (Real.sqrt_nonneg _) (by positivity))
    exact add_le_add hpart1 hpart2

private lemma term_integral_bound {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    {p l : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ u, ∫ c : ℂ, c ∂μ u = 0)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {c₀ B_diag A_bd Φ C_im : ℝ}
    (hc₀ : 0 < c₀) (hB : 1 ≤ B_diag) (hA : 0 ≤ A_bd) (hΦ0 : 0 < Φ) (hΦ1 : Φ ≤ 1)
    (hCim : 1 ≤ C_im) (hsmall : (2 : ℝ) ^ (2 * p + 1) * Φ ≤ c₀ / 4)
    (hscale : (N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ C_im * Φ ^ 2)
    {T : Fin (2 * p) → ResFactor N} (hT : TermWF p (2 * p) T) (hdeg : 2 * p + l ≤ termEffDeg T) :
    ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (T r) x) ∂Measure.pi μ‖ ≤
      fluctGoodConst p M c₀ B_diag C_im ^ (2 * p) * Φ ^ (2 * p + l) +
        (2 * p : ℝ) * (fluctGoodConst p M c₀ B_diag C_im + fluctBadConst p z M) ^ (2 * p - 1) *
          fluctBadConst p z M *
          ((Measure.pi μ).real (diagOffGoodEvent N z c₀ B_diag A_bd Φ)ᶜ) ^
            (1 / (4 * p : ℝ)) := by
  set C_good := fluctGoodConst p M c₀ B_diag C_im
  set C_bad := fluctBadConst p z M
  set Ξ := diagOffGoodEvent N z c₀ B_diag A_bd Φ
  have hB_atom1 : 1 ≤ fluctAtomBound p c₀ B_diag :=
    le_trans (by linarith : (1 : ℝ) ≤ B_diag + c₀ / 8)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCgood_pos : 0 < C_good := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hW1 : 1 ≤ atomGlobalScale z M := one_le_atomGlobalScale hz hM
  have hCbad_pos : 0 < C_bad := by dsimp only [C_bad, fluctBadConst]; positivity
  have hP0 : 0 ≤ (Measure.pi μ).real Ξᶜ := measureReal_nonneg
  have hP1 : (Measure.pi μ).real Ξᶜ ≤ 1 := by
    have := measureReal_mono (μ := Measure.pi μ) (Set.subset_univ Ξᶜ)
    rwa [probReal_univ] at this
  have hPrpow1 : ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ)) ≤ 1 :=
    Real.rpow_le_one hP0 hP1 (by positivity)
  let a : Fin (2 * p) → ℝ := fun r ↦ C_good * Φ ^ (factorEffDeg (T r))
  set b := C_bad * ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ))
  have hhold := integral_norm_prod_le_of_pow_le (k := 2 * p) (by omega)
    (F := fun r x ↦ evalFactor μ z (T r) x) (B := fun r ↦ a r + b)
    (fun r ↦ by
      have ha_pos : 0 < a r := by positivity
      have hb_nn : 0 ≤ b := by positivity
      linarith)
    (fun r ↦ (stronglyMeasurable_evalFactor μ z (T r)).aestronglyMeasurable)
    (fun r ↦ (evalFactor_L4p_L2p hp hM hN hlp hmom hz (hT r).1
      (by have := (hT r).2.1; omega) (by have := (hT r).2.2; omega)).2.2)
    (fun r ↦ factor_L2p_bound hp hM hN hmean hlp hmom hz hc₀ hB hA hΦ0 hCim hsmall hscale
      (hT r).1 (by have := (hT r).2.1; omega) (by have := (hT r).2.2; omega))
  refine hhold.2.trans ?_
  have hprod_err := prod_add_le_prod_add_err (k := 2 * p) (by omega) (a := a) (A := C_good) (b := b)
    (fun r ↦ by positivity)
    (fun r ↦ by
      have : Φ ^ factorEffDeg (T r) ≤ 1 := pow_le_one₀ hΦ0.le hΦ1
      dsimp only [a]; nlinarith)
    (by positivity)
  refine hprod_err.trans ?_
  have hprod_a : ∏ r : Fin (2 * p), a r ≤ C_good ^ (2 * p) * Φ ^ (2 * p + l) := by
    have heq : ∏ r : Fin (2 * p), a r = C_good ^ (2 * p) * Φ ^ (termEffDeg T) := by
      simp only [a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, ← termEffDeg_def]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hΦ0.le hΦ1 hdeg) (by positivity)
  have hb_le : b ≤ C_bad := by
    have := mul_le_mul_of_nonneg_left hPrpow1 hCbad_pos.le
    simpa only [mul_one] using this
  have herr_le : ((2 * p : ℕ) : ℝ) * (C_good + b) ^ (2 * p - 1) * b ≤
      (2 * p : ℝ) * (C_good + C_bad) ^ (2 * p - 1) * C_bad *
        ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ)) := by
    have hpow : (C_good + b) ^ (2 * p - 1) ≤ (C_good + C_bad) ^ (2 * p - 1) :=
      pow_le_pow_left₀ (by positivity : 0 ≤ C_good + b) (by linarith) (2 * p - 1)
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 * p : ℝ)))
      (by positivity : 0 ≤ b)
    have hcast : ((2 * p : ℕ) : ℝ) = (2 * p : ℝ) := by push_cast; rfl
    rw [hcast]
    calc (2 * p : ℝ) * (C_good + b) ^ (2 * p - 1) * b
        ≤ (2 * p : ℝ) * (C_good + C_bad) ^ (2 * p - 1) * b := h1
      _ = (2 * p : ℝ) * (C_good + C_bad) ^ (2 * p - 1) * C_bad *
            ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ)) := by ring
  exact add_le_add hprod_a herr_le


/-! ### Tuple Pattern Counting and Main Fluctuation Averaging Theorems -/

private def loneFinset {p : ℕ} (t : Fin (2 * p) → Fin N) : Finset (Fin (2 * p)) :=
  Finset.univ.filter fun r ↦ ∀ s : Fin (2 * p), t s = t r → s = r

private def tuplePattern {p : ℕ} (t : Fin (2 * p) → Fin N) : Fin (2 * p) → Fin (2 * p) :=
  fun r ↦ Finset.min' (Finset.univ.filter fun s ↦ t s = t r) ⟨r, by simp⟩

private lemma tuplePattern_spec {p : ℕ} (t : Fin (2 * p) → Fin N) (r : Fin (2 * p)) :
    t (tuplePattern t r) = t r ∧ ∀ s : Fin (2 * p), t s = t r → tuplePattern t r ≤ s := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun s ↦ t s = t r) ⟨r, by simp⟩
  have hle : ∀ s ∈ Finset.univ.filter fun s ↦ t s = t r, tuplePattern t r ≤ s :=
    fun s hs ↦ Finset.min'_le _ s hs
  exact ⟨(Finset.mem_filter.mp hmem).2,
    fun s hs ↦ hle s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩

private lemma tuplePattern_eq_iff {p : ℕ} (t : Fin (2 * p) → Fin N) (r s : Fin (2 * p)) :
    tuplePattern t r = tuplePattern t s ↔ t r = t s := by
  constructor
  · intro h
    rw [← (tuplePattern_spec t r).1, h, (tuplePattern_spec t s).1]
  · intro h
    apply le_antisymm
    · exact (tuplePattern_spec t r).2 (tuplePattern t s) ((tuplePattern_spec t s).1.trans h.symm)
    · exact (tuplePattern_spec t s).2 (tuplePattern t r) ((tuplePattern_spec t r).1.trans h)

private lemma loneFinset_eq_tuplePattern {p : ℕ} (t : Fin (2 * p) → Fin N) :
    loneFinset t = loneFinset (tuplePattern t) := by
  ext r
  simp only [loneFinset, Finset.mem_filter, Finset.mem_univ, true_and, tuplePattern_eq_iff]

private lemma card_image_eq_tuplePattern {p : ℕ} (t : Fin (2 * p) → Fin N) :
    (Finset.univ.image t).card = (Finset.univ.image (tuplePattern t)).card := by
  refine Finset.card_bij (fun v hv ↦ tuplePattern t (Classical.choose (Finset.mem_image.mp hv)))
    ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hv₁)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hv₂)).2
    rw [← h1, ← h2]
    exact (tuplePattern_eq_iff t _ _).mp heq
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    refine ⟨t r, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hspec := (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image_of_mem t (Finset.mem_univ r)))).2
    exact (tuplePattern_eq_iff t _ r).mpr hspec

private lemma card_filter_tuplePattern_le {p : ℕ} (π : Fin (2 * p) → Fin (2 * p)) :
    (Finset.univ.filter fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π).card ≤
      N ^ (Finset.univ.image π).card := by
  set S : Finset (Fin (2 * p)) := Finset.univ.image π
  let f : (Fin (2 * p) → Fin N) → ({u : Fin (2 * p) // u ∈ S} → Fin N) :=
    fun t u ↦ t u.val
  have hinj : Set.InjOn f
      (Finset.univ.filter fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have h1 : tuplePattern t₁ = π := (Finset.mem_filter.mp ht₁).2
    have h2 : tuplePattern t₂ = π := (Finset.mem_filter.mp ht₂).2
    funext r
    have hmem : π r ∈ S := Finset.mem_image_of_mem π (Finset.mem_univ r)
    have hval := congrFun hfeq ⟨π r, hmem⟩
    dsimp only [f] at hval
    rw [← (tuplePattern_spec t₁ r).1, ← (tuplePattern_spec t₂ r).1, h1, h2, hval]
  calc (Finset.univ.filter fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π).card
      = ((Finset.univ.filter fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset ({u : Fin (2 * p) // u ∈ S} → Fin N)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = N ^ S.card := by
        simp

private lemma two_mul_sub_image_ge {p : ℕ} (t : Fin (2 * p) → Fin N) :
    (Finset.univ.image t).card ≤ 2 * p ∧
      2 * p - (loneFinset t).card ≤ 2 * (2 * p - (Finset.univ.image t).card) := by
  have himg_le : (Finset.univ.image t).card ≤ 2 * p :=
    Finset.card_image_le.trans (by simp)
  have hpart : ∑ v ∈ Finset.univ.image t, (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card =
      2 * p := by
    have h := Finset.card_eq_sum_card_fiberwise (f := t) (s := Finset.univ)
      (t := Finset.univ.image t) (fun r _ ↦ Finset.mem_image_of_mem t (Finset.mem_univ r))
    simpa using h.symm
  have hcard_lone_img : ((loneFinset t).image t).card = (loneFinset t).card := by
    refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
    exact ((Finset.mem_filter.mp hr₁).2 r₂ heq.symm).symm
  have hlone_sub : (loneFinset t).image t ⊆ Finset.univ.image t :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hsplit : ∑ v ∈ Finset.univ.image t, (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card =
      (∑ v ∈ (loneFinset t).image t, (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card) +
      (∑ v ∈ (Finset.univ.image t) \ ((loneFinset t).image t),
        (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hlone_sub]
  have hge1 : (loneFinset t).card ≤
      ∑ v ∈ (loneFinset t).image t, (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card := by
    rw [← hcard_lone_img]
    calc ((loneFinset t).image t).card = ∑ _v ∈ (loneFinset t).image t, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hge2 : 2 * ((Finset.univ.image t).card - (loneFinset t).card) ≤
      ∑ v ∈ (Finset.univ.image t) \ ((loneFinset t).image t),
        (Finset.univ.filter fun r : Fin (2 * p) ↦ t r = v).card := by
    have hsdiff_card : ((Finset.univ.image t) \ ((loneFinset t).image t)).card =
        (Finset.univ.image t).card - (loneFinset t).card := by
      rw [Finset.card_sdiff_of_subset hlone_sub, hcard_lone_img]
    rw [← hsdiff_card]
    calc 2 * ((Finset.univ.image t) \ ((loneFinset t).image t)).card
        = ∑ _v ∈ (Finset.univ.image t) \ ((loneFinset t).image t), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ by
          rcases Finset.mem_sdiff.mp hv with ⟨hv_img, hv_not⟩
          rcases Finset.mem_image.mp hv_img with ⟨r, _, rfl⟩
          have hr_not_lone : r ∉ loneFinset t := fun hr ↦ hv_not (Finset.mem_image_of_mem t hr)
          simp only [loneFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            not_forall] at hr_not_lone
          rcases hr_not_lone with ⟨s, hs_eq, hsr⟩
          have hpair : ({r, s} : Finset (Fin (2 * p))) ⊆
              Finset.univ.filter fun u : Fin (2 * p) ↦ t u = t r := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_eq⟩
          have h2 : ({r, s} : Finset (Fin (2 * p))).card = 2 :=
            Finset.card_pair (Ne.symm hsr)
          calc 2 = ({r, s} : Finset (Fin (2 * p))).card := h2.symm
            _ ≤ _ := Finset.card_le_card hpair
  have hlone_le_img : (loneFinset t).card ≤ (Finset.univ.image t).card := by
    rw [← hcard_lone_img]; exact Finset.card_le_card hlone_sub
  exact ⟨himg_le, by omega⟩

/-- **Benaych-Georges–Knowles Fluctuation Averaging (`2p`-th moment bound)** for the empirical
average `N⁻¹ ∑_i Q_i ((G_{ii})⁻¹)` on the Wigner product space `Measure.pi μ`. -/
theorem integral_norm_avg_rowColFluct_invDiag_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ u, ∫ c : ℂ, c ∂μ u = 0)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {c₀ B_diag A_bd Φ C_im : ℝ}
    (hc₀ : 0 < c₀) (hB : 1 ≤ B_diag) (hA : 0 ≤ A_bd) (hΦ0 : 0 < Φ) (hΦ1 : Φ ≤ 1)
    (hCim : 1 ≤ C_im) (hsmall : (2 : ℝ) ^ (2 * p + 1) * Φ ≤ c₀ / 4)
    (hscale : (N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ C_im * Φ ^ 2) :
    Integrable (fun x ↦ ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ ^ (2 * p))
      (Measure.pi μ) ∧
    ∫ x, ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ ^ (2 * p)
      ∂Measure.pi μ ≤
      ((2 * p * (1 + 8 * p)) : ℝ) ^ (2 * p) *
        ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) *
            fluctGoodConst p M c₀ B_diag C_im ^ (2 * p) * Φ ^ (4 * p) +
          (2 * p : ℝ) *
            (fluctGoodConst p M c₀ B_diag C_im + fluctBadConst p z M) ^ (2 * p - 1) *
            fluctBadConst p z M *
            ((Measure.pi μ).real (diagOffGoodEvent N z c₀ B_diag A_bd Φ)ᶜ) ^
              (1 / (4 * p : ℝ))) := by
  set C_good := fluctGoodConst p M c₀ B_diag C_im
  set C_bad := fluctBadConst p z M
  set Ξ := diagOffGoodEvent N z c₀ B_diag A_bd Φ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hB_atom1 : 1 ≤ fluctAtomBound p c₀ B_diag :=
    le_trans (by linarith : (1 : ℝ) ≤ B_diag + c₀ / 8)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCgood_nn : 0 ≤ C_good := le_trans (by positivity) (le_max_left _ _)
  have hW1 : 1 ≤ atomGlobalScale z M := one_le_atomGlobalScale hz hM
  have hCbad_nn : 0 ≤ C_bad := by dsimp only [C_bad, fluctBadConst]; positivity
  let baseFac (i : Fin N) (c : Bool) : ResFactor N := ⟨i, c, .base ∅⟩
  let baseTerm (t : Fin (2 * p) → Fin N) : Fin (2 * p) → ResFactor N :=
    fun r ↦ baseFac (t r) (decide (p ≤ r.val))
  have hbase_wf (t : Fin (2 * p) → Fin N) : TermWF p 0 (baseTerm t) := fun r ↦ by
    refine ⟨?_, by simp [baseTerm, baseFac], by simp [baseTerm, baseFac]⟩
    rw [factorWF_base]; exact ⟨Finset.notMem_empty _, by simp⟩
  have hbase_deg (t : Fin (2 * p) → Fin N) : termEffDeg (baseTerm t) = 2 * p := by
    rw [termEffDeg_def]; simp [baseTerm, baseFac]
  let Q (i : Fin N) (x : UpperIdx N → ℂ) : ℂ :=
    rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x
  have heval_base (i : Fin N) (c : Bool) (x : UpperIdx N → ℂ) :
      evalFactor μ z (baseFac i c) x = conjBool c (Q i x) := by
    rw [evalFactor_def]
    rfl
  have hterm_int (t : Fin (2 * p) → Fin N) :
      Integrable (fun x ↦ ∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) (Measure.pi μ) :=
    integrable_evalTerm hp (by omega) hM hN hlp hmom hz (hbase_wf t)
  have hexpand_pt (x : UpperIdx N → ℂ) :
      ((‖∑ i : Fin N, Q i x‖ ^ (2 * p) : ℝ) : ℂ) =
        ∑ t : Fin (2 * p) → Fin N, ∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x := by
    have hprod_conj : ∀ w : ℂ,
        ∏ r : Fin (2 * p), conjBool (decide (p ≤ r.val)) w = ((‖w‖ ^ (2 * p) : ℝ) : ℂ) := by
      intro w
      have hsplit : ∏ r : Fin (2 * p), conjBool (decide (p ≤ r.val)) w =
          (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ r.val < p),
            conjBool (decide (p ≤ r.val)) w) *
          (∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ ¬ r.val < p),
            conjBool (decide (p ≤ r.val)) w) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin
            (2 * p) ↦ r.val < p) _).symm
      rw [hsplit]
      have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ r.val < p),
            conjBool (decide (p ≤ r.val)) w = w ^ p := by
        have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ r.val < p),
              conjBool (decide (p ≤ r.val)) w =
            ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ r.val < p), w :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hlt : r.val < p := (Finset.mem_filter.mp hr).2
            have hnot : ¬ p ≤ r.val := by omega
            simp [hnot]
        rw [hcongr, Finset.prod_const]
        congr 1
        refine (Finset.card_bij
          (s := Finset.univ.filter fun r : Fin (2 * p) ↦ r.val < p)
          (t := (Finset.univ : Finset (Fin p)))
          (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun u _ ↦ ⟨⟨u.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩)).trans (by simp)
      have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ ¬ r.val < p),
            conjBool (decide (p ≤ r.val)) w = (star w) ^ p := by
        have hcongr : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ ¬ r.val < p),
              conjBool (decide (p ≤ r.val)) w =
            ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ ¬ r.val < p), star w :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hge : p ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
            simp [hge]
        rw [hcongr, Finset.prod_const]
        congr 1
        refine (Finset.card_bij
          (s := Finset.univ.filter fun r : Fin (2 * p) ↦ ¬ r.val < p)
          (t := (Finset.univ : Finset (Fin p)))
          (fun r hr ↦ ⟨r.val - p, by have := r.isLt; have := (Finset.mem_filter.mp hr).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have h1' : p ≤ r₁.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr₁).2
            have h2' : p ≤ r₂.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr₂).2
            have hv : r₁.val - p = r₂.val - p := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun u _ ↦ ⟨⟨u.val + p, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by simp)⟩)).trans (by simp)
      rw [h1, h2, ← mul_pow]
      have hmul : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 p]
    rw [← hprod_conj (∑ i : Fin N, Q i x)]
    have hsum_conj (r : Fin (2 * p)) :
        conjBool (decide (p ≤ r.val)) (∑ i : Fin N, Q i x) =
          ∑ i : Fin N, evalFactor μ z (baseFac i (decide (p ≤ r.val))) x := by
      simp_rw [heval_base]
      cases decide (p ≤ r.val) <;> simp
    simp_rw [hsum_conj]
    exact Fintype.prod_sum fun (r : Fin (2 * p)) (i : Fin N) ↦
      evalFactor μ z (baseFac i (decide (p ≤ r.val))) x
  have hsum_complex_int : Integrable (fun x ↦ ((‖∑ i : Fin N, Q i x‖ ^ (2 * p) : ℝ) : ℂ))
      (Measure.pi μ) := by
    simp_rw [hexpand_pt]
    exact integrable_finsetSum Finset.univ fun t _ ↦ hterm_int t
  have hsum_real_int : Integrable (fun x ↦ ‖∑ i : Fin N, Q i x‖ ^ (2 * p)) (Measure.pi μ) := by
    have h := hsum_complex_int.norm
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have havg_eq (x : UpperIdx N → ℂ) :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, Q i x‖ ^ (2 * p) =
        (N : ℝ)⁻¹ ^ (2 * p) * ‖∑ i : Fin N, Q i x‖ ^ (2 * p) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have havg_int : Integrable (fun x ↦ ‖(N : ℂ)⁻¹ * ∑ i : Fin N, Q i x‖ ^ (2 * p))
      (Measure.pi μ) := by
    simp_rw [havg_eq]
    exact hsum_real_int.const_mul _
  refine ⟨havg_int, ?_⟩
  change ∫ x, ‖(N : ℂ)⁻¹ * ∑ i : Fin N, Q i x‖ ^ (2 * p) ∂Measure.pi μ ≤ _
  simp_rw [havg_eq]
  rw [integral_const_mul]
  have hint_sum_eq : ∫ x, ‖∑ i : Fin N, Q i x‖ ^ (2 * p) ∂Measure.pi μ =
      ‖∑ t : Fin (2 * p) → Fin N,
        ∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖ := by
    have h1 : ((∫ x, ‖∑ i : Fin N, Q i x‖ ^ (2 * p) ∂Measure.pi μ : ℝ) : ℂ) =
        ∑ t : Fin (2 * p) → Fin N,
          ∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm hsum_real_int
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm]
      simp_rw [hexpand_pt]
      exact integral_finsetSum Finset.univ fun t _ ↦ hterm_int t
    rw [← h1, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
  rw [hint_sum_eq]
  set L_mult : ℝ := ((2 * p * (1 + 8 * p)) : ℝ) ^ (2 * p)
  set E_bad : ℝ := (2 * p : ℝ) * (C_good + C_bad) ^ (2 * p - 1) * C_bad *
    ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ))
  have hEbad_nn : 0 ≤ E_bad := by
    have : 0 ≤ ((Measure.pi μ).real Ξᶜ) ^ (1 / (4 * p : ℝ)) := Real.rpow_nonneg measureReal_nonneg _
    positivity
  have hterm_bd (t : Fin (2 * p) → Fin N) :
      ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖ ≤
        L_mult * (C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad) := by
    set loneL := (loneFinset t).toList
    have hlone_nd : loneL.Nodup := Finset.nodup_toList _
    have hlone_len : loneL.length = (loneFinset t).card := Finset.length_toList _
    have hlone_le : loneL.length ≤ 2 * p := by
      rw [hlone_len]
      exact (Finset.card_le_univ _).trans (by simp)
    have hne : ∀ r ∈ loneL, ∀ s : Fin (2 * p), s ≠ r →
        FactorNoEndpoint (baseTerm t r).idx (baseTerm t s) := by
      intro r hr s hsr
      have hr' := (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
      rw [factorNoEndpoint_base]
      exact fun heq ↦ hsr (hr' s heq)
    have huniq : ∀ r ∈ loneL, ∀ r' ∈ loneL, r ≠ r' →
        (baseTerm t r).idx ≠ (baseTerm t r').idx := by
      intro r hr r' _ hrr' heq
      have hr_lone := (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
      exact hrr' (hr_lone r' heq.symm).symm
    have hexp := integral_norm_expandTermLoneList_le hp hM hN hlp hmom hz loneL 0 (baseTerm t)
      hlone_nd (by omega) (hbase_wf t) hne huniq
    refine hexp.2.2.trans ?_
    set R := expandTermLoneList loneL (baseTerm t)
    have hR_elem (T' : Fin (2 * p) → ResFactor N) (hT' : T' ∈ R) :
        ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (T' r) x) ∂Measure.pi μ‖ ≤
          C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad := by
      have hp' := hexp.2.1 T' hT'
      have hT'_wf : TermWF p (2 * p) T' := termWF_mono (by omega) hp'.1
      have hT'_deg : 2 * p + (loneFinset t).card ≤ termEffDeg T' := by
        rw [hbase_deg, hlone_len] at hp'; omega
      exact term_integral_bound hp hM hN hmean hlp hmom hz hc₀ hB hA hΦ0 hΦ1 hCim hsmall hscale
        hT'_wf hT'_deg
    have hsum_list : (R.map fun T' ↦
          ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (T' r) x) ∂Measure.pi μ‖).sum ≤
        (R.length : ℝ) * (C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad) := by
      have hgen : ∀ L : List (Fin (2 * p) → ResFactor N),
          (∀ T' ∈ L, ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (T' r) x) ∂Measure.pi μ‖ ≤
            C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad) →
          (L.map fun T' ↦ ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (T' r) x) ∂Measure.pi μ‖).sum ≤
            (L.length : ℝ) * (C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons u us ihu =>
          intro hL
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hL u (List.mem_cons_self ..)
          have h2 := ihu fun v hv ↦ hL v (List.mem_cons_of_mem u hv)
          linarith
      exact hgen R hR_elem
    have hR_len : (R.length : ℝ) ≤ L_mult := by
      have hnat : R.length ≤ (2 * p * (1 + 8 * p)) ^ (2 * p) :=
        hexp.1.trans (Nat.pow_le_pow_right (by nlinarith) hlone_le)
      dsimp only [L_mult]
      exact_mod_cast hnat
    exact hsum_list.trans (mul_le_mul_of_nonneg_right hR_len (by positivity))
  have htri : ‖∑ t : Fin (2 * p) → Fin N,
        ∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖ ≤
      L_mult * (C_good ^ (2 * p) *
          (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card)) +
        (N : ℝ) ^ (2 * p) * E_bad) := by
    calc ‖∑ t : Fin (2 * p) → Fin N,
            ∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖
        ≤ ∑ t : Fin (2 * p) → Fin N,
            ‖∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t : Fin (2 * p) → Fin N,
            L_mult * (C_good ^ (2 * p) * Φ ^ (2 * p + (loneFinset t).card) + E_bad) :=
          Finset.sum_le_sum fun t _ ↦ hterm_bd t
      _ = L_mult * (C_good ^ (2 * p) *
            (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card)) +
          (N : ℝ) ^ (2 * p) * E_bad) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
  have hpat_sum : (N : ℝ)⁻¹ ^ (2 * p) *
      (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card)) ≤
      (2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * Φ ^ (4 * p) := by
    have hgroup : ∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card) =
        ∑ π : Fin (2 * p) → Fin (2 * p),
          ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π),
            Φ ^ (2 * p + (loneFinset t).card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := tuplePattern)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [hgroup, Finset.mul_sum]
    have hinvN_le : (N : ℝ)⁻¹ ≤ C_im * Φ ^ 2 := by
      have : 0 ≤ A_bd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 := by positivity
      linarith
    have hterm_pat (π : Fin (2 * p) → Fin (2 * p)) :
        (N : ℝ)⁻¹ ^ (2 * p) *
          (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π),
            Φ ^ (2 * p + (loneFinset t).card)) ≤ C_im ^ (2 * p) * Φ ^ (4 * p) := by
      by_cases hne : (Finset.univ.filter
          (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π)).Nonempty
      · rcases hne with ⟨t₀, ht₀⟩
        have hπ_eq : tuplePattern t₀ = π := (Finset.mem_filter.mp ht₀).2
        have hcongr : ∑ t ∈ Finset.univ.filter
              (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π),
              Φ ^ (2 * p + (loneFinset t).card) =
            ((Finset.univ.filter
              (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π)).card : ℝ) *
              Φ ^ (2 * p + (loneFinset π).card) := by
          have h1 : ∀ t ∈ Finset.univ.filter
                (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π),
              Φ ^ (2 * p + (loneFinset t).card) = Φ ^ (2 * p + (loneFinset π).card) := by
            intro t ht
            rw [loneFinset_eq_tuplePattern t, (Finset.mem_filter.mp ht).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcard_le : ((Finset.univ.filter
              (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π)).card : ℝ) ≤
            (N : ℝ) ^ (Finset.univ.image π).card := by
          exact_mod_cast card_filter_tuplePattern_le (N := N) π
        have hcomb := two_mul_sub_image_ge t₀
        rw [card_image_eq_tuplePattern t₀, loneFinset_eq_tuplePattern t₀, hπ_eq] at hcomb
        set m := (Finset.univ.image π).card
        set l := (loneFinset π).card
        have hinv_cancel : (N : ℝ)⁻¹ ^ (2 * p) * (N : ℝ) ^ m = (N : ℝ)⁻¹ ^ (2 * p - m) := by
          have hsplit : 2 * p = (2 * p - m) + m := (Nat.sub_add_cancel hcomb.1).symm
          conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne',
            one_pow, mul_one]
        calc (N : ℝ)⁻¹ ^ (2 * p) * (((Finset.univ.filter
                (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π)).card : ℝ) *
                Φ ^ (2 * p + l))
            ≤ (N : ℝ)⁻¹ ^ (2 * p) * ((N : ℝ) ^ m * Φ ^ (2 * p + l)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
          _ = (N : ℝ)⁻¹ ^ (2 * p - m) * Φ ^ (2 * p + l) := by rw [← mul_assoc, hinv_cancel]
          _ ≤ (C_im * Φ ^ 2) ^ (2 * p - m) * Φ ^ (2 * p + l) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hinvN_le _) (by positivity)
          _ = C_im ^ (2 * p - m) * Φ ^ (2 * (2 * p - m) + (2 * p + l)) := by
              rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
          _ ≤ C_im ^ (2 * p) * Φ ^ (4 * p) := by
              have hCpow : C_im ^ (2 * p - m) ≤ C_im ^ (2 * p) :=
                pow_le_pow_right₀ hCim (Nat.sub_le _ _)
              have hΦpow : Φ ^ (2 * (2 * p - m) + (2 * p + l)) ≤ Φ ^ (4 * p) :=
                pow_le_pow_of_le_one hΦ0.le hΦ1 (by omega)
              exact mul_le_mul hCpow hΦpow (by positivity) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
        positivity
    calc ∑ π : Fin (2 * p) → Fin (2 * p),
          (N : ℝ)⁻¹ ^ (2 * p) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * p) → Fin N ↦ tuplePattern t = π),
              Φ ^ (2 * p + (loneFinset t).card))
        ≤ ∑ _π : Fin (2 * p) → Fin (2 * p), C_im ^ (2 * p) * Φ ^ (4 * p) :=
          Finset.sum_le_sum fun π _ ↦ hterm_pat π
      _ = (2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * Φ ^ (4 * p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hcancN : (N : ℝ)⁻¹ ^ (2 * p) * (N : ℝ) ^ (2 * p) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow]
  calc (N : ℝ)⁻¹ ^ (2 * p) * ‖∑ t : Fin (2 * p) → Fin N,
          ∫ x, (∏ r : Fin (2 * p), evalFactor μ z (baseTerm t r) x) ∂Measure.pi μ‖
      ≤ (N : ℝ)⁻¹ ^ (2 * p) * (L_mult * (C_good ^ (2 * p) *
          (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card)) +
          (N : ℝ) ^ (2 * p) * E_bad)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = L_mult * (C_good ^ (2 * p) * ((N : ℝ)⁻¹ ^ (2 * p) *
          (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card))) +
          ((N : ℝ)⁻¹ ^ (2 * p) * (N : ℝ) ^ (2 * p)) * E_bad) := by ring
    _ = L_mult * (C_good ^ (2 * p) * ((N : ℝ)⁻¹ ^ (2 * p) *
          (∑ t : Fin (2 * p) → Fin N, Φ ^ (2 * p + (loneFinset t).card))) + E_bad) := by
        rw [hcancN, one_mul]
    _ ≤ L_mult * (C_good ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * Φ ^ (4 * p)) +
          E_bad) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        exact mul_le_mul_of_nonneg_left hpat_sum (by positivity)
    _ = L_mult * ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_good ^ (2 * p) * Φ ^ (4 * p) +
          E_bad) := by ring

/-- **Markov tail bound for fluctuation averaging**: high-probability bound for
`‖N⁻¹ ∑_i Q_i ((G_{ii})⁻¹)‖`. -/
theorem measureReal_gt_avg_rowColFluct_invDiag_le {μ : UpperIdx N → Measure ℂ}
    [∀ q, IsProbabilityMeasure (μ q)] {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hmean : ∀ u, ∫ c : ℂ, c ∂μ u = 0)
    (hlp : ∀ u, MemLp (id : ℂ → ℂ) ((8 * p * (4 * p + 1) : ℕ) : ℝ≥0∞) (μ u))
    (hmom : ∀ u, ∫ c : ℂ, ‖c‖ ^ (8 * p * (4 * p + 1)) ∂μ u ≤
      M * (N : ℝ)⁻¹ ^ (4 * p * (4 * p + 1)))
    {z : ℂ} (hz : 0 < z.im) {c₀ B_diag A_bd Φ C_im t : ℝ}
    (hc₀ : 0 < c₀) (hB : 1 ≤ B_diag) (hA : 0 ≤ A_bd) (hΦ0 : 0 < Φ) (hΦ1 : Φ ≤ 1)
    (hCim : 1 ≤ C_im) (hsmall : (2 : ℝ) ^ (2 * p + 1) * Φ ≤ c₀ / 4)
    (hscale : (N : ℝ)⁻¹ + A_bd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ C_im * Φ ^ 2)
    (ht : 0 < t) :
    (Measure.pi μ).real {x | t < ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖} ≤
      ((2 * p * (1 + 8 * p)) : ℝ) ^ (2 * p) *
        ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) *
            fluctGoodConst p M c₀ B_diag C_im ^ (2 * p) * Φ ^ (4 * p) +
          (2 * p : ℝ) *
            (fluctGoodConst p M c₀ B_diag C_im + fluctBadConst p z M) ^ (2 * p - 1) *
            fluctBadConst p z M *
            ((Measure.pi μ).real (diagOffGoodEvent N z c₀ B_diag A_bd Φ)ᶜ) ^
              (1 / (4 * p : ℝ))) / t ^ (2 * p) := by
  have hmom_bd := integral_norm_avg_rowColFluct_invDiag_pow_le hp hM hN hmean hlp hmom hz
    hc₀ hB hA hΦ0 hΦ1 hCim hsmall hscale
  let S := {x : UpperIdx N → ℂ | t < ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
      rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖}
  have hS_meas : MeasurableSet S := by
    have hsm : Measurable fun x ↦ (N : ℂ)⁻¹ * ∑ i : Fin N,
        rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x := by
      refine Measurable.const_mul ?_ _
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (stronglyMeasurable_rowColFluct μ i
          (measurable_minorResEntry_hermOfUpper z ∅ i i).inv.stronglyMeasurable).measurable
    exact measurableSet_lt measurable_const hsm.norm
  have hmk : (Measure.pi μ).real S ≤
      (∫ x, ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ ^ (2 * p)
        ∂Measure.pi μ) / t ^ (2 * p) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : t ^ (2 * p) * (Measure.pi μ).real S =
        ∫ x, S.indicator (fun _ ↦ t ^ (2 * p)) x ∂Measure.pi μ := by
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
    rw [mul_comm, h1]
    refine integral_mono ((integrable_const _).indicator hS_meas) hmom_bd.1 fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ ht.le (le_of_lt hx) _
    · rw [Set.indicator_of_notMem hx]
      exact pow_nonneg (norm_nonneg _) _
  exact hmk.trans (div_le_div_of_nonneg_right hmom_bd.2 (by positivity))

end

end ProbabilityTheory
