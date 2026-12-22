module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.ModelQuadratic
public import PaperLib.Analysis.HarmonicAnalysis.PolynomialWeight

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Translation-Invariant Hard-Ball Multilinear Functional and Lattice Reduction

Under standard Lean axioms, measure-theoretic inequalities and the translation-invariant hard-ball
multilinear
functional $\widetilde{G}_p(\rho)^p$ used in Bourgain–Demeter ball inflation and broad–narrow
decoupling:

* `ENNReal` discrete/integral Hölder, Cauchy–Schwarz, $d$-fold multilinear Hölder, $(2, p)$
  interpolation, and finite/countable subadditivity and convexity inequalities.
* Spatial grid averaging identity `lintegral_eq_avg_grid_sum` with zero cube-partition overhead.
* Lattice summability of $(1 + \|q\|)^{-r}$ on $\mathbb{Z}^d$ via `hpPolyWtMass14`.
* Translation-invariant hard-ball functional `hardBallMultiPow` ($\widetilde{G}_p(\rho)^p$) and
  the lattice weight reduction theorem `weighted_multi_le_hardBallMultiPow`, converting
  `hpPolyWt10`-averaged multilinear integrals back into `hardBallMultiPow` with zero weight-decay
  loss.

## Main declarations

* `ENNReal` Hölder, subadditivity, and grid averaging: `MeasureTheory.hpEnnreal_finsetProdRpow`,
  `MeasureTheory.ennreal_sum_tsum`, `MeasureTheory.ennreal_sum_mul_rpow_le`,
  `MeasureTheory.ennreal_sum_rpow_le_card_mul_sum_rpow`,
  `MeasureTheory.ennreal_sum_rpow_le_sum_rpow`, `MeasureTheory.ennreal_sum_rpow_mul_rpow_le`,
  `MeasureTheory.ennreal_lintegral_rpow_mul_rpow_le`,
  `MeasureTheory.ennreal_lintegral_mul_le_sqrt_mul_sqrt`,
  `MeasureTheory.ennreal_lintegral_prod_rpow_inv_le`,
  `MeasureTheory.ennreal_tsum_rpow_le_tsum_rpow`, `MeasureTheory.ennreal_tsum_mul_rpow_le`,
  `MeasureTheory.ennreal_prod_tsum_fin`, `MeasureTheory.lintegral_eq_avg_grid_sum`.
* Lattice summability and hard-ball functional: `MeasureTheory.intVec`,
  `MeasureTheory.tsum_intVec_one_add_norm_rpow_le`, `MeasureTheory.lintegral_eq_tsum_shifted_grid`,
  `MeasureTheory.ballL2Avg`, `MeasureTheory.hardBallMultiPow`,
  `MeasureTheory.weighted_multi_le_hardBallMultiPow`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open scoped ENNReal BigOperators

section ENNRealInequalities

/-- A nonnegative real power distributes over a finite product in `ℝ≥0∞`. -/
lemma hpEnnreal_finsetProdRpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Finite sums commute with countable sums (`tsum`) in `ℝ≥0∞`. -/
lemma ennreal_sum_tsum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' x : α, f i x) = ∑' x : α, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [ih, ← tsum_add]

/-- Weighted finite-sum Hölder / Jensen inequality in `ℝ≥0∞` for `1 ≤ r`:
`(∑ i ∈ s, w i * a i)^r ≤ (∑ i ∈ s, w i)^(r - 1) * ∑ i ∈ s, w i * a i ^ r`. -/
lemma ennreal_sum_mul_rpow_le {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (w a : ι → ℝ≥0∞) :
    (∑ i ∈ s, w i * a i) ^ r ≤
      (∑ i ∈ s, w i) ^ (r - 1) * ∑ i ∈ s, w i * a i ^ r := by
  have hr0 : 0 < r := by linarith
  rcases hr.eq_or_lt with rfl | hr1
  · simp
  let p : ℝ := r
  let q : ℝ := r / (r - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    have hne : r - 1 ≠ 0 := by linarith
    dsimp [p, q]
    field_simp [hr0.ne', hne]
    ring
  have h1 : ∀ i ∈ s, w i * a i = w i ^ (1 / q) * (w i ^ (1 / p) * a i) := fun i _ ↦ by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (by positivity) (by positivity)]
    have hexp : 1 / q + 1 / p = 1 := by
      rw [add_comm]; simpa [one_div] using hpq.inv_add_inv_eq_one
    rw [hexp, ENNReal.rpow_one]
  have hsum_eq : ∑ i ∈ s, w i * a i = ∑ i ∈ s, w i ^ (1 / q) * (w i ^ (1 / p) * a i) :=
    Finset.sum_congr rfl h1
  rw [hsum_eq]
  have hhol := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ w i ^ (1 / q))
    (fun i ↦ w i ^ (1 / p) * a i) hpq.symm
  have hpow := ENNReal.rpow_le_rpow hhol hr0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at hpow
  refine hpow.trans_eq ?_
  have h1q : ∑ i ∈ s, (w i ^ (1 / q)) ^ q = ∑ i ∈ s, w i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one]
  have h1p : ∑ i ∈ s, (w i ^ (1 / p) * a i) ^ p = ∑ i ∈ s, w i * a i ^ r := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  rw [h1q, h1p, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  congr 2
  dsimp [q]
  have hne : r - 1 ≠ 0 := by linarith
  field_simp [hr0.ne', hne]

/-- Unweighted finite-sum Hölder inequality in `ℝ≥0∞` for `1 ≤ r`:
`(∑ i ∈ s, a i)^r ≤ (s.card : ℝ≥0∞)^(r - 1) * ∑ i ∈ s, a i ^ r`. -/
lemma ennreal_sum_rpow_le_card_mul_sum_rpow {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ r ≤ (s.card : ℝ≥0∞) ^ (r - 1) * ∑ i ∈ s, a i ^ r := by
  have h := ennreal_sum_mul_rpow_le s hr (fun _ ↦ (1 : ℝ≥0∞)) a
  have h1 : (∑ _i ∈ s, (1 : ℝ≥0∞)) = (s.card : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa only [one_mul, h1] using h

/-- Subadditivity of `x ↦ x^γ` on finite sums in `ℝ≥0∞` for `0 < γ ≤ 1`. -/
lemma ennreal_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ γ ≤ ∑ i ∈ s, a i ^ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hγ0]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h2 := ENNReal.rpow_add_le_add_rpow (a x) (∑ i ∈ t, a i) hγ0.le hγ1
    exact h2.trans (add_le_add_right ih _)

/-- Weighted finite-sum `(a, b)` Hölder inequality in `ℝ≥0∞` for `a, b > 0` with `a + b = 1`:
`∑ i ∈ s, X i ^ a * Y i ^ b ≤ (∑ i ∈ s, X i) ^ a * (∑ i ∈ s, Y i) ^ b`. -/
lemma ennreal_sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (X Y : ι → ℝ≥0∞) :
    ∑ i ∈ s, X i ^ a * Y i ^ b ≤ (∑ i ∈ s, X i) ^ a * (∑ i ∈ s, Y i) ^ b := by
  have hpq : (a⁻¹).HolderConjugate (b⁻¹) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ ha).mpr (by linarith), ?_⟩
    simp [hab]
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ X i ^ a) (fun i ↦ Y i ^ b) hpq
  refine h.trans_eq ?_
  have hX : ∑ i ∈ s, (X i ^ a) ^ a⁻¹ = ∑ i ∈ s, X i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one]
  have hY : ∑ i ∈ s, (Y i ^ b) ^ b⁻¹ = ∑ i ∈ s, Y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hb.ne', ENNReal.rpow_one]
  rw [hX, hY, one_div, inv_inv, one_div, inv_inv]

/-- Integral `(a, b)` Hölder inequality in `ℝ≥0∞` for `a, b > 0` with `a + b = 1`:
`∫⁻ z, F z ^ a * G z ^ b ∂μ ≤ (∫⁻ z, F z ∂μ) ^ a * (∫⁻ z, G z ∂μ) ^ b`. -/
lemma ennreal_lintegral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ z, F z ^ a * G z ^ b ∂μ ≤ (∫⁻ z, F z ∂μ) ^ a * (∫⁻ z, G z ∂μ) ^ b := by
  have hpq : (a⁻¹).HolderConjugate (b⁻¹) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ ha).mpr (by linarith), ?_⟩
    simp [hab]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hF.pow_const a) (hG.pow_const b)
  refine h.trans_eq ?_
  have h1 : (fun z ↦ (F z ^ a) ^ a⁻¹) = F := by
    ext z; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one]
  have h2 : (fun z ↦ (G z ^ b) ^ b⁻¹) = G := by
    ext z; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hb.ne', ENNReal.rpow_one]
  rw [h1, h2, one_div, inv_inv, one_div, inv_inv]

/-- Cauchy–Schwarz inequality in `ℝ≥0∞`:
`∫⁻ z, F z * G z ∂μ ≤ (∫⁻ z, F z ^ 2 ∂μ)^(1/2) * (∫⁻ z, G z ^ 2 ∂μ)^(1/2)`. -/
lemma ennreal_lintegral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ z, F z * G z ∂μ ≤
      (∫⁻ z, F z ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ z, G z ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ennreal_lintegral_rpow_mul_rpow_le (μ := μ)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (hF.pow_const (2 : ℝ)) (hG.pow_const (2 : ℝ))
  have h1 : ∫⁻ z, F z * G z ∂μ =
      ∫⁻ z, (F z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ∂μ := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  rw [h1]
  exact h

/-- Multilinear Hölder inequality in `ℝ≥0∞` for any finite product `s : Finset ι` (`s.Nonempty`):
`∫⁻ z, (∏ j ∈ s, F j z) ^ (1 / s.card) ∂μ ≤ ∏ j ∈ s, (∫⁻ z, F j z ∂μ) ^ (1 / s.card)`. -/
lemma ennreal_lintegral_prod_rpow_inv_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → α → ℝ≥0∞)
    (hF : ∀ j ∈ s, AEMeasurable (F j) μ) :
    ∫⁻ z, (∏ j ∈ s, F j z) ^ (1 / (s.card : ℝ)) ∂μ ≤
      ∏ j ∈ s, (∫⁻ z, F j z ∂μ) ^ (1 / (s.card : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · have hk : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
      have hk1 : (0 : ℝ) < ((t.card : ℝ) + 1) := by positivity
      have hcard : ((insert i t).card : ℝ) = (t.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hi]; push_cast; ring
      let a : ℝ := 1 / ((t.card : ℝ) + 1)
      let b : ℝ := (t.card : ℝ) / ((t.card : ℝ) + 1)
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hk1.ne']; ring
      have hprod_eq : (fun z ↦ (∏ j ∈ insert i t, F j z) ^ (1 / ((insert i t).card : ℝ))) =
          fun z ↦ F i z ^ a * ((∏ j ∈ t, F j z) ^ (1 / (t.card : ℝ))) ^ b := by
        ext z
        rw [Finset.prod_insert hi, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hcard,
          ← ENNReal.rpow_mul]
        congr 2
        dsimp [a, b]; field_simp [hk.ne', hk1.ne']
      rw [hprod_eq]
      have hFi : AEMeasurable (F i) μ := hF i (Finset.mem_insert_self i t)
      have hFt : AEMeasurable (fun z ↦ (∏ j ∈ t, F j z) ^ (1 / (t.card : ℝ))) μ :=
        (Finset.aemeasurable_fun_prod t fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)).pow_const _
      have hhol := ennreal_lintegral_rpow_mul_rpow_le ha hb hab hFi hFt
      have hih := ih ht (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
      have hrpow := ENNReal.rpow_le_rpow hih hb.le
      rw [hpEnnreal_finsetProdRpow _ _ hb.le] at hrpow
      refine hhol.trans ((mul_le_mul_right hrpow _).trans_eq ?_)
      rw [Finset.prod_insert hi, hcard]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [b]; field_simp [hk.ne', hk1.ne']

/-- Countable-sum subadditivity in `ℝ≥0∞` for `0 < γ ≤ 1`. -/
lemma ennreal_tsum_rpow_le_tsum_rpow {α : Type*} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (a : α → ℝ≥0∞) :
    (∑' x, a x) ^ γ ≤ ∑' x, a x ^ γ := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hγ0.le]
  refine iSup_le fun s ↦ ?_
  exact (ennreal_sum_rpow_le_sum_rpow s hγ0 hγ1 a).trans (sum_le_tsum s)

/-- Countable-sum weighted Hölder / Jensen inequality in `ℝ≥0∞` for `1 ≤ r`. -/
lemma ennreal_tsum_mul_rpow_le {α : Type*} {r : ℝ} (hr : 1 ≤ r) (w a : α → ℝ≥0∞) :
    (∑' x, w x * a x) ^ r ≤ (∑' x, w x) ^ (r - 1) * ∑' x, w x * a x ^ r := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r - 1 := by linarith
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hr0.le]
  refine iSup_le fun s ↦ ?_
  calc (∑ i ∈ s, w i * a i) ^ r
      ≤ (∑ i ∈ s, w i) ^ (r - 1) * ∑ i ∈ s, w i * a i ^ r := ennreal_sum_mul_rpow_le s hr w a
    _ ≤ (∑' x, w x) ^ (r - 1) * ∑' x, w x * a x ^ r :=
        mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) hr1) (sum_le_tsum s)

/-- Product of `d` `tsum`s in `ℝ≥0∞` equals the `tsum` over `Fin d → α` of products. -/
lemma ennreal_prod_tsum_fin {α : Type*} :
    ∀ {d : ℕ} (F : Fin d → α → ℝ≥0∞),
      (∏ j : Fin d, ∑' x : α, F j x) = ∑' Q : Fin d → α, ∏ j : Fin d, F j (Q j)
  | 0, F => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    symm
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | d + 1, F => by
    rw [Fin.prod_univ_succ, ennreal_prod_tsum_fin (fun j ↦ F j.succ)]
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun p : α × (Fin d → α) ↦ F 0 p.1 * ∏ j : Fin d, F j.succ (p.2 j))]
    let e : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun Q ↦ (Q 0, fun j ↦ Q j.succ)
        left_inv := fun ⟨a, f⟩ ↦ by ext <;> simp
        right_inv := fun Q ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨a, f⟩ ↦ ?_
    simp [e, Fin.prod_univ_succ]

/-- **Spatial grid averaging identity** on `ℝ^d`: for any `S ≥ 1`, `ρ > 0`, and measurable
`F : ℝ^d → ℝ≥0∞`,
`∫⁻ y, F y = (S^d)⁻¹ * ∫⁻ z₀, ∑ k : Fin d → Fin S, F (z₀ + ρ⁻¹ • k)`. -/
lemma lintegral_eq_avg_grid_sum {d S : ℕ} (hS : 1 ≤ S) {ρ : ℝ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hF : AEMeasurable F volume) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), F y =
      ENNReal.ofReal (((S : ℝ) ^ d)⁻¹) *
        ∫⁻ z₀ : EuclideanSpace ℝ (Fin d),
          ∑ k : Fin d → Fin S,
            F (z₀ + ρ⁻¹ • WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))) := by
  have hSd_pos : (0 : ℝ) < (S : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hS) d
  have hsum : ∫⁻ z₀ : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d → Fin S,
          F (z₀ + ρ⁻¹ • WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))) =
      ENNReal.ofReal ((S : ℝ) ^ d) * ∫⁻ y : EuclideanSpace ℝ (Fin d), F y := by
    have hmeas : ∀ k : Fin d → Fin S,
        AEMeasurable (fun z₀ : EuclideanSpace ℝ (Fin d) ↦
          F (z₀ + ρ⁻¹ • WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ)))) volume := fun k ↦
      hF.comp_quasiMeasurePreserving (measurePreserving_add_right volume _).quasiMeasurePreserving
    rw [lintegral_finsetSum' Finset.univ fun k _ ↦ hmeas k]
    have hconst : ∀ k : Fin d → Fin S,
        ∫⁻ z₀ : EuclideanSpace ℝ (Fin d),
          F (z₀ + ρ⁻¹ • WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))) =
        ∫⁻ y : EuclideanSpace ℝ (Fin d), F y := fun k ↦
      lintegral_add_right_eq_self F _
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_pow (Nat.cast_nonneg S), ENNReal.ofReal_natCast]
    push_cast; rfl
  rw [hsum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hSd_pos.ne',
    ENNReal.ofReal_one, one_mul]

end ENNRealInequalities

section LatticeSummability

/-- Embed an integer lattice vector `q : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intVec {d : ℕ} (q : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (q i : ℝ)

/-- Coordinate evaluation of the integer lattice embedding `intVec`. -/
@[simp]
lemma intVec_apply {d : ℕ} (q : Fin d → ℤ) (i : Fin d) : intVec q i = (q i : ℝ) := rfl

/-- Lattice summability of `(1 + ‖q‖)^{-r}` over `ℤ^d` for every `r > d`, bounded explicitly in
terms of `hpPolyWtMass14 d r`. -/
lemma tsum_intVec_one_add_norm_rpow_le {d : ℕ} {r : ℝ} (hr : (d : ℝ) < r) :
    ∑' q : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r)) ≤
      ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r * hpPolyWtMass14 d r) := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg d) hr.le
  let U : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, (q i : ℝ) ≤ x i ∧ x i < (q i : ℝ) + 1}
  have hU_meas : ∀ q, MeasurableSet (U q) := fun q ↦ by
    have heq : U q = ⋂ i : Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ico (q i : ℝ) ((q i : ℝ) + 1) := by
      ext x; simp [U]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hU_vol : ∀ q, volume (U q) = 1 := fun q ↦ by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (hU_meas q).nullMeasurableSet]
    have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' U q =
        Set.univ.pi fun i : Fin d ↦ Set.Ico (q i : ℝ) ((q i : ℝ) + 1) := by
      ext x; simp [U]
    rw [hpre, volume_pi_pi]
    simp
  have hU_disj : Pairwise fun q₁ q₂ ↦ Disjoint (U q₁) (U q₂) := by
    intro q₁ q₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hx₁ i; have h2 := hx₂ i
    rcases hi.lt_or_gt with hlt | hgt
    · have hle : (q₁ i : ℝ) + 1 ≤ (q₂ i : ℝ) := by exact_mod_cast hlt
      linarith
    · have hle : (q₂ i : ℝ) + 1 ≤ (q₁ i : ℝ) := by exact_mod_cast hgt
      linarith
  have hpt : ∀ q (x : EuclideanSpace ℝ (Fin d)), x ∈ U q →
      (1 + ‖intVec q‖) ^ (-r) ≤ (1 + Real.sqrt (d : ℝ)) ^ r * (1 + ‖x‖) ^ (-r) := by
    intro q x hx
    have hdiff : ‖x - intVec q‖ ≤ Real.sqrt (d : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin d, ‖x i - (q i : ℝ)‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            have hi := hx i
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = Real.sqrt (d : ℝ) := by simp
    have htri : ‖x‖ ≤ ‖intVec q‖ + Real.sqrt (d : ℝ) := by
      have h1 : ‖x‖ = ‖intVec q + (x - intVec q)‖ := by congr 1; abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add_right hdiff _)
    have hmul : 1 + ‖x‖ ≤ (1 + Real.sqrt (d : ℝ)) * (1 + ‖intVec q‖) := by
      nlinarith [norm_nonneg (intVec q), Real.sqrt_nonneg (d : ℝ)]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      le_mul_inv_iff₀ (by positivity)]
    calc ((1 + ‖intVec q‖) ^ r)⁻¹ * (1 + ‖x‖) ^ r
        ≤ ((1 + ‖intVec q‖) ^ r)⁻¹ * ((1 + Real.sqrt (d : ℝ)) * (1 + ‖intVec q‖)) ^ r :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul hr0) (by positivity)
      _ = ((1 + ‖intVec q‖) ^ r)⁻¹ * ((1 + Real.sqrt (d : ℝ)) ^ r * (1 + ‖intVec q‖) ^ r) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = (1 + Real.sqrt (d : ℝ)) ^ r := by
          have hne : (1 + ‖intVec q‖) ^ r ≠ 0 := (Real.rpow_pos_of_pos (by positivity) r).ne'
          field_simp [hne]
  have hterm : ∀ q : Fin d → ℤ,
      ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r)) ≤
        ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ∫⁻ x in U q, ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) := fun q ↦ by
    calc ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r))
        = ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r)) * volume (U q) := by rw [hU_vol q, mul_one]
      _ = ∫⁻ _x in U q, ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r)) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in U q,
            ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r * (1 + ‖x‖) ^ (-r)) :=
          setLIntegral_mono' (hU_meas q) fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt q x hx)
      _ = ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
            ∫⁻ x in U q, ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 + Real.sqrt (d : ℝ)) ^ r)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∑' q : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-r))
      ≤ ∑' q : Fin d → ℤ, ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ∫⁻ x in U q, ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ∑' q : Fin d → ℤ, ∫⁻ x in U q, ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ∫⁻ x in ⋃ q : Fin d → ℤ, U q, ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) := by
        rw [lintegral_iUnion hU_meas hU_disj]
    _ ≤ ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖x‖) ^ (-r)) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r) *
          ENNReal.ofReal (hpPolyWtMass14 d r) := by
        have hpw := lintegral_hpPolyWt20 (d := d) hr (R := 1) zero_lt_one 0
        have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (-r))) =
            fun x ↦ ENNReal.ofReal (hpPolyWt10 r 1 0 x) := by
          ext x
          simp [hpPolyWt10_def]
        rw [h1, hpw]
        simp
    _ = ENNReal.ofReal ((1 + Real.sqrt (d : ℝ)) ^ r * hpPolyWtMass14 d r) := by
        rw [ENNReal.ofReal_mul (by positivity)]

/-- Partition `ℝ^d` into shifted half-open cubes of side `s > 0` indexed by `ℤ^d`. -/
lemma lintegral_eq_tsum_shifted_grid {d : ℕ} {s : ℝ} (hs : 0 < s)
    (w : EuclideanSpace ℝ (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), F x =
      ∑' q : Fin d → ℤ,
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin d, w i + s * (q i : ℝ) ≤ x i ∧ x i < w i + s * ((q i : ℝ) + 1)},
          F x := by
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {x : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, w i + s * (q i : ℝ) ≤ x i ∧ x i < w i + s * ((q i : ℝ) + 1)}
  have hQ_meas : ∀ q, MeasurableSet (Q q) := fun q ↦ by
    have heq : Q q = ⋂ i : Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
          Set.Ico (w i + s * (q i : ℝ)) (w i + s * ((q i : ℝ) + 1)) := by
      ext x; simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hQ_disj : Pairwise fun q₁ q₂ ↦ Disjoint (Q q₁) (Q q₂) := by
    intro q₁ q₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := hx₁ i; have h2 := hx₂ i
    rcases hi.lt_or_gt with hlt | hgt
    · have hle : (q₁ i : ℝ) + 1 ≤ (q₂ i : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : (q₂ i : ℝ) + 1 ≤ (q₁ i : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hQ_union : (⋃ q : Fin d → ℤ, Q q) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊(x i - w i) / s⌋, fun i ↦ ?_⟩
    have hlo : ((⌊(x i - w i) / s⌋ : ℤ) : ℝ) ≤ (x i - w i) / s := Int.floor_le _
    have hhi : (x i - w i) / s < ((⌊(x i - w i) / s⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hs] at hlo
    rw [div_lt_iff₀ hs] at hhi
    exact ⟨by nlinarith, by nlinarith⟩
  rw [← setLIntegral_univ, ← hQ_union, lintegral_iUnion hQ_meas hQ_disj]

end LatticeSummability

section HardBallFunctional

/-- Normalized $L^2$-squared average of a function `g : ℝ^d → ℂ` on the closed ball
`Metric.closedBall y R`: `ballL2Avg R y g = R^(-d) * ∫⁻ x in closedBall y R, ‖g x‖ₑ ^ 2`. -/
noncomputable def ballL2Avg {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((R ^ d)⁻¹) * ∫⁻ x in Metric.closedBall y R, ‖g x‖ₑ ^ (2 : ℝ)

/-- The ball $L^2$-squared average of the zero function vanishes identically. -/
@[simp]
lemma ballL2Avg_zero {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballL2Avg R y (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  simp [ballL2Avg]

/-- Translation invariance rewrite expressing `ballL2Avg R y g` as an integral over the
origin-centered closed ball `Metric.closedBall 0 R`. -/
lemma ballL2Avg_eq_lintegral_zero {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    ballL2Avg R y g =
      ENNReal.ofReal ((R ^ d)⁻¹) *
        ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖g (u + y)‖ₑ ^ (2 : ℝ) := by
  dsimp only [ballL2Avg]
  congr 1
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ u + y) volume volume :=
    measurePreserving_add_right volume y
  have hpre : (fun u : EuclideanSpace ℝ (Fin d) ↦ u + y) ⁻¹' Metric.closedBall y R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext u
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hpre]
  exact (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight y)
    (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) (Metric.closedBall y R)).symm

/-- Measurability of the shifted ball $L^2$-squared average `y ↦ ballL2Avg R (y + v) g` for a
measurable function `g`. -/
lemma measurable_ballL2Avg {d : ℕ} (R : ℝ) (v : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Measurable g) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ballL2Avg R (y + v) g := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ballL2Avg R (y + v) g) =
      fun y ↦ ENNReal.ofReal ((R ^ d)⁻¹) *
        ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖g (u + (y + v))‖ₑ ^ (2 : ℝ) := by
    ext y; exact ballL2Avg_eq_lintegral_zero R (y + v) g
  rw [heq]
  refine Measurable.const_mul ?_ _
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖g (p.2 + (p.1 + v))‖ₑ ^ (2 : ℝ) :=
    (hg.comp (measurable_snd.add (measurable_fst.add measurable_const))).eNorm.pow_const 2
  exact hm.lintegral_prod_right'

/-- Translation-invariant hard-ball multilinear functional $\widetilde{G}_p(R^{-1})^p$:
supremum over shifts `v : Fin d → ℝ^d` of
`∫⁻ y, (∏ j : Fin d, ∑ a ∈ S j, ballL2Avg R (y + v j) (g a)) ^ (p / (2 * d))`. -/
noncomputable def hardBallMultiPow {d : ℕ} {ι : Type*} (p R : ℝ)
    (S : Fin d → Finset ι) (g : ι → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ⨆ v : Fin d → EuclideanSpace ℝ (Fin d),
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∏ j : Fin d, ∑ a ∈ S j, ballL2Avg R (y + v j) (g a)) ^ (p / (2 * (d : ℝ)))

/-- Any fixed shift tuple `v` yields a hard-ball multilinear integral bounded above by
`hardBallMultiPow p R S g`. -/
lemma lintegral_hardBall_le_hardBallMultiPow {d : ℕ} {ι : Type*} (p R : ℝ)
    (S : Fin d → Finset ι) (g : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∏ j : Fin d, ∑ a ∈ S j, ballL2Avg R (y + v j) (g a)) ^ (p / (2 * (d : ℝ))) ≤
      hardBallMultiPow p R S g :=
  le_iSup (fun v : Fin d → EuclideanSpace ℝ (Fin d) ↦
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∏ j : Fin d, ∑ a ∈ S j, ballL2Avg R (y + v j) (g a)) ^ (p / (2 * (d : ℝ)))) v

/-- **Lattice weight reduction**: any `hpPolyWt10 (N, R)`-averaged multilinear $L^2$ integral is
bounded by an explicit constant (independent of `R`, `S`, `v`, and `g`) times
`hardBallMultiPow p R S g`. This eliminates all weight-decay-exponent loss across ball-inflation
steps. -/
theorem weighted_multi_le_hardBallMultiPow {d : ℕ} (hd : 1 ≤ d) {N p : ℝ}
    (hN : (d : ℝ) < N) (hp : 0 < p) (hNγ : (d : ℝ) < N * (p / (2 * (d : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ {ι : Type*}
      (S : Fin d → Finset ι) (g : ι → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ a, Measurable (g a)) →
      ∀ v : Fin d → EuclideanSpace ℝ (Fin d),
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∏ j : Fin d, ∑ a ∈ S j,
            ENNReal.ofReal ((R ^ d)⁻¹) *
              ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x)) ^
            (p / (2 * (d : ℝ))) ≤
        ENNReal.ofReal C * hardBallMultiPow p R S g := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let γ : ℝ := p / (2 * (d : ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hN0 : 0 < N := lt_trans hd_pos hN
  let M1 : ℝ := (1 + Real.sqrt (d : ℝ)) ^ N * hpPolyWtMass14 d N
  let M2 : ℝ := (1 + Real.sqrt (d : ℝ)) ^ (N * γ) * hpPolyWtMass14 d (N * γ)
  have hM1_pos : 0 < M1 := mul_pos (by positivity) (hpPolyWtMass14_pos hN)
  have hM2_pos : 0 < M2 := mul_pos (by positivity) (hpPolyWtMass14_pos hNγ)
  let C : ℝ := ((2 * Real.sqrt (d : ℝ)) ^ N) ^ ((d : ℝ) * γ) * max (M1 ^ ((d : ℝ) * γ)) (M2 ^ d)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (by positivity) (lt_max_of_lt_left (Real.rpow_pos_of_pos hM1_pos _))
  refine ⟨C, hC_pos, fun {R} hR {ι} S g hg v ↦ ?_⟩
  let s : ℝ := R / Real.sqrt (d : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  -- Single-function lattice bound: cover `ℝ^d` by `s`-cubes, each inside `closedBall (w + s•q) R`.
  have hsingle : ∀ (a : ι) (w : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal ((R ^ d)⁻¹) *
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R w x) ≤
        ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
          ∑' q : Fin d → ℤ,
            ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
              ballL2Avg R (w + s • intVec q) (g a) := fun a w ↦ by
    rw [lintegral_eq_tsum_shifted_grid hs w, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun q ↦ ?_
    let Qq : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, w i + s * (q i : ℝ) ≤ x i ∧ x i < w i + s * ((q i : ℝ) + 1)}
    have hsub : Qq ⊆ Metric.closedBall (w + s • intVec q) R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin d, ‖x i - (w + s • intVec q) i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin d, s ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            have hi := hx i
            have hcoord : x i - (w + s • intVec q) i = x i - (w i + s * (q i : ℝ)) := by
              simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
            rw [hcoord, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = Real.sqrt ((d : ℝ) * s ^ 2) := by simp
        _ = Real.sqrt (d : ℝ) * s := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs.le]
        _ = R := by
            dsimp [s]
            have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            field_simp [hsd]
    have hwt : ∀ x ∈ Qq, hpPolyWt10 N R w x ≤
        (2 * Real.sqrt (d : ℝ)) ^ N * (1 + ‖intVec q‖) ^ (-N) := fun x hx ↦ by
      have hxb : ‖x - (w + s • intVec q)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hx
      have hsq_norm : s * ‖intVec q‖ ≤ ‖x - w‖ + R := by
        have h1 : s • intVec q = (x - w) - (x - (w + s • intVec q)) := by abel
        have h2 : ‖s • intVec q‖ ≤ ‖x - w‖ + ‖x - (w + s • intVec q)‖ :=
          calc ‖s • intVec q‖ = ‖(x - w) - (x - (w + s • intVec q))‖ := by congr 1
            _ ≤ ‖x - w‖ + ‖x - (w + s • intVec q)‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h2
        linarith
      have hdiv : ‖intVec q‖ / Real.sqrt (d : ℝ) ≤ ‖x - w‖ / R + 1 := by
        have h1 : s * ‖intVec q‖ / R ≤ (‖x - w‖ + R) / R :=
          div_le_div_of_nonneg_right hsq_norm hR.le
        have h2 : s * ‖intVec q‖ / R = ‖intVec q‖ / Real.sqrt (d : ℝ) := by
          dsimp [s]; field_simp [hR.ne', (Real.sqrt_pos.mpr hd_pos).ne']
        have h3 : (‖x - w‖ + R) / R = ‖x - w‖ / R + 1 := by
          rw [add_div, div_self hR.ne']
        linarith
      have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hd)
      have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hbase : 1 + ‖intVec q‖ ≤ (2 * Real.sqrt (d : ℝ)) * (1 + ‖x - w‖ / R) := by
        have hmul := mul_le_mul_of_nonneg_left hdiv hsd_pos.le
        rw [mul_div_cancel₀ _ hsd_pos.ne'] at hmul
        nlinarith [div_nonneg (norm_nonneg (x - w)) hR.le]
      rw [hpPolyWt10_def, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        le_mul_inv_iff₀ (by positivity)]
      calc ((1 + ‖x - w‖ / R) ^ N)⁻¹ * (1 + ‖intVec q‖) ^ N
          ≤ ((1 + ‖x - w‖ / R) ^ N)⁻¹ *
              ((2 * Real.sqrt (d : ℝ)) * (1 + ‖x - w‖ / R)) ^ N :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hbase hN0.le) (by positivity)
        _ = ((1 + ‖x - w‖ / R) ^ N)⁻¹ *
              ((2 * Real.sqrt (d : ℝ)) ^ N * (1 + ‖x - w‖ / R) ^ N) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 * Real.sqrt (d : ℝ)) ^ N := by
            have hne : (1 + ‖x - w‖ / R) ^ N ≠ 0 := (Real.rpow_pos_of_pos (by positivity) N).ne'
            field_simp [hne]
    calc ENNReal.ofReal ((R ^ d)⁻¹) *
          ∫⁻ x in Qq, ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R w x)
        ≤ ENNReal.ofReal ((R ^ d)⁻¹) *
            ∫⁻ x in Qq, ‖g a x‖ₑ ^ (2 : ℝ) *
              (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
                ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N))) := by
          refine mul_le_mul_right (setLIntegral_mono_ae' (by
            have heq : Qq = ⋂ i : Fin d,
                (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
                  Set.Ico (w i + s * (q i : ℝ)) (w i + s * ((q i : ℝ) + 1)) := by
              ext x; simp [Qq]
            rw [heq]
            exact MeasurableSet.iInter fun i ↦
              measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable)
            (Filter.Eventually.of_forall fun x hx ↦ ?_)) _
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hwt x hx)) _
      _ = ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
            ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
              (ENNReal.ofReal ((R ^ d)⁻¹) * ∫⁻ x in Qq, ‖g a x‖ₑ ^ (2 : ℝ)) := by
          have hconst : ∫⁻ x in Qq, ‖g a x‖ₑ ^ (2 : ℝ) *
                (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
                  ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N))) =
              (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
                ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N))) *
                  ∫⁻ x in Qq, ‖g a x‖ₑ ^ (2 : ℝ) := by
            have hcomm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g a x‖ₑ ^ (2 : ℝ) *
                  (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
                    ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)))) =
                fun x ↦ (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
                  ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N))) * ‖g a x‖ₑ ^ (2 : ℝ) := by
              ext x; ring
            rw [hcomm]
            exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top)
          rw [hconst]; ring
      _ ≤ ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
            (ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) * ballL2Avg R (w + s • intVec q) (g a)) := by
          rw [mul_assoc]
          refine mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
            (lintegral_mono_set hsub) _) _) _
  -- Pointwise reduction of the `j`-product to a single `tsum` over `Q : Fin d → (Fin d → ℤ)`.
  let W : (Fin d → (Fin d → ℤ)) → ℝ≥0∞ :=
    fun Q ↦ ∏ j : Fin d, ENNReal.ofReal ((1 + ‖intVec (Q j)‖) ^ (-N))
  let P : EuclideanSpace ℝ (Fin d) → (Fin d → (Fin d → ℤ)) → ℝ≥0∞ :=
    fun y Q ↦ ∏ j : Fin d, ∑ a ∈ S j, ballL2Avg R (y + v j + s • intVec (Q j)) (g a)
  have hP_meas : ∀ Q, Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ P y Q ^ γ := fun Q ↦ by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦
      Finset.measurable_sum (S j) fun a _ ↦ ?_).pow_const γ
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ballL2Avg R (y + v j + s • intVec (Q j)) (g a)) =
        fun y ↦ ballL2Avg R (y + (v j + s • intVec (Q j))) (g a) := by
      ext y; rw [add_assoc]
    rw [heq]
    exact measurable_ballL2Avg R (v j + s • intVec (Q j)) (hg a)
  have hP_int : ∀ Q, ∫⁻ y : EuclideanSpace ℝ (Fin d), P y Q ^ γ ≤
      hardBallMultiPow p R S g := fun Q ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ P y Q ^ γ) =
        fun y ↦ (∏ j : Fin d,
          ∑ a ∈ S j, ballL2Avg R (y + (v j + s • intVec (Q j))) (g a)) ^ γ := by
      ext y; simp [P, add_assoc]
    rw [heq]
    exact lintegral_hardBall_le_hardBallMultiPow p R S g (fun j ↦ v j + s • intVec (Q j))
  have hpt_prod : ∀ y : EuclideanSpace ℝ (Fin d),
      (∏ j : Fin d, ∑ a ∈ S j,
          ENNReal.ofReal ((R ^ d)⁻¹) *
            ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x)) ≤
        ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ d) *
          ∑' Q : Fin d → (Fin d → ℤ), W Q * P y Q := fun y ↦ by
    have hfactor : ∀ j : Fin d,
        ∑ a ∈ S j, ENNReal.ofReal ((R ^ d)⁻¹) *
            ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x) ≤
          ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
            ∑' q : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                ∑ a ∈ S j, ballL2Avg R (y + v j + s • intVec q) (g a) := fun j ↦ by
      calc ∑ a ∈ S j, ENNReal.ofReal ((R ^ d)⁻¹) *
            ∫⁻ x, ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x)
          ≤ ∑ a ∈ S j, ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
              ∑' q : Fin d → ℤ,
                ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                  ballL2Avg R (y + v j + s • intVec q) (g a) :=
            Finset.sum_le_sum fun a _ ↦ hsingle a (y + v j)
        _ = ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
              ∑ a ∈ S j, ∑' q : Fin d → ℤ,
                ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                  ballL2Avg R (y + v j + s • intVec q) (g a) := by
            rw [Finset.mul_sum]
        _ = ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
              ∑' q : Fin d → ℤ,
                ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                  ∑ a ∈ S j, ballL2Avg R (y + v j + s • intVec q) (g a) := by
            congr 1
            rw [ennreal_sum_tsum]
            refine tsum_congr fun q ↦ ?_
            rw [Finset.mul_sum]
    calc (∏ j : Fin d, ∑ a ∈ S j, ENNReal.ofReal ((R ^ d)⁻¹) *
            ∫⁻ x, ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x))
        ≤ ∏ j : Fin d, (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ N) *
            ∑' q : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                ∑ a ∈ S j, ballL2Avg R (y + v j + s • intVec q) (g a)) :=
          Finset.prod_le_prod fun j _ ↦ hfactor j
      _ = ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ d) *
            ∏ j : Fin d, ∑' q : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N)) *
                ∑ a ∈ S j, ballL2Avg R (y + v j + s • intVec q) (g a) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ d) *
            ∑' Q : Fin d → (Fin d → ℤ), W Q * P y Q := by
          congr 1
          rw [ennreal_prod_tsum_fin]
          refine tsum_congr fun Q ↦ ?_
          dsimp [W, P]
          rw [Finset.prod_mul_distrib]
  -- Split `γ ≤ 1` (subadditivity) vs `1 ≤ γ` (weighted Jensen).
  have hpref : ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ d) ^ γ =
      ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ ((d : ℝ) * γ)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < ((2 * Real.sqrt (d : ℝ)) ^ N) ^ d),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hmain : ∫⁻ y : EuclideanSpace ℝ (Fin d), (∑' Q : Fin d → (Fin d → ℤ), W Q * P y Q) ^ γ ≤
      ENNReal.ofReal (max (M1 ^ ((d : ℝ) * γ)) (M2 ^ d)) * hardBallMultiPow p R S g := by
    rcases le_total γ 1 with hγ1 | hγ1
    · -- Case `0 < γ ≤ 1`: subadditivity of `x ↦ x ^ γ`.
      have hWγ : ∑' Q : Fin d → (Fin d → ℤ), W Q ^ γ ≤ ENNReal.ofReal (M2 ^ d) := by
        have hW_eq : ∀ Q : Fin d → (Fin d → ℤ),
            W Q ^ γ = ∏ j : Fin d, ENNReal.ofReal ((1 + ‖intVec (Q j)‖) ^ (-(N * γ))) := fun Q ↦ by
          dsimp [W]
          rw [hpEnnreal_finsetProdRpow _ _ hγ.le]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (1 + ‖intVec (Q j)‖) ^ (-N)),
            ← Real.rpow_mul (by positivity), neg_mul]
        simp_rw [hW_eq]
        rw [← ennreal_prod_tsum_fin (fun (_ : Fin d) (q : Fin d → ℤ) ↦
            ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-(N * γ)))),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hM2_pos.le]
        exact pow_le_pow_left (tsum_intVec_one_add_norm_rpow_le hNγ) d
      calc ∫⁻ y, (∑' Q, W Q * P y Q) ^ γ
          ≤ ∫⁻ y, ∑' Q, (W Q * P y Q) ^ γ :=
            lintegral_mono fun y ↦ ennreal_tsum_rpow_le_tsum_rpow hγ hγ1 _
        _ = ∫⁻ y, ∑' Q, W Q ^ γ * P y Q ^ γ := by
            refine lintegral_congr fun y ↦ tsum_congr fun Q ↦
              ENNReal.mul_rpow_of_nonneg _ _ hγ.le
        _ = ∑' Q, ∫⁻ y, W Q ^ γ * P y Q ^ γ :=
            lintegral_tsum fun Q ↦ ((hP_meas Q).const_mul _).aemeasurable
        _ = ∑' Q, W Q ^ γ * ∫⁻ y, P y Q ^ γ := by
            refine tsum_congr fun Q ↦ lintegral_const_mul _ (hP_meas Q)
        _ ≤ ∑' Q, W Q ^ γ * hardBallMultiPow p R S g :=
            tsum_le_tsum fun Q ↦ mul_le_mul_right (hP_int Q) _
        _ = (∑' Q, W Q ^ γ) * hardBallMultiPow p R S g := by rw [ENNReal.tsum_mul_right]
        _ ≤ ENNReal.ofReal (M2 ^ d) * hardBallMultiPow p R S g := mul_le_mul_left hWγ _
        _ ≤ ENNReal.ofReal (max (M1 ^ ((d : ℝ) * γ)) (M2 ^ d)) * hardBallMultiPow p R S g :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
    · -- Case `1 ≤ γ`: weighted Jensen / Hölder on `tsum`.
      have hW1 : ∑' Q : Fin d → (Fin d → ℤ), W Q ≤ ENNReal.ofReal (M1 ^ d) := by
        dsimp [W]
        rw [← ennreal_prod_tsum_fin (fun (_ : Fin d) (q : Fin d → ℤ) ↦
            ENNReal.ofReal ((1 + ‖intVec q‖) ^ (-N))),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hM1_pos.le]
        exact pow_le_pow_left (tsum_intVec_one_add_norm_rpow_le hN) d
      calc ∫⁻ y, (∑' Q, W Q * P y Q) ^ γ
          ≤ ∫⁻ y, (∑' Q, W Q) ^ (γ - 1) * ∑' Q, W Q * P y Q ^ γ :=
            lintegral_mono fun y ↦ ennreal_tsum_mul_rpow_le hγ1 W (P y)
        _ = (∑' Q, W Q) ^ (γ - 1) * ∫⁻ y, ∑' Q, W Q * P y Q ^ γ :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by linarith)
                (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW1))
        _ = (∑' Q, W Q) ^ (γ - 1) * ∑' Q, ∫⁻ y, W Q * P y Q ^ γ := by
            rw [lintegral_tsum fun Q ↦ ((hP_meas Q).const_mul _).aemeasurable]
        _ = (∑' Q, W Q) ^ (γ - 1) * ∑' Q, W Q * ∫⁻ y, P y Q ^ γ := by
            congr 1; refine tsum_congr fun Q ↦ lintegral_const_mul _ (hP_meas Q)
        _ ≤ (∑' Q, W Q) ^ (γ - 1) * ∑' Q, W Q * hardBallMultiPow p R S g :=
            mul_le_mul_right (tsum_le_tsum fun Q ↦ mul_le_mul_right (hP_int Q) _) _
        _ = (∑' Q, W Q) ^ (γ - 1) * ((∑' Q, W Q) * hardBallMultiPow p R S g) := by
            rw [ENNReal.tsum_mul_right]
        _ = (∑' Q, W Q) ^ γ * hardBallMultiPow p R S g := by
            rw [← mul_assoc]
            congr 1
            have h1 : (∑' Q, W Q) ^ (γ - 1) * (∑' Q, W Q) ^ (1 : ℝ) = (∑' Q, W Q) ^ γ := by
              rw [← ENNReal.rpow_add_of_nonneg (γ - 1) 1 (by linarith) zero_le_one,
                sub_add_cancel]
            simpa only [ENNReal.rpow_one] using h1
        _ ≤ ENNReal.ofReal (M1 ^ d) ^ γ * hardBallMultiPow p R S g :=
            mul_le_mul_left (ENNReal.rpow_le_rpow hW1 hγ.le) _
        _ = ENNReal.ofReal (M1 ^ ((d : ℝ) * γ)) * hardBallMultiPow p R S g := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < M1 ^ d), ← Real.rpow_natCast,
              ← Real.rpow_mul hM1_pos.le]
        _ ≤ ENNReal.ofReal (max (M1 ^ ((d : ℝ) * γ)) (M2 ^ d)) * hardBallMultiPow p R S g :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  calc ∫⁻ y, (∏ j : Fin d, ∑ a ∈ S j, ENNReal.ofReal ((R ^ d)⁻¹) *
          ∫⁻ x, ‖g a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N R (y + v j) x)) ^ γ
      ≤ ∫⁻ y, (ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ d) *
          ∑' Q, W Q * P y Q) ^ γ :=
        lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hpt_prod y) hγ.le
    _ = ∫⁻ y, ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ ((d : ℝ) * γ)) *
          (∑' Q, W Q * P y Q) ^ γ := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hγ.le, hpref]
    _ = ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ ((d : ℝ) * γ)) *
          ∫⁻ y, (∑' Q, W Q * P y Q) ^ γ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((2 * Real.sqrt (d : ℝ)) ^ N) ^ ((d : ℝ) * γ)) *
          (ENNReal.ofReal (max (M1 ^ ((d : ℝ) * γ)) (M2 ^ d)) * hardBallMultiPow p R S g) :=
        mul_le_mul_right hmain _
    _ = ENNReal.ofReal C * hardBallMultiPow p R S g := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end HardBallFunctional

end MeasureTheory
