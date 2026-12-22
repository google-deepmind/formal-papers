module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MinorExpansion

/-!
# Fluctuation Averaging High-Moment Bound and Markov Tail

This module establishes the high-order fluctuation averaging moment bound for the generalized
Wigner quadratic fluctuations `wignerQuadFluct (symMatrixOfUpper x) S z i`:

1. **Elementary analytic and combinatorial tools**: Cauchy--Schwarz on indicator events,
   `2p`-fold Hölder via weighted AM-GM, and lone-index tuple counting
   (`≤ (2p)^{2p} N^{p + ℓ/2}`).
2. **Partition-of-unity expansion and independence annihilation**: applies the monomial expansion
   from `MinorExpansion` to bound every surviving `2p`-tuple expectation by
   `C(p, c_m) Φ^{2p + |loneSet tup|}`.
3. **High-moment bound and Markov tail**: proves the `2p`-th moment bound
   `bggFluctMom p c_m C_0 * Φ^{4p}` and the Markov tail
   `bggFluctMom p c_m C_0 * (Φ^2 / t)^{2p}` for `N⁻¹ ∑_i wignerQuadFluct i`.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Elementary analytic helpers: Cauchy--Schwarz, Hölder, and lone-index counting -/

section AnalyticAndCombinatorial

/-- Explicit coarse polynomial envelope controlling the complement of the good event in the
`2p`-th moment bound for fluctuation averaging. -/
noncomputable def fluctMomentBadBound (N p : ℕ) (K : ℝ≥0) (z : ℂ) : ℝ :=
  (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
    (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) *
    (2 * ((N : ℝ) ^ 2 + 1) *
      (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1)

/-- Definitional expansion of `ProbabilityTheory.fluctMomentBadBound`. -/
theorem fluctMomentBadBound_def (N p : ℕ) (K : ℝ≥0) (z : ℂ) :
    fluctMomentBadBound N p K z =
      (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
        (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) *
        (2 * ((N : ℝ) ^ 2 + 1) *
          (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1) := rfl

/-- Dimension-independent constant in the `2p`-th moment bound for fluctuation averaging. -/
noncomputable def bggFluctMom (p : ℕ) (c_m C_0 : ℝ) : ℝ :=
  (2 * (p : ℝ) + 1) * (2 * (p : ℝ)) ^ (2 * p) * (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) *
    (16 * (8 * (p : ℝ) + 1) / c_m ^ 2) ^ (4 * p ^ 2 + 2 * p) * C_0 ^ (2 * p)

/-- Definitional expansion of `ProbabilityTheory.bggFluctMom`. -/
theorem bggFluctMom_def (p : ℕ) (c_m C_0 : ℝ) :
    bggFluctMom p c_m C_0 =
      (2 * (p : ℝ) + 1) * (2 * (p : ℝ)) ^ (2 * p) * (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) *
        (16 * (8 * (p : ℝ) + 1) / c_m ^ 2) ^ (4 * p ^ 2 + 2 * p) * C_0 ^ (2 * p) := rfl

/-- For `p = 0`, `bggFluctMom 0 c_m C_0 = 1`. -/
@[simp] theorem fluctMomentConst_zero (c_m C_0 : ℝ) :
    bggFluctMom 0 c_m C_0 = 1 := by
  simp [bggFluctMom_def]

private lemma integral_indicator_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E)
    {g : α → ℝ} (hg_int : Integrable g μ) (hg2_int : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, E.indicator g x ∂μ ≤ Real.sqrt (μ.real E) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set s : ℝ := μ.real E
  set M : ℝ := ∫ x, g x ^ 2 ∂μ
  have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  have hM_nn : 0 ≤ M := integral_nonneg fun x ↦ sq_nonneg (g x)
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hμ0 : μ E = 0 := (ENNReal.toReal_eq_zero_iff _).mp hs0.symm |>.resolve_right
      (measure_ne_top μ E)
    have hae : E.indicator g =ᵐ[μ] 0 := by
      have h0 : ∀ᵐ x ∂μ, x ∉ E := by
        rw [ae_iff]; simpa [Set.compl_def] using hμ0
      exact h0.mono fun x hx ↦ Set.indicator_of_notMem hx g
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hae2 : (fun x ↦ g x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg2_int).mp hM0.symm
      have hae : E.indicator g =ᵐ[μ] 0 := hae2.mono fun x hx ↦ by
        have hgx : g x = 0 := sq_eq_zero_iff.mp hx
        by_cases h : x ∈ E
        · simp [h, hgx]
        · simp [h]
      rw [integral_congr_ae hae]
      simp only [Pi.zero_apply, integral_zero]
      positivity
    · set t : ℝ := Real.sqrt (M / s)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM_pos hs_pos)
      have ht_sq : t ^ 2 = M / s := Real.sq_sqrt (div_nonneg hM_nn hs_nn)
      have hpt (x : α) : E.indicator g x ≤
          (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) x + (1 / (2 * t)) * g x ^ 2 := by
        by_cases hx : x ∈ E
        · simp only [Set.indicator_of_mem hx, mul_one]
          have hsq : 0 ≤ (g x - t) ^ 2 := sq_nonneg _
          have hmul : 2 * t * g x ≤ t ^ 2 + g x ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
          have h1 : 2 * t * g x / (2 * t) = g x := by field_simp [ht_pos.ne']
          have h2 : (t ^ 2 + g x ^ 2) / (2 * t) = t / 2 + 1 / (2 * t) * g x ^ 2 := by
            field_simp [ht_pos.ne']
          linarith
        · simp only [Set.indicator_of_notMem hx, mul_zero, zero_add]
          positivity
      have hint1 : Integrable (E.indicator g) μ := hg_int.indicator hE
      have hint_ind : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const 1).indicator hE
      have hint_rhs : Integrable
          (fun x ↦ (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) x + (1 / (2 * t)) * g x ^ 2) μ :=
        (hint_ind.const_mul _).add (hg2_int.const_mul _)
      have hint_one : ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = s := by
        rw [integral_indicator_const _ hE, smul_eq_mul, mul_one]
      calc ∫ x, E.indicator g x ∂μ
          ≤ ∫ x, ((t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) x +
              (1 / (2 * t)) * g x ^ 2) ∂μ :=
            integral_mono hint1 hint_rhs hpt
        _ = (t / 2) * s + (1 / (2 * t)) * M := by
            rw [integral_add (hint_ind.const_mul _) (hg2_int.const_mul _),
              integral_const_mul, integral_const_mul, hint_one]
        _ = Real.sqrt s * Real.sqrt M := by
            have hts : t * s = Real.sqrt s * Real.sqrt M := by
              rw [show t = Real.sqrt M / Real.sqrt s from Real.sqrt_div hM_nn s]
              have hs_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_nn
              have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
              field_simp [hs_ne]
              linarith
            have hMt : M / t = Real.sqrt s * Real.sqrt M := by
              rw [show t = Real.sqrt M / Real.sqrt s from Real.sqrt_div hM_nn s]
              have hM_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_nn
              have hM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
              have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
              field_simp [hM_ne, hs_ne]
              linarith
            have : (t / 2) * s + (1 / (2 * t)) * M = (t * s + M / t) / 2 := by
              field_simp [ht_pos.ne']
            linarith

private lemma integral_prod_le_prod_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} (hm : 1 ≤ m)
    (g : Fin m → α → ℝ) (A : Fin m → ℝ)
    (hg_nn : ∀ r x, 0 ≤ g r x) (hA_pos : ∀ r, 0 < A r)
    (hg_int : ∀ r, Integrable (fun x ↦ g r x ^ m) μ)
    (hprod_int : Integrable (fun x ↦ ∏ r : Fin m, g r x) μ)
    (hbound : ∀ r, ∫ x, g r x ^ m ∂μ ≤ A r ^ m) :
    ∫ x, ∏ r : Fin m, g r x ∂μ ≤ ∏ r : Fin m, A r := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprodA_pos : 0 < ∏ r : Fin m, A r := Finset.prod_pos fun r _ ↦ hA_pos r
  have hpt (x : α) : ∏ r : Fin m, g r x ≤
      (∏ r : Fin m, A r) * ((m : ℝ)⁻¹ * ∑ r : Fin m, g r x ^ m / A r ^ m) := by
    have hw_nn : ∀ r ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hm_pos.le
    have hw_sum : ∑ _r ∈ (Finset.univ : Finset (Fin m)), (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hm_pos.ne']
    have hz_nn : ∀ r ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (g r x / A r) ^ m :=
      fun r _ ↦ pow_nonneg (div_nonneg (hg_nn r x) (hA_pos r).le) m
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun r : Fin m ↦ (g r x / A r) ^ m) hw_nn hw_sum hz_nn
    have hlhs : ∏ r : Fin m, ((g r x / A r) ^ m) ^ ((m : ℝ)⁻¹) =
        (∏ r : Fin m, g r x) / (∏ r : Fin m, A r) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hg_nn r x) (hA_pos r).le),
        mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    have hrhs : ∑ r : Fin m, (m : ℝ)⁻¹ * (g r x / A r) ^ m =
        (m : ℝ)⁻¹ * ∑ r : Fin m, g r x ^ m / A r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [div_pow]
    rw [hlhs, hrhs] at hamgm
    exact (div_le_iff₀ hprodA_pos).mp hamgm |>.trans_eq (mul_comm _ _)
  have hint_r (r : Fin m) : Integrable (fun x ↦ g r x ^ m / A r ^ m) μ :=
    (hg_int r).div_const _
  have hint_rhs : Integrable
      (fun x ↦ (∏ r : Fin m, A r) * ((m : ℝ)⁻¹ * ∑ r : Fin m, g r x ^ m / A r ^ m)) μ :=
    ((integrable_finsetSum Finset.univ fun r _ ↦ hint_r r).const_mul _).const_mul _
  calc ∫ x, ∏ r : Fin m, g r x ∂μ
      ≤ ∫ x, (∏ r : Fin m, A r) *
          ((m : ℝ)⁻¹ * ∑ r : Fin m, g r x ^ m / A r ^ m) ∂μ :=
        integral_mono hprod_int hint_rhs hpt
    _ = (∏ r : Fin m, A r) *
          ((m : ℝ)⁻¹ * ∑ r : Fin m, (∫ x, g r x ^ m ∂μ) / A r ^ m) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
        congr 2
        exact Finset.sum_congr rfl fun r _ ↦ integral_div _ _
    _ ≤ (∏ r : Fin m, A r) * ((m : ℝ)⁻¹ * ∑ _r : Fin m, (1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le))
          hprodA_pos.le
        refine Finset.sum_le_sum fun r _ ↦ (div_le_one (pow_pos (hA_pos r) m)).mpr (hbound r)
    _ = ∏ r : Fin m, A r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hm_pos.ne', mul_one]

private def loneSet {N m : ℕ} (tup : Fin m → Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun a ↦ (Finset.univ.filter fun r : Fin m ↦ tup r = a).card = 1

private lemma mem_loneSet_iff_existsUnique {N m : ℕ} (tup : Fin m → Fin N) (a : Fin N) :
    a ∈ loneSet tup ↔ ∃! r : Fin m, tup r = a := by
  simp only [loneSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, fun r' hr' ↦ ?_⟩
    · have : r ∈ Finset.univ.filter fun u : Fin m ↦ tup u = a := by simp [hr]
      simpa using this
    · have : r' ∈ ({r} : Finset (Fin m)) := by rw [← hr]; simpa using hr'
      exact Finset.mem_singleton.mp this
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hr⟩

private lemma card_image_le_of_loneSet {N m : ℕ} (tup : Fin m → Fin N) :
    (Finset.univ.image tup).card ≤ (loneSet tup).card + (m - (loneSet tup).card) / 2 := by
  let S := Finset.univ.image tup
  let L := loneSet tup
  have hL_sub : L ⊆ S := by
    intro a ha
    obtain ⟨r, hr, _⟩ := (mem_loneSet_iff_existsUnique tup a).mp ha
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
  have hsum_fib : ∑ a ∈ S, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin m))) (t := S) (f := tup)
      (fun r _ ↦ Finset.mem_image_of_mem tup (Finset.mem_univ r))
    simpa using h1.symm
  have hsplit : ∑ a ∈ S, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card =
      (∑ a ∈ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card) +
      (∑ a ∈ S \ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL_sub]
  have hL_sum : ∑ a ∈ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card = L.card := by
    have h1 : ∀ a ∈ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card = 1 :=
      fun a ha ↦ (Finset.mem_filter.mp ha).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hSL_ge : 2 * (S \ L).card ≤
      ∑ a ∈ S \ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card := by
    calc 2 * (S \ L).card
        = ∑ _a ∈ S \ L, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S \ L, (Finset.univ.filter fun r : Fin m ↦ tup r = a).card := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
          have haL : a ∉ L := (Finset.mem_sdiff.mp ha).2
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp haS
          have hpos : 0 < (Finset.univ.filter fun u : Fin m ↦ tup u = a).card :=
            Finset.card_pos.mpr ⟨r, by simp [hr]⟩
          have hne1 : (Finset.univ.filter fun u : Fin m ↦ tup u = a).card ≠ 1 := by
            intro h1; exact haL (by simp [L, loneSet, h1])
          omega
  have hcard_S : S.card = L.card + (S \ L).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hL_sub]
  have h2 : L.card + 2 * (S \ L).card ≤ m := by omega
  dsimp only [S, L] at hcard_S h2
  omega

private lemma card_filter_loneSet_eq_le {N p : ℕ} (hN : 1 ≤ N)
    {ℓ : ℕ} (hℓ : ℓ ≤ 2 * p) :
    ((Finset.univ : Finset (Fin (2 * p) → Fin N)).filter
      fun tup ↦ (loneSet tup).card = ℓ).card ≤ (2 * p) ^ (2 * p) * N ^ (p + ℓ / 2) := by
  let k : ℕ := p + ℓ / 2
  have hk_eq : ℓ + (2 * p - ℓ) / 2 = k := by omega
  have hk_le : k ≤ 2 * p := by omega
  let T : Finset (Fin (2 * p) → Fin N) :=
    Finset.univ.filter fun tup ↦ (loneSet tup).card = ℓ
  let φ : (Fin k → Fin N) × (Fin (2 * p) → Fin k) → (Fin (2 * p) → Fin N) :=
    fun q r ↦ q.1 (q.2 r)
  have hsurj : T ⊆ Finset.univ.image φ := by
    intro tup htup
    have hℓ_eq : (loneSet tup).card = ℓ := (Finset.mem_filter.mp htup).2
    let s : Finset (Fin N) := Finset.univ.image tup
    have hs_le : s.card ≤ k := by
      have h1 := card_image_le_of_loneSet tup
      rw [hℓ_eq] at h1
      dsimp only [s]
      omega
    let e : {a : Fin N // a ∈ s} ≃ Fin s.card := (Fintype.equivFin _).trans
      (finCongr (Fintype.card_coe s))
    let vals : Fin k → Fin N := fun j ↦
      if h : j.val < s.card then (e.symm ⟨j.val, h⟩).val else ⟨0, hN⟩
    let idx : Fin (2 * p) → Fin k := fun r ↦
      ⟨(e ⟨tup r, Finset.mem_image_of_mem tup (Finset.mem_univ r)⟩).val, by
        have := (e ⟨tup r, Finset.mem_image_of_mem tup (Finset.mem_univ r)⟩).isLt
        omega⟩
    refine Finset.mem_image.mpr ⟨(vals, idx), Finset.mem_univ _, ?_⟩
    ext r
    dsimp only [φ, vals, idx]
    have hlt : (e ⟨tup r, Finset.mem_image_of_mem tup (Finset.mem_univ r)⟩).val < s.card :=
      (e ⟨tup r, Finset.mem_image_of_mem tup (Finset.mem_univ r)⟩).isLt
    simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  calc T.card
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset ((Fin k → Fin N) × (Fin (2 * p) → Fin k))).card :=
        Finset.card_image_le
    _ = N ^ k * k ^ (2 * p) := by simp [Fintype.card_prod, Fintype.card_pi]
    _ ≤ (2 * p) ^ (2 * p) * N ^ k := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_le _)

end AnalyticAndCombinatorial

/-! ### 3. Main Fluctuation Averaging moment bound and Markov tail -/

section FluctuationAveragingMain

private lemma integral_norm_piece_pow_le {N p : ℕ} (hp : 1 ≤ p)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) {Φ c_m : ℝ}
    (hΦ_pos : 0 < Φ) (hcm_pos : 0 < c_m) (hcm_le : c_m ≤ 2)
    (hsmall : 8 * ((2 * p : ℝ) + 1) * Φ ≤ c_m)
    {Ωgood : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_meas : MeasurableSet Ωgood)
    (hgood_off : ∀ x ∈ Ωgood, ∀ a b : Fin N, a ≠ b →
      ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ)
    (hgood_diag : ∀ x ∈ Ωgood, ∀ a : Fin N,
      c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖)
    (hgood_fluct : ∀ x ∈ Ωgood, ∀ a : Fin N,
      ‖wignerQuadFluct (symMatrixOfUpper x) S z a‖ ≤ Φ)
    (hbad : Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p) ≤
      Φ ^ (2 * p * (2 * p + 1)))
    (i : Fin N) (A B : Finset (Fin N)) (hi : i ∉ A) (hA_card : A.card ≤ 2 * p) :
    ∫ x, ‖condExpRows ν B (fluctProjSet ν A
        (fun w ↦ wignerQuadFluct (symMatrixOfUpper w) S z i)) x‖ ^ (2 * p)
          ∂(Measure.pi ν) ≤
      (2 * ((16 * (8 * (p : ℝ) + 1) / c_m ^ 2) * Φ) ^ (A.card + 1)) ^ (2 * p) := by
  let D_p : ℝ := 16 * (8 * (p : ℝ) + 1) / c_m ^ 2
  have hDp_ge1 : 1 ≤ D_p := by
    have hcm_sq : c_m ^ 2 ≤ 4 := by nlinarith
    have hnum : 4 ≤ 16 * (8 * (p : ℝ) + 1) := by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      linarith
    exact (one_le_div (sq_pos_of_pos hcm_pos)).mpr (hcm_sq.trans hnum)
  have h2Φ_le1 : 2 * Φ ≤ 1 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
    nlinarith
  have hΦ_le1 : Φ ≤ 1 := by linarith
  have h2div_ge1 : 1 ≤ 2 / c_m := (one_le_div hcm_pos).mpr hcm_le
  have h2p_ge1 : 1 ≤ 2 * p := by omega
  have h4p_ge1 : 1 ≤ 4 * p := by omega
  let w_i : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun w ↦ wignerQuadFluct (symMatrixOfUpper w) S z i
  let inv_i : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹
  have hw_eq : w_i = fluctProjSet ν {i} inv_i :=
    funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S hvar hz i x
  have hpg_inv : BggPolyGrowth inv_i := hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty i)
  have hpg_w : BggPolyGrowth w_i := by rw [hw_eq]; exact hpg_inv.fluctProjSet ν hν {i}
  have hstep_B :
      ∫ x, ‖condExpRows ν B (fluctProjSet ν A w_i) x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
      ∫ x, ‖fluctProjSet ν A w_i x‖ ^ (2 * p) ∂(Measure.pi ν) :=
    integral_norm_condExpRows_pow_le ν hν B (hpg_w.fluctProjSet ν hν A) h2p_ge1
  set C_z : ℝ := max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)
  have hCz_ge1 : 1 ≤ C_z := by
    have hnn : 0 ≤ (N : ℝ) * z.im⁻¹ := by positivity
    exact le_trans (by linarith [norm_nonneg z]) (le_max_right _ _)
  let r_big : ℕ := 4 * p * (4 * p + 1)
  have hr_big_pos : 1 ≤ r_big := by
    have : 1 ≤ 4 * p + 1 := by omega
    exact Nat.mul_pos h4p_ge1 this
  have hint_Qbig :
      ∫ x, (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ r_big
          ∂(Measure.pi ν) ≤
        ((2 * ((N : ℝ) ^ 2 + 1) *
          (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1)) ^
            (4 * p) := by
    have h1 := integral_one_add_sum_sq_pow_le ν hν r_big hr_big_pos
    have h2 : (2 : ℝ) * (r_big : ℝ) = 8 * (p : ℝ) * (4 * (p : ℝ) + 1) := by
      dsimp only [r_big]; push_cast; ring
    rw [h2] at h1
    refine h1.trans ?_
    have hbase : 0 ≤ ((N : ℝ) ^ 2 + 1) *
        (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1)) := by positivity
    have h2le : (2 : ℝ) ≤ 2 ^ r_big := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ r_big := pow_le_pow_right₀ (by norm_num) hr_big_pos
      simpa using this
    calc 2 * ((N : ℝ) ^ 2 + 1) ^ r_big *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1)) ^ r_big
        = 2 * (((N : ℝ) ^ 2 + 1) *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ r_big := by
            rw [mul_assoc, ← mul_pow]
      _ ≤ 2 ^ r_big * (((N : ℝ) ^ 2 + 1) *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ r_big :=
            mul_le_mul_of_nonneg_right h2le (pow_nonneg hbase _)
      _ = (2 * ((N : ℝ) ^ 2 + 1) *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ r_big := by
            rw [← mul_pow]; congr 1; ring
      _ = ((2 * ((N : ℝ) ^ 2 + 1) *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1)) ^
              (4 * p) := by
            rw [← pow_mul, mul_comm (4 * p + 1) (4 * p)]
  have hbad_le_good :
      Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p) ≤
        ((D_p * Φ) ^ (A.card + 1)) ^ (2 * p) := by
    refine hbad.trans ?_
    have hpow1 : Φ ^ (2 * p * (2 * p + 1)) = (Φ ^ (2 * p + 1)) ^ (2 * p) := by
      rw [← pow_mul, mul_comm]
    rw [hpow1]
    refine pow_le_pow_left₀ (by positivity) ?_ (2 * p)
    calc Φ ^ (2 * p + 1)
        ≤ Φ ^ (A.card + 1) := pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 (by omega)
      _ ≤ D_p ^ (A.card + 1) * Φ ^ (A.card + 1) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hDp_ge1)
      _ = (D_p * Φ) ^ (A.card + 1) := (mul_pow D_p Φ _).symm
  have hcombine (u : ℝ) (hu_nn : 0 ≤ u)
      (hsplit_bound : ∫ x, ‖fluctProjSet ν A w_i x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        u ^ (2 * p) +
          Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p))
      (hu_le : u ≤ (D_p * Φ) ^ (A.card + 1)) :
      ∫ x, ‖condExpRows ν B (fluctProjSet ν A w_i) x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        (2 * (D_p * Φ) ^ (A.card + 1)) ^ (2 * p) := by
    refine hstep_B.trans (hsplit_bound.trans ?_)
    have h1 : u ^ (2 * p) ≤ ((D_p * Φ) ^ (A.card + 1)) ^ (2 * p) :=
      pow_le_pow_left₀ hu_nn hu_le (2 * p)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2p_ge1
      simpa using this
    calc u ^ (2 * p) +
            Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p)
        ≤ 2 * ((D_p * Φ) ^ (A.card + 1)) ^ (2 * p) := by linarith
      _ ≤ (2 : ℝ) ^ (2 * p) * ((D_p * Φ) ^ (A.card + 1)) ^ (2 * p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * (D_p * Φ) ^ (A.card + 1)) ^ (2 * p) := (mul_pow _ _ _).symm
  have hsplit_int (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
      (hf : BggPolyGrowth f)
      (M_good : ℝ) (hMg_nn : 0 ≤ M_good) (hgood_f : ∀ x ∈ Ωgood, ‖f x‖ ≤ M_good) :
      ∫ x, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        M_good ^ (2 * p) +
          Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) *
            Real.sqrt (∫ x, ‖f x‖ ^ (4 * p) ∂(Measure.pi ν)) := by
    have hint2p := hf.integrable_norm_pow_pi ν hν (2 * p)
    have hint4p := hf.integrable_norm_pow_pi ν hν (4 * p)
    have hadd : (fun x ↦ ‖f x‖ ^ (2 * p)) =
        fun x ↦ Ωgood.indicator (fun x ↦ ‖f x‖ ^ (2 * p)) x +
          Ωgoodᶜ.indicator (fun x ↦ ‖f x‖ ^ (2 * p)) x := by
      ext x; by_cases hx : x ∈ Ωgood <;> simp [hx]
    rw [hadd, integral_add (hint2p.indicator hΩ_meas) (hint2p.indicator hΩ_meas.compl)]
    refine add_le_add ?_ ?_
    · calc ∫ x, Ωgood.indicator (fun x ↦ ‖f x‖ ^ (2 * p)) x ∂(Measure.pi ν)
          ≤ ∫ _x, M_good ^ (2 * p) ∂(Measure.pi ν) := by
            refine integral_mono (hint2p.indicator hΩ_meas) (integrable_const _) fun x ↦ ?_
            by_cases hx : x ∈ Ωgood
            · simp only [Set.indicator_of_mem hx]
              exact pow_le_pow_left₀ (norm_nonneg _) (hgood_f x hx) (2 * p)
            · simp only [Set.indicator_of_notMem hx]; positivity
        _ = M_good ^ (2 * p) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    · have hsq_eq : (fun x ↦ (‖f x‖ ^ (2 * p)) ^ 2) = fun x ↦ ‖f x‖ ^ (4 * p) := by
        ext x; rw [← pow_mul]; ring_nf
      have hcs := integral_indicator_le_sqrt_mul_sqrt hΩ_meas.compl hint2p
        (by simpa only [hsq_eq] using hint4p)
      simpa only [hsq_eq] using hcs
  have hint_Q : Integrable
      (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ r_big)
      (Measure.pi ν) := by
    have hpg1 : BggPolyGrowth
        (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
          ((1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 : ℝ) : ℂ)) :=
      ⟨by fun_prop, 1, 2, zero_le_one, fun x ↦ by
        have hnn : 0 ≤ 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 := by
          linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ sq_nonneg |x e|]
        rw [Complex.norm_real, Real.norm_of_nonneg hnn, one_mul]⟩
    have hconv : (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        ‖((1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          |x e| ^ 2 : ℝ) : ℂ)‖ ^ r_big) =
        fun x ↦ (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ r_big := by
      ext x
      have hnn : 0 ≤ 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 := by
        linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ sq_nonneg |x e|]
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    simpa only [hconv] using hpg1.integrable_norm_pow_pi ν hν r_big
  by_cases hA_empty : A = ∅
  · subst hA_empty
    refine hcombine Φ hΦ_pos.le ?_ (by
      simp only [Finset.card_empty, zero_add, pow_one]
      exact le_mul_of_one_le_left hΦ_pos.le hDp_ge1)
    have hfe : fluctProjSet ν ∅ w_i = w_i := funext fun x ↦ fluctProjSet_empty ν w_i x
    rw [hfe]
    refine (hsplit_int w_i hpg_w Φ hΦ_pos.le fun x hx ↦ hgood_fluct x hx i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))
    have h4p_bound : ∫ x, ‖w_i x‖ ^ (4 * p) ∂(Measure.pi ν) ≤
        ((fluctMomentBadBound N p K z) ^ (2 * p)) ^ 2 := by
      rw [← pow_mul, show 2 * p * 2 = 4 * p by ring, hw_eq]
      have hfl := integral_norm_fluctProjSet_pow_le ν hν {i} hpg_inv h4p_ge1
      simp only [Finset.card_singleton, pow_one] at hfl
      refine hfl.trans ?_
      have hpt (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
          (2 : ℝ) ^ (4 * p) * ‖inv_i x‖ ^ (4 * p) ≤
            (2 * C_z) ^ (4 * p) *
              (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ r_big := by
        have hQx1 : 1 ≤ 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 := by
          linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ sq_nonneg |x e|]
        have hinv_b : ‖inv_i x‖ ≤ C_z *
            (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) :=
          (norm_inv_minorRes_symMatrixOfUpper_le x hz ∅ (Finset.notMem_empty i)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        calc (2 : ℝ) ^ (4 * p) * ‖inv_i x‖ ^ (4 * p)
            ≤ (2 : ℝ) ^ (4 * p) * (C_z * (1 + ∑ e, |x e| ^ 2)) ^ (4 * p) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv_b _)
                (by positivity)
          _ = (2 * C_z) ^ (4 * p) * (1 + ∑ e, |x e| ^ 2) ^ (4 * p) := by
              rw [mul_pow, mul_pow, mul_assoc]
          _ ≤ (2 * C_z) ^ (4 * p) * (1 + ∑ e, |x e| ^ 2) ^ r_big :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hQx1 (by dsimp only [r_big]; nlinarith))
                (by positivity)
      calc (2 : ℝ) ^ (4 * p) * ∫ x, ‖inv_i x‖ ^ (4 * p) ∂(Measure.pi ν)
          = ∫ x, (2 : ℝ) ^ (4 * p) * ‖inv_i x‖ ^ (4 * p) ∂(Measure.pi ν) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x, (2 * C_z) ^ (4 * p) *
              (1 + ∑ e, |x e| ^ 2) ^ r_big ∂(Measure.pi ν) :=
            integral_mono ((hpg_inv.integrable_norm_pow_pi ν hν (4 * p)).const_mul _)
              (hint_Q.const_mul _) hpt
        _ = (2 * C_z) ^ (4 * p) * ∫ x, (1 + ∑ e, |x e| ^ 2) ^ r_big ∂(Measure.pi ν) :=
            integral_const_mul _ _
        _ ≤ (2 * C_z) ^ (4 * p) *
              ((2 * ((N : ℝ) ^ 2 + 1) *
                (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^
                  (4 * p + 1)) ^ (4 * p) :=
            mul_le_mul_of_nonneg_left hint_Qbig (by positivity)
        _ ≤ (fluctMomentBadBound N p K z) ^ (4 * p) := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ (4 * p)
            rw [fluctMomentBadBound_def]
            have h2le : (2 : ℝ) ≤ (16 * (p : ℝ) + 4) ^ (2 * p + 1) := by
              have h1 : (2 : ℝ) ≤ 16 * (p : ℝ) + 4 := by
                have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
              exact h1.trans (le_self_pow₀ (by linarith) (by omega))
            have hCzle : C_z ≤ C_z ^ (8 * p + 1) := le_self_pow₀ hCz_ge1 (by omega)
            have h12 : 2 * C_z ≤ (16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1) :=
              mul_le_mul h2le hCzle (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
    exact (Real.sqrt_le_sqrt h4p_bound).trans_eq
      (Real.sqrt_sq (pow_nonneg (by rw [fluctMomentBadBound_def]; positivity) _))
  · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_empty
    obtain ⟨S_L, hpg_SL, hL_eq, hgood_rep, hcoarse_rep⟩ :=
      exists_fluctProjSet_invDiag_rep (M := 2 * p) ν hν hz i A hi hAne hA_card
    have hfluct_eq : fluctProjSet ν A w_i = fluctProjSet ν (insert i A) S_L := by
      ext x
      have h1 : fluctProjSet ν A w_i x = fluctProjSet ν (A ∪ {i}) inv_i x := by
        rw [hw_eq, ← fluctProjSet_union ν hν (Finset.disjoint_singleton_right.mpr hi) hpg_inv x]
      have hcomm : A ∪ {i} = {i} ∪ A := Finset.union_comm A {i}
      have hins : {i} ∪ A = insert i A := by ext u; simp
      rw [h1, hcomm, fluctProjSet_union ν hν (Finset.disjoint_singleton_left.mpr hi) hpg_inv x,
        show fluctProjSet ν A inv_i = fluctProjSet ν A S_L from funext hL_eq,
        ← fluctProjSet_union ν hν (Finset.disjoint_singleton_left.mpr hi) hpg_SL x, hins]
    have hcard_ins : (insert i A).card = A.card + 1 := Finset.card_insert_of_notMem hi
    let M_good : ℝ := (4 * (A.card : ℝ) + 1) ^ A.card * (2 * Φ) ^ (A.card + 1) *
      (2 / c_m) ^ (2 * A.card + 1)
    have hMg_nn : 0 ≤ M_good := by positivity
    have hgood_SL : ∀ x ∈ Ωgood, ‖S_L x‖ ≤ M_good := fun x hx ↦
      hgood_rep hΦ_pos.le hcm_pos hcm_le (by exact_mod_cast hsmall)
        (hgood_off x hx) (hgood_diag x hx)
    have hscale_good : (2 : ℝ) ^ (A.card + 1) * M_good ≤ (D_p * Φ) ^ (A.card + 1) := by
      dsimp only [M_good, D_p]
      have h4k_le : (4 * (A.card : ℝ) + 1) ^ A.card ≤ (8 * (p : ℝ) + 1) ^ (A.card + 1) := by
        have h1 : 4 * (A.card : ℝ) + 1 ≤ 8 * (p : ℝ) + 1 := by
          have : (A.card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hA_card
          linarith
        have h2 : (4 * (A.card : ℝ) + 1) ^ A.card ≤ (8 * (p : ℝ) + 1) ^ A.card :=
          pow_le_pow_left₀ (by positivity) h1 A.card
        exact h2.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p])
          (Nat.le_succ _))
      have hinv_le : (2 / c_m) ^ (2 * A.card + 1) ≤ (4 / c_m ^ 2) ^ (A.card + 1) := by
        have hsq : (4 / c_m ^ 2) ^ (A.card + 1) = (2 / c_m) ^ (2 * (A.card + 1)) := by
          rw [pow_mul]; congr 1; ring
        rw [hsq]
        exact pow_le_pow_right₀ h2div_ge1 (by omega)
      calc (2 : ℝ) ^ (A.card + 1) * ((4 * (A.card : ℝ) + 1) ^ A.card * (2 * Φ) ^ (A.card + 1) *
              (2 / c_m) ^ (2 * A.card + 1))
          = (4 * Φ) ^ (A.card + 1) * (4 * (A.card : ℝ) + 1) ^ A.card *
              (2 / c_m) ^ (2 * A.card + 1) := by
              rw [mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
        _ ≤ (4 * Φ) ^ (A.card + 1) * (8 * (p : ℝ) + 1) ^ (A.card + 1) *
              (4 / c_m ^ 2) ^ (A.card + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by positivity)) hinv_le
                (by positivity) (by positivity)
        _ = (16 * (8 * (p : ℝ) + 1) / c_m ^ 2 * Φ) ^ (A.card + 1) := by
              rw [← mul_pow, ← mul_pow]; congr 1; ring
    refine hcombine ((2 : ℝ) ^ (A.card + 1) * M_good) (by positivity) ?_ hscale_good
    rw [hfluct_eq]
    have hfl := integral_norm_fluctProjSet_pow_le ν hν (insert i A) hpg_SL h2p_ge1
    rw [hcard_ins] at hfl
    refine hfl.trans ?_
    have hsp := hsplit_int S_L hpg_SL M_good hMg_nn hgood_SL
    have hmul := mul_le_mul_of_nonneg_left hsp
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (A.card + 1)) (2 * p))
    rw [mul_add, ← mul_pow] at hmul
    refine hmul.trans (add_le_add le_rfl ?_)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h4p_bound : ((2 : ℝ) ^ (A.card + 1)) ^ (4 * p) *
        ∫ x, ‖S_L x‖ ^ (4 * p) ∂(Measure.pi ν) ≤
        ((fluctMomentBadBound N p K z) ^ (2 * p)) ^ 2 := by
      conv_rhs => rw [← pow_mul, show 2 * p * 2 = 4 * p by ring]
      have hSL_coarse (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
          (2 : ℝ) ^ (A.card + 1) * ‖S_L x‖ ≤
            (16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1) *
              (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ (4 * p + 1) := by
        set Qx : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2
        have hQx1 : 1 ≤ Qx := by
          dsimp only [Qx]
          linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ sq_nonneg |x e|]
        have hcoeff : (2 : ℝ) ^ (A.card + 1) * (4 * (A.card : ℝ) + 1) ^ A.card ≤
            (16 * (p : ℝ) + 4) ^ (2 * p + 1) := by
          have h1 : (2 : ℝ) ^ (A.card + 1) ≤ (2 : ℝ) ^ (2 * p + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : (4 * (A.card : ℝ) + 1) ^ A.card ≤ (8 * (p : ℝ) + 2) ^ (2 * p + 1) := by
            have ha : 4 * (A.card : ℝ) + 1 ≤ 8 * (p : ℝ) + 2 := by
              have : (A.card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hA_card
              linarith
            exact (pow_le_pow_left₀ (by positivity) ha A.card).trans
              (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by omega))
          calc (2 : ℝ) ^ (A.card + 1) * (4 * (A.card : ℝ) + 1) ^ A.card
              ≤ (2 : ℝ) ^ (2 * p + 1) * (8 * (p : ℝ) + 2) ^ (2 * p + 1) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (16 * (p : ℝ) + 4) ^ (2 * p + 1) := by rw [← mul_pow]; congr 1; ring
        have hCpow : C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1) ≤
            C_z ^ (8 * p + 1) * Qx ^ (4 * p + 1) :=
          mul_le_mul (pow_le_pow_right₀ hCz_ge1 (by omega))
            (pow_le_pow_right₀ hQx1 (by omega)) (by positivity) (by positivity)
        calc (2 : ℝ) ^ (A.card + 1) * ‖S_L x‖
            ≤ (2 : ℝ) ^ (A.card + 1) *
                ((4 * (A.card : ℝ) + 1) ^ A.card * C_z ^ (4 * A.card + 1) *
                  Qx ^ (2 * A.card + 1)) :=
              mul_le_mul_of_nonneg_left (hcoarse_rep x) (by positivity)
          _ = ((2 : ℝ) ^ (A.card + 1) * (4 * (A.card : ℝ) + 1) ^ A.card) *
                (C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1)) := by ring
          _ ≤ (16 * (p : ℝ) + 4) ^ (2 * p + 1) * (C_z ^ (8 * p + 1) * Qx ^ (4 * p + 1)) :=
              mul_le_mul hcoeff hCpow (by positivity) (by positivity)
          _ = (16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1) * Qx ^ (4 * p + 1) := by
              ring
      calc ((2 : ℝ) ^ (A.card + 1)) ^ (4 * p) * ∫ x, ‖S_L x‖ ^ (4 * p) ∂(Measure.pi ν)
          = ∫ x, ((2 : ℝ) ^ (A.card + 1) * ‖S_L x‖) ^ (4 * p) ∂(Measure.pi ν) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun x ↦ (mul_pow _ _ _).symm)
        _ ≤ ∫ x, ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1)) ^ (4 * p) *
              (1 + ∑ e, |x e| ^ 2) ^ r_big ∂(Measure.pi ν) := by
            refine integral_mono
              ((hpg_SL.integrable_norm_pow_pi ν hν (4 * p)).const_mul _ |>.congr
                (.of_forall fun x ↦ (mul_pow _ _ _).symm))
              (hint_Q.const_mul _) fun x ↦ ?_
            have h1 := pow_le_pow_left₀ (by positivity) (hSL_coarse x) (4 * p)
            refine h1.trans_eq ?_
            rw [mul_pow, ← pow_mul, mul_comm (4 * p + 1) (4 * p)]
        _ = ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1)) ^ (4 * p) *
              ∫ x, (1 + ∑ e, |x e| ^ 2) ^ r_big ∂(Measure.pi ν) := integral_const_mul _ _
        _ ≤ ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * C_z ^ (8 * p + 1)) ^ (4 * p) *
              ((2 * ((N : ℝ) ^ 2 + 1) *
                (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^
                  (4 * p + 1)) ^
                  (4 * p) := mul_le_mul_of_nonneg_left hint_Qbig (by positivity)
        _ = (fluctMomentBadBound N p K z) ^ (4 * p) := by
            rw [← mul_pow, fluctMomentBadBound_def]
    have hsqrt_le : Real.sqrt (((2 : ℝ) ^ (A.card + 1)) ^ (4 * p) *
        ∫ x, ‖S_L x‖ ^ (4 * p) ∂(Measure.pi ν)) ≤
        (fluctMomentBadBound N p K z) ^ (2 * p) :=
      (Real.sqrt_le_sqrt h4p_bound).trans_eq
        (Real.sqrt_sq (pow_nonneg (by rw [fluctMomentBadBound_def]; positivity) _))
    have hpull : ((2 : ℝ) ^ (A.card + 1)) ^ (2 * p) *
        Real.sqrt (∫ x, ‖S_L x‖ ^ (4 * p) ∂(Measure.pi ν)) =
        Real.sqrt (((2 : ℝ) ^ (A.card + 1)) ^ (4 * p) *
          ∫ x, ‖S_L x‖ ^ (4 * p) ∂(Measure.pi ν)) := by
      rw [Real.sqrt_mul (by positivity),
        show ((2 : ℝ) ^ (A.card + 1)) ^ (4 * p) = (((2 : ℝ) ^ (A.card + 1)) ^ (2 * p)) ^ 2 by
          rw [← pow_mul]; ring_nf,
        Real.sqrt_sq (by positivity)]
    linarith

private lemma norm_integral_tuple_prod_le {N p : ℕ} (hp : 1 ≤ p)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) {Φ c_m : ℝ}
    (hΦ_pos : 0 < Φ) (hcm_pos : 0 < c_m) (hcm_le : c_m ≤ 2)
    (hsmall : 8 * ((2 * p : ℝ) + 1) * Φ ≤ c_m)
    {Ωgood : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_meas : MeasurableSet Ωgood)
    (hgood_off : ∀ x ∈ Ωgood, ∀ a b : Fin N, a ≠ b →
      ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ)
    (hgood_diag : ∀ x ∈ Ωgood, ∀ a : Fin N,
      c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖)
    (hgood_fluct : ∀ x ∈ Ωgood, ∀ a : Fin N,
      ‖wignerQuadFluct (symMatrixOfUpper x) S z a‖ ≤ Φ)
    (hbad : Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p) ≤
      Φ ^ (2 * p * (2 * p + 1)))
    (tup : Fin (2 * p) → Fin N) :
    ‖∫ x, ∏ r : Fin (2 * p),
        (if r.val < p then wignerQuadFluct (symMatrixOfUpper x) S z (tup r)
         else star (wignerQuadFluct (symMatrixOfUpper x) S z (tup r))) ∂(Measure.pi ν)‖ ≤
      (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) *
        (16 * (8 * (p : ℝ) + 1) / c_m ^ 2) ^ (4 * p ^ 2 + 2 * p) *
        Φ ^ (2 * p + (loneSet tup).card) := by
  let L : Finset (Fin N) := loneSet tup
  let D_p : ℝ := 16 * (8 * (p : ℝ) + 1) / c_m ^ 2
  have hDp_ge1 : 1 ≤ D_p := by
    have hcm_sq : c_m ^ 2 ≤ 4 := by nlinarith
    have hnum : 4 ≤ 16 * (8 * (p : ℝ) + 1) := by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
    exact (one_le_div (sq_pos_of_pos hcm_pos)).mpr (hcm_sq.trans hnum)
  have hΦ_le1 : Φ ≤ 1 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith
  have hL_card_le : L.card ≤ 2 * p := by
    have hsub : L ⊆ Finset.univ.image tup := by
      intro a ha
      obtain ⟨r, hr, _⟩ := (mem_loneSet_iff_existsUnique tup a).mp ha
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp))
  let w : Fin N → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun a x ↦ wignerQuadFluct (symMatrixOfUpper x) S z a
  let invD : Fin N → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun a x ↦ (bggMinRes (symMatrixOfUpper x) z ∅ a a)⁻¹
  have hw_eq (a : Fin N) : w a = fluctProjSet ν {a} (invD a) :=
    funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S hvar hz a x
  have hpg_inv (a : Fin N) : BggPolyGrowth (invD a) :=
    hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty a)
  have hpg_w (a : Fin N) : BggPolyGrowth (w a) := by
    rw [hw_eq a]; exact (hpg_inv a).fluctProjSet ν hν {a}
  let L_r (r : Fin (2 * p)) : Finset (Fin N) := L.erase (tup r)
  let piece (r : Fin (2 * p)) (A : {A // A ∈ (L_r r).powerset})
      (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) : ℂ :=
    let g := condExpRows ν (L_r r \ A.val) (fluctProjSet ν A.val (w (tup r))) x
    if r.val < p then g else star g
  have hpg_piece (r : Fin (2 * p)) (A : {A // A ∈ (L_r r).powerset}) :
      BggPolyGrowth (piece r A) := by
    have h1 := ((hpg_w (tup r)).fluctProjSet ν hν A.val).condExpRows ν hν (L_r r \ A.val)
    by_cases hr : r.val < p
    · simpa only [piece, hr, ↓reduceIte] using h1
    · simpa only [piece, hr, ↓reduceIte] using h1.star
  have hexpand_r (r : Fin (2 * p)) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      (if r.val < p then w (tup r) x else star (w (tup r) x)) =
        ∑ A : {A // A ∈ (L_r r).powerset}, piece r A x := by
    have hsum := sum_condExpRows_fluctProjSet ν hν (L_r r) (hpg_w (tup r)) x
    rw [← Finset.sum_coe_sort (L_r r).powerset] at hsum
    by_cases hr : r.val < p
    · simpa only [piece, hr, ↓reduceIte] using hsum.symm
    · simp only [piece, hr, ↓reduceIte]
      rw [← hsum, star_sum]
  have hexpand (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      (∏ r : Fin (2 * p), (if r.val < p then w (tup r) x else star (w (tup r) x))) =
        ∑ A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset},
          ∏ r : Fin (2 * p), piece r (A_tup r) x := by
    simp_rw [hexpand_r]
    exact Fintype.prod_sum fun r A ↦ piece r A x
  have hint_prod (A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset}) :
      Integrable (fun x ↦ ∏ r : Fin (2 * p), piece r (A_tup r) x) (Measure.pi ν) :=
    (hasPolyGrowth_prod Finset.univ (fun r ↦ piece r (A_tup r))
      fun r _ ↦ hpg_piece r (A_tup r)).integrable_pi ν hν
  change ‖∫ x, ∏ r : Fin (2 * p),
      (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖ ≤ _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun A_tup _ ↦ hint_prod A_tup]
  have hterm_bound (A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset}) :
      ‖∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν)‖ ≤
        (2 : ℝ) ^ (2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card) := by
    by_cases hcov : ∀ c ∈ L, ∃ r : Fin (2 * p), c ∈ (A_tup r).val
    · have hL_sub_biUnion : L ⊆ Finset.univ.biUnion fun r : Fin (2 * p) ↦ (A_tup r).val := by
        intro c hc
        obtain ⟨r, hr⟩ := hcov c hc
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
      have hsum_card_ge : L.card ≤ ∑ r : Fin (2 * p), (A_tup r).val.card :=
        (Finset.card_le_card hL_sub_biUnion).trans Finset.card_biUnion_le
      have hcard_r_le (r : Fin (2 * p)) : (A_tup r).val.card ≤ 2 * p :=
        (Finset.card_le_card (Finset.mem_powerset.mp (A_tup r).property)).trans
          ((Finset.card_erase_le).trans hL_card_le)
      have hsum_card_le : ∑ r : Fin (2 * p), (A_tup r).val.card ≤ 4 * p ^ 2 := by
        calc ∑ r : Fin (2 * p), (A_tup r).val.card
            ≤ ∑ _r : Fin (2 * p), (2 * p) := Finset.sum_le_sum fun r _ ↦ hcard_r_le r
          _ = 4 * p ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      let g : Fin (2 * p) → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
        fun r x ↦ ‖piece r (A_tup r) x‖
      let B_r : Fin (2 * p) → ℝ := fun r ↦ 2 * (D_p * Φ) ^ ((A_tup r).val.card + 1)
      have hg_int (r : Fin (2 * p)) : Integrable (fun x ↦ g r x ^ (2 * p)) (Measure.pi ν) :=
        (hpg_piece r (A_tup r)).integrable_norm_pow_pi ν hν (2 * p)
      have hprod_int : Integrable (fun x ↦ ∏ r : Fin (2 * p), g r x) (Measure.pi ν) := by
        have h := (hasPolyGrowth_prod Finset.univ (fun r ↦ piece r (A_tup r))
          fun r _ ↦ hpg_piece r (A_tup r)).integrable_pi ν hν |>.norm
        refine h.congr (.of_forall fun x ↦ ?_)
        simp [g, norm_prod]
      have hbound_r (r : Fin (2 * p)) :
          ∫ x, g r x ^ (2 * p) ∂(Measure.pi ν) ≤ B_r r ^ (2 * p) := by
        have hgnorm (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
            g r x = ‖condExpRows ν (L_r r \ (A_tup r).val)
              (fluctProjSet ν (A_tup r).val (w (tup r))) x‖ := by
          dsimp only [g, piece]
          split_ifs <;> simp
        simp_rw [hgnorm]
        have hnotmem : tup r ∉ (A_tup r).val := fun hm ↦
          Finset.notMem_erase (tup r) L (Finset.mem_powerset.mp (A_tup r).property hm)
        exact integral_norm_piece_pow_le hp ν hν hmean S hvar hz hΦ_pos hcm_pos hcm_le hsmall
          hΩ_meas hgood_off hgood_diag hgood_fluct hbad (tup r) (A_tup r).val
          (L_r r \ (A_tup r).val) hnotmem (hcard_r_le r)
      have hhold := integral_prod_le_prod_bound (m := 2 * p) (by omega) g B_r
        (fun r x ↦ norm_nonneg _) (fun r ↦ by positivity) hg_int hprod_int hbound_r
      have hnorm_le : ‖∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν)‖ ≤
          ∫ x, ∏ r : Fin (2 * p), g r x ∂(Measure.pi ν) := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        exact integral_congr_ae (.of_forall fun x ↦ by simp [g, norm_prod])
      calc ‖∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν)‖
          ≤ ∏ r : Fin (2 * p), B_r r := hnorm_le.trans hhold
        _ = (2 : ℝ) ^ (2 * p) * D_p ^ (2 * p + ∑ r : Fin (2 * p), (A_tup r).val.card) *
              Φ ^ (2 * p + ∑ r : Fin (2 * p), (A_tup r).val.card) := by
            simp only [B_r, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
            have hsum_add : ∑ r : Fin (2 * p), ((A_tup r).val.card + 1) =
                2 * p + ∑ r : Fin (2 * p), (A_tup r).val.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one, add_comm]
            rw [hsum_add, ← mul_assoc]
        _ ≤ (2 : ℝ) ^ (2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hDp_ge1 (by omega)) (by positivity))
              (pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 (by omega)) (by positivity) (by positivity)
    · have hex : ∃ c ∈ L, ∀ r : Fin (2 * p), c ∉ (A_tup r).val := by
        by_contra hno
        refine hcov fun c hc ↦ ?_
        by_contra hno_r
        exact hno ⟨c, hc, fun r hr ↦ hno_r ⟨r, hr⟩⟩
      obtain ⟨c, hcL, hc_not⟩ := hex
      obtain ⟨r₀, hr₀_eq, hr₀_uniq⟩ := (mem_loneSet_iff_existsUnique tup c).mp hcL
      let prodOther : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
        fun x ↦ ∏ r ∈ Finset.univ.erase r₀, piece r (A_tup r) x
      have hprod_split (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
          (∏ r : Fin (2 * p), piece r (A_tup r) x) = prodOther x * piece r₀ (A_tup r₀) x := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ piece r (A_tup r) x)
            (Finset.mem_univ r₀),
          mul_comm]
      have hind_other : ∀ x₁ x₂,
          (∀ e, e ∉ rowTouchSet ({c} : Finset (Fin N)) → x₁ e = x₂ e) →
          prodOther x₁ = prodOther x₂ := by
        intro x₁ x₂ h
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne_r : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have htup_ne : tup r ≠ c := fun hEq ↦ hne_r (hr₀_uniq r hEq)
        have hc_in_diff : c ∈ L_r r \ (A_tup r).val :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htup_ne.symm, hcL⟩, hc_not r⟩
        have hsub :
            ∀ e, e ∉ rowTouchSet (L_r r \ (A_tup r).val) → x₁ e = x₂ e := fun e he ↦
          h e fun hc' ↦ he (by
            rw [mem_rowTouchSet] at hc' ⊢
            rcases hc' with h1 | h2
            · left; rwa [Finset.mem_singleton.mp h1]
            · right; rwa [Finset.mem_singleton.mp h2])
        have hce_eq := condExpRows_indep ν (L_r r \ (A_tup r).val)
          (fluctProjSet ν (A_tup r).val (w (tup r))) hsub
        dsimp only [piece]
        split_ifs
        · exact hce_eq
        · exact congrArg star hce_eq
      have hce_r0_zero (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
          condExpRows ν {c} (piece r₀ (A_tup r₀)) x = 0 := by
        let f₀ := condExpRows ν (L_r r₀ \ (A_tup r₀).val)
          (fluctProjSet ν (A_tup r₀).val (w c))
        have hf0_zero : condExpRows ν {c} f₀ x = 0 := by
          dsimp only [f₀]
          have hfluct_u : fluctProjSet ν (A_tup r₀).val (w c) =
              fluctProjSet ν ((A_tup r₀).val ∪ {c}) (invD c) := by
            ext y
            rw [hw_eq c, ← fluctProjSet_union ν hν
              (Finset.disjoint_singleton_right.mpr (hc_not r₀)) (hpg_inv c) y]
          have hcomm_ce : condExpRows ν (L_r r₀ \ (A_tup r₀).val)
              (fluctProjSet ν ((A_tup r₀).val ∪ {c}) (invD c)) =
              fluctProjSet ν ((A_tup r₀).val ∪ {c})
                (condExpRows ν (L_r r₀ \ (A_tup r₀).val) (invD c)) :=
            funext fun y ↦ condExpRows_fluctProjSet_comm ν hν _ _ (hpg_inv c) y
          rw [hfluct_u, hcomm_ce]
          exact condExpRows_fluctProjSet_eq_zero ν hν
            (Finset.mem_union_right _ (Finset.mem_singleton_self c))
            ((hpg_inv c).condExpRows ν hν _) x
        have hpiece_eq : piece r₀ (A_tup r₀) =
            if r₀.val < p then f₀ else fun y ↦ star (f₀ y) := by
          ext y
          dsimp only [piece, f₀]
          rw [hr₀_eq]
          split_ifs <;> rfl
        rw [hpiece_eq]
        split_ifs
        · exact hf0_zero
        · rw [condExpRows_conj, hf0_zero, star_zero]
      have hzero : ∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν) = 0 := by
        have hpg_all : BggPolyGrowth (fun x ↦ ∏ r : Fin (2 * p), piece r (A_tup r) x) :=
          hasPolyGrowth_prod Finset.univ (fun r ↦ piece r (A_tup r))
            fun r _ ↦ hpg_piece r (A_tup r)
        rw [← integral_condExpRows ν hν {c} hpg_all]
        have hce_eq : (fun x ↦ condExpRows ν {c}
            (fun y ↦ ∏ r : Fin (2 * p), piece r (A_tup r) y) x) = fun _ ↦ 0 := by
          ext x
          have hfun : (fun y ↦ ∏ r : Fin (2 * p), piece r (A_tup r) y) =
              fun y ↦ prodOther y * piece r₀ (A_tup r₀) y := funext hprod_split
          rw [hfun, condExpRows_mul_of_indep ν {c} prodOther _ hind_other x,
            hce_r0_zero x, mul_zero]
        rw [hce_eq, integral_zero]
      rw [hzero, norm_zero]
      positivity
  have hcard_Atup :
      (Fintype.card (∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset}) : ℝ) ≤
        (2 : ℝ) ^ (4 * p ^ 2) := by
    have hnat :
        Fintype.card (∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset}) ≤ 2 ^ (4 * p ^ 2) := by
      rw [Fintype.card_pi]
      calc ∏ r : Fin (2 * p), Fintype.card {A // A ∈ (L_r r).powerset}
          = ∏ r : Fin (2 * p), 2 ^ (L_r r).card := by
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              rw [Fintype.card_coe, Finset.card_powerset]
        _ ≤ ∏ _r : Fin (2 * p), 2 ^ (2 * p) :=
              Finset.prod_le_prod fun r _ ↦
                Nat.pow_le_pow_right (by norm_num) (Finset.card_erase_le.trans hL_card_le)
        _ = 2 ^ (4 * p ^ 2) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
              congr 1; ring
    exact_mod_cast hnat
  calc ‖∑ A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset},
          ∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν)‖
      ≤ ∑ A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset},
          ‖∫ x, ∏ r : Fin (2 * p), piece r (A_tup r) x ∂(Measure.pi ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _A_tup : ∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset},
          ((2 : ℝ) ^ (2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card)) :=
        Finset.sum_le_sum fun A_tup _ ↦ hterm_bound A_tup
    _ = (Fintype.card (∀ r : Fin (2 * p), {A // A ∈ (L_r r).powerset}) : ℝ) *
          ((2 : ℝ) ^ (2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (4 * p ^ 2) *
          ((2 : ℝ) ^ (2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card)) :=
        mul_le_mul_of_nonneg_right hcard_Atup (by positivity)
    _ = (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + L.card) := by
        rw [pow_add]; ring

private lemma norm_sum_pow_two_mul_eq {N p : ℕ} (w : Fin N → ℂ) :
    ((‖∑ i : Fin N, w i‖ ^ (2 * p) : ℝ) : ℂ) =
      ∑ tup : Fin (2 * p) → Fin N, ∏ r : Fin (2 * p),
        (if r.val < p then w (tup r) else star (w (tup r))) := by
  let S : ℂ := ∑ i : Fin N, w i
  have h1 : ((‖S‖ ^ (2 * p) : ℝ) : ℂ) = S ^ p * (star S) ^ p := by
    rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      mul_pow]
    rfl
  have hstar : star S = ∑ i : Fin N, star (w i) := star_sum Finset.univ w
  rw [h1, hstar, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (Fin (2 * p) → Fin N) ≃ (Fin p → Fin N) × (Fin p → Fin N) :=
    ⟨fun tup ↦ (fun r ↦ tup ⟨r.val, by omega⟩, fun r ↦ tup ⟨r.val + p, by omega⟩),
     fun q r ↦ if h : r.val < p then q.1 ⟨r.val, h⟩ else q.2 ⟨r.val - p, by omega⟩,
     fun tup ↦ by
       ext r; by_cases h : r.val < p
       · simp only [h, ↓reduceDIte, Fin.eta]
       · simp only [h, ↓reduceDIte]
         apply congrArg (fun u ↦ (tup u).val); apply Fin.ext; dsimp; omega,
     fun ⟨a, b⟩ ↦ by
       apply Prod.ext
       · ext r; simp [r.isLt]
       · ext r
         have hnot : ¬r.val + p < p := by omega
         simp only [hnot, ↓reduceDIte]
         apply congrArg (fun u ↦ (b u).val); apply Fin.ext; dsimp; omega⟩
  symm
  refine Fintype.sum_equiv e _
    (fun q ↦ (∏ r : Fin p, w (q.1 r)) * (∏ r : Fin p, star (w (q.2 r))))
    (fun tup ↦ ?_)
  let eFin : Fin (2 * p) ≃ Fin p ⊕ Fin p :=
    ⟨fun r ↦ if h : r.val < p then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - p, by omega⟩,
     fun s ↦ match s with
       | Sum.inl r => ⟨r.val, by omega⟩
       | Sum.inr r => ⟨r.val + p, by omega⟩,
     fun r ↦ by
       by_cases h : r.val < p
       · simp only [h, ↓reduceDIte, Fin.eta]
       · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega,
     fun s ↦ by
       cases s with
       | inl r => simp [r.isLt]
       | inr r =>
           have hnot : ¬r.val + p < p := by omega
           simp only [hnot, ↓reduceDIte]
           congr 1; apply Fin.ext; dsimp; omega⟩
  have hpeq :
      (∏ r : Fin (2 * p), (if r.val < p then w (tup r) else star (w (tup r)))) =
        ∏ s : Fin p ⊕ Fin p, match s with
          | Sum.inl r => w (tup ⟨r.val, by omega⟩)
          | Sum.inr r => star (w (tup ⟨r.val + p, by omega⟩)) := by
    refine Fintype.prod_equiv eFin
      (fun r : Fin (2 * p) ↦ if r.val < p then w (tup r) else star (w (tup r)))
      (fun s : Fin p ⊕ Fin p ↦ match s with
        | Sum.inl r => w (tup ⟨r.val, by omega⟩)
        | Sum.inr r => star (w (tup ⟨r.val + p, by omega⟩)))
      fun r ↦ ?_
    by_cases h : r.val < p
    · simp only [eFin, Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte, Fin.eta]
    · simp only [eFin, Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte]
      apply congrArg (fun u ↦ star (w (tup u))); apply Fin.ext; dsimp; omega
  rw [hpeq, Fintype.prod_sum_type]
  rfl

/-- **Fluctuation Averaging High-Moment Bound**: under the good-event resolvent and single-entry
fluctuation bounds with sufficiently small failure probability `P(Ωgoodᶜ)`,
`∫ ‖N⁻¹ ∑_i wignerQuadFluct i‖^{2p} ≤ bggFluctMom p c_m C_0 * Φ^{4p}`. -/
theorem integral_norm_avg_wignerQuadFluct_pow_le {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) {Φ c_m C_0 : ℝ}
    (hΦ_pos : 0 < Φ) (hcm_pos : 0 < c_m) (hcm_le : c_m ≤ 2) (hC0 : 1 ≤ C_0)
    (hsmall : 8 * ((2 * p : ℝ) + 1) * Φ ≤ c_m)
    (hΦ_lower : (N : ℝ)⁻¹ ≤ C_0 ^ 2 * Φ ^ 2)
    {Ωgood : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_meas : MeasurableSet Ωgood)
    (hgood_off : ∀ x ∈ Ωgood, ∀ a b : Fin N, a ≠ b →
      ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ)
    (hgood_diag : ∀ x ∈ Ωgood, ∀ a : Fin N,
      c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖)
    (hgood_fluct : ∀ x ∈ Ωgood, ∀ a : Fin N,
      ‖wignerQuadFluct (symMatrixOfUpper x) S z a‖ ≤ Φ)
    (hbad : Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p) ≤
      Φ ^ (2 * p * (2 * p + 1))) :
    ∫ x, ‖(N : ℂ)⁻¹ *
        ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S z i‖ ^ (2 * p)
        ∂(Measure.pi ν) ≤
      bggFluctMom p c_m C_0 * Φ ^ (4 * p) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΦ_le1 : Φ ≤ 1 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith
  let w : Fin N → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun a x ↦ wignerQuadFluct (symMatrixOfUpper x) S z a
  have hpg_w (a : Fin N) : BggPolyGrowth (w a) := by
    have heq :
        w a = fluctProjSet ν {a} (fun y ↦ (bggMinRes (symMatrixOfUpper y) z ∅ a a)⁻¹) :=
      funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S hvar hz a x
    rw [heq]
    exact (hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty a)).fluctProjSet ν hν {a}
  have hpg_tup (tup : Fin (2 * p) → Fin N) :
      BggPolyGrowth (fun x ↦ ∏ r : Fin (2 * p),
        (if r.val < p then w (tup r) x else star (w (tup r) x))) :=
    hasPolyGrowth_prod Finset.univ _ fun r _ ↦ by
      by_cases hr : r.val < p
      · simpa only [hr, ↓reduceIte] using hpg_w (tup r)
      · simpa only [hr, ↓reduceIte] using (hpg_w (tup r)).star
  have hpull_N :
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν) =
        ((N : ℝ)⁻¹) ^ (2 * p) *
          ∫ x, ‖∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [hpull_N]
  have hsum_int_le :
      ∫ x, ‖∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        ∑ tup : Fin (2 * p) → Fin N,
          ‖∫ x, ∏ r : Fin (2 * p),
              (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖ := by
    have hnn : 0 ≤ ∫ x, ‖∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν) :=
      integral_nonneg fun _ ↦ by positivity
    have hnorm_c : ∫ x, ‖∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν) =
        ‖∫ x, ((‖∑ i : Fin N, w i x‖ ^ (2 * p) : ℝ) : ℂ) ∂(Measure.pi ν)‖ := by
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_c]
    simp_rw [norm_sum_pow_two_mul_eq]
    rw [integral_finsetSum Finset.univ fun tup _ ↦ (hpg_tup tup).integrable_pi ν hν]
    exact norm_sum_le _ _
  let D_p : ℝ := 16 * (8 * (p : ℝ) + 1) / c_m ^ 2
  have hpart :
      ∑ tup : Fin (2 * p) → Fin N,
          ‖∫ x, ∏ r : Fin (2 * p),
              (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖ ≤
        ∑ ℓ ∈ Finset.range (2 * p + 1),
          ((2 * p : ℝ) ^ (2 * p) * (N : ℝ) ^ (p + ℓ / 2)) *
            ((2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + ℓ)) := by
    have hfiber :
        (∑ tup : Fin (2 * p) → Fin N,
            ‖∫ x, ∏ r : Fin (2 * p),
                (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖) =
          ∑ ℓ ∈ Finset.range (2 * p + 1),
            ∑ tup ∈ Finset.univ.filter
                (fun tup : Fin (2 * p) → Fin N ↦ (loneSet tup).card = ℓ),
              ‖∫ x, ∏ r : Fin (2 * p),
                  (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖ := by
      refine (Finset.sum_fiberwise_of_maps_to (fun tup _ ↦ ?_) _).symm
      rw [Finset.mem_range]
      have hsub : loneSet tup ⊆ Finset.univ.image tup := by
        intro a ha
        obtain ⟨r, hr, _⟩ := (mem_loneSet_iff_existsUnique tup a).mp ha
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      have hle : (loneSet tup).card ≤ 2 * p :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      omega
    rw [hfiber]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    calc ∑ tup ∈ Finset.univ.filter
            (fun tup : Fin (2 * p) → Fin N ↦ (loneSet tup).card = ℓ),
            ‖∫ x, ∏ r : Fin (2 * p),
                (if r.val < p then w (tup r) x else star (w (tup r) x)) ∂(Measure.pi ν)‖
        ≤ ∑ _tup ∈ Finset.univ.filter
            (fun tup : Fin (2 * p) → Fin N ↦ (loneSet tup).card = ℓ),
            ((2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + ℓ)) := by
          refine Finset.sum_le_sum fun tup htup ↦ ?_
          have hcard : (loneSet tup).card = ℓ := (Finset.mem_filter.mp htup).2
          rw [← hcard]
          exact norm_integral_tuple_prod_le hp ν hν hmean S hvar hz hΦ_pos hcm_pos hcm_le hsmall
            hΩ_meas hgood_off hgood_diag hgood_fluct hbad tup
      _ = ((Finset.univ.filter
              (fun tup : Fin (2 * p) → Fin N ↦ (loneSet tup).card = ℓ)).card : ℝ) *
            ((2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + ℓ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (p : ℝ)) ^ (2 * p) * (N : ℝ) ^ (p + ℓ / 2)) *
            ((2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + ℓ)) := by
          have hcnt : ((Finset.univ.filter
              (fun tup : Fin (2 * p) → Fin N ↦ (loneSet tup).card = ℓ)).card : ℝ) ≤
              (2 * (p : ℝ)) ^ (2 * p) * (N : ℝ) ^ (p + ℓ / 2) := by
            exact_mod_cast card_filter_loneSet_eq_le hN hℓ_le
          exact mul_le_mul_of_nonneg_right hcnt (by positivity)
  have hℓ_bound (ℓ : ℕ) (hℓ : ℓ ≤ 2 * p) :
      ((N : ℝ)⁻¹) ^ (2 * p) * ((N : ℝ) ^ (p + ℓ / 2) * Φ ^ (2 * p + ℓ)) ≤
        C_0 ^ (2 * p) * Φ ^ (4 * p) := by
    have hexp_N : ((N : ℝ)⁻¹) ^ (2 * p) * (N : ℝ) ^ (p + ℓ / 2) =
        ((N : ℝ)⁻¹) ^ (p - ℓ / 2) := by
      have hsplit : 2 * p = (p - ℓ / 2) + (p + ℓ / 2) := by omega
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow, mul_one]
    rw [← mul_assoc, hexp_N]
    have h1 : ((N : ℝ)⁻¹) ^ (p - ℓ / 2) ≤ (C_0 ^ 2 * Φ ^ 2) ^ (p - ℓ / 2) :=
      pow_le_pow_left₀ (by positivity) hΦ_lower _
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    have hC0_le : C_0 ^ (2 * (p - ℓ / 2)) ≤ C_0 ^ (2 * p) :=
      pow_le_pow_right₀ hC0 (by omega)
    have hΦ_le : Φ ^ (2 * (p - ℓ / 2)) ≤ Φ ^ (2 * p - ℓ) :=
      pow_le_pow_of_le_one hΦ_pos.le hΦ_le1 (by omega)
    calc ((N : ℝ)⁻¹) ^ (p - ℓ / 2) * Φ ^ (2 * p + ℓ)
        ≤ (C_0 ^ (2 * (p - ℓ / 2)) * Φ ^ (2 * (p - ℓ / 2))) * Φ ^ (2 * p + ℓ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (C_0 ^ (2 * p) * Φ ^ (2 * p - ℓ)) * Φ ^ (2 * p + ℓ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC0_le hΦ_le (by positivity) (by positivity)) (by positivity)
      _ = C_0 ^ (2 * p) * Φ ^ (4 * p) := by
          rw [mul_assoc, ← pow_add, show (2 * p - ℓ) + (2 * p + ℓ) = 4 * p by omega]
  calc ((N : ℝ)⁻¹) ^ (2 * p) * ∫ x, ‖∑ i : Fin N, w i x‖ ^ (2 * p) ∂(Measure.pi ν)
      ≤ ((N : ℝ)⁻¹) ^ (2 * p) *
          ∑ ℓ ∈ Finset.range (2 * p + 1),
            ((2 * (p : ℝ)) ^ (2 * p) * (N : ℝ) ^ (p + ℓ / 2)) *
              ((2 : ℝ) ^ (4 * p ^ 2 + 2 * p) * D_p ^ (4 * p ^ 2 + 2 * p) * Φ ^ (2 * p + ℓ)) :=
        mul_le_mul_of_nonneg_left (hsum_int_le.trans hpart) (by positivity)
    _ = ∑ ℓ ∈ Finset.range (2 * p + 1),
          ((2 * (p : ℝ)) ^ (2 * p) * (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) *
            D_p ^ (4 * p ^ 2 + 2 * p)) *
            (((N : ℝ)⁻¹) ^ (2 * p) * ((N : ℝ) ^ (p + ℓ / 2) * Φ ^ (2 * p + ℓ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ ≤ ∑ _ℓ ∈ Finset.range (2 * p + 1),
          ((2 * (p : ℝ)) ^ (2 * p) * (2 : ℝ) ^ (4 * p ^ 2 + 2 * p) *
            D_p ^ (4 * p ^ 2 + 2 * p)) *
            (C_0 ^ (2 * p) * Φ ^ (4 * p)) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left
          (hℓ_bound ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))) (by positivity)
    _ = bggFluctMom p c_m C_0 * Φ ^ (4 * p) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, bggFluctMom_def]
        push_cast
        ring

/-- **Fluctuation Averaging Markov Tail**: for any threshold `t > 0`,
`P(‖N⁻¹ ∑_i wignerQuadFluct i‖ ≥ t) ≤ bggFluctMom p c_m C_0 * (Φ^2 / t)^{2p}`. -/
theorem measureReal_norm_avg_wignerQuadFluct_ge_le {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) {Φ c_m C_0 t : ℝ}
    (hΦ_pos : 0 < Φ) (hcm_pos : 0 < c_m) (hcm_le : c_m ≤ 2) (hC0 : 1 ≤ C_0) (ht : 0 < t)
    (hsmall : 8 * ((2 * p : ℝ) + 1) * Φ ≤ c_m)
    (hΦ_lower : (N : ℝ)⁻¹ ≤ C_0 ^ 2 * Φ ^ 2)
    {Ωgood : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_meas : MeasurableSet Ωgood)
    (hgood_off : ∀ x ∈ Ωgood, ∀ a b : Fin N, a ≠ b →
      ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ)
    (hgood_diag : ∀ x ∈ Ωgood, ∀ a : Fin N,
      c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖)
    (hgood_fluct : ∀ x ∈ Ωgood, ∀ a : Fin N,
      ‖wignerQuadFluct (symMatrixOfUpper x) S z a‖ ≤ Φ)
    (hbad : Real.sqrt ((Measure.pi ν).real Ωgoodᶜ) * (fluctMomentBadBound N p K z) ^ (2 * p) ≤
      Φ ^ (2 * p * (2 * p + 1))) :
    (Measure.pi ν).real
        {x | t ≤ ‖(N : ℂ)⁻¹ *
          ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S z i‖} ≤
      bggFluctMom p c_m C_0 * (Φ ^ 2 / t) ^ (2 * p) := by
  let avgF : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ :=
    fun x ↦ (N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S z i
  have hpg_avg : BggPolyGrowth avgF := by
    refine (hasPolyGrowth_sum Finset.univ
      (fun i x ↦ wignerQuadFluct (symMatrixOfUpper x) S z i) fun i _ ↦ ?_).const_mul _
    have heq : (fun x ↦ wignerQuadFluct (symMatrixOfUpper x) S z i) =
        fluctProjSet ν {i} (fun y ↦ (bggMinRes (symMatrixOfUpper y) z ∅ i i)⁻¹) :=
      funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S hvar hz i x
    rw [heq]
    exact (hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty i)).fluctProjSet ν hν {i}
  let E : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) := {x | t ≤ ‖avgF x‖}
  have hE_meas : MeasurableSet E :=
    isClosed_le continuous_const hpg_avg.1.norm |>.measurableSet
  have hmarkov : t ^ (2 * p) * (Measure.pi ν).real E ≤
      ∫ x, ‖avgF x‖ ^ (2 * p) ∂(Measure.pi ν) := by
    have h1 : t ^ (2 * p) * (Measure.pi ν).real E =
        ∫ x, E.indicator (fun _ ↦ t ^ (2 * p)) x ∂(Measure.pi ν) := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const _).indicator hE_meas)
      (hpg_avg.integrable_norm_pow_pi ν hν (2 * p)) fun x ↦ ?_
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ ht.le hx (2 * p)
    · simp only [Set.indicator_of_notMem hx]; positivity
  have hmom := integral_norm_avg_wignerQuadFluct_pow_le hN hp ν hν hmean S hvar hz
    hΦ_pos hcm_pos hcm_le hC0 hsmall hΦ_lower hΩ_meas hgood_off hgood_diag hgood_fluct hbad
  have hdiv := (le_div_iff₀' (pow_pos ht (2 * p))).mpr (hmarkov.trans hmom)
  refine hdiv.trans_eq ?_
  rw [div_pow, ← pow_mul, show 2 * (2 * p) = 4 * p by ring]
  ring

end FluctuationAveragingMain

end

end ProbabilityTheory
