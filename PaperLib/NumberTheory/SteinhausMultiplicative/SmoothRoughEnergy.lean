module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Smooth/Rough Product-Torus Splitting and Pair Energy for Steinhaus Shells

This module develops the harmonic-analytic and elementary multiplicative machinery supporting the
smooth/rough prime factorization split of `SteinhausMultiplicative.omegaShell`:

1. `SteinhausMultiplicative.integral_haarProb_pi_append`: Fubini product decomposition of
   `TauCeti.haarProb (Fin (r₀ + r₁) → G)` along `Fin.append`.
2. `SteinhausMultiplicative.integral_norm_sq_omegaShell_pi` and
   `SteinhausMultiplicative.integral_norm_sq_mul_omegaShell_pi`: Parseval $L^2$ and fourth-moment
   cross-product identities for smooth-prime Dirichlet polynomials on `Fin r₀ → Circle`.
3. `SteinhausMultiplicative.sum_gcd_quad_omegaShell_energy_le`: GCD four-tuple parametrization
   reducing weighted `b₁ * b₂ = b₃ * b₄` pair energy on `omegaShell j Y` to `u = gcd b₁ b₃`.
4. `SteinhausMultiplicative.smoothRough_weissler_lower_bound`: hypercontractive Weissler reduction
   (`Circle.weissler_pi`) on the rough-prime torus variables $p > \sqrt{x}$, isolating the
   single-prime linear slice sums on `Fin r₀ → Circle`.

## Main declarations

- `SteinhausMultiplicative.integral_haarProb_pi_append`
- `SteinhausMultiplicative.integral_norm_sq_omegaShell_pi`
- `SteinhausMultiplicative.integral_norm_sq_mul_omegaShell_pi`
- `SteinhausMultiplicative.sum_gcd_quad_omegaShell_energy_le`
- `SteinhausMultiplicative.smoothRough_weissler_lower_bound`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory MeasureTheory.Measure Set
open scoped Real

namespace SteinhausMultiplicative

/-! ### 1. Product-Torus Fubini Decomposition for `TauCeti.haarProb` -/

/-- Fubini product decomposition of normalized Haar probability integration on
`Fin (r₀ + r₁) → G` via `Fin.append`. -/
theorem integral_haarProb_pi_append {G : Type*} {E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ r₁ : ℕ} {F : (Fin (r₀ + r₁) → G) → E}
    (hF : Integrable F (TauCeti.haarProb (Fin (r₀ + r₁) → G))) :
    ∫ z : Fin (r₀ + r₁) → G, F z ∂TauCeti.haarProb (Fin (r₀ + r₁) → G) =
      ∫ z₁ : Fin r₀ → G,
        (∫ z₂ : Fin r₁ → G, F (Fin.append z₁ z₂) ∂TauCeti.haarProb (Fin r₁ → G))
        ∂TauCeti.haarProb (Fin r₀ → G) := by
  let μ₀ := TauCeti.haarProb (Fin r₀ → G)
  let μ₁ := TauCeti.haarProb (Fin r₁ → G)
  let e : (Fin r₀ → G) × (Fin r₁ → G) ≃ₜ (Fin (r₀ + r₁) → G) := Fin.appendHomeomorph r₀ r₁
  let ν : Measure (Fin (r₀ + r₁) → G) := (μ₀.prod μ₁).map e
  have hmeas_e : Measurable e := e.continuous.measurable
  have hinv : ν.IsMulLeftInvariant := ⟨fun w ↦ by
    let w₁ : Fin r₀ → G := fun i ↦ w (Fin.castAdd r₁ i)
    let w₂ : Fin r₁ → G := fun j ↦ w (Fin.natAdd r₀ j)
    have hm1 : Measurable (fun z₁ : Fin r₀ → G ↦ w₁ * z₁) :=
      (continuous_const.mul continuous_id).measurable
    have hm2 : Measurable (fun z₂ : Fin r₁ → G ↦ w₂ * z₂) :=
      (continuous_const.mul continuous_id).measurable
    have hm_w : Measurable (fun z : Fin (r₀ + r₁) → G ↦ w * z) :=
      (continuous_const.mul continuous_id).measurable
    have hcomm : ((fun z ↦ w * z) ∘ e) = (e ∘ Prod.map (w₁ * ·) (w₂ * ·)) := by
      funext ⟨z₁, z₂⟩
      ext k
      cases k using Fin.addCases with
      | left i => simp [e, w₁]
      | right j => simp [e, w₂]
    calc ν.map (w * ·)
        = (μ₀.prod μ₁).map ((w * ·) ∘ e) := Measure.map_map hm_w hmeas_e
      _ = (μ₀.prod μ₁).map (e ∘ Prod.map (w₁ * ·) (w₂ * ·)) := by rw [hcomm]
      _ = ((μ₀.prod μ₁).map (Prod.map (w₁ * ·) (w₂ * ·))).map e :=
          (Measure.map_map hmeas_e (hm1.prodMap hm2)).symm
      _ = ((μ₀.map (w₁ * ·)).prod (μ₁.map (w₂ * ·))).map e := by
          rw [Measure.map_prod_map _ _ hm1 hm2]
      _ = ν := by rw [map_mul_left_eq_self, map_mul_left_eq_self]⟩
  have huniv : ν univ = (TauCeti.haarProb (Fin (r₀ + r₁) → G)) univ := by
    rw [Measure.map_apply hmeas_e MeasurableSet.univ, preimage_univ, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ, measure_univ, one_mul, measure_univ]
  have hν_eq : ν = TauCeti.haarProb (Fin (r₀ + r₁) → G) :=
    isMulLeftInvariant_eq_of_measure_univ_eq ν (TauCeti.haarProb (Fin (r₀ + r₁) → G)) huniv
  rw [← hν_eq] at hF ⊢
  rw [integral_map hmeas_e.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod (fun p ↦ F (e p)) (hF.comp_measurable hmeas_e)

/-! ### 2. Smooth-Torus Continuity, Prime Split Helpers, and Parseval Moments -/

private lemma integrable_of_cont_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]
  exact continuous_subtypeVal.comp (continuous_zpow k)

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_coe_zpow (α j)).comp (continuous_apply j)

private lemma continuous_pi_primeExp {r : ℕ} (n : ℕ) :
    Continuous fun z : Fin r → Circle ↦ ∏ i : Fin r, (z i : ℂ) ^ (primeExpFinsupp n i.val) :=
  continuous_pi_zpow (fun i ↦ primeExpFinsupp n i.val)

private lemma continuous_fin_append {r₀ r₁ : ℕ} {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : (Fin r₀ → X) × (Fin r₁ → X) ↦ Fin.append p.1 p.2) := by
  have h : ⇑(Fin.appendHomeomorph (X := X) r₀ r₁) = fun p ↦ Fin.append p.1 p.2 := by
    ext p a
    exact Fin.appendHomeomorph_apply r₀ r₁ p a
  exact h ▸ (Fin.appendHomeomorph (X := X) r₀ r₁).continuous

private lemma sqrt_lt_nthPrime_add {x : ℝ} {r₀ r₁ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) (hr : r₀ + r₁ = Nat.primeCounting ⌊x⌋₊)
    (l : Fin r₁) :
    √x < (nthPrime (r₀ + l.val) : ℝ) ∧ nthPrime (r₀ + l.val) ≤ ⌊x⌋₊ := by
  have hlt_floor : ⌊√x⌋₊ < nthPrime (r₀ + l.val) := by
    by_contra hle
    have hk := nthPrime_le_iff_lt_primeCounting.mp (not_lt.mp hle)
    rw [← hr₀] at hk
    omega
  have hsqrt_lt : √x < (nthPrime (r₀ + l.val) : ℝ) := by
    have h1 : √x < ((⌊√x⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one √x
    have h2 : ((⌊√x⌋₊ + 1 : ℕ) : ℝ) ≤ (nthPrime (r₀ + l.val) : ℝ) := by exact_mod_cast hlt_floor
    push_cast at h2
    linarith only [h1, h2]
  have hle_x : nthPrime (r₀ + l.val) ≤ ⌊x⌋₊ :=
    nthPrime_le_iff_lt_primeCounting.mpr (by rw [← hr]; exact Nat.add_lt_add_left l.isLt r₀)
  exact ⟨hsqrt_lt, hle_x⟩

private lemma primeExpFinsupp_eq_zero_of_le_sqrt {b : ℕ} {x : ℝ}
    (hb : (b : ℝ) ≤ √x) {k : ℕ} (hk : Nat.primeCounting ⌊√x⌋₊ ≤ k) :
    primeExpFinsupp b k = 0 :=
  primeExpFinsupp_eq_zero_of_le (Nat.le_floor hb) hk

private lemma sum_filter_tailVec_eq_omegaShell {x : ℝ} (hx : 1 ≤ x) {j r₀ r₁ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) (hr : r₀ + r₁ = Nat.primeCounting ⌊x⌋₊)
    (l : Fin r₁) (z₁ : Fin r₀ → Circle) :
    ∑ n ∈ (omegaShell (j + 1) x).filter
        (fun n ↦ (fun l' : Fin r₁ ↦ primeExpFinsupp n (r₀ + l'.val)) =
          fun l' : Fin r₁ ↦ if l' = l then 1 else 0),
        ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp n i.val) =
      ∑ b ∈ omegaShell j (x / (nthPrime (r₀ + l.val) : ℝ)),
        ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val) := by
  set p := nthPrime (r₀ + l.val)
  have hp_pr : p.Prime := prime_nthPrime (r₀ + l.val)
  obtain ⟨hsqrt_lt_p, _⟩ := sqrt_lt_nthPrime_add hr₀ hr l
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith only [hx])
  symm
  refine Finset.sum_bij (fun b _ ↦ b * p) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb1, hbxp, hΩb⟩ := mem_omegaShell.mp hb
    have hb_le_sqrt : (b : ℝ) ≤ √x := by
      have h1 : (b : ℝ) ≤ x / (p : ℝ) := hbxp
      have h2 : x / (p : ℝ) ≤ x / √x :=
        div_le_div_of_nonneg_left (by linarith only [hx]) hsqrt_pos hsqrt_lt_p.le
      have h3 : x / √x = √x := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (by linarith only [hx])]
      exact h1.trans (h2.trans_eq h3)
    have hbp_mem : b * p ∈ omegaShell (j + 1) x := by
      refine mem_omegaShell.mpr ⟨Nat.mul_pos hb1 hp_pr.pos, ?_, ?_⟩
      · calc ((b * p : ℕ) : ℝ) = (b : ℝ) * (p : ℝ) := by push_cast; rfl
          _ ≤ (x / (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right hbxp hp_pos_R.le
          _ = x := div_mul_cancel₀ x hp_pos_R.ne'
      · rw [ArithmeticFunction.cardFactors_mul (Nat.pos_iff_ne_zero.mp hb1) hp_pr.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp_pr, hΩb]
    refine Finset.mem_filter.mpr ⟨hbp_mem, funext fun l' ↦ ?_⟩
    rw [primeExpFinsupp_mul (Nat.pos_iff_ne_zero.mp hb1) hp_pr.ne_zero, add_apply]
    have hb0 : primeExpFinsupp b (r₀ + l'.val) = 0 :=
      primeExpFinsupp_eq_zero_of_le_sqrt hb_le_sqrt (by rw [hr₀]; omega)
    rw [hb0, zero_add, primeExpFinsupp_prime, Finsupp.single_apply]
    by_cases hl' : l' = l
    · subst hl'; simp
    · have hne_val : l'.val ≠ l.val := Fin.val_ne_of_ne hl'
      simp [hl', hne_val]
  · intro b₁ _ b₂ _ heq
    exact Nat.mul_right_cancel hp_pr.pos heq
  · intro n hn
    obtain ⟨hn_om, htail⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnx, hΩn⟩ := mem_omegaShell.mp hn_om
    have hfac1 : primeExpFinsupp n (r₀ + l.val) = 1 := by
      have := congrFun htail l
      simpa using this
    have hn_fac_pos : 1 ≤ n.factorization p := by
      rw [primeExpFinsupp_apply] at hfac1
      change (n.factorization p : ℤ) = 1 at hfac1
      exact_mod_cast hfac1.ge
    have hdvd : p ∣ n := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr hn_fac_pos
    set b := n / p
    have hbp : b * p = n := Nat.div_mul_cancel hdvd
    have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hp_pr.pos
    have hbxp : (b : ℝ) ≤ x / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos_R]
      calc (b : ℝ) * (p : ℝ) = ((b * p : ℕ) : ℝ) := by push_cast; rfl
        _ = (n : ℝ) := by rw [hbp]
        _ ≤ x := hnx
    have hΩb : ArithmeticFunction.cardFactors b = j := by
      have hmul : ArithmeticFunction.cardFactors (b * p) =
          ArithmeticFunction.cardFactors b + ArithmeticFunction.cardFactors p :=
        ArithmeticFunction.cardFactors_mul (by omega) hp_pr.ne_zero
      rw [hbp, hΩn, ArithmeticFunction.cardFactors_apply_prime hp_pr] at hmul
      omega
    exact ⟨b, mem_omegaShell.mpr ⟨hb1, hbxp, hΩb⟩, hbp⟩
  · intro b hb
    obtain ⟨hb1, _, _⟩ := mem_omegaShell.mp hb
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [primeExpFinsupp_mul (Nat.pos_iff_ne_zero.mp hb1) hp_pr.ne_zero, add_apply,
      primeExpFinsupp_prime, Finsupp.single_apply]
    have hne : i.val ≠ r₀ + l.val := by omega
    simp [hne]

private lemma prod_circle_primeExp_mul {r : ℕ} (z : Fin r → Circle) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∏ i : Fin r, (z i : ℂ) ^ (primeExpFinsupp a i.val)) *
        (∏ i : Fin r, (z i : ℂ) ^ (primeExpFinsupp b i.val)) =
      ∏ i : Fin r, (z i : ℂ) ^ (primeExpFinsupp (a * b) i.val) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [primeExpFinsupp_mul ha hb, add_apply, ← zpow_add₀ (Circle.coe_ne_zero (z i))]

/-- Parseval $L^2$ orthogonality on `Fin r₀ → Circle` for a smooth-prime Dirichlet polynomial
supported on `omegaShell j y` with `y ≤ √x`. -/
theorem integral_norm_sq_omegaShell_pi {x : ℝ} {j r₀ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) (y : ℝ) (hy : y ≤ √x) :
    ∫ z₁ : Fin r₀ → Circle,
        ‖∑ b ∈ omegaShell j y, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2
          ∂TauCeti.haarProb (Fin r₀ → Circle) =
      ((omegaShell j y).card : ℝ) := by
  have hb1 : ∀ b ∈ omegaShell j y, 1 ≤ b := fun _ hb ↦ (mem_omegaShell.mp hb).1
  have hbr : ∀ b ∈ omegaShell j y, ∀ k ≥ r₀, primeExpFinsupp b k = 0 := fun b hb k hk ↦ by
    have hby := (mem_omegaShell.mp hb).2.1
    exact primeExpFinsupp_eq_zero_of_le_sqrt (hby.trans hy) (hr₀ ▸ hk)
  have hinj : Set.InjOn (truncExpVec r₀) (omegaShell j y : Set ℕ) := by
    intro a ha b hb heq
    refine (primeExpFinsupp_eq_iff (hb1 a ha) (hb1 b hb)).mp ?_
    ext k
    by_cases hk : k < r₀
    · rw [← truncExpVec_apply (r := r₀) a ⟨k, hk⟩, ← truncExpVec_apply (r := r₀) b ⟨k, hk⟩, heq]
    · rw [hbr a ha k (not_lt.mp hk), hbr b hb k (not_lt.mp hk)]
  set S := (omegaShell j y).image (truncExpVec r₀)
  have hpoly : ∀ z₁ : Fin r₀ → Circle,
      ∑ b ∈ omegaShell j y, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val) =
        ∑ α ∈ S, (1 : ℂ) * ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i) := fun z₁ ↦ by
    symm
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [truncExpVec_apply]
  have hint_eq :
      (∫ z₁ : Fin r₀ → Circle,
          ‖∑ b ∈ omegaShell j y, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2
            ∂TauCeti.haarProb (Fin r₀ → Circle)) =
        ∫ z₁ : Fin r₀ → Circle,
          ‖∑ α ∈ S, (1 : ℂ) * ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i)‖ ^ 2
            ∂TauCeti.haarProb (Fin r₀ → Circle) :=
    integral_congr_ae (Eventually.of_forall fun z₁ ↦ by dsimp only; rw [hpoly z₁])
  rw [hint_eq, Circle.integral_norm_sq_trigPoly_pi S (fun _ ↦ 1)]
  simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_image_of_injOn hinj

/-- Fourth-moment cross-product orthogonality on `Fin r₀ → Circle` for two smooth-prime
Dirichlet polynomials supported on `omegaShell j y₁` and `omegaShell j y₂` (`y₁, y₂ ≤ √x`). -/
theorem integral_norm_sq_mul_omegaShell_pi {x : ℝ} {j r₀ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) {y₁ y₂ : ℝ} (hy₁ : y₁ ≤ √x) (hy₂ : y₂ ≤ √x) :
    ∫ z₁ : Fin r₀ → Circle,
        ‖∑ b ∈ omegaShell j y₁, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2 *
          ‖∑ b ∈ omegaShell j y₂, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2
          ∂TauCeti.haarProb (Fin r₀ → Circle) =
      (((omegaShell j y₁ ×ˢ omegaShell j y₂ ×ˢ omegaShell j y₁ ×ˢ omegaShell j y₂).filter
        fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card : ℝ) := by
  let B₁ := omegaShell j y₁
  let B₂ := omegaShell j y₂
  let P := B₁ ×ˢ B₂
  let f : ℕ × ℕ → Fin r₀ → ℤ := fun bp ↦ truncExpVec r₀ (bp.1 * bp.2)
  have hf_eq : ∀ z₁ : Fin r₀ → Circle,
      (∑ b₁ ∈ B₁, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b₁ i.val)) *
          (∑ b₂ ∈ B₂, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b₂ i.val)) =
        ∑ bp ∈ P, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (f bp i) := fun z₁ ↦ by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun bp hbp ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hbp
    have h1 := (mem_omegaShell.mp hb₁).1
    have h2 := (mem_omegaShell.mp hb₂).1
    rw [prod_circle_primeExp_mul z₁ (by omega) (by omega)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f, truncExpVec_apply]
  let S := P.image f
  let c : (Fin r₀ → ℤ) → ℂ := fun α ↦ ((P.filter fun bp ↦ f bp = α).card : ℂ)
  have hpoly : ∀ z₁ : Fin r₀ → Circle,
      (∑ bp ∈ P, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (f bp i)) =
        ∑ α ∈ S, c α * ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i) := fun z₁ ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (fun bp hbp ↦ Finset.mem_image_of_mem f hbp)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hterm : ∀ bp ∈ P.filter (fun bp ↦ f bp = α),
        ∏ i : Fin r₀, (z₁ i : ℂ) ^ (f bp i) = ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i) := by
      intro bp hbp
      rw [(Finset.mem_filter.mp hbp).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hint_sq : ∀ z₁ : Fin r₀ → Circle,
      ‖∑ b₁ ∈ B₁, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b₁ i.val)‖ ^ 2 *
          ‖∑ b₂ ∈ B₂, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b₂ i.val)‖ ^ 2 =
        ‖∑ α ∈ S, c α * ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i)‖ ^ 2 := fun z₁ ↦ by
    rw [← mul_pow, ← norm_mul, hf_eq z₁, hpoly z₁]
  have hint_eq :
      (∫ z₁ : Fin r₀ → Circle,
          ‖∑ b ∈ omegaShell j y₁, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2 *
            ‖∑ b ∈ omegaShell j y₂, ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2
            ∂TauCeti.haarProb (Fin r₀ → Circle)) =
        ∫ z₁ : Fin r₀ → Circle,
          ‖∑ α ∈ S, c α * ∏ i : Fin r₀, (z₁ i : ℂ) ^ (α i)‖ ^ 2
            ∂TauCeti.haarProb (Fin r₀ → Circle) :=
    integral_congr_ae (Eventually.of_forall hint_sq)
  rw [hint_eq, Circle.integral_norm_sq_trigPoly_pi S c]
  have hnorm_c : ∀ α : Fin r₀ → ℤ,
      ‖c α‖ ^ 2 = (((P.filter fun bp ↦ f bp = α).card : ℝ) ^ 2) := fun α ↦ by
    dsimp [c]; rw [Complex.norm_natCast]
  simp_rw [hnorm_c]
  have hsum_sq :
      ∑ α ∈ S, ((P.filter fun bp ↦ f bp = α).card : ℝ) ^ 2 =
        (((P ×ˢ P).filter fun q ↦ f q.1 = f q.2).card : ℝ) := by
    have hcard_eq :
        ∑ α ∈ S, (P.filter fun bp ↦ f bp = α).card ^ 2 =
          ((P ×ˢ P).filter fun q ↦ f q.1 = f q.2).card := by
      have hbi : (P ×ˢ P).filter (fun q ↦ f q.1 = f q.2) =
          S.biUnion fun α ↦ (P.filter fun bp ↦ f bp = α) ×ˢ (P.filter fun bp ↦ f bp = α) := by
        ext ⟨q₁, q₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, S, Finset.mem_image]
        constructor
        · rintro ⟨⟨hq₁, hq₂⟩, heq⟩
          exact ⟨f q₁, ⟨q₁, hq₁, rfl⟩, ⟨hq₁, rfl⟩, ⟨hq₂, heq.symm⟩⟩
        · rintro ⟨α, _, ⟨hq₁, h1⟩, ⟨hq₂, h2⟩⟩
          exact ⟨⟨hq₁, hq₂⟩, h1.trans h2.symm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun α _ ↦ by rw [Finset.card_product, sq]
      · intro α₁ _ α₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨q₁, q₂⟩ h1 h2 ↦ hne ?_
        have hq₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have hq₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        exact hq₁.symm.trans hq₂
    exact_mod_cast hcard_eq
  rw [hsum_sq]
  congr 1
  have hprod_bij :
      ((P ×ˢ P).filter fun q ↦ f q.1 = f q.2).card =
        ((B₁ ×ˢ B₂ ×ˢ B₁ ×ˢ B₂).filter fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card := by
    refine Finset.card_bij (fun q _ ↦ (q.1.1, q.1.2, q.2.1, q.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ hq
      obtain ⟨hmem, heqf⟩ := Finset.mem_filter.mp hq
      obtain ⟨hb₁₂, hb₃₄⟩ := Finset.mem_product.mp hmem
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb₁₂
      obtain ⟨hb₃, hb₄⟩ := Finset.mem_product.mp hb₃₄
      have hb₁_pos := (mem_omegaShell.mp hb₁).1
      have hb₂_pos := (mem_omegaShell.mp hb₂).1
      have hb₃_pos := (mem_omegaShell.mp hb₃).1
      have hb₄_pos := (mem_omegaShell.mp hb₄).1
      have hzero : ∀ b : ℕ, (b : ℝ) ≤ √x → ∀ k ≥ r₀, primeExpFinsupp b k = 0 :=
        fun b hb k hk ↦ primeExpFinsupp_eq_zero_of_le_sqrt hb (hr₀ ▸ hk)
      have h12_k : ∀ k ≥ r₀, primeExpFinsupp (b₁ * b₂) k = 0 := fun k hk ↦ by
        rw [primeExpFinsupp_mul (Nat.pos_iff_ne_zero.mp hb₁_pos)
            (Nat.pos_iff_ne_zero.mp hb₂_pos), add_apply,
          hzero b₁ ((mem_omegaShell.mp hb₁).2.1.trans hy₁) k hk,
          hzero b₂ ((mem_omegaShell.mp hb₂).2.1.trans hy₂) k hk, add_zero]
      have h34_k : ∀ k ≥ r₀, primeExpFinsupp (b₃ * b₄) k = 0 := fun k hk ↦ by
        rw [primeExpFinsupp_mul (Nat.pos_iff_ne_zero.mp hb₃_pos)
            (Nat.pos_iff_ne_zero.mp hb₄_pos), add_apply,
          hzero b₃ ((mem_omegaShell.mp hb₃).2.1.trans hy₁) k hk,
          hzero b₄ ((mem_omegaShell.mp hb₄).2.1.trans hy₂) k hk, add_zero]
      have heqf' : truncExpVec r₀ (b₁ * b₂) = truncExpVec r₀ (b₃ * b₄) := heqf
      have hmul_eq : b₁ * b₂ = b₃ * b₄ := by
        refine (primeExpFinsupp_eq_iff (Nat.mul_pos hb₁_pos hb₂_pos)
          (Nat.mul_pos hb₃_pos hb₄_pos)).mp ?_
        ext k
        by_cases hk : k < r₀
        · rw [← truncExpVec_apply (r := r₀) (b₁ * b₂) ⟨k, hk⟩,
            ← truncExpVec_apply (r := r₀) (b₃ * b₄) ⟨k, hk⟩, congrFun heqf' ⟨k, hk⟩]
        · rw [h12_k k (not_lt.mp hk), h34_k k (not_lt.mp hk)]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb₁, Finset.mem_product.mpr ⟨hb₂,
          Finset.mem_product.mpr ⟨hb₃, hb₄⟩⟩⟩, hmul_eq⟩
    · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ heq
      cases heq; rfl
    · rintro ⟨b₁, b₂, b₃, b₄⟩ hq
      obtain ⟨hmem, hmul_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hb₁, hmem2⟩ := Finset.mem_product.mp hmem
      obtain ⟨hb₂, hmem3⟩ := Finset.mem_product.mp hmem2
      obtain ⟨hb₃, hb₄⟩ := Finset.mem_product.mp hmem3
      refine ⟨((b₁, b₂), (b₃, b₄)), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩,
          Finset.mem_product.mpr ⟨hb₃, hb₄⟩⟩, by simp [f, hmul_eq]⟩, rfl⟩
  exact_mod_cast hprod_bij

/-! ### 3. GCD Four-Tuple Decomposition for Pair Energy -/

/-- Parametrizing four-tuples `(b₁, b₂, b₃, b₄) ∈ N_Ω(j, Y)^4` satisfying `b₁ b₂ = b₃ b₄` via
`u = gcd(b₁, b₃)`, `v = b₁ / u`, `w = b₃ / u`, and `y = b₂ / w` decomposes the weighted pair
energy by `r = Ω(v) ∈ [0, j]`. -/
theorem sum_gcd_quad_omegaShell_energy_le (Y : ℝ) (j : ℕ) :
    ∑ q ∈ ((omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y).filter
        fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2),
        ((max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹) ≤
      ∑ r ∈ Finset.Icc 0 j,
        (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
        (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
        (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹) := by
  let Q := (omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y).filter
    fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2
  let T := (Finset.Icc 0 j).sigma fun r ↦
    omegaShell (j - r) Y ×ˢ omegaShell (j - r) Y ×ˢ omegaShell r Y ×ˢ omegaShell r Y
  let ψ : ℕ × ℕ × ℕ × ℕ → (r : ℕ) × (fun _ ↦ ℕ × ℕ × ℕ × ℕ) r := fun q ↦
    let u := Nat.gcd q.1 q.2.2.1
    let v := q.1 / u
    let w := q.2.2.1 / u
    let y := q.2.1 / w
    ⟨ArithmeticFunction.cardFactors v, (u, y, v, w)⟩
  have hmaps : ∀ q ∈ Q, ψ q ∈ T := by
    rintro ⟨b₁, b₂, b₃, b₄⟩ hq
    obtain ⟨hmem, hmul⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb₁, hmem2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb₂, hmem3⟩ := Finset.mem_product.mp hmem2
    obtain ⟨hb₃, hb₄⟩ := Finset.mem_product.mp hmem3
    obtain ⟨hb₁_pos, hb₁_Y, hΩ₁⟩ := mem_omegaShell.mp hb₁
    obtain ⟨hb₂_pos, hb₂_Y, hΩ₂⟩ := mem_omegaShell.mp hb₂
    obtain ⟨hb₃_pos, hb₃_Y, hΩ₃⟩ := mem_omegaShell.mp hb₃
    obtain ⟨hb₄_pos, _, _⟩ := mem_omegaShell.mp hb₄
    set u := Nat.gcd b₁ b₃
    have hu_pos : 1 ≤ u := Nat.gcd_pos_of_pos_left b₃ hb₁_pos
    have hu_dvd1 : u ∣ b₁ := Nat.gcd_dvd_left b₁ b₃
    have hu_dvd3 : u ∣ b₃ := Nat.gcd_dvd_right b₁ b₃
    set v := b₁ / u
    set w := b₃ / u
    have huv : u * v = b₁ := Nat.mul_div_cancel' hu_dvd1
    have huw : u * w = b₃ := Nat.mul_div_cancel' hu_dvd3
    have hv_pos : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hb₁_pos hu_dvd1) hu_pos
    have hw_pos : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hb₃_pos hu_dvd3) hu_pos
    have hcop_vw : Nat.Coprime v w := Nat.coprime_div_gcd_div_gcd hu_pos
    have hvw_eq : v * b₂ = w * b₄ := by
      have h1 : u * (v * b₂) = u * (w * b₄) := by
        calc u * (v * b₂) = (u * v) * b₂ := (mul_assoc _ _ _).symm
          _ = b₁ * b₂ := by rw [huv]
          _ = b₃ * b₄ := hmul
          _ = (u * w) * b₄ := by rw [huw]
          _ = u * (w * b₄) := mul_assoc _ _ _
      exact Nat.mul_left_cancel hu_pos h1
    have hw_dvd_b₂ : w ∣ b₂ := hcop_vw.symm.dvd_of_dvd_mul_left ⟨b₄, hvw_eq⟩
    set y := b₂ / w
    have hwy : w * y = b₂ := Nat.mul_div_cancel' hw_dvd_b₂
    have hy_pos : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd hb₂_pos hw_dvd_b₂) hw_pos
    have hu_le_Y : (u : ℝ) ≤ Y :=
      (by exact_mod_cast Nat.le_of_dvd hb₁_pos hu_dvd1 : (u : ℝ) ≤ b₁).trans hb₁_Y
    have hv_le_Y : (v : ℝ) ≤ Y :=
      (by exact_mod_cast Nat.le_of_dvd hb₁_pos ⟨u, by rw [mul_comm, huv]⟩ :
        (v : ℝ) ≤ b₁).trans hb₁_Y
    have hw_le_Y : (w : ℝ) ≤ Y :=
      (by exact_mod_cast Nat.le_of_dvd hb₃_pos ⟨u, by rw [mul_comm, huw]⟩ :
        (w : ℝ) ≤ b₃).trans hb₃_Y
    have hy_le_Y : (y : ℝ) ≤ Y :=
      (by exact_mod_cast Nat.le_of_dvd hb₂_pos ⟨w, by rw [mul_comm, hwy]⟩ :
        (y : ℝ) ≤ b₂).trans hb₂_Y
    set r := ArithmeticFunction.cardFactors v
    have hΩuv : ArithmeticFunction.cardFactors u + r = j := by
      rw [← ArithmeticFunction.cardFactors_mul (by omega) (by omega), huv, hΩ₁]
    have hr_le : r ≤ j := by omega
    have hΩu : ArithmeticFunction.cardFactors u = j - r := by omega
    have hΩw : ArithmeticFunction.cardFactors w = r := by
      have h1 := ArithmeticFunction.cardFactors_mul (by omega : u ≠ 0) (by omega : w ≠ 0)
      rw [huw, hΩ₃] at h1; omega
    have hΩy : ArithmeticFunction.cardFactors y = j - r := by
      have h1 := ArithmeticFunction.cardFactors_mul (by omega : w ≠ 0) (by omega : y ≠ 0)
      rw [hwy, hΩ₂] at h1; omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr_le⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨mem_omegaShell.mpr ⟨hu_pos, hu_le_Y, hΩu⟩,
      Finset.mem_product.mpr ⟨mem_omegaShell.mpr ⟨hy_pos, hy_le_Y, hΩy⟩,
        Finset.mem_product.mpr ⟨mem_omegaShell.mpr ⟨hv_pos, hv_le_Y, rfl⟩,
          mem_omegaShell.mpr ⟨hw_pos, hw_le_Y, hΩw⟩⟩⟩⟩
  have hinj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ψ q₁ = ψ q₂ → q₁ = q₂ := by
    rintro ⟨a₁, a₂, a₃, a₄⟩ hq₁ ⟨b₁, b₂, b₃, b₄⟩ hq₂ heq
    have hu_a : Nat.gcd a₁ a₃ ∣ a₁ := Nat.gcd_dvd_left a₁ a₃
    have hu_a3 : Nat.gcd a₁ a₃ ∣ a₃ := Nat.gcd_dvd_right a₁ a₃
    have hu_b : Nat.gcd b₁ b₃ ∣ b₁ := Nat.gcd_dvd_left b₁ b₃
    have hu_b3 : Nat.gcd b₁ b₃ ∣ b₃ := Nat.gcd_dvd_right b₁ b₃
    obtain ⟨_, hmul_a⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨_, hmul_b⟩ := Finset.mem_filter.mp hq₂
    have ha_pos := (mem_omegaShell.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).1
    have hb_pos := (mem_omegaShell.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).1
    have hua_pos := Nat.gcd_pos_of_pos_left a₃ ha_pos
    have hub_pos := Nat.gcd_pos_of_pos_left b₃ hb_pos
    have hwa_dvd : (a₃ / Nat.gcd a₁ a₃) ∣ a₂ := by
      refine (Nat.coprime_div_gcd_div_gcd hua_pos).symm.dvd_of_dvd_mul_left ⟨a₄, ?_⟩
      have h1 : Nat.gcd a₁ a₃ * ((a₁ / Nat.gcd a₁ a₃) * a₂) =
          Nat.gcd a₁ a₃ * ((a₃ / Nat.gcd a₁ a₃) * a₄) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hu_a, hmul_a, ← mul_assoc,
          Nat.mul_div_cancel' hu_a3]
      exact Nat.mul_left_cancel hua_pos h1
    have hwb_dvd : (b₃ / Nat.gcd b₁ b₃) ∣ b₂ := by
      refine (Nat.coprime_div_gcd_div_gcd hub_pos).symm.dvd_of_dvd_mul_left ⟨b₄, ?_⟩
      have h1 : Nat.gcd b₁ b₃ * ((b₁ / Nat.gcd b₁ b₃) * b₂) =
          Nat.gcd b₁ b₃ * ((b₃ / Nat.gcd b₁ b₃) * b₄) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hu_b, hmul_b, ← mul_assoc,
          Nat.mul_div_cancel' hu_b3]
      exact Nat.mul_left_cancel hub_pos h1
    obtain ⟨_, htups⟩ := Sigma.mk.inj_iff.mp heq
    have htuple :
        (Nat.gcd a₁ a₃, a₂ / (a₃ / Nat.gcd a₁ a₃), a₁ / Nat.gcd a₁ a₃, a₃ / Nat.gcd a₁ a₃) =
        (Nat.gcd b₁ b₃, b₂ / (b₃ / Nat.gcd b₁ b₃), b₁ / Nat.gcd b₁ b₃, b₃ / Nat.gcd b₁ b₃) :=
      eq_of_heq htups
    have hu_eq : Nat.gcd a₁ a₃ = Nat.gcd b₁ b₃ := (Prod.mk.inj htuple).1
    have hrest1 := (Prod.mk.inj htuple).2
    have hy_eq : a₂ / (a₃ / Nat.gcd a₁ a₃) = b₂ / (b₃ / Nat.gcd b₁ b₃) := (Prod.mk.inj hrest1).1
    have hrest2 := (Prod.mk.inj hrest1).2
    have hv_eq : a₁ / Nat.gcd a₁ a₃ = b₁ / Nat.gcd b₁ b₃ := (Prod.mk.inj hrest2).1
    have hw_eq : a₃ / Nat.gcd a₁ a₃ = b₃ / Nat.gcd b₁ b₃ := (Prod.mk.inj hrest2).2
    have h1_eq : a₁ = b₁ := by
      rw [← Nat.mul_div_cancel' hu_a, ← Nat.mul_div_cancel' hu_b, hv_eq, hu_eq]
    have h3_eq : a₃ = b₃ := by
      rw [← Nat.mul_div_cancel' hu_a3, ← Nat.mul_div_cancel' hu_b3, hw_eq, hu_eq]
    have h2_eq : a₂ = b₂ := by
      rw [← Nat.mul_div_cancel' hwa_dvd, ← Nat.mul_div_cancel' hwb_dvd, hy_eq, hw_eq]
    have h4_eq : a₄ = b₄ := by
      have ha3_pos : 0 < a₃ := (mem_omegaShell.mp (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hq₁).1).2).2).1).1
      rw [h1_eq, h2_eq, h3_eq] at hmul_a
      exact Nat.mul_left_cancel (by rw [← h3_eq]; exact ha3_pos) (hmul_a.symm.trans hmul_b)
    rw [h1_eq, h2_eq, h3_eq, h4_eq]
  let wval : (r : ℕ) × (fun _ ↦ ℕ × ℕ × ℕ × ℕ) r → ℝ := fun ⟨_, u, y, v, w⟩ ↦
    (u : ℝ)⁻¹ * (y : ℝ)⁻¹ * ((max v w : ℝ) ^ 2)⁻¹
  have hval : ∀ q ∈ Q,
      (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹ = wval (ψ q) := by
    rintro ⟨b₁, b₂, b₃, b₄⟩ hq
    obtain ⟨hmem, hmul⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb₁, hmem2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb₂, hmem3⟩ := Finset.mem_product.mp hmem2
    obtain ⟨hb₃, _⟩ := Finset.mem_product.mp hmem3
    have hb₁_pos := (mem_omegaShell.mp hb₁).1
    have hb₂_pos := (mem_omegaShell.mp hb₂).1
    have hb₃_pos := (mem_omegaShell.mp hb₃).1
    set u := Nat.gcd b₁ b₃
    have hu_pos : 1 ≤ u := Nat.gcd_pos_of_pos_left b₃ hb₁_pos
    set v := b₁ / u
    set w := b₃ / u
    have huv : u * v = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₃)
    have huw : u * w = b₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₃)
    have hcop_vw : Nat.Coprime v w := Nat.coprime_div_gcd_div_gcd hu_pos
    have hvw_eq : v * b₂ = w * b₄ := by
      have h1 : u * (v * b₂) = u * (w * b₄) := by
        calc u * (v * b₂) = (u * v) * b₂ := (mul_assoc _ _ _).symm
          _ = b₁ * b₂ := by rw [huv]
          _ = b₃ * b₄ := hmul
          _ = (u * w) * b₄ := by rw [huw]
          _ = u * (w * b₄) := mul_assoc _ _ _
      exact Nat.mul_left_cancel hu_pos h1
    have hw_dvd_b₂ : w ∣ b₂ := hcop_vw.symm.dvd_of_dvd_mul_left ⟨b₄, hvw_eq⟩
    set y := b₂ / w
    have hwy : w * y = b₂ := Nat.mul_div_cancel' hw_dvd_b₂
    have hw_pos : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hb₃_pos (Nat.gcd_dvd_right b₁ b₃)) hu_pos
    have hvy : v * y = b₄ := by
      have h1 : w * (v * y) = w * b₄ := by
        calc w * (v * y) = v * (w * y) := by ring
          _ = v * b₂ := by rw [hwy]
          _ = w * b₄ := hvw_eq
      exact Nat.mul_left_cancel hw_pos h1
    have hmax13 : max (b₁ : ℝ) (b₃ : ℝ) = (u : ℝ) * max (v : ℝ) (w : ℝ) := by
      have hnat : max b₁ b₃ = u * max v w := by
        rw [← huv, ← huw, Nat.mul_max_mul_left]
      calc max (b₁ : ℝ) (b₃ : ℝ) = ((max b₁ b₃ : ℕ) : ℝ) := (Nat.cast_max b₁ b₃).symm
        _ = ((u * max v w : ℕ) : ℝ) := by rw [hnat]
        _ = (u : ℝ) * max (v : ℝ) (w : ℝ) := by push_cast; rfl
    have hmax24 : max (b₂ : ℝ) (b₄ : ℝ) = (y : ℝ) * max (v : ℝ) (w : ℝ) := by
      have hnat : max b₂ b₄ = y * max v w := by
        rw [← hwy, ← hvy, mul_comm w y, mul_comm v y, Nat.mul_max_mul_left, max_comm w v]
      calc max (b₂ : ℝ) (b₄ : ℝ) = ((max b₂ b₄ : ℕ) : ℝ) := (Nat.cast_max b₂ b₄).symm
        _ = ((y * max v w : ℕ) : ℝ) := by rw [hnat]
        _ = (y : ℝ) * max (v : ℝ) (w : ℝ) := by push_cast; rfl
    dsimp [ψ, wval]
    rw [hmax13, hmax24, mul_inv, mul_inv, sq, mul_inv]
    ring
  calc ∑ q ∈ Q, (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹
      = ∑ q ∈ Q, wval (ψ q) := Finset.sum_congr rfl hval
    _ = ∑ t ∈ Q.image ψ, wval t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ T, wval t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ ↦ by positivity
    _ = ∑ r ∈ Finset.Icc 0 j,
          (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
          (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
          (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        calc ∑ p ∈ omegaShell (j - r) Y ×ˢ omegaShell (j - r) Y ×ˢ
                omegaShell r Y ×ˢ omegaShell r Y, wval ⟨r, p⟩
            = ∑ u ∈ omegaShell (j - r) Y, ∑ y ∈ omegaShell (j - r) Y,
                ∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y,
                  ((u : ℝ)⁻¹ * (y : ℝ)⁻¹) * ((max v w : ℝ) ^ 2)⁻¹ := by
                simp only [wval, Finset.sum_product, mul_assoc]
          _ = (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
                (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
                (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul_sum]

/-! ### 4. Weissler Reduction Along Smooth/Rough Prime-Coordinate Split -/

/-- Splitting the prime coordinates at $r_0 = \pi(\lfloor\sqrt{x}\rfloor)$ and applying
hypercontractive Weissler's inequality (`Circle.weissler_pi`) on the rough coordinates
$p \in (\sqrt{x}, x]$ bounds `steinhausFirstMoment (omegaShell (j + 1) x)` below by the
$L^1(\mathbb{T}^{r_0})$ norm of the square-root sum of single-prime smooth polynomials. -/
theorem smoothRough_weissler_lower_bound {x : ℝ} (hx : 1 ≤ x) (j : ℕ) {r₀ r₁ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) (hr : r₀ + r₁ = Nat.primeCounting ⌊x⌋₊) :
    ∫ z₁ : Fin r₀ → Circle,
        Real.sqrt ((2 : ℝ)⁻¹ * ∑ l : Fin r₁,
          ‖∑ b ∈ omegaShell j (x / (nthPrime (r₀ + l.val) : ℝ)),
            ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)‖ ^ 2)
        ∂TauCeti.haarProb (Fin r₀ → Circle) ≤
      steinhausFirstMoment (omegaShell (j + 1) x) := by
  have hJ_pos : ∀ n ∈ omegaShell (j + 1) x, 1 ≤ n := fun _ hn ↦ (mem_omegaShell.mp hn).1
  have hJ_r : ∀ n ∈ omegaShell (j + 1) x, ∀ k ≥ r₀ + r₁, primeExpFinsupp n k = 0 :=
    fun n hn k hk ↦ primeExpFinsupp_eq_zero_of_le
      (Nat.le_floor (mem_omegaShell.mp hn).2.1) (hr ▸ hk)
  have hM1_eq : steinhausFirstMoment (omegaShell (j + 1) x) =
      ∫ z : Fin (r₀ + r₁) → Circle,
        ‖∑ n ∈ omegaShell (j + 1) x, ∏ i : Fin (r₀ + r₁),
          (z i : ℂ) ^ (primeExpFinsupp n i.val)‖
        ∂TauCeti.haarProb (Fin (r₀ + r₁) → Circle) := by
    rw [steinhausFirstMoment_eq_torus_integral hJ_pos hJ_r]
    have hinj : Set.InjOn (truncExpVec (r₀ + r₁)) (omegaShell (j + 1) x : Set ℕ) := by
      intro a ha b hb heq
      refine (primeExpFinsupp_eq_iff (hJ_pos a ha) (hJ_pos b hb)).mp ?_
      ext k
      by_cases hk : k < r₀ + r₁
      · rw [← truncExpVec_apply (r := r₀ + r₁) a ⟨k, hk⟩,
          ← truncExpVec_apply (r := r₀ + r₁) b ⟨k, hk⟩, heq]
      · rw [hJ_r a ha k (not_lt.mp hk), hJ_r b hb k (not_lt.mp hk)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Finset.sum_image hinj]
    refine congrArg norm (Finset.sum_congr rfl fun n _ ↦ ?_)
    exact Finset.prod_congr rfl fun i _ ↦ by simp [truncExpVec_apply]
  let F : (Fin (r₀ + r₁) → Circle) → ℝ := fun z ↦
    ‖∑ n ∈ omegaShell (j + 1) x, ∏ i : Fin (r₀ + r₁),
      (z i : ℂ) ^ (primeExpFinsupp n i.val)‖
  have hF_cont : Continuous F :=
    (continuous_finsetSum _ fun n _ ↦ continuous_pi_primeExp n).norm
  have hF_cont_prod : Continuous (fun p : (Fin r₀ → Circle) × (Fin r₁ → Circle) ↦
      F (Fin.append p.1 p.2)) := by
    refine Continuous.norm (continuous_finsetSum _ fun n _ ↦
      continuous_finsetProd _ fun i _ ↦ ?_)
    exact (continuous_coe_zpow _).comp ((continuous_apply i).comp continuous_fin_append)
  rw [hM1_eq, integral_haarProb_pi_append
    (integrable_of_cont_compact (TauCeti.haarProb (Fin (r₀ + r₁) → Circle)) hF_cont)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_ ?_
  · exact (integrable_of_cont_compact
      ((TauCeti.haarProb (Fin r₀ → Circle)).prod (TauCeti.haarProb (Fin r₁ → Circle)))
      hF_cont_prod).integral_prod_left
  · refine Eventually.of_forall fun z₁ ↦ ?_
    let A : ℕ → ℂ := fun n ↦ ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp n i.val)
    let tailVec : ℕ → Fin r₁ → ℤ := fun n l ↦ primeExpFinsupp n (r₀ + l.val)
    let Γ : Finset (Fin r₁ → ℤ) := (omegaShell (j + 1) x).image tailVec
    let coeff : (Fin r₁ → ℤ) → ℂ := fun γ ↦
      ∑ n ∈ (omegaShell (j + 1) x).filter (fun n ↦ tailVec n = γ), A n
    let S_poly : Fin r₁ → ℂ := fun l ↦
      ∑ b ∈ omegaShell j (x / (nthPrime (r₀ + l.val) : ℝ)),
        ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)
    have hslice_eq : ∀ z₂ : Fin r₁ → Circle,
        F (Fin.append z₁ z₂) = ‖∑ γ ∈ Γ, coeff γ * ∏ l : Fin r₁, (z₂ l : ℂ) ^ (γ l)‖ :=
      fun z₂ ↦ by
        dsimp only [F]
        congr 1
        have h1 : ∀ n ∈ omegaShell (j + 1) x,
            ∏ i : Fin (r₀ + r₁),
                ((Fin.append z₁ z₂ i : Circle) : ℂ) ^ (primeExpFinsupp n i.val) =
              A n * ∏ l : Fin r₁, (z₂ l : ℂ) ^ (tailVec n l) := fun n _ ↦ by
          rw [Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Fin.append_left]; rfl
          · refine Finset.prod_congr rfl fun l _ ↦ ?_
            rw [Fin.append_right]; rfl
        rw [Finset.sum_congr rfl h1,
          ← Finset.sum_fiberwise_of_maps_to (fun n hn ↦ Finset.mem_image_of_mem tailVec hn)]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [(Finset.mem_filter.mp hn).2]
    have hint_eq :
        (∫ z₂ : Fin r₁ → Circle, F (Fin.append z₁ z₂) ∂TauCeti.haarProb (Fin r₁ → Circle)) =
          ∫ z₂ : Fin r₁ → Circle, ‖∑ γ ∈ Γ, coeff γ * ∏ l : Fin r₁, (z₂ l : ℂ) ^ (γ l)‖
            ∂TauCeti.haarProb (Fin r₁ → Circle) :=
      integral_congr_ae (Eventually.of_forall hslice_eq)
    dsimp only
    rw [hint_eq]
    have hΓ_nn : ∀ γ ∈ Γ, ∀ l : Fin r₁, 0 ≤ γ l := by
      intro γ hγ l
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hγ
      exact primeExpFinsupp_nonneg n (r₀ + l.val)
    have hweis := Circle.weissler_pi Γ hΓ_nn coeff
    let basisVec : Fin r₁ → Fin r₁ → ℤ := fun l l' ↦ if l' = l then 1 else 0
    let L_act : Finset (Fin r₁) := Finset.univ.filter fun l ↦ basisVec l ∈ Γ
    have hbasis_inj : Set.InjOn basisVec (L_act : Set (Fin r₁)) := by
      intro l₁ _ l₂ _ heq
      have h1 := congrFun heq l₁
      simp only [basisVec, ↓reduceIte] at h1
      by_contra hne
      have hne' : l₁ ≠ l₂ := hne
      simp [hne'] at h1
    have hsub_sum :
        (2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l‖ ^ 2 ≤
          ∑ γ ∈ Γ, (2 : ℝ)⁻¹ ^ (∑ l : Fin r₁, (γ l).natAbs) * ‖coeff γ‖ ^ 2 := by
      have hcoeff_eq : ∀ l : Fin r₁, coeff (basisVec l) = S_poly l := fun l ↦
        sum_filter_tailVec_eq_omegaShell hx hr₀ hr l z₁
      have hzero_out : ∀ l : Fin r₁, l ∉ L_act → ‖S_poly l‖ ^ 2 = 0 := fun l hl ↦ by
        rw [← hcoeff_eq l]
        have hnot : basisVec l ∉ Γ := fun hmem ↦
          hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hemp : (omegaShell (j + 1) x).filter (fun n ↦ tailVec n = basisVec l) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn htail
          exact hnot (htail ▸ Finset.mem_image_of_mem tailVec hn)
        simp [coeff, hemp]
      have hsum_L : (2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l‖ ^ 2 =
          ∑ l ∈ L_act, (2 : ℝ)⁻¹ ^ (∑ l' : Fin r₁, (basisVec l l').natAbs) *
            ‖coeff (basisVec l)‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ L_act) (fun l _ hl ↦ hzero_out l hl),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdeg : ∑ l' : Fin r₁, (basisVec l l').natAbs = 1 := by
          have hite : ∀ l' : Fin r₁,
              (basisVec l l').natAbs = if l' = l then 1 else 0 := fun l' ↦ by
            by_cases h : l' = l <;> simp [basisVec, h]
          simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hdeg, pow_one, hcoeff_eq l]
      rw [hsum_L, ← Finset.sum_image
        (f := fun γ : Fin r₁ → ℤ ↦ (2 : ℝ)⁻¹ ^ (∑ l' : Fin r₁, (γ l').natAbs) * ‖coeff γ‖ ^ 2)
        hbasis_inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun l hl ↦ (Finset.mem_filter.mp hl).2)
        fun _ _ _ ↦ by positivity
    exact (Real.sqrt_le_sqrt hsub_sum).trans hweis

end SteinhausMultiplicative

end

end
