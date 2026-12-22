/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.ApproximationSharpness

import PaperLib.Geometry.RetractRational.CurveIndeterminacy
import PaperLib.Geometry.RetractRational.CurveJetApprox
import PaperLib.Geometry.RetractRational.RealHironakaCompactification
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Real Smooth Compactification, Resolution of Regular Maps, and Curve Approximation Pillars

Interfaces and pillar theorems for real algebraic resolution of singularities and regular
approximation on curves into rational varieties:

1. **Hironaka's real smooth affine compactification**
   (`MvPolynomial.hironaka_realSmoothCompactification`; Hironaka 1964, *Ann. of Math.* (2) 79,
   109–326, Main Theorem I; Bochnak–Coste–Roy 1998, Theorem 3.4.4; Mangolte 2020, Theorem 2.8.3):
   proved via `RealHironakaCompactification` from the scheme-theoretic characteristic-zero strong
   resolution pillar `AlgebraicGeometry.hironaka_strongResolution`.
2. **Hironaka's real resolution of indeterminacies of regular maps**
   (`MvPolynomial.hironaka_realRegularMapResolution`; Hironaka 1964, *Ann. of Math.* (2) 79,
   109–326, Main Theorem II; Mangolte 2020, Theorem 2.8.5):
   proved via `RealHironakaCompactification` from the scheme-theoretic characteristic-zero log
   resolution pillar `AlgebraicGeometry.hironaka_embeddedLogPrincipalization`.
3. **Bochnak–Kucharz rational curve approximation**
   (`MvPolynomial.bochnakKucharz_rationalCurveApprox`; Bochnak–Kucharz 1999, *Math. Ann.* 314(4),
   601–612, Theorem 1.1): proved under standard Lean axioms via `CurveJetApprox`, establishing that
   every continuous map from a compact nonsingular real affine curve of local Krull dimension at
   most `1` into a compact nonsingular rational real affine variety can be uniformly approximated
   by regular maps.

## Main declarations

- `MvPolynomial.hironaka_realSmoothCompactification`
- `MvPolynomial.hironaka_realRegularMapResolution`
- `MvPolynomial.bochnakKucharz_rationalCurveApprox`
- `MvPolynomial.IsRetractRational.exists_compact_nonsingular_compactification`
- `MvPolynomial.hironaka_exists_rational_compactification_extension`
- `MvPolynomial.bochnakKucharz_mem_closure_regularMap`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-- **Hironaka's real smooth affine compactification** (Hironaka 1964, *Ann. of Math.* (2) 79,
109–326, Main Theorem I; Bochnak–Coste–Roy 1998, Theorem 3.4.4; Mangolte 2020, Theorem 2.8.3): for
a finite index type `σ` and a nonsingular Zariski-irreducible real algebraic set `Y : Set (σ → ℝ)`,
there exist `m : ℕ`, a compact nonsingular Zariski-irreducible real algebraic set
`Ybar : Set (Fin m → ℝ)`, and a nonempty Zariski-open subset `U_Y` of `Ybar` such that `Y` and `U_Y`
are biregularly isomorphic. Derived from `AlgebraicGeometry.hironaka_strongResolution` via
`MvPolynomial.realSmoothCompactification_of_isNonsingular`. -/
@[megatheorem_corollary]
theorem hironaka_realSmoothCompactification
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y) :
    ∃ (m : ℕ) (Ybar U_Y : Set (Fin m → ℝ)),
      IsAlgebraicSet ℝ Ybar ∧ IsCompact Ybar ∧ IsNonsingular ℝ Ybar ∧
        IsZariskiIrreducible Ybar ∧ IsZariskiOpenIn U_Y Ybar ∧ U_Y.Nonempty ∧
        AreBiregularlyIsomorphic Y U_Y :=
  realSmoothCompactification_of_isNonsingular hY hYirr hYns

/-- **Hironaka's real resolution of indeterminacies of regular maps** (Hironaka 1964,
*Ann. of Math.* (2) 79, 109–326, Main Theorem II; Mangolte 2020, Theorem 2.8.5): let `τ` be a
finite index type, let `V : Set (Fin n → ℝ)` be a nonempty Zariski-open subset of `Set.univ`, let
`Ybar : Set (τ → ℝ)` be a compact nonsingular real algebraic set, and let `r : V → Ybar` be a
regular map. There exist `m : ℕ`, a compact nonsingular rational variety `Z : Set (Fin m → ℝ)`, a
Zariski-open subset `W` of `Z`, a bijection `e : V ≃ W` regular in both directions, and a global
regular map `R : Z → Ybar` such that `R (Set.inclusion hW.subset (e v)) = r v` for every `v : V`.
Derived from `AlgebraicGeometry.hironaka_embeddedLogPrincipalization` via
`MvPolynomial.realRegularMapResolution_of_isCompact`. -/
@[megatheorem_corollary]
theorem hironaka_realRegularMapResolution
    {τ : Type*} [Finite τ] {n : ℕ} {V : Set (Fin n → ℝ)} {Ybar : Set (τ → ℝ)}
    (hV : IsZariskiOpenIn V Set.univ) (hVne : V.Nonempty)
    (_hYbar : IsAlgebraicSet ℝ Ybar) (hYcomp : IsCompact Ybar) (_hYns : IsNonsingular ℝ Ybar)
    {r : V → Ybar} (hr : IsRegularMap r) :
    ∃ (m : ℕ) (Z W : Set (Fin m → ℝ)) (hW : IsZariskiOpenIn W Z) (e : V ≃ W) (R : Z → Ybar),
      IsRationalVariety Z ∧ IsCompact Z ∧ IsNonsingular ℝ Z ∧
        IsRegularMap e ∧ IsRegularMap e.symm ∧
        IsRegularMap R ∧ ∀ v : V, R (Set.inclusion hW.subset (e v)) = r v :=
  realRegularMapResolution_of_isCompact hV hVne hYcomp hr

section RationalCurveApproxHelpers

open Filter Function Set Topology

private noncomputable def homogenizeAtZero {n : ℕ} (D : ℕ)
    (Q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ m ∈ Q.support,
    C (Q.coeff m) * X 0 ^ (D - ∑ i : Fin n, m i) * ∏ i : Fin n, X i.succ ^ m i

private theorem eval_homogenizeAtZero {n : ℕ} {D : ℕ} {Q : MvPolynomial (Fin n) ℝ}
    (hdeg : Q.totalDegree ≤ D) {y : Fin (n + 1) → ℝ} (hy0 : y 0 ≠ 0) :
    eval y (homogenizeAtZero D Q) =
      y 0 ^ D * eval (fun i : Fin n ↦ y i.succ / y 0) Q := by
  rw [homogenizeAtZero, map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : (m.sum fun _ e ↦ e) = ∑ i : Fin n, m i :=
    Finsupp.sum_fintype m _ fun _ ↦ rfl
  have hm_le : (∑ i : Fin n, m i) ≤ D := by
    rw [← hm_sum]
    exact (Finset.le_sup hm).trans hdeg
  have hprod_supp : (∏ x ∈ m.support, (y x.succ / y 0) ^ m x) =
      ∏ i : Fin n, (y i.succ / y 0) ^ m i := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_supp]
  simp only [map_mul, map_pow, map_prod, eval_C, eval_X]
  have hpow_split : y 0 ^ D = y 0 ^ (D - ∑ i : Fin n, m i) * ∏ i : Fin n, y 0 ^ m i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hm_le]
  have hprod_cancel : (∏ i : Fin n, y 0 ^ m i) * (∏ i : Fin n, (y i.succ / y 0) ^ m i) =
      ∏ i : Fin n, y i.succ ^ m i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, mul_div_cancel₀ _ hy0]
  calc
    Q.coeff m * y 0 ^ (D - ∑ i : Fin n, m i) * ∏ i : Fin n, y i.succ ^ m i
      = Q.coeff m * y 0 ^ (D - ∑ i : Fin n, m i) *
          ((∏ i : Fin n, y 0 ^ m i) * ∏ i : Fin n, (y i.succ / y 0) ^ m i) := by
            rw [hprod_cancel]
    _ = y 0 ^ (D - ∑ i : Fin n, m i) * (∏ i : Fin n, y 0 ^ m i) *
          (Q.coeff m * ∏ i : Fin n, (y i.succ / y 0) ^ m i) := by ring
    _ = y 0 ^ D * (Q.coeff m * ∏ i : Fin n, (y i.succ / y 0) ^ m i) := by
          rw [← hpow_split]

private theorem exists_mvPolynomial_lipschitz_sum {ι : Type*} [Fintype ι]
    (F : MvPolynomial ι ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ι → ℝ,
      (∀ i : ι, |u i| ≤ B) → (∀ i : ι, |v i| ≤ B) →
        |eval u F - eval v F| ≤ L * ∑ i : ι, |u i - v i| := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Lp, hLp, hp_lip⟩ := hp
    obtain ⟨Lq, hLq, hq_lip⟩ := hq
    refine ⟨Lp + Lq, add_nonneg hLp hLq, fun u v hu hv ↦ ?_⟩
    calc
      |eval u (p + q) - eval v (p + q)|
        = |(eval u p - eval v p) + (eval u q - eval v q)| := by
            rw [map_add, map_add]
            ring_nf
      _ ≤ |eval u p - eval v p| + |eval u q - eval v q| := abs_add_le _ _
      _ ≤ Lp * (∑ i : ι, |u i - v i|) + Lq * (∑ i : ι, |u i - v i|) :=
            add_le_add (hp_lip u v hu hv) (hq_lip u v hu hv)
      _ = (Lp + Lq) * ∑ i : ι, |u i - v i| := by ring
  | mul_X p j hp =>
    obtain ⟨Lp, hLp, hp_lip⟩ := hp
    let box : Set (ι → ℝ) := Metric.closedBall 0 B
    have hbox_comp : IsCompact box := ProperSpace.isCompact_closedBall 0 B
    obtain ⟨Cp₀, hCp₀⟩ := hbox_comp.exists_bound_of_continuousOn (continuous_eval p).continuousOn
    let Cp : ℝ := max 0 Cp₀
    have hCp_nonneg : 0 ≤ Cp := le_max_left 0 Cp₀
    refine ⟨Lp * B + Cp, by positivity, fun u v hu hv ↦ ?_⟩
    have hv_box : v ∈ box := by
      rw [Metric.mem_closedBall, dist_pi_le_iff hB]
      intro i
      simpa [Real.dist_eq] using hv i
    have hvp_le : |eval v p| ≤ Cp :=
      (hCp₀ v hv_box).trans (le_max_right 0 Cp₀)
    have hj_le : |u j - v j| ≤ ∑ i : ι, |u i - v i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (u i - v i)) (Finset.mem_univ j)
    calc
      |eval u (p * X j) - eval v (p * X j)|
        = |(eval u p - eval v p) * u j + eval v p * (u j - v j)| := by
            simp only [map_mul, eval_X]
            ring_nf
      _ ≤ |(eval u p - eval v p) * u j| + |eval v p * (u j - v j)| := abs_add_le _ _
      _ = |eval u p - eval v p| * |u j| + |eval v p| * |u j - v j| := by rw [abs_mul, abs_mul]
      _ ≤ (Lp * ∑ i : ι, |u i - v i|) * B + Cp * (∑ i : ι, |u i - v i|) :=
            add_le_add
              (mul_le_mul (hp_lip u v hu hv) (hu j) (abs_nonneg _)
                (mul_nonneg hLp (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)))
              (mul_le_mul hvp_le hj_le (abs_nonneg _) hCp_nonneg)
      _ = (Lp * B + Cp) * ∑ i : ι, |u i - v i| := by ring

private theorem exists_pow_mul_unit_of_punctured_ne_zero {γ : ℝ → ℝ} {r₀ : ℝ}
    (hγ : AnalyticAt ℝ γ 0) (hr₀ : 0 < r₀)
    (hne : ∀ s : ℝ, s ≠ 0 → |s| < r₀ → γ s ≠ 0) :
    ∃ (m : ℕ) (u : ℝ → ℝ) (r₁ c : ℝ),
      0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < c ∧
      (∀ s : ℝ, |s| < r₁ → γ s = s ^ m * u s ∧ c ≤ |u s|) := by
  obtain ⟨p, hp⟩ := hγ
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hloc0 : ∀ᶠ s : ℝ in 𝓝 0, γ s = 0 := (hp.locally_zero_iff).mpr hp0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hloc0
    let s₁ : ℝ := min (δ / 2) (r₀ / 2)
    have hs₁_pos : 0 < s₁ := lt_min (half_pos hδ_pos) (half_pos hr₀)
    have hs₁_δ : dist s₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hs₁_r₀ : |s₁| < r₀ := by
      rw [abs_of_pos hs₁_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr₀)
    exact hne s₁ (ne_of_gt hs₁_pos) hs₁_r₀ (hδ hs₁_δ)
  let m : ℕ := p.order
  let u : ℝ → ℝ := (swap dslope 0)^[m] γ
  have hu_an : AnalyticAt ℝ u 0 := ⟨_, hp.has_fpower_series_iterate_dslope_fslope m⟩
  have hu0_ne : u 0 ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  let c : ℝ := |u 0| / 2
  have hc_pos : 0 < c := half_pos (abs_pos.mpr hu0_ne)
  have hu_ev : ∀ᶠ s : ℝ in 𝓝 0, c < |u s| :=
    hu_an.continuousAt.abs.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (half_lt_self (abs_pos.mpr hu0_ne)))
  obtain ⟨r_c, hr_c_pos, hr_c⟩ := Metric.eventually_nhds_iff.mp hu_ev
  let r₁ : ℝ := min r₀ r_c
  refine ⟨m, u, r₁, c, lt_min hr₀ hr_c_pos, min_le_left _ _, hc_pos, fun s hs ↦ ⟨?_, ?_⟩⟩
  · simpa [m, u, sub_zero, smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope s
  · have hs_c : dist s 0 < r_c :=
      (by simpa [Real.dist_eq] using hs : dist s 0 < r₁).trans_le (min_le_right _ _)
    exact (hr_c hs_c).le

private theorem eval_aeval_poly_vec {σ ι : Type*} (P : ι → MvPolynomial σ ℝ)
    (F : MvPolynomial ι ℝ) (z : σ → ℝ) :
    eval z (MvPolynomial.aeval P F) = eval (fun k ↦ eval z (P k)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem finset_fold_min_pos {α : Type*} (s : Finset α) (init : ℝ)
    (f : α → ℝ) (h0 : 0 < init) (hf : ∀ a ∈ s, 0 < f a) :
    0 < s.fold min init f ∧ s.fold min init f ≤ init ∧ ∀ a ∈ s, s.fold min init f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨h0, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a t ha ih =>
    have h_ih := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    simp only [Finset.fold_insert ha]
    refine ⟨lt_min (hf a (Finset.mem_insert_self a t)) h_ih.1,
      (min_le_right _ _).trans h_ih.2.1, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h_ih.2.2 x hxt)

private theorem abs_ne_zero_of_approx {a b c Δ : ℝ}
    (hc : 0 < c) (hb : c ≤ |b|) (hab : |a - b| ≤ Δ) (hΔ : Δ ≤ c / 2) :
    c / 2 ≤ |a| ∧ a ≠ 0 := by
  have htri : |b| ≤ |a - b| + |a| := by
    calc
      |b| = |(b - a) + a| := by ring_nf
      _ ≤ |b - a| + |a| := abs_add_le _ _
      _ = |a - b| + |a| := by rw [abs_sub_comm]
  have hlo : c / 2 ≤ |a| := by linarith
  have hpos : 0 < |a| := lt_of_lt_of_le (half_pos hc) hlo
  exact ⟨hlo, abs_pos.mp hpos⟩

private theorem abs_div_sub_of_approx {numP numF denP denF hVal B_h c Δ : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B_h) (hval_le : |hVal| ≤ B_h) (hrel : numF = hVal * denF)
    (hden_lo : c ≤ |denF|) (hnum_err : |numP - numF| ≤ Δ) (hden_err : |denP - denF| ≤ Δ)
    (hΔ : Δ ≤ c / 2) :
    |numP / denP - hVal| ≤ ((1 + B_h) * Δ) / (c / 2) := by
  have hΔ_nn : 0 ≤ Δ := (abs_nonneg _).trans hnum_err
  obtain ⟨hdenP_lo, hdenP_ne⟩ := abs_ne_zero_of_approx hc hden_lo hden_err hΔ
  have hdiff_eq : numP / denP - hVal =
      ((numP - numF) - hVal * (denP - denF)) / denP := by
    rw [div_sub' hdenP_ne]
    congr 1
    linarith
  have hnum_comb : |(numP - numF) - hVal * (denP - denF)| ≤ (1 + B_h) * Δ := by
    calc
      |(numP - numF) - hVal * (denP - denF)|
        ≤ |numP - numF| + |hVal * (denP - denF)| := abs_sub _ _
      _ = |numP - numF| + |hVal| * |denP - denF| := by rw [abs_mul]
      _ ≤ Δ + B_h * Δ :=
        add_le_add hnum_err (mul_le_mul hval_le hden_err (abs_nonneg _) hB)
      _ = (1 + B_h) * Δ := by ring
  rw [hdiff_eq, abs_div]
  exact div_le_div₀ (mul_nonneg (by positivity) hΔ_nn) hnum_comb (half_pos hc) hdenP_lo

end RationalCurveApproxHelpers

/-- **Bochnak–Kucharz regular approximation on curves into rational varieties** (Bochnak–Kucharz
1999, *Math. Ann.* 314(4), 601–612, Theorem 1.1): let `σ` and `ρ` be finite index types, let
`X : Set (σ → ℝ)` be a compact nonsingular real algebraic set of local Krull dimension
`localKrullDim ℝ X x ≤ 1` at every `x : X`, and let `Z : Set (ρ → ℝ)` be a compact nonsingular
rational variety. For every continuous map `g : C(X, Z)` and every `ε > 0`, there exists a regular
map `g' : X → Z` such that `dist (g' x) (g x) < ε` for all `x : X`. -/
theorem bochnakKucharz_rationalCurveApprox
    {σ ρ : Type*} [Finite σ] [Fintype ρ] {X : Set (σ → ℝ)} {Z : Set (ρ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hZ : IsRationalVariety Z) (hZcomp : IsCompact Z) (hZns : IsNonsingular ℝ Z)
    (g : C(X, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : X → Z, IsRegularMap g' ∧ ∀ x : X, dist (g' x) (g x) < ε := by
  classical
  cases nonempty_fintype σ
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨fun x ↦ x.property.elim, fun _ x ↦ x.property.elim, fun x ↦ x.property.elim⟩
  open Filter Function Set Topology in
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  obtain ⟨hZ_alg, hZ_irr, n, U_Z, V, hUZ_open, hUZ_ne, hV_open, _, hUV_iso⟩ :=
    isRationalVariety_iff.mp hZ
  obtain ⟨φ_map, ψ_map, hφ_reg, hψ_reg, hψφ, _⟩ := hUV_iso
  have hψφ_pt : ∀ u : U_Z, ψ_map (φ_map u) = u := congrFun hψφ
  obtain ⟨P_V, hV_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hV_open
  obtain ⟨C_num, D_den, hD_ne, hφ_eq⟩ := hφ_reg.exists_common_denominator
  obtain ⟨A_num, B_den, hB_ne, hψ_eq⟩ := hψ_reg.exists_common_denominator
  obtain ⟨W, h, hW_open, hXW, hh_an, hhZ, hh_dist, hh_meet⟩ :=
    hXns.exists_analyticOnNhd_approx_meeting_zariskiOpen hX hXcomp hZ_alg hZ_irr hZcomp hZns
      hUZ_open hUZ_ne g (half_pos hε)
  have hhX_Z : ∀ x : X, h x.val ∈ Z := fun x ↦ hhZ x.val (hXW x.property)
  have hS_fin_set : Set.Finite {x : X | h x.val ∉ U_Z} :=
    finite_compl_preimage_zariskiOpen_curve hX hXcomp hXns hXdim hUZ_open hW_open hXW hh_an
      hhX_Z hh_meet
  let S_fin : Finset X := hS_fin_set.toFinset
  have hmem_S_iff : ∀ x : X, x ∈ S_fin ↔ h x.val ∉ U_Z := fun x ↦ hS_fin_set.mem_toFinset
  have hUZ_pre_dense : Dense {x : X | h x.val ∈ U_Z} :=
    (isOpen_and_dense_preimage_zariskiOpen_curve hX hXns hXdim hUZ_open hW_open hXW hh_an
      hhX_Z hh_meet).2
  have hS_dim : ∀ p ∈ S_fin, localKrullDim ℝ X p = 1 := fun p hp ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hXdim p) with hdim0 | hdim1
    · have hopen_p := (hXns p).isOpen_singleton_of_localKrullDim_eq_zero hX hdim0
      obtain ⟨y, hy_cc, hy_UZ⟩ := hh_meet p
      have hclop_p : IsClopen ({p} : Set X) := ⟨isClosed_singleton, hopen_p⟩
      have hsub_p : connectedComponent p ⊆ ({p} : Set X) :=
        hclop_p.connectedComponent_subset (Set.mem_singleton p)
      have hyp : y = p := Set.mem_singleton_iff.mp (hsub_p (hy_cc ▸ mem_connectedComponent))
      exact False.elim ((hmem_S_iff p).mp hp (hyp ▸ hy_UZ))
    · exact hdim1
  let f_coord : Fin (n + 1) → (σ → ℝ) → ℝ :=
    Fin.cases (fun z ↦ eval (h z) D_den) (fun i z ↦ eval (h z) (C_num i))
  let f : (σ → ℝ) → (Fin (n + 1) → ℝ) := fun z k ↦ f_coord k z
  have hf_coord_an : ∀ k : Fin (n + 1), AnalyticOnNhd ℝ (f_coord k) W :=
    Fin.cases
      (fun w hw ↦ (AnalyticOnNhd.eval_mvPolynomial D_den (h w) (Set.mem_univ _)).comp
        (hh_an w hw))
      (fun i w hw ↦ (AnalyticOnNhd.eval_mvPolynomial (C_num i) (h w) (Set.mem_univ _)).comp
        (hh_an w hw))
  have hf_an : AnalyticOnNhd ℝ f W := fun w hw ↦ by
    choose p_s hp_s using fun k : Fin (n + 1) ↦ hf_coord_an k w hw
    exact ⟨FormalMultilinearSeries.pi p_s, HasFPowerSeriesAt.pi hp_s⟩
  let D_V : ℕ := P_V.totalDegree
  let D_deg : ℕ := max B_den.totalDegree (Finset.univ.sup fun j : ρ ↦ (A_num j).totalDegree)
  let H_V : MvPolynomial (Fin (n + 1)) ℝ := homogenizeAtZero D_V P_V
  let H_B : MvPolynomial (Fin (n + 1)) ℝ := homogenizeAtZero D_deg B_den
  let H_A : ρ → MvPolynomial (Fin (n + 1)) ℝ := fun j ↦ homogenizeAtZero D_deg (A_num j)
  have hf_on_UZ : ∀ w : σ → ℝ, h w ∈ U_Z →
      f w 0 ≠ 0 ∧ eval (f w) H_V ≠ 0 ∧ eval (f w) H_B ≠ 0 ∧
      ∀ j : ρ, eval (f w) (H_A j) = h w j * eval (f w) H_B := fun w hzU ↦ by
    let u : U_Z := ⟨h w, hzU⟩
    have hf0 : f w 0 ≠ 0 := hD_ne u
    have hdiv_eq : (fun i : Fin n ↦ f w i.succ / f w 0) = (φ_map u).val :=
      funext fun i ↦ (hφ_eq u i).symm
    have hφ_V : eval (φ_map u).val P_V ≠ 0 := by
      have hm : (φ_map u).val ∈ {v ∈ (Set.univ : Set (Fin n → ℝ)) | eval v P_V ≠ 0} :=
        hV_eq ▸ (φ_map u).property
      exact hm.2
    have hHV : eval (f w) H_V ≠ 0 := by
      rw [eval_homogenizeAtZero le_rfl hf0, hdiv_eq]
      exact mul_ne_zero (pow_ne_zero D_V hf0) hφ_V
    have hHB_eq : eval (f w) H_B = f w 0 ^ D_deg * eval (φ_map u).val B_den := by
      rw [eval_homogenizeAtZero (le_max_left _ _) hf0, hdiv_eq]
    have hHB : eval (f w) H_B ≠ 0 := by
      rw [hHB_eq]
      exact mul_ne_zero (pow_ne_zero D_deg hf0) (hB_ne (φ_map u))
    refine ⟨hf0, hHV, hHB, fun j ↦ ?_⟩
    have hdeg_Aj : (A_num j).totalDegree ≤ D_deg :=
      (Finset.le_sup (f := fun l : ρ ↦ (A_num l).totalDegree) (Finset.mem_univ j)).trans
        (le_max_right _ _)
    have hHA_eq : eval (f w) (H_A j) = f w 0 ^ D_deg * eval (φ_map u).val (A_num j) := by
      rw [eval_homogenizeAtZero hdeg_Aj hf0, hdiv_eq]
    have hψ_j : h w j = eval (φ_map u).val (A_num j) / eval (φ_map u).val B_den := by
      have h1 := hψ_eq (φ_map u) j
      rw [hψφ_pt u] at h1
      exact h1
    rw [hHA_eq, hHB_eq, hψ_j]
    have hB_u : eval (φ_map u).val B_den ≠ 0 := hB_ne (φ_map u)
    calc
      f w 0 ^ D_deg * eval (φ_map u).val (A_num j)
        = f w 0 ^ D_deg *
            ((eval (φ_map u).val (A_num j) / eval (φ_map u).val B_den) *
              eval (φ_map u).val B_den) := by
          rw [div_mul_cancel₀ _ hB_u]
      _ = eval (φ_map u).val (A_num j) / eval (φ_map u).val B_den *
            (f w 0 ^ D_deg * eval (φ_map u).val B_den) := by ring
  have hh_cont_X : Continuous (fun x : X ↦ h x.val) :=
    hh_an.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ hXW x.property
  have hf_cont_X : Continuous (fun x : X ↦ f x.val) :=
    hf_an.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ hXW x.property
  have hf_rel_all : ∀ (x : X) (j : ρ), eval (f x.val) (H_A j) = h x.val j * eval (f x.val) H_B :=
    fun x j ↦ by
      let eqSet : Set X := {y : X | eval (f y.val) (H_A j) = h y.val j * eval (f y.val) H_B}
      have heq_closed : IsClosed eqSet :=
        isClosed_eq ((continuous_eval (H_A j)).comp hf_cont_X)
          (((continuous_apply j).comp hh_cont_X).mul ((continuous_eval H_B).comp hf_cont_X))
      have hsub : {y : X | h y.val ∈ U_Z} ⊆ eqSet := fun y hyU ↦ (hf_on_UZ y.val hyU).2.2.2 j
      have hcl := heq_closed.closure_subset_iff.mpr hsub
      rw [hUZ_pre_dense.closure_eq] at hcl
      exact hcl (Set.mem_univ x)
  choose r_p U_p α_p ψ_p u_p c_lo C_hi hr_pos hUp_open hp_Up hc_lo hC_hi hα_0
    hψ_an hψ_0 hψ_spec hψ_quad using fun p : S_fin ↦
      (hXns p.val).exists_linear_uniformizer_curve_chart hX hW_open hXW (hS_dim p.val p.property)
  have hex_isol : ∀ p : S_fin, ∃ r_is : ℝ,
      0 < r_is ∧ r_is ≤ r_p p ∧ ∀ s : ℝ, s ≠ 0 → |s| < r_is → h (ψ_p p s) ∈ U_Z := fun p ↦ by
    let O_p : Set X := U_p p \ ↑(S_fin.erase p.val)
    have hOp_open : IsOpen O_p := (hUp_open p).sdiff (S_fin.erase p.val).finite_toSet.isClosed
    have hp_Op : p.val ∈ O_p := ⟨hp_Up p, fun hm ↦ Finset.notMem_erase p.val S_fin hm⟩
    let O_pre : Set (Metric.ball (0 : ℝ) (r_p p)) :=
      {s | (α_p p s).val ∈ O_p}
    have hOpre_open : IsOpen O_pre :=
      hOp_open.preimage (continuous_subtypeVal.comp (α_p p).continuous)
    let zero_pt : Metric.ball (0 : ℝ) (r_p p) := ⟨0, Metric.mem_ball_self (hr_pos p)⟩
    have h0_Opre : zero_pt ∈ O_pre := by
      change (α_p p zero_pt).val ∈ O_p
      rwa [hα_0 p]
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hOpre_open zero_pt h0_Opre
    let r_is : ℝ := min (r_p p) r₀
    refine ⟨r_is, lt_min (hr_pos p) hr₀_pos, min_le_left _ _, fun s hs_ne hs_lt ↦ ?_⟩
    have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p p) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs_lt.trans_le (min_le_left _ _)
    let s_pt : Metric.ball (0 : ℝ) (r_p p) := ⟨s, hs_rp⟩
    have hs_Opre : s_pt ∈ O_pre := by
      refine hr₀_ball (Metric.mem_ball.mpr ?_)
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
      exact hs_lt.trans_le (min_le_right _ _)
    have hy_not_er : (α_p p s_pt).val ∉ S_fin.erase p.val := hs_Opre.2
    have hy_ne_p : (α_p p s_pt).val ≠ p.val := by
      intro heq
      have hα_eq : α_p p s_pt = α_p p ⟨0, Metric.mem_ball_self (hr_pos p)⟩ :=
        Subtype.ext (heq.trans (hα_0 p).symm)
      exact hs_ne (congrArg Subtype.val ((α_p p).injective hα_eq))
    have hy_not_S : (α_p p s_pt).val ∉ S_fin := fun hm ↦
      hy_not_er (Finset.mem_erase.mpr ⟨hy_ne_p, hm⟩)
    have hy_UZ : h (α_p p s_pt).val.val ∈ U_Z := by
      by_contra hnot
      exact hy_not_S ((hmem_S_iff _).mpr hnot)
    rwa [(hψ_spec p s_pt).1]
  choose r_isol hr_isol_pos hr_isol_le hr_isol_UZ using hex_isol
  have hfψ_an : ∀ p : S_fin, AnalyticAt ℝ (fun s ↦ f (ψ_p p s)) 0 := fun p ↦ by
    have h0W : ψ_p p 0 ∈ W := (hψ_0 p).symm ▸ hXW p.val.property
    exact (hf_an (ψ_p p 0) h0W).comp (hψ_an p 0 (Metric.mem_ball_self (hr_pos p)))
  choose m_D _ r_D c_D hr_D_pos hr_D_le hc_D_pos hm_D_spec using fun p : S_fin ↦
    exists_pow_mul_unit_of_punctured_ne_zero
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0).analyticAt _).comp
        (hfψ_an p))
      (hr_isol_pos p) (fun s hs0 hs ↦ (hf_on_UZ (ψ_p p s) (hr_isol_UZ p s hs0 hs)).1)
  choose m_V _ r_V c_V hr_V_pos hr_V_le hc_V_pos hm_V_spec using fun p : S_fin ↦
    exists_pow_mul_unit_of_punctured_ne_zero
      ((AnalyticOnNhd.eval_mvPolynomial H_V _ (Set.mem_univ _)).comp (hfψ_an p))
      (hr_isol_pos p) (fun s hs0 hs ↦ (hf_on_UZ (ψ_p p s) (hr_isol_UZ p s hs0 hs)).2.1)
  choose μ_B _ r_B c_B hr_B_pos hr_B_le hc_B_pos hμ_B_spec using fun p : S_fin ↦
    exists_pow_mul_unit_of_punctured_ne_zero
      ((AnalyticOnNhd.eval_mvPolynomial H_B _ (Set.mem_univ _)).comp (hfψ_an p))
      (hr_isol_pos p) (fun s hs0 hs ↦ (hf_on_UZ (ψ_p p s) (hr_isol_UZ p s hs0 hs)).2.2.1)
  let M : ℕ := 1 + S_fin.attach.sup fun p ↦ max (m_D p) (max (m_V p) (μ_B p))
  have hM_one : 1 ≤ M := Nat.le_add_right 1 _
  have hm_orders : ∀ p : S_fin, m_D p ≤ 2 * M ∧ m_V p ≤ 2 * M ∧ μ_B p + 1 ≤ 2 * M := fun p ↦ by
    have hsup : max (m_D p) (max (m_V p) (μ_B p)) ≤
        S_fin.attach.sup fun q ↦ max (m_D q) (max (m_V q) (μ_B q)) :=
      Finset.le_sup (f := fun q : S_fin ↦ max (m_D q) (max (m_V q) (μ_B q)))
        (Finset.mem_attach S_fin p)
    have h1 : m_D p ≤ max (m_D p) (max (m_V p) (μ_B p)) := le_max_left _ _
    have h2 : m_V p ≤ max (m_D p) (max (m_V p) (μ_B p)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : μ_B p ≤ max (m_D p) (max (m_V p) (μ_B p)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [M]
    omega
  let q_poly : (σ → ℝ) → MvPolynomial σ ℝ := fun z ↦
    ∑ i : σ, (MvPolynomial.X i - C (z i)) ^ 2
  let Q_S : MvPolynomial σ ℝ := ∏ q ∈ S_fin, q_poly q.val ^ M
  have hQS_nn : ∀ z : σ → ℝ, 0 ≤ eval z Q_S := fun z ↦ by
    simp only [Q_S, q_poly, map_prod, map_pow, map_sum, map_sub, eval_X, eval_C]
    exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) M
  obtain ⟨Bf₀, hBf₀⟩ := hXcomp.exists_bound_of_continuousOn (hf_an.continuousOn.mono hXW)
  let B_f : ℝ := max 1 Bf₀
  have hBf_pos : 0 < B_f := lt_of_lt_of_le zero_lt_one (le_max_left 1 Bf₀)
  have hBf_bound : ∀ (x : X) (k : Fin (n + 1)), |f x.val k| ≤ B_f := fun x k ↦
    (norm_le_pi_norm (f x.val) k).trans ((hBf₀ x.val x.property).trans (le_max_right 1 Bf₀))
  obtain ⟨Bh₀, hBh₀⟩ := hXcomp.exists_bound_of_continuousOn (hh_an.continuousOn.mono hXW)
  let B_h : ℝ := max 1 Bh₀
  have hBh_pos : 0 < B_h := lt_of_lt_of_le zero_lt_one (le_max_left 1 Bh₀)
  have hBh_bound : ∀ (x : X) (j : ρ), |h x.val j| ≤ B_h := fun x j ↦
    (norm_le_pi_norm (h x.val) j).trans ((hBh₀ x.val x.property).trans (le_max_right 1 Bh₀))
  obtain ⟨BQS₀, hBQS₀⟩ := hXcomp.exists_bound_of_continuousOn (continuous_eval Q_S).continuousOn
  let B_QS : ℝ := max 1 BQS₀
  have hBQS_pos : 0 < B_QS := lt_of_lt_of_le zero_lt_one (le_max_left 1 BQS₀)
  have hBQS_bound : ∀ x : X, eval x.val Q_S ≤ B_QS := fun x ↦
    (le_abs_self _).trans ((hBQS₀ x.val x.property).trans (le_max_right 1 BQS₀))
  let B_box : ℝ := B_f + B_QS
  have hBbox_nn : 0 ≤ B_box := add_nonneg hBf_pos.le hBQS_pos.le
  obtain ⟨L_V, hLV_nn, hLV_lip⟩ := exists_mvPolynomial_lipschitz_sum H_V hBbox_nn
  obtain ⟨L_B, hLB_nn, hLB_lip⟩ := exists_mvPolynomial_lipschitz_sum H_B hBbox_nn
  choose L_A hLA_nn hLA_lip using fun j : ρ ↦ exists_mvPolynomial_lipschitz_sum (H_A j) hBbox_nn
  let L_lip : ℝ := ((n + 1 : ℕ) : ℝ) * (1 + L_V + L_B + ∑ j : ρ, L_A j)
  have hLlip_pos : 0 < L_lip := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ j : ρ, L_A j := Finset.sum_nonneg fun j _ ↦ hLA_nn j
    exact mul_pos hn_pos (by linarith)
  have hlip_all : ∀ (u v : Fin (n + 1) → ℝ) (E : ℝ),
      0 ≤ E → (∀ k, |u k| ≤ B_box) → (∀ k, |v k| ≤ B_box) → (∀ k, |u k - v k| ≤ E) →
      |u 0 - v 0| ≤ L_lip * E ∧
      |eval u H_V - eval v H_V| ≤ L_lip * E ∧
      |eval u H_B - eval v H_B| ≤ L_lip * E ∧
      ∀ j : ρ, |eval u (H_A j) - eval v (H_A j)| ≤ L_lip * E :=
    fun u v E hE hu hv huv ↦ by
      have hsum_E : ∑ k : Fin (n + 1), |u k - v k| ≤ ((n + 1 : ℕ) : ℝ) * E := by
        calc
          ∑ k : Fin (n + 1), |u k - v k| ≤ ∑ _k : Fin (n + 1), E :=
            Finset.sum_le_sum fun k _ ↦ huv k
          _ = ((n + 1 : ℕ) : ℝ) * E := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsum_LA_nn : 0 ≤ ∑ l : ρ, L_A l := Finset.sum_nonneg fun l _ ↦ hLA_nn l
      have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      have hnE_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * E := mul_nonneg (by positivity) hE
      have h1_le_L : 1 ≤ L_lip := by
        have hfac : 1 ≤ 1 + L_V + L_B + ∑ l : ρ, L_A l := by linarith
        nlinarith
      refine ⟨(huv 0).trans (by nlinarith), ?_, ?_, fun j ↦ ?_⟩
      · have hLV_le : L_V ≤ 1 + L_V + L_B + ∑ l : ρ, L_A l := by linarith
        calc
          |eval u H_V - eval v H_V| ≤ L_V * ∑ k, |u k - v k| := hLV_lip u v hu hv
          _ ≤ L_V * (((n + 1 : ℕ) : ℝ) * E) := mul_le_mul_of_nonneg_left hsum_E hLV_nn
          _ = (((n + 1 : ℕ) : ℝ) * E) * L_V := by ring
          _ ≤ (((n + 1 : ℕ) : ℝ) * E) * (1 + L_V + L_B + ∑ l : ρ, L_A l) :=
            mul_le_mul_of_nonneg_left hLV_le hnE_nn
          _ = L_lip * E := by
            dsimp only [L_lip]
            ring
      · have hLB_le : L_B ≤ 1 + L_V + L_B + ∑ l : ρ, L_A l := by linarith
        calc
          |eval u H_B - eval v H_B| ≤ L_B * ∑ k, |u k - v k| := hLB_lip u v hu hv
          _ ≤ L_B * (((n + 1 : ℕ) : ℝ) * E) := mul_le_mul_of_nonneg_left hsum_E hLB_nn
          _ = (((n + 1 : ℕ) : ℝ) * E) * L_B := by ring
          _ ≤ (((n + 1 : ℕ) : ℝ) * E) * (1 + L_V + L_B + ∑ l : ρ, L_A l) :=
            mul_le_mul_of_nonneg_left hLB_le hnE_nn
          _ = L_lip * E := by
            dsimp only [L_lip]
            ring
      · have hj_le_sum : L_A j ≤ ∑ l : ρ, L_A l :=
          Finset.single_le_sum (fun l _ ↦ hLA_nn l) (Finset.mem_univ j)
        have hLA_le : L_A j ≤ 1 + L_V + L_B + ∑ l : ρ, L_A l := by linarith
        calc
          |eval u (H_A j) - eval v (H_A j)| ≤ L_A j * ∑ k, |u k - v k| := hLA_lip j u v hu hv
          _ ≤ L_A j * (((n + 1 : ℕ) : ℝ) * E) := mul_le_mul_of_nonneg_left hsum_E (hLA_nn j)
          _ = (((n + 1 : ℕ) : ℝ) * E) * L_A j := by ring
          _ ≤ (((n + 1 : ℕ) : ℝ) * E) * (1 + L_V + L_B + ∑ l : ρ, L_A l) :=
            mul_le_mul_of_nonneg_left hLA_le hnE_nn
          _ = L_lip * E := by
            dsimp only [L_lip]
            ring
  let r_loc : S_fin → ℝ := fun p ↦
    min 1 (min (r_D p) (min (r_V p) (r_B p)))
  have hr_loc_pos : ∀ p : S_fin, 0 < r_loc p := fun p ↦
    lt_min zero_lt_one (lt_min (hr_D_pos p) (lt_min (hr_V_pos p) (hr_B_pos p)))
  have hr_loc_le1 : ∀ p : S_fin, r_loc p ≤ 1 := fun p ↦ min_le_left _ _
  have hr_loc_rD : ∀ p : S_fin, r_loc p ≤ r_D p := fun p ↦
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_loc_rV : ∀ p : S_fin, r_loc p ≤ r_V p := fun p ↦
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_loc_rB : ∀ p : S_fin, r_loc p ≤ r_B p := fun p ↦
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_loc_rp : ∀ p : S_fin, r_loc p ≤ r_p p := fun p ↦
    (hr_loc_rD p).trans ((hr_D_le p).trans (hr_isol_le p))
  have hex_CQS : ∀ p : S_fin, ∃ C_Q : ℝ, 0 < C_Q ∧
      ∀ s : ℝ, |s| < r_loc p → eval (ψ_p p s) Q_S ≤ C_Q * |s| ^ (2 * M) := fun p ↦ by
    let Q_rest : MvPolynomial σ ℝ := ∏ l ∈ S_fin.erase p.val, q_poly l.val ^ M
    obtain ⟨Kr₀, hKr₀⟩ := hXcomp.exists_bound_of_continuousOn (continuous_eval Q_rest).continuousOn
    let K_rest : ℝ := max 1 Kr₀
    have hKr_pos : 0 < K_rest := lt_of_lt_of_le zero_lt_one (le_max_left 1 Kr₀)
    refine ⟨(C_hi p) ^ M * K_rest, mul_pos (pow_pos (hC_hi p) M) hKr_pos, fun s hs ↦ ?_⟩
    have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p p) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs.trans_le (hr_loc_rp p)
    have hψ_X : ψ_p p s ∈ X := (hψ_spec p ⟨s, hs_rp⟩).1 ▸ ((α_p p ⟨s, hs_rp⟩).val.property)
    have hKr_le : eval (ψ_p p s) Q_rest ≤ K_rest :=
      (le_abs_self _).trans ((hKr₀ (ψ_p p s) hψ_X).trans (le_max_right 1 Kr₀))
    have hqp_le : eval (ψ_p p s) (q_poly p.val.val ^ M) ≤ (C_hi p) ^ M * |s| ^ (2 * M) := by
      have hq1 : eval (ψ_p p s) (q_poly p.val.val) ≤ C_hi p * s ^ 2 := by
        simpa [q_poly] using (hψ_quad p s hs_rp).2
      have hq_nn : 0 ≤ eval (ψ_p p s) (q_poly p.val.val) := by
        simp only [q_poly, map_sum, map_pow, map_sub, eval_X, eval_C]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [map_pow]
      have hp1 := pow_le_pow_left₀ hq_nn hq1 M
      have hpow_eq : (s ^ 2) ^ M = |s| ^ (2 * M) := by rw [← sq_abs, ← pow_mul]
      simpa [mul_pow, hpow_eq] using hp1
    have hsplit : eval (ψ_p p s) Q_S =
        eval (ψ_p p s) (q_poly p.val.val ^ M) * eval (ψ_p p s) Q_rest := by
      simp only [Q_S, Q_rest, map_prod]
      exact (Finset.mul_prod_erase S_fin _ p.property).symm
    have hQr_nn : 0 ≤ eval (ψ_p p s) Q_rest := by
      simp only [Q_rest, q_poly, map_prod, map_pow, map_sum, map_sub, eval_X, eval_C]
      exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) M
    rw [hsplit]
    calc
      eval (ψ_p p s) (q_poly p.val.val ^ M) * eval (ψ_p p s) Q_rest
        ≤ ((C_hi p) ^ M * |s| ^ (2 * M)) * K_rest :=
          mul_le_mul hqp_le hKr_le hQr_nn
            (mul_nonneg (pow_nonneg (hC_hi p).le M) (pow_nonneg (abs_nonneg s) _))
      _ = ((C_hi p) ^ M * K_rest) * |s| ^ (2 * M) := by ring
  choose C_QS hC_QS_pos hC_QS_le using hex_CQS
  let U_loc : S_fin → Set X := fun p ↦
    {y : X | y ∈ U_p p ∧ |eval y.val (u_p p)| < r_loc p}
  have hU_loc_open : ∀ p : S_fin, IsOpen (U_loc p) := fun p ↦
    (hUp_open p).inter
      (isOpen_lt (continuous_abs.comp ((continuous_eval (u_p p)).comp continuous_subtypeVal))
        continuous_const)
  have hp_U_loc : ∀ p : S_fin, p.val ∈ U_loc p := fun p ↦ by
    refine ⟨hp_Up p, ?_⟩
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (r_p p) := Metric.mem_ball_self (hr_pos p)
    have hu0 : eval p.val.val (u_p p) = 0 := by
      have h1 := (hψ_spec p ⟨0, h0_mem⟩).2.2
      rwa [hψ_0 p] at h1
    rw [hu0, abs_zero]
    exact hr_loc_pos p
  let K_far : Set X := Set.univ \ ⋃ p : S_fin, U_loc p
  have hK_far_comp : IsCompact K_far :=
    isCompact_univ.of_isClosed_subset
      (isClosed_univ.sdiff (isOpen_iUnion hU_loc_open)) (Set.subset_univ _)
  have hK_far_UZ : ∀ y ∈ K_far, h y.val ∈ U_Z := fun y hy ↦ by
    by_contra hnot
    have hyS : y ∈ S_fin := (hmem_S_iff y).mpr hnot
    exact hy.2 (Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, hp_U_loc ⟨y, hyS⟩⟩)
  let min3_far : X → ℝ := fun y ↦
    min |f y.val 0| (min |eval (f y.val) H_V| |eval (f y.val) H_B|)
  have hmin3_cont : Continuous min3_far :=
    (((continuous_apply 0).comp hf_cont_X).abs).min
      ((((continuous_eval H_V).comp hf_cont_X).abs).min
        (((continuous_eval H_B).comp hf_cont_X).abs))
  have hmin3_pos : ∀ y ∈ K_far, 0 < min3_far y := fun y hy ↦ by
    obtain ⟨h1, h2, h3, _⟩ := hf_on_UZ y.val (hK_far_UZ y hy)
    exact lt_min (abs_pos.mpr h1) (lt_min (abs_pos.mpr h2) (abs_pos.mpr h3))
  have hex_cfar : ∃ c_far : ℝ, 0 < c_far ∧ ∀ y ∈ K_far, c_far ≤ min3_far y := by
    rcases K_far.eq_empty_or_nonempty with hemp | hkne
    · exact ⟨1, zero_lt_one, fun _ hy ↦ False.elim (Set.notMem_empty _ (hemp ▸ hy))⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK_far_comp.exists_isMinOn hkne hmin3_cont.continuousOn
      exact ⟨min3_far y₀, hmin3_pos y₀ hy₀, fun y hy ↦ hmin hy⟩
  obtain ⟨c_far, hc_far_pos, hc_far_le⟩ := hex_cfar
  let δ_far_1 : ℝ := (c_far / 2) / (L_lip * B_QS)
  let δ_far_2 : ℝ := (ε / 4 * (c_far / 2)) / ((1 + B_h) * L_lip * B_QS)
  let δ_base : ℝ := min 1 (min δ_far_1 δ_far_2)
  have hδ_base_pos : 0 < δ_base := by
    have h1 : 0 < δ_far_1 := div_pos (half_pos hc_far_pos) (mul_pos hLlip_pos hBQS_pos)
    have h2 : 0 < δ_far_2 :=
      div_pos (mul_pos (by positivity) (half_pos hc_far_pos))
        (mul_pos (mul_pos (by positivity) hLlip_pos) hBQS_pos)
    exact lt_min zero_lt_one (lt_min h1 h2)
  let c_min_p : S_fin → ℝ := fun p ↦ min (c_D p) (min (c_V p) (c_B p))
  have hc_min_pos : ∀ p : S_fin, 0 < c_min_p p := fun p ↦
    lt_min (hc_D_pos p) (lt_min (hc_V_pos p) (hc_B_pos p))
  let δ_loc : S_fin → ℝ := fun p ↦
    min ((c_min_p p / 2) / (L_lip * C_QS p))
      ((ε / 4 * (c_B p / 2)) / ((1 + B_h) * L_lip * C_QS p))
  have hδ_loc_pos : ∀ p : S_fin, 0 < δ_loc p := fun p ↦
    lt_min (div_pos (half_pos (hc_min_pos p)) (mul_pos hLlip_pos (hC_QS_pos p)))
      (div_pos (mul_pos (by positivity) (half_pos (hc_B_pos p)))
        (mul_pos (mul_pos (by positivity) hLlip_pos) (hC_QS_pos p)))
  let δ : ℝ := S_fin.attach.fold min δ_base δ_loc
  obtain ⟨hδ_pos, hδ_le_base, hδ_le_loc_att⟩ :=
    finset_fold_min_pos S_fin.attach δ_base δ_loc hδ_base_pos (fun p _ ↦ hδ_loc_pos p)
  have hδ_le_loc : ∀ p : S_fin, δ ≤ δ_loc p := fun p ↦
    hδ_le_loc_att p (Finset.mem_attach S_fin p)
  have hδ_le1 : δ ≤ 1 := hδ_le_base.trans (min_le_left _ _)
  have hδ_le_far1 : δ ≤ δ_far_1 :=
    (hδ_le_base.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_far2 : δ ≤ δ_far_2 :=
    (hδ_le_base.trans (min_le_right _ _)).trans (min_le_right _ _)
  choose P hP using fun k : Fin (n + 1) ↦
    IsNonsingular.exists_weighted_jet_polynomial hX hXcomp hW_open hXW S_fin
      (fun p _ ↦ hXns p) hS_dim (hf_coord_an k) hM_one hδ_pos
  have hP_err : ∀ (x : X) (k : Fin (n + 1)), |eval x.val (P k) - f x.val k| ≤ eval x.val Q_S * δ :=
    fun x k ↦ hP k x
  have hP_box : ∀ (x : X) (k : Fin (n + 1)), |eval x.val (P k)| ≤ B_box := fun x k ↦ by
    have herr : |eval x.val (P k) - f x.val k| ≤ B_QS := by
      calc
        |eval x.val (P k) - f x.val k| ≤ eval x.val Q_S * δ := hP_err x k
        _ ≤ B_QS * 1 := mul_le_mul (hBQS_bound x) hδ_le1 hδ_pos.le hBQS_pos.le
        _ = B_QS := mul_one B_QS
    have htri : |eval x.val (P k)| ≤ |eval x.val (P k) - f x.val k| + |f x.val k| := by
      calc
        |eval x.val (P k)| = |(eval x.val (P k) - f x.val k) + f x.val k| := by ring_nf
        _ ≤ |eval x.val (P k) - f x.val k| + |f x.val k| := abs_add_le _ _
    have hfk := hBf_bound x k
    dsimp only [B_box]
    linarith
  let Φ_poly : ρ → MvPolynomial σ ℝ := fun j ↦ MvPolynomial.aeval P (H_A j)
  let Ψ_poly : MvPolynomial σ ℝ := MvPolynomial.aeval P H_B
  have hP_lip : ∀ x : X,
      |eval x.val (P 0) - f x.val 0| ≤ L_lip * (eval x.val Q_S * δ) ∧
      |eval (fun k ↦ eval x.val (P k)) H_V - eval (f x.val) H_V| ≤ L_lip * (eval x.val Q_S * δ) ∧
      |eval x.val Ψ_poly - eval (f x.val) H_B| ≤ L_lip * (eval x.val Q_S * δ) ∧
      ∀ j : ρ, |eval x.val (Φ_poly j) - eval (f x.val) (H_A j)| ≤ L_lip * (eval x.val Q_S * δ) :=
    fun x ↦ by
      have hlip := hlip_all (fun k ↦ eval x.val (P k)) (f x.val) (eval x.val Q_S * δ)
        (mul_nonneg (hQS_nn x.val) hδ_pos.le) (hP_box x)
        (fun k ↦ (hBf_bound x k).trans (le_add_of_nonneg_right hBQS_pos.le)) (hP_err x)
      refine ⟨hlip.1, hlip.2.1, ?_, fun j ↦ ?_⟩
      · rw [eval_aeval_poly_vec]
        exact hlip.2.2.1
      · rw [eval_aeval_poly_vec]
        exact hlip.2.2.2 j
  have hlocal_est : ∀ (p : S_fin) (y : X), y ∈ U_loc p → y ∉ S_fin →
      eval y.val (P 0) ≠ 0 ∧
      (fun i : Fin n ↦ eval y.val (P i.succ) / eval y.val (P 0)) ∈ V ∧
      eval y.val Ψ_poly ≠ 0 ∧
      ∀ j : ρ, |eval y.val (Φ_poly j) / eval y.val Ψ_poly - h y.val j| ≤
        (ε / 4) * |eval y.val (u_p p)| := fun p y hyU hyS ↦ by
    let s : ℝ := eval y.val (u_p p)
    have hs_loc : |s| < r_loc p := hyU.2
    have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p p) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs_loc.trans_le (hr_loc_rp p)
    have hy_eq : (α_p p ⟨s, hs_rp⟩).val = y := by
      let t := (α_p p).symm ⟨y, hyU.1⟩
      have ht_app : (α_p p t).val = y := congrArg Subtype.val ((α_p p).apply_symm_apply _)
      have ht_val : t.val = s := by rw [← (hψ_spec p t).2.2, (hψ_spec p t).1, ht_app]
      have ht_eq : t = ⟨s, hs_rp⟩ := Subtype.ext ht_val
      rw [← ht_eq, ht_app]
    have hψ_y : ψ_p p s = y.val := by rw [(hψ_spec p ⟨s, hs_rp⟩).1, hy_eq]
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hy_p : y = p.val := by
        rw [← hy_eq]
        have h0_eq : (⟨s, hs_rp⟩ : Metric.ball (0 : ℝ) (r_p p)) =
            ⟨0, Metric.mem_ball_self (hr_pos p)⟩ := Subtype.ext hs0
        rw [h0_eq, hα_0 p]
      exact hyS (hy_p ▸ p.property)
    have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
    have hs_le1 : |s| ≤ 1 := hs_loc.le.trans (hr_loc_le1 p)
    obtain ⟨hmD_le, hmV_le, hμB_lt⟩ := hm_orders p
    let Δ_s : ℝ := L_lip * C_QS p * δ * |s| ^ (2 * M)
    have hQS_s : eval y.val Q_S ≤ C_QS p * |s| ^ (2 * M) := by
      rw [← hψ_y]
      exact hC_QS_le p s hs_loc
    have herr_Δ : L_lip * (eval y.val Q_S * δ) ≤ Δ_s := by
      calc
        L_lip * (eval y.val Q_S * δ) = (L_lip * δ) * eval y.val Q_S := by ring
        _ ≤ (L_lip * δ) * (C_QS p * |s| ^ (2 * M)) :=
          mul_le_mul_of_nonneg_left hQS_s (mul_nonneg hLlip_pos.le hδ_pos.le)
        _ = Δ_s := by ring
    have hδ_cmin : L_lip * C_QS p * δ ≤ c_min_p p / 2 := by
      have h1 : δ ≤ (c_min_p p / 2) / (L_lip * C_QS p) :=
        (hδ_le_loc p).trans (min_le_left _ _)
      have hpos : 0 < L_lip * C_QS p := mul_pos hLlip_pos (hC_QS_pos p)
      exact (le_div_iff₀' hpos).mp h1
    have hP0_ne : eval y.val (P 0) ≠ 0 := by
      obtain ⟨hfD_eq, huD_lo⟩ := hm_D_spec p s (hs_loc.trans_le (hr_loc_rD p))
      dsimp only [Function.comp_apply, ContinuousLinearMap.proj_apply] at hfD_eq
      have hf0_lo : c_D p * |s| ^ m_D p ≤ |f y.val 0| := by
        rw [← hψ_y, hfD_eq, abs_mul, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left huD_lo (pow_nonneg (abs_nonneg s) _)
      have hpow_le : |s| ^ (2 * M) ≤ |s| ^ m_D p :=
        pow_le_pow_of_le_one (abs_nonneg s) hs_le1 hmD_le
      have hΔ_le : Δ_s ≤ (c_D p * |s| ^ m_D p) / 2 := by
        have hcmin_D : c_min_p p / 2 ≤ c_D p / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
        calc
          Δ_s = (L_lip * C_QS p * δ) * |s| ^ (2 * M) := rfl
          _ ≤ (c_D p / 2) * |s| ^ m_D p :=
            mul_le_mul (hδ_cmin.trans hcmin_D) hpow_le (pow_nonneg (abs_nonneg s) _)
              (half_pos (hc_D_pos p)).le
          _ = (c_D p * |s| ^ m_D p) / 2 := by ring
      exact (abs_ne_zero_of_approx (mul_pos (hc_D_pos p) (pow_pos hs_pos _))
        hf0_lo ((hP_lip y).1.trans herr_Δ) hΔ_le).2
    have hHV_P_ne : eval (fun k ↦ eval y.val (P k)) H_V ≠ 0 := by
      obtain ⟨hfV_eq, huV_lo⟩ := hm_V_spec p s (hs_loc.trans_le (hr_loc_rV p))
      dsimp only [Function.comp_apply] at hfV_eq
      have hfV_lo : c_V p * |s| ^ m_V p ≤ |eval (f y.val) H_V| := by
        rw [← hψ_y, hfV_eq, abs_mul, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left huV_lo (pow_nonneg (abs_nonneg s) _)
      have hpow_le : |s| ^ (2 * M) ≤ |s| ^ m_V p :=
        pow_le_pow_of_le_one (abs_nonneg s) hs_le1 hmV_le
      have hcmin_V : c_min_p p / 2 ≤ c_V p / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
      have hΔ_le : Δ_s ≤ (c_V p * |s| ^ m_V p) / 2 := by
        calc
          Δ_s ≤ (c_V p / 2) * |s| ^ m_V p :=
            mul_le_mul (hδ_cmin.trans hcmin_V) hpow_le (pow_nonneg (abs_nonneg s) _)
              (half_pos (hc_V_pos p)).le
          _ = (c_V p * |s| ^ m_V p) / 2 := by ring
      exact (abs_ne_zero_of_approx (mul_pos (hc_V_pos p) (pow_pos hs_pos _))
        hfV_lo ((hP_lip y).2.1.trans herr_Δ) hΔ_le).2
    have hw_in_V : (fun i : Fin n ↦ eval y.val (P i.succ) / eval y.val (P 0)) ∈ V := by
      rw [hV_eq]
      refine ⟨Set.mem_univ _, fun h0 ↦ hHV_P_ne ?_⟩
      rw [eval_homogenizeAtZero le_rfl hP0_ne, h0, mul_zero]
    obtain ⟨hfB_eq, huB_lo⟩ := hμ_B_spec p s (hs_loc.trans_le (hr_loc_rB p))
    dsimp only [Function.comp_apply] at hfB_eq
    have hfB_lo : c_B p * |s| ^ μ_B p ≤ |eval (f y.val) H_B| := by
      rw [← hψ_y, hfB_eq, abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left huB_lo (pow_nonneg (abs_nonneg s) _)
    have hpow_B1 : |s| ^ (2 * M) ≤ |s| ^ (μ_B p + 1) :=
      pow_le_pow_of_le_one (abs_nonneg s) hs_le1 hμB_lt
    have hpow_B : |s| ^ (2 * M) ≤ |s| ^ μ_B p :=
      hpow_B1.trans (pow_le_pow_of_le_one (abs_nonneg s) hs_le1 (Nat.le_succ _))
    have hcmin_B : c_min_p p / 2 ≤ c_B p / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two
    have hΔ_le_B : Δ_s ≤ (c_B p * |s| ^ μ_B p) / 2 := by
      calc
        Δ_s ≤ (c_B p / 2) * |s| ^ μ_B p :=
          mul_le_mul (hδ_cmin.trans hcmin_B) hpow_B (pow_nonneg (abs_nonneg s) _)
            (half_pos (hc_B_pos p)).le
        _ = (c_B p * |s| ^ μ_B p) / 2 := by ring
    have hΨ_ne : eval y.val Ψ_poly ≠ 0 :=
      (abs_ne_zero_of_approx (mul_pos (hc_B_pos p) (pow_pos hs_pos _))
        hfB_lo ((hP_lip y).2.2.1.trans herr_Δ) hΔ_le_B).2
    refine ⟨hP0_ne, hw_in_V, hΨ_ne, fun j ↦ ?_⟩
    have hquot := abs_div_sub_of_approx (mul_pos (hc_B_pos p) (pow_pos hs_pos _))
      hBh_pos.le (hBh_bound y j) (hf_rel_all y j) hfB_lo
      (((hP_lip y).2.2.2 j).trans herr_Δ) ((hP_lip y).2.2.1.trans herr_Δ) hΔ_le_B
    have hδ_eps_B : (1 + B_h) * L_lip * C_QS p * δ ≤ ε / 4 * (c_B p / 2) := by
      have h2 : δ ≤ (ε / 4 * (c_B p / 2)) / ((1 + B_h) * L_lip * C_QS p) :=
        (hδ_le_loc p).trans (min_le_right _ _)
      have hpos : 0 < (1 + B_h) * L_lip * C_QS p :=
        mul_pos (mul_pos (by positivity) hLlip_pos) (hC_QS_pos p)
      exact (le_div_iff₀' hpos).mp h2
    have hpow_ne : |s| ^ μ_B p ≠ 0 := pow_ne_zero _ hs_pos.ne'
    have hcB_half_pos : 0 < c_B p / 2 := half_pos (hc_B_pos p)
    calc
      |eval y.val (Φ_poly j) / eval y.val Ψ_poly - h y.val j|
        ≤ ((1 + B_h) * Δ_s) / ((c_B p * |s| ^ μ_B p) / 2) := hquot
      _ ≤ ((1 + B_h) * (L_lip * C_QS p * δ * |s| ^ (μ_B p + 1))) /
            ((c_B p / 2) * |s| ^ μ_B p) := by
          rw [show (c_B p * |s| ^ μ_B p) / 2 = (c_B p / 2) * |s| ^ μ_B p by ring]
          refine div_le_div_of_nonneg_right ?_
            (mul_nonneg hcB_half_pos.le (pow_nonneg (abs_nonneg s) _))
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_B1
              (mul_nonneg (mul_nonneg hLlip_pos.le (hC_QS_pos p).le) hδ_pos.le))
            (by positivity)
      _ = (((1 + B_h) * L_lip * C_QS p * δ) / (c_B p / 2)) * |s| := by
          rw [pow_succ]
          field_simp [hcB_half_pos.ne', hpow_ne]
      _ ≤ (ε / 4) * |s| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
          exact (div_le_iff₀ hcB_half_pos).mpr hδ_eps_B
  have hfar_est : ∀ y ∈ K_far,
      eval y.val (P 0) ≠ 0 ∧
      (fun i : Fin n ↦ eval y.val (P i.succ) / eval y.val (P 0)) ∈ V ∧
      eval y.val Ψ_poly ≠ 0 ∧
      ∀ j : ρ, |eval y.val (Φ_poly j) / eval y.val Ψ_poly - h y.val j| ≤ ε / 4 := fun y hyK ↦ by
    let Δ_f : ℝ := L_lip * B_QS * δ
    have herr_Δ : L_lip * (eval y.val Q_S * δ) ≤ Δ_f := by
      calc
        L_lip * (eval y.val Q_S * δ) = (L_lip * δ) * eval y.val Q_S := by ring
        _ ≤ (L_lip * δ) * B_QS :=
          mul_le_mul_of_nonneg_left (hBQS_bound y) (mul_nonneg hLlip_pos.le hδ_pos.le)
        _ = Δ_f := by ring
    have hΔ_cfar : Δ_f ≤ c_far / 2 :=
      (le_div_iff₀' (mul_pos hLlip_pos hBQS_pos)).mp hδ_le_far1
    have hm3 := hc_far_le y hyK
    have hf0_lo : c_far ≤ |f y.val 0| := hm3.trans (min_le_left _ _)
    have hfV_lo : c_far ≤ |eval (f y.val) H_V| :=
      hm3.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hfB_lo : c_far ≤ |eval (f y.val) H_B| :=
      hm3.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hP0_ne : eval y.val (P 0) ≠ 0 :=
      (abs_ne_zero_of_approx hc_far_pos hf0_lo ((hP_lip y).1.trans herr_Δ) hΔ_cfar).2
    have hHV_ne : eval (fun k ↦ eval y.val (P k)) H_V ≠ 0 :=
      (abs_ne_zero_of_approx hc_far_pos hfV_lo ((hP_lip y).2.1.trans herr_Δ) hΔ_cfar).2
    have hw_V : (fun i : Fin n ↦ eval y.val (P i.succ) / eval y.val (P 0)) ∈ V := by
      rw [hV_eq]
      refine ⟨Set.mem_univ _, fun h0 ↦ hHV_ne ?_⟩
      rw [eval_homogenizeAtZero le_rfl hP0_ne, h0, mul_zero]
    have hΨ_ne : eval y.val Ψ_poly ≠ 0 :=
      (abs_ne_zero_of_approx hc_far_pos hfB_lo ((hP_lip y).2.2.1.trans herr_Δ) hΔ_cfar).2
    refine ⟨hP0_ne, hw_V, hΨ_ne, fun j ↦ ?_⟩
    have hquot := abs_div_sub_of_approx hc_far_pos hBh_pos.le (hBh_bound y j) (hf_rel_all y j)
      hfB_lo (((hP_lip y).2.2.2 j).trans herr_Δ) ((hP_lip y).2.2.1.trans herr_Δ) hΔ_cfar
    have hδ_eps_f : (1 + B_h) * Δ_f ≤ ε / 4 * (c_far / 2) := by
      have hpos : 0 < (1 + B_h) * L_lip * B_QS :=
        mul_pos (mul_pos (by positivity) hLlip_pos) hBQS_pos
      have h1 := (le_div_iff₀' hpos).mp hδ_le_far2
      linarith [show (1 + B_h) * Δ_f = ((1 + B_h) * L_lip * B_QS) * δ by ring]
    exact hquot.trans ((div_le_iff₀ (half_pos hc_far_pos)).mpr hδ_eps_f)
  have hoff_est : ∀ y : X, y ∉ S_fin →
      eval y.val (P 0) ≠ 0 ∧
      (fun i : Fin n ↦ eval y.val (P i.succ) / eval y.val (P 0)) ∈ V ∧
      eval y.val Ψ_poly ≠ 0 ∧
      ∀ j : ρ, |eval y.val (Φ_poly j) / eval y.val Ψ_poly - h y.val j| < ε / 2 := fun y hyS ↦ by
    by_cases hyU_union : y ∈ ⋃ p : S_fin, U_loc p
    · obtain ⟨p, hyp⟩ := Set.mem_iUnion.mp hyU_union
      obtain ⟨h1, h2, h3, h4⟩ := hlocal_est p y hyp hyS
      refine ⟨h1, h2, h3, fun j ↦ ?_⟩
      have hs_le1 : |eval y.val (u_p p)| ≤ 1 := hyp.2.le.trans (hr_loc_le1 p)
      calc
        |eval y.val (Φ_poly j) / eval y.val Ψ_poly - h y.val j|
          ≤ (ε / 4) * |eval y.val (u_p p)| := h4 j
        _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hs_le1 (by positivity)
        _ < ε / 2 := by linarith
    · obtain ⟨h1, h2, h3, h4⟩ := hfar_est y ⟨Set.mem_univ y, hyU_union⟩
      exact ⟨h1, h2, h3, fun j ↦ (h4 j).trans_lt (by linarith)⟩
  let g'_val : X → (ρ → ℝ) := fun x ↦
    if x ∈ S_fin then h x.val else fun j ↦ eval x.val (Φ_poly j) / eval x.val Ψ_poly
  have hg'_mem_Z : ∀ x : X, g'_val x ∈ Z := fun x ↦ by
    by_cases hxS : x ∈ S_fin
    · simp only [g'_val, hxS, ↓reduceIte]
      exact hhX_Z x
    · simp only [g'_val, hxS, ↓reduceIte]
      obtain ⟨hP0_ne, hw_V, _, _⟩ := hoff_est x hxS
      let w_pt : V := ⟨fun i : Fin n ↦ eval x.val (P i.succ) / eval x.val (P 0), hw_V⟩
      have heq_ψ : (fun j : ρ ↦ eval x.val (Φ_poly j) / eval x.val Ψ_poly) = (ψ_map w_pt).val := by
        ext j
        have hdeg_Aj : (A_num j).totalDegree ≤ D_deg :=
          (Finset.le_sup (f := fun l : ρ ↦ (A_num l).totalDegree) (Finset.mem_univ j)).trans
            (le_max_right _ _)
        dsimp only [Φ_poly, Ψ_poly]
        rw [eval_aeval_poly_vec, eval_aeval_poly_vec,
          eval_homogenizeAtZero hdeg_Aj hP0_ne, eval_homogenizeAtZero (le_max_left _ _) hP0_ne,
          mul_div_mul_left _ _ (pow_ne_zero D_deg hP0_ne), (hψ_eq w_pt j).symm]
      rw [heq_ψ]
      exact hUZ_open.subset (ψ_map w_pt).property
  let g' : X → Z := fun x ↦ ⟨g'_val x, hg'_mem_Z x⟩
  have hg'_coord_cont : ∀ j : ρ, Continuous (fun x : X ↦ g'_val x j) := fun j ↦ by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ S_fin
    · let p : S_fin := ⟨x₀, hx₀⟩
      rw [Metric.continuousAt_iff]
      intro η hη
      let maj : X → ℝ := fun y ↦ (ε / 4) * |eval y.val (u_p p)| + |h y.val j - h x₀.val j|
      have hmaj_cont : ContinuousAt maj x₀ :=
        (continuousAt_const.mul (continuous_abs.continuousAt.comp
          ((continuous_eval (u_p p)).continuousAt.comp continuous_subtypeVal.continuousAt))).add
          (continuous_abs.continuousAt.comp
            ((((continuous_apply j).comp hh_cont_X).continuousAt).sub continuousAt_const))
      have hmaj_0 : maj x₀ = 0 := by
        have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (r_p p) := Metric.mem_ball_self (hr_pos p)
        have hu0 : eval x₀.val (u_p p) = 0 := by
          have h1 := (hψ_spec p ⟨0, h0_mem⟩).2.2
          rwa [hψ_0 p] at h1
        simp [maj, hu0]
      have h_ev : ∀ᶠ y : X in 𝓝 x₀, y ∈ U_loc p ∧ maj y < η :=
        Filter.inter_mem ((hU_loc_open p).mem_nhds (hp_U_loc p))
          (hmaj_cont.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds (by
            dsimp only [id]
            rw [hmaj_0]
            exact hη)))
      obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.eventually_nhds_iff.mp h_ev
      refine ⟨δ_c, hδ_c_pos, fun y hy ↦ ?_⟩
      obtain ⟨hy_U, hy_lt⟩ := hδ_c hy
      have hgx₀ : g'_val x₀ j = h x₀.val j := by simp [g'_val, hx₀]
      rw [Real.dist_eq, hgx₀]
      have hfirst : |g'_val y j - h y.val j| ≤ (ε / 4) * |eval y.val (u_p p)| := by
        by_cases hyS : y ∈ S_fin
        · simp only [g'_val, hyS, ↓reduceIte, sub_self, abs_zero]
          exact mul_nonneg (by positivity) (abs_nonneg _)
        · simp only [g'_val, hyS, ↓reduceIte]
          exact (hlocal_est p y hy_U hyS).2.2.2 j
      calc
        |g'_val y j - h x₀.val j|
          ≤ |g'_val y j - h y.val j| + |h y.val j - h x₀.val j| := abs_sub_le _ _ _
        _ ≤ (ε / 4) * |eval y.val (u_p p)| + |h y.val j - h x₀.val j| :=
          add_le_add_left hfirst _
        _ < η := hy_lt
    · have hopen_compl : IsOpen {y : X | y ∉ S_fin} :=
        S_fin.finite_toSet.isClosed.isOpen_compl
      have hquot_cont : ContinuousAt
          (fun y : X ↦ eval y.val (Φ_poly j) / eval y.val Ψ_poly) x₀ :=
        (((continuous_eval (Φ_poly j)).continuousAt.comp continuous_subtypeVal.continuousAt).div
          ((continuous_eval Ψ_poly).continuousAt.comp continuous_subtypeVal.continuousAt)
          (hoff_est x₀ hx₀).2.2.1)
      refine hquot_cont.congr (Filter.eventually_of_mem (hopen_compl.mem_nhds hx₀) fun y hy ↦ ?_)
      have hy_not : y ∉ S_fin := hy
      simp [g'_val, hy_not]
  have hΨ_dense : Dense {x : X | eval x.val Ψ_poly ≠ 0} :=
    hUZ_pre_dense.mono fun x hxU ↦
      (hoff_est x (fun hxS ↦ (hmem_S_iff x).mp hxS hxU)).2.2.1
  have hg'_reg : IsRegularMap g' := fun j ↦ by
    refine hXns.isRegularFunction_of_eqOn_div_dense_curve hXdim (hg'_coord_cont j)
      (Φ_poly j) Ψ_poly hΨ_dense (fun x ↦ ?_)
    let eqSet : Set X := {y : X | eval y.val Ψ_poly * g'_val y j = eval y.val (Φ_poly j)}
    have heq_closed : IsClosed eqSet :=
      isClosed_eq
        (((continuous_eval Ψ_poly).comp continuous_subtypeVal).mul (hg'_coord_cont j))
        ((continuous_eval (Φ_poly j)).comp continuous_subtypeVal)
    have hsub : {y : X | h y.val ∈ U_Z} ⊆ eqSet := fun y hyU ↦ by
      have hyS : y ∉ S_fin := fun hs ↦ (hmem_S_iff y).mp hs hyU
      change eval y.val Ψ_poly * g'_val y j = eval y.val (Φ_poly j)
      simp only [g'_val, hyS, ↓reduceIte]
      exact mul_div_cancel₀ _ (hoff_est y hyS).2.2.1
    have hcl := heq_closed.closure_subset_iff.mpr hsub
    rw [hUZ_pre_dense.closure_eq] at hcl
    exact hcl (Set.mem_univ x)
  refine ⟨g', hg'_reg, fun x ↦ ?_⟩
  have hdist_gh : dist (g' x).val (h x.val) < ε / 2 := by
    by_cases hxS : x ∈ S_fin
    · change dist (g'_val x) (h x.val) < ε / 2
      simp only [g'_val, hxS, ↓reduceIte, dist_self]
      exact half_pos hε
    · rw [dist_pi_lt_iff (half_pos hε)]
      intro j
      change |g'_val x j - h x.val j| < ε / 2
      simp only [g'_val, hxS, ↓reduceIte]
      exact (hoff_est x hxS).2.2.2 j
  calc
    dist (g' x) (g x) = dist (g' x).val (g x).val := rfl
    _ ≤ dist (g' x).val (h x.val) + dist (h x.val) (g x).val := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_gh (hh_dist x)
    _ = ε := add_halves ε

/-- Smooth compactification of a nonempty nonsingular retract rational real affine variety `Y`
produces a compact nonsingular retract rational variety `Ybar` containing `Y` as a nonempty
Zariski-open biregular copy `U_Y`. -/
@[megatheorem_corollary]
theorem IsRetractRational.exists_compact_nonsingular_compactification
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty) (hYns : IsNonsingular ℝ Y) :
    ∃ (m : ℕ) (Ybar U_Y : Set (Fin m → ℝ)),
      IsRetractRational Ybar ∧ IsCompact Ybar ∧ IsNonsingular ℝ Ybar ∧
        IsZariskiIrreducible Ybar ∧ IsZariskiOpenIn U_Y Ybar ∧ U_Y.Nonempty ∧
        AreBiregularlyIsomorphic Y U_Y := by
  obtain ⟨m, Ybar, U_Y, hYbar, hcomp, hns, hirr, hopen, hne, hiso⟩ :=
    hironaka_realSmoothCompactification hY.isAlgebraicSet (hY.isZariskiIrreducible hYne) hYns
  exact ⟨m, Ybar, U_Y,
    hY.of_areBiregularlyIsomorphic_zariskiOpen_of_isZariskiIrreducible hYbar hirr hopen hne hiso,
    hcomp, hns, hirr, hopen, hne, hiso⟩

/-- Unpacked resolution interface for a regular map `r : V → Ybar` from a nonempty Zariski-open
subset `V ⊆ Fin n → ℝ` into a compact nonsingular real affine variety `Ybar`. -/
@[megatheorem_corollary]
theorem hironaka_exists_rational_compactification_extension
    {τ : Type*} [Finite τ] {n : ℕ} {V : Set (Fin n → ℝ)} {Ybar : Set (τ → ℝ)}
    (hV : IsZariskiOpenIn V Set.univ) (hVne : V.Nonempty)
    (hYbar : IsAlgebraicSet ℝ Ybar) (hYcomp : IsCompact Ybar) (hYns : IsNonsingular ℝ Ybar)
    {r : V → Ybar} (hr : IsRegularMap r) :
    ∃ (m : ℕ) (Z W : Set (Fin m → ℝ)) (hW : IsZariskiOpenIn W Z)
      (φ : V → W) (ψ : W → V) (R : Z → Ybar),
      IsRationalVariety Z ∧ IsCompact Z ∧ IsNonsingular ℝ Z ∧ W.Nonempty ∧
        IsRegularMap φ ∧ IsRegularMap ψ ∧ ψ ∘ φ = id ∧ φ ∘ ψ = id ∧
        IsRegularMap R ∧ ∀ v : V, R (Set.inclusion hW.subset (φ v)) = r v := by
  obtain ⟨m, Z, W, hW, e, R, hZrat, hZcomp, hZns, he, he_symm, hR, hcomm⟩ :=
    hironaka_realRegularMapResolution hV hVne hYbar hYcomp hYns hr
  obtain ⟨v₀, hv₀⟩ := hVne
  exact ⟨m, Z, W, hW, e, e.symm, R, hZrat, hZcomp, hZns, ⟨(e ⟨v₀, hv₀⟩).val,
      (e ⟨v₀, hv₀⟩).property⟩,
    he, he_symm, funext e.symm_apply_apply, funext e.apply_symm_apply, hR, hcomm⟩

/-- Compact-open closure formulation of the Bochnak–Kucharz rational curve approximation theorem. -/
theorem bochnakKucharz_mem_closure_regularMap
    {σ ρ : Type*} [Finite σ] [Finite ρ] {X : Set (σ → ℝ)} {Z : Set (ρ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hZ : IsRationalVariety Z) (hZcomp : IsCompact Z) (hZns : IsNonsingular ℝ Z)
    (g : C(X, Z)) :
    g ∈ closure {g' : C(X, Z) | IsRegularMap g'} := by
  cases nonempty_fintype ρ
  exact (mem_closure_regularMap_iff_of_isCompact hXcomp).mpr fun _ hε ↦
    bochnakKucharz_rationalCurveApprox hX hXcomp hXns hXdim hZ hZcomp hZns g hε

end MvPolynomial
