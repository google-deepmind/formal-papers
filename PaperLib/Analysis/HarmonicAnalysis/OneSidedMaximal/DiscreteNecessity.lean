module

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Discrete

/-!
# Discrete Lattice $A_{p,\mathbb{Z}^d}^+$ Necessity and Dimensional Dependence

Necessity of the discrete two-weight one-sided Muckenhoupt condition
`MeasureTheory.discreteOneSidedMuckenhouptConst` ($[w, v]_{A_{p,\mathbb{Z}^d}^+} \le 2^{dp} C^p$)
for weighted weak-type $(p, p)$ boundedness of `MeasureTheory.discreteOneSidedMaximal` on
$\mathbb{Z}^d$ (`Fin d → ℤ`), together with a counterexample showing that the one-dimensional
factor $2^p$ fails in every dimension $d \ge 2$.

## Main declarations

* `MeasureTheory.discreteOneSidedMuckenhouptConst_le_of_finiteSupport_bound`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_le_of_memLp_bound`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_le_two_pow_mul_weakOpNorm_rpow`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_le`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_lt_top`,
* `MeasureTheory.discreteOneSidedMuckenhouptConst_one_le_of_weakOpNorm_le`, and
* `MeasureTheory.exists_not_discreteOneSidedMuckenhouptConst_le_two_mul_pow`.

## References

* Dinghuai Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher
  Dimensions*, arXiv:2609.08975 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

section Necessity

private lemma memLp_of_finiteSupport {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {v : α → ℝ≥0∞} (hv : ∀ n, v n < ∞)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : (Function.support f).Finite) :
    MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memLp_iff_eLpNorm_of_ne_zero hq0, eLpNorm_count_withDensity_finset v f hf.toFinset
    (fun x hx ↦ Function.notMem_support.1 (by simpa using hx)) hq0 hqtop,
    ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (y := 1 / p) (by positivity)
    (ENNReal.sum_ne_top.2 fun x _ ↦ ?_)
  exact ENNReal.mul_ne_top (hv x).ne (ENNReal.rpow_ne_top_of_nonneg (y := p) hp.le eNorm_ne_top)

private lemma memLp_bound_of_weakOpNorm_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n) {C : ℝ≥0}
    (hC : discreteOneSidedMaximalWeakOpNorm d p w v ≤ C) :
    ∀ f : (Fin d → ℤ) → ℝ,
      MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v) →
      eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
        (Measure.count.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) := by
  intro f hf
  by_cases hb0 : eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) = 0
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hsum0 : (∑' m, v m * ‖f m‖ₑ ^ p) ^ (1 / p) = 0 := by
      rwa [eLpNorm_count_withDensity_eq v f hq0 hqtop, ENNReal.toReal_ofReal hp0.le] at hb0
    have htsum_top : ∑' m, v m * ‖f m‖ₑ ^ p ≠ ∞ := by
      intro htop
      have heq := eLpNorm_count_withDensity_eq v f hq0 hqtop
      rw [ENNReal.toReal_ofReal hp0.le, htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at heq
      exact hf.eLpNorm_lt_top.ne heq
    have htsum0 : ∑' m, v m * ‖f m‖ₑ ^ p = 0 := by
      by_contra hne
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) htsum_top).ne' hsum0
    have hf0 : f = 0 := by
      ext m
      have hm0 : v m * ‖f m‖ₑ ^ p = 0 := by
        by_contra hm_ne
        exact hm_ne
          (le_antisymm ((le_tsum (f := fun m ↦ v m * ‖f m‖ₑ ^ p) m).trans_eq htsum0) zero_le)
      rcases mul_eq_zero.1 hm0 with hvm | hfm
      · exact absurd hvm (hv m).ne'
      · have hfn0 : ‖f m‖ₑ = 0 := by
          by_contra hfn_ne
          exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hfn_ne) eNorm_ne_top).ne' hfm
        exact eNorm_eq_zero.1 hfn0
    rw [hf0, discreteOneSidedMaximal_zero, eLorentzNorm_zero]
    exact zero_le
  · exact (discreteOneSidedMaximalWeakOpNorm_le_iff d p w v C).1 hC f hf hb0

private lemma dualPower_lt_top {x : ℝ≥0∞} (hx0 : 0 < x) {p : ℝ} (hp : 1 < p) :
    x ^ (-(1 / (p - 1))) < ∞ := by
  rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
  by_cases hxtop : x = ∞
  · subst hxtop
    simp [sub_pos.2 hp]
  · exact ENNReal.rpow_pos hx0 hxtop

private lemma lowerBound_eLorentzNorm_of_cube_ge {d : ℕ} {p : ℝ} (hp : 1 < p)
    (w : (Fin d → ℤ) → ℝ≥0∞) (g : (Fin d → ℤ) → ℝ≥0∞)
    (Q : Finset (Fin d → ℤ)) {L : ℝ≥0∞} (hLtop : L < ∞)
    (hg : ∀ n ∈ Q, L ≤ g n) :
    L * (∑ n ∈ Q, w n) ^ (1 / p) ≤
      eLorentzNorm g (ENNReal.ofReal p) ∞ (Measure.count.withDensity w) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  have hL_sup : L = ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < L), ENNReal.ofReal t := by
    refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) (iSup₂_le fun t ht ↦ ht.2.le)
    obtain ⟨e, hce, heL⟩ := exists_between hc
    have he_ne : e ≠ ∞ := ne_top_of_lt (heL.trans hLtop)
    have he_pos : 0 < e.toReal := ENNReal.toReal_pos (zero_le.trans_lt hce).ne' he_ne
    refine lt_of_lt_of_le ?_ (le_iSup₂_of_le e.toReal ⟨he_pos, ?_⟩ le_rfl)
    · simpa [ENNReal.ofReal_toReal he_ne] using hce
    · simpa [ENNReal.ofReal_toReal he_ne] using heL
  conv_lhs => rw [hL_sup]
  simp only [ENNReal.iSup_mul]
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hq0 hqtop, hqinv]
  refine iSup₂_le fun t ⟨ht0, htL⟩ ↦ ?_
  have hsub : (Q : Set (Fin d → ℤ)) ⊆ {n | ENNReal.ofReal t < ‖g n‖ₑ} := by
    intro n hn
    simpa only [Set.mem_ofPred_eq, eNorm_eq_self] using htL.trans_le (hg n hn)
  have hmeas :
      ∑ n ∈ Q, w n ≤ (Measure.count.withDensity w) {n | ENNReal.ofReal t < ‖g n‖ₑ} := by
    rw [← count_withDensity_finset w Q]
    exact measure_mono hsub
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow hmeas (by positivity)) _).trans
    (le_iSup₂_of_le t ht0 le_rfl)

/-- **Two-weight $A_{p,\mathbb{Z}^d}^+$ necessity from a finite-support weak-type `(p, p)` bound.**
If `1 < p`, `w, v : (Fin d → ℤ) → ℝ≥0∞` satisfy `0 < v n < ∞` everywhere, and
`discreteOneSidedMaximal d` maps finitely supported real functions from `L^p(v)` to `L^{p,∞}(w)`
with constant `C : ℝ≥0`, then
`discreteOneSidedMuckenhouptConst d p w v ≤ (2 ^ d * C : ℝ≥0∞) ^ p`. -/
theorem discreteOneSidedMuckenhouptConst_le_of_finiteSupport_bound {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) {C : ℝ≥0}
    (hC : ∀ f : (Fin d → ℤ) → ℝ, (Function.support f).Finite →
      eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
        (Measure.count.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v)) :
    discreteOneSidedMuckenhouptConst d p w v ≤ (2 ^ d * C : ℝ≥0∞) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [discreteOneSidedMuckenhouptConst_le_iff]
  intro a r hr
  let u : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ (v m) ^ (-(1 / (p - 1)))
  let W : ℝ≥0∞ := ∑ n ∈ latticeCubeNeg a r, w n
  let V : ℝ≥0∞ := ∑ m ∈ latticeCubePos a r, u m
  change (W * V ^ (p - 1)) / ((r : ℝ≥0∞) ^ (d * p : ℝ)) ≤ (2 ^ d * C : ℝ≥0∞) ^ p
  have ha_mem : a ∈ latticeCubePos a r := mem_latticeCubePos.2 fun j ↦ ⟨le_rfl, by omega⟩
  have hu_pos : ∀ m, 0 < u m := fun m ↦ ENNReal.rpow_pos (hv m).1 (hv m).2.ne
  have hu_top : ∀ m, u m < ∞ := fun m ↦ dualPower_lt_top (hv m).1 hp
  have hV_pos : 0 < V :=
    lt_of_lt_of_le (hu_pos a) (Finset.single_le_sum (fun _ _ ↦ zero_le) ha_mem)
  have hV_top : V ≠ ∞ := ENNReal.sum_ne_top.2 fun m _ ↦ (hu_top m).ne
  let f : (Fin d → ℤ) → ℝ := fun m ↦ if m ∈ latticeCubePos a r then (u m).toReal else 0
  have hf_supp : (Function.support f).Finite := by
    refine (latticeCubePos a r).finite_toSet.subset fun m hm ↦ ?_
    by_contra hmQ
    exact hm (ite_eq_right hmQ)
  have hf_enorm : ∀ m ∈ latticeCubePos a r, ‖f m‖ₑ = u m := fun m hm ↦ by
    simp only [f, hm, ↓reduceIte, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hu_top m).ne]
  have hf_eLp : eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v) = V ^ (1 / p) := by
    rw [eLpNorm_count_withDensity_finset v f (latticeCubePos a r)
      (fun m hm ↦ ite_eq_right hm) hq0 hqtop, ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hf_enorm m hm]
    dsimp [u]
    rw [← ENNReal.rpow_mul]
    conv_lhs =>
      lhs
      rw [← ENNReal.rpow_one (v m)]
    rw [← ENNReal.rpow_add _ _ (hv m).1.ne' (hv m).2.ne]
    congr 1
    have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
    field_simp
    ring
  let D : ℝ≥0∞ := 2 ^ d * (r : ℝ≥0∞) ^ d
  have hD_pos : 0 < D :=
    ENNReal.mul_pos (pow_ne_zero d two_ne_zero) (pow_ne_zero d (Nat.cast_ne_zero.2 (by omega)))
  have hD_top : D ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top r))
  let L : ℝ≥0∞ := D⁻¹ * V
  have hL_top : L < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hD_pos) hV_top.lt_top
  have hM_ge : ∀ n ∈ latticeCubeNeg a r, L ≤ discreteOneSidedMaximal d f n := by
    intro n hn
    have hr' : 1 ≤ 2 * r - 1 := by omega
    have havg := finsetAverage_le_discreteOneSidedMaximal f n hr'
    have hsum_le : V ≤ ∑ m ∈ latticeForwardBox n (2 * r - 1), ‖f m‖ₑ := by
      calc V = ∑ m ∈ latticeCubePos a r, ‖f m‖ₑ :=
            Finset.sum_congr rfl fun m hm ↦ (hf_enorm m hm).symm
        _ ≤ ∑ m ∈ latticeForwardBox n (2 * r - 1), ‖f m‖ₑ :=
            Finset.sum_le_sum_of_subset (latticeCubePos_subset_latticeForwardBox hr hn)
    have hbox_le : ((2 * r - 1 : ℕ) : ℝ≥0∞) ^ d ≤ D := by
      have hnat : ((2 * r - 1 : ℕ) : ℝ≥0∞) ≤ 2 * (r : ℝ≥0∞) := by
        calc ((2 * r - 1 : ℕ) : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (by omega)
          _ = 2 * (r : ℝ≥0∞) := by push_cast; rfl
      calc ((2 * r - 1 : ℕ) : ℝ≥0∞) ^ d ≤ (2 * (r : ℝ≥0∞)) ^ d := pow_le_pow_left₀ zero_le hnat d
        _ = D := mul_pow 2 (r : ℝ≥0∞) d
    exact (mul_le_mul' (ENNReal.inv_le_inv.2 hbox_le) hsum_le).trans havg
  have h_weak : L * W ^ (1 / p) ≤ (C : ℝ≥0∞) * V ^ (1 / p) :=
    (lowerBound_eLorentzNorm_of_cube_ge hp w (discreteOneSidedMaximal d f)
      (latticeCubeNeg a r) hL_top hM_ge).trans ((hC f hf_supp).trans_eq (by rw [hf_eLp]))
  have h_pow : (L * W ^ (1 / p)) ^ p ≤ ((C : ℝ≥0∞) * V ^ (1 / p)) ^ p :=
    ENNReal.rpow_le_rpow h_weak hp0.le
  dsimp [L] at h_pow
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.inv_rpow] at h_pow
  have hVp : V ^ p = V * V ^ (p - 1) := by
    have hp_eq : p = 1 + (p - 1) := by ring
    conv_lhs => rw [hp_eq]
    rw [ENNReal.rpow_add 1 (p - 1) hV_pos.ne' hV_top, ENNReal.rpow_one]
  rw [hVp] at h_pow
  have h_cancel : (D ^ p)⁻¹ * (W * V ^ (p - 1)) ≤ (C : ℝ≥0∞) ^ p := by
    have h_assoc : ((D ^ p)⁻¹ * (W * V ^ (p - 1))) * V ≤ (C : ℝ≥0∞) ^ p * V := by
      calc ((D ^ p)⁻¹ * (W * V ^ (p - 1))) * V
          = (D ^ p)⁻¹ * (V * V ^ (p - 1)) * W := by ring
        _ ≤ (C : ℝ≥0∞) ^ p * V := h_pow
    exact (ENNReal.mul_le_mul_iff_left hV_pos.ne' hV_top).1 h_assoc
  have h_prod : W * V ^ (p - 1) ≤ (2 ^ d * C : ℝ≥0∞) ^ p * ((r : ℝ≥0∞) ^ (d * p : ℝ)) := by
    have hDp_pos : 0 < D ^ p := ENNReal.rpow_pos hD_pos hD_top
    have hDp_top : D ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (y := p) hp0.le hD_top
    have h1 : W * V ^ (p - 1) ≤ (C : ℝ≥0∞) ^ p * D ^ p := by
      calc W * V ^ (p - 1)
          = ((D ^ p)⁻¹ * (W * V ^ (p - 1))) * D ^ p := by
            rw [mul_comm ((D ^ p)⁻¹), mul_assoc, ENNReal.inv_mul_cancel hDp_pos.ne' hDp_top,
              mul_one]
        _ ≤ (C : ℝ≥0∞) ^ p * D ^ p := mul_le_mul_left h_cancel _
    refine h1.trans_eq ?_
    dsimp [D]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast (r : ℝ≥0∞) d,
      ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    ring
  exact ENNReal.div_le_of_le_mul h_prod

/-- **Two-weight $A_{p,\mathbb{Z}^d}^+$ necessity from a `MemLp` weak-type `(p, p)` bound.** -/
theorem discreteOneSidedMuckenhouptConst_le_of_memLp_bound {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) {C : ℝ≥0}
    (hC : ∀ f : (Fin d → ℤ) → ℝ,
      MemLp f (ENNReal.ofReal p) (Measure.count.withDensity v) →
      eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
        (Measure.count.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v)) :
    discreteOneSidedMuckenhouptConst d p w v ≤ (2 ^ d * C : ℝ≥0∞) ^ p :=
  discreteOneSidedMuckenhouptConst_le_of_finiteSupport_bound hp w v hv
    fun f hf ↦ hC f (memLp_of_finiteSupport (fun n ↦ (hv n).2) (zero_lt_one.trans hp) hf)

/-- **Two-weight $A_{p,\mathbb{Z}^d}^+$ necessity from a weak operator norm bound.** -/
theorem discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) {C : ℝ≥0}
    (hC : discreteOneSidedMaximalWeakOpNorm d p w v ≤ C) :
    discreteOneSidedMuckenhouptConst d p w v ≤ (2 ^ d * C : ℝ≥0∞) ^ p :=
  discreteOneSidedMuckenhouptConst_le_of_memLp_bound hp w v hv
    (memLp_bound_of_weakOpNorm_le hp w v (fun n ↦ (hv n).1) hC)

/-- Direct `ℝ≥0∞`-valued two-weight $A_{p,\mathbb{Z}^d}^+$ necessity bound in terms of
`discreteOneSidedMaximalWeakOpNorm` without an auxiliary finite constant `C`. -/
theorem discreteOneSidedMuckenhouptConst_le_two_pow_mul_weakOpNorm_rpow {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) :
    discreteOneSidedMuckenhouptConst d p w v ≤
      (2 ^ d * discreteOneSidedMaximalWeakOpNorm d p w v) ^ p := by
  by_cases htop : discreteOneSidedMaximalWeakOpNorm d p w v = ∞
  · rw [htop, ENNReal.mul_top (pow_ne_zero d two_ne_zero),
      ENNReal.top_rpow_of_pos (zero_lt_one.trans hp)]
    exact le_top
  · have h := discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le hp w v hv
      (C := (discreteOneSidedMaximalWeakOpNorm d p w v).toNNReal)
      (ENNReal.coe_toNNReal htop).ge
    rwa [ENNReal.coe_toNNReal htop] at h

/-- Finiteness of `discreteOneSidedMuckenhouptConst d p w v` from `discreteOneSidedMaximalWeakOpNorm
d p w v ≤ C`. -/
theorem discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_le {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) {C : ℝ≥0}
    (hC : discreteOneSidedMaximalWeakOpNorm d p w v ≤ C) :
    discreteOneSidedMuckenhouptConst d p w v < ∞ := by
  refine (discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le hp w v hv hC).trans_lt ?_
  exact ENNReal.rpow_lt_top_of_nonneg (y := p) (zero_lt_one.trans hp).le
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.coe_ne_top)

/-- Finiteness of `discreteOneSidedMuckenhouptConst d p w v` whenever
`discreteOneSidedMaximalWeakOpNorm d p w v < ∞`. -/
theorem discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_lt_top {d : ℕ} {p : ℝ}
    (hp : 1 < p) (w v : (Fin d → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞)
    (hC : discreteOneSidedMaximalWeakOpNorm d p w v < ∞) :
    discreteOneSidedMuckenhouptConst d p w v < ∞ :=
  discreteOneSidedMuckenhouptConst_lt_top_of_weakOpNorm_le hp w v hv
    (C := (discreteOneSidedMaximalWeakOpNorm d p w v).toNNReal)
    (ENNReal.coe_toNNReal hC.ne).ge

/-- One-dimensional specialization (`d = 1`): `[w, v]_{A_{p,ℤ}^+} ≤ (2 * C) ^ p`. -/
theorem discreteOneSidedMuckenhouptConst_one_le_of_weakOpNorm_le {p : ℝ}
    (hp : 1 < p) (w v : (Fin 1 → ℤ) → ℝ≥0∞) (hv : ∀ n, 0 < v n ∧ v n < ∞) {C : ℝ≥0}
    (hC : discreteOneSidedMaximalWeakOpNorm 1 p w v ≤ C) :
    discreteOneSidedMuckenhouptConst 1 p w v ≤ (2 * C : ℝ≥0∞) ^ p := by
  simpa using discreteOneSidedMuckenhouptConst_le_of_weakOpNorm_le hp w v hv hC

/-- Counterexample showing failure of the one-dimensional factor `2 ^ p` in every dimension
`d ≥ 2`: for every `1 < p`, there exist weights `w, v : (Fin d → ℤ) → ℝ≥0∞` with
`∀ n, 0 < v n ∧ v n < ∞` and `C : ℝ≥0` such that `discreteOneSidedMaximalWeakOpNorm d p w v ≤ C`
yet `(2 * C : ℝ≥0∞) ^ p < discreteOneSidedMuckenhouptConst d p w v`. -/
theorem exists_not_discreteOneSidedMuckenhouptConst_le_two_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 < p) :
    ∃ (w v : (Fin d → ℤ) → ℝ≥0∞) (C : ℝ≥0),
      (∀ n, 0 < v n ∧ v n < ∞) ∧
      discreteOneSidedMaximalWeakOpNorm d p w v ≤ C ∧
      (2 * C : ℝ≥0∞) ^ p < discreteOneSidedMuckenhouptConst d p w v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let n₀ : Fin d → ℤ := fun _ ↦ -1
  let m₀ : Fin d → ℤ := fun _ ↦ 1
  let w : (Fin d → ℤ) → ℝ≥0∞ := fun n ↦ if n = n₀ then 1 else 0
  let M : ℝ≥0∞ := ((10 ^ d : ℕ) : ℝ≥0∞) ^ p
  let v : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ if m = m₀ then 1 else M
  let C : ℝ≥0 := ⟨(3 : ℝ)⁻¹ ^ d + (10 : ℝ)⁻¹ ^ d, by positivity⟩
  refine ⟨w, v, C, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m = m₀
    · simp [v, hm]
    · simp only [v, hm, ↓reduceIte, M]
      have h10_pos : (0 : ℝ≥0∞) < ((10 ^ d : ℕ) : ℝ≥0∞) := Nat.cast_pos.2 (by positivity)
      have h10_top : ((10 ^ d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      exact ⟨ENNReal.rpow_pos h10_pos h10_top,
        ENNReal.rpow_lt_top_of_nonneg (y := p) hp0.le h10_top⟩
  · rw [discreteOneSidedMaximalWeakOpNorm_le_iff]
    intro f _ _
    let E : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) (Measure.count.withDensity v)
    have hE_eq : E = (∑' m, v m * ‖f m‖ₑ ^ p) ^ (1 / p) := by
      dsimp [E]
      rw [eLpNorm_count_withDensity_eq v f hq0 hqtop, ENNReal.toReal_ofReal hp0.le]
    have hm₀_le : ‖f m₀‖ₑ ≤ E := by
      have h1 : ‖f m₀‖ₑ ^ p ≤ ∑' m, v m * ‖f m‖ₑ ^ p := by
        calc ‖f m₀‖ₑ ^ p = v m₀ * ‖f m₀‖ₑ ^ p := by simp [v]
          _ ≤ ∑' m, v m * ‖f m‖ₑ ^ p := le_tsum (f := fun m ↦ v m * ‖f m‖ₑ ^ p) m₀
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_pos.2 hp0).le
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
      exact h2.trans_eq hE_eq.symm
    have hm_ne_le : ∀ m, m ≠ m₀ → ‖f m‖ₑ ≤ ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E := by
      intro m hm
      have h1 : (((10 ^ d : ℕ) : ℝ≥0∞) * ‖f m‖ₑ) ^ p ≤ ∑' k, v k * ‖f k‖ₑ ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        calc M * ‖f m‖ₑ ^ p = v m * ‖f m‖ₑ ^ p := by simp [v, hm]
          _ ≤ ∑' k, v k * ‖f k‖ₑ ^ p := le_tsum (f := fun k ↦ v k * ‖f k‖ₑ ^ p) m
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_pos.2 hp0).le
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← hE_eq] at h2
      have h10_pos : (0 : ℝ≥0∞) < ((10 ^ d : ℕ) : ℝ≥0∞) := Nat.cast_pos.2 (by positivity)
      have h10_top : ((10 ^ d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      calc ‖f m‖ₑ = ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * (((10 ^ d : ℕ) : ℝ≥0∞) * ‖f m‖ₑ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h10_pos.ne' h10_top, one_mul]
        _ ≤ ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E := mul_le_mul_right h2 _
    have hM_bound : discreteOneSidedMaximal d f n₀ ≤ (C : ℝ≥0∞) * E := by
      rw [discreteOneSidedMaximal_def]
      refine iSup₂_le fun s hs ↦ ?_
      have hsplit : ∑ m ∈ latticeForwardBox n₀ s, ‖f m‖ₑ ≤
          (if s ≤ 2 then 0 else E) + ((s ^ d : ℕ) : ℝ≥0∞) * (((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E) := by
        by_cases hs2 : s ≤ 2
        · simp only [hs2, ↓reduceIte, zero_add]
          have hm₀_not_mem : m₀ ∉ latticeForwardBox n₀ s := by
            intro hm₀_mem
            have j₀ : Fin d := ⟨0, by omega⟩
            have hj := (mem_latticeForwardBox.1 hm₀_mem j₀).2
            dsimp [m₀, n₀] at hj
            omega
          have hle_each : ∀ m ∈ latticeForwardBox n₀ s, ‖f m‖ₑ ≤ ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E :=
            fun m hm ↦ hm_ne_le m (fun h ↦ hm₀_not_mem (h ▸ hm))
          exact (Finset.sum_le_card_nsmul _ _ _ hle_each).trans_eq
            (by rw [card_latticeForwardBox n₀ hs, nsmul_eq_mul])
        · simp only [hs2, ↓reduceIte]
          calc ∑ m ∈ latticeForwardBox n₀ s, ‖f m‖ₑ
              ≤ ∑ m ∈ latticeForwardBox n₀ s,
                  ((if m = m₀ then E else 0) + ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                by_cases hm : m = m₀
                · subst hm
                  simp only [↓reduceIte]
                  exact le_add_of_le_of_nonneg hm₀_le zero_le
                · simp only [hm, ↓reduceIte, zero_add]
                  exact hm_ne_le m hm
            _ = (∑ m ∈ latticeForwardBox n₀ s, if m = m₀ then E else 0) +
                  ∑ _m ∈ latticeForwardBox n₀ s, ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E :=
                Finset.sum_add_distrib
            _ ≤ E + ((s ^ d : ℕ) : ℝ≥0∞) * (((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E) := by
                refine add_le_add ?_ ?_
                · calc (∑ m ∈ latticeForwardBox n₀ s, if m = m₀ then E else 0)
                      ≤ ∑ _m ∈ ({m₀} : Finset (Fin d → ℤ)), E := by
                        rw [← Finset.sum_filter]
                        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ zero_le)
                        intro m hm
                        simp only [Finset.mem_filter, Finset.mem_singleton] at hm ⊢
                        exact hm.2
                    _ = E := Finset.sum_singleton _ _
                · rw [Finset.sum_const, card_latticeForwardBox n₀ hs, nsmul_eq_mul]
      have hs0 : (s : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.2 (by omega))
      have hstop : (s : ℝ≥0∞) ^ d ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top s)
      calc ((s : ℝ≥0∞) ^ d)⁻¹ * ∑ m ∈ latticeForwardBox n₀ s, ‖f m‖ₑ
          ≤ ((s : ℝ≥0∞) ^ d)⁻¹ *
              ((if s ≤ 2 then 0 else E) + ((s ^ d : ℕ) : ℝ≥0∞) * (((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E)) :=
            mul_le_mul_right hsplit _
        _ = ((s : ℝ≥0∞) ^ d)⁻¹ * (if s ≤ 2 then 0 else E) + ((10 ^ d : ℕ) : ℝ≥0∞)⁻¹ * E := by
            rw [mul_add, Nat.cast_pow, ← mul_assoc, ENNReal.inv_mul_cancel hs0 hstop, one_mul]
        _ ≤ (((3 : ℝ≥0∞) ^ d)⁻¹ + ((10 : ℝ≥0∞) ^ d)⁻¹) * E := by
            rw [add_mul]
            refine add_le_add ?_ (by push_cast; rfl)
            by_cases hs2 : s ≤ 2
            · simp [hs2]
            · simp only [hs2, ↓reduceIte]
              have hs3_nat : 3 ≤ s := by omega
              have hs3 : (3 : ℝ≥0∞) ^ d ≤ (s : ℝ≥0∞) ^ d :=
                pow_le_pow_left₀ zero_le (Nat.cast_le.2 hs3_nat) d
              exact mul_le_mul_left (ENNReal.inv_le_inv.2 hs3) E
        _ = (C : ℝ≥0∞) * E := by
            congr 1
            have hC_eq : (C : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ)⁻¹ ^ d + (10 : ℝ)⁻¹ ^ d) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              rfl
            rw [hC_eq, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp [ENNReal.inv_pow]
    have hLor : eLorentzNorm (discreteOneSidedMaximal d f) (ENNReal.ofReal p) ∞
        (Measure.count.withDensity w) ≤ discreteOneSidedMaximal d f n₀ := by
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop]
      refine iSup₂_le fun t _ ↦ ?_
      have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
      rw [hqinv]
      by_cases htn₀ : ENNReal.ofReal t < discreteOneSidedMaximal d f n₀
      · have hmeas_le : (Measure.count.withDensity w)
            {n | ENNReal.ofReal t < ‖discreteOneSidedMaximal d f n‖ₑ} ≤ 1 := by
          rw [count_withDensity_apply]
          calc ∑' n, {n | ENNReal.ofReal t < ‖discreteOneSidedMaximal d f n‖ₑ}.indicator w n
              ≤ ∑' n, ({n₀} : Set (Fin d → ℤ)).indicator w n := by
                refine tsum_le_tsum fun n ↦ ?_
                by_cases hn : n = n₀
                · subst hn
                  simp only [Set.indicator_apply, Set.mem_singleton_iff, ↓reduceIte, w]
                  split_ifs <;> simp
                · simp [w, hn]
            _ = 1 := by simp [w]
        exact (mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_le (by positivity)) _).trans
          (by simpa using htn₀.le)
      · have hmeas_zero : (Measure.count.withDensity w)
            {n | ENNReal.ofReal t < ‖discreteOneSidedMaximal d f n‖ₑ} = 0 := by
          rw [count_withDensity_apply]
          refine tsum_eq_zero_iff.2 fun n ↦ ?_
          by_cases hnn₀ : n = n₀
          · subst hnn₀
            simp [w, htn₀]
          · simp [w, hnn₀]
        rw [hmeas_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), mul_zero]
        exact zero_le
    exact hLor.trans hM_bound
  · have h_real_lt : (2 : ℝ) * C < (2 : ℝ)⁻¹ ^ d := by
      have h23 : (2 / 3 : ℝ) ^ d ≤ 4 / 9 := by
        calc (2 / 3 : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          _ = 4 / 9 := by norm_num
      have h210 : (2 / 10 : ℝ) ^ d ≤ 1 / 25 := by
        calc (2 / 10 : ℝ) ^ d ≤ (2 / 10 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          _ = 1 / 25 := by norm_num
      have h3_eq : (3 : ℝ)⁻¹ ^ d = (2 / 3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d := by
        rw [← mul_pow]
        norm_num
      have h10_eq : (10 : ℝ)⁻¹ ^ d = (2 / 10 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d := by
        rw [← mul_pow]
        norm_num
      have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
      have hC_coe : (C : ℝ) = (3 : ℝ)⁻¹ ^ d + (10 : ℝ)⁻¹ ^ d := rfl
      calc (2 : ℝ) * C
          = 2 * ((3 : ℝ)⁻¹ ^ d + (10 : ℝ)⁻¹ ^ d) := by rw [hC_coe]
        _ = 2 * (2 / 3 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d + 2 * (2 / 10 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d := by
            rw [h3_eq, h10_eq]
            ring
        _ ≤ 2 * (4 / 9 : ℝ) * (2 : ℝ)⁻¹ ^ d + 2 * (1 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ d := by
            gcongr
        _ = (218 / 225 : ℝ) * (2 : ℝ)⁻¹ ^ d := by ring
        _ < 1 * (2 : ℝ)⁻¹ ^ d := mul_lt_mul_of_pos_right (by norm_num) h2pos
        _ = (2 : ℝ)⁻¹ ^ d := one_mul _
    have h_enn_lt : (2 * C : ℝ≥0∞) < ((2 : ℝ≥0∞) ^ d)⁻¹ := by
      have h1 : (2 * C : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) * C) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
        norm_num
      have h2 : ((2 : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.inv_pow]
        norm_num
      rw [h1, h2]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 h_real_lt
    have h_pow_lt : (2 * C : ℝ≥0∞) ^ p < (((2 : ℝ≥0∞) ^ d)⁻¹) ^ p :=
      ENNReal.rpow_lt_rpow h_enn_lt hp0
    have hn₀_mem : n₀ ∈ latticeCubeNeg (0 : Fin d → ℤ) 2 :=
      mem_latticeCubeNeg.2 fun j ↦ by dsimp [n₀]; omega
    have hm₀_mem : m₀ ∈ latticeCubePos (0 : Fin d → ℤ) 2 :=
      mem_latticeCubePos.2 fun j ↦ by dsimp [m₀]; omega
    have hW_ge : (1 : ℝ≥0∞) ≤ ∑ n ∈ latticeCubeNeg (0 : Fin d → ℤ) 2, w n := by
      calc (1 : ℝ≥0∞) = w n₀ := by simp [w]
        _ ≤ ∑ n ∈ latticeCubeNeg (0 : Fin d → ℤ) 2, w n :=
            Finset.single_le_sum (fun _ _ ↦ zero_le) hn₀_mem
    have hV_ge : (1 : ℝ≥0∞) ≤
        (∑ m ∈ latticeCubePos (0 : Fin d → ℤ) 2, (v m) ^ (-(1 / (p - 1)))) ^ (p - 1) := by
      have hV1 : (1 : ℝ≥0∞) ≤ ∑ m ∈ latticeCubePos (0 : Fin d → ℤ) 2, (v m) ^ (-(1 / (p - 1))) :=
        calc (1 : ℝ≥0∞) = (v m₀) ^ (-(1 / (p - 1))) := by simp [v]
          _ ≤ ∑ m ∈ latticeCubePos (0 : Fin d → ℤ) 2, (v m) ^ (-(1 / (p - 1))) :=
              Finset.single_le_sum (f := fun m ↦ (v m) ^ (-(1 / (p - 1)))) (fun _ _ ↦ zero_le)
                hm₀_mem
      simpa using ENNReal.rpow_le_rpow hV1 (sub_pos.2 hp).le
    have h_ap_ge : (((2 : ℝ≥0∞) ^ d)⁻¹) ^ p ≤ discreteOneSidedMuckenhouptConst d p w v := by
      have hden : ((2 : ℝ≥0∞) ^ d) ^ p = ((2 : ℝ≥0∞) ^ (d * p : ℝ)) := by
        rw [← ENNReal.rpow_natCast (2 : ℝ≥0∞) d, ← ENNReal.rpow_mul]
      rw [ENNReal.inv_rpow, hden, ← one_div, discreteOneSidedMuckenhouptConst_def]
      refine le_trans ?_ (le_iSup₂_of_le (0 : Fin d → ℤ) 2 (le_iSup_of_le (by omega) le_rfl))
      exact ENNReal.div_le_div_right (by simpa using mul_le_mul' hW_ge hV_ge) _
    exact h_pow_lt.trans_le h_ap_ge

end Necessity

end MeasureTheory
