module

public import PaperLib.NumberTheory.BracketingCover.Discrepancy

import PaperLib.NumberTheory.Discrepancy.Hammersley
import PaperLib.Probability.EmpiricalProcess.AnchoredBox
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Upper and Lower Inverse Star Discrepancy Bounds

Unconditional upper and lower bounds for minimal star discrepancy $d^*_\infty(n, d)$ and
`ENat`-valued inverse star discrepancy $n^*_\infty(\varepsilon, d) \in \mathbb{N}_\infty$:

- Half-open vs. closed unit cube equivalence for star discrepancy and `minStarDiscrepancy`;
- Unconditional Heinrich--Novak--Wasilkowski--Woźniakowski (HNWW) upper bounds
  $d^*_\infty(n, d) \le C \sqrt{d / n}$ and $n^*_\infty(\varepsilon, d) \le C d \varepsilon^{-2}$
  derived from the dimension-optimal expected star discrepancy bound;
- Unconditional Hinrichs--Steinerberger linear lower bound
  $n^*_\infty(\varepsilon, d) \ge c d \varepsilon^{-1}$ for $d \ge 1$ and small $\varepsilon > 0$,
  via exponential tilting on fibers of the anchored-box trace and Sauer--Shelah--Perles;
- Fixed-dimension Hammersley inverse upper bound
  $n^*_\infty(\varepsilon, d) \le C_d \varepsilon^{-1} (1 + \log \varepsilon^{-1})^{d - 1}$;
- Concrete positive, lower-bound, and $\varepsilon \le 1$ guard sharpness witnesses.

## Main declarations

* `NumberTheory.BracketingCover.exists_unitCube_starDiscrepancy_le_add`,
  `NumberTheory.BracketingCover.minStarDiscrepancy_eq_sInf_unitCube`,
  `NumberTheory.BracketingCover.exists_unitCube_starDiscrepancy_lt_of_minStarDiscrepancy_lt`:
  equivalence between point configurations in $[0, 1)^d$ and $[0, 1]^d$.
* `NumberTheory.BracketingCover.exists_minStarDiscrepancy_le_sqrt_div`,
  `NumberTheory.BracketingCover.exists_invStarDiscrepancy_le_ceil_mul_dim_div_sq`,
  `NumberTheory.BracketingCover.exists_invStarDiscrepancy_le_mul_dim_div_sq`:
  unconditional HNWW upper bounds $d^*_\infty(n, d) \le C\sqrt{d/n}$ and
  $n^*_\infty(\varepsilon, d) \le C d \varepsilon^{-2}$.
* `NumberTheory.BracketingCover.exists_mul_dim_div_le_invStarDiscrepancy_toNat`,
  `NumberTheory.BracketingCover.exists_mul_dim_div_le_invStarDiscrepancy`:
  unconditional Hinrichs--Steinerberger linear lower bound
  $c d \varepsilon^{-1} \le n^*_\infty(\varepsilon, d)$.
* `NumberTheory.BracketingCover.exists_invStarDiscrepancy_le_mul_inv_mul_log_pow`:
  fixed-dimension Hammersley inverse star discrepancy upper bound.
* `NumberTheory.BracketingCover.invStarDiscrepancy_three_fourths_two_le`,
  `NumberTheory.BracketingCover.invStarDiscrepancy_half_two_le`,
  `NumberTheory.BracketingCover.one_lt_invStarDiscrepancy_half_two`,
  `NumberTheory.BracketingCover.not_invStarDiscrepancy_toNat_le_mul_dim_div_sq_unbounded_eps`:
  concrete positive, lower-bound, and $\varepsilon \le 1$ guard sharpness witnesses.

## References

* Josef Dick, *Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy*,
  arXiv:2607.23571 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory hiding zero_mem_unitCube
open scoped BigOperators ENNReal NNReal Topology

namespace NumberTheory.BracketingCover

/-! ### 1. Half-Open vs. Closed Unit Cube Equivalence -/

section UnitCubeEquivalence

private lemma unitCube_subset_closedUnitCube (d : ℕ) :
    unitCube d ⊆ closedUnitCube d := fun _ hx ↦
  mem_closedUnitCube_iff.mpr fun i ↦
    ⟨(mem_unitCube.mp hx i).1, (mem_unitCube.mp hx i).2.le⟩

private lemma zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩

private lemma mem_unitCube_of_mem_anchoredBox {d : ℕ} {x t : Fin d → ℝ}
    (ht : t ∈ closedUnitCube d) (hx : x ∈ anchoredBox t) : x ∈ unitCube d :=
  mem_unitCube.mpr fun i ↦
    ⟨(mem_anchoredBox_iff.mp hx i).1,
      (mem_anchoredBox_iff.mp hx i).2.trans_le (mem_closedUnitCube_iff.mp ht i).2⟩

private lemma notMem_anchoredBox_of_notMem_unitCube {d : ℕ} {x t : Fin d → ℝ}
    (hnunit : x ∉ unitCube d) (ht : t ∈ closedUnitCube d) :
    x ∉ anchoredBox t := by
  intro hx
  exact hnunit (mem_unitCube_of_mem_anchoredBox ht hx)

/-- Any configuration in the closed unit cube $[0, 1]^d$ can be perturbed into the half-open unit
cube $[0, 1)^d$ while increasing normalized star discrepancy by at most any $\delta > 0$. -/
theorem exists_unitCube_starDiscrepancy_le_add {n d : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ k, P k ∈ closedUnitCube d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Fin n → Fin d → ℝ, (∀ k, Q k ∈ unitCube d) ∧
      starDiscrepancy Q ≤ starDiscrepancy P + δ := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨P, fun k ↦ mem_unitCube.mpr fun i ↦ i.elim0, ?_⟩
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨P, fun k ↦ k.elim0, ?_⟩
    linarith
  set δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_δ : δ' ≤ δ := min_le_left δ (1 / 2)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set r : ℝ := 1 - δ' / (2 * (d : ℝ))
  have hstep_pos : 0 < δ' / (2 * (d : ℝ)) := div_pos hδ'_pos (by positivity)
  have hstep_le : δ' / (2 * (d : ℝ)) ≤ 1 / 4 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt_one : r < 1 := by dsimp only [r]; linarith
  have hr_pow : 1 - δ' / 2 ≤ r ^ d := by
    have hbern := one_add_mul_le_pow (a := -(δ' / (2 * (d : ℝ)))) (by linarith) d
    have hr_eq : 1 + -(δ' / (2 * (d : ℝ))) = r := by dsimp only [r]; ring
    have hmul_eq : 1 + (d : ℝ) * -(δ' / (2 * (d : ℝ))) = 1 - δ' / 2 := by
      field_simp [hd_pos.ne']; ring
    rwa [hr_eq, hmul_eq] at hbern
  let q₀ : Fin d → ℝ := fun _ ↦ r
  have hq₀ : q₀ ∈ unitCube d := mem_unitCube.mpr fun _ ↦ ⟨hr_pos.le, hr_lt_one⟩
  let Q : Fin n → Fin d → ℝ := fun k ↦ if P k ∈ unitCube d then P k else q₀
  have hQ_mem : ∀ k, Q k ∈ unitCube d := fun k ↦ by
    dsimp only [Q]; split_ifs with hk
    · exact hk
    · exact hq₀
  refine ⟨Q, hQ_mem, ?_⟩
  rw [starDiscrepancy_def]
  refine discrepancy_le_of_forall Q
    (add_nonneg (starDiscrepancy_nonneg P) hδ.le) fun B hB ↦ ?_
  rcases mem_anchoredBoxes_iff.mp hB with ⟨t, ht, rfl⟩
  have hP_le : |normLocalDiscrepancy P (anchoredBox t)| ≤ starDiscrepancy P := by
    rw [starDiscrepancy_def]
    exact abs_normLocalDiscrepancy_le_discrepancy P
      (mem_anchoredBoxes_iff.mpr ⟨t, ht, rfl⟩) (bddAbove_image_anchoredBoxes P)
  by_cases ht_all : ∀ i : Fin d, r < t i
  · have hcnt_le : Discrepancy.pointCount P (anchoredBox t) ≤
        Discrepancy.pointCount Q (anchoredBox t) := by
      rw [Discrepancy.pointCount_eq_card_filter, Discrepancy.pointCount_eq_card_filter]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hk_u : P k ∈ unitCube d := mem_unitCube_of_mem_anchoredBox ht hk
      dsimp only [Q]
      simp only [hk_u, ↓reduceIte]
      exact hk
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hupper : normLocalDiscrepancy Q (anchoredBox t) ≤ starDiscrepancy P + δ := by
      rw [normLocalDiscrepancy_eq_sub Q _ hn.ne']
      have hP_sub := (le_abs_self _).trans hP_le
      rw [normLocalDiscrepancy_eq_sub P _ hn.ne'] at hP_sub
      have hcnt_div : (Discrepancy.pointCount P (anchoredBox t) : ℝ) / (n : ℝ) ≤
          (Discrepancy.pointCount Q (anchoredBox t) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) hnr.le
      linarith
    have hvol_ge : 1 - δ' / 2 ≤ volume.real (anchoredBox t) := by
      rw [volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_def]
      have hprod : r ^ d ≤ ∏ i : Fin d, t i := by
        calc r ^ d = ∏ _ : Fin d, r := by simp
          _ ≤ ∏ i : Fin d, t i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hr_pos.le) fun i _ ↦ (ht_all i).le
      exact hr_pow.trans hprod
    have hlower : -normLocalDiscrepancy Q (anchoredBox t) ≤ starDiscrepancy P + δ := by
      rw [neg_normLocalDiscrepancy_eq_sub Q _ hn.ne']
      have hcnt_div : (Discrepancy.pointCount Q (anchoredBox t) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hnr).mpr (Nat.cast_le.mpr (Discrepancy.pointCount_le Q (anchoredBox t)))
      have hP_nn : 0 ≤ starDiscrepancy P := starDiscrepancy_nonneg P
      linarith
    exact abs_le.mpr ⟨by linarith, hupper⟩
  · push Not at ht_all
    rcases ht_all with ⟨i₀, hi₀⟩
    have hq₀_not : q₀ ∉ anchoredBox t := fun hq ↦
      hi₀.not_gt (mem_anchoredBox_iff.mp hq i₀).2
    have hcnt_eq : Discrepancy.pointCount Q (anchoredBox t) =
        Discrepancy.pointCount P (anchoredBox t) := by
      rw [Discrepancy.pointCount_eq_card_filter, Discrepancy.pointCount_eq_card_filter]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [Q]
      by_cases hk : P k ∈ unitCube d
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact ⟨fun hq ↦ (hq₀_not hq).elim,
          fun hp ↦ (notMem_anchoredBox_of_notMem_unitCube hk ht hp).elim⟩
    have hnorm_eq : normLocalDiscrepancy Q (anchoredBox t) =
        normLocalDiscrepancy P (anchoredBox t) := by
      rw [normLocalDiscrepancy_def, normLocalDiscrepancy_def,
        Discrepancy.localDiscrepancy_def, Discrepancy.localDiscrepancy_def, hcnt_eq]
    rw [hnorm_eq]
    linarith

/-- Minimal star discrepancy over the closed unit cube $[0, 1]^d$ equals the infimum over the
half-open unit cube $[0, 1)^d$. -/
theorem minStarDiscrepancy_eq_sInf_unitCube (n d : ℕ) :
    minStarDiscrepancy n d = sInf ((fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ unitCube d}) := by
  let Sopen : Set ℝ := (fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
    {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ unitCube d}
  have hSopen_ne : Sopen.Nonempty :=
    ⟨starDiscrepancy (fun _ : Fin n ↦ (0 : Fin d → ℝ)), fun _ ↦ 0,
      fun _ ↦ zero_mem_unitCube d, rfl⟩
  have hsub : Sopen ⊆ (fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d} := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P, fun k ↦ unitCube_subset_closedUnitCube d (hP k), rfl⟩
  have hle1 : minStarDiscrepancy n d ≤ sInf Sopen := by
    rw [minStarDiscrepancy_def]
    exact csInf_le_csInf (bddBelow_image_starDiscrepancy n d) hSopen_ne hsub
  have hSopen_bdd : BddBelow Sopen := (bddBelow_image_starDiscrepancy n d).mono hsub
  have hle2 : sInf Sopen ≤ minStarDiscrepancy n d := by
    refine le_minStarDiscrepancy_iff.mpr fun P hP ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨Q, hQ, hQ_le⟩ := exists_unitCube_starDiscrepancy_le_add hP hδ
    exact (csInf_le hSopen_bdd ⟨Q, hQ, rfl⟩).trans hQ_le
  exact le_antisymm hle1 hle2

/-- Any strict upper bound `minStarDiscrepancy n d < r` is witnessed by a point configuration in
the half-open unit cube $[0, 1)^d$. -/
theorem exists_unitCube_starDiscrepancy_lt_of_minStarDiscrepancy_lt {n d : ℕ} {r : ℝ}
    (h : minStarDiscrepancy n d < r) :
    ∃ P : Fin n → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧ starDiscrepancy P < r := by
  rw [minStarDiscrepancy_eq_sInf_unitCube] at h
  have hne : ((fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ unitCube d}).Nonempty :=
    ⟨starDiscrepancy (fun _ : Fin n ↦ (0 : Fin d → ℝ)), fun _ ↦ 0,
      fun _ ↦ zero_mem_unitCube d, rfl⟩
  obtain ⟨_, ⟨P, hP, rfl⟩, hPr⟩ := (csInf_lt_iff (by
    refine ⟨0, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ starDiscrepancy_nonneg Q⟩) hne).mp h
  exact ⟨P, hP, hPr⟩

end UnitCubeEquivalence

/-! ### 2. Unconditional HNWW Upper Bounds -/

section UnconditionalHNWW

private lemma exists_mem_closedUnitCube_linfStarDiscrepancy_le_of_integral_le {d n : ℕ}
    {B : ℝ}
    (hInt : ∫ P : Fin n → Fin d → ℝ, Discrepancy.linfStarDiscrepancy P
      ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.uniformCubeMeasure d) ≤ B) :
    ∃ P : Fin n → Fin d → ℝ, (∀ k, P k ∈ closedUnitCube d) ∧
      Discrepancy.linfStarDiscrepancy P ≤ B := by
  let μ : Measure (Fin n → Fin d → ℝ) :=
    Measure.pi fun _ : Fin n ↦ ProbabilityTheory.uniformCubeMeasure d
  have hprob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hae_mem : ∀ᵐ P ∂μ, ∀ k : Fin n, P k ∈ closedUnitCube d := by
    rw [ae_all_iff]
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.uniformCubeMeasure d) k
    have hae_k := hmp.quasiMeasurePreserving.ae (ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure d)
    filter_upwards [hae_k] with P hPk
    rwa [closedUnitCube_def]
  have hf_int : Integrable (fun P : Fin n → Fin d → ℝ ↦ Discrepancy.linfStarDiscrepancy P) μ := by
    refine Integrable.of_bound
      (ProbabilityTheory.measurable_linfStarDiscrepancy d n).aestronglyMeasurable (n : ℝ) ?_
    refine ae_of_all μ fun P ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Discrepancy.linfStarDiscrepancy_nonneg P)]
    exact Discrepancy.linfStarDiscrepancy_le_card P
  by_contra! hgt
  let g : (Fin n → Fin d → ℝ) → ℝ := fun P ↦ Discrepancy.linfStarDiscrepancy P - B
  have hg_pos : ∀ᵐ P ∂μ, 0 < g P := by
    filter_upwards [hae_mem] with P hP
    exact sub_pos.mpr (hgt P hP)
  have hg_nonneg : ∀ᵐ P ∂μ, 0 ≤ g P := hg_pos.mono fun _ h ↦ h.le
  have hg_int : Integrable g μ := hf_int.sub (integrable_const B)
  have hg_integral_nonneg : 0 ≤ ∫ P, g P ∂μ := integral_nonneg_of_ae hg_nonneg
  have hg_integral_le : ∫ P, g P ∂μ ≤ 0 := by
    dsimp only [g]
    rw [integral_sub hf_int (integrable_const B), integral_const, probReal_univ, one_smul]
    linarith
  have hg_ae_zero : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp
      (le_antisymm hg_integral_le hg_integral_nonneg)
  have hfalse : ∀ᵐ P ∂μ, False := by
    filter_upwards [hg_pos, hg_ae_zero] with P hpos h0
    exact hpos.ne' h0
  rw [ae_iff] at hfalse
  simp at hfalse

/-- Unconditional Heinrich--Novak--Wasilkowski--Woźniakowski discrepancy upper bound:
there exists a universal constant $C > 0$ such that $d^*_\infty(n, d) \le C \sqrt{d / n}$ for
all $d \in \mathbb{N}$ and $n \ge 1$. -/
theorem exists_minStarDiscrepancy_le_sqrt_div :
    ∃ C > 0, ∀ d n : ℕ, 1 ≤ n → minStarDiscrepancy n d ≤ C * Real.sqrt ((d : ℝ) / (n : ℝ)) := by
  obtain ⟨C, hC, hInt⟩ := ProbabilityTheory.exists_integral_pi_linfStarDiscrepancy_le_sqrt_mul_dim
  refine ⟨C, hC, fun d n hn ↦ ?_⟩
  obtain ⟨P, hP_mem, hP_disc⟩ :=
    exists_mem_closedUnitCube_linfStarDiscrepancy_le_of_integral_le (hInt d n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstar_le : starDiscrepancy P ≤ C * Real.sqrt ((d : ℝ) / (n : ℝ)) := by
    rw [starDiscrepancy_eq_linfStarDiscrepancy_div]
    refine (div_le_div_of_nonneg_right hP_disc hn_pos.le).trans_eq ?_
    rw [mul_div_assoc]
    congr 1
    have hsqrt_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_div (Nat.cast_nonneg d)]
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    nth_rw 2 [hsqrt_n]
    field_simp [hs_ne]
  exact (minStarDiscrepancy_le_of_mem_closedUnitCube hP_mem).trans hstar_le

/-- Unconditional HNWW ceiling bound on inverse star discrepancy: there exists a universal
constant $C > 0$ such that $n^*_\infty(\varepsilon, d) \le \lceil C d \varepsilon^{-2} \rceil$
for all $d \ge 1$ and $\varepsilon > 0$. -/
theorem exists_invStarDiscrepancy_le_ceil_mul_dim_div_sq :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
      invStarDiscrepancy ε d ≤ (⌈C * (d : ℝ) * ε⁻¹ ^ 2⌉₊ : ℕ∞) := by
  obtain ⟨C₀, hC₀, hdisc⟩ := exists_minStarDiscrepancy_le_sqrt_div
  exact ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun d hd ε hε ↦
    invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le hd hC₀ hε (fun n hn ↦ hdisc d n hn)⟩

/-- Unconditional HNWW inverse star discrepancy upper bound: there exists a universal constant
$C > 0$ such that $n^*_\infty(\varepsilon, d) \le C d \varepsilon^{-2}$ for all $d \ge 1$ and
$0 < \varepsilon \le 1$. -/
theorem exists_invStarDiscrepancy_le_mul_dim_div_sq :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C * (d : ℝ) * ε⁻¹ ^ 2 := by
  obtain ⟨C₀, hC₀, hceil⟩ := exists_invStarDiscrepancy_le_ceil_mul_dim_div_sq
  let C₁ : ℝ := max 1 C₀
  have hC₁_ge : 1 ≤ C₁ := le_max_left 1 C₀
  have hC₀_le : C₀ ≤ C₁ := le_max_right 1 C₀
  refine ⟨2 * C₁, by positivity, fun d hd ε hε hε1 ↦ ?_⟩
  have h1 : (invStarDiscrepancy ε d).toNat ≤ ⌈C₀ * (d : ℝ) * ε⁻¹ ^ 2⌉₊ :=
    ENat.toNat_le_of_le_natCast (hceil d hd ε hε)
  have h2 : ⌈C₀ * (d : ℝ) * ε⁻¹ ^ 2⌉₊ ≤ ⌈C₁ * (d : ℝ) * ε⁻¹ ^ 2⌉₊ :=
    Nat.ceil_mono (by gcongr)
  set x : ℝ := C₁ * (d : ℝ) * ε⁻¹ ^ 2
  have hx_ge_one : 1 ≤ x := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hinv2 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ hinv1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ C₁ * (d : ℝ) * ε⁻¹ ^ 2 := by gcongr
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have htoNat_le : ((invStarDiscrepancy ε d).toNat : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
    exact_mod_cast h1.trans h2
  linarith

end UnconditionalHNWW

/-! ### 3. Unconditional Hinrichs–Steinerberger Linear Lower Bound -/

section HinrichsLowerBound

private lemma sum_exp_neg_abs_sub_le {K : ℕ} {lam : ℝ} (hlam : 0 < lam) (a₀ : Fin K) :
    ∑ x : Fin K, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) ≤
      2 * (1 + 1 / lam) := by
  classical
  let S₁ : Finset (Fin K) := Finset.univ.filter fun x : Fin K ↦ x.val ≤ a₀.val
  let S₂ : Finset (Fin K) := Finset.univ.filter fun x : Fin K ↦ a₀.val < x.val
  have hsplit : ∑ x : Fin K, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) =
      (∑ x ∈ S₁, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|)) +
        (∑ x ∈ S₂, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin K ↦ x.val ≤ a₀.val)]
    congr 1
    refine Finset.sum_congr (by ext x; simp [S₂]) fun _ _ ↦ rfl
  let q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hS₁ : ∑ x ∈ S₁, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) ≤
      ∑ m ∈ Finset.range K, q ^ m := by
    have himg : S₁.image (fun x ↦ a₀.val - x.val) ⊆ Finset.range K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
      rw [Finset.mem_range]
      exact Nat.lt_of_le_of_lt (Nat.sub_le a₀.val x.val) a₀.isLt
    have hinj : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₁, a₀.val - x₁.val = a₀.val - x₂.val → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.val ≤ a₀.val := (Finset.mem_filter.mp hx₁).2
      have h2 : x₂.val ≤ a₀.val := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    have hsum_eq : ∑ x ∈ S₁, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) =
        ∑ m ∈ S₁.image (fun x ↦ a₀.val - x.val), q ^ m := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x.val ≤ a₀.val := (Finset.mem_filter.mp hx).2
      have hx_le_r : (x.val : ℝ) ≤ (a₀.val : ℝ) := Nat.cast_le.mpr hx_le
      rw [abs_of_nonneg (sub_nonneg.mpr hx_le_r), ← Nat.cast_sub hx_le,
        mul_comm (-lam), Real.exp_natCast_mul]
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity)
  have hS₂ : ∑ x ∈ S₂, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) ≤
      ∑ m ∈ Finset.range K, q ^ m := by
    have himg : S₂.image (fun x ↦ x.val - a₀.val) ⊆ Finset.range K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
      rw [Finset.mem_range]
      exact Nat.lt_of_le_of_lt (Nat.sub_le x.val a₀.val) x.isLt
    have hinj : ∀ x₁ ∈ S₂, ∀ x₂ ∈ S₂, x₁.val - a₀.val = x₂.val - a₀.val → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : a₀.val < x₁.val := (Finset.mem_filter.mp hx₁).2
      have h2 : a₀.val < x₂.val := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    have hsum_eq : ∑ x ∈ S₂, Real.exp (-lam * |(a₀.val : ℝ) - (x.val : ℝ)|) =
        ∑ m ∈ S₂.image (fun x ↦ x.val - a₀.val), q ^ m := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_gt : a₀.val < x.val := (Finset.mem_filter.mp hx).2
      have hx_ge_r : (a₀.val : ℝ) ≤ (x.val : ℝ) := Nat.cast_le.mpr hx_gt.le
      rw [abs_of_nonpos (sub_nonpos.mpr hx_ge_r), neg_sub, ← Nat.cast_sub hx_gt.le,
        mul_comm (-lam), Real.exp_natCast_mul]
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity)
  have hgeom : ∑ m ∈ Finset.range K, q ^ m ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt_one.ne]
    have hq_nonneg : 0 ≤ q ^ K := pow_nonneg hq_pos.le K
    have hsub_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
    rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
      have hne' : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
      field_simp [hne, hne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  have hinv_le : 1 / (1 - q) ≤ 1 + 1 / lam := by
    have hexp_le : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
    have hq_le : q ≤ (1 + lam)⁻¹ := by
      rw [show q = (Real.exp lam)⁻¹ from Real.exp_neg lam]
      exact (inv_le_inv₀ (Real.exp_pos lam) (by linarith)).mpr hexp_le
    have h1q : lam / (1 + lam) ≤ 1 - q := by
      have heq : 1 - (1 + lam)⁻¹ = lam / (1 + lam) := by
        have hne : 1 + lam ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have hsub_pos : 0 < lam / (1 + lam) := div_pos hlam (by linarith)
    have h1_le : 1 / (1 - q) ≤ 1 / (lam / (1 + lam)) :=
      one_div_le_one_div_of_le hsub_pos h1q
    refine h1_le.trans_eq ?_
    have hne1 : 1 + lam ≠ 0 := by linarith
    field_simp [hlam.ne', hne1]; ring
  linarith

private lemma hinrichs_steinerberger_core {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 500)
    (hdisc : Discrepancy.linfStarDiscrepancy P ≤ (N : ℝ) * η) :
    d ≤ N ∧ (1 / (600 : ℝ)) * (d : ℝ) * (η / 2)⁻¹ ≤ (N : ℝ) := by
  classical
  let K : ℕ := ⌈1 / η⌉₊
  have hK_ge : (500 : ℝ) ≤ (K : ℝ) := by
    have h500 : (500 : ℝ) ≤ 1 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
    exact h500.trans (Nat.le_ceil _)
  have hK_nat : 500 ≤ K := by exact_mod_cast hK_ge
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hKη_ge : 1 ≤ (K : ℝ) * η := by
    have h1 : 1 / η ≤ K := Nat.le_ceil _
    exact (div_le_iff₀ hη_pos).mp h1
  have hKη_le : (K : ℝ) * η ≤ 501 / 500 := by
    have h1 : (K : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (K : ℝ) * η < (1 / η + 1) * η := mul_lt_mul_of_pos_right h1 hη_pos
    rw [add_mul, div_mul_cancel₀ _ hη_pos.ne', one_mul] at h2
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let r : ℝ := 1 - 1 / (2 * (d : ℝ))
  have hr_half : 1 / 2 ≤ r := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hinv : 1 / (2 * (d : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    dsimp only [r]; linarith
  have hr_lt_one : r < 1 := by
    have hpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
    dsimp only [r]; linarith
  have hr_pow : 1 / 2 ≤ r ^ (d - 1) := by
    have hbern := one_add_mul_le_pow (a := -(1 / (2 * (d : ℝ)))) (by linarith [hr_half]) (d - 1)
    have hr_eq : 1 + -(1 / (2 * (d : ℝ))) = r := by dsimp only [r]; ring
    rw [hr_eq] at hbern
    have hsub_le : ((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
      have hdm : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    have heq : 1 + ((d - 1 : ℕ) : ℝ) * -(1 / (2 * (d : ℝ))) =
        1 - ((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)) := by ring
    linarith
  let corner : (Fin d → Fin K) → (Fin d → ℝ) := fun a i ↦ r + (1 - r) * (a i : ℝ) / (K : ℝ)
  have hcorner_ge : ∀ a i, r ≤ corner a i := fun a i ↦ by
    dsimp only [corner]
    have h1r : 0 ≤ 1 - r := by linarith [hr_lt_one]
    have hnonneg : 0 ≤ (1 - r) * (a i : ℝ) / (K : ℝ) := by positivity
    linarith
  have hcorner_mem : ∀ a, corner a ∈ closedUnitCube d := fun a ↦
    mem_closedUnitCube_iff.mpr fun i ↦ by
      refine ⟨by linarith [hr_half, hcorner_ge a i], ?_⟩
      dsimp only [corner]
      have h1r : 0 ≤ 1 - r := by linarith [hr_lt_one]
      have ha_le : (a i : ℝ) / (K : ℝ) ≤ 1 :=
        (div_le_one hK_real_pos).mpr (Nat.cast_le.mpr (a i).isLt.le)
      have hmul : (1 - r) * (a i : ℝ) / (K : ℝ) ≤ 1 - r := by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right h1r ha_le
      linarith
  have hdiff_eq : ∀ a b : Fin d → Fin K, ∀ i : Fin d,
      |corner a i - corner b i| = (1 / (2 * (d : ℝ) * (K : ℝ))) * |(a i : ℝ) - (b i : ℝ)| := by
    intro a b i
    have h1r : 1 - r = 1 / (2 * (d : ℝ)) := by dsimp only [r]; ring
    have heq : corner a i - corner b i =
        (1 / (2 * (d : ℝ) * (K : ℝ))) * ((a i : ℝ) - (b i : ℝ)) := by
      dsimp only [corner]; rw [h1r]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  let traceMap : (Fin d → Fin K) → Finset (Fin N) := fun a ↦
    Finset.univ.filter fun k : Fin N ↦ P k ∈ anchoredBox (corner a)
  have htrace_mem : ∀ a, traceMap a ∈ ProbabilityTheory.tupleTrace (anchoredBoxes d) P := fun a ↦
    ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨anchoredBox (corner a), mem_anchoredBoxes_iff.mpr ⟨corner a, hcorner_mem a, rfl⟩,
        fun k ↦ by simp [traceMap]⟩
  have hfiber_sum : ∀ a b : Fin d → Fin K, traceMap a = traceMap b →
      ∑ i : Fin d, |(a i : ℝ) - (b i : ℝ)| ≤ 16 * (d : ℝ) * (K : ℝ) * η := by
    intro a b hab
    have htr : ∀ k : Fin N, P k ∈ anchoredBox (corner a) ↔ P k ∈ anchoredBox (corner b) := by
      intro k
      have hk := Finset.ext_iff.mp hab k
      simpa [traceMap] using hk
    have hstab := ProbabilityTheory.mul_volume_real_symmDiff_anchoredBox_le_of_trace_eq
      (hcorner_mem a) (hcorner_mem b) htr
    have hcoord := ProbabilityTheory.sum_abs_sub_mul_pow_le_volume_real_symmDiff_anchoredBox
      (r := r) (by linarith [hr_half]) (hcorner_ge a) (hcorner_ge b)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_coord : (N : ℝ) * (r ^ (d - 1) * ∑ i : Fin d, |corner a i - corner b i|) ≤
        4 * ((N : ℝ) * η) :=
      (mul_le_mul_of_nonneg_left hcoord hN_pos.le).trans (hstab.trans (by linarith [hdisc]))
    have hhalf_sum : (1 / 2 : ℝ) * ∑ i : Fin d, |corner a i - corner b i| ≤ 4 * η := by
      have hdiv : r ^ (d - 1) * ∑ i : Fin d, |corner a i - corner b i| ≤ 4 * η := by
        nlinarith [hN_pos]
      have hsum_nn : 0 ≤ ∑ i : Fin d, |corner a i - corner b i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [hr_pow]
    have hrew : ∑ i : Fin d, |corner a i - corner b i| =
        (1 / (2 * (d : ℝ) * (K : ℝ))) * ∑ i : Fin d, |(a i : ℝ) - (b i : ℝ)| := by
      simp_rw [hdiff_eq, ← Finset.mul_sum]
    rw [hrew] at hhalf_sum
    have hpos_den : 0 < 2 * (d : ℝ) * (K : ℝ) := by positivity
    calc ∑ i : Fin d, |(a i : ℝ) - (b i : ℝ)|
        = (2 * (d : ℝ) * (K : ℝ)) *
            ((1 / (2 * (d : ℝ) * (K : ℝ))) * ∑ i : Fin d, |(a i : ℝ) - (b i : ℝ)|) := by
          field_simp [hpos_den.ne']
      _ ≤ (2 * (d : ℝ) * (K : ℝ)) * (8 * η) := by nlinarith
      _ = 16 * (d : ℝ) * (K : ℝ) * η := by ring
  let lam : ℝ := 1 / (16 * (K : ℝ) * η)
  have hlam_pos : 0 < lam := by positivity
  have hfiber_card : ∀ S : Finset (Fin N),
      ((Finset.univ.filter fun a : Fin d → Fin K ↦ traceMap a = S).card : ℝ) ≤
        (100 : ℝ) ^ d := by
    intro S
    let F : Finset (Fin d → Fin K) := Finset.univ.filter fun a ↦ traceMap a = S
    by_cases hF : F.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hF
      have ha₀_eq : traceMap a₀ = S := (Finset.mem_filter.mp ha₀).2
      have hlow : (F.card : ℝ) * Real.exp (-(d : ℝ)) ≤
          ∑ b ∈ F, Real.exp (-lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun b hb ↦ Real.exp_le_exp.mpr ?_
        have htr_ab : traceMap a₀ = traceMap b := ha₀_eq.trans (Finset.mem_filter.mp hb).2.symm
        have hsum_le := hfiber_sum a₀ b htr_ab
        have hmul : lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)| ≤ (d : ℝ) := by
          dsimp only [lam]
          have hden : 0 < 16 * (K : ℝ) * η := by positivity
          calc (1 / (16 * (K : ℝ) * η)) * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|
              ≤ (1 / (16 * (K : ℝ) * η)) * (16 * (d : ℝ) * (K : ℝ) * η) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (d : ℝ) := by field_simp [hden.ne']
        linarith
      have hup_sub : ∑ b ∈ F, Real.exp (-lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|) ≤
          ∑ b : Fin d → Fin K,
            Real.exp (-lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun _ _ _ ↦ (Real.exp_pos _).le
      have hprod_eq : ∑ b : Fin d → Fin K,
            Real.exp (-lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|) =
          ∏ i : Fin d, ∑ x : Fin K, Real.exp (-lam * |(a₀ i : ℝ) - (x : ℝ)|) := by
        have hterm : ∀ b : Fin d → Fin K,
            Real.exp (-lam * ∑ i : Fin d, |(a₀ i : ℝ) - (b i : ℝ)|) =
              ∏ i : Fin d, Real.exp (-lam * |(a₀ i : ℝ) - (b i : ℝ)|) := fun b ↦ by
          rw [Finset.mul_sum, Real.exp_sum]
        simp_rw [hterm]
        exact (Fintype.prod_sum
          fun (i : Fin d) (x : Fin K) ↦ Real.exp (-lam * |(a₀ i : ℝ) - (x.val : ℝ)|)).symm
      have h1d_le : ∀ i : Fin d,
          ∑ x : Fin K, Real.exp (-lam * |(a₀ i : ℝ) - (x : ℝ)|) ≤ 36 := fun i ↦ by
        refine (sum_exp_neg_abs_sub_le hlam_pos (a₀ i)).trans ?_
        have h1lam : 1 / lam = 16 * (K : ℝ) * η := by dsimp only [lam]; field_simp
        rw [h1lam]
        linarith [hKη_le]
      have hprod_le : ∏ i : Fin d, ∑ x : Fin K, Real.exp (-lam * |(a₀ i : ℝ) - (x : ℝ)|) ≤
          (36 : ℝ) ^ d := by
        calc ∏ i : Fin d, ∑ x : Fin K, Real.exp (-lam * |(a₀ i : ℝ) - (x : ℝ)|)
            ≤ ∏ _ : Fin d, (36 : ℝ) := Finset.prod_le_prod₀
              (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (fun i _ ↦ h1d_le i)
          _ = (36 : ℝ) ^ d := by simp
      have hcard_exp : (F.card : ℝ) ≤ (36 * Real.exp 1) ^ d := by
        have hexp_pos : 0 < Real.exp (-(d : ℝ)) := Real.exp_pos _
        have h1 : (F.card : ℝ) * Real.exp (-(d : ℝ)) ≤ (36 : ℝ) ^ d :=
          hlow.trans (hup_sub.trans (hprod_eq.symm ▸ hprod_le))
        have h2 : (F.card : ℝ) ≤ (36 : ℝ) ^ d * Real.exp (d : ℝ) := by
          calc (F.card : ℝ) = (F.card : ℝ) * Real.exp (-(d : ℝ)) * Real.exp (d : ℝ) := by
                rw [mul_assoc, ← Real.exp_add]; simp
            _ ≤ (36 : ℝ) ^ d * Real.exp (d : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        refine h2.trans_eq ?_
        rw [show Real.exp (d : ℝ) = (Real.exp 1) ^ d by
          rw [← Real.exp_natCast_mul, mul_one], ← mul_pow]
      have hexp1_lt : 36 * Real.exp 1 ≤ 100 := by
        linarith [Real.exp_one_lt_d9]
      exact hcard_exp.trans (pow_le_pow_left₀ (by positivity) hexp1_lt d)
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      change (F.card : ℝ) ≤ (100 : ℝ) ^ d
      rw [hF, Finset.card_empty, Nat.cast_zero]
      positivity
  have hK_pow_le : (K : ℝ) ^ d ≤
      ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) * (100 : ℝ) ^ d := by
    have huniv_card : K ^ d = ∑ S ∈ ProbabilityTheory.tupleTrace (anchoredBoxes d) P,
        (Finset.univ.filter fun a : Fin d → Fin K ↦ traceMap a = S).card := by
      have hc := Finset.card_eq_sum_card_fiberwise (f := traceMap)
        (s := (Finset.univ : Finset (Fin d → Fin K)))
        (t := ProbabilityTheory.tupleTrace (anchoredBoxes d) P) fun a _ ↦ htrace_mem a
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hc
    have hc_real : (K : ℝ) ^ d = ∑ S ∈ ProbabilityTheory.tupleTrace (anchoredBoxes d) P,
        ((Finset.univ.filter fun a : Fin d → Fin K ↦ traceMap a = S).card : ℝ) := by
      exact_mod_cast huniv_card
    rw [hc_real]
    refine (Finset.sum_le_sum fun S _ ↦ hfiber_card S).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hd_le_N : d ≤ N := by
    by_contra! hN_lt_d
    have htr_le : (ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card ≤ 2 ^ d := by
      have h2N := ProbabilityTheory.card_tupleTrace_le_two_pow (anchoredBoxes d) P
      simp only [Fintype.card_fin] at h2N
      exact h2N.trans (Nat.pow_le_pow_right (by omega) hN_lt_d.le)
    have htr_le_r :
        ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast htr_le
    have h500_le : (500 : ℝ) ^ d ≤ (200 : ℝ) ^ d := calc
      (500 : ℝ) ^ d ≤ (K : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hK_ge d
      _ ≤ ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) * (100 : ℝ) ^ d := hK_pow_le
      _ ≤ (2 : ℝ) ^ d * (100 : ℝ) ^ d := mul_le_mul_of_nonneg_right htr_le_r (by positivity)
      _ = (200 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have hlt : (200 : ℝ) ^ d < (500 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  refine ⟨hd_le_N, ?_⟩
  have htr_ss : ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) ≤
      (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
    have hsum :=
      (ProbabilityTheory.hasVCDimLe_anchoredBoxes d).card_tupleTrace_fin_le_sum_choose N P
    have hsum_r : ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), (N.choose k : ℝ) := by exact_mod_cast hsum
    exact hsum_r.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hd_le_N)
  have hK_pow_ub : (K : ℝ) ^ d ≤ (100 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := calc
    (K : ℝ) ^ d ≤ ((ProbabilityTheory.tupleTrace (anchoredBoxes d) P).card : ℝ) * (100 : ℝ) ^ d :=
      hK_pow_le
    _ ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d * (100 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right htr_ss (by positivity)
    _ = (100 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
      rw [← mul_pow]; congr 1; ring
  have hK_le : (K : ℝ) ≤ 100 * Real.exp 1 * (N : ℝ) / (d : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hK_pow_ub
  have hη_inv_le : 1 / η ≤ (K : ℝ) := Nat.le_ceil _
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h300 : 1 / η ≤ 300 * (N : ℝ) / (d : ℝ) := calc
    1 / η ≤ (K : ℝ) := hη_inv_le
    _ ≤ 100 * Real.exp 1 * (N : ℝ) / (d : ℝ) := hK_le
    _ ≤ 100 * 3 * (N : ℝ) / (d : ℝ) := by gcongr
    _ = 300 * (N : ℝ) / (d : ℝ) := by ring
  have hinv_eq : (η / 2)⁻¹ = 2 * (1 / η) := by field_simp [hη_pos.ne']
  rw [hinv_eq]
  rw [le_div_iff₀ hd_pos] at h300
  linarith

/-- Unconditional Hinrichs--Steinerberger linear lower bound on inverse star discrepancy:
there exist universal constants $c > 0$ and $\varepsilon_0 > 0$ such that
$c d \varepsilon^{-1} \le n^*_\infty(\varepsilon, d)$ for all $d \ge 1$ and
$0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_mul_dim_div_le_invStarDiscrepancy_toNat :
    ∃ c > 0, ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * (d : ℝ) * ε⁻¹ ≤ ((invStarDiscrepancy ε d).toNat : ℝ) := by
  refine ⟨1 / 600, by norm_num, 1 / 1000, by norm_num, fun d hd ε hε hε0 ↦ ?_⟩
  obtain ⟨hN_pos, hmin_le⟩ :=
    exists_minStarDiscrepancy_le_of_ne_top (invStarDiscrepancy_ne_top_of_pos d hε)
  set N : ℕ := (invStarDiscrepancy ε d).toNat
  have hmin_lt : minStarDiscrepancy N d < 2 * ε := by linarith
  obtain ⟨P, _, hP_lt⟩ := exists_unitCube_starDiscrepancy_lt_of_minStarDiscrepancy_lt hmin_lt
  have hlinf : Discrepancy.linfStarDiscrepancy P ≤ (N : ℝ) * (2 * ε) := by
    rw [starDiscrepancy_eq_linfStarDiscrepancy_div] at hP_lt
    have hdiv_le : Discrepancy.linfStarDiscrepancy P / (N : ℝ) ≤ 2 * ε := hP_lt.le
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)] at hdiv_le
    linarith
  have hcore := (hinrichs_steinerberger_core hd hN_pos (η := 2 * ε) (by linarith) (by linarith)
    hlinf).2
  simpa [show (2 * ε) / 2 = ε by ring] using hcore

/-- `ℕ∞`-valued Hinrichs--Steinerberger linear lower bound:
$\lceil c d \varepsilon^{-1} \rceil \le n^*_\infty(\varepsilon, d)$ for all $d \ge 1$ and
$0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_mul_dim_div_le_invStarDiscrepancy :
    ∃ c > 0, ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (⌈c * (d : ℝ) * ε⁻¹⌉₊ : ℕ∞) ≤ invStarDiscrepancy ε d := by
  obtain ⟨c, hc, ε₀, hε₀, hbound⟩ := exists_mul_dim_div_le_invStarDiscrepancy_toNat
  refine ⟨c, hc, ε₀, hε₀, fun d hd ε hε hε0 ↦ ?_⟩
  have hceil : ⌈c * (d : ℝ) * ε⁻¹⌉₊ ≤ (invStarDiscrepancy ε d).toNat :=
    Nat.ceil_le.mpr (hbound d hd ε hε hε0)
  rw [← ENat.natCast_toNat (invStarDiscrepancy_ne_top_of_pos d hε)]
  exact Nat.cast_le.mpr hceil

end HinrichsLowerBound

/-! ### 4. Hammersley Fixed-Dimension Inverse Upper Bound -/

section HammersleyInverse

/-- Fixed-dimension Hammersley inverse star discrepancy upper bound: for every $d \in \mathbb{N}$,
there exist $C > 0$ and $\varepsilon_0 > 0$ such that
$n^*_\infty(\varepsilon, d) \le C \varepsilon^{-1} (1 + \log \varepsilon^{-1})^{d - 1}$
for all $0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_invStarDiscrepancy_le_mul_inv_mul_log_pow (d : ℕ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ((invStarDiscrepancy ε d).toNat : ℝ) ≤ C * ε⁻¹ * (1 + Real.log ε⁻¹) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, 1, one_pos, fun ε hε hε1 ↦ ?_⟩
    have hP0 : starDiscrepancy (Discrepancy.hammersleyPoints 0 1) = 0 := by
      rw [starDiscrepancy_eq_linfStarDiscrepancy_div, Discrepancy.linfStarDiscrepancy_zero_dim,
        zero_div]
    have hmin0 : minStarDiscrepancy 1 0 ≤ ε :=
      (minStarDiscrepancy_le_of_mem_closedUnitCube fun k ↦
        unitCube_subset_closedUnitCube 0 (Discrepancy.hammersleyPoints_mem_unitCube 0 1 k)).trans
        (by linarith [hP0])
    have hle1 : ((invStarDiscrepancy ε 0).toNat : ℝ) ≤ 1 := by
      exact_mod_cast invStarDiscrepancy_toNat_le le_rfl hmin0
    have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    simpa using hle1.trans hinv1
  · obtain ⟨CH, hCH, hham⟩ := Discrepancy.exists_linfStarDiscrepancy_div_hammersleyPoints_le d
    let A : ℝ := CH * (3 * (d : ℝ)) ^ (d - 1)
    let M : ℝ := max 1 (2 * A ^ 2)
    have hM_ge_one : 1 ≤ M := le_max_left 1 (2 * A ^ 2)
    have h2A_le_M : 2 * A ^ 2 ≤ M := le_max_right 1 (2 * A ^ 2)
    have hA_pos : 0 < A := by positivity
    have hM_pos : 0 < M := by positivity
    refine ⟨2 * M, by positivity, 1 / 2, by norm_num, fun ε hε hε_half ↦ ?_⟩
    have hinv_ge2 : 2 ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
    have hlog_inv_pos : 0 < Real.log ε⁻¹ := Real.log_pos (by linarith)
    let L : ℝ := 1 + Real.log ε⁻¹
    have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith
    let X : ℝ := M * ε⁻¹ * L ^ (d - 1)
    have hX_ge2 : 2 ≤ X := by
      have hpow1 : 1 ≤ L ^ (d - 1) := one_le_pow₀ hL_ge1
      calc (2 : ℝ) = 1 * 2 * 1 := by ring
        _ ≤ M * ε⁻¹ * L ^ (d - 1) := by gcongr
    let N : ℕ := ⌈X⌉₊
    have hN_ge2 : 2 ≤ N := by
      exact_mod_cast hX_ge2.trans (Nat.le_ceil X)
    have hN_le_2X : (N : ℝ) ≤ 2 * X := by
      have hlt : (N : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hp_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
    have h2M_rpow_ge1 : 1 ≤ (2 * M) ^ (1 / (2 * (d : ℝ))) :=
      Real.one_le_rpow (by linarith) hp_pos.le
    have hlog_2M : Real.log (2 * M) ≤ 2 * (d : ℝ) * (2 * M) ^ (1 / (2 * (d : ℝ))) := by
      have heq : Real.log ((2 * M) ^ (1 / (2 * (d : ℝ)))) =
          (1 / (2 * (d : ℝ))) * Real.log (2 * M) := Real.log_rpow (by positivity) _
      have hle : Real.log ((2 * M) ^ (1 / (2 * (d : ℝ)))) ≤ (2 * M) ^ (1 / (2 * (d : ℝ))) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [heq, one_div, inv_mul_le_iff₀ (by positivity)] at hle
      simpa [mul_comm] using hle
    have hlog_N : Real.log (N : ℝ) ≤ (3 * (d : ℝ) * (2 * M) ^ (1 / (2 * (d : ℝ)))) * L := by
      have hle_2X : Real.log (N : ℝ) ≤ Real.log ((2 * M) * ε⁻¹ * L ^ (d - 1)) :=
        Real.log_le_log hN_pos (by simpa [X, mul_assoc] using hN_le_2X)
      have hpow_ne : L ^ (d - 1) ≠ 0 := (pow_pos (by positivity : 0 < L) _).ne'
      rw [Real.log_mul (by positivity) hpow_ne, Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at hle_2X
      have hlog_L : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hlog_inv_le : Real.log ε⁻¹ ≤ L := by dsimp only [L]; linarith
      have hd_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      have htail : Real.log ε⁻¹ + ((d - 1 : ℕ) : ℝ) * Real.log L ≤ (d : ℝ) * L := by
        calc Real.log ε⁻¹ + ((d - 1 : ℕ) : ℝ) * Real.log L
            ≤ L + ((d - 1 : ℕ) : ℝ) * L := by gcongr
          _ = (d : ℝ) * L := by rw [hd_r]; ring
      have hdL_le : (d : ℝ) * L ≤ (d : ℝ) * (2 * M) ^ (1 / (2 * (d : ℝ))) * L := by
        have hmul := mul_le_mul_of_nonneg_left h2M_rpow_ge1 (Nat.cast_nonneg d)
        exact mul_le_mul_of_nonneg_right (by simpa using hmul) (by positivity)
      have h2M_L : Real.log (2 * M) ≤ 2 * (d : ℝ) * (2 * M) ^ (1 / (2 * (d : ℝ))) * L :=
        hlog_2M.trans (le_mul_of_one_le_right (by positivity) hL_ge1)
      linarith
    have hlog_N_pow : (Real.log (N : ℝ)) ^ (d - 1) ≤
        (3 * (d : ℝ)) ^ (d - 1) * Real.sqrt (2 * M) * L ^ (d - 1) := by
      have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have h1 : (Real.log (N : ℝ)) ^ (d - 1) ≤
          ((3 * (d : ℝ) * (2 * M) ^ (1 / (2 * (d : ℝ)))) * L) ^ (d - 1) :=
        pow_le_pow_left₀ hlog_nn hlog_N (d - 1)
      rw [mul_pow, mul_pow] at h1
      have hrpow_le : ((2 * M) ^ (1 / (2 * (d : ℝ)))) ^ (d - 1) ≤ Real.sqrt (2 * M) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hdm : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
        have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      calc (Real.log (N : ℝ)) ^ (d - 1)
          ≤ (3 * (d : ℝ)) ^ (d - 1) * ((2 * M) ^ (1 / (2 * (d : ℝ)))) ^ (d - 1) * L ^ (d - 1) :=
            h1
        _ ≤ (3 * (d : ℝ)) ^ (d - 1) * Real.sqrt (2 * M) * L ^ (d - 1) := by gcongr
    have hA_sqrt : A * Real.sqrt (2 * M) ≤ M := by
      rw [← sq_le_sq₀ (by positivity) hM_pos.le, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hstar_le : starDiscrepancy (Discrepancy.hammersleyPoints d N) ≤ ε := by
      rw [starDiscrepancy_eq_linfStarDiscrepancy_div]
      refine (hham N hN_ge2).trans ?_
      rw [div_le_iff₀ hN_pos]
      calc CH * (Real.log (N : ℝ)) ^ (d - 1)
          ≤ CH * ((3 * (d : ℝ)) ^ (d - 1) * Real.sqrt (2 * M) * L ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hlog_N_pow hCH.le
        _ = (A * Real.sqrt (2 * M)) * L ^ (d - 1) := by dsimp only [A]; ring
        _ ≤ M * L ^ (d - 1) := mul_le_mul_of_nonneg_right hA_sqrt (by positivity)
        _ = ε * X := by dsimp only [X]; field_simp [hε.ne']
        _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil X) hε.le
    have hmin_le : minStarDiscrepancy N d ≤ ε :=
      (minStarDiscrepancy_le_of_mem_closedUnitCube fun k ↦
        unitCube_subset_closedUnitCube d (Discrepancy.hammersleyPoints_mem_unitCube d N k)).trans
        hstar_le
    have htoNat : (invStarDiscrepancy ε d).toNat ≤ N :=
      invStarDiscrepancy_toNat_le (by omega) hmin_le
    calc ((invStarDiscrepancy ε d).toNat : ℝ) ≤ (N : ℝ) := by exact_mod_cast htoNat
      _ ≤ 2 * X := hN_le_2X
      _ = 2 * M * ε⁻¹ * (1 + Real.log ε⁻¹) ^ (d - 1) := by dsimp only [X, L]; ring

end HammersleyInverse

/-! ### 5. Concrete Positive, Lower-Bound, and Sharpness Witnesses -/

section Witnesses

private lemma hammersleyPoints_two_three_val :
    Discrepancy.hammersleyPoints 2 3 0 0 = 1 / 2 ∧
      Discrepancy.hammersleyPoints 2 3 0 1 = 0 ∧
      Discrepancy.hammersleyPoints 2 3 1 0 = 1 / 4 ∧
      Discrepancy.hammersleyPoints 2 3 1 1 = 1 / 3 ∧
      Discrepancy.hammersleyPoints 2 3 2 0 = 3 / 4 ∧
      Discrepancy.hammersleyPoints 2 3 2 1 = 2 / 3 := by
  have hnth0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [Nat.nth_zero]
    exact le_antisymm (Nat.sInf_le Nat.prime_two) (le_csInf ⟨2, Nat.prime_two⟩ fun _ hp ↦ hp.two_le)
  have hri1 : Discrepancy.radicalInverse 2 1 = 1 / 2 := by
    rw [Discrepancy.radicalInverse_rec one_lt_two]; simp
  have hri2 : Discrepancy.radicalInverse 2 2 = 1 / 4 := by
    rw [Discrepancy.radicalInverse_rec one_lt_two]; norm_num [hri1]
  have hri3 : Discrepancy.radicalInverse 2 3 = 3 / 4 := by
    rw [Discrepancy.radicalInverse_rec one_lt_two]; norm_num [hri1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Discrepancy.hammersleyPoints 2 3 0 (Fin.castSucc 0) = 1 / 2
    rw [Discrepancy.hammersleyPoints_succ_castSucc, Discrepancy.haltonSeq_apply, Fin.val_zero,
      hnth0]
    simpa using hri1
  · change Discrepancy.hammersleyPoints 2 3 0 (Fin.last 1) = 0
    rw [Discrepancy.hammersleyPoints_succ_last]; norm_num
  · change Discrepancy.hammersleyPoints 2 3 1 (Fin.castSucc 0) = 1 / 4
    rw [Discrepancy.hammersleyPoints_succ_castSucc, Discrepancy.haltonSeq_apply, Fin.val_zero,
      hnth0]
    simpa using hri2
  · change Discrepancy.hammersleyPoints 2 3 1 (Fin.last 1) = 1 / 3
    rw [Discrepancy.hammersleyPoints_succ_last]; norm_num
  · change Discrepancy.hammersleyPoints 2 3 2 (Fin.castSucc 0) = 3 / 4
    rw [Discrepancy.hammersleyPoints_succ_castSucc, Discrepancy.haltonSeq_apply, Fin.val_zero,
      hnth0]
    simpa using hri3
  · change Discrepancy.hammersleyPoints 2 3 2 (Fin.last 1) = 2 / 3
    rw [Discrepancy.hammersleyPoints_succ_last]; norm_num

/-- Positive Hammersley inverse witness: the $2$-point $2$-dimensional Hammersley set yields
$n^*_\infty(3/4, 2) \le 2$. -/
theorem invStarDiscrepancy_three_fourths_two_le :
    invStarDiscrepancy (3 / 4) 2 ≤ 2 := by
  classical
  let P := Discrepancy.hammersleyPoints 2 2
  obtain ⟨hp00, hp01, hp10, hp11⟩ := Discrepancy.hammersleyPoints_two_two_val
  have hdisc : starDiscrepancy P ≤ 3 / 4 := by
    rw [starDiscrepancy_def]
    refine discrepancy_le_of_forall P (by norm_num) fun B hB ↦ ?_
    rcases mem_anchoredBoxes_iff.mp hB with ⟨t, ht, rfl⟩
    have ht0 := mem_closedUnitCube_iff.mp ht 0
    have ht1 := mem_closedUnitCube_iff.mp ht 1
    rw [normLocalDiscrepancy_eq_sub P _ (by norm_num),
      volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_two]
    have hcnt : (Discrepancy.pointCount P (anchoredBox t) : ℝ) =
        (if P 0 ∈ anchoredBox t then (1 : ℝ) else 0) +
          (if P 1 ∈ anchoredBox t then (1 : ℝ) else 0) := by
      rw [Discrepancy.cast_pointCount_eq_sum_indicator, Fin.sum_univ_two]
      simp only [Set.indicator_apply, Pi.one_apply]
    have hm0 : P 0 ∈ anchoredBox t ↔ 1 / 2 < t 0 ∧ 0 < t 1 := by
      dsimp only [P]
      rw [mem_anchoredBox_iff, Fin.forall_fin_two, hp00, hp01]
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨by norm_num, h.1⟩, ⟨le_rfl, h.2⟩⟩⟩
    have hm1 : P 1 ∈ anchoredBox t ↔ 1 / 4 < t 0 ∧ 1 / 2 < t 1 := by
      dsimp only [P]
      rw [mem_anchoredBox_iff, Fin.forall_fin_two, hp10, hp11]
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨by norm_num, h.1⟩, ⟨by norm_num, h.2⟩⟩⟩
    rw [hcnt]
    by_cases h0 : P 0 ∈ anchoredBox t <;> by_cases h1 : P 1 ∈ anchoredBox t
    · obtain ⟨ha0, _⟩ := hm0.mp h0
      obtain ⟨_, hb1⟩ := hm1.mp h1
      have hprod : 1 / 4 ≤ t 0 * t 1 := by nlinarith
      have hprod1 : t 0 * t 1 ≤ 1 := by nlinarith [ht0.1, ht0.2, ht1.1, ht1.2]
      simp only [h0, h1, ↓reduceIte]
      rw [abs_le]; constructor <;> linarith
    · have hprod0 : 0 ≤ t 0 * t 1 := mul_nonneg ht0.1 ht1.1
      have hprod1 : t 0 * t 1 ≤ 1 := by nlinarith [ht0.1, ht0.2, ht1.1, ht1.2]
      simp only [h0, h1, ↓reduceIte]
      rw [abs_le]; constructor <;> linarith
    · have hprod0 : 0 ≤ t 0 * t 1 := mul_nonneg ht0.1 ht1.1
      have hprod1 : t 0 * t 1 ≤ 1 := by nlinarith [ht0.1, ht0.2, ht1.1, ht1.2]
      simp only [h0, h1, ↓reduceIte]
      rw [abs_le]; constructor <;> linarith
    · simp only [h0, h1, ↓reduceIte, zero_add, Nat.cast_ofNat, zero_div, sub_zero]
      rw [hm0] at h0; rw [hm1] at h1; push Not at h0 h1
      have hprod_le : t 0 * t 1 ≤ 1 / 4 := by
        by_cases ht0_le : t 0 ≤ 1 / 4
        · nlinarith [ht0.1, ht1.1, ht1.2]
        · have ht1_half : t 1 ≤ 1 / 2 := h1 (lt_of_not_ge ht0_le)
          by_cases ht0_half : t 0 ≤ 1 / 2
          · nlinarith [ht0.1, ht1.1]
          · have ht1_le0 : t 1 ≤ 0 := h0 (lt_of_not_ge ht0_half)
            have ht1_eq : t 1 = 0 := le_antisymm ht1_le0 ht1.1
            rw [ht1_eq]; norm_num
      rw [abs_of_nonneg (mul_nonneg ht0.1 ht1.1)]
      linarith
  exact invStarDiscrepancy_le (by norm_num)
    ((minStarDiscrepancy_le_of_mem_closedUnitCube fun k ↦
      unitCube_subset_closedUnitCube 2 (Discrepancy.hammersleyPoints_mem_unitCube 2 2 k)).trans
      hdisc)

/-- Positive Hammersley inverse witness: the $3$-point $2$-dimensional Hammersley set yields
$n^*_\infty(1/2, 2) \le 3$. -/
theorem invStarDiscrepancy_half_two_le :
    invStarDiscrepancy (1 / 2) 2 ≤ 3 := by
  classical
  let P := Discrepancy.hammersleyPoints 2 3
  obtain ⟨hp00, hp01, hp10, hp11, hp20, hp21⟩ := hammersleyPoints_two_three_val
  have hdisc : starDiscrepancy P ≤ 1 / 2 := by
    rw [starDiscrepancy_def]
    refine discrepancy_le_of_forall P (by norm_num) fun B hB ↦ ?_
    rcases mem_anchoredBoxes_iff.mp hB with ⟨t, ht, rfl⟩
    have ht0 := mem_closedUnitCube_iff.mp ht 0
    have ht1 := mem_closedUnitCube_iff.mp ht 1
    rw [normLocalDiscrepancy_eq_sub P _ (by norm_num),
      volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_two]
    have hcnt : (Discrepancy.pointCount P (anchoredBox t) : ℝ) =
        (if P 0 ∈ anchoredBox t then (1 : ℝ) else 0) +
          (if P 1 ∈ anchoredBox t then (1 : ℝ) else 0) +
          (if P 2 ∈ anchoredBox t then (1 : ℝ) else 0) := by
      rw [Discrepancy.cast_pointCount_eq_sum_indicator, Fin.sum_univ_three]
      simp only [Set.indicator_apply, Pi.one_apply]
    have hm0 : P 0 ∈ anchoredBox t ↔ 1 / 2 < t 0 ∧ 0 < t 1 := by
      dsimp only [P]
      rw [mem_anchoredBox_iff, Fin.forall_fin_two, hp00, hp01]
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨by norm_num, h.1⟩, ⟨le_rfl, h.2⟩⟩⟩
    have hm1 : P 1 ∈ anchoredBox t ↔ 1 / 4 < t 0 ∧ 1 / 3 < t 1 := by
      dsimp only [P]
      rw [mem_anchoredBox_iff, Fin.forall_fin_two, hp10, hp11]
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨by norm_num, h.1⟩, ⟨by norm_num, h.2⟩⟩⟩
    have hm2 : P 2 ∈ anchoredBox t ↔ 3 / 4 < t 0 ∧ 2 / 3 < t 1 := by
      dsimp only [P]
      rw [mem_anchoredBox_iff, Fin.forall_fin_two, hp20, hp21]
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨by norm_num, h.1⟩, ⟨by norm_num, h.2⟩⟩⟩
    rw [hcnt, hm0, hm1, hm2]
    have hprod0 : 0 ≤ t 0 * t 1 := mul_nonneg ht0.1 ht1.1
    have hprod1 : t 0 * t 1 ≤ 1 := by nlinarith [ht0.1, ht0.2, ht1.1, ht1.2]
    by_cases ht1_13 : t 1 ≤ 1 / 3
    · have h1not : ¬ (1 / 4 < t 0 ∧ 1 / 3 < t 1) := fun h ↦ by linarith [h.2]
      have h2not : ¬ (3 / 4 < t 0 ∧ 2 / 3 < t 1) := fun h ↦ by linarith [h.2]
      have hprod_13 : t 0 * t 1 ≤ 1 / 3 := by nlinarith [ht0.1, ht0.2, ht1.1]
      simp only [h1not, h2not, ↓reduceIte, add_zero]
      by_cases h0 : 1 / 2 < t 0 ∧ 0 < t 1
      · simp only [h0, and_self, ↓reduceIte, abs_le]; constructor <;> linarith
      · simp only [h0, ↓reduceIte, zero_div, sub_zero, abs_le]
        constructor <;> linarith
    · push Not at ht1_13
      by_cases ht1_23 : t 1 ≤ 2 / 3
      · have h2not : ¬ (3 / 4 < t 0 ∧ 2 / 3 < t 1) := fun h ↦ by linarith [h.2]
        have hprod_23 : t 0 * t 1 ≤ 2 / 3 := by nlinarith [ht0.1, ht0.2, ht1.1]
        simp only [h2not, ↓reduceIte, add_zero]
        by_cases ht0_14 : t 0 ≤ 1 / 4
        · have h0not : ¬ (1 / 2 < t 0 ∧ 0 < t 1) := fun h ↦ by linarith [h.1]
          have h1not : ¬ (1 / 4 < t 0 ∧ 1 / 3 < t 1) := fun h ↦ by linarith [h.1]
          have hprod_16 : t 0 * t 1 ≤ 1 / 6 := by nlinarith [ht0.1, ht1.1]
          simp only [h0not, h1not, ↓reduceIte, zero_add, zero_div, sub_zero, abs_le]
          constructor <;> linarith
        · push Not at ht0_14
          have h1yes : 1 / 4 < t 0 ∧ 1 / 3 < t 1 := ⟨ht0_14, ht1_13⟩
          by_cases ht0_12 : t 0 ≤ 1 / 2
          · have h0not : ¬ (1 / 2 < t 0 ∧ 0 < t 1) := fun h ↦ by linarith [h.1]
            have hprod_13 : t 0 * t 1 ≤ 1 / 3 := by nlinarith [ht0.1, ht1.1]
            simp only [h0not, h1yes, and_self, ↓reduceIte, zero_add, abs_le]
            constructor <;> linarith
          · push Not at ht0_12
            have h0yes : 1 / 2 < t 0 ∧ 0 < t 1 := ⟨ht0_12, by linarith⟩
            have hprod_16 : 1 / 6 ≤ t 0 * t 1 := by nlinarith
            simp only [h0yes, h1yes, and_self, ↓reduceIte, abs_le]
            constructor <;> linarith
      · push Not at ht1_23
        by_cases ht0_14 : t 0 ≤ 1 / 4
        · have h0not : ¬ (1 / 2 < t 0 ∧ 0 < t 1) := fun h ↦ by linarith [h.1]
          have h1not : ¬ (1 / 4 < t 0 ∧ 1 / 3 < t 1) := fun h ↦ by linarith [h.1]
          have h2not : ¬ (3 / 4 < t 0 ∧ 2 / 3 < t 1) := fun h ↦ by linarith [h.1]
          have hprod_14 : t 0 * t 1 ≤ 1 / 4 := by nlinarith [ht0.1, ht1.1, ht1.2]
          simp only [h0not, h1not, h2not, ↓reduceIte, zero_add, zero_div, sub_zero, abs_le]
          constructor <;> linarith
        · push Not at ht0_14
          have h1yes : 1 / 4 < t 0 ∧ 1 / 3 < t 1 := ⟨ht0_14, by linarith⟩
          by_cases ht0_12 : t 0 ≤ 1 / 2
          · have h0not : ¬ (1 / 2 < t 0 ∧ 0 < t 1) := fun h ↦ by linarith [h.1]
            have h2not : ¬ (3 / 4 < t 0 ∧ 2 / 3 < t 1) := fun h ↦ by linarith [h.1]
            have hprod_12 : t 0 * t 1 ≤ 1 / 2 := by nlinarith [ht0.1, ht1.1, ht1.2]
            simp only [h0not, h1yes, h2not, and_self, ↓reduceIte, zero_add, add_zero, abs_le]
            constructor <;> linarith
          · push Not at ht0_12
            have h0yes : 1 / 2 < t 0 ∧ 0 < t 1 := ⟨ht0_12, by linarith⟩
            by_cases ht0_34 : t 0 ≤ 3 / 4
            · have h2not : ¬ (3 / 4 < t 0 ∧ 2 / 3 < t 1) := fun h ↦ by linarith [h.1]
              have hprod_13 : 1 / 3 ≤ t 0 * t 1 := by nlinarith
              have hprod_34 : t 0 * t 1 ≤ 3 / 4 := by nlinarith [ht0.1, ht1.1, ht1.2]
              simp only [h0yes, h1yes, h2not, and_self, ↓reduceIte, add_zero, abs_le]
              constructor <;> linarith
            · push Not at ht0_34
              have h2yes : 3 / 4 < t 0 ∧ 2 / 3 < t 1 := ⟨ht0_34, ht1_23⟩
              have hprod_12 : 1 / 2 ≤ t 0 * t 1 := by nlinarith
              simp only [h0yes, h1yes, h2yes, and_self, ↓reduceIte, abs_le]
              constructor <;> linarith
  exact invStarDiscrepancy_le (by norm_num)
    ((minStarDiscrepancy_le_of_mem_closedUnitCube fun k ↦
      unitCube_subset_closedUnitCube 2 (Discrepancy.hammersleyPoints_mem_unitCube 2 3 k)).trans
      hdisc)

/-- Lower-bound witness in dimension $2$: no single point in $[0, 1]^2$ achieves star discrepancy
$\le 1 / 2$, so $1 < n^*_\infty(1 / 2, 2)$. -/
theorem one_lt_invStarDiscrepancy_half_two :
    1 < invStarDiscrepancy (1 / 2) 2 := by
  have hmin : 135 / 256 ≤ minStarDiscrepancy 1 2 := by
    refine le_minStarDiscrepancy_iff.mpr fun P hP ↦ ?_
    have ha := mem_closedUnitCube_iff.mp (hP 0) 0
    have hb := mem_closedUnitCube_iff.mp (hP 0) 1
    by_cases ha_gt : 5 / 8 < P 0 0
    · let t : Fin 2 → ℝ := ![P 0 0, 1]
      have ht : t ∈ closedUnitCube 2 := mem_closedUnitCube_iff.mpr fun i ↦ by
        fin_cases i <;> simp [t, ha]
      have hnot : P 0 ∉ anchoredBox t := fun h ↦ by
        have h0 := (mem_anchoredBox_iff.mp h 0).2
        simp only [t, Matrix.cons_val_zero] at h0
        exact h0.false
      have hcnt : Discrepancy.pointCount P (anchoredBox t) = 0 := by
        classical
        rw [Discrepancy.pointCount_eq_card_filter, Finset.card_eq_zero]
        ext k; fin_cases k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact hnot
      have hle := abs_normLocalDiscrepancy_le_discrepancy P
        (mem_anchoredBoxes_iff.mpr ⟨t, ht, rfl⟩) (bddAbove_image_anchoredBoxes P)
      rw [normLocalDiscrepancy_eq_sub P _ one_ne_zero,
        volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_two,
        hcnt, Nat.cast_zero, zero_div, sub_zero, ← starDiscrepancy_def] at hle
      change |t 0 * t 1| ≤ starDiscrepancy P at hle
      simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
        abs_of_nonneg ha.1] at hle
      linarith
    · by_cases hb_gt : 5 / 8 < P 0 1
      · let t : Fin 2 → ℝ := ![1, P 0 1]
        have ht : t ∈ closedUnitCube 2 := mem_closedUnitCube_iff.mpr fun i ↦ by
          fin_cases i <;> simp [t, hb]
        have hnot : P 0 ∉ anchoredBox t := fun h ↦ by
          have h1 := (mem_anchoredBox_iff.mp h 1).2
          simp only [t, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
          exact h1.false
        have hcnt : Discrepancy.pointCount P (anchoredBox t) = 0 := by
          classical
          rw [Discrepancy.pointCount_eq_card_filter, Finset.card_eq_zero]
          ext k; fin_cases k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact hnot
        have hle := abs_normLocalDiscrepancy_le_discrepancy P
          (mem_anchoredBoxes_iff.mpr ⟨t, ht, rfl⟩) (bddAbove_image_anchoredBoxes P)
        rw [normLocalDiscrepancy_eq_sub P _ one_ne_zero,
          volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_two,
          hcnt, Nat.cast_zero, zero_div, sub_zero, ← starDiscrepancy_def] at hle
        change |t 0 * t 1| ≤ starDiscrepancy P at hle
        simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
          abs_of_nonneg hb.1] at hle
        linarith
      · push Not at ha_gt hb_gt
        let t : Fin 2 → ℝ := ![11 / 16, 11 / 16]
        have ht : t ∈ closedUnitCube 2 := mem_closedUnitCube_iff.mpr fun i ↦ by
          fin_cases i <;> norm_num [t]
        have hmem : P 0 ∈ anchoredBox t := mem_anchoredBox_iff.mpr fun i ↦ by
          fin_cases i <;> [exact ⟨ha.1, by dsimp [t]; linarith⟩;
            exact ⟨hb.1, by dsimp [t]; linarith⟩]
        have hcnt : Discrepancy.pointCount P (anchoredBox t) = 1 := by
          classical
          rw [Discrepancy.pointCount_eq_card_filter]
          have heq : (Finset.univ.filter fun k : Fin 1 ↦ P k ∈ anchoredBox t) = Finset.univ := by
            ext k; fin_cases k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact hmem
          rw [heq, Finset.card_univ, Fintype.card_fin]
        have hle := abs_normLocalDiscrepancy_le_discrepancy P
          (mem_anchoredBoxes_iff.mpr ⟨t, ht, rfl⟩) (bddAbove_image_anchoredBoxes P)
        rw [normLocalDiscrepancy_eq_sub P _ one_ne_zero,
          volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_two,
          hcnt, Nat.cast_one, div_one, ← starDiscrepancy_def] at hle
        change |t 0 * t 1 - 1| ≤ starDiscrepancy P at hle
        norm_num [t] at hle
        linarith
  obtain ⟨_, hle⟩ := exists_minStarDiscrepancy_le_of_ne_top
    (invStarDiscrepancy_ne_top_of_pos 2 (ε := 1 / 2) (by norm_num))
  by_contra hnot
  have heq : invStarDiscrepancy (1 / 2) 2 = 1 :=
    le_antisymm (le_of_not_gt hnot) (one_le_invStarDiscrepancy _ _)
  rw [heq, ENat.toNat_one] at hle
  linarith

/-- Sharpness / guard witness showing that the upper-threshold hypothesis $\varepsilon \le 1$
cannot be dropped in `exists_invStarDiscrepancy_le_mul_dim_div_sq`: for every $C \in \mathbb{R}$,
taking $\varepsilon \ge \max(1, 2|C| + 2)$ gives
$n^*_\infty(\varepsilon, 1) = 1 > C \varepsilon^{-2}$. -/
theorem not_invStarDiscrepancy_toNat_le_mul_dim_div_sq_unbounded_eps :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ¬ ((invStarDiscrepancy ε 1).toNat : ℝ) ≤ C * (1 : ℝ) * ε⁻¹ ^ 2 := by
  intro C
  set ε : ℝ := max 1 (2 * |C| + 2)
  have hε1 : 1 ≤ ε := le_max_left 1 _
  have hε_pos : 0 < ε := lt_of_lt_of_le zero_lt_one hε1
  have hε_abs : 2 * |C| + 2 ≤ ε := le_max_right 1 _
  refine ⟨ε, hε_pos, fun hle ↦ ?_⟩
  rw [invStarDiscrepancy_eq_one_of_one_le hε1 1, ENat.toNat_one, Nat.cast_one] at hle
  have hbound : C * (1 : ℝ) * ε⁻¹ ^ 2 ≤ |C| * ε⁻¹ := by
    have hinv_le : ε⁻¹ ≤ 1 := (inv_le_one₀ hε_pos).mpr hε1
    have hinv_sq : ε⁻¹ ^ 2 ≤ ε⁻¹ := by nlinarith [inv_nonneg.mpr hε_pos.le]
    calc C * (1 : ℝ) * ε⁻¹ ^ 2 = C * ε⁻¹ ^ 2 := by ring
      _ ≤ |C| * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| * ε⁻¹ := mul_le_mul_of_nonneg_left hinv_sq (abs_nonneg C)
  have hlt1 : |C| * ε⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hε_pos]
    linarith [abs_nonneg C]
  linarith

end Witnesses

end NumberTheory.BracketingCover
