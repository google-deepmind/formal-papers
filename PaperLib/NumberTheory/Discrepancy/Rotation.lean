module

public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Equidistribution.Polynomial

/-!
# Discrepancy and Uniform Distribution of Irrational Circle Rotations

Quantitative continued-fraction convergent discrepancy upper bounds and uniform-distribution
characterization for one-dimensional circle-rotation sequences $j \mapsto (\{j \alpha\})$ in
$[0, 1]^1$.

## Main declarations

* `NumberTheory.Discrepancy.seqStarDiscrepancy_fract_mul_convDen_le`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_mul_convDen_le`:
  convergent-denominator discrepancy bounds $D_{q_k(\alpha)}^*(\{j\alpha\}) \le 2 / q_k(\alpha)$
  and $D_{q_k(\alpha)}(\{j\alpha\}) \le 4 / q_k(\alpha)$ for every irrational $\alpha$ and
  $k \in \mathbb{N}$.
* `NumberTheory.Discrepancy.exists_frequently_seqStarDiscrepancy_fract_mul_le`,
  `NumberTheory.Discrepancy.exists_frequently_seqExtremeDiscrepancy_fract_mul_le`:
  infinitely many $N \ge 1$ achieving $D_N^*(\{j\alpha\}) \le C / N$ and
  $D_N(\{j\alpha\}) \le C / N$ for irrational $\alpha$.
* `NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_mul_iff`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_mul_of_irrational`:
  uniform distribution of $j \mapsto (\{j\alpha\})$ in $[0, 1]^1$ if and only if $\alpha$ is
  irrational.
* `NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_mul_sqrt_two`,
  `NumberTheory.Discrepancy.exists_frequently_seqExtremeDiscrepancy_fract_mul_sqrt_two`,
  `NumberTheory.Discrepancy.not_isUniformlyDistributedCube_finOne_fract_mul_zero`,
  `NumberTheory.Discrepancy.not_isUniformlyDistributedCube_finOne_fract_mul_half`,
  `NumberTheory.Discrepancy.not_exists_frequently_seqExtremeDiscrepancy_fract_mul_zero`,
  `NumberTheory.Discrepancy.not_exists_frequently_seqExtremeDiscrepancy_fract_mul_half`:
  concrete irrational ($\alpha = \sqrt{2}$) and rational ($\alpha = 0$, $\alpha = 1 / 2$)
  examples.

## References

* Gerardo González Robert, Mumtaz Hussain, Nikita Shulga, Benjamin Ward, *Approximation by
  uniformly distributed sequences*, arXiv:2507.06583 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace NumberTheory.Discrepancy

private noncomputable def rotRes (α : ℝ) (k j : ℕ) : ℕ :=
  (((j : ℤ) * PaperLib.Dynamics.convNum α k) % (Dynamics.convDen α k : ℤ)).toNat

private lemma rotRes_lt_convDen {α : ℝ} (hα : Irrational α) (k j : ℕ) :
    rotRes α k j < Dynamics.convDen α k := by
  have hq : (0 : ℤ) < (Dynamics.convDen α k : ℤ) := by
    exact_mod_cast Dynamics.one_le_convDen hα k
  exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')).symm ▸
    Int.emod_lt_of_pos _ hq

private lemma cast_rotRes_eq {α : ℝ} (hα : Irrational α) (k j : ℕ) :
    (rotRes α k j : ℤ) =
      ((j : ℤ) * PaperLib.Dynamics.convNum α k) % (Dynamics.convDen α k : ℤ) := by
  have hq : (0 : ℤ) < (Dynamics.convDen α k : ℤ) := by
    exact_mod_cast Dynamics.one_le_convDen hα k
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')

private lemma rotRes_injOn_Icc {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Set.InjOn (rotRes α k) (Finset.Icc 1 (Dynamics.convDen α k)) := by
  let q := Dynamics.convDen α k
  let p := PaperLib.Dynamics.convNum α k
  intro j₁ hj₁ j₂ hj₂ hres
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  have hmod : ((j₁ : ℤ) * p) % (q : ℤ) = ((j₂ : ℤ) * p) % (q : ℤ) := by
    rw [← cast_rotRes_eq hα k j₁, ← cast_rotRes_eq hα k j₂, hres]
  have hdvd_mul : (q : ℤ) ∣ ((j₁ : ℤ) - j₂) * p := by
    rw [sub_mul, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  have hdet := PaperLib.Dynamics.convNumPred_mul_convDen_sub hα k
  have hcomb : (j₁ : ℤ) - j₂ =
      -((j₁ : ℤ) - j₂) * (-1) ^ (k + 1) * PaperLib.Dynamics.convNumPred α k * (q : ℤ) +
        (-1) ^ (k + 1) * (Dynamics.convDenPred α k : ℤ) * (((j₁ : ℤ) - j₂) * p) := by
    have hpow : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
      norm_num
    linear_combination ((j₁ : ℤ) - j₂) * (-1) ^ (k + 1) * hdet +
      ((j₁ : ℤ) - j₂) * hpow
  have hdvd : (q : ℤ) ∣ (j₁ : ℤ) - j₂ := by
    rw [hcomb]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd_mul _)
  obtain ⟨m, hm⟩ := hdvd
  have hlt1 : -(q : ℤ) < (j₁ : ℤ) - j₂ := by omega
  have hlt2 : (j₁ : ℤ) - j₂ < (q : ℤ) := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hm
  omega

private lemma image_rotRes_Icc {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (Finset.Icc 1 (Dynamics.convDen α k)).image (rotRes α k) =
      Finset.range (Dynamics.convDen α k) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (rotRes_lt_convDen hα k j)
  · rw [Finset.card_image_of_injOn (rotRes_injOn_Icc hα k), Nat.card_Icc, Finset.card_range,
      Nat.add_sub_cancel]

private lemma abs_fract_mul_sub_rotRes_div_lt {α : ℝ} (hα : Irrational α) (k : ℕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ Dynamics.convDen α k) (hres : 1 ≤ rotRes α k j) :
    Int.fract ((j : ℝ) * α) = (rotRes α k j : ℝ) / (Dynamics.convDen α k : ℝ) +
      ((j : ℝ) / (Dynamics.convDen α k : ℝ)) *
        ((Dynamics.convDen α k : ℝ) * α - (PaperLib.Dynamics.convNum α k : ℝ)) ∧
      |Int.fract ((j : ℝ) * α) - (rotRes α k j : ℝ) / (Dynamics.convDen α k : ℝ)| <
        1 / (Dynamics.convDen α k : ℝ) := by
  let q := Dynamics.convDen α k
  let p := PaperLib.Dynamics.convNum α k
  let r := rotRes α k j
  let m : ℤ := ((j : ℤ) * p) / (q : ℤ)
  let ε : ℝ := ((j : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hα k
  have hdiv : (j : ℤ) * p = m * (q : ℤ) + (r : ℤ) := by
    rw [cast_rotRes_eq hα k j, mul_comm m (q : ℤ)]
    exact (Int.mul_ediv_add_emod ((j : ℤ) * p) (q : ℤ)).symm
  have hsplit : (j : ℝ) * α = (m : ℝ) + ((r : ℝ) / (q : ℝ) + ε) := by
    have hdiv_r : (j : ℝ) * (p : ℝ) = (m : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    dsimp only [ε]
    field_simp [hqpos.ne']
    linarith
  have hε_lt : |ε| < 1 / (q : ℝ) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hj_le : (j : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hjq)
    have hdist_lt :
        PaperLib.Dynamics.cfApproxDist α k < 1 / (Dynamics.convDen α (k + 1) : ℝ) :=
      PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen hα k
    have hq_le : 1 / (Dynamics.convDen α (k + 1) : ℝ) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le hqpos (by exact_mod_cast PaperLib.Dynamics.convDen_le_succ hα k)
    have habs : |ε| = ((j : ℝ) / (q : ℝ)) * PaperLib.Dynamics.cfApproxDist α k := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hj_pos.le hqpos.le),
        PaperLib.Dynamics.cfApproxDist_def]
    rw [habs]
    calc ((j : ℝ) / (q : ℝ)) * PaperLib.Dynamics.cfApproxDist α k
        ≤ 1 * PaperLib.Dynamics.cfApproxDist α k :=
          mul_le_mul_of_nonneg_right hj_le (PaperLib.Dynamics.cfApproxDist_nonneg α k)
      _ = PaperLib.Dynamics.cfApproxDist α k := one_mul _
      _ < 1 / (Dynamics.convDen α (k + 1) : ℝ) := hdist_lt
      _ ≤ 1 / (q : ℝ) := hq_le
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hres
  have hr_le : (r : ℝ) ≤ (q : ℝ) - 1 := by
    have hlt : r < q := rotRes_lt_convDen hα k j
    have h1 : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
    linarith
  have hε_bounds := abs_lt.mp hε_lt
  have hmem : (r : ℝ) / (q : ℝ) + ε ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right hr_ge hqpos.le
      linarith [hε_bounds.1]
    · have h2 : (r : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right hr_le hqpos.le
      have h3 : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by field_simp [hqpos.ne']; ring
      linarith [hε_bounds.2]
  have hfr : Int.fract ((j : ℝ) * α) = (r : ℝ) / (q : ℝ) + ε := by
    rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr hmem]
  refine ⟨hfr, ?_⟩
  rw [hfr, add_sub_cancel_left]
  exact hε_lt

private lemma abs_localDiscrepancy_fract_mul_convDen_le_two {α : ℝ} (hα : Irrational α) (k : ℕ)
    {t : Fin 1 → ℝ} (ht : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    |localDiscrepancy (seqPrefix (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α))
      (Dynamics.convDen α k)) (axisBox 0 t)| ≤ 2 := by
  classical
  let q := Dynamics.convDen α k
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract ((j : ℝ) * α)
  let u : ℝ := t 0
  have hu0 : 0 ≤ u := ht.1 0
  have hu1 : u ≤ 1 := ht.2 0
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hα k
  have hvol : volume.real (axisBox 0 t) = u := by
    rw [volume_real_axisBox_zero (fun i ↦ ht.1 i)]
    simp [u]
  have hcnt : pointCount (seqPrefix ω q) (axisBox 0 t) =
      ((Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u).card := by
    rw [pointCount_seqPrefix_eq_card_Icc]
    congr 1; ext j
    simp only [Finset.mem_filter, ω, mem_axisBox, Set.mem_Ico, Pi.zero_apply]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ (h 0).2, fun h i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    exact ⟨Int.fract_nonneg _, h⟩
  let m : ℕ := ⌊(q : ℝ) * u⌋₊
  have hm_le_q : m ≤ q := by
    have hle : (q : ℝ) * u ≤ (q : ℝ) := by nlinarith
    exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast q)
  have hupper : (((Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u).card : ℝ) ≤
      (q : ℝ) * u + 2 := by
    let S := (Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u
    let S₀ := S.filter fun j ↦ rotRes α k j = 0
    let S₁ := S.filter fun j ↦ 1 ≤ rotRes α k j
    have hsplit_card : S.card ≤ S₀.card + S₁.card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      rcases Nat.eq_zero_or_pos (rotRes α k j) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    have hS₀_le : S₀.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
      have h1 := Finset.mem_filter.mp hj₁
      have h2 := Finset.mem_filter.mp hj₂
      exact rotRes_injOn_Icc hα k (Finset.mem_filter.mp h1.1).1
        (Finset.mem_filter.mp h2.1).1 (h1.2.trans h2.2.symm)
    have hS₁_le : S₁.card ≤ m + 1 := by
      have hinj : Set.InjOn (rotRes α k) (S₁ : Set ℕ) :=
        (rotRes_injOn_Icc hα k).mono fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hmap : ∀ j ∈ S₁, rotRes α k j ∈ Finset.Icc 1 (m + 1) := by
        intro j hj
        obtain ⟨hjS, hres1⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjI, hjlt⟩ := Finset.mem_filter.mp hjS
        obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hjI
        obtain ⟨_, herr⟩ := abs_fract_mul_sub_rotRes_div_lt hα k hj1 hjq hres1
        have hlt_div : (rotRes α k j : ℝ) / (q : ℝ) < u + 1 / (q : ℝ) := by
          linarith [(abs_lt.mp herr).1]
        have hlt_real : (rotRes α k j : ℝ) < (q : ℝ) * u + 1 := by
          have := mul_lt_mul_of_pos_right hlt_div hqpos
          field_simp [hqpos.ne'] at this
          exact this
        have hlt_nat : rotRes α k j < m + 2 := by
          have hm_gt : (q : ℝ) * u < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          exact_mod_cast (show (rotRes α k j : ℝ) < ((m + 2 : ℕ) : ℝ) by push_cast; linarith)
        exact Finset.mem_Icc.mpr ⟨hres1, by omega⟩
      simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn (rotRes α k) hmap hinj
    have hm_le : (m : ℝ) ≤ (q : ℝ) * u := Nat.floor_le (mul_nonneg hqpos.le hu0)
    have htot : S.card ≤ m + 2 := by omega
    exact (Nat.cast_le.mpr htot).trans (by push_cast; linarith)
  have hlower : (q : ℝ) * u - 2 ≤
      (((Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u).card : ℝ) := by
    by_cases hm0 : m = 0
    · have hqu_lt : (q : ℝ) * u < 1 := by
        have := Nat.lt_floor_add_one ((q : ℝ) * u)
        dsimp only [m] at hm0; rw [hm0] at this; simpa using this
      have h0 : (0 : ℝ) ≤
          (((Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let S := (Finset.Icc 1 q).filter fun j : ℕ ↦ Int.fract ((j : ℝ) * α) < u
      let T := Finset.Icc 1 (m - 1)
      have hT_sub : T ⊆ S.image (rotRes α k) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hr_range : r ∈ Finset.range q := Finset.mem_range.mpr (by omega)
        rw [← image_rotRes_Icc hα k, Finset.mem_image] at hr_range
        obtain ⟨j, hjI, hjr⟩ := hr_range
        obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hjI
        have hres1 : 1 ≤ rotRes α k j := by omega
        obtain ⟨_, herr⟩ := abs_fract_mul_sub_rotRes_div_lt hα k hj1 hjq hres1
        have hr_le_real : (rotRes α k j : ℝ) ≤ (m : ℝ) - 1 := by
          rw [hjr]
          have h1 : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ m)
          linarith
        have hm_le : (m : ℝ) ≤ (q : ℝ) * u := Nat.floor_le (mul_nonneg hqpos.le hu0)
        have hdiv_le : (rotRes α k j : ℝ) / (q : ℝ) ≤ u - 1 / (q : ℝ) := by
          rw [sub_eq_add_neg, le_add_neg_iff_add_le, ← add_div]
          exact (div_le_iff₀ hqpos).mpr (by linarith)
        have hlt_u : Int.fract ((j : ℝ) * α) < u := by
          linarith [(abs_lt.mp herr).2]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hlt_u⟩, hjr⟩
      have hcard_le : m - 1 ≤ S.card := by
        simpa [T, Nat.card_Icc] using (Finset.card_le_card hT_sub).trans Finset.card_image_le
      have hcard_r : ((m - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hcard_le
      have hm_gt : (q : ℝ) * u < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      linarith
  rw [localDiscrepancy_def, hcnt, hvol, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Convergent-denominator $L_\infty$ star discrepancy bound for irrational circle rotations:
$D_{q_k(\alpha)}^*(\{j\alpha\}) \le 2 / q_k(\alpha)$ for every irrational $\alpha$ and
$k \in \mathbb{N}$. -/
theorem seqStarDiscrepancy_fract_mul_convDen_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    seqStarDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) (Dynamics.convDen α k) ≤
      2 / (Dynamics.convDen α k : ℝ) := by
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract ((j : ℝ) * α)
  let q := Dynamics.convDen α k
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hα k
  rw [seqStarDiscrepancy_def]
  refine div_le_div_of_nonneg_right ?_ hqpos.le
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy (seqPrefix ω q) (axisBox 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_localDiscrepancy_fract_mul_convDen_le_two hα k ht

/-- Convergent-denominator $L_\infty$ extreme discrepancy bound for irrational circle rotations:
$D_{q_k(\alpha)}(\{j\alpha\}) \le 4 / q_k(\alpha)$ for every irrational $\alpha$ and
$k \in \mathbb{N}$. -/
theorem seqExtremeDiscrepancy_fract_mul_convDen_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) (Dynamics.convDen α k) ≤
      4 / (Dynamics.convDen α k : ℝ) := by
  have h := (seqExtremeDiscrepancy_le_two_pow_mul_star
    (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) (Dynamics.convDen α k)).trans
    (mul_le_mul_of_nonneg_left (seqStarDiscrepancy_fract_mul_convDen_le hα k) (by positivity))
  have h2 : (2 : ℝ) ^ 1 * (2 / (Dynamics.convDen α k : ℝ)) = 4 / (Dynamics.convDen α k : ℝ) := by
    ring
  exact h.trans_eq h2

/-- For every irrational $\alpha$, there exist arbitrarily large $N \ge 1$ with
$D_N^*(\{j\alpha\}) \le 2 / N$. -/
theorem exists_frequently_seqStarDiscrepancy_fract_mul_le {α : ℝ} (hα : Irrational α) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqStarDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) N ≤ C / (N : ℝ) := by
  refine ⟨2, two_pos, fun M ↦ ?_⟩
  refine ⟨Dynamics.convDen α (2 * M), ?_, Dynamics.one_le_convDen hα (2 * M),
    seqStarDiscrepancy_fract_mul_convDen_le hα (2 * M)⟩
  have h2m := PaperLib.Dynamics.two_pow_mul_convDen_le hα 0 M
  rw [Dynamics.convDen_zero, mul_one, zero_add] at h2m
  exact (Nat.lt_two_pow_self (n := M)).le.trans h2m

/-- For every irrational $\alpha$, there exist arbitrarily large $N \ge 1$ with
$D_N(\{j\alpha\}) \le C / N$. -/
theorem exists_frequently_seqExtremeDiscrepancy_fract_mul_le {α : ℝ} (hα : Irrational α) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) N ≤ C / (N : ℝ) := by
  refine ⟨4, by norm_num, fun M ↦ ?_⟩
  refine ⟨Dynamics.convDen α (2 * M), ?_, Dynamics.one_le_convDen hα (2 * M),
    seqExtremeDiscrepancy_fract_mul_convDen_le hα (2 * M)⟩
  have h2m := PaperLib.Dynamics.two_pow_mul_convDen_le hα 0 M
  rw [Dynamics.convDen_zero, mul_one, zero_add] at h2m
  exact (Nat.lt_two_pow_self (n := M)).le.trans h2m

/-- The one-dimensional circle rotation $j \mapsto (\{j\alpha\})$ is uniformly distributed in
$[0, 1]^1$ if and only if $\alpha$ is irrational. -/
theorem isUniformlyDistributedCube_finOne_fract_mul_iff (α : ℝ) :
    IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) ↔ Irrational α :=
  (isUniformlyDistributedCube_finOne_fract_iff _).trans (Real.isEquidistributedModOne_nat_mul_iff α)

/-- Every irrational circle rotation $j \mapsto (\{j\alpha\})$ is uniformly distributed in
$[0, 1]^1$. -/
theorem isUniformlyDistributedCube_finOne_fract_mul_of_irrational {α : ℝ} (hα : Irrational α) :
    IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α)) :=
  (isUniformlyDistributedCube_finOne_fract_mul_iff α).mpr hα

/-- The rotation $j \mapsto (\{j\sqrt{2}\})$ is uniformly distributed in $[0, 1]^1$. -/
theorem isUniformlyDistributedCube_finOne_fract_mul_sqrt_two :
    IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * √2)) :=
  isUniformlyDistributedCube_finOne_fract_mul_of_irrational irrational_sqrt_two

/-- The rotation $j \mapsto (\{j\sqrt{2}\})$ achieves $D_N \le C / N$ for infinitely many
$N \ge 1$. -/
theorem exists_frequently_seqExtremeDiscrepancy_fract_mul_sqrt_two :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * √2)) N ≤ C / (N : ℝ) :=
  exists_frequently_seqExtremeDiscrepancy_fract_mul_le irrational_sqrt_two

/-- The zero-angle rotation $j \mapsto (\{j \cdot 0\})$ is not uniformly distributed in
$[0, 1]^1$. -/
theorem not_isUniformlyDistributedCube_finOne_fract_mul_zero :
    ¬ IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * (0 : ℝ))) := by
  rw [isUniformlyDistributedCube_finOne_fract_mul_iff]
  simp

/-- The half-turn rotation $j \mapsto (\{j / 2\})$ is not uniformly distributed in $[0, 1]^1$. -/
theorem not_isUniformlyDistributedCube_finOne_fract_mul_half :
    ¬ IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * (1 / 2 : ℝ))) := by
  rw [isUniformlyDistributedCube_finOne_fract_mul_iff]
  simp

/-- The zero-angle rotation $j \mapsto (\{j \cdot 0\})$ cannot achieve $D_N \le C / N$ for
arbitrarily large $N$. -/
theorem not_exists_frequently_seqExtremeDiscrepancy_fract_mul_zero :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * (0 : ℝ))) N ≤
        C / (N : ℝ) := by
  classical
  rintro ⟨C, hC, hfreq⟩
  obtain ⟨N, hMN, hN1, hbound⟩ := hfreq (⌈2 * C⌉₊ + 1)
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract ((j : ℝ) * (0 : ℝ))
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let y : Fin 1 → ℝ := fun _ ↦ 3 / 4
  have hx : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hy : y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hxy : ∀ i : Fin 1, x i ≤ y i := fun _ ↦ by norm_num
  have hdisc := abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω hN1 hx hy hxy
  have hvol : volume.real (axisBox x y) = 1 / 2 := by
    rw [volume_real_axisBox hxy]; norm_num [x, y]
  have hcard : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hmem
    have h0 := mem_axisBox.mp hmem 0
    simp only [ω, mul_zero, Int.fract_zero, x, y, Set.mem_Ico] at h0
    linarith
  rw [hcard, hvol, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdisc
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hMlt : 2 * C < (N : ℝ) := by
    have hceil : 2 * C ≤ (⌈2 * C⌉₊ : ℝ) := Nat.le_ceil _
    have hMN_r : ((⌈2 * C⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    push_cast at hMN_r
    linarith
  have hlt : C / (N : ℝ) < 1 / 2 := (div_lt_div_iff₀ hNpos two_pos).mpr (by linarith)
  linarith

/-- The half-turn rotation $j \mapsto (\{j / 2\})$ cannot achieve $D_N \le C / N$ for
arbitrarily large $N$. -/
theorem not_exists_frequently_seqExtremeDiscrepancy_fract_mul_half :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * (1 / 2 : ℝ))) N ≤
        C / (N : ℝ) := by
  classical
  rintro ⟨C, hC, hfreq⟩
  obtain ⟨N, hMN, hN1, hbound⟩ := hfreq (⌈4 * C⌉₊ + 1)
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract ((j : ℝ) * (1 / 2 : ℝ))
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 8
  let y : Fin 1 → ℝ := fun _ ↦ 3 / 8
  have hx : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hy : y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hxy : ∀ i : Fin 1, x i ≤ y i := fun _ ↦ by norm_num
  have hdisc := abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω hN1 hx hy hxy
  have hvol : volume.real (axisBox x y) = 1 / 4 := by
    rw [volume_real_axisBox hxy]; norm_num [x, y]
  have hcard : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hmem
    have h0 := mem_axisBox.mp hmem 0
    simp only [ω, x, y, Set.mem_Ico] at h0
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hfr : Int.fract ((j : ℝ) * (1 / 2 : ℝ)) = 0 := by
        rw [hm]; push_cast
        rw [show ((m : ℝ) + (m : ℝ)) * (1 / 2 : ℝ) = (m : ℝ) by ring, Int.fract_natCast]
      linarith [h0.1]
    · have hfr : Int.fract ((j : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
        rw [hm]; push_cast
        rw [show (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) = (m : ℝ) + (1 / 2 : ℝ) by ring,
          Int.fract_natCast_add, Int.fract_eq_self.mpr (by norm_num)]
      linarith [h0.2]
  rw [hcard, hvol, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hdisc
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hMlt : 4 * C < (N : ℝ) := by
    have hceil : 4 * C ≤ (⌈4 * C⌉₊ : ℝ) := Nat.le_ceil _
    have hMN_r : ((⌈4 * C⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    push_cast at hMN_r
    linarith
  have hlt : C / (N : ℝ) < 1 / 4 := (div_lt_div_iff₀ hNpos (by norm_num)).mpr (by linarith)
  linarith

end NumberTheory.Discrepancy
