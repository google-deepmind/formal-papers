module

public import PaperLib.NumberTheory.SchlesingerZudilin.Algebra
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Schlesinger–Zudilin Formal $q$-Zeta Series, Partition Coefficients, and Duality Invariance

This module formalizes the formal power series evaluation of Schlesinger–Zudilin multiple $q$-zeta
values in $\mathbb{Q}\llbracket q \rrbracket$, their finite partition-block coefficient formulas,
and Zhao's duality invariance theorem.

## Main declarations

- `SchlesingerZudilin.qGeomFactor`, `SchlesingerZudilin.StrictDecChain`,
  `SchlesingerZudilin.chainNext`, `SchlesingerZudilin.boundedChainFinset`,
  `SchlesingerZudilin.szBlockTerm`, `SchlesingerZudilin.szSeriesBlocks`,
  `SchlesingerZudilin.szZetaWord`, `SchlesingerZudilin.szZetaLinear`: Lambert-type factors,
  strictly decreasing positive integer chains, formal summability in the product topology, and
  $\zeta_q^{\mathrm{SZ}}$.
- `SchlesingerZudilin.szCoeffNat`, `SchlesingerZudilin.szPsi`,
  `SchlesingerZudilin.szPsi_admissibleWordAlg_eq_szCoeffNat`,
  `SchlesingerZudilin.szCoeffNat_szDualBlocks`, `SchlesingerZudilin.szZetaLinear_szDualAlg`,
  `SchlesingerZudilin.szPsi_szDualAlg`: degree-$N$ coefficient functional $\psi_N$, finite
  partition-block formula, and Zhao's duality invariance theorem.

## References

* Benjamin Brindle, *Combinatorial interpretation of the Schlesinger-Zudilin stuffle product*,
  arXiv:2409.16966 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SchlesingerZudilin

open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Lambert Factors, Strictly Decreasing Chains, and Formal $q$-Series -/

section FormalQSeries

/-- The formal power series factor $q^m / (1 - q^m) \in \mathbb{Q}\llbracket q \rrbracket$. -/
noncomputable def qGeomFactor (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ m * Ring.inverse (1 - PowerSeries.X ^ m)

lemma qGeomFactor_def (m : ℕ) :
    qGeomFactor m = PowerSeries.X ^ m * Ring.inverse (1 - PowerSeries.X ^ m) := rfl

@[simp] lemma qGeomFactor_zero : qGeomFactor 0 = 0 := by simp [qGeomFactor_def]

private lemma isUnit_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp [show m ≠ 0 by omega]

private lemma coeff_ringInverse_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    PowerSeries.coeff N (Ring.inverse (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)) =
      if m ∣ N then 1 else 0 := by
  let g : PowerSeries ℚ := PowerSeries.mk fun n ↦ if m ∣ n then 1 else 0
  suffices h : Ring.inverse (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) = g by
    rw [h, PowerSeries.coeff_mk]
  have hmul : (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * g = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    by_cases hmn : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [add_comm m d, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp only [show d + m ≠ 0 by omega, ite_false, Nat.dvd_add_self_right]; split_ifs <;> ring
    · have hlt : n < m := Nat.lt_of_not_ge hmn
      rw [show PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ m * g) = 0 by
        rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        simp [PowerSeries.coeff_X_pow, show p.1 ≠ m by rw [Finset.mem_antidiagonal] at hp; omega],
        sub_zero, PowerSeries.coeff_mk]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [hn0, show ¬ m ∣ n from
          fun hd ↦ hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)]
  calc Ring.inverse (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)
      = Ring.inverse (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * g) := by rw [hmul, mul_one]
    _ = g := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow hm), one_mul]

/-- Coefficient of $q^m / (1 - q^m)$ for $1 \le m$. -/
theorem coeff_qGeomFactor {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    PowerSeries.coeff N (qGeomFactor m) = if 1 ≤ N ∧ m ∣ N then 1 else 0 := by
  rw [qGeomFactor_def]; by_cases hmn : m ≤ N
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm m d, PowerSeries.coeff_X_pow_mul, coeff_ringInverse_one_sub_X_pow hm]
    simp [show 1 ≤ d + m by omega, Nat.dvd_add_self_right]
  · rw [show PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℚ) ^ m *
        Ring.inverse (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)) = 0 by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp [PowerSeries.coeff_X_pow, show p.1 ≠ m by rw [Finset.mem_antidiagonal] at hp; omega],
      eq_comm, ite_eq_right_iff]
    exact fun ⟨hN1, hdvd⟩ ↦ absurd (Nat.le_of_dvd hN1 hdvd) hmn

lemma sum_Icc_choose_sub_one (z n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (m - 1).choose z = n.choose (z + 1) := by
  rcases n with _ | t
  · simp
  · have hbij : ∑ m ∈ Finset.Icc 1 (t + 1), (m - 1).choose z =
        ∑ i ∈ Finset.range (t + 1), i.choose z :=
      Finset.sum_bij' (fun m _ ↦ m - 1) (fun i _ ↦ i + 1)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    rw [hbij]
    rcases lt_or_ge t z with htz | hzt
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Finset.sum_eq_zero fun i hi ↦
        Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hi; omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hzt
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le z) (by omega),
        Finset.sum_eq_zero (fun i hi ↦ Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hi).2),
        zero_add, Finset.Ico_add_one_right_eq_Icc]
      simpa [add_comm z d] using Nat.sum_Icc_choose (z + d) z

/-- Negative binomial / stars-and-bars coefficient formula for $(q^m / (1 - q^m))^k$. -/
theorem coeff_qGeomFactor_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (N : ℕ) :
    PowerSeries.coeff N (qGeomFactor m ^ k) =
      ∑ n ∈ Finset.Icc 1 N, if m * n = N then (Nat.choose (n - 1) (k - 1) : ℚ) else 0 := by
  have hrhs_eval : ∀ r N' : ℕ,
      (∑ n ∈ Finset.Icc 1 N', if m * n = N' then (Nat.choose (n - 1) r : ℚ) else 0) =
        if 1 ≤ N' ∧ m ∣ N' then (Nat.choose (N' / m - 1) r : ℚ) else 0 := fun r N' ↦ by
    split_ifs with h
    · rcases h with ⟨hN1, ⟨n, rfl⟩⟩
      have hn1 : 1 ≤ n := by
        cases n with
        | zero => simp at hN1
        | succ k => exact Nat.le_add_left 1 k
      rw [Nat.mul_div_cancel_left n hm, Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [show m * b ≠ m * n from fun h ↦ hbn (Nat.eq_of_mul_eq_mul_left hm h)]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hn1, Nat.le_mul_of_pos_left n hm⟩) hnot
    · refine Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun hmn ↦ ?_
      exact absurd ⟨hmn ▸ Nat.mul_pos hm (Finset.mem_Icc.mp hn).1, ⟨n, hmn.symm⟩⟩ h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 1 j]
  induction j generalizing N with
  | zero =>
    rw [zero_add, pow_one, Nat.sub_self, hrhs_eval, coeff_qGeomFactor hm N]; split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Nat.add_sub_cancel, hrhs_eval, show
      ∑ p ∈ Finset.antidiagonal N,
        PowerSeries.coeff p.1 (qGeomFactor m ^ (j + 1)) * PowerSeries.coeff p.2 (qGeomFactor m) =
        ∑ p ∈ (Finset.antidiagonal N).filter
          (fun p ↦ (1 ≤ p.1 ∧ m ∣ p.1) ∧ (1 ≤ p.2 ∧ m ∣ p.2)),
          (Nat.choose (p.1 / m - 1) j : ℚ) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ih p.1 (Nat.le_add_right 1 j), hrhs_eval, coeff_qGeomFactor hm p.2, Nat.add_sub_cancel]
      split_ifs <;> simp_all]
    split_ifs with hN
    · rcases hN with ⟨hN1, ⟨n, rfl⟩⟩
      have hn1 : 1 ≤ n := by
        cases n with
        | zero => simp at hN1
        | succ k => exact Nat.le_add_left 1 k
      rw [Nat.mul_div_cancel_left n hm]
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp only [mul_one, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨hanti, ⟨hp1, hd1⟩, ⟨hp2, hd2⟩⟩
        rw [Finset.mem_antidiagonal] at hanti
        have := Nat.le_of_dvd hp1 hd1; have := Nat.le_of_dvd hp2 hd2; omega
      · obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
        have hbij : (∑ p ∈ (Finset.antidiagonal (m * (r + 2))).filter
            (fun p ↦ (1 ≤ p.1 ∧ m ∣ p.1) ∧ (1 ≤ p.2 ∧ m ∣ p.2)),
            (Nat.choose (p.1 / m - 1) j : ℚ)) =
            ∑ i ∈ Finset.Icc 1 (r + 1), (Nat.choose (i - 1) j : ℚ) := by
          symm
          refine Finset.sum_bij' (fun i _ ↦ (m * i, m * (r + 2 - i))) (fun p _ ↦ p.1 / m)
            ?_ ?_ (fun _ _ ↦ Nat.mul_div_cancel_left _ hm) ?_
            (fun _ _ ↦ by dsimp only; rw [Nat.mul_div_cancel_left _ hm])
          · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_antidiagonal]
            exact ⟨by rw [← mul_add]; congr 1; omega, ⟨Nat.mul_pos hm hi.1, dvd_mul_right m _⟩,
              ⟨Nat.mul_pos hm (by omega), dvd_mul_right m _⟩⟩
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hanti, ⟨hp1, q1, hq1⟩, ⟨hp2, q2, hq2⟩⟩
            rw [Finset.mem_antidiagonal] at hanti
            have hq1_pos : 1 ≤ q1 := by
              cases q1 with | zero => simp [hq1] at hp1 | succ k => exact Nat.le_add_left 1 k
            have hq2_pos : 1 ≤ q2 := by
              cases q2 with | zero => simp [hq2] at hp2 | succ k => exact Nat.le_add_left 1 k
            have := Nat.eq_of_mul_eq_mul_left hm (by linarith : m * (q1 + q2) = m * (r + 2))
            rw [Finset.mem_Icc, hq1, Nat.mul_div_cancel_left _ hm]; omega
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hanti, ⟨_, q1, hq1⟩, ⟨_, q2, hq2⟩⟩
            rw [Finset.mem_antidiagonal] at hanti
            have := Nat.eq_of_mul_eq_mul_left hm (by linarith : m * (q1 + q2) = m * (r + 2))
            ext <;> dsimp only
            · rw [hq1, Nat.mul_div_cancel_left _ hm]
            · rw [hq1, hq2, Nat.mul_div_cancel_left _ hm]; congr 1; omega
        rw [hbij, ← Nat.cast_sum, sum_Icc_choose_sub_one, show r + 2 - 1 = r + 1 by omega]
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hanti, ⟨hp1, hd1⟩, ⟨_, hd2⟩⟩
      rw [Finset.mem_antidiagonal] at hanti
      exact absurd ⟨by omega, hanti ▸ dvd_add hd1 hd2⟩ hN

/-- Vanishing of `coeff N (qGeomFactor m ^ k)` below degree `k * m` when `1 ≤ m` and `1 ≤ k`. -/
theorem coeff_qGeomFactor_pow_eq_zero_of_lt {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hN : N < k * m) : PowerSeries.coeff N (qGeomFactor m ^ k) = 0 := by
  rw [coeff_qGeomFactor_pow hm hk N]
  refine Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun hmn ↦ ?_
  have hlt : n < k := by
    by_contra hge
    have hmk : k * m ≤ m * n := mul_comm k m ▸ Nat.mul_le_mul_left m (not_lt.mp hge)
    omega
  rw [Nat.choose_eq_zero_of_lt (Nat.sub_lt_sub_right (Finset.mem_Icc.mp hn).1 hlt), Nat.cast_zero]

/-- Exact binomial evaluation of `coeff (m * n) (qGeomFactor m ^ k)` for positive `m, k, n`. -/
theorem coeff_qGeomFactor_pow_mul {m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    PowerSeries.coeff (m * n) (qGeomFactor m ^ k) = (Nat.choose (n - 1) (k - 1) : ℚ) := by
  rw [coeff_qGeomFactor_pow hm hk (m * n), Finset.sum_eq_single n]
  · simp
  · intro b _ hbn; simp [show m * b ≠ m * n from fun h ↦ hbn (Nat.eq_of_mul_eq_mul_left hm h)]
  · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hn, Nat.le_mul_of_pos_left n hm⟩) h

lemma coeff_prod_eq_zero_of_lt_sum {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ n < b i, PowerSeries.coeff n (f i) = 0)
    {N : ℕ} (hN : N < ∑ i ∈ s, b i) : PowerSeries.coeff N (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hN; rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 < b a
    · rw [hf a (Finset.mem_insert_self a s) p.1 hp1, zero_mul]
    · rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (by omega), mul_zero]

/-- Strictly decreasing positive $d$-tuples $(m_0 > m_1 > \cdots > m_{d-1} > 0)$ in $\mathbb{N}$. -/
abbrev StrictDecChain (d : ℕ) : Type :=
  {m : Fin d → ℕ // (∀ j, 0 < m j) ∧ StrictAnti m}

/-- Next entry $m_{j+1}$ along a strictly decreasing positive chain ($m_d := 0$). -/
def chainNext {d : ℕ} (m : StrictDecChain d) (j : Fin d) : ℕ :=
  if h : j.val + 1 < d then m.val ⟨j.val + 1, h⟩ else 0

lemma chainNext_def {d : ℕ} (m : StrictDecChain d) (j : Fin d) :
    chainNext m j = if h : j.val + 1 < d then m.val ⟨j.val + 1, h⟩ else 0 := rfl

lemma chainNext_lt {d : ℕ} (m : StrictDecChain d) (j : Fin d) : chainNext m j < m.val j := by
  rw [chainNext_def]; split_ifs with h
  · exact m.property.2 (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self j.val)
  · exact m.property.1 j

/-- Finite set of strictly decreasing positive $d$-tuples bounded above by $M$. -/
noncomputable def boundedChainFinset (d M : ℕ) : Finset (StrictDecChain d) := by
  classical
  exact Finset.univ.map
    { toFun := fun (f : {f : Fin d → Fin (M + 1) // (∀ j, 0 < (f j).val) ∧ StrictAnti f}) ↦
        ⟨fun j ↦ (f.val j).val, f.property.1, fun _ _ hij ↦ f.property.2 hij⟩
      inj' _ _ h := by ext j; exact congrFun (congrArg Subtype.val h) j }

@[simp] lemma mem_boundedChainFinset_iff {d M : ℕ} {m : StrictDecChain d} :
    m ∈ boundedChainFinset d M ↔ ∀ j : Fin d, m.val j ≤ M := by
  classical
  simp only [boundedChainFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨f, hf⟩ j ↦ hf ▸ Nat.lt_succ_iff.mp (f.val j).isLt,
    fun hle ↦ ⟨⟨fun j ↦ ⟨m.val j, Nat.lt_succ_of_le (hle j)⟩, m.property.1,
      fun _ _ h ↦ m.property.2 h⟩, rfl⟩⟩

lemma mem_boundedChainFinset_of_head_le {d M : ℕ} {m : StrictDecChain d}
    (h0 : d ≠ 0) (hm0 : m.val ⟨0, Nat.pos_of_ne_zero h0⟩ ≤ M) :
    m ∈ boundedChainFinset d M :=
  mem_boundedChainFinset_iff.mpr fun j ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
    · have hjeq : j = ⟨0, Nat.pos_of_ne_zero h0⟩ := Fin.ext hj0.symm
      exact hjeq ▸ hm0
    · exact le_trans
        (le_of_lt (m.property.2 (show (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin d) < j from hjpos)))
        hm0

/-- The $q$-series summand in $\mathbb{Q}\llbracket q \rrbracket$ for `bs` and `m`. -/
noncomputable def szBlockTerm (bs : List (ℕ+ × ℕ)) (m : StrictDecChain bs.length) :
    PowerSeries ℚ :=
  ∏ j : Fin bs.length,
    (Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) : PowerSeries ℚ) *
      qGeomFactor (m.val j) ^ (bs[j.val].1.val)

lemma szBlockTerm_def (bs : List (ℕ+ × ℕ)) (m : StrictDecChain bs.length) :
    szBlockTerm bs m = ∏ j : Fin bs.length,
      (Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) : PowerSeries ℚ) *
        qGeomFactor (m.val j) ^ (bs[j.val].1.val) := rfl

@[simp] lemma szBlockTerm_nil (m : StrictDecChain 0) : szBlockTerm [] m = 1 := by
  simp [szBlockTerm_def]

lemma coeff_szBlockTerm_eq_zero_of_lt {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ [])
    (m : StrictDecChain bs.length) {N : ℕ} (hN : N < m.val ⟨0, List.length_pos_iff.mpr hbs⟩) :
    PowerSeries.coeff N (szBlockTerm bs m) = 0 := by
  have hd : 0 < bs.length := List.length_pos_iff.mpr hbs
  let b : Fin bs.length → ℕ := fun j ↦ bs[j.val].1.val * m.val j
  have hsum : m.val ⟨0, hd⟩ ≤ ∑ j : Fin bs.length, b j :=
    le_trans (Nat.le_mul_of_pos_left _ bs[0].1.pos)
      (Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hd⟩))
  refine coeff_prod_eq_zero_of_lt_sum Finset.univ _ b (fun j _ n hn ↦ ?_) (lt_of_lt_of_le hN hsum)
  rw [PowerSeries.coeff_natCast_mul,
    coeff_qGeomFactor_pow_eq_zero_of_lt (m.property.1 j) bs[j.val].1.pos hn, mul_zero]

/-- Coefficientwise finite support of `szBlockTerm bs` for `bs ≠ []`. -/
theorem finite_support_coeff_szBlockTerm {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ []) (N : ℕ) :
    {m : StrictDecChain bs.length | PowerSeries.coeff N (szBlockTerm bs m) ≠ 0}.Finite :=
  (boundedChainFinset bs.length N).finite_toSet.subset fun m hm ↦ Finset.mem_coe.mpr <|
    mem_boundedChainFinset_of_head_le (List.length_pos_iff.mpr hbs).ne' <| by
      by_contra hgt; exact hm (coeff_szBlockTerm_eq_zero_of_lt hbs m (Nat.lt_of_not_ge hgt))

/-- Formal summability of `szBlockTerm bs` in `PowerSeries ℚ` with the product topology. -/
theorem summable_szBlockTerm (bs : List (ℕ+ × ℕ)) : Summable (szBlockTerm bs) := by
  by_cases hbs : bs = []
  · subst hbs
    exact summable_of_ne_finset_zero (s := {⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩})
      fun m hm ↦ absurd (Subtype.ext (funext fun j ↦ j.elim0)) (Finset.mem_singleton.not.mp hm)
  · rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    exact fun N ↦ summable_of_hasFiniteSupport (finite_support_coeff_szBlockTerm hbs N)

/-- Formal $q$-series $\zeta_q^{\mathrm{SZ}}$ evaluated on a block list `bs : List (ℕ+ × ℕ)`. -/
noncomputable def szSeriesBlocks (bs : List (ℕ+ × ℕ)) : PowerSeries ℚ :=
  if bs = [] then 1 else ∑' m : StrictDecChain bs.length, szBlockTerm bs m

@[simp] lemma szSeriesBlocks_nil : szSeriesBlocks [] = 1 := rfl

lemma szSeriesBlocks_of_ne_nil {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ []) :
    szSeriesBlocks bs = ∑' m : StrictDecChain bs.length, szBlockTerm bs m := ite_eq_right hbs

/-- `szSeriesBlocks bs` equals the `tsum` over `StrictDecChain bs.length` for every `bs`. -/
theorem szSeriesBlocks_eq_tsum (bs : List (ℕ+ × ℕ)) :
    szSeriesBlocks bs = ∑' m : StrictDecChain bs.length, szBlockTerm bs m := by
  by_cases hbs : bs = []
  · subst hbs
    let m0 : StrictDecChain ([] : List (ℕ+ × ℕ)).length :=
      ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    rw [szSeriesBlocks_nil, tsum_eq_single m0
      (fun m hm ↦ absurd (Subtype.ext (funext fun j ↦ j.elim0)) hm)]
    simp [szBlockTerm]
  · exact szSeriesBlocks_of_ne_nil hbs

lemma coeff_szSeriesBlocks_eq_sum {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ []) (N : ℕ) :
    PowerSeries.coeff N (szSeriesBlocks bs) =
      ∑ m ∈ boundedChainFinset bs.length N, PowerSeries.coeff N (szBlockTerm bs m) := by
  rw [szSeriesBlocks_of_ne_nil hbs,
    ← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp
      (summable_szBlockTerm bs).hasSum N).tsum_eq]
  refine tsum_eq_sum fun m hm ↦ coeff_szBlockTerm_eq_zero_of_lt hbs m ?_
  by_contra hle
  exact hm (mem_boundedChainFinset_of_head_le (List.length_pos_iff.mpr hbs).ne' (not_lt.mp hle))

/-- Formal $q$-zeta series $\zeta_q^{\mathrm{SZ}}(W)$ of an admissible word $W$. -/
noncomputable def szZetaWord (w : {w : SZWord // IsAdmissibleSZWord w}) : PowerSeries ℚ :=
  szSeriesBlocks (szBlockEquiv.symm w)

lemma szZetaWord_def (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szZetaWord w = szSeriesBlocks (szBlockEquiv.symm w) := rfl

@[simp] lemma szZetaWord_szBlockEquiv (bs : List (ℕ+ × ℕ)) :
    szZetaWord (szBlockEquiv bs) = szSeriesBlocks bs := by
  rw [szZetaWord_def, Equiv.symm_apply_apply]

@[simp] lemma szZetaWord_one : szZetaWord ⟨1, isAdmissibleSZWord_one⟩ = 1 :=
  szZetaWord_szBlockEquiv []

/-- Formal $q$-series convergence (`HasSum`) for `szZetaWord (szBlockEquiv bs)`. -/
theorem hasSum_szZetaWord_blocks (bs : List (ℕ+ × ℕ)) :
    HasSum (szBlockTerm bs) (szZetaWord (szBlockEquiv bs)) := by
  rw [szZetaWord_szBlockEquiv, szSeriesBlocks_eq_tsum]; exact (summable_szBlockTerm bs).hasSum

/-- Formal $q$-series `tsum` representation for `szZetaWord (szBlockEquiv bs)`. -/
theorem szZetaWord_blocks_eq_tsum (bs : List (ℕ+ × ℕ)) :
    szZetaWord (szBlockEquiv bs) = ∑' m : StrictDecChain bs.length, szBlockTerm bs m := by
  rw [szZetaWord_szBlockEquiv, szSeriesBlocks_eq_tsum]

/-- Raw $\mathbb{Q}$-linear lift of `szZetaWord` to `SZWordAlgebra`. -/
noncomputable def szZetaRaw : SZWordAlgebra →ₗ[ℚ] PowerSeries ℚ :=
  szLinearLift fun w ↦ if hw : IsAdmissibleSZWord w then szZetaWord ⟨w, hw⟩ else 0

lemma szZetaRaw_single_of_admissible {w : SZWord} (hw : IsAdmissibleSZWord w) (c : ℚ) :
    szZetaRaw (MonoidAlgebra.single w c) = c • szZetaWord ⟨w, hw⟩ := by
  rw [szZetaRaw, szLinearLift_single, dite_eq_left hw]

/-- Restriction of $\zeta_q^{\mathrm{SZ}}$ to `AdmissibleSZSubmodule`. -/
noncomputable def szZetaSubmodule : AdmissibleSZSubmodule →ₗ[ℚ] PowerSeries ℚ :=
  szZetaRaw.comp AdmissibleSZSubmodule.subtype

/-- The $\mathbb{Q}$-linear Schlesinger–Zudilin evaluation $\zeta_q^{\mathrm{SZ}}$ on
`AdmissibleSZAlgebra`. -/
noncomputable def szZetaLinear : AdmissibleSZAlgebra →ₗ[ℚ] PowerSeries ℚ :=
  szZetaRaw.comp (SZStuffleAlgebra.toLinearEquiv.toLinearMap.comp
    admissibleSZSubalgebra.val.toLinearMap)

@[simp] lemma szZetaLinear_admissibleWordAlg (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szZetaLinear (admissibleWordAlg w) = szZetaWord w := by
  change szZetaRaw (MonoidAlgebra.single w.val 1) = szZetaWord w
  rw [szZetaRaw_single_of_admissible w.property, one_smul]

@[simp] lemma szZetaLinear_one : szZetaLinear 1 = 1 := by
  change szZetaRaw (MonoidAlgebra.single 1 1) = 1
  rw [szZetaRaw_single_of_admissible isAdmissibleSZWord_one, one_smul, szZetaWord_one]

private lemma eq_on_admissibleSZAlgebra {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : AdmissibleSZAlgebra →ₗ[ℚ] V}
    (h : ∀ bs : List (ℕ+ × ℕ),
      L₁ (admissibleWordAlg (szBlockEquiv bs)) = L₂ (admissibleWordAlg (szBlockEquiv bs))) :
    L₁ = L₂ := by
  ext ⟨⟨f⟩, hf⟩
  let mkWord (w : {w // w ∈ f.coeff.support}) : {u : SZWord // IsAdmissibleSZWord u} :=
    ⟨w.val, mem_admissibleSZSubmodule_iff.mp hf w.val (Finsupp.mem_support_iff.mp w.property)⟩
  have hf_sum : (⟨SZStuffleAlgebra.ofRaw f, hf⟩ : AdmissibleSZAlgebra) =
      ∑ w ∈ f.coeff.support.attach, f.coeff w.val • admissibleWordAlg (mkWord w) := by
    ext1; apply SZStuffleAlgebra.ext
    have hcoe : ∀ (s : Finset {w // w ∈ f.coeff.support})
        (g : {w // w ∈ f.coeff.support} → AdmissibleSZAlgebra),
        (∑ u ∈ s, g u).val.toRaw = ∑ u ∈ s, (g u).val.toRaw := by
      classical intro s g; induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    change f =
      (∑ w ∈ f.coeff.support.attach, f.coeff w.val • admissibleWordAlg (mkWord w)).val.toRaw
    rw [hcoe]; conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun w _ ↦ by
      change MonoidAlgebra.single w.val (f.coeff w.val) =
        f.coeff w.val • MonoidAlgebra.single w.val 1
      simp [MonoidAlgebra.smul_single]
  rw [hf_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rw [← szBlockEquiv.apply_symm_apply (mkWord w)]
  exact h (szBlockEquiv.symm (mkWord w))

end FormalQSeries

/-! ### Section 2: Partition-Block Coefficients, Flat Chains, and Zhao's Duality -/

section CoefficientsAndDuality

/-- Finite set of $d$-tuples of positive multiplicities $(n_0, \dots, n_{d-1})$ bounded by $N$. -/
noncomputable def boundedPosVecFinset (d N : ℕ) : Finset {n : Fin d → ℕ // ∀ j, 1 ≤ n j} := by
  classical
  exact Finset.univ.map
    { toFun := fun (f : Fin d → {x : Fin (N + 1) // 1 ≤ x.val}) ↦
        ⟨fun j ↦ (f j).val.val, fun j ↦ (f j).property⟩
      inj' _ _ h := by ext j; exact congrFun (congrArg Subtype.val h) j }

private lemma mem_boundedPosVecFinset_iff {d N : ℕ} {n : {n : Fin d → ℕ // ∀ j, 1 ≤ n j}} :
    n ∈ boundedPosVecFinset d N ↔ ∀ j : Fin d, n.val j ≤ N := by
  classical
  simp only [boundedPosVecFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨f, hf⟩ j ↦ hf ▸ Nat.lt_succ_iff.mp (f j).val.isLt,
    fun hle ↦ ⟨fun j ↦ ⟨⟨n.val j, Nat.lt_succ_of_le (hle j)⟩, n.property j⟩, rfl⟩⟩

/-- Explicit finite partition-block sum for the degree-$N$ coefficient of
$\zeta_q^{\mathrm{SZ}}(u_{k_1} u_0^{z_1} \cdots u_{k_d} u_0^{z_d})$ in $\mathbb{N}$. -/
noncomputable def szCoeffNat (bs : List (ℕ+ × ℕ)) (N : ℕ) : ℕ :=
  if bs = [] then if N = 0 then 1 else 0
  else ∑ m ∈ boundedChainFinset bs.length N, ∑ n ∈ boundedPosVecFinset bs.length N,
    if (∑ j : Fin bs.length, m.val j * n.val j) = N then
      ∏ j : Fin bs.length,
        Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) *
          Nat.choose (n.val j - 1) (bs[j.val].1.val - 1)
    else 0

@[simp] lemma szCoeffNat_nil (N : ℕ) : szCoeffNat [] N = if N = 0 then 1 else 0 := rfl

lemma szCoeffNat_zero_of_ne_nil {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ []) : szCoeffNat bs 0 = 0 := by
  rw [szCoeffNat, ite_eq_right hbs]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hd : 0 < bs.length := List.length_pos_iff.mpr hbs
  have := (mem_boundedChainFinset_iff.mp hm) ⟨0, hd⟩
  exact absurd (m.property.1 ⟨0, hd⟩) (by omega)

/-- Degree-$N$ coefficient functional $\psi_N(x) := [q^N] \zeta_q^{\mathrm{SZ}}(x)$. -/
noncomputable def szPsi (N : ℕ) (x : AdmissibleSZAlgebra) : ℚ :=
  PowerSeries.coeff N (szZetaLinear x)

lemma szPsi_def (N : ℕ) (x : AdmissibleSZAlgebra) :
    szPsi N x = PowerSeries.coeff N (szZetaLinear x) := rfl

@[simp, grind =] lemma szPsi_apply (N : ℕ) (x : AdmissibleSZAlgebra) :
    szPsi N x = PowerSeries.coeff N (szZetaLinear x) := rfl

/-- Reconstruction of $\zeta_q^{\mathrm{SZ}}(x)$ from its degree-$N$ coefficients $\psi_N(x)$. -/
theorem szZetaLinear_eq_mk_szPsi (x : AdmissibleSZAlgebra) :
    szZetaLinear x = PowerSeries.mk (fun N ↦ szPsi N x) := by ext N; simp

lemma szPsi_zero_one : szPsi 0 1 = 1 := by simp

private lemma coeff_prod_fin_eq_sum_pi :
    ∀ (d : ℕ) (g : Fin d → PowerSeries ℚ) (N : ℕ),
      PowerSeries.coeff N (∏ j : Fin d, g j) =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
          if (∑ j : Fin d, a j) = N then ∏ j : Fin d, PowerSeries.coeff (a j) (g j) else 0
  | 0, _, N => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    have huniq : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (N + 1)) = {Fin.elim0} := by
      ext a; rw [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [huniq, Finset.sum_singleton]
    rcases eq_or_ne N 0 with rfl | h0
    · simp
    · simp [h0, Ne.symm h0]
  | d + 1, g, N => by
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
    have hstep1 : ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 (∏ i : Fin d, g i.castSucc) *
            PowerSeries.coeff p.2 (g (Fin.last d)) =
        ∑ p ∈ Finset.antidiagonal N, ∑ a₀ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
          if (∑ i : Fin d, a₀ i) = p.1 then
            (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
              PowerSeries.coeff p.2 (g (Fin.last d)) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [coeff_prod_fin_eq_sum_pi d (fun i ↦ g i.castSucc) p.1, Finset.sum_mul]
      have hp1 : p.1 ≤ N := by rw [Finset.mem_antidiagonal] at hp; omega
      simp_rw [show ∀ a₀ : Fin d → ℕ,
        (if (∑ i : Fin d, a₀ i) = p.1 then
          ∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc) else 0) *
          PowerSeries.coeff p.2 (g (Fin.last d)) =
        if (∑ i : Fin d, a₀ i) = p.1 then
          (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
            PowerSeries.coeff p.2 (g (Fin.last d)) else 0 from fun _ ↦ by split_ifs <;> ring]
      refine Finset.sum_subset (fun a₀ ha₀ ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.range_mono (Nat.add_le_add_right hp1 1) (Fintype.mem_piFinset.mp ha₀ i)) ?_
      intro a₀ _ ha₀not; split_ifs with hsum
      · exact False.elim (ha₀not (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)))))
      · rfl
    rw [hstep1, Finset.sum_comm]
    have hsplit : ∑ a ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ Finset.range (N + 1)),
        (if (∑ j : Fin (d + 1), a j) = N then
          ∏ j : Fin (d + 1), PowerSeries.coeff (a j) (g j) else 0) =
        ∑ a₀ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
          ∑ last ∈ Finset.range (N + 1),
            if (∑ i : Fin d, a₀ i) + last = N then
              (∏ i : Fin d, PowerSeries.coeff (a₀ i) (g i.castSucc)) *
                PowerSeries.coeff last (g (Fin.last d)) else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij' (fun a _ ↦ (fun i ↦ a i.castSucc, a (Fin.last d)))
        (fun q _ ↦ Fin.snoc q.1 q.2) ?_ ?_
        (fun _ _ ↦ funext fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j)
        (fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp))
        (fun _ _ ↦ by rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc])
      · intro a ha; rw [Fintype.mem_piFinset] at ha; rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ ha i.castSucc, ha (Fin.last d)⟩
      · intro q hq; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rw [Fintype.mem_piFinset] at hq1 ⊢
        exact fun j ↦ Fin.lastCases (by simpa using hq2) (fun i ↦ by simpa using hq1 i) j
    rw [hsplit]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    by_cases hle : (∑ i : Fin d, a₀ i) ≤ N
    · rw [Finset.sum_eq_single (∑ i : Fin d, a₀ i, N - ∑ i : Fin d, a₀ i),
        Finset.sum_eq_single (N - ∑ i : Fin d, a₀ i)]
      · simp [show (∑ i : Fin d, a₀ i) + (N - ∑ i : Fin d, a₀ i) = N by omega]
      · intro b _ hbne; simp [show (∑ i : Fin d, a₀ i) + b ≠ N by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp
        simp [show (∑ i : Fin d, a₀ i) ≠ p.1 from fun heq ↦ hpne (by ext <;> omega)]
      · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro b _; simp [show (∑ i : Fin d, a₀ i) + b ≠ N by omega]
      · intro p hp; rw [Finset.mem_antidiagonal] at hp
        simp [show (∑ i : Fin d, a₀ i) ≠ p.1 by omega]

/-- **Finite partition-block coefficient formula** for $\psi_N$ on admissible block words. -/
theorem szPsi_admissibleWordAlg_eq_szCoeffNat (bs : List (ℕ+ × ℕ)) (N : ℕ) :
    szPsi N (admissibleWordAlg (szBlockEquiv bs)) = (szCoeffNat bs N : ℚ) := by
  rw [szPsi_def, szZetaLinear_admissibleWordAlg, szZetaWord_szBlockEquiv]
  by_cases hbs : bs = []
  · subst hbs; simp only [szSeriesBlocks_nil, PowerSeries.coeff_one, szCoeffNat_nil]
    split_ifs <;> simp
  · rw [coeff_szSeriesBlocks_eq_sum hbs, szCoeffNat, ite_eq_right hbs, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [szBlockTerm, coeff_prod_fin_eq_sum_pi, Nat.cast_sum]
    let d := bs.length
    have hlhs : (∑ a ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
        if (∑ j : Fin d, a j) = N then
          ∏ j : Fin d, PowerSeries.coeff (a j)
            ((Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) : PowerSeries ℚ) *
              qGeomFactor (m.val j) ^ (bs[j.val].1.val)) else 0) =
        ∑ a ∈ (Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))).filter
          (fun a ↦ (∑ j : Fin d, a j) = N ∧ ∀ j : Fin d, 1 ≤ a j ∧ m.val j ∣ a j),
          ∏ j : Fin d, ((Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) : ℚ) *
            PowerSeries.coeff (a j) (qGeomFactor (m.val j) ^ (bs[j.val].1.val))) := by
      rw [← Finset.sum_filter]; simp_rw [PowerSeries.coeff_natCast_mul]; symm
      refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩) ?_
      intro a ha hanot; rcases Finset.mem_filter.mp ha with ⟨ha1, hsum⟩
      have hnot : ¬ ∀ j : Fin d, 1 ≤ a j ∧ m.val j ∣ a j := fun hall ↦
        hanot (Finset.mem_filter.mpr ⟨ha1, hsum, hall⟩)
      push Not at hnot; rcases hnot with ⟨j, hjnot⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [coeff_qGeomFactor_pow (m.property.1 j) bs[j.val].1.pos (a j)]
      suffices hz : (∑ b ∈ Finset.Icc 1 (a j),
          if m.val j * b = a j then (Nat.choose (b - 1) (bs[j.val].1.val - 1) : ℚ) else 0) = 0 by
        rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hmb ↦ ?_
      exact absurd ⟨b, hmb.symm⟩
        (hjnot (hmb ▸ Nat.mul_pos (m.property.1 j) (Finset.mem_Icc.mp hb).1))
    have hrhs_cast : (∑ n ∈ boundedPosVecFinset bs.length N,
        (↑(if (∑ j : Fin bs.length, m.val j * n.val j) = N then
          ∏ j : Fin bs.length, Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) *
            Nat.choose (n.val j - 1) (bs[j.val].1.val - 1) else 0) : ℚ)) =
        ∑ n ∈ (boundedPosVecFinset d N).filter (fun n ↦ (∑ j : Fin d, m.val j * n.val j) = N),
          ∏ j : Fin d, (Nat.choose (m.val j - chainNext m j - 1) (bs[j.val].2) : ℚ) *
            (Nat.choose (n.val j - 1) (bs[j.val].1.val - 1) : ℚ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs
      · simp only [Nat.cast_prod, Nat.cast_mul]; rfl
      · simp
    rw [hlhs, hrhs_cast]; symm
    refine Finset.sum_bij' (fun n _ ↦ fun j ↦ m.val j * n.val j)
      (fun a ha ↦ ⟨fun j ↦ a j / m.val j, fun j ↦ by
        dsimp only; rcases (Finset.mem_filter.mp ha).2.2 j with ⟨haj1, q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _ (m.property.1 j)]
        cases q with | zero => simp [hq] at haj1 | succ k => exact Nat.le_add_left 1 k⟩)
      ?_ ?_ (fun _ _ ↦ Subtype.ext (funext fun j ↦ Nat.mul_div_cancel_left _ (m.property.1 j)))
      (fun _ ha ↦ funext fun j ↦ by
        rcases (Finset.mem_filter.mp ha).2.2 j with ⟨_, q, hq⟩
        dsimp only; rw [hq, Nat.mul_div_cancel_left _ (m.property.1 j)])
      (fun n _ ↦ Finset.prod_congr rfl fun j _ ↦ by
        rw [coeff_qGeomFactor_pow_mul (m.property.1 j) bs[j.val].1.pos (n.property j)])
    · intro n hn; rcases Finset.mem_filter.mp hn with ⟨_, hsum⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hsum ▸
        Finset.single_le_sum (f := fun i : Fin d ↦ m.val i * n.val i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))),
        hsum, fun j ↦ ⟨Nat.mul_pos (m.property.1 j) (n.property j), dvd_mul_right _ _⟩⟩
    · intro a ha; rcases Finset.mem_filter.mp ha with ⟨_, hsum, hall⟩
      rw [Finset.mem_filter, mem_boundedPosVecFinset_iff]
      refine ⟨fun j ↦ ?_, (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum⟩ <;> dsimp only <;>
        rcases hall j with ⟨_, q, hq⟩ <;> rw [hq, Nat.mul_div_cancel_left _ (m.property.1 j)]
      have := Nat.le_mul_of_pos_left q (m.property.1 j)
      have : a j ≤ N := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega

/-- Nonnegativity of $\psi_N(W)$ on every admissible basis word $W \in \mathcal{U}^{*,\circ}$. -/
theorem szPsi_admissibleWordAlg_nonneg (w : {w : SZWord // IsAdmissibleSZWord w}) (N : ℕ) :
    0 ≤ szPsi N (admissibleWordAlg w) := by
  rw [← szBlockEquiv.apply_symm_apply w, szPsi_admissibleWordAlg_eq_szCoeffNat]
  exact Nat.cast_nonneg _

lemma szPsi_zero_admissibleWordAlg (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szPsi 0 (admissibleWordAlg w) = if w.val = 1 then 1 else 0 := by
  have hw : w = szBlockEquiv (szBlockEquiv.symm w) := (szBlockEquiv.apply_symm_apply w).symm
  rw [hw, szPsi_admissibleWordAlg_eq_szCoeffNat]
  rcases hbs : szBlockEquiv.symm w with _ | ⟨kz, rest⟩
  · simp
  · have hne_nil : kz :: rest ≠ [] := List.cons_ne_nil _ _
    have hne : (szBlockEquiv (kz :: rest)).val ≠ 1 := fun h1 ↦
      hne_nil (szBlockEquiv.injective (Subtype.ext h1))
    rw [szCoeffNat_zero_of_ne_nil hne_nil, Nat.cast_zero, ite_eq_right hne]

private lemma chain_eq_sum_diff {d : ℕ} (m : StrictDecChain d) (j : Fin d) :
    m.val j = ∑ r : Fin d, if j ≤ r then m.val r - chainNext m r else 0 := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; obtain rfl : j = 0 := Fin.ext (by omega)
      simp [show chainNext m 0 = 0 by simp [chainNext]]
    · let m' : StrictDecChain d :=
        ⟨fun i ↦ m.val i.castSucc - m.val (Fin.last d),
          fun i ↦ Nat.sub_pos_of_lt (m.property.2 (Fin.castSucc_lt_last i)),
          fun _ i₂ hi ↦ by
            have := m.property.2 (Fin.castSucc_lt_castSucc_iff.mpr hi)
            have := m.property.2 (Fin.castSucc_lt_last i₂); dsimp only; omega⟩
      have hlast : chainNext m (Fin.last d) = 0 := by simp [chainNext]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun x _ ↦ ite_eq_right_iff.mpr fun hle ↦
          absurd (lt_of_le_of_lt hle (Fin.castSucc_lt_last x)) (lt_irrefl _)),
          zero_add, ite_eq_left (le_refl _), hlast, Nat.sub_zero]
      · have hdiff : ∀ r : Fin d,
            m'.val r - chainNext m' r = m.val r.castSucc - chainNext m r.castSucc := fun r ↦ by
          have hr' : r.castSucc.val + 1 < d + 1 := by rw [Fin.val_castSucc]; omega
          by_cases hr : r.val + 1 < d
          · have hc1 : chainNext m' r = m.val ⟨r.val + 1, by omega⟩ - m.val (Fin.last d) := by
              simp [chainNext, hr, m']
            have hc2 : chainNext m r.castSucc = m.val ⟨r.val + 1, by omega⟩ := by
              rw [chainNext, dite_eq_left hr']; rfl
            rw [hc1, hc2]; dsimp only [m']
            have := m.property.2
              (show (⟨r.val + 1, by omega⟩ : Fin (d + 1)) < Fin.last d from hr)
            omega
          · have hc2 : chainNext m r.castSucc = m.val (Fin.last d) := by
              rw [chainNext, dite_eq_left hr']
              refine congrArg m.val (Fin.ext ?_); change r.castSucc.val + 1 = d
              rw [Fin.val_castSucc]; omega
            rw [show chainNext m' r = 0 by simp [chainNext, hr], hc2, Nat.sub_zero]
        have hsum_cast : (∑ x : Fin d, if i.castSucc ≤ x.castSucc then
            m.val x.castSucc - chainNext m x.castSucc else 0) =
            ∑ r : Fin d, if i ≤ r then m'.val r - chainNext m' r else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by simp [hdiff r]
        rw [Fin.sum_univ_castSucc, ite_eq_left (le_of_lt (Fin.castSucc_lt_last i)),
          hlast, Nat.sub_zero, hsum_cast, ← ih m' i]
        exact (Nat.sub_add_cancel (le_of_lt (m.property.2 (Fin.castSucc_lt_last i)))).symm

private lemma chainOfDiffVec_strictAnti {d : ℕ} (v : {v : Fin d → ℕ // ∀ j, 1 ≤ v j}) :
    StrictAnti (fun j : Fin d ↦ ∑ r : Fin d, if j ≤ r then v.val r else 0) := fun i j hij ↦ by
  dsimp only
  have hsub : (∑ r : Fin d, if j ≤ r then v.val r else 0) + v.val i ≤
      ∑ r : Fin d, if i ≤ r then v.val r else 0 :=
    calc (∑ r : Fin d, if j ≤ r then v.val r else 0) + v.val i
        = ∑ r : Fin d, ((if j ≤ r then v.val r else 0) + (if r = i then v.val r else 0)) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ r : Fin d, if i ≤ r then v.val r else 0 := Finset.sum_le_sum fun r _ ↦ by
          by_cases hjr : j ≤ r
          · simp [hjr, show r ≠ i from fun h ↦ not_le_of_gt hij (h ▸ hjr),
              le_trans (le_of_lt hij) hjr]
          · by_cases hri : r = i
            · subst hri; simp [hjr]
            · by_cases hir : i ≤ r <;> simp [hjr, hri, hir]
  have := v.property i; omega

private lemma sum_ite_ge_pos {d : ℕ} (v : {v : Fin d → ℕ // ∀ j, 1 ≤ v j}) (i : Fin d) :
    0 < ∑ r : Fin d, if i ≤ r then v.val r else 0 :=
  lt_of_lt_of_le (v.property i) (by
    simpa using Finset.single_le_sum (f := fun r : Fin d ↦ if i ≤ r then v.val r else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma chainNext_of_diffVec {d : ℕ} (v : {v : Fin d → ℕ // ∀ j, 1 ≤ v j}) (j : Fin d) :
    let m : StrictDecChain d :=
      ⟨fun i ↦ ∑ r : Fin d, if i ≤ r then v.val r else 0,
        sum_ite_ge_pos v, chainOfDiffVec_strictAnti v⟩
    m.val j - chainNext m j = v.val j := by
  intro m; dsimp only [m, chainNext]; split_ifs with h
  · have hterm : ∀ r : Fin d, (if j ≤ r then v.val r else 0) =
        (if r = j then v.val r else 0) +
          if (⟨j.val + 1, h⟩ : Fin d) ≤ r then v.val r else 0 := fun r ↦ by
      have h1 : j ≤ r ↔ r = j ∨ (⟨j.val + 1, h⟩ : Fin d) ≤ r := by
        rw [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.le_iff_val_le_val]; dsimp only; omega
      have h2 : ¬ (r = j ∧ (⟨j.val + 1, h⟩ : Fin d) ≤ r) := by
        rw [Fin.ext_iff, Fin.le_iff_val_le_val]; dsimp only; omega
      by_cases hrj : r = j
      · subst hrj; simp [show ¬ (⟨r.val + 1, h⟩ : Fin d) ≤ r from fun hle ↦ h2 ⟨rfl, hle⟩]
      · have hiff : j ≤ r ↔ (⟨j.val + 1, h⟩ : Fin d) ≤ r := by tauto
        by_cases hle : (⟨j.val + 1, h⟩ : Fin d) ≤ r <;> simp [hrj, hle, hiff]
    simp_rw [hterm]; rw [Finset.sum_add_distrib]; simp
  · rw [Nat.sub_zero]; simp_rw [show ∀ r : Fin d, j ≤ r ↔ r = j from fun r ↦ by
      rw [Fin.le_iff_val_le_val, Fin.ext_iff]; have := r.isLt; omega]; simp

private lemma sum_chain_mul_eq_upperTri {d : ℕ} (v n : Fin d → ℕ) :
    (∑ j : Fin d, (∑ r : Fin d, if j ≤ r then v r else 0) * n j) =
      ∑ j : Fin d, ∑ r : Fin d, if j ≤ r then n j * v r else 0 :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma szCoeffNat_eq_diffSum {bs : List (ℕ+ × ℕ)} (hbs : bs ≠ []) (N : ℕ) :
    szCoeffNat bs N =
      ∑ v ∈ boundedPosVecFinset bs.length N, ∑ n ∈ boundedPosVecFinset bs.length N,
        if (∑ j : Fin bs.length, ∑ r : Fin bs.length,
            if j ≤ r then n.val j * v.val r else 0) = N then
          ∏ j : Fin bs.length, Nat.choose (v.val j - 1) (bs[j.val].2) *
            Nat.choose (n.val j - 1) (bs[j.val].1.val - 1) else 0 := by
  let d := bs.length
  rw [szCoeffNat, ite_eq_right hbs, ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun p _ ↦
      (⟨fun j ↦ p.1.val j - chainNext p.1 j, fun j ↦ Nat.sub_pos_of_lt (chainNext_lt p.1 j)⟩,
        p.2))
    (fun q _ ↦ (⟨fun j ↦ ∑ r : Fin d, if j ≤ r then q.1.val r else 0,
      sum_ite_ge_pos q.1, chainOfDiffVec_strictAnti q.1⟩, q.2))
    ?_ ?_ (fun p _ ↦ Prod.ext (Subtype.ext (funext fun j ↦ (chain_eq_sum_diff p.1 j).symm)) rfl)
    (fun q _ ↦ Prod.ext (Subtype.ext (funext fun j ↦ chainNext_of_diffVec q.1 j)) rfl)
    (fun _ _ ↦ rfl)
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨hm, hn⟩
    rw [Finset.mem_filter, Finset.mem_product, mem_boundedPosVecFinset_iff]
    refine ⟨⟨fun j ↦ le_trans (Nat.sub_le _ _) ((mem_boundedChainFinset_iff.mp hm) j), hn⟩, ?_⟩
    rw [← sum_chain_mul_eq_upperTri]; simpa [← chain_eq_sum_diff p.1] using hsum
  · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨_, hn⟩
    rw [Finset.mem_filter, Finset.mem_product, mem_boundedChainFinset_iff]
    have hsum' : (∑ j : Fin d, (∑ r : Fin d, if j ≤ r then q.1.val r else 0) * q.2.val j) = N := by
      rwa [sum_chain_mul_eq_upperTri]
    exact ⟨⟨fun j ↦ le_trans (Nat.le_mul_of_pos_right _ (q.2.property j))
      (hsum' ▸ Finset.single_le_sum
        (f := fun i : Fin d ↦ (∑ r : Fin d, if i ≤ r then q.1.val r else 0) * q.2.val i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)), hn⟩, hsum'⟩

/-- Combinatorial duality invariance: `szCoeffNat (szDualBlocks bs) N = szCoeffNat bs N`. -/
theorem szCoeffNat_szDualBlocks (bs : List (ℕ+ × ℕ)) (N : ℕ) :
    szCoeffNat (szDualBlocks bs) N = szCoeffNat bs N := by
  by_cases hbs : bs = []
  · subst hbs; rfl
  · have hlen : (szDualBlocks bs).length = bs.length := by simp [szDualBlocks_def]
    have hbs' : szDualBlocks bs ≠ [] := fun h0 ↦ by
      have hp := List.length_pos_iff.mpr hbs; rw [← hlen, h0] at hp; simp at hp
    rw [szCoeffNat_eq_diffSum hbs', szCoeffNat_eq_diffSum hbs]
    let d := bs.length
    let castFin : Fin (szDualBlocks bs).length ≃ Fin d := (Fin.castOrderIso hlen).toEquiv
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun p _ ↦ (⟨fun j ↦ p.2.val (castFin.symm j.rev), fun _ ↦ p.2.property _⟩,
        ⟨fun j ↦ p.1.val (castFin.symm j.rev), fun _ ↦ p.1.property _⟩))
      (fun q _ ↦ (⟨fun i ↦ q.2.val (castFin i).rev, fun _ ↦ q.2.property _⟩,
        ⟨fun i ↦ q.1.val (castFin i).rev, fun _ ↦ q.1.property _⟩))
      (fun p hp ↦ Finset.mem_product.mpr ⟨mem_boundedPosVecFinset_iff.mpr fun _ ↦
        (mem_boundedPosVecFinset_iff.mp (Finset.mem_product.mp hp).2) _,
        mem_boundedPosVecFinset_iff.mpr fun _ ↦
          (mem_boundedPosVecFinset_iff.mp (Finset.mem_product.mp hp).1) _⟩)
      (fun q hq ↦ Finset.mem_product.mpr ⟨mem_boundedPosVecFinset_iff.mpr fun _ ↦
        (mem_boundedPosVecFinset_iff.mp (Finset.mem_product.mp hq).2) _,
        mem_boundedPosVecFinset_iff.mpr fun _ ↦
          (mem_boundedPosVecFinset_iff.mp (Finset.mem_product.mp hq).1) _⟩)
      (fun _ _ ↦ by ext1 <;> (ext i; dsimp only; simp [castFin]))
      (fun _ _ ↦ by ext1 <;> (ext j; dsimp only; simp [castFin])) ?_
    intro p _; dsimp only
    have hbilin : (∑ i : Fin (szDualBlocks bs).length, ∑ r : Fin (szDualBlocks bs).length,
        if i ≤ r then p.2.val i * p.1.val r else 0) =
        ∑ a : Fin d, ∑ b : Fin d,
          if a ≤ b then p.1.val (castFin.symm a.rev) * p.2.val (castFin.symm b.rev) else 0 := by
      calc (∑ i : Fin (szDualBlocks bs).length, ∑ r : Fin (szDualBlocks bs).length,
            if i ≤ r then p.2.val i * p.1.val r else 0)
          = ∑ u : Fin d, ∑ w : Fin d,
              if u ≤ w then p.2.val (castFin.symm u) * p.1.val (castFin.symm w) else 0 :=
            Fintype.sum_equiv castFin _ _ fun i ↦ Fintype.sum_equiv castFin _ _ fun r ↦ by
              simp [show i ≤ r ↔ castFin i ≤ castFin r from Iff.rfl]
        _ = ∑ b : Fin d, ∑ a : Fin d,
              if b.rev ≤ a.rev then p.2.val (castFin.symm b.rev) * p.1.val (castFin.symm a.rev)
              else 0 :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦
              Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ by simp
        _ = ∑ a : Fin d, ∑ b : Fin d,
              if a ≤ b then p.1.val (castFin.symm a.rev) * p.2.val (castFin.symm b.rev) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              simp [Fin.rev_le_rev, mul_comm]
    rw [hbilin]; split_ifs with hsum
    · have hprod1 :
          (∏ j : Fin (szDualBlocks bs).length,
            Nat.choose (p.1.val j - 1) ((szDualBlocks bs)[j.val].2) *
              Nat.choose (p.2.val j - 1) ((szDualBlocks bs)[j.val].1.val - 1)) =
          ∏ u : Fin d,
            Nat.choose (p.1.val (castFin.symm u) - 1) ((szDualBlocks bs)[u.val].2) *
              Nat.choose (p.2.val (castFin.symm u) - 1) ((szDualBlocks bs)[u.val].1.val - 1) :=
        Fintype.prod_equiv castFin _ _ fun _ ↦ by simp [castFin]
      rw [hprod1]
      refine Fintype.prod_equiv Fin.revPerm _ _ fun u ↦ ?_
      have hget : (szDualBlocks bs)[u.val]'(by omega) =
          (⟨bs[u.rev.val].2 + 1, Nat.succ_pos _⟩, bs[u.rev.val].1.val - 1) := by
        simp only [szDualBlocks_def, List.getElem_map, List.getElem_reverse]
        simp [show bs.length - 1 - u.val = u.rev.val by
          change d - 1 - u.val = d - (u.val + 1); omega]
      simp only [Fin.revPerm_apply, hget, Fin.rev_rev]
      change Nat.choose (p.1.val (castFin.symm u) - 1) (bs[u.rev.val].1.val - 1) *
        Nat.choose (p.2.val (castFin.symm u) - 1) (bs[u.rev.val].2 + 1 - 1) = _
      rw [Nat.add_sub_cancel]; exact mul_comm _ _
    · rfl

/-- **Zhao's duality theorem**: $\zeta_q^{\mathrm{SZ}}(\tau(x)) = \zeta_q^{\mathrm{SZ}}(x)$. -/
theorem szZetaLinear_szDualAlg (x : AdmissibleSZAlgebra) :
    szZetaLinear (szDualAlg x) = szZetaLinear x := by
  have heq : szZetaLinear.comp szDualAlg.toLinearMap = szZetaLinear :=
    eq_on_admissibleSZAlgebra fun bs ↦ by
      ext N; change szPsi N (szDualAlg (admissibleWordAlg (szBlockEquiv bs))) =
        szPsi N (admissibleWordAlg (szBlockEquiv bs))
      rw [szDualAlg_admissibleWordAlg, szDualWord_szBlockEquiv,
        szPsi_admissibleWordAlg_eq_szCoeffNat, szPsi_admissibleWordAlg_eq_szCoeffNat,
        szCoeffNat_szDualBlocks]
  exact LinearMap.congr_fun heq x

/-- Degree-$N$ coefficient form of Zhao's duality theorem: $\psi_N(\tau(x)) = \psi_N(x)$. -/
theorem szPsi_szDualAlg (N : ℕ) (x : AdmissibleSZAlgebra) :
    szPsi N (szDualAlg x) = szPsi N x := by rw [szPsi_def, szPsi_def, szZetaLinear_szDualAlg]

end CoefficientsAndDuality

end SchlesingerZudilin
