module

public import PaperLib.Analysis.WalshSeries.Martingale

/-!
# Dyadic Good-$\lambda$ Distribution Inequalities on `CantorGroup`

Stopping-time good-$\lambda$ distribution bounds for the truncated dyadic martingale maximal
function $F^{(N)*}$ and truncated quadratic variation $S_N(F)$ on
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$.

## Main declarations

* `MeasureTheory.DyadicMartingale.cantorMeasure_real_maximalFunN_goodLambda`
* `MeasureTheory.DyadicMartingale.cantorMeasure_real_quadVarN_goodLambda`
* `MeasureTheory.DyadicMartingale.cantorMeasure_real_quadVarN_two_mul_goodLambda`

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

namespace DyadicMartingale

private def dyadicRep (n : ℕ) (p : Fin n → ZMod 2) : CantorGroup :=
  fun j ↦ if hj : j < n then p ⟨j, hj⟩ else 0

private lemma mem_dyadicCylinder_dyadicRep (n : ℕ) (x : CantorGroup) :
    x ∈ dyadicCylinder n (dyadicRep n fun i ↦ x i) :=
  mem_dyadicCylinder.mpr fun j hj ↦ by simp [dyadicRep, hj]

private lemma pairwiseDisjoint_dyadicCylinder_dyadicRep (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n → ZMod 2))
      (fun p ↦ dyadicCylinder n (dyadicRep n p)) := fun p₁ _ p₂ _ hp ↦
  (dyadicCylinder_eq_or_disjoint n (dyadicRep n p₁) (dyadicRep n p₂)).resolve_left fun heq ↦ hp <|
    funext fun i ↦ by simpa [dyadicRep, i.isLt] using dyadicCylinder_eq_iff.mp heq i i.isLt

private lemma eq_biUnion_dyadicRep_of_measurableSet {n : ℕ} {s : Set CantorGroup}
    (hs : MeasurableSet[dyadicMeasurableSpace n] s) :
    s = ⋃ (p : Fin n → ZMod 2) (_ : dyadicRep n p ∈ s), dyadicCylinder n (dyadicRep n p) := by
  have hsub := measurableSet_dyadicMeasurableSpace_iff.mp hs; ext x; simp only [Set.mem_iUnion]
  refine ⟨fun hx ↦ ⟨fun i ↦ x i, hsub x hx ?_, mem_dyadicCylinder_dyadicRep n x⟩,
    fun ⟨p, hp, hxp⟩ ↦ hsub (dyadicRep n p) hp hxp⟩
  rw [dyadicCylinder_eq_of_mem (mem_dyadicCylinder_dyadicRep n x)]
  exact self_mem_dyadicCylinder n _

private lemma integrable_sq_of_measurable_dyadic {n : ℕ} {f : CantorGroup → ℝ}
    (hf : Measurable[dyadicMeasurableSpace n] f) :
    Integrable (fun x ↦ (f x) ^ 2) cantorMeasure :=
  integrable_of_measurable_dyadicMeasurableSpace (hf.pow_const 2)

private lemma integral_mul_diff_succ_of_measurable {k : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace k] g) (F : DyadicMartingale) :
    ∫ x, g x * F.diff (k + 1) x ∂cantorMeasure = 0 := by
  have hshift := integral_add_right_cantorMeasure (cantorBitVec k) (fun x ↦ g x * F.diff (k + 1) x)
  have hcongr : (fun x ↦ g (x + cantorBitVec k) * F.diff (k + 1) (x + cantorBitVec k)) =
      fun x ↦ -(g x * F.diff (k + 1) x) := funext fun x ↦ by
    rw [measurable_dyadicMeasurableSpace_iff.mp hg x (x + cantorBitVec k)
      (by rw [mem_dyadicCylinder]; intro j hj; simp [cantorBitVec_apply_of_ne hj.ne]),
      F.diff_succ_add_cantorBitVec k x, mul_neg]
  rw [hcongr, integral_neg] at hshift; linarith

private lemma abs_diff_zero_le_quadVarN (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    |F 0 x| ≤ F.quadVarN N x := by
  rw [← F.diff_zero x, ← Real.sqrt_sq (abs_nonneg (F.diff 0 x)), quadVarN_def, sq_abs]
  exact Real.sqrt_le_sqrt <| Finset.single_le_sum (f := fun n ↦ (F.diff n x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ N))

private lemma quadVarN_mono (F : DyadicMartingale) (x : CantorGroup) :
    Monotone (fun N ↦ F.quadVarN N x) := fun m n hmn ↦ by
  dsimp only
  rw [quadVarN_def, quadVarN_def]
  exact Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hmn)) (fun _ _ _ ↦ sq_nonneg _)

private lemma quadVarN_succ_const_on_dyadicCylinder {n : ℕ} (F : DyadicMartingale)
    {x y : CantorGroup} (hy : y ∈ dyadicCylinder n x) :
    F.quadVarN (n + 1) y = F.quadVarN (n + 1) x :=
  measurable_dyadicMeasurableSpace_iff.mp (F.measurable_dyadicMeasurableSpace_quadVarN_succ n)
    x y hy

private lemma abs_diff_le_quadVarN {n N : ℕ} (hn : n ≤ N) (F : DyadicMartingale)
    (x : CantorGroup) : |F.diff n x| ≤ F.quadVarN N x := by
  rw [← Real.sqrt_sq (abs_nonneg (F.diff n x)), sq_abs, quadVarN_def]
  exact Real.sqrt_le_sqrt <| Finset.single_le_sum (f := fun k ↦ (F.diff k x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

private lemma measurableSet_gt_maximalFunN {N : ℕ} (F : DyadicMartingale) (c : ℝ) :
    MeasurableSet {x | c < F.maximalFunN N x} :=
  measurableSet_lt measurable_const (F.measurable_maximalFunN N)

private lemma measurableSet_gt_quadVarN {N : ℕ} (F : DyadicMartingale) (c : ℝ) :
    MeasurableSet {x | c < F.quadVarN N x} :=
  measurableSet_lt measurable_const (F.measurable_quadVarN N)

private lemma isDyadicStoppingTime_find_le (N : ℕ) (P : ℕ → CantorGroup → Prop)
    [∀ x, Decidable (∃ n ≤ N, P n x)] [∀ n x, Decidable (P n x)]
    (hP : ∀ n x y, y ∈ dyadicCylinder n x → (P n y ↔ P n x)) :
    IsDyadicStoppingTime (fun x ↦
      if h : ∃ n ≤ N, P n x then (Nat.find h : ℕ∞) else ⊤) :=
  (isDyadicStoppingTime_def _).mpr fun n ↦ by
  refine measurableSet_dyadicMeasurableSpace_iff.mpr fun x hx y hy ↦ ?_
  by_cases hex : ∃ m ≤ N, P m x
  · have hfind_eq : Nat.find hex = n := ENat.natCast_inj.mp (by simpa [hex] using hx)
    obtain ⟨hnN, hPn⟩ := hfind_eq ▸ Nat.find_spec hex
    have hexy : ∃ m ≤ N, P m y := ⟨n, hnN, (hP n x y hy).mpr hPn⟩
    have hle_n : Nat.find hexy ≤ n := Nat.find_min' hexy ⟨hnN, (hP n x y hy).mpr hPn⟩
    have hge_n : n ≤ Nat.find hexy := by
      by_contra! hlt
      have hspec := Nat.find_spec hexy
      exact Nat.find_min hex (hfind_eq.symm ▸ hlt)
        ⟨hspec.1, (hP (Nat.find hexy) x y (dyadicCylinder_anti x hlt.le hy)).mp hspec.2⟩
    simp [hexy, le_antisymm hle_n hge_n]
  · simp [hex] at hx

private lemma isDyadicStoppingTime_min {τ σ : CantorGroup → ℕ∞}
    (hτ : IsDyadicStoppingTime τ) (hσ : IsDyadicStoppingTime σ) :
    IsDyadicStoppingTime (fun x ↦ min (τ x) (σ x)) := (isDyadicStoppingTime_def _).mpr fun n ↦ by
  rw [show {x | min (τ x) (σ x) = (n : ℕ∞)} =
      ({x | τ x = n} ∩ {x | (n : ℕ∞) ≤ σ x}) ∪
      ({x | σ x = n} ∩ {x | (n : ℕ∞) ≤ τ x}) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    rcases le_total (τ x) (σ x) with h | h
    · rw [min_eq_left h]
      exact ⟨fun hτn ↦ Or.inl ⟨hτn, hτn ▸ h⟩,
        fun hx ↦ hx.elim And.left fun ⟨hσn, hτge⟩ ↦ le_antisymm (hσn ▸ h) hτge⟩
    · rw [min_eq_right h]
      exact ⟨fun hσn ↦ Or.inr ⟨hσn, hσn ▸ h⟩,
        fun hx ↦ hx.elim (fun ⟨hτn, hσge⟩ ↦ le_antisymm (hτn ▸ h) hσge) And.left⟩]
  have hge_le : ∀ {κ : CantorGroup → ℕ∞}, IsDyadicStoppingTime κ →
      MeasurableSet[dyadicMeasurableSpace n] {x | (n : ℕ∞) ≤ κ x} := fun {κ} hκ ↦ by
    cases n with
    | zero =>
      rw [show {x | ((0 : ℕ) : ℕ∞) ≤ κ x} = Set.univ by ext x; simp]
      exact MeasurableSet.univ
    | succ m =>
      simpa [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top m)] using
        dyadicMeasurableSpace_mono (Nat.le_succ m) _ (measurableSet_gt_of_isDyadicStoppingTime hκ m)
  exact (((isDyadicStoppingTime_def τ).mp hτ n).inter (hge_le hσ)).union
    (((isDyadicStoppingTime_def σ).mp hσ n).inter (hge_le hτ))

/-- Dyadic good-$\lambda$ bound 1: $\mu(\{F^{(N)*} > \gamma \lambda,\, S_N(F) \le \delta \lambda\})
\le (\frac{\delta}{\gamma - 1 - \delta})^2 \mu(\{F^{(N)*} > \lambda\})$. -/
theorem cantorMeasure_real_maximalFunN_goodLambda (N : ℕ) (F : DyadicMartingale)
    {γ δ lam : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ : δ < min 1 ((γ - 1) / 2))
    (hlam : 0 < lam) :
    cantorMeasure.real {x | γ * lam < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * lam} ≤
      (δ / (γ - 1 - δ)) ^ 2 * cantorMeasure.real {x | lam < F.maximalFunN N x} := by
  classical
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hc_pos : 0 < γ - 1 - δ := by
    have := lt_of_lt_of_le hδ (min_le_right _ _); linarith
  by_cases hF0 : δ * lam < |F 0 0|
  · have hempty : {x | γ * lam < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * lam} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      have h0x : F 0 x = F 0 0 := F.const_on_dyadicCylinder 0 (by simp)
      exact hF0.trans_le (h0x ▸ abs_diff_zero_le_quadVarN N F x)
    rw [hempty, measureReal_empty]
    exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  · have hF0_le : ∀ x, |F 0 x| ≤ δ * lam := fun x ↦ by
      rw [F.const_on_dyadicCylinder 0 (by simp)]; exact not_lt.mp hF0
    let τ : CantorGroup → ℕ∞ := fun x ↦
      if h : ∃ n ≤ N, lam < |F n x| then (Nat.find h : ℕ∞) else ⊤
    have hτ : IsDyadicStoppingTime τ := isDyadicStoppingTime_find_le N (fun n x ↦ lam < |F n x|)
      fun n x y hy ↦ by rw [F.const_on_dyadicCylinder n hy]
    let σ : CantorGroup → ℕ∞ := fun x ↦
      if h : ∃ n ≤ N, n < N ∧ δ * lam < F.quadVarN (n + 1) x then (Nat.find h : ℕ∞) else ⊤
    have hσ : IsDyadicStoppingTime σ := isDyadicStoppingTime_find_le N
      (fun n x ↦ n < N ∧ δ * lam < F.quadVarN (n + 1) x)
      fun n x y hy ↦ by rw [F.quadVarN_succ_const_on_dyadicCylinder hy]
    have hmin_is := isDyadicStoppingTime_min hτ hσ
    let M : DyadicMartingale := F.stoppedAt σ hσ - F.stoppedAt (fun x ↦ min (τ x) (σ x)) hmin_is
    have hE_sub : {x | γ * lam < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * lam} ⊆
        {x | (γ - 1 - δ) * lam < M.maximalFunN N x} := fun x ⟨hmax, hquad⟩ ↦ by
      have hnotσ : ¬ ∃ n ≤ N, n < N ∧ δ * lam < F.quadVarN (n + 1) x := by
        rintro ⟨n, _, hnN, hgt⟩
        exact (not_le.mpr hgt) ((F.quadVarN_mono x (Nat.succ_le_of_lt hnN)).trans hquad)
      have hσ_top : σ x = ⊤ := by simp [σ, hnotσ]
      obtain ⟨k₀, hk₀, hk₀_gt⟩ :=
        (Finset.lt_sup'_iff nonempty_range_add_one).mp (by simpa [maximalFunN_def] using hmax)
      have hk₀N : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
      have hex_τ : ∃ n ≤ N, lam < |F n x| :=
        ⟨k₀, hk₀N, lt_of_le_of_lt (le_mul_of_one_le_left hlam.le hγ.le) hk₀_gt⟩
      let kτ : ℕ := Nat.find hex_τ
      have hkτ_le : kτ ≤ N := (Nat.find_spec hex_τ).1
      have hkτ_pos : 0 < kτ := by
        by_contra! hz
        have hkτ0 : Nat.find hex_τ = 0 := by omega
        have := (Nat.find_spec hex_τ).2; rw [hkτ0] at this
        exact (not_le.mpr this) ((hF0_le x).trans (mul_le_of_le_one_left hlam.le hδ1.le))
      have hprev : |F (kτ - 1) x| ≤ lam := by
        by_contra! hgt
        exact Nat.find_min hex_τ (by omega : kτ - 1 < kτ) ⟨by omega, hgt⟩
      have hFτ_le : |F kτ x| ≤ (1 + δ) * lam := by
        have hstep : F kτ x = F (kτ - 1) x + F.diff kτ x := by
          cases hk : kτ with | zero => omega | succ m => simp [diff_succ]
        rw [hstep]
        calc |F (kτ - 1) x + F.diff kτ x| ≤ |F (kτ - 1) x| + |F.diff kτ x| := abs_add_le _ _
          _ ≤ lam + δ * lam := add_le_add hprev ((abs_diff_le_quadVarN hkτ_le F x).trans hquad)
          _ = (1 + δ) * lam := by ring
      have hMk₀ : (γ - 1 - δ) * lam < |M k₀ x| := by
        have hτx : τ x = kτ := by simp [τ, hex_τ, kτ]
        have hM_val : M k₀ x = F k₀ x - F (min k₀ kτ) x := by
          simp only [M, sub_apply, stoppedAt_apply, hσ_top, min_top_right, ENat.toNat_natCast, hτx]
          rcases le_total k₀ kτ with h | h
          · rw [min_eq_left (ENat.natCast_le_natCast.mpr h), ENat.toNat_natCast, min_eq_left h]
          · rw [min_eq_right (ENat.natCast_le_natCast.mpr h), ENat.toNat_natCast, min_eq_right h]
        have hmin_le : |F (min k₀ kτ) x| ≤ (1 + δ) * lam := by
          rcases le_total k₀ kτ with h | h
          · rw [min_eq_left h]
            rcases h.eq_or_lt with rfl | hlt
            · exact hFτ_le
            · have hle_lam : |F k₀ x| ≤ lam :=
                not_lt.mp fun hgt ↦ Nat.find_min hex_τ hlt ⟨hk₀N, hgt⟩
              exact hle_lam.trans (le_mul_of_one_le_left hlam.le (by linarith))
          · rw [min_eq_right h]; exact hFτ_le
        calc (γ - 1 - δ) * lam = γ * lam - (1 + δ) * lam := by ring
          _ < |F k₀ x| - |F (min k₀ kτ) x| := by linarith
          _ ≤ |F k₀ x - F (min k₀ kτ) x| := abs_sub_abs_le_abs_sub _ _
          _ = |M k₀ x| := by rw [hM_val]
      exact hMk₀.trans_le (M.abs_le_maximalFunN hk₀N x)
    have hweak := M.mul_cantorMeasure_lt_maximalFunN_le_integral_sq N (mul_pos hc_pos hlam)
    have hM_diff_zero : ∀ x, M.diff 0 x = 0 := fun x ↦ by simp [M, diff_zero, stoppedAt_apply]
    have hM_diff_succ : ∀ n x, (M.diff (n + 1) x) ^ 2 =
        if (τ x ≤ (n : ℕ∞) ∧ (n : ℕ∞) < σ x) then (F.diff (n + 1) x) ^ 2 else 0 := fun n x ↦ by
      have hdiff_sub : M.diff (n + 1) x =
          (F.stoppedAt σ hσ).diff (n + 1) x -
            (F.stoppedAt (fun x ↦ min (τ x) (σ x)) hmin_is).diff (n + 1) x := by
        simp only [M, diff_succ, sub_apply]; ring
      rw [hdiff_sub, diff_stoppedAt σ hσ F n x,
        diff_stoppedAt (fun x ↦ min (τ x) (σ x)) hmin_is F n x]
      by_cases hσn : (n : ℕ∞) < σ x
      · by_cases hτn : (n : ℕ∞) < τ x
        · simp [hσn, hτn, not_le.mpr hτn]
        · simp [hσn, hτn, not_lt.mp hτn]
      · simp [hσn, not_lt.mpr ((min_le_right (τ x) (σ x)).trans (not_lt.mp hσn))]
    have hM_sq_pt : ∀ x, ∑ n ∈ Finset.range (N + 1), (M.diff n x) ^ 2 ≤
        if lam < F.maximalFunN N x then (δ * lam) ^ 2 else 0 := fun x ↦ by
      by_cases hx_max : lam < F.maximalFunN N x
      · rw [ite_eq_left hx_max]
        by_cases hσ_all : ∃ n ≤ N, n < N ∧ δ * lam < F.quadVarN (n + 1) x
        · let mσ : ℕ := Nat.find hσ_all
          have hσ_eq : σ x = mσ := by simp [σ, hσ_all, mσ]
          have hS_mσ : F.quadVarN mσ x ≤ δ * lam := by
            cases hm0 : mσ with
            | zero =>
              have := hF0_le x
              rw [← F.diff_zero x] at this
              simpa [quadVarN_def, Real.sqrt_sq_eq_abs] using this
            | succ k =>
              by_contra! hgt
              exact Nat.find_min hσ_all (by omega : k < mσ)
                ⟨by have := (Nat.find_spec hσ_all).1; omega,
                 by have := (Nat.find_spec hσ_all).2.1; omega, hgt⟩
          calc ∑ n ∈ Finset.range (N + 1), (M.diff n x) ^ 2
              = (M.diff 0 x) ^ 2 + ∑ n ∈ Finset.range N, (M.diff (n + 1) x) ^ 2 := by
                  rw [Finset.sum_range_succ', add_comm]
            _ ≤ 0 + ∑ n ∈ Finset.range mσ, (F.diff (n + 1) x) ^ 2 := by
                  rw [hM_diff_zero x, zero_pow two_ne_zero, zero_add]
                  have hsplit : Finset.range N = Finset.range mσ ∪ Finset.Ico mσ N := by
                    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
                    have := (Nat.find_spec hσ_all).2.1; omega
                  rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
                    simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico] at hb; omega)]
                  have hrest : ∑ n ∈ Finset.Ico mσ N, (M.diff (n + 1) x) ^ 2 = 0 :=
                    Finset.sum_eq_zero fun n hn ↦ by
                      rw [hM_diff_succ, ite_eq_right fun h ↦
                        not_lt.mpr
                          (hσ_eq ▸ ENat.natCast_le_natCast.mpr (Finset.mem_Ico.mp hn).1) h.2]
                  rw [hrest, add_zero]
                  have hsum_mσ : ∑ n ∈ Finset.range mσ, (M.diff (n + 1) x) ^ 2 ≤
                      ∑ n ∈ Finset.range mσ, (F.diff (n + 1) x) ^ 2 := by
                    refine Finset.sum_le_sum fun n _ ↦ ?_
                    rw [hM_diff_succ]; split_ifs <;> simp [sq_nonneg]
                  linarith
            _ = ∑ n ∈ Finset.range mσ, (F.diff (n + 1) x) ^ 2 := zero_add _
            _ ≤ ∑ n ∈ Finset.range (mσ + 1), (F.diff n x) ^ 2 := by
                  rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)
            _ = (F.quadVarN mσ x) ^ 2 := (F.quadVarN_sq mσ x).symm
            _ ≤ (δ * lam) ^ 2 := sq_le_sq' (by linarith [F.quadVarN_nonneg mσ x]) hS_mσ
        · have hS_N : F.quadVarN N x ≤ δ * lam := by
            cases hN : N with
            | zero =>
              have := hF0_le x
              rw [← F.diff_zero x] at this
              simpa [quadVarN_def, Real.sqrt_sq_eq_abs] using this
            | succ k =>
              by_contra! hgt
              exact hσ_all ⟨k, by omega, by omega, by simpa [hN] using hgt⟩
          calc ∑ n ∈ Finset.range (N + 1), (M.diff n x) ^ 2
              = (M.diff 0 x) ^ 2 + ∑ n ∈ Finset.range N, (M.diff (n + 1) x) ^ 2 := by
                  rw [Finset.sum_range_succ', add_comm]
            _ ≤ 0 + ∑ n ∈ Finset.range N, (F.diff (n + 1) x) ^ 2 := by
                  rw [hM_diff_zero x, zero_pow two_ne_zero, zero_add]
                  have hsum_N : ∑ n ∈ Finset.range N, (M.diff (n + 1) x) ^ 2 ≤
                      ∑ n ∈ Finset.range N, (F.diff (n + 1) x) ^ 2 := by
                    refine Finset.sum_le_sum fun n _ ↦ ?_
                    rw [hM_diff_succ]; split_ifs <;> simp [sq_nonneg]
                  linarith
            _ = ∑ n ∈ Finset.range N, (F.diff (n + 1) x) ^ 2 := zero_add _
            _ ≤ ∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2 := by
                  rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)
            _ = (F.quadVarN N x) ^ 2 := (F.quadVarN_sq N x).symm
            _ ≤ (δ * lam) ^ 2 := sq_le_sq' (by linarith [F.quadVarN_nonneg N x]) hS_N
      · rw [ite_eq_right hx_max]
        have hnotτ : ¬ ∃ n ≤ N, lam < |F n x| := by
          rintro ⟨n, hnN, hgt⟩; exact hx_max (hgt.trans_le (F.abs_le_maximalFunN hnN x))
        have hτ_top : τ x = ⊤ := by simp [τ, hnotτ]
        have hzero : ∑ n ∈ Finset.range (N + 1), (M.diff n x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun n _ ↦ by
            cases n with
            | zero => rw [hM_diff_zero, zero_pow two_ne_zero]
            | succ m =>
              rw [hM_diff_succ, ite_eq_right]
              rintro ⟨hτm, _⟩; rw [hτ_top] at hτm
              exact ENat.top_ne_natCast m (top_le_iff.mp hτm).symm
        exact hzero.le
    have hE_meas := measurableSet_gt_maximalFunN (N := N) F lam
    have hint_M : Integrable (fun x ↦ ∑ n ∈ Finset.range (N + 1), (M.diff n x) ^ 2) cantorMeasure :=
      integrable_finsetSum _ fun n _ ↦
        integrable_sq_of_measurable_dyadic (M.measurable_dyadicMeasurableSpace_diff n)
    have hind_eq : (fun x ↦ if lam < F.maximalFunN N x then (δ * lam) ^ 2 else 0) =
        {x | lam < F.maximalFunN N x}.indicator (fun _ ↦ (δ * lam) ^ 2) := by
      ext x; simp [Set.indicator]
    have hM_int_sq : ∫ x, (M N x) ^ 2 ∂cantorMeasure ≤
        (δ * lam) ^ 2 * cantorMeasure.real {x | lam < F.maximalFunN N x} := by
      rw [M.integral_sq_eq_sum_integral_diff_sq N, ← integral_finsetSum _ fun n _ ↦
        integrable_sq_of_measurable_dyadic (M.measurable_dyadicMeasurableSpace_diff n)]
      refine (integral_mono hint_M
        (hind_eq ▸ (integrable_const ((δ * lam) ^ 2)).indicator hE_meas) hM_sq_pt).trans_eq ?_
      rw [hind_eq, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
    have hmeas_le := measureReal_mono hE_sub (measure_ne_top cantorMeasure _)
    have hcomb := (mul_le_mul_of_nonneg_left hmeas_le (sq_nonneg _)).trans (hweak.trans hM_int_sq)
    have hden_pos : 0 < ((γ - 1 - δ) * lam) ^ 2 := sq_pos_of_pos (mul_pos hc_pos hlam)
    rw [div_pow]
    calc cantorMeasure.real {x | γ * lam < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * lam}
        ≤ ((δ * lam) ^ 2 * cantorMeasure.real {x | lam < F.maximalFunN N x}) /
            ((γ - 1 - δ) * lam) ^ 2 := (le_div_iff₀' hden_pos).mpr hcomb
      _ = δ ^ 2 / (γ - 1 - δ) ^ 2 * cantorMeasure.real {x | lam < F.maximalFunN N x} := by
          field_simp [hlam.ne', hc_pos.ne']

private lemma add_cantorBitVec_dyadicCylinder_swap {n : ℕ} {x y : CantorGroup}
    (hy : y ∈ dyadicCylinder (n + 1) (x + cantorBitVec n)) :
    y + cantorBitVec n ∈ dyadicCylinder (n + 1) x := by
  rw [mem_dyadicCylinder] at hy ⊢
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · have hyn := hy j (Nat.lt_succ_of_lt hlt)
    simp only [Pi.add_apply, cantorBitVec_apply_of_ne hlt.ne, add_zero] at hyn ⊢
    exact hyn
  · have hyn := hy j (Nat.lt_succ_self j)
    simp only [Pi.add_apply, cantorBitVec_apply_self] at hyn ⊢
    rw [hyn, add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := rfl
    simp [this]

private lemma add_cantorBitVec_dyadicCylinder_keep {n : ℕ} {x y : CantorGroup}
    (hy : y ∈ dyadicCylinder (n + 1) x) :
    y + cantorBitVec n ∈ dyadicCylinder (n + 1) (x + cantorBitVec n) := by
  rw [mem_dyadicCylinder] at hy ⊢
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · simp [cantorBitVec_apply_of_ne hlt.ne, hy j (Nat.lt_succ_of_lt hlt)]
  · simp [cantorBitVec_apply_self, hy j (Nat.lt_succ_self j)]

private lemma sup_dyadicBit_const (F : DyadicMartingale) (c : ℝ) (n : ℕ) (x y : CantorGroup)
    (hy : y ∈ dyadicCylinder n x) :
    (c < max |F (n + 1) y| |F (n + 1) (y + cantorBitVec n)|) ↔
      (c < max |F (n + 1) x| |F (n + 1) (x + cantorBitVec n)|) := by
  rcases dyadicCylinder_succ_eq_union n x ▸ hy with hy1 | hy2
  · rw [F.const_on_dyadicCylinder (n + 1) hy1,
      F.const_on_dyadicCylinder (n + 1) (add_cantorBitVec_dyadicCylinder_keep hy1)]
  · rw [F.const_on_dyadicCylinder (n + 1) hy2,
      F.const_on_dyadicCylinder (n + 1) (add_cantorBitVec_dyadicCylinder_swap hy2), max_comm]

private lemma cantorMeasure_real_dyadicCylinder_inter_lt_maximalFunN (m N : ℕ)
    (F : DyadicMartingale) (x₀ : CantorGroup) (c : ℝ) :
    cantorMeasure.real
        (dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, m ≤ n ∧ n < N ∧
          c < max |F (n + 1) x| |F (n + 1) (x + cantorBitVec n)|}) ≤
      2 * cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | c < F.maximalFunN N x}) := by
  classical
  let Q (n : ℕ) (x : CantorGroup) : Prop :=
    m ≤ n ∧ n < N ∧ c < max |F (n + 1) x| |F (n + 1) (x + cantorBitVec n)|
  let ν : CantorGroup → ℕ∞ := fun x ↦ if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤
  have hν : IsDyadicStoppingTime ν := isDyadicStoppingTime_find_le N Q
    fun n x y hy ↦ by simp only [Q, sup_dyadicBit_const F c n x y hy]
  have hpart : ∀ n ∈ Finset.Ico m N,
      cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | ν x = n}) ≤
        2 * cantorMeasure.real ((dyadicCylinder m x₀ ∩ {x | ν x = n}) ∩
          {x | c < F.maximalFunN N x}) := by
    intro n hn
    have hmn : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    let S : Set CantorGroup := dyadicCylinder m x₀ ∩ {x | ν x = n}
    have hS_meas : MeasurableSet[dyadicMeasurableSpace n] S :=
      (measurableSet_dyadicMeasurableSpace_dyadicCylinder hmn x₀).inter
        ((isDyadicStoppingTime_def ν).mp hν n)
    let Pₙ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun p ↦ dyadicRep n p ∈ S
    have hS_eq : S = ⋃ p ∈ Pₙ, dyadicCylinder n (dyadicRep n p) := by
      rw [eq_biUnion_dyadicRep_of_measurableSet hS_meas]
      ext x; simp [Pₙ]
    have hdisj : Set.PairwiseDisjoint (Pₙ : Set (Fin n → ZMod 2))
        (fun p ↦ dyadicCylinder n (dyadicRep n p)) :=
      (pairwiseDisjoint_dyadicCylinder_dyadicRep n).subset (Set.subset_univ _)
    have hcell : ∀ p ∈ Pₙ,
        cantorMeasure.real (dyadicCylinder n (dyadicRep n p)) ≤
          2 * cantorMeasure.real (dyadicCylinder n (dyadicRep n p) ∩
            {x | c < F.maximalFunN N x}) := by
      intro p hp
      let xp : CantorGroup := dyadicRep n p
      have hν_xp : ν xp = n := (Finset.mem_filter.mp hp).2.2
      have hex_xp : ∃ k ≤ N, Q k xp := by by_contra hnot; simp [ν, hnot] at hν_xp
      have hfind_xp : Nat.find hex_xp = n :=
        ENat.natCast_inj.mp (by simpa [ν, hex_xp] using hν_xp)
      have hgt := (hfind_xp ▸ (Nat.find_spec hex_xp).2).2.2
      have hsub_of : ∀ {z}, c < |F (n + 1) z| →
          dyadicCylinder (n + 1) z ⊆ {x | c < F.maximalFunN N x} := fun hcz y hy ↦
        ((F.const_on_dyadicCylinder (n + 1) hy).symm ▸ hcz).trans_le
          (F.abs_le_maximalFunN (Nat.succ_le_of_lt hnN) y)
      rcases lt_max_iff.mp hgt with h1 | h2
      · have hsub : dyadicCylinder (n + 1) xp ⊆
            dyadicCylinder n xp ∩ {x | c < F.maximalFunN N x} :=
          Set.subset_inter (dyadicCylinder_anti xp (Nat.le_succ n)) (hsub_of h1)
        have hle := measureReal_mono hsub (measure_ne_top cantorMeasure _)
        rw [cantorMeasure_real_dyadicCylinder, pow_succ] at hle
        change cantorMeasure.real (dyadicCylinder n xp) ≤ _
        rw [cantorMeasure_real_dyadicCylinder]
        linarith
      · have hsub : dyadicCylinder (n + 1) (xp + cantorBitVec n) ⊆
            dyadicCylinder n xp ∩ {x | c < F.maximalFunN N x} :=
          Set.subset_inter (dyadicCylinder_succ_eq_union n xp ▸ Set.subset_union_right)
            (hsub_of h2)
        have hle := measureReal_mono hsub (measure_ne_top cantorMeasure _)
        rw [cantorMeasure_real_dyadicCylinder, pow_succ] at hle
        change cantorMeasure.real (dyadicCylinder n xp) ≤ _
        rw [cantorMeasure_real_dyadicCylinder]
        linarith
    have hS_inter_eq : S ∩ {x | c < F.maximalFunN N x} =
        ⋃ p ∈ Pₙ, (dyadicCylinder n (dyadicRep n p) ∩ {x | c < F.maximalFunN N x}) := by
      rw [hS_eq, Set.iUnion₂_inter]
    have hdisj_inter : Set.PairwiseDisjoint (Pₙ : Set (Fin n → ZMod 2))
        (fun p ↦ dyadicCylinder n (dyadicRep n p) ∩ {x | c < F.maximalFunN N x}) :=
      fun p₁ hp₁ p₂ hp₂ hne ↦
        (hdisj hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have hS_real : cantorMeasure.real S =
        ∑ p ∈ Pₙ, cantorMeasure.real (dyadicCylinder n (dyadicRep n p)) := by
      rw [hS_eq, measureReal_def,
        measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_dyadicCylinder n _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    have hS_inter_real : cantorMeasure.real (S ∩ {x | c < F.maximalFunN N x}) =
        ∑ p ∈ Pₙ, cantorMeasure.real
          (dyadicCylinder n (dyadicRep n p) ∩ {x | c < F.maximalFunN N x}) := by
      rw [hS_inter_eq, measureReal_def, measure_biUnion_finset hdisj_inter (fun _ _ ↦
          (measurableSet_dyadicCylinder n _).inter (measurableSet_gt_maximalFunN (N := N) F c)),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    rw [hS_real, hS_inter_real, Finset.mul_sum]
    exact Finset.sum_le_sum hcell
  have hP_eq : {x | ∃ n ≤ N, Q n x} = ⋃ n ∈ Finset.Ico m N, {x | ν x = n} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
    constructor
    · intro hex; have hsp := (Nat.find_spec hex).2
      exact ⟨Nat.find hex, ⟨hsp.1, hsp.2.1⟩, by simp [ν, hex]⟩
    · rintro ⟨n, _, hνn⟩; by_contra hnot; simp [ν, hnot] at hνn
  have hS_union : dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, Q n x} =
      ⋃ n ∈ Finset.Ico m N, (dyadicCylinder m x₀ ∩ {x | ν x = n}) := by
    rw [hP_eq, Set.inter_iUnion₂]
  have hdisj_n : Set.PairwiseDisjoint (Finset.Ico m N : Set ℕ)
      (fun n ↦ dyadicCylinder m x₀ ∩ {x | ν x = n}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ hne (ENat.natCast_inj.mp (hx1.symm.trans hx2))
  have hmeas_n : ∀ n ∈ Finset.Ico m N, MeasurableSet (dyadicCylinder m x₀ ∩ {x | ν x = n}) :=
    fun n _ ↦ (measurableSet_dyadicCylinder m x₀).inter
      (dyadicMeasurableSpace_le n _ ((isDyadicStoppingTime_def ν).mp hν n))
  have hlhs_real : cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, Q n x}) =
      ∑ n ∈ Finset.Ico m N, cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | ν x = n}) := by
    rw [hS_union, measureReal_def, measure_biUnion_finset hdisj_n hmeas_n,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
  have hrhs_real : cantorMeasure.real
      ((dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, Q n x}) ∩ {x | c < F.maximalFunN N x}) =
      ∑ n ∈ Finset.Ico m N, cantorMeasure.real
        ((dyadicCylinder m x₀ ∩ {x | ν x = n}) ∩ {x | c < F.maximalFunN N x}) := by
    rw [hS_union, Set.iUnion₂_inter, measureReal_def, measure_biUnion_finset
      (fun n₁ hn₁ n₂ hn₂ hne ↦
        (hdisj_n hn₁ hn₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun n hn ↦ (hmeas_n n hn).inter (measurableSet_gt_maximalFunN (N := N) F c)),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
  calc cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, Q n x})
      = ∑ n ∈ Finset.Ico m N, cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | ν x = n}) := hlhs_real
    _ ≤ ∑ n ∈ Finset.Ico m N, 2 * cantorMeasure.real
          ((dyadicCylinder m x₀ ∩ {x | ν x = n}) ∩ {x | c < F.maximalFunN N x}) :=
        Finset.sum_le_sum hpart
    _ = 2 * cantorMeasure.real
          ((dyadicCylinder m x₀ ∩ {x | ∃ n ≤ N, Q n x}) ∩ {x | c < F.maximalFunN N x}) := by
        rw [← Finset.mul_sum, ← hrhs_real]
    _ ≤ 2 * cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | c < F.maximalFunN N x}) :=
        mul_le_mul_of_nonneg_left (measureReal_mono
          (Set.inter_subset_inter_left _ Set.inter_subset_left) (measure_ne_top _ _)) zero_le_two

private lemma cantorMeasure_real_dyadicCylinder_quadVarN_goodLambda {m N : ℕ} (hm : m < N)
    (F : DyadicMartingale) {γ δ lam : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hlam : 0 < lam)
    (x₀ : CantorGroup) (hSm_le : F.quadVarN m x₀ ≤ lam) :
    cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x}) ≤
      (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real (dyadicCylinder m x₀) +
        2 * cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | δ * lam < F.maximalFunN N x}) := by
  classical
  have hδlam_pos : 0 < δ * lam := mul_pos hδ0 hlam
  by_cases hFm_gt : δ * lam < |F m x₀|
  · have hsub : dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ⊆
        dyadicCylinder m x₀ ∩ {x | δ * lam < F.maximalFunN N x} := fun x ⟨hx_cyl, _⟩ ↦
      ⟨hx_cyl, (F.const_on_dyadicCylinder m hx_cyl ▸ hFm_gt).trans_le
        (F.abs_le_maximalFunN hm.le x)⟩
    have h1 := measureReal_mono hsub (measure_ne_top cantorMeasure _)
    have hnonneg : 0 ≤ (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real (dyadicCylinder m x₀) :=
      mul_nonneg (div_nonneg (by positivity) (by nlinarith)) measureReal_nonneg
    linarith [measureReal_nonneg (μ := cantorMeasure)
      (s := dyadicCylinder m x₀ ∩ {x | δ * lam < F.maximalFunN N x})]
  · have hFm_le : |F m x₀| ≤ δ * lam := not_lt.mp hFm_gt
    let Q (n : ℕ) (x : CantorGroup) : Prop :=
      m ≤ n ∧ n < N ∧ δ * lam < max |F (n + 1) x| |F (n + 1) (x + cantorBitVec n)|
    let ν : CantorGroup → ℕ∞ := fun x ↦ if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤
    have hν : IsDyadicStoppingTime ν := isDyadicStoppingTime_find_le N Q
      fun n x y hy ↦ by simp only [Q, sup_dyadicBit_const F (δ * lam) n x y hy]
    let P : CantorGroup → Prop := fun x ↦ ∃ n ≤ N, Q n x
    have htail_bound :
        cantorMeasure.real (dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ∩ {x | ¬ P x}) ≤
          (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real (dyadicCylinder m x₀) := by
      let Y : DyadicMartingale := F.stoppedAt ν hν - F.stopped m
      have hY_sq_le : ∀ x ∈ dyadicCylinder m x₀, (Y N x) ^ 2 ≤ 4 * (δ * lam) ^ 2 :=
        fun x hx_cyl ↦ by
        have hFm_x : |F m x| ≤ δ * lam := by rwa [F.const_on_dyadicCylinder m hx_cyl]
        have hstopped_le : |F.stoppedAt ν hν N x| ≤ δ * lam := by
          rw [stoppedAt_apply]
          let k := (min (N : ℕ∞) (ν x)).toNat
          by_cases hkm : k ≤ m
          · by_cases hex : P x
            · have hm_lt : (m : ℕ∞) ≤ ν x := by
                have hν_eq : ν x = Nat.find hex := by
                  change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = _
                  rw [dite_eq_left hex]
                rw [hν_eq]; exact ENat.natCast_le_natCast.mpr (Nat.find_spec hex).2.1
              have hne : min (N : ℕ∞) (ν x) ≠ ⊤ :=
                ne_top_of_le_ne_top (ENat.natCast_ne_top N) (min_le_left _ _)
              have hk_ge : m ≤ k := ENat.natCast_le_natCast.mp
                (by rw [ENat.natCast_toNat hne]
                    exact le_min (ENat.natCast_le_natCast.mpr hm.le) hm_lt)
              have hkm_eq : k = m := le_antisymm hkm hk_ge
              change |F (min (N : ℕ∞) (ν x)).toNat x| ≤ δ * lam
              change k = m at hkm_eq
              rw [show (min (N : ℕ∞) (ν x)).toNat = k from rfl, hkm_eq]
              exact hFm_x
            · have hk_eq : k = N := by
                have hν_top : ν x = ⊤ := by
                  change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = ⊤
                  rw [dite_eq_right hex]
                simp [k, hν_top]
              omega
          · have hk_gt : m < k := not_le.mp hkm
            have hne : min (N : ℕ∞) (ν x) ≠ ⊤ :=
              ne_top_of_le_ne_top (ENat.natCast_ne_top N) (min_le_left _ _)
            have hk_le_N : k ≤ N := ENat.natCast_le_natCast.mp
              (by rw [ENat.natCast_toNat hne]; exact min_le_left _ _)
            have hk_pred_lt_ν : ((k - 1 : ℕ) : ℕ∞) < ν x := by
              have h1 : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) :=
                ENat.natCast_lt_natCast.mpr (Nat.sub_lt hk_gt.pos one_pos)
              have h2 : (k : ℕ∞) = min (N : ℕ∞) (ν x) := ENat.natCast_toNat hne
              exact h1.trans_le (h2 ▸ min_le_right _ _)
            have hnotP_pred : ¬ Q (k - 1) x := fun hQ ↦ by
              have hex : P x := ⟨k - 1, (Nat.sub_le k 1).trans hk_le_N, hQ⟩
              have hfind_le : Nat.find hex ≤ k - 1 :=
                Nat.find_min' hex ⟨(Nat.sub_le k 1).trans hk_le_N, hQ⟩
              have hν_eq : ν x = Nat.find hex := by
                change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = _
                rw [dite_eq_left hex]
              rw [hν_eq] at hk_pred_lt_ν
              exact not_le.mpr (ENat.natCast_lt_natCast.mp hk_pred_lt_ν) hfind_le
            simp only [Q, not_and, not_lt] at hnotP_pred
            have hle_max := hnotP_pred (by omega) (by omega)
            rw [show k - 1 + 1 = k from Nat.sub_add_cancel (by omega)] at hle_max
            change |F (min (N : ℕ∞) (ν x)).toNat x| ≤ δ * lam
            exact (le_max_left _ _).trans hle_max
        have hm_le_sq : |F.stopped m N x| ≤ δ * lam := by
          simp [stopped_apply, min_eq_right hm.le, hFm_x]
        calc (Y N x) ^ 2 = |F.stoppedAt ν hν N x - F.stopped m N x| ^ 2 := (sq_abs _).symm
          _ ≤ (|F.stoppedAt ν hν N x| + |F.stopped m N x|) ^ 2 := by
              refine sq_le_sq' ?_ (abs_sub _ _)
              have h1 := abs_nonneg (F.stoppedAt ν hν N x - F.stopped m N x)
              have h2 := abs_nonneg (F.stoppedAt ν hν N x)
              have h3 := abs_nonneg (F.stopped m N x)
              linarith
          _ ≤ (δ * lam + δ * lam) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (add_le_add hstopped_le hm_le_sq) 2
          _ = 4 * (δ * lam) ^ 2 := by ring
      have hY_diff : ∀ n x, Y.diff n x =
          if m < n ∧ ((n - 1 : ℕ) : ℕ∞) < ν x then F.diff n x else 0 := fun n x ↦ by
        cases n with
        | zero => simp [Y, diff_zero, stoppedAt_apply, stopped_apply]
        | succ k =>
          have hdiff_sub : Y.diff (k + 1) x =
              (F.stoppedAt ν hν).diff (k + 1) x - (F.stopped m).diff (k + 1) x := by
            simp only [Y, diff_succ, sub_apply]; ring
          rw [hdiff_sub, diff_stoppedAt ν hν F k x, diff_stopped m (k + 1) F x]
          by_cases hmk : m < k + 1
          · simp [hmk, not_le.mpr hmk]
          · have hk_lt_ν : (k : ℕ∞) < ν x := by
              by_cases hex : P x
              · have hν_eq : ν x = Nat.find hex := by
                  change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = _
                  rw [dite_eq_left hex]
                rw [hν_eq]
                exact ENat.natCast_lt_natCast.mpr
                  (lt_of_lt_of_le (by omega : k < m) (Nat.find_spec hex).2.1)
              · have hν_top : ν x = ⊤ := by
                  change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = ⊤
                  rw [dite_eq_right hex]
                simp [hν_top]
            simp [hmk, not_lt.mp hmk, hk_lt_ν]
      have hY_orth_cyl : ∫ x in dyadicCylinder m x₀, (Y N x) ^ 2 ∂cantorMeasure =
          ∑ n ∈ Finset.range (N + 1),
            ∫ x in dyadicCylinder m x₀, (Y.diff n x) ^ 2 ∂cantorMeasure := by
        have hint_cross : ∀ k, m ≤ k →
            ∫ x in dyadicCylinder m x₀, Y k x * Y.diff (k + 1) x ∂cantorMeasure = 0 := fun k hk ↦ by
          rw [← integral_indicator (measurableSet_dyadicCylinder m x₀)]
          have hind_eq : (dyadicCylinder m x₀).indicator (fun x ↦ Y k x * Y.diff (k + 1) x) =
              fun x ↦ ((dyadicCylinder m x₀).indicator (fun _ ↦ (1 : ℝ)) x * Y k x) *
                Y.diff (k + 1) x := by
            ext x; by_cases hx : x ∈ dyadicCylinder m x₀ <;> simp [hx]
          rw [hind_eq]
          exact integral_mul_diff_succ_of_measurable
            ((Measurable.indicator measurable_const
              (measurableSet_dyadicMeasurableSpace_dyadicCylinder hk x₀)).mul
                (Y.measurable_dyadic k))
            Y
        have hstep_ind : ∀ k, m ≤ k →
            ∫ x in dyadicCylinder m x₀, (Y k x) ^ 2 ∂cantorMeasure =
              ∑ n ∈ Finset.range (k + 1),
                ∫ x in dyadicCylinder m x₀, (Y.diff n x) ^ 2 ∂cantorMeasure := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            have h0 : ∫ x in dyadicCylinder m x₀, (Y m x) ^ 2 ∂cantorMeasure = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
                have hν_ge : (m : ℕ∞) ≤ ν x := by
                  by_cases hex : P x
                  · have hν_eq : ν x = Nat.find hex := by
                      change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = _
                      rw [dite_eq_left hex]
                    rw [hν_eq]; exact ENat.natCast_le_natCast.mpr (Nat.find_spec hex).2.1
                  · have hν_top : ν x = ⊤ := by
                      change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = ⊤
                      rw [dite_eq_right hex]
                    rw [hν_top]; exact le_top
                simp [Y, stoppedAt_apply, stopped_apply, min_eq_left hν_ge]
            have hsum0 : ∑ n ∈ Finset.range (m + 1),
                ∫ x in dyadicCylinder m x₀, (Y.diff n x) ^ 2 ∂cantorMeasure = 0 :=
              Finset.sum_eq_zero fun n hn ↦ setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
                have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
                rw [hY_diff, ite_eq_right (fun ⟨hmn, _⟩ ↦ (not_le.mpr hmn hnm).elim),
                  zero_pow two_ne_zero]
            rw [h0, hsum0]
          | succ k hk ih =>
            have hpt : (fun x ↦ (Y (k + 1) x) ^ 2) = fun x ↦
                ((Y k x) ^ 2 + 2 * (Y k x * Y.diff (k + 1) x)) + (Y.diff (k + 1) x) ^ 2 := by
              ext x; rw [diff_succ]; ring
            have h1 := (integrable_sq_of_measurable_dyadic (Y.measurable_dyadic k)).integrableOn
              (s := dyadicCylinder m x₀)
            have h2 := ((integrable_of_measurable_dyadicMeasurableSpace
              (((Y.measurable_dyadic k).mono (dyadicMeasurableSpace_mono (Nat.le_succ k))
                le_rfl).mul (Y.measurable_dyadicMeasurableSpace_diff (k + 1)))).const_mul
                  2).integrableOn
              (s := dyadicCylinder m x₀)
            have h3 := (integrable_sq_of_measurable_dyadic
              (Y.measurable_dyadicMeasurableSpace_diff (k + 1))).integrableOn
              (s := dyadicCylinder m x₀)
            have hint1 : ∫ x in dyadicCylinder m x₀,
                  (Y k x ^ 2 + 2 * (Y k x * Y.diff (k + 1) x)) +
                    Y.diff (k + 1) x ^ 2 ∂cantorMeasure =
                (∫ x in dyadicCylinder m x₀,
                  Y k x ^ 2 + 2 * (Y k x * Y.diff (k + 1) x) ∂cantorMeasure) +
                  ∫ x in dyadicCylinder m x₀, Y.diff (k + 1) x ^ 2 ∂cantorMeasure :=
              integral_add (h1.add h2) h3
            have hint2 : ∫ x in dyadicCylinder m x₀,
                  Y k x ^ 2 + 2 * (Y k x * Y.diff (k + 1) x) ∂cantorMeasure =
                (∫ x in dyadicCylinder m x₀, Y k x ^ 2 ∂cantorMeasure) +
                  ∫ x in dyadicCylinder m x₀, 2 * (Y k x * Y.diff (k + 1) x) ∂cantorMeasure :=
              integral_add h1 h2
            rw [hpt, hint1, hint2, integral_const_mul,
              hint_cross k hk, mul_zero, add_zero, ih, ← Finset.sum_range_succ]
        exact hstep_ind N hm.le
      have hquad_lower : ∀ x ∈ dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ∩ {x | ¬ P x},
          (γ ^ 2 - 1) * lam ^ 2 ≤ ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2 := by
        intro x ⟨⟨hx_cyl, hquad_gt⟩, hnotP⟩
        have hS_sq : (γ * lam) ^ 2 < (F.quadVarN N x) ^ 2 := by
          have h1 : 0 ≤ F.quadVarN N x := F.quadVarN_nonneg N x
          have h2 : 0 ≤ γ * lam := by positivity
          exact sq_lt_sq' (by nlinarith) hquad_gt
        have hSm_sq : (F.quadVarN m x) ^ 2 ≤ lam ^ 2 := by
          have hxm : F.quadVarN m x = F.quadVarN m x₀ := by
            rw [quadVarN_def, quadVarN_def]
            exact congrArg Real.sqrt <| Finset.sum_congr rfl fun n hn ↦ by
              rw [measurable_dyadicMeasurableSpace_iff.mp
                (F.measurable_dyadicMeasurableSpace_diff n) x₀ x
                (dyadicCylinder_anti x₀
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hx_cyl)]
          rw [hxm]; exact sq_le_sq' (by linarith [F.quadVarN_nonneg m x₀]) hSm_le
        have hsum_diff : (γ ^ 2 - 1) * lam ^ 2 <
            ∑ n ∈ Finset.Ico (m + 1) (N + 1), (F.diff n x) ^ 2 := by
          have hsplit : Finset.range (N + 1) =
              Finset.range (m + 1) ∪ Finset.Ico (m + 1) (N + 1) := by
            ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj_r : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (N + 1)) :=
            Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
              simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico] at hb; omega
          have hsqN := F.quadVarN_sq N x
          rw [hsplit, Finset.sum_union hdisj_r, ← F.quadVarN_sq m x] at hsqN
          linarith [show (γ * lam) ^ 2 - lam ^ 2 = (γ ^ 2 - 1) * lam ^ 2 by ring]
        have hν_top : ν x = ⊤ := by
          change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = ⊤
          rw [dite_eq_right hnotP]
        have hsum_eq : ∑ n ∈ Finset.Ico (m + 1) (N + 1), (F.diff n x) ^ 2 ≤
            ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
            (fun _ _ _ ↦ sq_nonneg _)).trans_eq' (Finset.sum_congr rfl fun n hn ↦ ?_)
          rw [hY_diff, ite_eq_left
            ⟨(Finset.mem_Ico.mp hn).1, by rw [hν_top]; exact ENat.natCast_lt_top _⟩]
        exact hsum_diff.le.trans hsum_eq
      let E : Set CantorGroup :=
        dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ∩ {x | ¬ P x}
      have hP_meas : MeasurableSet {x | P x} := by
        have : {x | P x} = ⋃ n ∈ Finset.Ico m N, {x | ν x = n} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
          constructor
          · intro hex
            refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2.1⟩, ?_⟩
            change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = _
            rw [dite_eq_left hex]
          · rintro ⟨n, _, hνn⟩; by_contra hnot
            change (if h : ∃ n ≤ N, Q n x then (Nat.find h : ℕ∞) else ⊤) = n at hνn
            rw [dite_eq_right hnot] at hνn; exact ENat.top_ne_natCast n hνn
        rw [this]
        exact Finset.measurableSet_biUnion _ fun n _ ↦
          dyadicMeasurableSpace_le n _ ((isDyadicStoppingTime_def ν).mp hν n)
      have hE_meas : MeasurableSet E :=
        ((measurableSet_dyadicCylinder m x₀).inter
          (measurableSet_gt_quadVarN (N := N) F (γ * lam))).inter hP_meas.compl
      have hY_int : ∀ n, Integrable (fun x ↦ (Y.diff n x) ^ 2) cantorMeasure := fun n ↦
        integrable_sq_of_measurable_dyadic (Y.measurable_dyadicMeasurableSpace_diff n)
      have hY_sum_int : IntegrableOn (fun x ↦ ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2)
          (dyadicCylinder m x₀) cantorMeasure :=
        (integrable_finsetSum _ fun n _ ↦ hY_int n).integrableOn
      have hc_pos : 0 < (γ ^ 2 - 1) * lam ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos hlam)
      have hsum_setInt : ∫ x in dyadicCylinder m x₀,
            ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2 ∂cantorMeasure =
          ∑ n ∈ Finset.range (N + 1),
            ∫ x in dyadicCylinder m x₀, (Y.diff n x) ^ 2 ∂cantorMeasure :=
        integral_finsetSum _ fun n _ ↦ (hY_int n).integrableOn
      have hmarkov : ((γ ^ 2 - 1) * lam ^ 2) * cantorMeasure.real E ≤
          ∫ x in dyadicCylinder m x₀, (Y N x) ^ 2 ∂cantorMeasure := by
        calc ((γ ^ 2 - 1) * lam ^ 2) * cantorMeasure.real E
            = ∫ _ in E, (γ ^ 2 - 1) * lam ^ 2 ∂cantorMeasure := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in E, ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2 ∂cantorMeasure :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                (hY_sum_int.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
                hE_meas hquad_lower
          _ ≤ ∫ x in dyadicCylinder m x₀,
                ∑ n ∈ Finset.range (N + 1), (Y.diff n x) ^ 2 ∂cantorMeasure :=
              setIntegral_mono_set hY_sum_int
                (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hx ↦ hx.1.1)
          _ = ∑ n ∈ Finset.range (N + 1),
                ∫ x in dyadicCylinder m x₀, (Y.diff n x) ^ 2 ∂cantorMeasure := hsum_setInt
          _ = ∫ x in dyadicCylinder m x₀, (Y N x) ^ 2 ∂cantorMeasure := hY_orth_cyl.symm
      have hY_upper : ∫ x in dyadicCylinder m x₀, (Y N x) ^ 2 ∂cantorMeasure ≤
          4 * (δ * lam) ^ 2 * cantorMeasure.real (dyadicCylinder m x₀) := by
        calc ∫ x in dyadicCylinder m x₀, (Y N x) ^ 2 ∂cantorMeasure
            ≤ ∫ _ in dyadicCylinder m x₀, 4 * (δ * lam) ^ 2 ∂cantorMeasure :=
              setIntegral_mono_on
                (integrable_sq_of_measurable_dyadic (Y.measurable_dyadic N)).integrableOn
                (integrableOn_const (hs := measure_ne_top _ _))
                (measurableSet_dyadicCylinder m x₀) hY_sq_le
          _ = 4 * (δ * lam) ^ 2 * cantorMeasure.real (dyadicCylinder m x₀) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc cantorMeasure.real E
          ≤ (4 * (δ * lam) ^ 2 * cantorMeasure.real (dyadicCylinder m x₀)) /
              ((γ ^ 2 - 1) * lam ^ 2) := (le_div_iff₀' hc_pos).mpr (hmarkov.trans hY_upper)
        _ = (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real (dyadicCylinder m x₀) := by
            field_simp [hlam.ne', (show γ ^ 2 - 1 ≠ 0 by nlinarith)]
    have hP_bound := cantorMeasure_real_dyadicCylinder_inter_lt_maximalFunN m N F x₀ (δ * lam)
    have hsplit_set : dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ⊆
        (dyadicCylinder m x₀ ∩ {x | γ * lam < F.quadVarN N x} ∩ {x | ¬ P x}) ∪
          (dyadicCylinder m x₀ ∩ {x | P x}) := by
      intro x hx; by_cases hPx : P x <;> [exact Or.inr ⟨hx.1, hPx⟩; exact Or.inl ⟨hx, hPx⟩]
    exact (measureReal_mono hsplit_set (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add htail_bound hP_bound))

/-- Dyadic good-$\lambda$ bound 2: for $\gamma > 1$, $0 < \delta < 1$, and $\lambda > 0$,
$\mu(\{S_N(F) > \gamma \lambda\}) \le
\frac{4 \delta^2}{\gamma^2 - 1} \mu(\{S_N(F) > \lambda\}) +
2 \mu(\{F^{(N)*} > \delta \lambda\})$. -/
theorem cantorMeasure_real_quadVarN_goodLambda (N : ℕ) (F : DyadicMartingale)
    {γ δ lam : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 0 < lam) :
    cantorMeasure.real {x | γ * lam < F.quadVarN N x} ≤
      (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | lam < F.quadVarN N x} +
        2 * cantorMeasure.real {x | δ * lam < F.maximalFunN N x} := by
  classical
  have hden_pos : 0 < γ ^ 2 - 1 := by nlinarith
  by_cases hF0 : δ * lam < |F 0 0|
  · have huniv : {x | δ * lam < F.maximalFunN N x} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (F.const_on_dyadicCylinder 0 (by simp) ▸ hF0).trans_le
        (F.abs_le_maximalFunN (Nat.zero_le N) x)
    have hmuniv : cantorMeasure.real Set.univ = 1 := probReal_univ
    rw [huniv, hmuniv, mul_one]
    have hle1 : cantorMeasure.real {x | γ * lam < F.quadVarN N x} ≤ 1 := by
      rw [← hmuniv]
      exact measureReal_mono (Set.subset_univ {x | γ * lam < F.quadVarN N x}) (measure_ne_top _ _)
    have hnonneg : 0 ≤ (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | lam < F.quadVarN N x} :=
      mul_nonneg (div_nonneg (by positivity) hden_pos.le) measureReal_nonneg
    linarith
  · have hF0_le : ∀ x, |F 0 x| ≤ δ * lam := fun x ↦ by
      rw [F.const_on_dyadicCylinder 0 (by simp)]; exact not_lt.mp hF0
    have hS0_le : ∀ x, F.quadVarN 0 x ≤ lam := fun x ↦ by
      rw [quadVarN_def, Finset.range_one, Finset.sum_singleton, diff_zero, Real.sqrt_sq_eq_abs]
      exact (hF0_le x).trans (mul_le_of_le_one_left hlam.le hδ1.le)
    let ρ : CantorGroup → ℕ∞ := fun x ↦
      if h : ∃ n ≤ N, n < N ∧ lam < F.quadVarN (n + 1) x then (Nat.find h : ℕ∞) else ⊤
    have hρ : IsDyadicStoppingTime ρ := isDyadicStoppingTime_find_le N
      (fun n x ↦ n < N ∧ lam < F.quadVarN (n + 1) x)
      fun n x y hy ↦ by rw [F.quadVarN_succ_const_on_dyadicCylinder hy]
    have hSN_gt_iff : ∀ x, lam < F.quadVarN N x ↔ ∃ n < N, ρ x = n := fun x ↦ by
      constructor
      · intro hgt
        cases hN : N with
        | zero => exact (not_le.mpr (hN ▸ hgt) (hS0_le x)).elim
        | succ k =>
          have hex : ∃ n ≤ N, n < N ∧ lam < F.quadVarN (n + 1) x :=
            ⟨k, by omega, by omega, by simpa [hN] using hgt⟩
          exact ⟨Nat.find hex, hN ▸ (Nat.find_spec hex).2.1, by simp [ρ, hex]⟩
      · rintro ⟨n, hnN, hρn⟩
        have hex : ∃ m ≤ N, m < N ∧ lam < F.quadVarN (m + 1) x := by
          by_contra hnot; simp [ρ, hnot] at hρn
        have hfind : Nat.find hex = n := ENat.natCast_inj.mp (by simpa [ρ, hex] using hρn)
        exact (hfind ▸ (Nat.find_spec hex).2.2).trans_le
          (F.quadVarN_mono x (Nat.succ_le_of_lt hnN))
    have hγ_sub : {x | γ * lam < F.quadVarN N x} ⊆ {x | lam < F.quadVarN N x} := fun x hx ↦
      lt_of_le_of_lt (le_mul_of_one_le_left hlam.le hγ.le) hx
    have hpart_m : ∀ m ∈ Finset.range N,
        cantorMeasure.real ({x | ρ x = m} ∩ {x | γ * lam < F.quadVarN N x}) ≤
          (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | ρ x = m} +
            2 * cantorMeasure.real ({x | ρ x = m} ∩ {x | δ * lam < F.maximalFunN N x}) := by
      intro m hmN
      have hm_lt : m < N := Finset.mem_range.mp hmN
      let S : Set CantorGroup := {x | ρ x = m}
      have hS_meas : MeasurableSet[dyadicMeasurableSpace m] S :=
        (isDyadicStoppingTime_def ρ).mp hρ m
      let Pₘ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun p ↦ dyadicRep m p ∈ S
      have hS_eq : S = ⋃ p ∈ Pₘ, dyadicCylinder m (dyadicRep m p) := by
        rw [eq_biUnion_dyadicRep_of_measurableSet hS_meas]
        ext x; simp [Pₘ, S]
      have hdisj : Set.PairwiseDisjoint (Pₘ : Set (Fin m → ZMod 2))
          (fun p ↦ dyadicCylinder m (dyadicRep m p)) :=
        (pairwiseDisjoint_dyadicCylinder_dyadicRep m).subset (Set.subset_univ _)
      have hcell : ∀ p ∈ Pₘ,
          cantorMeasure.real (dyadicCylinder m (dyadicRep m p) ∩ {x | γ * lam < F.quadVarN N x}) ≤
            (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real (dyadicCylinder m (dyadicRep m p)) +
              2 * cantorMeasure.real
                (dyadicCylinder m (dyadicRep m p) ∩ {x | δ * lam < F.maximalFunN N x}) := by
        intro p hp
        let xp : CantorGroup := dyadicRep m p
        have hρ_xp : ρ xp = m := (Finset.mem_filter.mp hp).2
        have hex_xp : ∃ n ≤ N, n < N ∧ lam < F.quadVarN (n + 1) xp := by
          by_contra hnot; simp [ρ, hnot] at hρ_xp
        have hfind_xp : Nat.find hex_xp = m :=
          ENat.natCast_inj.mp (by simpa [ρ, hex_xp] using hρ_xp)
        have hSm_le : F.quadVarN m xp ≤ lam := by
          cases hm0 : m with
          | zero => exact hS0_le xp
          | succ k =>
            by_contra! hgt
            have hlt : k < Nat.find hex_xp := by omega
            exact Nat.find_min hex_xp hlt
              ⟨by have := (Nat.find_spec hex_xp).1; omega,
               by have := (Nat.find_spec hex_xp).2.1; omega, hgt⟩
        exact cantorMeasure_real_dyadicCylinder_quadVarN_goodLambda hm_lt F hγ hδ0 hlam xp hSm_le
      have hS_real : cantorMeasure.real S =
          ∑ p ∈ Pₘ, cantorMeasure.real (dyadicCylinder m (dyadicRep m p)) := by
        rw [hS_eq, measureReal_def,
          measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_dyadicCylinder m _),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
      have hS_quad_real : cantorMeasure.real (S ∩ {x | γ * lam < F.quadVarN N x}) =
          ∑ p ∈ Pₘ, cantorMeasure.real
            (dyadicCylinder m (dyadicRep m p) ∩ {x | γ * lam < F.quadVarN N x}) := by
        rw [hS_eq, Set.iUnion₂_inter, measureReal_def, measure_biUnion_finset
          (fun p₁ hp₁ p₂ hp₂ hne ↦
            (hdisj hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦
            (measurableSet_dyadicCylinder m _).inter (measurableSet_gt_quadVarN (N := N) F _)),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
      have hS_max_real : cantorMeasure.real (S ∩ {x | δ * lam < F.maximalFunN N x}) =
          ∑ p ∈ Pₘ, cantorMeasure.real
            (dyadicCylinder m (dyadicRep m p) ∩ {x | δ * lam < F.maximalFunN N x}) := by
        rw [hS_eq, Set.iUnion₂_inter, measureReal_def, measure_biUnion_finset
          (fun p₁ hp₁ p₂ hp₂ hne ↦
            (hdisj hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦
            (measurableSet_dyadicCylinder m _).inter (measurableSet_gt_maximalFunN (N := N) F _)),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
      rw [hS_quad_real, hS_real, hS_max_real, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hcell
    have hU_eq : {x | lam < F.quadVarN N x} = ⋃ m ∈ Finset.range N, {x | ρ x = m} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, hSN_gt_iff, exists_prop]
    have hdisj_m : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun m ↦ {x | ρ x = m}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hne (ENat.natCast_inj.mp (hx1.symm.trans hx2))
    have hmeas_m : ∀ m ∈ Finset.range N, MeasurableSet {x | ρ x = m} := fun m _ ↦
      dyadicMeasurableSpace_le m _ ((isDyadicStoppingTime_def ρ).mp hρ m)
    have hU_real : cantorMeasure.real {x | lam < F.quadVarN N x} =
        ∑ m ∈ Finset.range N, cantorMeasure.real {x | ρ x = m} := by
      rw [hU_eq, measureReal_def, measure_biUnion_finset hdisj_m hmeas_m,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    have hγ_eq : {x | γ * lam < F.quadVarN N x} =
        ⋃ m ∈ Finset.range N, ({x | ρ x = m} ∩ {x | γ * lam < F.quadVarN N x}) := by
      rw [← Set.iUnion₂_inter, ← hU_eq, Set.inter_eq_right.mpr hγ_sub]
    have hγ_real : cantorMeasure.real {x | γ * lam < F.quadVarN N x} =
        ∑ m ∈ Finset.range N,
          cantorMeasure.real ({x | ρ x = m} ∩ {x | γ * lam < F.quadVarN N x}) := by
      conv_lhs => rw [hγ_eq]
      rw [measureReal_def, measure_biUnion_finset
        (fun m₁ hm₁ m₂ hm₂ hne ↦
          (hdisj_m hm₁ hm₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun m hm ↦ (hmeas_m m hm).inter (measurableSet_gt_quadVarN (N := N) F _)),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    have hmax_inter_real : cantorMeasure.real
        ({x | lam < F.quadVarN N x} ∩ {x | δ * lam < F.maximalFunN N x}) =
        ∑ m ∈ Finset.range N,
          cantorMeasure.real ({x | ρ x = m} ∩ {x | δ * lam < F.maximalFunN N x}) := by
      conv_lhs => rw [hU_eq, Set.iUnion₂_inter]
      rw [measureReal_def, measure_biUnion_finset
        (fun m₁ hm₁ m₂ hm₂ hne ↦
          (hdisj_m hm₁ hm₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun m hm ↦ (hmeas_m m hm).inter (measurableSet_gt_maximalFunN (N := N) F _)),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    calc cantorMeasure.real {x | γ * lam < F.quadVarN N x}
        = ∑ m ∈ Finset.range N,
            cantorMeasure.real ({x | ρ x = m} ∩ {x | γ * lam < F.quadVarN N x}) := hγ_real
      _ ≤ ∑ m ∈ Finset.range N, ((4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | ρ x = m} +
            2 * cantorMeasure.real ({x | ρ x = m} ∩ {x | δ * lam < F.maximalFunN N x})) :=
          Finset.sum_le_sum hpart_m
      _ = (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | lam < F.quadVarN N x} +
            2 * cantorMeasure.real
              ({x | lam < F.quadVarN N x} ∩ {x | δ * lam < F.maximalFunN N x}) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hU_real, hmax_inter_real]
      _ ≤ (4 * δ ^ 2 / (γ ^ 2 - 1)) * cantorMeasure.real {x | lam < F.quadVarN N x} +
            2 * cantorMeasure.real {x | δ * lam < F.maximalFunN N x} := by
          refine add_le_add_right ?_ _
          exact mul_le_mul_of_nonneg_left
            (measureReal_mono Set.inter_subset_right (measure_ne_top cantorMeasure _)) zero_le_two

/-- Dyadic good-$\lambda$ bound 2 specialized to $\gamma = 2$:
$\mu(\{S_N(F) > 2 \lambda\}) \le \frac{4 \delta^2}{3} \mu(\{S_N(F) > \lambda\})
+ 2 \mu(\{F^{(N)*} > \delta \lambda\})$. -/
theorem cantorMeasure_real_quadVarN_two_mul_goodLambda (N : ℕ) (F : DyadicMartingale)
    {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 0 < lam) :
    cantorMeasure.real {x | 2 * lam < F.quadVarN N x} ≤
      (4 * δ ^ 2 / 3) * cantorMeasure.real {x | lam < F.quadVarN N x} +
        2 * cantorMeasure.real {x | δ * lam < F.maximalFunN N x} := by
  simpa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using
    F.cantorMeasure_real_quadVarN_goodLambda N one_lt_two hδ0 hδ1 hlam

end DyadicMartingale

end MeasureTheory
