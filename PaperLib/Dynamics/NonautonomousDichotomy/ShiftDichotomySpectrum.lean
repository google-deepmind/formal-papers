module

public import PaperLib.Dynamics.NonautonomousDichotomy.ShiftRotationalSpectrum

/-!
# Discrete Maizel–Perron Admissibility and Radial Shift Dichotomy Spectrum

Discrete Maizel–Perron admissibility theorem equating invertibility of `1 - seqShiftCLE S A hA` on
`BoundedSeqSpace S` with two-sided strong exponential dichotomy of `A` with respect to `S`, and
identification of the exponential dichotomy spectrum `Σ_{ED, B, S}` with the complexification
modulus spectrum `{‖z‖ : z ∈ σ_ℂ(B^*_ℂ)}` (Lemma 2 of Dragičević–Zhang–Zhang, *Math. Z.* 292
(2019), 1175–1193).

## Main declarations

* `Dynamics.isUnit_one_sub_seqShiftCLE_iff_hasSeqStrongExpDichotomy`: discrete Maizel–Perron
  admissibility equivalence `IsUnit (1 - A^*) ↔ HasSeqStrongExpDichotomy S A` via the hyperbolic
  Green's series and discrete Datko–Perron ramp estimates.
* `Dynamics.hasSeqExpGrowth_scaleCLE`, `Dynamics.complexModulusSpectrum_seqShiftCLE`: preservation
  of bounded exponential growth under nonzero scalar scaling and exact equality
  `complexModulusSpectrum (seqShiftCLE S B hB : ...) = seqExpDichotomySpectrum S B`.

## References

* Lucas Backes, Davor Dragicevic, Wenmeng Zhang, *Smooth linearization of nonautonomous dynamics
  under polynomial behaviour*, arXiv:2210.04804 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter TauCeti TauCeti.Complexification
open scoped Topology

/-! ### Discrete Maizel–Perron admissibility equivalence -/

section MaizelPerron

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma apply_finset_sum_le (ν : ModuleNorm ℝ X) {ι : Type*} (s : Finset ι) (f : ι → X) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  induction s using Finset.cons_induction
  · simp [ν.apply_zero]
  · rw [Finset.sum_cons, Finset.sum_cons]
    exact (ν.apply_add_le _ _).trans (add_le_add le_rfl (by assumption))

private lemma summable_and_apply_tsum_le_of_geometric [CompleteSpace X] {ν : ModuleNorm ℝ X}
    (hν : ν.IsEquivToNorm) {u : ℕ → X} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ k : ℕ, ν (u k) ≤ C * r ^ k) :
    Summable u ∧ ν (∑' k : ℕ, u k) ≤ C * (1 - r)⁻¹ := by
  have hcont_ν : Continuous ν := hν.continuous
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := hν
  have hgeom : Summable fun k : ℕ ↦ C * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsum : Summable u := by
    refine Summable.of_norm_bounded (hgeom.mul_left c₁⁻¹) fun k ↦ ?_
    exact (le_inv_mul_iff₀ hc₁).mpr ((hbd (u k)).1.trans (hu k))
  refine ⟨hsum, ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ ν (∑ k ∈ Finset.range N, u k)) atTop (𝓝 (ν (∑' k, u k))) :=
    hcont_ν.continuousAt.tendsto.comp hsum.tendsto_sum_tsum_nat
  refine le_of_tendsto' htend fun N ↦ ?_
  calc ν (∑ k ∈ Finset.range N, u k)
      ≤ ∑ k ∈ Finset.range N, ν (u k) := apply_finset_sum_le ν _ _
    _ ≤ ∑ k ∈ Finset.range N, C * r ^ k := Finset.sum_le_sum fun k _ ↦ hu k
    _ ≤ ∑' k : ℕ, C * r ^ k :=
        hgeom.sum_le_tsum (Finset.range N) fun k _ ↦ mul_nonneg hC (pow_nonneg hr0 k)
    _ = C * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma isUnit_one_sub_seqShiftCLE_of_dichotomy [CompleteSpace X]
    {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S] {A : ℤ → (X ≃L[ℝ] X)}
    (hA : HasSeqExpGrowth S A) (hDich : HasSeqStrongExpDichotomy S A) :
    IsUnit (1 - (seqShiftCLE S A hA : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)) := by
  obtain ⟨P, K, _, lam, hK, hlam, _, _, hInter, hDecay, _⟩ := hDich
  let Q : ℤ → (X →L[ℝ] X) := fun n ↦ ContinuousLinearMap.id ℝ X - P n
  let r : ℝ := Real.exp (-lam)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr1)
  let us (y : BoundedSeqSpace S) (n : ℤ) (k : ℕ) : X :=
    intCocycle A n (n - k) (P (n - k) (y (n - k)))
  let uu (y : BoundedSeqSpace S) (n : ℤ) (k : ℕ) : X :=
    intCocycle A n (n + k + 1) (Q (n + k + 1) (y (n + k + 1)))
  have hus_bd : ∀ (y : BoundedSeqSpace S) (n : ℤ) (k : ℕ),
      S n (us y n k) ≤ (K * ‖y‖) * r ^ k := fun y n k ↦ by
    have h1 := (hDecay n (n - k) (by omega)).1 (y (n - k))
    have hexp : Real.exp (-lam * ((n : ℝ) - (n - (k : ℤ) : ℤ))) = r ^ k := by
      have hsub : (n : ℝ) - (n - (k : ℤ) : ℤ) = (k : ℝ) := by push_cast; ring
      rw [hsub, mul_comm, Real.exp_natCast_mul]
    rw [hexp] at h1
    calc S n (us y n k) ≤ K * r ^ k * S (n - k) (y (n - k)) := h1
      _ ≤ K * r ^ k * ‖y‖ :=
          mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le y _)
            (mul_nonneg hK.le (pow_nonneg hr0 k))
      _ = (K * ‖y‖) * r ^ k := by ring
  have huu_bd : ∀ (y : BoundedSeqSpace S) (n : ℤ) (k : ℕ),
      S n (uu y n k) ≤ (K * ‖y‖) * r ^ k := fun y n k ↦ by
    have h1 := (hDecay (n + k + 1) n (by omega)).2 (y (n + k + 1))
    have hexp : Real.exp (-lam * ((n + (k : ℤ) + 1 : ℤ) - (n : ℝ))) = r ^ (k + 1) := by
      have hsub : ((n + (k : ℤ) + 1 : ℤ) : ℝ) - (n : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub, mul_comm, Real.exp_natCast_mul]
    rw [hexp] at h1
    have hrk : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ k)
    calc S n (uu y n k) ≤ K * r ^ (k + 1) * S (n + k + 1) (y (n + k + 1)) := h1
      _ ≤ K * r ^ k * ‖y‖ := by
          refine (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le y _)
            (mul_nonneg hK.le (pow_nonneg hr0 _))).trans ?_
          gcongr
      _ = (K * ‖y‖) * r ^ k := by ring
  have hus_sum : ∀ y n, Summable (us y n) ∧ S n (∑' k, us y n k) ≤ (K * ‖y‖) * (1 - r)⁻¹ :=
    fun y n ↦ summable_and_apply_tsum_le_of_geometric (IsEquivNormSeq.equiv_norm n)
      (mul_nonneg hK.le (norm_nonneg y)) hr0 hr1 (hus_bd y n)
  have huu_sum : ∀ y n, Summable (uu y n) ∧ S n (∑' k, uu y n k) ≤ (K * ‖y‖) * (1 - r)⁻¹ :=
    fun y n ↦ summable_and_apply_tsum_le_of_geometric (IsEquivNormSeq.equiv_norm n)
      (mul_nonneg hK.le (norm_nonneg y)) hr0 hr1 (huu_bd y n)
  have hG_bd : ∀ (y : BoundedSeqSpace S) (n : ℤ),
      S n ((∑' k, us y n k) - (∑' k, uu y n k)) ≤ 2 * K * (1 - r)⁻¹ * ‖y‖ := fun y n ↦ by
    calc S n ((∑' k, us y n k) - (∑' k, uu y n k))
        ≤ S n (∑' k, us y n k) + S n (∑' k, uu y n k) := (S n).apply_sub_le _ _
      _ ≤ (K * ‖y‖) * (1 - r)⁻¹ + (K * ‖y‖) * (1 - r)⁻¹ :=
          add_le_add (hus_sum y n).2 (huu_sum y n).2
      _ = 2 * K * (1 - r)⁻¹ * ‖y‖ := by ring
  let G_seq (y : BoundedSeqSpace S) : BoundedSeqSpace S :=
    ⟨fun n ↦ (∑' k, us y n k) - (∑' k, uu y n k), 2 * K * (1 - r)⁻¹ * ‖y‖, hG_bd y⟩
  let G : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S :=
    LinearMap.mkContinuous
      { toFun := G_seq
        map_add' := fun y₁ y₂ ↦ by
          ext n
          have hs : ∀ k, us (y₁ + y₂) n k = us y₁ n k + us y₂ n k := fun k ↦ by simp [us, map_add]
          have hu : ∀ k, uu (y₁ + y₂) n k = uu y₁ n k + uu y₂ n k := fun k ↦ by simp [uu, map_add]
          simp only [G_seq, BoundedSeqSpace.mk_apply, BoundedSeqSpace.add_apply, hs, hu,
            (hus_sum y₁ n).1.tsum_add (hus_sum y₂ n).1,
            (huu_sum y₁ n).1.tsum_add (huu_sum y₂ n).1]
          abel
        map_smul' := fun c y ↦ by
          ext n
          have hs : (∑' k, us (c • y) n k) = c • ∑' k, us y n k := by
            have h1 : us (c • y) n = fun k ↦ c • us y n k := funext fun k ↦ by simp [us]
            rw [h1]; exact ((hus_sum y n).1.hasSum.const_smul c).tsum_eq
          have hu : (∑' k, uu (c • y) n k) = c • ∑' k, uu y n k := by
            have h1 : uu (c • y) n = fun k ↦ c • uu y n k := funext fun k ↦ by simp [uu]
            rw [h1]; exact ((huu_sum y n).1.hasSum.const_smul c).tsum_eq
          simp only [G_seq, BoundedSeqSpace.mk_apply, BoundedSeqSpace.smul_apply,
            RingHom.id_apply, hs, hu, smul_sub] }
      (2 * K * (1 - r)⁻¹) fun y ↦ (BoundedSeqSpace.norm_le_iff (by positivity)).mpr (hG_bd y)
  let T : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S :=
    1 - (seqShiftCLE S A hA : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)
  have hTG : T * G = 1 := by
    ext y n
    change (G_seq y) n - A (n - 1) ((G_seq y) (n - 1)) = y n
    dsimp [G_seq]
    rw [map_sub, ← ContinuousLinearEquiv.coe_coe (A (n - 1)),
      (A (n - 1) : X →L[ℝ] X).map_tsum (hus_sum y (n - 1)).1,
      (A (n - 1) : X →L[ℝ] X).map_tsum (huu_sum y (n - 1)).1]
    have hs_step : ∀ k : ℕ, (A (n - 1) : X →L[ℝ] X) (us y (n - 1) k) = us y n (k + 1) := fun k ↦ by
      simp only [us, ContinuousLinearEquiv.coe_coe, ← intCocycle_add_one_left]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : n - 1 - (k : ℤ) = n - ↑(k + 1) := by omega
      rw [h1, h2]
    have hu_step : ∀ k : ℕ, (A (n - 1) : X →L[ℝ] X) (uu y (n - 1) k) =
        intCocycle A n (n + k) (Q (n + k) (y (n + k))) := fun k ↦ by
      simp only [uu, ContinuousLinearEquiv.coe_coe, ← intCocycle_add_one_left]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : n - 1 + (k : ℤ) + 1 = n + k := by omega
      rw [h1, h2]
    simp_rw [hs_step, hu_step]
    rw [(hus_sum y n).1.tsum_eq_zero_add]
    have hw_sum : Summable (fun k : ℕ ↦ intCocycle A n (n + k) (Q (n + k) (y (n + k)))) := by
      rw [← summable_nat_add_iff 1]
      refine (huu_sum y n).1.congr fun k ↦ ?_
      simp only [uu]; rw [show n + (k : ℤ) + 1 = n + ↑(k + 1) by omega]
    rw [hw_sum.tsum_eq_zero_add]
    have hw_tail : (∑' k : ℕ, intCocycle A n (n + ↑(k + 1)) (Q (n + ↑(k + 1)) (y (n + ↑(k + 1))))) =
        ∑' k : ℕ, uu y n k := tsum_congr fun k ↦ by
      simp only [uu]; rw [show n + ↑(k + 1) = n + (k : ℤ) + 1 by omega]
    rw [hw_tail]
    have hus0 : us y n 0 = P n (y n) := by simp [us]
    have huu0 : intCocycle A n (n + (0 : ℕ)) (Q (n + (0 : ℕ)) (y (n + (0 : ℕ)))) =
        y n - P n (y n) := by simp [Q, sub_apply]
    rw [hus0, huu0]; abel
  have hinj : ∀ z : BoundedSeqSpace S, T z = 0 → z = 0 := by
    intro z hz
    have hstep : ∀ m : ℤ, z (m + 1) = A m (z m) := fun m ↦ by
      have hm := congrArg (fun u : BoundedSeqSpace S ↦ u (m + 1)) hz
      simp only [T, sub_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
        seqShiftCLE_apply, BoundedSeqSpace.sub_apply, BoundedSeqSpace.zero_apply,
        add_sub_cancel_right, sub_eq_zero] at hm
      exact hm
    have hcoc_fwd : ∀ (m : ℤ) (k : ℕ), z (m + k) = intCocycle A (m + k) m (z m) := by
      intro m k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show m + ↑(k + 1) = (m + k) + 1 by omega, hstep, ih, ← intCocycle_add_one_left]
    ext n
    have hPn0 : P n (z n) = 0 := by
      refine ((S n).apply_eq_zero_iff).mp (le_antisymm ?_ ((S n).apply_nonneg _))
      have htend : Tendsto (fun k : ℕ ↦ (K * ‖z‖) * r ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (K * ‖z‖)
      refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      have hzn : z n = intCocycle A n (n - k) (z (n - k)) := by
        simpa [sub_add_cancel] using hcoc_fwd (n - k) k
      rw [hzn, ← intCocycle_proj_apply hInter]
      exact hus_bd z n k
    have hQn0 : Q n (z n) = 0 := by
      refine ((S n).apply_eq_zero_iff).mp (le_antisymm ?_ ((S n).apply_nonneg _))
      have htend : Tendsto (fun k : ℕ ↦ (K * ‖z‖) * r ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (K * ‖z‖)
      refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      have hzn : z n = intCocycle A n (n + (k + 1 : ℕ)) (z (n + (k + 1 : ℕ))) := by
        have := congrArg (intCocycle A n (n + (k + 1 : ℕ))) (hcoc_fwd n (k + 1))
        simpa using this.symm
      have hq : Q n (z n) = uu z n k := by
        rw [hzn, ← intCocycle_id_sub_proj_apply hInter]
        simp only [uu, Q]; rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by omega]
      rw [hq]; exact huu_bd z n k
    have hsum_pq : P n (z n) + Q n (z n) = z n := by simp [Q, sub_apply]
    rw [← hsum_pq, hPn0, hQn0, add_zero, BoundedSeqSpace.zero_apply]
  have hGT : G * T = 1 := by
    ext x : 1
    rw [one_apply_eq_self, ← sub_eq_zero]
    refine hinj _ ?_
    calc T ((G * T) x - x) = (T * G) (T x) - T x := by rw [map_sub]; rfl
      _ = T x - T x := by rw [hTG, one_apply_eq_self]
      _ = 0 := sub_self _
  exact ⟨⟨T, G, hTG, hGT⟩, rfl⟩

private lemma hasSeqStrongExpDichotomy_of_isUnit_one_sub_seqShiftCLE
    {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S] {A : ℤ → (X ≃L[ℝ] X)}
    (hA : HasSeqExpGrowth S A)
    (hU : IsUnit (1 - (seqShiftCLE S A hA : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S))) :
    HasSeqStrongExpDichotomy S A := by
  obtain ⟨K₀, a₀, hK₀, _, hGrowth₀⟩ := id hA
  obtain ⟨u, hu⟩ := hU
  let T : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S :=
    1 - (seqShiftCLE S A hA : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)
  let R : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S := ↑u⁻¹
  have hTR_op : T * R = 1 := by change (1 - _) * R = 1; rw [← hu, u.mul_inv]
  have hRT_op : R * T = 1 := by change R * (1 - _) = 1; rw [← hu, u.inv_mul]
  have hTR : ∀ y, T (R y) = y := fun y ↦ DFunLike.congr_fun hTR_op y
  have hRT : ∀ z, R (T z) = z := fun z ↦ DFunLike.congr_fun hRT_op z
  let M : ℝ := max ‖R‖ 1
  have hM_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
  have hR_le : ∀ y, ‖R y‖ ≤ M * ‖y‖ := fun y ↦
    (R.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
  let P : ℤ → (X →L[ℝ] X) := fun k ↦ (seqEvalCLM S k).comp (R.comp (seqSingleCLM S k))
  let Q : ℤ → (X →L[ℝ] X) := fun k ↦ ContinuousLinearMap.id ℝ X - P k
  have hP_eval : ∀ k v, P k v = (R (seqSingleCLM S k v)) k := fun _ _ ↦ rfl
  have hP_bound : ∀ k v, S k (P k v) ≤ M * S k v := fun k v ↦
    (BoundedSeqSpace.apply_norm_le (R (seqSingleCLM S k v)) k).trans
      ((hR_le _).trans_eq (by rw [norm_seqSingleCLM]))
  have hQ_bound : ∀ k v, S k (Q k v) ≤ (1 + M) * S k v := fun k v ↦ by
    calc S k (v - P k v) ≤ S k v + S k (P k v) := (S k).apply_sub_le _ _
      _ ≤ S k v + M * S k v := add_le_add le_rfl (hP_bound k v)
      _ = (1 + M) * S k v := by ring
  have hT_apply : ∀ z n, (T z) n = z n - A (n - 1) (z (n - 1)) := fun _ _ ↦ rfl
  have hR_fwd : ∀ (k m : ℤ) (v : X), k ≤ m →
      (R (seqSingleCLM S k v)) m = intCocycle A m k (P k v) := by
    intro k m v hkm
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = k + j := ⟨(m - k).toNat, by omega⟩
    induction j with
    | zero => simp [hP_eval]
    | succ j ih =>
      have hrec := congrArg (fun w : BoundedSeqSpace S ↦ w (k + (j : ℤ) + 1))
        (hTR (seqSingleCLM S k v))
      have hne : k + (j : ℤ) + 1 ≠ k := by omega
      simp only [hT_apply, seqSingleCLM_apply, hne, ↓reduceIte, add_sub_cancel_right,
        sub_eq_zero] at hrec
      rw [show k + ↑(j + 1) = (k + (j : ℤ)) + 1 by omega, hrec, ih (by omega),
        intCocycle_add_one_left]
  have hR_bwd : ∀ (k m : ℤ) (v : X), m < k →
      (R (seqSingleCLM S k v)) m = -intCocycle A m k (Q k v) := by
    intro k m v hmk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = k - 1 - j := ⟨(k - 1 - m).toNat, by omega⟩
    induction j with
    | zero =>
      have hrec := congrArg (fun w : BoundedSeqSpace S ↦ w k) (hTR (seqSingleCLM S k v))
      simp only [hT_apply, seqSingleCLM_apply, ↓reduceIte, ← hP_eval] at hrec
      have hAk : A (k - 1) ((R (seqSingleCLM S k v)) (k - 1)) = -(Q k v) := by
        have hpv : P k v = v + A (k - 1) ((R (seqSingleCLM S k v)) (k - 1)) :=
          sub_eq_iff_eq_add.mp hrec
        change A (k - 1) ((R (seqSingleCLM S k v)) (k - 1)) = -(v - P k v)
        rw [hpv]; abel
      have hsymm := congrArg (A (k - 1)).symm hAk
      rw [(A (k - 1)).symm_apply_apply, map_neg] at hsymm
      have hcoc : intCocycle A (k - 1) k (Q k v) = (A (k - 1)).symm (Q k v) := by
        have := intCocycle_add_one_right A (k - 1) (k - 1) (Q k v)
        simpa [sub_add_cancel] using this
      simpa [hcoc] using hsymm
    | succ j ih =>
      have hrec := congrArg (fun w : BoundedSeqSpace S ↦ w (k - 1 - (j : ℤ)))
        (hTR (seqSingleCLM S k v))
      have hne : k - 1 - (j : ℤ) ≠ k := by omega
      simp only [hT_apply, seqSingleCLM_apply, hne, ↓reduceIte, sub_eq_zero] at hrec
      have hsymm := congrArg (A (k - 1 - (j : ℤ) - 1)).symm hrec.symm
      rw [(A _).symm_apply_apply, ih (by omega), map_neg] at hsymm
      have hcoc : (A (k - 1 - (j : ℤ) - 1)).symm (intCocycle A (k - 1 - (j : ℤ)) k (Q k v)) =
          intCocycle A (k - 1 - (j : ℤ) - 1) k (Q k v) := by
        have h := intCocycle_add_one_left A (k - 1 - (j : ℤ) - 1) k (Q k v)
        rw [sub_add_cancel] at h
        rw [h, (A (k - 1 - (j : ℤ) - 1)).symm_apply_apply]
      rw [show k - 1 - ↑(j + 1) = k - 1 - (j : ℤ) - 1 by omega, hsymm, hcoc]
  have hFwd_unif : ∀ (k m : ℤ) (v : X), k ≤ m →
      S m (intCocycle A m k (P k v)) ≤ M * S k v := fun k m v hkm ↦ by
    rw [← hR_fwd k m v hkm]
    exact (BoundedSeqSpace.apply_norm_le _ m).trans
      ((hR_le _).trans_eq (by rw [norm_seqSingleCLM]))
  have hBwd_unif : ∀ (k m : ℤ) (v : X), m ≤ k →
      S m (intCocycle A m k (Q k v)) ≤ (1 + M) * S k v := fun k m v hmk ↦ by
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simpa using hQ_bound m v
    · have h1 : S m (-intCocycle A m k (Q k v)) ≤ M * S k v := by
        rw [← hR_bwd k m v hlt]
        exact (BoundedSeqSpace.apply_norm_le _ m).trans
          ((hR_le _).trans_eq (by rw [norm_seqSingleCLM]))
      rw [(S m).apply_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) ((S k).apply_nonneg v))
  have hIdem : ∀ k : ℤ, IsIdempotentElem (P k) := fun k ↦ by
    ext v
    let w : BoundedSeqSpace S :=
      ⟨fun m ↦ if k ≤ m then intCocycle A m k (P k v) else 0, M * S k v, fun m ↦ by
        split_ifs with h
        · exact hFwd_unif k m v h
        · rw [(S m).apply_zero]; exact mul_nonneg hM_pos.le ((S k).apply_nonneg v)⟩
    have hTw : T w = seqSingleCLM S k (P k v) := by
      ext n
      simp only [hT_apply, w, BoundedSeqSpace.mk_apply, seqSingleCLM_apply]
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · simp [show ¬ k ≤ n by omega, show ¬ k ≤ n - 1 by omega, show n ≠ k by omega]
      · simp
      · simp only [show k ≤ n by omega, show k ≤ n - 1 by omega, show n ≠ k by omega,
          ↓reduceIte, ← intCocycle_add_one_left, sub_add_cancel, sub_self]
    have hw_eq : w = R (seqSingleCLM S k (P k v)) := by rw [← hTw, hRT]
    have hwk := congrArg (fun u : BoundedSeqSpace S ↦ u k) hw_eq.symm
    simpa [w, hP_eval] using hwk
  have hQ_idem : ∀ k v, Q k (Q k v) = Q k v := fun k v ↦ by
    have hp : P k (P k v) = P k v := DFunLike.congr_fun (hIdem k) v
    simp [Q, sub_apply, map_sub, hp]
  have hInter : ∀ k : ℤ, (A k : X →L[ℝ] X).comp (P k) = (P (k + 1)).comp (A k : X →L[ℝ] X) := by
    intro k; ext v
    let w' : BoundedSeqSpace S :=
      ⟨fun m ↦ if k + 1 ≤ m then intCocycle A m k (P k v) else -intCocycle A m k (Q k v),
        (1 + M) * S k v, fun m ↦ by
          split_ifs with h
          · exact (hFwd_unif k m v (by omega)).trans
              (mul_le_mul_of_nonneg_right (by linarith) ((S k).apply_nonneg v))
          · rw [(S m).apply_neg]; exact hBwd_unif k m v (by omega)⟩
    have hTw' : T w' = seqSingleCLM S (k + 1) (A k v) := by
      ext n
      simp only [hT_apply, w', BoundedSeqSpace.mk_apply, seqSingleCLM_apply]
      rcases lt_trichotomy n (k + 1) with hlt | rfl | hgt
      · simp only [show ¬ k + 1 ≤ n by omega, show ¬ k + 1 ≤ n - 1 by omega,
          show n ≠ k + 1 by omega, ↓reduceIte, map_neg, ← intCocycle_add_one_left,
          sub_add_cancel, sub_neg_eq_add, neg_add_cancel]
      · simp only [le_refl, ↓reduceIte, add_sub_cancel_right, intCocycle_add_one_self,
          intCocycle_self, ContinuousLinearEquiv.refl_apply]
        have hnot : ¬ k + 1 ≤ k := by omega
        simp only [hnot, ↓reduceIte, map_neg, sub_neg_eq_add, ← map_add]
        congr 1; simp [Q, sub_apply]
      · simp only [show k + 1 ≤ n by omega, show k + 1 ≤ n - 1 by omega, show n ≠ k + 1 by omega,
          ↓reduceIte, ← intCocycle_add_one_left, sub_add_cancel, sub_self]
    have hw'_eq : w' = R (seqSingleCLM S (k + 1) (A k v)) := by rw [← hTw', hRT]
    have hwk := congrArg (fun u : BoundedSeqSpace S ↦ u (k + 1)) hw'_eq
    simpa [w', hP_eval] using hwk
  have hT_smul_cocycle : ∀ (k : ℤ) (w : X) (c : ℤ → ℝ) (z : BoundedSeqSpace S),
      (∀ n, z n = c n • intCocycle A n k w) →
      ∀ n, (T z) n = (c n - c (n - 1)) • intCocycle A n k w := fun k w c z hz n ↦ by
    rw [hT_apply, hz n, hz (n - 1), map_smul, ← intCocycle_add_one_left, sub_add_cancel, sub_smul]
  have hRamp_fwd : ∀ (k : ℤ) (w : X) (N : ℕ), 1 ≤ N → P k w = w →
      (N : ℝ) * S (k + N) (intCocycle A (k + N) k w) ≤ M ^ 2 * S k w := by
    intro k w N hN hPw
    let c : ℤ → ℝ := fun n ↦ ((min (n - k).toNat N : ℕ) : ℝ)
    have h_unif_w : ∀ m, k ≤ m → S m (intCocycle A m k w) ≤ M * S k w := fun m hkm ↦ by
      nth_rw 1 [← hPw]; exact hFwd_unif k m w hkm
    let z : BoundedSeqSpace S :=
      ⟨fun n ↦ c n • intCocycle A n k w, N * (M * S k w), fun n ↦ by
        by_cases hkn : k ≤ n
        · rw [(S n).apply_smul, Real.norm_natCast]
          exact mul_le_mul (Nat.cast_le.mpr (Nat.min_le_right _ _)) (h_unif_w n hkn)
            ((S n).apply_nonneg _) (Nat.cast_nonneg N)
        · have hc0 : c n = 0 := by simp [c, show (n - k).toNat = 0 by omega]
          rw [hc0, zero_smul, (S n).apply_zero]
          exact mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hM_pos.le ((S k).apply_nonneg w))⟩
    have hTz_le : ‖T z‖ ≤ M * S k w := by
      refine (BoundedSeqSpace.norm_le_iff (mul_nonneg hM_pos.le ((S k).apply_nonneg w))).mpr
        fun n ↦ ?_
      rw [hT_smul_cocycle k w c z (fun _ ↦ rfl) n]
      by_cases hmid : k + 1 ≤ n ∧ n ≤ k + N
      · have hdiff : c n - c (n - 1) = 1 := by
          have h1 : min (n - k).toNat N = (n - k).toNat := Nat.min_eq_left (by omega)
          have h2 : min (n - 1 - k).toNat N = (n - 1 - k).toNat := Nat.min_eq_left (by omega)
          have h3 : (n - k).toNat = (n - 1 - k).toNat + 1 := by omega
          dsimp only [c]; rw [h1, h2, h3]; push_cast; ring
        rw [hdiff, one_smul]; exact h_unif_w n (by omega)
      · have hdiff : c n - c (n - 1) = 0 := by
          dsimp only [c]
          rcases le_or_gt n k with hle | hgt
          · rw [show (n - k).toNat = 0 by omega, show (n - 1 - k).toNat = 0 by omega]; simp
          · rw [Nat.min_eq_right (show N ≤ (n - k).toNat by omega),
              Nat.min_eq_right (show N ≤ (n - 1 - k).toNat by omega), sub_self]
        rw [hdiff, zero_smul, (S n).apply_zero]
        exact mul_nonneg hM_pos.le ((S k).apply_nonneg w)
    have hz_norm : ‖z‖ ≤ M ^ 2 * S k w := by
      calc ‖z‖ = ‖R (T z)‖ := by rw [hRT]
        _ ≤ M * ‖T z‖ := hR_le _
        _ ≤ M * (M * S k w) := mul_le_mul_of_nonneg_left hTz_le hM_pos.le
        _ = M ^ 2 * S k w := by ring
    have h_eval := (BoundedSeqSpace.apply_norm_le z (k + N)).trans hz_norm
    have hcN : c (k + N) = (N : ℝ) := by simp [c]
    simpa [z, hcN, (S (k + N)).apply_smul] using h_eval
  have hRamp_bwd : ∀ (m : ℤ) (q : X) (N : ℕ), 1 ≤ N → Q m q = q →
      (N : ℝ) * S (m - N) (intCocycle A (m - N) m q) ≤ M * (1 + M) * S m q := by
    intro m q N hN hQq
    let c : ℤ → ℝ := fun n ↦ ((min (m - n).toNat N : ℕ) : ℝ)
    have h_unif_q : ∀ n, n ≤ m → S n (intCocycle A n m q) ≤ (1 + M) * S m q := fun n hnm ↦ by
      nth_rw 1 [← hQq]; exact hBwd_unif m n q hnm
    let z : BoundedSeqSpace S :=
      ⟨fun n ↦ c n • intCocycle A n m q, N * ((1 + M) * S m q), fun n ↦ by
        by_cases hnm : n ≤ m
        · rw [(S n).apply_smul, Real.norm_natCast]
          exact mul_le_mul (Nat.cast_le.mpr (Nat.min_le_right _ _)) (h_unif_q n hnm)
            ((S n).apply_nonneg _) (Nat.cast_nonneg N)
        · have hc0 : c n = 0 := by simp [c, show (m - n).toNat = 0 by omega]
          rw [hc0, zero_smul, (S n).apply_zero]
          exact mul_nonneg (Nat.cast_nonneg N) (mul_nonneg (by positivity) ((S m).apply_nonneg q))⟩
    have hTz_le : ‖T z‖ ≤ (1 + M) * S m q := by
      refine (BoundedSeqSpace.norm_le_iff (mul_nonneg (by positivity) ((S m).apply_nonneg q))).mpr
        fun n ↦ ?_
      rw [hT_smul_cocycle m q c z (fun _ ↦ rfl) n]
      by_cases hmid : m - N + 1 ≤ n ∧ n ≤ m
      · have hdiff : c n - c (n - 1) = -1 := by
          have h1 : min (m - n).toNat N = (m - n).toNat := Nat.min_eq_left (by omega)
          have h2 : min (m - (n - 1)).toNat N = (m - (n - 1)).toNat := Nat.min_eq_left (by omega)
          have h3 : (m - (n - 1)).toNat = (m - n).toNat + 1 := by omega
          dsimp only [c]; rw [h1, h2, h3]; push_cast; ring
        rw [hdiff, neg_one_smul, (S n).apply_neg]; exact h_unif_q n hmid.2
      · have hdiff : c n - c (n - 1) = 0 := by
          dsimp only [c]
          rcases lt_or_ge m n with hgt | hle
          · rw [show (m - n).toNat = 0 by omega, show (m - (n - 1)).toNat = 0 by omega]; simp
          · rw [Nat.min_eq_right (show N ≤ (m - n).toNat by omega),
              Nat.min_eq_right (show N ≤ (m - (n - 1)).toNat by omega), sub_self]
        rw [hdiff, zero_smul, (S n).apply_zero]
        exact mul_nonneg (by positivity) ((S m).apply_nonneg q)
    have hz_norm : ‖z‖ ≤ M * (1 + M) * S m q := by
      calc ‖z‖ = ‖R (T z)‖ := by rw [hRT]
        _ ≤ M * ‖T z‖ := hR_le _
        _ ≤ M * ((1 + M) * S m q) := mul_le_mul_of_nonneg_left hTz_le hM_pos.le
        _ = M * (1 + M) * S m q := by ring
    have h_eval := (BoundedSeqSpace.apply_norm_le z (m - N)).trans hz_norm
    have hcN : c (m - N) = (N : ℝ) := by simp [c]
    simpa [z, hcN, (S (m - N)).apply_smul] using h_eval
  let N₀ : ℕ := Nat.ceil (2 * M * (1 + M)) + 1
  have hN₀_pos : 1 ≤ N₀ := Nat.le_add_left 1 _
  have hN₀_cast_pos : 0 < (N₀ : ℝ) := by positivity
  have hN₀_ge : 2 * M * (1 + M) ≤ (N₀ : ℝ) := by
    calc 2 * M * (1 + M) ≤ (Nat.ceil (2 * M * (1 + M)) : ℝ) := Nat.le_ceil _
      _ ≤ (N₀ : ℝ) := by exact_mod_cast Nat.le_succ _
  have hhalf_bwd : M * (1 + M) / (N₀ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN₀_cast_pos]; linarith
  have hhalf_fwd : M ^ 2 / (N₀ : ℝ) ≤ 1 / 2 := by
    refine (div_le_div_of_nonneg_right ?_ hN₀_cast_pos.le).trans hhalf_bwd; nlinarith
  have hBlock_fwd : ∀ (k : ℤ) (w : X) (q : ℕ), P k w = w →
      S (k + ↑(q * N₀)) (intCocycle A (k + ↑(q * N₀)) k w) ≤ (1 / 2 : ℝ) ^ q * S k w := by
    intro k w q; induction q generalizing k w with
    | zero => intro _; simp
    | succ q ih =>
      intro hPw
      let w₁ := intCocycle A (k + N₀) k w
      have hw₁ : P (k + N₀) w₁ = w₁ := by dsimp [w₁]; rw [← intCocycle_proj_apply hInter, hPw]
      have hstep1 : S (k + N₀) w₁ ≤ (1 / 2 : ℝ) * S k w := by
        have hr := (le_div_iff₀' hN₀_cast_pos).mpr (hRamp_fwd k w N₀ hN₀_pos hPw)
        exact hr.trans (by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hhalf_fwd ((S k).apply_nonneg w))
      have hidx : k + ↑((q + 1) * N₀) = (k + N₀) + ↑(q * N₀) := by push_cast; ring
      rw [hidx, ← intCocycle_comp_apply A ((k + N₀) + ↑(q * N₀)) (k + N₀) k w]
      calc S ((k + N₀) + ↑(q * N₀)) (intCocycle A ((k + N₀) + ↑(q * N₀)) (k + N₀) w₁)
          ≤ (1 / 2 : ℝ) ^ q * S (k + N₀) w₁ := ih (k + N₀) w₁ hw₁
        _ ≤ (1 / 2 : ℝ) ^ q * ((1 / 2 : ℝ) * S k w) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (q + 1) * S k w := by ring
  have hBlock_bwd : ∀ (m : ℤ) (u₀ : X) (q : ℕ), Q m u₀ = u₀ →
      S (m - ↑(q * N₀)) (intCocycle A (m - ↑(q * N₀)) m u₀) ≤ (1 / 2 : ℝ) ^ q * S m u₀ := by
    intro m u₀ q; induction q generalizing m u₀ with
    | zero => intro _; simp
    | succ q ih =>
      intro hQu
      let u₁ := intCocycle A (m - N₀) m u₀
      have hu₁ : Q (m - N₀) u₁ = u₁ := by
        dsimp [u₁]; rw [← intCocycle_id_sub_proj_apply hInter]; exact congrArg _ hQu
      have hstep1 : S (m - N₀) u₁ ≤ (1 / 2 : ℝ) * S m u₀ := by
        have hr := (le_div_iff₀' hN₀_cast_pos).mpr (hRamp_bwd m u₀ N₀ hN₀_pos hQu)
        exact hr.trans (by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hhalf_bwd ((S m).apply_nonneg u₀))
      have hidx : m - ↑((q + 1) * N₀) = (m - N₀) - ↑(q * N₀) := by push_cast; ring
      rw [hidx, ← intCocycle_comp_apply A ((m - N₀) - ↑(q * N₀)) (m - N₀) m u₀]
      calc S ((m - N₀) - ↑(q * N₀)) (intCocycle A ((m - N₀) - ↑(q * N₀)) (m - N₀) u₁)
          ≤ (1 / 2 : ℝ) ^ q * S (m - N₀) u₁ := ih (m - N₀) u₁ hu₁
        _ ≤ (1 / 2 : ℝ) ^ q * ((1 / 2 : ℝ) * S m u₀) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (q + 1) * S m u₀ := by ring
  let lam' : ℝ := Real.log 2 / (N₀ : ℝ)
  have hlam'_pos : 0 < lam' := div_pos (Real.log_pos one_lt_two) hN₀_cast_pos
  have hpow_le_exp : ∀ (m n : ℤ), n ≤ m →
      (1 / 2 : ℝ) ^ ((m - n).toNat / N₀) ≤ 2 * Real.exp (-lam' * (m - n)) := by
    intro m n hnm
    let d : ℕ := (m - n).toNat
    let q : ℕ := d / N₀
    have hd_lt : (d : ℝ) < ((q : ℝ) + 1) * (N₀ : ℝ) := by
      have hnat : d < (q + 1) * N₀ := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.lt_of_lt_of_le Nat.zero_lt_one hN₀_pos)
      exact_mod_cast hnat
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_half : (1 / 2 : ℝ) ^ q = Real.exp (-(q : ℝ) * Real.log 2) := by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
      rw [h12, ← Real.exp_natCast_mul]; ring_nf
    have hineq : -(q : ℝ) * Real.log 2 ≤ Real.log 2 - lam' * (d : ℝ) := by
      have hdiv : (d : ℝ) / (N₀ : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hN₀_cast_pos).mpr hd_lt.le
      have hmul := mul_le_mul_of_nonneg_right hdiv hlog2.le
      dsimp [lam']
      linarith [show (d : ℝ) / (N₀ : ℝ) * Real.log 2 = Real.log 2 / (N₀ : ℝ) * (d : ℝ) by ring]
    have hd_eq : ((d : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
      have : (d : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    calc (1 / 2 : ℝ) ^ q = Real.exp (-(q : ℝ) * Real.log 2) := hexp_half
      _ ≤ Real.exp (Real.log 2 - lam' * (d : ℝ)) := Real.exp_le_exp.mpr hineq
      _ = 2 * Real.exp (-lam' * (m - n)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log zero_lt_two, hd_eq, neg_mul]
  let K_final : ℝ := max K₀ (2 * (1 + M) ^ 2)
  let a_final : ℝ := max a₀ lam'
  have hK_final_pos : 0 < K_final := lt_max_of_lt_left hK₀
  have hlam_le_a : lam' ≤ a_final := le_max_right _ _
  refine ⟨P, K_final, a_final, lam', hK_final_pos, hlam'_pos, hlam_le_a, hIdem, hInter, ?_, ?_⟩
  · intro m n hnm
    let d : ℕ := (m - n).toNat
    let q : ℕ := d / N₀
    have hq_le_d : q * N₀ ≤ d := Nat.div_mul_le_self d N₀
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · let w := P n x
      have hPw : P n w = w := DFunLike.congr_fun (hIdem n) x
      let w_q := intCocycle A (n + ↑(q * N₀)) n w
      have hw_q : P (n + ↑(q * N₀)) w_q = w_q := by
        dsimp [w_q]; rw [← intCocycle_proj_apply hInter, hPw]
      have hkm : n + ↑(q * N₀) ≤ m := by omega
      have h1 : S m (intCocycle A m n w) ≤ M * S (n + ↑(q * N₀)) w_q := by
        rw [← intCocycle_comp_apply A m (n + ↑(q * N₀)) n w]
        change S m (intCocycle A m (n + ↑(q * N₀)) w_q) ≤ _
        nth_rw 1 [← hw_q]
        exact hFwd_unif _ m w_q hkm
      calc S m (intCocycle A m n (P n x))
          ≤ M * ((1 / 2 : ℝ) ^ q * S n w) :=
            h1.trans (mul_le_mul_of_nonneg_left (hBlock_fwd n w q hPw) hM_pos.le)
        _ ≤ M * ((1 / 2 : ℝ) ^ q * (M * S n x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP_bound n x) (by positivity)) hM_pos.le
        _ = M ^ 2 * (1 / 2 : ℝ) ^ q * S n x := by ring
        _ ≤ M ^ 2 * (2 * Real.exp (-lam' * (m - n))) * S n x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow_le_exp m n hnm) (sq_nonneg M))
              ((S n).apply_nonneg x)
        _ ≤ K_final * Real.exp (-lam' * (m - n)) * S n x := by
            have hK2 : 2 * M ^ 2 ≤ K_final :=
              (show 2 * M ^ 2 ≤ 2 * (1 + M) ^ 2 by nlinarith).trans (le_max_right _ _)
            calc M ^ 2 * (2 * Real.exp (-lam' * (m - n))) * S n x
                = (2 * M ^ 2) * Real.exp (-lam' * (m - n)) * S n x := by ring
              _ ≤ K_final * Real.exp (-lam' * (m - n)) * S n x := by gcongr
    · let u₀ := Q m x
      have hQu₀ : Q m u₀ = u₀ := hQ_idem m x
      let u_q := intCocycle A (m - ↑(q * N₀)) m u₀
      have hu_q : Q (m - ↑(q * N₀)) u_q = u_q := by
        dsimp [u_q]; rw [← intCocycle_id_sub_proj_apply hInter]; exact congrArg _ hQu₀
      have hnm' : n ≤ m - ↑(q * N₀) := by omega
      have h1 : S n (intCocycle A n m u₀) ≤ (1 + M) * S (m - ↑(q * N₀)) u_q := by
        rw [← intCocycle_comp_apply A n (m - ↑(q * N₀)) m u₀]
        change S n (intCocycle A n (m - ↑(q * N₀)) u_q) ≤ _
        nth_rw 1 [← hu_q]
        exact hBwd_unif _ n u_q hnm'
      calc S n (intCocycle A n m (Q m x))
          ≤ (1 + M) * ((1 / 2 : ℝ) ^ q * S m u₀) :=
            h1.trans (mul_le_mul_of_nonneg_left (hBlock_bwd m u₀ q hQu₀) (by positivity))
        _ ≤ (1 + M) * ((1 / 2 : ℝ) ^ q * ((1 + M) * S m x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hQ_bound m x) (by positivity)) (by positivity)
        _ = (1 + M) ^ 2 * (1 / 2 : ℝ) ^ q * S m x := by ring
        _ ≤ (1 + M) ^ 2 * (2 * Real.exp (-lam' * (m - n))) * S m x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow_le_exp m n hnm) (sq_nonneg _))
              ((S m).apply_nonneg x)
        _ ≤ K_final * Real.exp (-lam' * (m - n)) * S m x := by
            have hK2 : 2 * (1 + M) ^ 2 ≤ K_final := le_max_right _ _
            calc (1 + M) ^ 2 * (2 * Real.exp (-lam' * (m - n))) * S m x
                = (2 * (1 + M) ^ 2) * Real.exp (-lam' * (m - n)) * S m x := by ring
              _ ≤ K_final * Real.exp (-lam' * (m - n)) * S m x := by gcongr
  · intro m n hnm
    have hmn_nonneg : 0 ≤ (m : ℝ) - (n : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hnm)
    have hexp_le : K₀ * Real.exp (a₀ * (m - n)) ≤ K_final * Real.exp (a_final * (m - n)) :=
      mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hmn_nonneg))
        (Real.exp_pos _).le hK_final_pos.le
    exact ⟨fun x ↦ ((hGrowth₀ m n hnm).1 x).trans
        (mul_le_mul_of_nonneg_right hexp_le ((S n).apply_nonneg x)),
      fun x ↦ ((hGrowth₀ m n hnm).2 x).trans
        (mul_le_mul_of_nonneg_right hexp_le ((S m).apply_nonneg x))⟩

/-- Discrete Maizel–Perron admissibility theorem: `1 - seqShiftCLE S A hA` is invertible on
`BoundedSeqSpace S` if and only if `A` admits a strong exponential dichotomy with respect to `S`. -/
theorem isUnit_one_sub_seqShiftCLE_iff_hasSeqStrongExpDichotomy [CompleteSpace X]
    {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S] (A : ℤ → (X ≃L[ℝ] X))
    (hA : HasSeqExpGrowth S A) :
    IsUnit (1 - (seqShiftCLE S A hA : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)) ↔
      HasSeqStrongExpDichotomy S A :=
  ⟨hasSeqStrongExpDichotomy_of_isUnit_one_sub_seqShiftCLE hA,
    isUnit_one_sub_seqShiftCLE_of_dichotomy hA⟩

end MaizelPerron

/-! ### Scaling growth and equality of modulus and dichotomy spectra -/

section RadialSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exp_int_mul_eq_zpow (x : ℝ) (k : ℤ) : Real.exp (k * x) = Real.exp x ^ k := by
  cases k with
  | ofNat n => simp [Real.exp_natCast_mul]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.exp_neg, zpow_negSucc, Real.exp_natCast_mul]

/-- Scaling a cocycle generator `B` with bounded exponential growth by `c ≠ 0` preserves bounded
exponential growth. -/
theorem hasSeqExpGrowth_scaleCLE {S : ℤ → ModuleNorm ℝ X} (c : ℝ) (hc : c ≠ 0)
    {B : ℤ → (X ≃L[ℝ] X)} (hB : HasSeqExpGrowth S B) :
    HasSeqExpGrowth S (fun n ↦ scaleCLE c hc (B n)) := by
  obtain ⟨K, a, hK, ha, hGrowth⟩ := hB
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let a' : ℝ := a + |Real.log (|c|)|
  refine ⟨K, a', hK, by positivity, fun m n hnm ↦ ?_⟩
  have hmn_nonneg : 0 ≤ (m : ℝ) - (n : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hnm)
  have hpow_fwd : |c ^ (m - n)| ≤ Real.exp (|Real.log (|c|)| * (m - n)) := by
    rw [abs_zpow]
    nth_rw 1 [← Real.exp_log hc_pos]
    rw [← exp_int_mul_eq_zpow, Int.cast_sub, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hmn_nonneg)
  have hpow_bwd : |c ^ (n - m)| ≤ Real.exp (|Real.log (|c|)| * (m - n)) := by
    rw [abs_zpow]
    nth_rw 1 [← Real.exp_log hc_pos]
    rw [← exp_int_mul_eq_zpow, Int.cast_sub]
    have hneg : ((n : ℝ) - m) * Real.log (|c|) = (-Real.log (|c|)) * ((m : ℝ) - n) := by ring
    rw [hneg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs _) hmn_nonneg)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [intCocycle_scaleCLE, (S m).apply_smul, Real.norm_eq_abs]
    calc |c ^ (m - n)| * S m (intCocycle B m n x)
        ≤ Real.exp (|Real.log (|c|)| * (m - n)) * (K * Real.exp (a * (m - n)) * S n x) :=
          mul_le_mul hpow_fwd ((hGrowth m n hnm).1 x) ((S m).apply_nonneg _) (Real.exp_pos _).le
      _ = K * (Real.exp (a * (m - n)) * Real.exp (|Real.log (|c|)| * (m - n))) * S n x := by ring
      _ = K * Real.exp (a' * (m - n)) * S n x := by rw [← Real.exp_add]; dsimp [a']; ring_nf
  · rw [intCocycle_scaleCLE, (S n).apply_smul, Real.norm_eq_abs]
    calc |c ^ (n - m)| * S n (intCocycle B n m x)
        ≤ Real.exp (|Real.log (|c|)| * (m - n)) * (K * Real.exp (a * (m - n)) * S m x) :=
          mul_le_mul hpow_bwd ((hGrowth m n hnm).2 x) ((S n).apply_nonneg _) (Real.exp_pos _).le
      _ = K * (Real.exp (a * (m - n)) * Real.exp (|Real.log (|c|)| * (m - n))) * S m x := by ring
      _ = K * Real.exp (a' * (m - n)) * S m x := by rw [← Real.exp_add]; dsimp [a']; ring_nf

/-- Main radial spectrum theorem (Dragičević–Zhang–Zhang, Lemma 2): on a Banach space `X` with
equivalent norm sequence `S`, the complexification modulus spectrum of `seqShiftCLE S B hB`
coincides with the exponential dichotomy spectrum `seqExpDichotomySpectrum S B`. -/
theorem complexModulusSpectrum_seqShiftCLE [CompleteSpace X] (S : ℤ → ModuleNorm ℝ X)
    [IsEquivNormSeq S] (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) :
    complexModulusSpectrum (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
      seqExpDichotomySpectrum S B := by
  let Bstar : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S := seqShiftCLE S B hB
  ext τ
  rw [mem_complexModulusSpectrum_iff, mem_seqExpDichotomySpectrum_iff]
  rcases le_or_gt τ 0 with hτ_le | hτ_pos
  · refine ⟨fun ⟨z, hz, hnorm⟩ ↦ ?_, fun ⟨hτ, _⟩ ↦ (hτ.not_ge hτ_le).elim⟩
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (hnorm ▸ hτ_le) (norm_nonneg z))
    exact (zero_notMem_spectrum_complexify_seqShiftCLE S B hB (hz0 ▸ hz)).elim
  · have hmod : (∃ z ∈ spectrum ℂ Bstar.complexify, ‖z‖ = τ) ↔
        (τ : ℂ) ∈ spectrum ℂ Bstar.complexify := by
      refine ⟨fun ⟨z, hz, hnorm⟩ ↦ ?_, fun h ↦ ⟨(τ : ℂ), h, by simp [abs_of_pos hτ_pos]⟩⟩
      rw [← hnorm]
      exact (mem_spectrum_complexify_seqShiftCLE_iff_norm S B hB z).mp hz
    rw [hmod, ofReal_mem_spectrum_complexify_iff]
    let B' : ℤ → (X ≃L[ℝ] X) := fun n ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ_pos.ne') (B n)
    let hB' : HasSeqExpGrowth S B' := hasSeqExpGrowth_scaleCLE τ⁻¹ (inv_ne_zero hτ_pos.ne') hB
    have hshift_scale : (seqShiftCLE S B' hB' : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
        τ⁻¹ • Bstar := by ext x n; simp [B', Bstar]
    have hunit_iff : IsUnit (algebraMap ℝ (BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) τ - Bstar) ↔
        IsUnit (1 - (seqShiftCLE S B' hB' : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)) := by
      rw [hshift_scale]
      have hfactor : algebraMap ℝ (BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) τ - Bstar =
          algebraMap ℝ (BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) τ * (1 - τ⁻¹ • Bstar) := by
        ext x : 1
        simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self]
        change τ • x - Bstar x = (τ • (1 : _ →L[ℝ] _)) (x - τ⁻¹ • Bstar x)
        simp only [smul_apply, one_apply_eq_self, smul_sub, smul_smul,
          mul_inv_cancel₀ hτ_pos.ne', one_smul]
      rw [hfactor]
      have hτ_unit : IsUnit (algebraMap ℝ (BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) τ) :=
        (Ne.isUnit hτ_pos.ne').map _
      refine ⟨fun h ↦ ?_, fun h ↦ hτ_unit.mul h⟩
      obtain ⟨v, hv⟩ := hτ_unit
      have hmul := (v⁻¹.isUnit).mul h
      rwa [← hv, ← mul_assoc, v.inv_mul, one_mul] at hmul
    rw [hunit_iff, isUnit_one_sub_seqShiftCLE_iff_hasSeqStrongExpDichotomy B' hB']
    exact ⟨fun hnot ↦ ⟨hτ_pos, hnot⟩, fun ⟨_, hnot⟩ ↦ hnot⟩

end RadialSpectrum

end Dynamics
