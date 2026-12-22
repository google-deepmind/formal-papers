module

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Cascade

/-!
# Projection Comparison Bounds and Zero Hausdorff Dimension Below the Komornik–Loreti Constant

Establishes bidirectional Hausdorff dimension comparison bounds between `piBase ρ '' S` and
`piBase ((M : ℝ) + 1) '' S` on subsets `S` of `univoqueCodeSet M r`, and proves the
Kong–Li–Dekking zero-dimension theorem at and below the Komornik–Loreti constant
`komornikLoretiConst M` (under standard Lean axioms).

## Main declarations

* `PaperLib.Real.BetaExpansion.dimH_piBase_le_of_subset_univoqueCodeSet`: Hölder upper bound
  `dimH (piBase ρ '' S) ≤ (log (M + 1) / log ρ) * dimH (piBase (M + 1) '' S)` for
  `S ⊆ univoqueCodeSet M r` (`1 < r < M + 1`, `1 < ρ`).
* `PaperLib.Real.BetaExpansion.dimH_piBase_add_one_le_of_subset_univoqueCodeSet`: Lipschitz
  reverse bound `dimH (piBase (M + 1) '' S) ≤ dimH (piBase ρ '' S)` for `S ⊆ univoqueCodeSet M s`
  when `1 < s < ρ ≤ M + 1`.
* `PaperLib.Real.BetaExpansion.dimH_piBase_univoqueCodeSet_komornikLoretiConst`,
  `PaperLib.Real.BetaExpansion.dimH_piBase_univoqueCodeSet_of_lt_komornikLoretiConst`,
  `PaperLib.Real.BetaExpansion.dimH_univoqueSet_komornikLoretiConst`,
  `PaperLib.Real.BetaExpansion.dimH_univoqueSet_of_lt_komornikLoretiConst`: zero Hausdorff
  dimension of the symbolic projections and real univoque sets at and below
  `komornikLoretiConst M`.

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

open scoped ENNReal NNReal

/-! ### Bidirectional Hausdorff Dimension Bounds Under Base Projections -/

section ProjectionBounds

private lemma shiftSeq_iterate_mem_univoqueCodeSet {M : ℕ} {q : ℝ} (hq1 : 1 < q)
    {d : ℕ → Fin (M + 1)} (hd : d ∈ univoqueCodeSet M q) (u : ℕ) :
    shiftSeq^[u] d ∈ univoqueCodeSet M q := by
  induction u with
  | zero => exact hd
  | succ u ih =>
    rw [Function.iterate_succ_apply', mem_univoqueCodeSet_iff]
    intro e he
    let e' : ℕ → Fin (M + 1) := prependWord [shiftSeq^[u] d 0] e
    have hpi : piBase q e' = piBase q (shiftSeq^[u] d) := by
      rw [piBase_shift hq1 e', piBase_shift hq1 (shiftSeq^[u] d)]; simp [e', he]
    simpa [e'] using congrArg shiftSeq ((mem_univoqueCodeSet_iff M q _).mp ih e' hpi)

private lemma reflectSeq_mem_univoqueCodeSet {M : ℕ} {q : ℝ} (hq1 : 1 < q)
    {d : ℕ → Fin (M + 1)} (hd : d ∈ univoqueCodeSet M q) :
    reflectSeq d ∈ univoqueCodeSet M q := by
  rw [mem_univoqueCodeSet_iff]; intro e he
  have he' : piBase q (reflectSeq e) = piBase q d := by
    rw [piBase_reflect hq1, he, piBase_reflect hq1]; ring
  exact reflectSeq_injective (by
    simpa [reflectSeq_reflectSeq] using (mem_univoqueCodeSet_iff M q d).mp hd (reflectSeq e) he')

private lemma piBase_add_one_lt_of_toLex_lt_quasiGreedyExp {M : ℕ} (hM : 0 < M) {r : ℝ} {K : ℕ}
    (hK_lt : quasiGreedyExp M r K < Fin.last M) {f : ℕ → Fin (M + 1)}
    (hf : toLex f < toLex (quasiGreedyExp M r)) :
    piBase ((M : ℝ) + 1) f ≤ 1 - (((M : ℝ) + 1) ^ (K + 1))⁻¹ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hqM1 : 1 < (M : ℝ) + 1 := by linarith
  obtain ⟨m, hpre, hm_lt⟩ := lexLt_iff.mp hf
  have hex_j : ∃ j ≤ K, (f j : ℝ) ≤ (M : ℝ) - 1 := by
    by_cases hmK : m ≤ K
    · refine ⟨m, hmK, ?_⟩
      have hm1 : (f m : ℕ) + 1 ≤ M :=
        Nat.succ_le_of_lt (lt_of_lt_of_le hm_lt (Nat.le_of_lt_succ (quasiGreedyExp M r m).isLt))
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hM]
      exact_mod_cast (by omega : (f m : ℕ) ≤ M - 1)
    · refine ⟨K, le_rfl, ?_⟩
      rw [hpre K (Nat.lt_of_not_ge hmK)]
      have hK1 : (quasiGreedyExp M r K : ℕ) + 1 ≤ M := Nat.succ_le_of_lt hK_lt
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hM]
      exact_mod_cast (by omega : (quasiGreedyExp M r K : ℕ) ≤ M - 1)
  obtain ⟨j, hjK, hj_le⟩ := hex_j
  let g (i : ℕ) : ℝ := if i = j then 1 / ((M : ℝ) + 1) ^ (j + 1) else 0
  have hg_sum : Summable g := summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
    simp only [Finset.mem_singleton] at hi; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hg_tsum : (∑' i : ℕ, g i) = 1 / ((M : ℝ) + 1) ^ (j + 1) := by
    rw [tsum_eq_single j fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]; simp
  let c_seq : ℕ → Fin (M + 1) := fun _ ↦ Fin.last M
  have hconst_sum : Summable fun i : ℕ ↦ (M : ℝ) / ((M : ℝ) + 1) ^ (i + 1) := by
    simpa [c_seq, Fin.val_last] using summable_piBase hqM1 c_seq
  have hconst_tsum : (∑' i : ℕ, (M : ℝ) / ((M : ℝ) + 1) ^ (i + 1)) = 1 := by
    have h1 := piBase_const_last (M := M) hqM1
    rw [add_sub_cancel_right, div_self hM_pos.ne'] at h1; simpa [piBase_def] using h1
  have hsub_tsum : (∑' i : ℕ, ((M : ℝ) / ((M : ℝ) + 1) ^ (i + 1) - g i)) =
      1 - 1 / ((M : ℝ) + 1) ^ (j + 1) := by
    rw [hconst_sum.tsum_sub hg_sum, hconst_tsum, hg_tsum]
  have hterm_le : ∀ i : ℕ,
      (f i : ℝ) / ((M : ℝ) + 1) ^ (i + 1) ≤ (M : ℝ) / ((M : ℝ) + 1) ^ (i + 1) - g i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp only [g, ↓reduceIte, ← sub_div]
      exact div_le_div_of_nonneg_right hj_le (by positivity)
    · simp only [g, hij, ↓reduceIte, sub_zero]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (f i).isLt)
        (by positivity)
  have hpi_le : piBase ((M : ℝ) + 1) f ≤ 1 - 1 / ((M : ℝ) + 1) ^ (j + 1) := by
    rw [piBase_def, ← hsub_tsum]
    exact (summable_piBase hqM1 f).tsum_le_tsum hterm_le (hconst_sum.sub hg_sum)
  have hpow_le : (((M : ℝ) + 1) ^ (K + 1))⁻¹ ≤ 1 / ((M : ℝ) + 1) ^ (j + 1) := by
    rw [one_div]; exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hqM1.le (by omega))
  linarith

/-- For any `1 < r < M + 1`, `1 < ρ`, and `S ⊆ univoqueCodeSet M r`, the Hausdorff dimension
of `piBase ρ '' S` is at most `(Real.log ((M : ℝ) + 1) / Real.log ρ)` times
`dimH (piBase ((M : ℝ) + 1) '' S)`. -/
theorem dimH_piBase_le_of_subset_univoqueCodeSet {M : ℕ} (hM : 0 < M)
    {r ρ : ℝ} (hr1 : 1 < r) (hrM : r < (M : ℝ) + 1) (hρ : 1 < ρ)
    {S : Set (ℕ → Fin (M + 1))} (hS : S ⊆ univoqueCodeSet M r) :
    dimH (piBase ρ '' S) ≤
      ENNReal.ofReal (Real.log ((M : ℝ) + 1) / Real.log ρ) *
        dimH (piBase ((M : ℝ) + 1) '' S) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let q : ℝ := (M : ℝ) + 1
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hqM_val : (M : ℝ) / (q - 1) = 1 := by simp [q, div_self hM_pos.ne']
  have hne_last : quasiGreedyExp M r ≠ fun _ ↦ Fin.last M := fun heq ↦ by
    have hpi := piBase_quasiGreedyExp hM hr1 hrM.le
    rw [heq, piBase_const_last hr1] at hpi
    have hgt1 : 1 < (M : ℝ) / (r - 1) := (one_lt_div (by linarith)).mpr (by linarith)
    linarith
  obtain ⟨K, hK_ne⟩ := Function.ne_iff.mp hne_last
  have hK_lt : quasiGreedyExp M r K < Fin.last M := lt_of_le_of_ne (Fin.le_last _) hK_ne
  have hK_uniq : ∀ {f : ℕ → Fin (M + 1)}, toLex f < toLex (quasiGreedyExp M r) →
      piBase q f ≤ 1 - (q ^ (K + 1))⁻¹ := fun {f} hf ↦
    piBase_add_one_lt_of_toLex_lt_quasiGreedyExp hM hK_lt hf
  have hsep_pair : ∀ d ∈ S, ∀ e ∈ S, d ≠ e →
      ∃ n : ℕ, (∀ i < n, d i = e i) ∧
        (2 / q ^ (K + 2)) * (q⁻¹) ^ n ≤ |piBase q d - piBase q e| ∧
        |piBase ρ d - piBase ρ e| ≤ ((M : ℝ) / (ρ - 1)) * (ρ⁻¹) ^ n := by
    have hsep_lt : ∀ d ∈ S, ∀ e ∈ S, toLex d < toLex e →
        ∃ n : ℕ, (∀ i < n, d i = e i) ∧
          (2 / q ^ (K + 2)) * (q⁻¹) ^ n ≤ piBase q e - piBase q d ∧
          |piBase ρ d - piBase ρ e| ≤ ((M : ℝ) / (ρ - 1)) * (ρ⁻¹) ^ n := by
      intro d hd e he hlt
      obtain ⟨n, hpre, hdn_lt⟩ := lexLt_iff.mp hlt
      have hd_code := (mem_univoqueCodeSet_iff_shift hM hr1 hrM.le d).mp (hS hd)
      have he_code := (mem_univoqueCodeSet_iff_shift hM hr1 hrM.le e).mp (hS he)
      have hd_tail := hK_uniq (hd_code.1 n (lt_of_lt_of_le hdn_lt (Fin.le_last _)))
      have he_ref : toLex (shiftSeq^[n + 1] (reflectSeq e)) < toLex (quasiGreedyExp M r) := by
        have hgt := he_code.2 n (lt_of_le_of_lt (Fin.zero_le _) hdn_lt)
        rw [← reflectSeq_shift_iterate]
        nth_rw 1 [← reflectSeq_reflectSeq (quasiGreedyExp M r)]; rwa [toLex_reflectSeq_lt_iff]
      have he_ref_le := hK_uniq he_ref
      rw [← reflectSeq_shift_iterate, piBase_reflect hq1, hqM_val] at he_ref_le
      have hdiff_q : piBase q e - piBase q d =
          (((e n : ℝ) - (d n : ℝ)) +
            (piBase q (shiftSeq^[n + 1] e) - piBase q (shiftSeq^[n + 1] d))) / q ^ (n + 1) := by
        have hd_s := piBase_eq_sum_add_shift hq1 d (n + 1)
        have he_s := piBase_eq_sum_add_shift hq1 e (n + 1)
        rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦
          by rw [hpre i (Finset.mem_range.mp hi)]] at hd_s
        rw [Finset.sum_range_succ] at he_s
        have hq0 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ (by linarith)
        rw [hd_s, he_s]; field_simp [hq0]; ring
      have hed : (1 : ℝ) ≤ (e n : ℝ) - (d n : ℝ) := by
        have : ((d n : ℕ) : ℝ) + 1 ≤ ((e n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hdn_lt
        linarith
      refine ⟨n, hpre, ?_, ?_⟩
      · have hpow_eq : (2 / q ^ (K + 2)) * (q⁻¹) ^ n = (2 / q ^ (K + 1)) / q ^ (n + 1) := by
          rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            pow_succ q (K + 1), pow_succ q n, mul_inv, mul_inv]
          ring
        rw [hdiff_q, hpow_eq]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
        have htwo : (1 : ℝ) + (q ^ (K + 1))⁻¹ - (1 - (q ^ (K + 1))⁻¹) = 2 / q ^ (K + 1) := by
          rw [div_eq_mul_inv]; ring
        linarith
      · have hsum : (∑ i ∈ Finset.range n, (d i : ℝ) / ρ ^ (i + 1)) =
            ∑ i ∈ Finset.range n, (e i : ℝ) / ρ ^ (i + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
        rw [piBase_eq_sum_add_shift hρ d n, piBase_eq_sum_add_shift hρ e n, hsum,
          add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos (pow_pos hρ0 n), div_eq_mul_inv,
          ← inv_pow]
        refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
        · linarith [piBase_nonneg hρ0.le (shiftSeq^[n] d), piBase_le hρ (shiftSeq^[n] e)]
        · linarith [piBase_le hρ (shiftSeq^[n] d), piBase_nonneg hρ0.le (shiftSeq^[n] e)]
    intro d hd e he hne_de
    rcases lt_trichotomy (toLex d) (toLex e) with hlt | heq | hgt
    · obtain ⟨n, hpre, hlb, hub⟩ := hsep_lt d hd e he hlt
      exact ⟨n, hpre, hlb.trans (by rw [abs_sub_comm]; exact le_abs_self _), hub⟩
    · exact (hne_de (toLex.injective heq)).elim
    · obtain ⟨n, hpre, hlb, hub⟩ := hsep_lt e he d hd hgt
      exact ⟨n, fun i hi ↦ (hpre i hi).symm, hlb.trans (le_abs_self _), by rwa [abs_sub_comm]⟩
  classical
  let g (x : ℝ) : ℝ := if hx : ∃ d ∈ S, piBase q d = x then piBase ρ hx.choose else 0
  have hg_eval : ∀ d ∈ S, g (piBase q d) = piBase ρ d := fun d hd ↦ by
    have hx : ∃ d' ∈ S, piBase q d' = piBase q d := ⟨d, hd, rfl⟩
    have huniq : hx.choose = d := (mem_univoqueCodeSet_iff M q d).mp
      (univoqueCodeSet_mono hM hr1 hrM.le le_rfl (hS hd)) hx.choose hx.choose_spec.2
    simp only [g, hx, ↓reduceDIte, huniq]
  have hg_img : g '' (piBase q '' S) = piBase ρ '' S := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, (hg_eval d hd).symm⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨piBase q d, ⟨d, hd, rfl⟩, hg_eval d hd⟩
  let α : ℝ := Real.log ρ / Real.log q
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hα_pos : 0 < α := div_pos hlogρ hlogq
  let c : ℝ := 2 / q ^ (K + 2)
  have hc_pos : 0 < c := div_pos zero_lt_two (pow_pos (by linarith) _)
  let C_real : ℝ := ((M : ℝ) / (ρ - 1)) * c ^ (-α)
  have hC_nn : 0 ≤ C_real :=
    mul_nonneg (div_nonneg hM_pos.le (by linarith)) (Real.rpow_nonneg hc_pos.le _)
  let C : ℝ≥0 := Real.toNNReal C_real
  let r_nn : ℝ≥0 := Real.toNNReal α
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hα_pos
  have hholder : HolderOnWith C r_nn g (piBase q '' S) := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · rcases hx with ⟨d, hd, rfl⟩; rcases hy with ⟨e, he, rfl⟩
      obtain ⟨n, _, hlb, hub⟩ := hsep_pair d hd e he fun h ↦ hxy (congrArg (piBase q) h)
      have hqα : q ^ α = ρ := by
        rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogq.ne', Real.exp_log hρ0]
      have hpow_α : ((q⁻¹) ^ n) ^ α = (ρ⁻¹) ^ n := by
        rw [← Real.rpow_natCast (q⁻¹), ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) α,
          Real.rpow_mul (by positivity), Real.rpow_natCast, Real.inv_rpow (by linarith), hqα]
      have hdist_rpow : (ρ⁻¹) ^ n ≤ c ^ (-α) * |piBase q d - piBase q e| ^ α := by
        have hpow_le : c ^ α * (ρ⁻¹) ^ n ≤ |piBase q d - piBase q e| ^ α := by
          rw [← hpow_α, ← Real.mul_rpow hc_pos.le (by positivity)]
          exact Real.rpow_le_rpow (mul_nonneg hc_pos.le (by positivity)) hlb hα_pos.le
        rw [show (ρ⁻¹) ^ n = c ^ (-α) * (c ^ α * (ρ⁻¹) ^ n) by
          rw [← mul_assoc, ← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero, one_mul]]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hc_pos.le _)
      rw [edist_dist, edist_dist, Real.coe_toNNReal α hα_pos.le,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_pos.le, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal C_real hC_nn, ← ENNReal.ofReal_mul hC_nn, hg_eval d hd, hg_eval e he,
        Real.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal (hub.trans ?_)
      rw [show C_real * |piBase q d - piBase q e| ^ α =
        ((M : ℝ) / (ρ - 1)) * (c ^ (-α) * |piBase q d - piBase q e| ^ α) by dsimp [C_real]; ring]
      exact mul_le_mul_of_nonneg_left hdist_rpow (div_nonneg hM_pos.le (by linarith))
  have hdim_le := hholder.dimH_image_le hr_nn_pos
  rw [hg_img] at hdim_le
  refine hdim_le.trans_eq ?_
  rw [div_eq_mul_inv, mul_comm]; congr 1
  have hinv_eq : (r_nn⁻¹ : ℝ≥0) = Real.toNNReal (Real.log q / Real.log ρ) := by
    ext; simp only [r_nn, NNReal.coe_inv, Real.coe_toNNReal _ hα_pos.le,
      Real.coe_toNNReal _ (div_pos hlogq hlogρ).le, α, inv_div]
  rw [← ENNReal.coe_inv hr_nn_pos.ne', hinv_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (div_pos hlogq hlogρ).le]

private lemma piBase_shift_le_one_of_mem_univoqueCodeSet {M : ℕ} (hM : 0 < M) {s : ℝ}
    (hs1 : 1 < s) (hsM : s ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M s) {n : ℕ} (hn : d n < Fin.last M) :
    piBase s (shiftSeq^[n + 1] d) ≤ 1 := by
  let d' := shiftSeq^[n] d
  have hd'_mem : d' ∈ univoqueCodeSet M s := shiftSeq_iterate_mem_univoqueCodeSet hs1 hd n
  have hd'0 : d' 0 < Fin.last M := by simpa [d', shiftSeq_iterate] using hn
  rw [Function.iterate_succ_apply']
  change piBase s (shiftSeq d') ≤ 1
  by_contra hgt
  push Not at hgt
  obtain ⟨c, -, hc⟩ := surjOn_piBase hs1 hsM
    (⟨by linarith, by linarith [piBase_le hs1 (shiftSeq d')]⟩ :
      piBase s (shiftSeq d') - 1 ∈ Set.Icc 0 ((M : ℝ) / (s - 1)))
  let e : ℕ → Fin (M + 1) := prependWord [d' 0 + 1] c
  have he0 : e 0 = d' 0 + 1 := prependWord_cons_zero _ [] c
  have he_shift : shiftSeq e = c := by rw [shiftSeq_prependWord_cons, prependWord_nil]
  have h1_val : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)
  have he0_real : (e 0 : ℝ) = (d' 0 : ℝ) + 1 := by
    rw [he0]
    exact_mod_cast (show ((d' 0 + 1 : Fin (M + 1)) : ℕ) = (d' 0 : ℕ) + 1 by
      rw [Fin.val_add, h1_val]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hd'0))
  have hpi_eq : piBase s e = piBase s d' := by
    rw [piBase_shift hs1 e, piBase_shift hs1 d', he0_real, he_shift, hc]; ring
  have heq : e = d' := (mem_univoqueCodeSet_iff M s d').mp hd'_mem e hpi_eq
  have h0_eq : (e 0 : ℝ) = (d' 0 : ℝ) := congrArg (fun f : ℕ → Fin (M + 1) ↦ (f 0 : ℝ)) heq
  linarith

/-- For any `1 < s < ρ ≤ M + 1` and `S ⊆ univoqueCodeSet M s`, the base-`(M + 1)` projection of
`S` has Hausdorff dimension at most that of the base-`ρ` projection of `S`. -/
theorem dimH_piBase_add_one_le_of_subset_univoqueCodeSet {M : ℕ} (hM : 0 < M) {s ρ : ℝ}
    (hs1 : 1 < s) (hsρ : s < ρ) (hρM : ρ ≤ (M : ℝ) + 1) {S : Set (ℕ → Fin (M + 1))}
    (hS : S ⊆ univoqueCodeSet M s) :
    dimH (piBase ((M : ℝ) + 1) '' S) ≤ dimH (piBase ρ '' S) := by
  let q : ℝ := (M : ℝ) + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hρ1 : 1 < ρ := hs1.trans hsρ
  have hρ0 : 0 < ρ := by linarith
  have hsM : s ≤ q := hsρ.le.trans hρM
  have hqM_val : (M : ℝ) / (q - 1) = 1 := by simp [q, div_self hM_pos.ne']
  let K : Set (ℕ → Fin (M + 1)) := piBase s ⁻¹' Set.Iic 1
  have hK_compact : IsCompact K := (isClosed_Iic.preimage (continuous_piBase hs1)).isCompact
  have hK_ne : K.Nonempty := ⟨0, by simp [K, piBase_zero]⟩
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne (continuous_piBase hρ1).continuousOn
  have hg₀_lt : piBase ρ g₀ < 1 := by
    by_cases hg0 : g₀ = 0
    · simp [hg0, piBase_zero]
    · exact (strictAntiOn_piBase_base hg0 hs1 hρ1 hsρ).trans_le hg₀_mem
  let δ : ℝ := 1 - piBase ρ g₀
  have hδ_pos : 0 < δ := sub_pos.mpr hg₀_lt
  have hK_bound : ∀ g ∈ K, piBase ρ g ≤ 1 - δ := fun g hg ↦ by
    have hle : piBase ρ g ≤ piBase ρ g₀ := hg₀_max hg
    dsimp [δ]; linarith
  have hsep_lt : ∀ d ∈ S, ∀ e ∈ S, toLex d < toLex e →
      |piBase q d - piBase q e| ≤ (ρ / δ) * (piBase ρ e - piBase ρ d) := by
    intro d hd e he hlt
    obtain ⟨n, hpre, hdn_lt⟩ := lexLt_iff.mp hlt
    have hd_K : shiftSeq^[n + 1] d ∈ K :=
      piBase_shift_le_one_of_mem_univoqueCodeSet hM hs1 hsM (hS hd)
        (lt_of_lt_of_le hdn_lt (Fin.le_last _))
    have hd_ρ : piBase ρ (shiftSeq^[n + 1] d) ≤ 1 - δ := hK_bound _ hd_K
    have he_ρ : 0 ≤ piBase ρ (shiftSeq^[n + 1] e) := piBase_nonneg hρ0.le _
    have hed : (1 : ℝ) ≤ (e n : ℝ) - (d n : ℝ) := by
      have : ((d n : ℕ) : ℝ) + 1 ≤ ((e n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hdn_lt
      linarith
    have hdiff_ρ : (δ / ρ) * (ρ ^ n)⁻¹ ≤ piBase ρ e - piBase ρ d := by
      have hd_s := piBase_eq_sum_add_shift hρ1 d (n + 1)
      have he_s := piBase_eq_sum_add_shift hρ1 e (n + 1)
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦
        by rw [hpre i (Finset.mem_range.mp hi)]] at hd_s
      rw [Finset.sum_range_succ] at he_s
      have hρ_pow_ne : ρ ^ (n + 1) ≠ 0 := pow_ne_zero _ hρ0.ne'
      have hdiff_eq : piBase ρ e - piBase ρ d =
          (((e n : ℝ) - (d n : ℝ)) +
            (piBase ρ (shiftSeq^[n + 1] e) - piBase ρ (shiftSeq^[n + 1] d))) / ρ ^ (n + 1) := by
        rw [hd_s, he_s]; field_simp [hρ_pow_ne]; ring
      have hlhs : (δ / ρ) * (ρ ^ n)⁻¹ = δ / ρ ^ (n + 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ ρ n, mul_inv]; ring
      rw [hdiff_eq, hlhs]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hρ0.le _)
    have hdiff_q : |piBase q d - piBase q e| ≤ (ρ ^ n)⁻¹ := by
      have hsum : (∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1)) =
          ∑ i ∈ Finset.range n, (e i : ℝ) / q ^ (i + 1) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
      have hq_le : |piBase q d - piBase q e| ≤ (q ^ n)⁻¹ := by
        rw [piBase_eq_sum_add_shift hq1 d n, piBase_eq_sum_add_shift hq1 e n, hsum,
          add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos (pow_pos hq0 n),
          div_eq_mul_inv]
        refine mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [piBase_nonneg hq0.le (shiftSeq^[n] d), hqM_val ▸ piBase_le hq1 (shiftSeq^[n] e)]
        · linarith [hqM_val ▸ piBase_le hq1 (shiftSeq^[n] d), piBase_nonneg hq0.le (shiftSeq^[n] e)]
      exact hq_le.trans (inv_anti₀ (pow_pos hρ0 n) (pow_le_pow_left₀ hρ0.le hρM n))
    refine hdiff_q.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hdiff_ρ (div_nonneg hρ0.le hδ_pos.le)
    have hcancel : (ρ / δ) * ((δ / ρ) * (ρ ^ n)⁻¹) = (ρ ^ n)⁻¹ := by
      field_simp [hρ0.ne', hδ_pos.ne']
    rwa [hcancel] at hmul
  have hlip_pair : ∀ d ∈ S, ∀ e ∈ S,
      |piBase q d - piBase q e| ≤ (ρ / δ) * |piBase ρ d - piBase ρ e| := by
    intro d hd e he
    rcases lt_trichotomy (toLex d) (toLex e) with hlt | heq | hgt
    · exact (hsep_lt d hd e he hlt).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm]; exact le_abs_self _) (by positivity))
    · rw [toLex.injective heq]; simp
    · rw [abs_sub_comm (piBase q d)]
      exact (hsep_lt e he d hd hgt).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  classical
  let Φ (y : ℝ) : ℝ := if hy : ∃ d ∈ S, piBase ρ d = y then piBase q hy.choose else 0
  have hΦ_eval : ∀ d ∈ S, Φ (piBase ρ d) = piBase q d := fun d hd ↦ by
    have hy : ∃ d' ∈ S, piBase ρ d' = piBase ρ d := ⟨d, hd, rfl⟩
    have huniq : hy.choose = d := (mem_univoqueCodeSet_iff M ρ d).mp
      (univoqueCodeSet_mono hM hs1 hsρ.le hρM (hS hd)) hy.choose hy.choose_spec.2
    simp only [Φ, hy, ↓reduceDIte, huniq]
  have hΦ_img : Φ '' (piBase ρ '' S) = piBase q '' S := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, (hΦ_eval d hd).symm⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨piBase ρ d, ⟨d, hd, rfl⟩, hΦ_eval d hd⟩
  let L_nn : ℝ≥0 := Real.toNNReal (ρ / δ)
  have hLip : LipschitzOnWith L_nn Φ (piBase ρ '' S) := by
    intro x hx y hy
    rcases hx with ⟨d, hd, rfl⟩; rcases hy with ⟨e, he, rfl⟩
    rw [edist_dist, edist_dist, hΦ_eval d hd, hΦ_eval e he, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hlip_pair d hd e he)
  rw [← hΦ_img]
  exact hLip.dimH_image_le

end ProjectionBounds

/-! ### Kong–Li–Dekking Zero-Dimension Theorem -/

section KongLiDekking

private def EventuallyConstant (M : ℕ) : Set (ℕ → Fin (M + 1)) :=
  {d | ∃ (u : ℕ) (a : Fin (M + 1)), ∀ n ≥ u, d n = a}

private lemma countable_eventuallyConstant (M : ℕ) : (EventuallyConstant M).Countable := by
  let f : List (Fin (M + 1)) × Fin (M + 1) → ℕ → Fin (M + 1) :=
    fun p ↦ prependWord p.1 fun _ ↦ p.2
  refine (Set.countable_range f).mono ?_
  rintro d ⟨u, a, hu⟩
  refine ⟨(List.ofFn fun i : Fin u ↦ d i, a), ?_⟩
  funext n; dsimp only [f]
  by_cases hn : n < u
  · rw [prependWord_of_lt _ _ (by rw [List.length_ofFn]; exact hn)]; simp
  · rw [prependWord_of_le _ _ (by rw [List.length_ofFn]; omega), hu n (by omega)]

private lemma exists_next_ne {M : ℕ} {d : ℕ → Fin (M + 1)}
    {a : Fin (M + 1)} (hex_a : ∀ N, ∃ n ≥ N, d n ≠ a) {v : ℕ} (hv : d v = a) :
    ∃ u ≥ v + 1, d (u - 1) = a ∧ d u ≠ a := by
  have hex_w : ∃ w, d (v + 1 + w) ≠ a := by
    obtain ⟨z, _, hz⟩ := hex_a (v + 1)
    exact ⟨z - (v + 1), by rwa [show v + 1 + (z - (v + 1)) = z by omega]⟩
  classical
  let w := Nat.find hex_w
  refine ⟨v + 1 + w, by omega, ?_, Nat.find_spec hex_w⟩
  rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
  · simp [hw0, hv]
  · have hmin := not_not.mp (Nat.find_min hex_w (Nat.sub_lt hw_pos zero_lt_one))
    rwa [show v + 1 + (w - 1) = v + 1 + w - 1 by omega] at hmin

private lemma komornik_cascade_of_prev_and_eq {M : ℕ} (hM : 0 < M) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M (komornikLoretiConst M)) {u : ℕ} (hu : 1 ≤ u)
    (hprev : d (u - 1) < Fin.last M)
    (hcur : d u = gtmLimit (komornikLoretiBlock M) 0) :
    IsCascadeSeq (komornikLoretiBlock M) (shiftSeq^[u] d) := by
  let t := komornikLoretiBlock M
  have ht : IsAdmissibleBlock t := isAdmissibleBlock_komornikLoretiBlock hM
  have hq1 : 1 < komornikLoretiConst M := one_lt_komornikLoretiConst hM
  have hqM : komornikLoretiConst M ≤ (M : ℝ) + 1 := (komornikLoretiConst_lt_add_one hM).le
  have he_mem : shiftSeq^[u] d ∈ univoqueCodeSet M (univoqueComponentRight M t) := by
    rw [univoqueComponentRight_eq_komornikLoretiConst hM]
    exact shiftSeq_iterate_mem_univoqueCodeSet hq1 hd u
  have hd_code := (mem_univoqueCodeSet_iff_shift hM hq1 hqM d).mp hd
  rw [komornikLoretiConst_quasiGreedyExp hM] at hd_code
  have hle : toLex (shiftSeq^[u] d) ≤ toLex (gtmLimit t) := by
    have hlt := (hd_code.1 (u - 1) hprev).le
    rwa [Nat.sub_add_cancel hu] at hlt
  have h0 : List.ofFn (fun j : Fin t.length ↦ shiftSeq^[u] d j) = gtmPrefix t 0 := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj0 : j = 0 := by
      have : j < t.length := by simpa using hj
      rw [komornikLoretiBlock_length] at this
      omega
    subst hj0
    rw [List.getElem_ofFn, shiftSeq_iterate, zero_add, hcur]
    have hp := congrFun (gtmLimit_eq_prependWord_gtmPrefix ht.ne_nil 0) 0
    rwa [prependWord_of_lt _ _ (by simp [t, komornikLoretiBlock_length])] at hp
  exact isCascadeSeq_of_mem_univoqueCodeSet_univoqueComponentRight hM ht he_mem h0 hle

private lemma komornik_cascade_of_step {M : ℕ} (hM : 0 < M) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M (komornikLoretiConst M)) {u : ℕ} (hu : 1 ≤ u)
    (h : (d (u - 1) < Fin.last M ∧ d u = gtmLimit (komornikLoretiBlock M) 0) ∨
      (0 < d (u - 1) ∧ d u = Fin.rev (gtmLimit (komornikLoretiBlock M) 0))) :
    IsCascadeSeq (komornikLoretiBlock M) (shiftSeq^[u] d) := by
  rcases h with ⟨hprev, hcur⟩ | ⟨hprev, hcur⟩
  · exact komornik_cascade_of_prev_and_eq hM hd hu hprev hcur
  · have hq1 := one_lt_komornikLoretiConst hM
    have hd_ref := reflectSeq_mem_univoqueCodeSet hq1 hd
    have hprev_ref : reflectSeq d (u - 1) < Fin.last M := by
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last]
      have : 0 < (d (u - 1) : ℕ) := hprev
      omega
    have hcur_ref : reflectSeq d u = gtmLimit (komornikLoretiBlock M) 0 := by
      rw [reflectSeq_apply, hcur, Fin.rev_rev]
    have hcas_ref := komornik_cascade_of_prev_and_eq hM hd_ref hu hprev_ref hcur_ref
    rw [← reflectSeq_shift_iterate] at hcas_ref
    simpa [reflectSeq_reflectSeq] using hcas_ref.reflectSeq

private lemma komornikLoretiBlock_shift_cascade {M : ℕ} (hM : 0 < M) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M (komornikLoretiConst M)) (hnc : d ∉ EventuallyConstant M) :
    ∃ u : ℕ, IsCascadeSeq (komornikLoretiBlock M) (shiftSeq^[u] d) := by
  let α := gtmLimit (komornikLoretiBlock M)
  have hα0 : (α 0 : ℕ) = M / 2 + 1 := komornikLoretiLimit_zero hM
  have hd_code := (mem_univoqueCodeSet_iff_shift hM (one_lt_komornikLoretiConst hM)
    (komornikLoretiConst_lt_add_one hM).le d).mp hd
  rw [komornikLoretiConst_quasiGreedyExp hM] at hd_code
  have hex_ne : ∀ (a : Fin (M + 1)) (N : ℕ), ∃ n ≥ N, d n ≠ a := fun a N ↦ by
    by_contra hnone; push Not at hnone; exact hnc ⟨N, a, hnone⟩
  have hle0 : ∀ {x y : ℕ → Fin (M + 1)}, toLex x < toLex y → x 0 ≤ y 0 := fun h ↦
    Pi.apply_le_of_toLex h.le (i := 0) fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim
  have hband_step : ∀ j, 0 < d j → d j < Fin.last M →
      Fin.rev (α 0) ≤ d (j + 1) ∧ d (j + 1) ≤ α 0 := fun j hj0 hjM ↦ by
    have h1 := hle0 (hd_code.2 j hj0)
    have h2 := hle0 (hd_code.1 j hjM)
    simp only [shiftSeq_iterate, zero_add, reflectSeq_apply] at h1 h2
    exact ⟨h1, h2⟩
  by_cases hex_mid : ∃ u₀, 0 < d u₀ ∧ d u₀ < Fin.last M
  · obtain ⟨u₀, hu₀_pos, hu₀_lt⟩ := hex_mid
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hM_eq : M = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      let mid : Fin (M + 1) := ⟨k, by omega⟩
      have hmid_pos : 0 < mid := by rw [Fin.lt_def, Fin.val_zero]; exact hk_pos
      have hmid_lt : mid < Fin.last M := by rw [Fin.lt_def, Fin.val_last]; dsimp [mid]; omega
      have hrev_val : (Fin.rev (α 0) : ℕ) = k - 1 := by rw [Fin.val_rev, hα0, hM_eq]; omega
      have hα_val : (α 0 : ℕ) = k + 1 := by rw [hα0, hM_eq]; omega
      by_cases h_eq_mid : d (u₀ + 1) = mid
      · obtain ⟨u, hu_ge, hu_prev, hu_ne⟩ := exists_next_ne (hex_ne mid) h_eq_mid
        have hb := hband_step (u - 1) (hu_prev ▸ hmid_pos) (hu_prev ▸ hmid_lt)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hb
        have hdu_bounds : k - 1 ≤ (d u : ℕ) ∧ (d u : ℕ) ≤ k + 1 :=
          ⟨hrev_val ▸ hb.1, hα_val ▸ hb.2⟩
        have hdu_ne : (d u : ℕ) ≠ k := Fin.val_ne_of_ne hu_ne
        refine ⟨u, komornik_cascade_of_step hM hd (by omega) ?_⟩
        rcases (by omega : (d u : ℕ) = k + 1 ∨ (d u : ℕ) = k - 1) with h | h
        · exact Or.inl ⟨hu_prev ▸ hmid_lt, Fin.ext (h.trans hα_val.symm)⟩
        · exact Or.inr ⟨hu_prev ▸ hmid_pos, Fin.ext (h.trans hrev_val.symm)⟩
      · have hb := hband_step u₀ hu₀_pos hu₀_lt
        have hdu_bounds : k - 1 ≤ (d (u₀ + 1) : ℕ) ∧ (d (u₀ + 1) : ℕ) ≤ k + 1 :=
          ⟨hrev_val ▸ hb.1, hα_val ▸ hb.2⟩
        have hdu_ne : (d (u₀ + 1) : ℕ) ≠ k := Fin.val_ne_of_ne h_eq_mid
        refine ⟨u₀ + 1, komornik_cascade_of_step hM hd (by omega) ?_⟩
        rcases (by omega : (d (u₀ + 1) : ℕ) = k + 1 ∨ (d (u₀ + 1) : ℕ) = k - 1) with h | h
        · exact Or.inl ⟨hu₀_lt, Fin.ext (h.trans hα_val.symm)⟩
        · exact Or.inr ⟨hu₀_pos, Fin.ext (h.trans hrev_val.symm)⟩
    · have hb := hband_step u₀ hu₀_pos hu₀_lt
      have hrev_val : (Fin.rev (α 0) : ℕ) = k := by rw [Fin.val_rev, hα0, hk]; omega
      have hα_val : (α 0 : ℕ) = k + 1 := by rw [hα0, hk]; omega
      have hdu_bounds : k ≤ (d (u₀ + 1) : ℕ) ∧ (d (u₀ + 1) : ℕ) ≤ k + 1 :=
        ⟨hrev_val ▸ hb.1, hα_val ▸ hb.2⟩
      refine ⟨u₀ + 1, komornik_cascade_of_step hM hd (by omega) ?_⟩
      rcases (by omega : (d (u₀ + 1) : ℕ) = k + 1 ∨ (d (u₀ + 1) : ℕ) = k) with h | h
      · exact Or.inl ⟨hu₀_lt, Fin.ext (h.trans hα_val.symm)⟩
      · exact Or.inr ⟨hu₀_pos, Fin.ext (h.trans hrev_val.symm)⟩
  · push Not at hex_mid
    obtain ⟨v, _, hv_ne⟩ := hex_ne (Fin.last M) 0
    have hv0 : d v = 0 := by
      by_contra hne0
      exact absurd (hex_mid v (Fin.pos_iff_ne_zero.mpr hne0))
        (not_le_of_gt (lt_of_le_of_ne (Fin.le_last _) hv_ne))
    obtain ⟨u, hu_ge, hu_prev, hu_nz⟩ := exists_next_ne (hex_ne 0) hv0
    have hprev_lt : d (u - 1) < Fin.last M := by
      rw [hu_prev, Fin.lt_def, Fin.val_zero, Fin.val_last]; exact hM
    have hdu_last : d u = Fin.last M :=
      le_antisymm (Fin.le_last _) (hex_mid u (Fin.pos_iff_ne_zero.mpr hu_nz))
    have hle_α0 : d u ≤ α 0 := by
      have hlt := hd_code.1 (u - 1) hprev_lt
      simpa [shiftSeq_iterate, Nat.sub_add_cancel (by omega : 1 ≤ u), α] using hle0 hlt
    have hdu_eq : d u = α 0 := le_antisymm hle_α0 (hdu_last ▸ Fin.le_last (α 0))
    exact ⟨u, komornik_cascade_of_prev_and_eq hM hd (by omega) hprev_lt hdu_eq⟩

/-- **Kong–Li–Dekking theorem at the Komornik–Loreti constant**: the base-`(M + 1)` projection of
`univoqueCodeSet M (komornikLoretiConst M)` has Hausdorff dimension `0`. -/
theorem dimH_piBase_univoqueCodeSet_komornikLoretiConst {M : ℕ} (hM : 0 < M) :
    dimH (piBase ((M : ℝ) + 1) '' univoqueCodeSet M (komornikLoretiConst M)) = 0 := by
  let q : ℝ := (M : ℝ) + 1
  let S_cas : Set (ℕ → Fin (M + 1)) :=
    {d | ∃ u : ℕ, IsCascadeSeq (komornikLoretiBlock M) (shiftSeq^[u] d)}
  have hsub : piBase q '' univoqueCodeSet M (komornikLoretiConst M) ⊆
      (piBase q '' EventuallyConstant M) ∪ (piBase q '' S_cas) := by
    rintro x ⟨d, hd, rfl⟩
    by_cases hnc : d ∈ EventuallyConstant M
    · exact Or.inl ⟨d, hnc, rfl⟩
    · exact Or.inr ⟨d, komornikLoretiBlock_shift_cascade hM hd hnc, rfl⟩
  have hdim_ec : dimH (piBase q '' EventuallyConstant M) = 0 :=
    ((countable_eventuallyConstant M).image (piBase q)).dimH_zero
  have hdim_cas : dimH (piBase q '' S_cas) = 0 :=
    dimH_piBase_exists_shift_isCascadeSeq hM (isAdmissibleBlock_komornikLoretiBlock hM)
  exact nonpos_iff_eq_zero.mp
    ((dimH_mono hsub).trans_eq ((dimH_union _ _).trans (by simp [hdim_ec, hdim_cas])))

/-- **Kong–Li–Dekking theorem below the Komornik–Loreti constant**: for every
`1 < r < komornikLoretiConst M`, the base-`(M + 1)` projection of `univoqueCodeSet M r` has
Hausdorff dimension `0`. -/
theorem dimH_piBase_univoqueCodeSet_of_lt_komornikLoretiConst {M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr1 : 1 < r) (hrq : r < komornikLoretiConst M) :
    dimH (piBase ((M : ℝ) + 1) '' univoqueCodeSet M r) = 0 :=
  nonpos_iff_eq_zero.mp ((dimH_mono (Set.image_mono (univoqueCodeSet_mono hM hr1 hrq.le
    (komornikLoretiConst_lt_add_one hM).le))).trans_eq
    (dimH_piBase_univoqueCodeSet_komornikLoretiConst hM))

/-- The real univoque set `univoqueSet M (komornikLoretiConst M)` at the Komornik–Loreti constant
has Hausdorff dimension `0`. -/
theorem dimH_univoqueSet_komornikLoretiConst {M : ℕ} (hM : 0 < M) :
    dimH (univoqueSet M (komornikLoretiConst M)) = 0 := by
  rw [← piBase_image_univoqueCodeSet]
  have hle := dimH_piBase_le_of_subset_univoqueCodeSet hM (one_lt_komornikLoretiConst hM)
    (komornikLoretiConst_lt_add_one hM) (one_lt_komornikLoretiConst hM) Set.Subset.rfl
  rw [dimH_piBase_univoqueCodeSet_komornikLoretiConst hM, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- For every `1 < r < komornikLoretiConst M`, the real univoque set `univoqueSet M r` has
Hausdorff dimension `0`. -/
theorem dimH_univoqueSet_of_lt_komornikLoretiConst {M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr1 : 1 < r) (hrq : r < komornikLoretiConst M) :
    dimH (univoqueSet M r) = 0 := by
  rw [← piBase_image_univoqueCodeSet]
  have hle := dimH_piBase_le_of_subset_univoqueCodeSet hM hr1
    (hrq.trans (komornikLoretiConst_lt_add_one hM)) hr1 Set.Subset.rfl
  rw [dimH_piBase_univoqueCodeSet_of_lt_komornikLoretiConst hM hr1 hrq, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

end KongLiDekking

end PaperLib.Real.BetaExpansion
