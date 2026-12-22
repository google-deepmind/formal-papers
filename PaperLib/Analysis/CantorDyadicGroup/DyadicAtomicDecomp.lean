module

public import PaperLib.Analysis.CantorDyadicGroup.DyadicHardy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weisz's Dyadic Atomic Decomposition and Atomic Criterion on the Cantor Dyadic Group

Proves Weisz's dyadic atomic decomposition for the martingale Hardy spaces `H_p(G)` (`0 < p ≤ 1`)
on `CantorDyadicGroup` via stopped dyadic martingales and dyadic level merging, together with
Weisz's atomic boundedness criterion for sublinear operators from `H_p(G)` into `L^p(G, haar)`.

## Main declarations

* `CantorDyadicGroup.exists_dyadicHardyAtom_decomp`: every dyadic martingale `F ∈ H_p(G)`
  (`0 < p ≤ 1`) decomposes as `F_n = ∑_{k=0}^∞ c_k S_{2^n}(a_k)` into dyadic `p`-atoms `(a_k)`
  with `∑_k |c_k|^p ≤ (2 * 9^p / (1 - 2^{-p})) ‖F‖_{H_p}^p`.
* `CantorDyadicGroup.lintegral_rpow_le_of_isDyadicHardyAtom`: Weisz's atomic boundedness criterion
  for sublinear operators `T` on `H_p(G)` (`0 < p ≤ 1`).

## References

* F. Weisz, *Martingale Hardy Spaces and their Applications in Fourier Analysis*, Lecture Notes
  in Mathematics 1568, Springer, 1994, Chapter 2, Theorem 2.1.
* F. Weisz, *Summability of Multi-Dimensional Fourier Series and Hardy Spaces*, Kluwer Academic
  Publishers, 2002, Chapter 2, Theorem 2.1.
* P. Simon, *Cesàro summability with respect to two-parameter Walsh systems*, Ann. Univ. Sci.
  Budapest. Eötvös Sect. Math. 43 (2000), 1–16.
* L.-E. Persson, G. Tephnadze, and F. Weisz, *Martingale Hardy Spaces and Summability of
  One-Dimensional Vilenkin–Fourier Series*, Birkhäuser, 2022.
* Davit Baramidze, Lars-Erik Persson, George Tephnadze, *Some new restricted maximal operators
  of Fejér means of Walsh-Fourier series in the space $H_{1/2}$*, arXiv:2302.12997 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private def dyadicFlipCoord (r : ℕ) : CantorDyadicGroup := ofSeq fun i ↦ if i = r then 1 else 0

private theorem dyadicCoset_mem_symm {n : ℕ} {x y : CantorDyadicGroup}
    (hy : y ∈ dyadicCoset n x) : x ∈ dyadicCoset n y :=
  dyadicCoset_eq_iff.mp (dyadicCoset_eq_iff.mpr hy).symm

private theorem disjoint_dyadicCoset_succ (r : ℕ) (z : CantorDyadicGroup) :
    Disjoint (dyadicCoset (r + 1) z) (dyadicCoset (r + 1) (z + dyadicFlipCoord r)) := by
  rw [disjoint_left]; intro y hy0 hy1
  have h0 := mem_dyadicCoset_iff.mp hy0 r (Nat.lt_succ_self r)
  have h1 := mem_dyadicCoset_iff.mp hy1 r (Nat.lt_succ_self r)
  simp only [add_apply, dyadicFlipCoord, ofSeq_apply, ↓reduceIte, h0] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrArg (fun a : ZMod 2 ↦ a - z r) h1.symm)

private theorem dyadicCoset_eq_union_succ (r : ℕ) (z : CantorDyadicGroup) :
    dyadicCoset r z = dyadicCoset (r + 1) z ∪ dyadicCoset (r + 1) (z + dyadicFlipCoord r) := by
  ext y; simp only [mem_dyadicCoset_iff, mem_union, add_apply, dyadicFlipCoord, ofSeq_apply]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases zmod2_cases (y r - z r) with hr | hr
    · refine Or.inl fun i hi ↦ ?_
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact sub_eq_zero.mp hr
      · exact hy i hlt
    · refine Or.inr fun i hi ↦ ?_
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · simp only [↓reduceIte]; simpa [add_comm] using congrArg (· + z i) hr
      · simp only [hlt.ne, ↓reduceIte, add_zero]; exact hy i hlt
  · rintro (hy | hy) i hi
    · exact hy i (Nat.lt_succ_of_lt hi)
    · simpa [hi.ne] using hy i (Nat.lt_succ_of_lt hi)

private theorem setIntegral_dyadicCoset_eq_sum_succ {g : CantorDyadicGroup → ℝ}
    (hg : Integrable g haar) (r : ℕ) (z : CantorDyadicGroup) :
    ∫ y in dyadicCoset r z, g y ∂haar = (∫ y in dyadicCoset (r + 1) z, g y ∂haar) +
      ∫ y in dyadicCoset (r + 1) (z + dyadicFlipCoord r), g y ∂haar := by
  rw [dyadicCoset_eq_union_succ r z, setIntegral_union (disjoint_dyadicCoset_succ r z)
    (measurableSet_dyadicCoset _ _) hg.integrableOn hg.integrableOn]

private theorem setIntegral_dyadicCoset_of_isCosetConst {m : ℕ} {g : CantorDyadicGroup → ℝ}
    (hg : IsCosetConst m g) (x : CantorDyadicGroup) :
    ∫ y in dyadicCoset m x, g y ∂haar = (2 : ℝ)⁻¹ ^ m * g x := by
  rw [setIntegral_congr_fun (measurableSet_dyadicCoset m x) (fun _ hy ↦ hg hy),
    setIntegral_const, smul_eq_mul, haarReal_dyadicCoset]

private theorem integrable_mul_walsh_of_integrable {g : CantorDyadicGroup → ℝ}
    (hg : Integrable g haar) (k : ℕ) : Integrable (fun y ↦ g y * walsh k y) haar := by
  simpa [mul_comm] using hg.bdd_mul (c := 1) (measurable_walsh k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private theorem lt_two_pow_min_log_succ {k m : ℕ} (hkm : k < 2 ^ m) :
    k < 2 ^ min (Nat.log 2 k + 1) m := by
  rcases le_total (Nat.log 2 k + 1) m with h | h
  · rw [min_eq_left h]; exact Nat.lt_pow_succ_log_self (by decide) k
  · rw [min_eq_right h]; exact hkm

private theorem walshPartialSum_two_pow_eq_two_pow_mul_setIntegral {f : CantorDyadicGroup → ℝ}
    (hf : Integrable f haar) (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ n) f x = (2 : ℝ) ^ n * ∫ t in dyadicCoset n x, f t ∂haar := by
  rw [walshPartialSum_eq_integral hf (2 ^ n) x]
  have hker : ∀ t, f t * dirichletKernel (2 ^ n) (x + t) =
      (dyadicCoset n x).indicator (fun s ↦ (2 : ℝ) ^ n * f s) t := fun t ↦ by
    rw [dirichletKernel_two_pow]
    have hmem : x + t ∈ dyadicSubgroup n ↔ t ∈ dyadicCoset n x := by
      rw [mem_dyadicSubgroup_iff, mem_dyadicCoset_iff]; refine forall₂_congr fun i _ ↦ ?_
      rw [add_apply]
      rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (t i) with ht | ht <;>
        simp [hx, ht, show (1 : ZMod 2) + 1 = 0 by decide]
    by_cases ht : t ∈ dyadicCoset n x
    · simp [ht, hmem.mpr ht, mul_comm]
    · rw [indicator_of_notMem ht, ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) ht, mul_zero]
  simp_rw [hker]; rw [integral_indicator (measurableSet_dyadicCoset n x), integral_const_mul]

private theorem walshPartialSum_two_pow_const_one (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ n) (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [walshPartialSum_def]
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      walshCoeff (fun _ ↦ (1 : ℝ)) k * walsh k x = if k = 0 then 1 else 0 := fun k _ ↦ by
    rw [walshCoeff_const]; split_ifs with hk <;> simp [hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.two_pow_pos n)) h]

private theorem setIntegral_dyadicCoset_atom_eq_zero {M n : ℕ} (hnm : n < M)
    {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0) (x : CantorDyadicGroup) :
    ∫ t in dyadicCoset n x, a t ∂haar = 0 := by
  have hsub : dyadicCoset M x₀ ⊆ dyadicCoset n x₀ := dyadicCoset_antitone x₀ hnm.le
  rcases disjoint_or_eq_dyadicCoset n x x₀ with hdisj | heq
  · rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x)
      (fun t ht ↦ hsupp t fun htM ↦ disjoint_left.mp hdisj ht (hsub htM))]; simp
  · rw [heq]
    have hdiff := setIntegral_sdiff (measurableSet_dyadicCoset M x₀) ha_int.integrableOn hsub
    rw [setIntegral_congr_fun ((measurableSet_dyadicCoset n x₀).diff
      (measurableSet_dyadicCoset M x₀)) (fun t ht ↦ hsupp t ht.2)] at hdiff
    simp only [integral_zero, hmean, sub_zero] at hdiff; linarith

private theorem abs_walshPartialSum_two_pow_atom_le {M : ℕ}
    {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0)
    {B : ℝ} (hbdd : ∀ x, |a x| ≤ B) (n : ℕ) (x : CantorDyadicGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ B := by
  rcases lt_or_ge n M with hnm | _
  · rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x,
      setIntegral_dyadicCoset_atom_eq_zero hnm ha_int hsupp hmean x, mul_zero, abs_zero]
    exact (abs_nonneg (a x)).trans (hbdd x)
  · rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x, abs_mul,
      abs_of_pos (by positivity)]
    have hle : |∫ t in dyadicCoset n x, a t ∂haar| ≤ B * haar.real (dyadicCoset n x) :=
      abs_integral_le_integral_abs.trans ((setIntegral_mono_on ha_int.integrableOn.abs
        (integrableOn_const (hs := measure_ne_top haar _)) (measurableSet_dyadicCoset n x)
        fun t _ ↦ hbdd t).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [haarReal_dyadicCoset, ← mul_assoc, mul_comm ((2 : ℝ) ^ n) B, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

private theorem abs_walshPartialSum_two_pow_atom_le_two_pow_div {p : ℝ} (hp : 0 < p)
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom p a) (n : ℕ) (x : CantorDyadicGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ (2 : ℝ) ^ ((n : ℝ) / p) := by
  have ha_int : Integrable a haar := ha.integrable
  rcases ha with rfl | ⟨M, x₀, _, hsupp, hmean, hbdd⟩
  · rw [walshPartialSum_two_pow_const_one, abs_one]
    exact Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg n) hp.le)
  · rcases lt_or_ge n M with hnm | hMn
    · rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x,
        setIntegral_dyadicCoset_atom_eq_zero hnm ha_int hsupp hmean x, mul_zero, abs_zero]
      positivity
    · exact (abs_walshPartialSum_two_pow_atom_le ha_int hsupp hmean hbdd n x).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hMn) hp.le))

private theorem summable_abs_of_summable_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {c : ι → ℝ} (hc : Summable (fun k ↦ |c k| ^ p)) : Summable (fun k ↦ |c k|) := by
  refine Summable.of_norm_bounded_eventually (g := fun k ↦ |c k| ^ p) hc ?_
  filter_upwards [hc.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_eq_abs, abs_abs]
  have hle1 : |c k| ≤ 1 := by by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hp0]
  simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle1 hp0.le hp1

private theorem integral_sq_finset_walsh_sum (γ : ℕ → ℝ) (s : Finset ℕ) :
    ∫ x, (∑ k ∈ s, γ k * walsh k x) ^ 2 ∂haar = ∑ k ∈ s, γ k ^ 2 := by
  have hint_term : ∀ k ∈ s, ∀ j ∈ s,
      Integrable (fun x ↦ (γ k * γ j) * (walsh k x * walsh j x)) haar := fun k _ j _ ↦
    (integrable_mul_walsh_of_integrable (integrable_walsh k) j).const_mul _
  have hexp : (fun x ↦ (∑ k ∈ s, γ k * walsh k x) ^ 2) =
      fun x ↦ ∑ k ∈ s, ∑ j ∈ s, (γ k * γ j) * (walsh k x * walsh j x) := funext fun x ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun j hj ↦ hint_term k hk j hj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint_term k hk j hj]
  have hinner : ∀ j ∈ s,
      ∫ x, (γ k * γ j) * (walsh k x * walsh j x) ∂haar =
        if j = k then γ k ^ 2 else 0 := fun j _ ↦ by
    rw [integral_const_mul, integral_walsh_mul_walsh]
    by_cases hjk : j = k
    · subst hjk; simp [sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hk h]

private theorem exists_measurable_of_bdd_martingale {g : ℕ → CantorDyadicGroup → ℝ}
    (hg : IsDyadicMartingale g) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ n x, |g n x| ≤ B)
    {I : Set CantorDyadicGroup} (hI : MeasurableSet I) (hsupp : ∀ n, ∀ x ∉ I, g n x = 0) :
    ∃ f : CantorDyadicGroup → ℝ, Measurable f ∧ (∀ x ∉ I, f x = 0) ∧ (∀ x, |f x| ≤ B) ∧
      (∀ n x, walshPartialSum (2 ^ n) f x = g n x) := by
  let γ : ℕ → ℝ := martingaleWalshCoeff g
  have hmem : ∀ n, MemLp (g n) 2 haar := fun n ↦
    MemLp.of_bound (hg.isCosetConst n).measurable.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd n x)
  have hsum_sq : Summable (fun k ↦ γ k ^ 2) := by
    refine summable_of_sum_range_le (c := B ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
      (fun _ _ _ ↦ sq_nonneg _)).trans ?_
    rw [← integral_sq_finset_walsh_sum γ (Finset.range (2 ^ N))]
    have heq : (fun x ↦ (∑ k ∈ Finset.range (2 ^ N), γ k * walsh k x) ^ 2) = fun x ↦ g N x ^ 2 :=
      funext fun x ↦ by rw [← martingalePartialSum_def, hg.martingalePartialSum_two_pow_eq N x]
    rw [heq]
    exact (integral_mono_ae (hmem N).integrable_sq (integrable_const (B ^ 2))
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [← sq_abs]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hbdd N x))).trans_eq (by simp)
  let u : ℕ → Lp ℝ 2 haar := fun n ↦ (hmem n).toLp (g n)
  have hnorm_sq : ∀ w : Lp ℝ 2 haar, ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂haar := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  have hdiff_sq : ∀ {m n : ℕ} (hmn : m ≤ n),
      ‖u n - u m‖ ^ 2 = ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ n), γ k ^ 2 := fun {m n} hmn ↦ by
    rw [hnorm_sq]
    have hae : (fun x ↦ ((u n - u m) x) ^ 2) =ᵐ[haar]
        fun x ↦ (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ n), γ k * walsh k x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (u n) (u m), (hmem n).coeFn_toLp, (hmem m).coeFn_toLp]
        with x hsub hn hm
      simp only [hsub, Pi.sub_apply]; rw [hn, hm]
      have h1 := hg.martingalePartialSum_two_pow_eq n x
      have h2 := hg.martingalePartialSum_two_pow_eq m x
      rw [martingalePartialSum_def] at h1 h2
      rw [← h1, ← h2, ← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos hmn),
        add_sub_cancel_left]
    rw [integral_congr_ae hae, integral_sq_finset_walsh_sum]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum_sq.tendsto_sum_tsum_nat.cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hlt : ‖u n - u m‖ ^ 2 < ε ^ 2 := by
      rw [hdiff_sq hmn]
      have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ γ k ^ 2)
        (Nat.pow_le_pow_right two_pos hmn)
      have hle_dist := hN (2 ^ n) (hm.trans (le_trans hmn Nat.lt_two_pow_self.le))
        (2 ^ m) (hm.trans Nat.lt_two_pow_self.le)
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ n), γ k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hle_dist; linarith
    rw [dist_eq_norm, norm_sub_rev]; nlinarith [hε.le, norm_nonneg (u n - u m)]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let f₀ := (Lp.aestronglyMeasurable u_lim).mk (u_lim : CantorDyadicGroup → ℝ)
  have hf₀_ae : f₀ =ᵐ[haar] u_lim := (Lp.aestronglyMeasurable u_lim).ae_eq_mk.symm
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
  have hall_u : ∀ᵐ x ∂haar, ∀ n, u n x = g n x := ae_all_iff.mpr fun n ↦ (hmem n).coeFn_toLp
  have hae_all : ∀ᵐ x ∂haar, Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hφ, hf₀_ae, hall_u] with x hx hf₀x hallx
    exact (hf₀x.symm ▸ hx).congr fun k ↦ hallx (φ k)
  let f : CantorDyadicGroup → ℝ := I.indicator (fun y ↦ max (-B) (min B (f₀ y)))
  have hf_meas : Measurable f :=
    (measurable_const.max (measurable_const.min
      (Lp.aestronglyMeasurable u_lim).measurable_mk)).indicator hI
  have hf_supp : ∀ x ∉ I, f x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hf_bdd : ∀ x, |f x| ≤ B := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [indicator_of_notMem hx, abs_zero]; exact hB
  have hf_ae : f =ᵐ[haar] u_lim := by
    filter_upwards [hf₀_ae, hae_all] with x h1 hx
    dsimp only [f]; by_cases hxI : x ∈ I
    · have hb := abs_le.mp (le_of_tendsto' hx.abs fun k ↦ hbdd (φ k) x)
      rw [indicator_of_mem hxI, min_eq_right hb.2, max_eq_right hb.1, h1]
    · have h0 : f₀ x = 0 := tendsto_nhds_unique (hx.congr fun k ↦ hsupp (φ k) x hxI)
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
      rw [indicator_of_notMem hxI, ← h1, h0]
  refine ⟨f, hf_meas, hf_supp, hf_bdd, fun m x ↦ ?_⟩
  rw [← hg.martingalePartialSum_two_pow_eq m x, walshPartialSum_def, martingalePartialSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; congr 1
  have hr := lt_two_pow_min_log_succ (Finset.mem_range.mp hk)
  have hf_int : Integrable f haar := Integrable.of_bound hf_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y)
  have htend : Tendsto (fun n ↦ walshCoeff (g n) k) atTop (𝓝 (walshCoeff f k)) := by
    rw [Metric.tendsto_atTop] at hu_lim ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, walshCoeff_def, walshCoeff_def,
      ← integral_sub (integrable_mul_walsh_of_integrable (hg.integrable n) k)
        (integrable_mul_walsh_of_integrable hf_int k)]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (Lp.aestronglyMeasurable (u_lim - u n))
    rw [measure_univ, ENNReal.one_rpow, mul_one,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u_lim - u n))] at h1
    have h1' : ∫ y, ‖(u_lim - u n) y‖ ∂haar ≤ ‖u_lim - u n‖ := by
      rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u_lim - u n))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    calc |∫ y, (g n y * walsh k y - f y * walsh k y) ∂haar|
        ≤ ∫ y, |g n y * walsh k y - f y * walsh k y| ∂haar := abs_integral_le_integral_abs
      _ = ∫ y, ‖(u_lim - u n) y‖ ∂haar := integral_congr_ae (by
          filter_upwards [hf_ae, (hmem n).coeFn_toLp, Lp.coeFn_sub u_lim (u n)] with y hy1 hy2 hy3
          rw [← sub_mul, abs_mul, abs_walsh, mul_one, hy1, ← hy2, hy3, Pi.sub_apply,
            Real.norm_eq_abs, abs_sub_comm])
      _ ≤ ‖u_lim - u n‖ := h1'
      _ = dist (u n) u_lim := by rw [dist_eq_norm, norm_sub_rev]
      _ < ε := hN n hn
  have hev : ∀ᶠ n in atTop, walshCoeff (g n) k = γ k := eventually_atTop.mpr ⟨m, fun n hnm ↦ by
    dsimp only [γ]; rw [martingaleWalshCoeff_def,
      hg.walshCoeff_eq hr ((min_le_right _ _).trans hnm), ← hg.walshCoeff_eq hr (min_le_left _ _)]⟩
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private def hitsLevel (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ) (n : ℕ)
    (x : CantorDyadicGroup) : Prop :=
  (2 : ℝ) ^ (m : ℝ) < |F n x| ∧ ∀ j < n, |F j x| ≤ (2 : ℝ) ^ (m : ℝ)

private theorem hitsLevel_congr {F : ℕ → CantorDyadicGroup → ℝ} (hF : IsDyadicMartingale F)
    {m : ℤ} {n : ℕ} {x y : CantorDyadicGroup} (hy : y ∈ dyadicCoset n x) :
    hitsLevel F m n y ↔ hitsLevel F m n x := by
  have hval : ∀ j ≤ n, F j y = F j x :=
    fun j hjn ↦ hF.isCosetConst j (dyadicCoset_antitone x hjn hy)
  simp only [hitsLevel, hval n le_rfl]
  exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [hval j hj.le]

private theorem hitsLevel_unique {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {n₁ n₂ : ℕ}
    {x : CantorDyadicGroup} (h1 : hitsLevel F m n₁ x) (h2 : hitsLevel F m n₂ x) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · linarith [h1.1, h2.2 n₁ hlt]
  · rfl
  · linarith [h2.1, h1.2 n₂ hgt]

private noncomputable def mergedLevel (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ)
    (x : CantorDyadicGroup) : Option ℕ := by
  classical
  exact if h : ∃ n, hitsLevel F m n x then
    let M := Nat.find h
    if 1 ≤ M ∧ hitsLevel F m M (x + dyadicFlipCoord (M - 1)) then some (M - 1) else some M
  else none

private theorem mergedLevel_eq_none_of_not_hits {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ}
    {x : CantorDyadicGroup} (h : ¬∃ n, hitsLevel F m n x) : mergedLevel F m x = none := by
  classical simp only [mergedLevel, dite_eq_right_iff]; exact fun hex ↦ absurd hex h

private theorem mergedLevel_eq_some_of_mem {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {m : ℤ} {L : ℕ} {x y : CantorDyadicGroup}
    (hx : mergedLevel F m x = some L) (hy : y ∈ dyadicCoset L x) :
    mergedLevel F m y = some L := by
  classical
  simp only [mergedLevel] at hx ⊢
  split_ifs at hx with hex hmerge
  · obtain ⟨rfl⟩ := Option.some.inj hx; set M := Nat.find hex
    have hy' : y ∈ dyadicCoset (M - 1) x := hy
    rw [dyadicCoset_eq_union_succ (M - 1) x, Nat.sub_add_cancel hmerge.1] at hy'
    have hM_hit_y : hitsLevel F m M y := hy'.elim
      (fun hy0 ↦ (hitsLevel_congr hF hy0).mpr (Nat.find_spec hex))
      (fun hy1 ↦ (hitsLevel_congr hF hy1).mpr hmerge.2)
    have hex_y : ∃ n, hitsLevel F m n y := ⟨M, hM_hit_y⟩
    have hfind_y : Nat.find hex_y = M := hitsLevel_unique (Nat.find_spec hex_y) hM_hit_y
    have hM_sib_y : hitsLevel F m M (y + dyadicFlipCoord (M - 1)) := by
      rcases hy' with hy0 | hy1
      · refine (hitsLevel_congr hF ?_).mpr hmerge.2
        rw [mem_dyadicCoset_iff] at hy0 ⊢; intro i hi; simp [add_apply, hy0 i hi]
      · refine (hitsLevel_congr hF ?_).mpr (Nat.find_spec hex)
        rw [mem_dyadicCoset_iff] at hy1 ⊢; intro i hi
        have h := hy1 i hi; simp only [add_apply, dyadicFlipCoord, ofSeq_apply] at h ⊢
        by_cases hir : i = M - 1
        · subst hir; simp only [↓reduceIte] at h ⊢
          rw [h, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
        · simpa [hir] using h
    simp [dite_eq_left_iff.mpr (fun h ↦ absurd hex_y h), hfind_y, hmerge.1, hM_sib_y]
  · obtain ⟨rfl⟩ := Option.some.inj hx; set M := Nat.find hex
    have hM_hit_y : hitsLevel F m M y := (hitsLevel_congr hF hy).mpr (Nat.find_spec hex)
    have hex_y : ∃ n, hitsLevel F m n y := ⟨M, hM_hit_y⟩
    have hfind_y : Nat.find hex_y = M := hitsLevel_unique (Nat.find_spec hex_y) hM_hit_y
    have hnot_sib_y : ¬ (1 ≤ M ∧ hitsLevel F m M (y + dyadicFlipCoord (M - 1))) := by
      rintro ⟨hM1, hsib⟩; apply hmerge ⟨hM1, (hitsLevel_congr hF ?_).mpr hsib⟩
      rw [mem_dyadicCoset_iff] at hy ⊢; intro i hi; simp [add_apply, hy i hi]
    simp [dite_eq_left_iff.mpr (fun h ↦ absurd hex_y h), hfind_y, hnot_sib_y]

private theorem mergedLevel_ne_none_iff {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ}
    {x : CantorDyadicGroup} :
    mergedLevel F m x ≠ none ↔ ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) < dyadicMaximal F x := by
  classical
  simp only [mergedLevel]
  split_ifs with hex hmerge
  · obtain ⟨n, hn, _⟩ := hex; simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hn).trans_le
      (le_iSup (fun k ↦ ENNReal.ofReal |F k x|) n)
  · obtain ⟨n, hn, _⟩ := hex; simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hn).trans_le
      (le_iSup (fun k ↦ ENNReal.ofReal |F k x|) n)
  · simp only [ne_eq, not_true_eq_false, false_iff, not_lt]
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    by_contra hgt; push Not at hgt
    let P : ℕ → Prop := fun k ↦ (2 : ℝ) ^ (m : ℝ) < |F k x|
    have hexP : ∃ k, P k := ⟨n, hgt⟩
    exact hex ⟨Nat.find hexP, Nat.find_spec hexP, fun j hj ↦ le_of_not_gt (Nat.find_min hexP hj)⟩

private theorem mergedLevel_eq_some_bounds {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {L : ℕ}
    {x : CantorDyadicGroup} (hml : mergedLevel F m x = some L) :
    (∃ M, (2 : ℝ) ^ (m : ℝ) < |F M x| ∧ M ≤ L + 1) ∧
      (∀ k < L, |F k x| ≤ (2 : ℝ) ^ (m : ℝ)) := by
  classical
  simp only [mergedLevel] at hml
  split_ifs at hml with hex hmerge
  · obtain ⟨rfl⟩ := Option.some.inj hml
    exact ⟨⟨Nat.find hex, (Nat.find_spec hex).1, by omega⟩,
      fun k hk ↦ (Nat.find_spec hex).2 k (by omega)⟩
  · obtain ⟨rfl⟩ := Option.some.inj hml
    exact ⟨⟨Nat.find hex, (Nat.find_spec hex).1, Nat.le_succ _⟩,
      fun k hk ↦ (Nat.find_spec hex).2 k hk⟩

private theorem le_of_mergedLevel_of_gt_succ {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {L M : ℕ}
    {x : CantorDyadicGroup} (hml : mergedLevel F m x = some L)
    (hgt : (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) < |F M x|) : L ≤ M := by
  have hgt0 : (2 : ℝ) ^ (m : ℝ) < |F M x| :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans hgt
  by_contra hlt; push Not at hlt; linarith [(mergedLevel_eq_some_bounds hml).2 M hlt]

private noncomputable def stoppedVal (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ) (n : ℕ)
    (x : CantorDyadicGroup) : ℝ :=
  (mergedLevel F m x).elim (F n x) fun L ↦ if L ≤ n then F L x else F n x

private theorem stoppedVal_of_some {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {n L : ℕ}
    {x : CantorDyadicGroup} (hmx : mergedLevel F m x = some L) :
    stoppedVal F m n x = if L ≤ n then F L x else F n x := by simp [stoppedVal, hmx]

private theorem stoppedVal_of_none {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {n : ℕ}
    {x : CantorDyadicGroup} (hmx : mergedLevel F m x = none) :
    stoppedVal F m n x = F n x := by simp [stoppedVal, hmx]

private theorem stoppedVal_zero (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ)
    (x : CantorDyadicGroup) : stoppedVal F m 0 x = F 0 x := by
  cases hmx : mergedLevel F m x with
  | none => exact stoppedVal_of_none hmx
  | some L =>
    rw [stoppedVal_of_some hmx]; by_cases hL : L ≤ 0
    · cases Nat.le_zero.mp hL; simp
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hL

private theorem stoppedVal_eq_self {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {n : ℕ}
    {x : CantorDyadicGroup} (h : ∀ L ≤ n, mergedLevel F m x ≠ some L) :
    stoppedVal F m n x = F n x := by
  cases hmx : mergedLevel F m x with
  | none => exact stoppedVal_of_none hmx
  | some L => rw [stoppedVal_of_some hmx]; exact ite_eq_right_iff.mpr fun hLn ↦ absurd hmx (h L hLn)

private theorem isDyadicMartingale_stoppedVal {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) (m : ℤ) : IsDyadicMartingale (stoppedVal F m) := by
  refine ⟨fun n x y hy ↦ ?_, fun n x ↦ ?_⟩
  · by_cases hstop : ∃ L ≤ n, mergedLevel F m x = some L
    · obtain ⟨L, hLn, hmx⟩ := hstop
      have hmy := mergedLevel_eq_some_of_mem hF hmx (dyadicCoset_antitone x hLn hy)
      rw [stoppedVal_of_some hmy, stoppedVal_of_some hmx,
        ite_eq_left_iff.mpr (fun h ↦ absurd hLn h), ite_eq_left_iff.mpr (fun h ↦ absurd hLn h),
        hF.isCosetConst L (dyadicCoset_antitone x hLn hy)]
    · push Not at hstop
      have hstop_y : ∀ L' ≤ n, mergedLevel F m y ≠ some L' := fun L' hL' hmy ↦
        hstop L' hL' (mergedLevel_eq_some_of_mem hF hmy
          (dyadicCoset_antitone y hL' (dyadicCoset_mem_symm hy)))
      rw [stoppedVal_eq_self hstop, stoppedVal_eq_self hstop_y, hF.isCosetConst n hy]
  · by_cases hstop : ∃ L ≤ n, mergedLevel F m x = some L
    · obtain ⟨L, hLn, hmx⟩ := hstop
      have hcongr1 : Set.EqOn (stoppedVal F m (n + 1)) (fun _ ↦ F L x) (dyadicCoset n x) :=
        fun y hy ↦ by
          have hmy := mergedLevel_eq_some_of_mem hF hmx (dyadicCoset_antitone x hLn hy)
          rw [stoppedVal_of_some hmy,
            ite_eq_left_iff.mpr (fun h ↦ absurd (hLn.trans (Nat.le_succ n)) h)]
          exact hF.isCosetConst L (dyadicCoset_antitone x hLn hy)
      rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x) hcongr1, setIntegral_const,
        smul_eq_mul, haarReal_dyadicCoset, stoppedVal_of_some hmx,
        ite_eq_left_iff.mpr (fun h ↦ absurd hLn h)]
    · push Not at hstop
      have hcongr : Set.EqOn (stoppedVal F m (n + 1)) (F (n + 1)) (dyadicCoset n x) := fun y hy ↦ by
        cases hmy : mergedLevel F m y with
        | none => exact stoppedVal_of_none hmy
        | some L =>
          rw [stoppedVal_of_some hmy]
          by_cases hL : L ≤ n + 1
          · rcases eq_or_lt_of_le hL with rfl | hlt
            · simp
            · exact absurd (mergedLevel_eq_some_of_mem hF hmy
                (dyadicCoset_antitone y (Nat.lt_succ_iff.mp hlt) (dyadicCoset_mem_symm hy)))
                (hstop L (Nat.lt_succ_iff.mp hlt))
          · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hL)
      rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x) hcongr, hF.2 n x,
        stoppedVal_eq_self hstop]

private theorem two_pow_int_succ (m : ℤ) :
    (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) = 2 * (2 : ℝ) ^ (m : ℝ) := by
  push_cast; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

private theorem abs_stoppedVal_le {F : ℕ → CantorDyadicGroup → ℝ} (hF : IsDyadicMartingale F)
    {m : ℤ} (hm0 : |F 0 0| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ)) (n : ℕ) (x : CantorDyadicGroup) :
    |stoppedVal F m n x| ≤ 3 * (2 : ℝ) ^ (m : ℝ) := by
  classical
  have h2m_pos : 0 < (2 : ℝ) ^ (m : ℝ) := by positivity
  have h2m1 := two_pow_int_succ m
  have hnot_hit : ∀ (h : ∀ L ≤ n, mergedLevel F m x ≠ some L), |F n x| ≤ (2 : ℝ) ^ (m : ℝ) := by
    intro hnone; by_contra hgt; push Not at hgt
    let P : ℕ → Prop := fun j ↦ (2 : ℝ) ^ (m : ℝ) < |F j x|
    have hexP : ∃ j, P j := ⟨n, hgt⟩
    let M := Nat.find hexP
    have hM_le : M ≤ n := Nat.find_le (p := P) hgt
    have hex : ∃ j, hitsLevel F m j x :=
      ⟨M, Nat.find_spec hexP, fun j hj ↦ le_of_not_gt (Nat.find_min hexP hj)⟩
    have hfind : Nat.find hex = M := hitsLevel_unique (Nat.find_spec hex)
      ⟨Nat.find_spec hexP, fun j hj ↦ le_of_not_gt (Nat.find_min hexP hj)⟩
    have hml : mergedLevel F m x = some (if 1 ≤ M ∧ hitsLevel F m M (x + dyadicFlipCoord (M - 1))
        then M - 1 else M) := by
      simp only [mergedLevel, dite_eq_left_iff.mpr (fun h ↦ absurd hex h), hfind]; split_ifs <;> rfl
    split_ifs at hml with hcond
    · exact hnone (M - 1) (by omega) hml
    · exact hnone M hM_le hml
  by_cases hstop : ∃ L ≤ n, mergedLevel F m x = some L
  · obtain ⟨L, hLn, hmx⟩ := hstop
    rw [stoppedVal_of_some hmx, ite_eq_left_iff.mpr (fun h ↦ absurd hLn h)]
    simp only [mergedLevel] at hmx
    split_ifs at hmx with hex hmerge
    · obtain ⟨rfl⟩ := Option.some.inj hmx
      exact ((Nat.find_spec hex).2 _ (Nat.sub_lt hmerge.1 zero_lt_one)).trans (by linarith)
    · obtain ⟨rfl⟩ := Option.some.inj hmx; set M := Nat.find hex
      have hspec : hitsLevel F m M x := Nat.find_spec hex
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0]
        have hx0 : F 0 x = F 0 0 := hF.isCosetConst 0 (by simp); linarith [hx0 ▸ hm0]
      · have hprev : |F (M - 1) x| ≤ (2 : ℝ) ^ (m : ℝ) := hspec.2 _ (Nat.sub_lt hMpos zero_lt_one)
        set x' := x + dyadicFlipCoord (M - 1)
        have hsib_M : |F M x'| ≤ (2 : ℝ) ^ (m : ℝ) := by
          by_contra hgt; push Not at hgt
          refine hmerge ⟨hMpos, hgt, fun j hj ↦ ?_⟩
          have hmem : x' ∈ dyadicCoset (M - 1) x := by
            rw [mem_dyadicCoset_iff]; intro i hi; simp [x', add_apply, dyadicFlipCoord, hi.ne]
          rw [hF.isCosetConst j (dyadicCoset_antitone x (Nat.le_pred_of_lt hj) hmem)]
          rcases eq_or_lt_of_le (Nat.le_pred_of_lt hj) with rfl | hlt
          · exact hprev
          · exact hspec.2 j (hlt.trans (Nat.sub_lt hMpos zero_lt_one))
        have hsum_int : ∫ y in dyadicCoset (M - 1) x, F M y ∂haar =
            (2 : ℝ)⁻¹ ^ (M - 1) * F (M - 1) x := hF.setIntegral_dyadicCoset_eq (Nat.sub_le M 1) x
        rw [setIntegral_dyadicCoset_eq_sum_succ (hF.integrable M) (M - 1) x,
          Nat.sub_add_cancel hMpos, setIntegral_dyadicCoset_of_isCosetConst (hF.isCosetConst M) x,
          setIntegral_dyadicCoset_of_isCosetConst (hF.isCosetConst M) x'] at hsum_int
        have hpow_eq : (2 : ℝ)⁻¹ ^ (M - 1) = (2 : ℝ)⁻¹ ^ M * 2 := by
          have h1 : (2 : ℝ)⁻¹ ^ (M - 1) = (2 : ℝ)⁻¹ ^ ((M - 1) + 1) * 2 := by
            rw [pow_succ, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
          rwa [Nat.sub_add_cancel hMpos] at h1
        rw [hpow_eq] at hsum_int
        have hFM : |F M x| ≤ 2 * |F (M - 1) x| + |F M x'| := by
          have havg : F M x = 2 * F (M - 1) x - F M x' := by
            have := mul_left_cancel₀ (by positivity : (2 : ℝ)⁻¹ ^ M ≠ 0)
              (by linarith [hsum_int] : (2 : ℝ)⁻¹ ^ M * (F M x + F M x') =
                (2 : ℝ)⁻¹ ^ M * (2 * F (M - 1) x)); linarith
          rw [havg]; exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos zero_lt_two])
        linarith
  · push Not at hstop; rw [stoppedVal_eq_self hstop]; exact (hnot_hit hstop).trans (by linarith)

private theorem stoppedVal_eq_of_le_all {F : ℕ → CantorDyadicGroup → ℝ} {m : ℤ} {n : ℕ}
    {x : CantorDyadicGroup} (hbdd : ∀ k ≤ n, |F k x| ≤ (2 : ℝ) ^ (m : ℝ)) :
    stoppedVal F m n x = F n x := by
  cases hmx : mergedLevel F m x with
  | none => exact stoppedVal_of_none hmx
  | some L =>
    rw [stoppedVal_of_some hmx]; split_ifs with hLn
    · rcases eq_or_lt_of_le hLn with rfl | hlt
      · rfl
      · obtain ⟨⟨M, hM_gt, hM_le⟩, _⟩ := mergedLevel_eq_some_bounds hmx
        linarith [hbdd M (by omega)]
    · rfl

private theorem exists_int_zpow_lt_and_le {r : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, (2 : ℝ) ^ (m : ℝ) < r ∧ r ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) := by
  classical
  let n_lo : ℕ := Nat.ceil r⁻¹ + 1
  have h_lo : (2 : ℝ) ^ (-(n_lo : ℤ) : ℝ) < r := by
    have hexp : (-(n_lo : ℤ) : ℝ) = -(n_lo : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h1 : r⁻¹ < (2 : ℝ) ^ n_lo := by
      calc r⁻¹ ≤ (Nat.ceil r⁻¹ : ℝ) := Nat.le_ceil r⁻¹
        _ < (n_lo : ℝ) := by simp [n_lo]
        _ ≤ (2 : ℝ) ^ n_lo := by exact_mod_cast Nat.lt_two_pow_self.le
    simpa using inv_strictAnti₀ (inv_pos.mpr hr) h1
  let P : ℕ → Prop := fun k ↦ r ≤ (2 : ℝ) ^ ((-(n_lo : ℤ) + (k : ℤ) : ℤ) : ℝ)
  have hex : ∃ k : ℕ, P k := by
    refine ⟨n_lo + Nat.ceil r + 1, ?_⟩; dsimp only [P]
    have hexp : -(n_lo : ℤ) + ((n_lo + Nat.ceil r + 1 : ℕ) : ℤ) =
        ((Nat.ceil r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast, zpow_natCast]
    calc r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
      _ ≤ ((Nat.ceil r + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (2 : ℝ) ^ (Nat.ceil r + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  let k₀ := Nat.find hex
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0; have hspec := Nat.find_spec hex; dsimp only [k₀] at h0; rw [h0] at hspec
    dsimp only [P] at hspec; simp only [Nat.cast_zero, add_zero] at hspec
    have h_lo' : (2 : ℝ) ^ (-(n_lo : ℝ)) < r := by simpa using h_lo
    rw [Int.cast_neg, Int.cast_natCast] at hspec; linarith
  refine ⟨-(n_lo : ℤ) + ((k₀ - 1 : ℕ) : ℤ), ?_, ?_⟩
  · have hlt := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk₀_ne) zero_lt_one)
    dsimp only [P] at hlt; push Not at hlt; exact hlt
  · have hspec := Nat.find_spec hex
    rw [show -(n_lo : ℤ) + ((k₀ - 1 : ℕ) : ℤ) + 1 = -(n_lo : ℤ) + (k₀ : ℤ) by
      have := Nat.pos_of_ne_zero hk₀_ne; omega]
    exact hspec

private theorem embedding_hasSum_iff {ι κ α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (e : ι ↪ κ) {g : κ → α} (hg : ∀ k ∉ Set.range e, g k = 0) {s : α} :
    HasSum (fun i ↦ g (e i)) s ↔ HasSum g s :=
  e.injective.hasSum_iff fun k hk ↦ hg k hk

private theorem embedding_summable_iff {ι κ α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (e : ι ↪ κ) {g : κ → α} (hg : ∀ k ∉ Set.range e, g k = 0) :
    Summable (fun i ↦ g (e i)) ↔ Summable g :=
  exists_congr fun _ ↦ embedding_hasSum_iff e hg

private theorem embedding_tsum_eq {ι κ α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (e : ι ↪ κ) {g : κ → α} (hg : ∀ k ∉ Set.range e, g k = 0) :
    (∑' i, g (e i)) = ∑' k, g k :=
  e.injective.tsum_eq (f := g) fun k hk ↦ by
    by_contra hnr; exact Function.mem_support.mp hk (hg k hnr)

private def subNatEmb (a : ℤ) : ℕ ↪ ℤ :=
  ⟨fun n ↦ a - (n : ℤ), fun _ _ (h : a - _ = a - _) ↦ by omega⟩

@[simp] private theorem subNatEmb_apply (a : ℤ) (n : ℕ) : subNatEmb a n = a - (n : ℤ) := rfl

private theorem lintegral_tsum_level_sets_le {p : ℝ} (hp0 : 0 < p)
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy p F) :
    (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) *
      haar {x | ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) < dyadicMaximal F x}) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * eDyadicHardyQuasiNorm p F := by
  have hmeas_max : Measurable (dyadicMaximal F) :=
    Measurable.iSup fun n ↦ (hF.1.isCosetConst n).measurable.norm.ennreal_ofReal
  let S : ℤ → Set CantorDyadicGroup :=
    fun m ↦ {x | ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) < dyadicMaximal F x}
  have hmeas_S : ∀ m : ℤ, MeasurableSet (S m) := fun m ↦ measurableSet_lt measurable_const hmeas_max
  have htsum_eq : (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m)) =
      ∑' m : ℤ, ∫⁻ x, (S m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p))) x ∂haar :=
    tsum_congr fun m ↦ by
      rw [lintegral_indicator (hmeas_S m), lintegral_const, Measure.restrict_apply_univ]
  rw [htsum_eq, ← lintegral_tsum (f := fun m x ↦
      (S m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p))) x)
    fun m ↦ (measurable_const.indicator (hmeas_S m)).aemeasurable]
  refine lintegral_mono_ae (f := fun x ↦ ∑' m : ℤ,
    (S m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p))) x)
    (g := fun x ↦ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * dyadicMaximal F x ^ p) ?_ |>.trans_eq
    (lintegral_const_mul _ (hmeas_max.pow_const p))
  have hae_fin : ∀ᵐ x ∂haar, dyadicMaximal F x ≠ ∞ :=
    ae_lt_top (hmeas_max.pow_const p) hF.2.ne |>.mono fun x hx htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos hp0] at hx; exact lt_irrefl ∞ hx
  filter_upwards [hae_fin] with x hx_fin
  by_cases hx0 : dyadicMaximal F x = 0
  · simp [S, hx0]
  · have hpos_M : 0 < (dyadicMaximal F x).toReal := ENNReal.toReal_pos hx0 hx_fin
    obtain ⟨k, hk_lt, _⟩ := exists_int_zpow_lt_and_le hpos_M
    have hmem_iff : ∀ m : ℤ, x ∈ S m ↔ m ≤ k := fun m ↦ by
      simp only [S, mem_ofPred_eq]
      rw [← ENNReal.ofReal_toReal hx_fin, ENNReal.ofReal_lt_ofReal_iff hpos_M]
      exact ⟨fun hm ↦ by
          by_contra hgt; push Not at hgt
          have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two
            (Int.cast_le.mpr (show k + 1 ≤ m by omega))
          linarith,
        fun hmk ↦
          (Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr hmk)).trans_lt hk_lt⟩
    have hsum_eq : (∑' m : ℤ,
        (S m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p))) x) =
        ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k - (n : ℤ) : ℤ) : ℝ) * p)) := by
      rw [← embedding_tsum_eq (subNatEmb k) (fun m hm ↦ indicator_of_notMem
        (fun hxm ↦ hm ⟨(k - m).toNat, by have := (hmem_iff m).mp hxm; simp; omega⟩) _)]
      refine tsum_congr fun n ↦ ?_
      rw [indicator_of_mem ((hmem_iff (subNatEmb k n)).mpr (by simp))]; simp
    rw [hsum_eq]
    have hgeom_term : ∀ n : ℕ, (2 : ℝ) ^ (((k - (n : ℤ) : ℤ) : ℝ) * p) =
        (2 : ℝ) ^ ((k : ℝ) * p) * ((2 : ℝ) ^ (-p)) ^ n := fun n ↦ by
      push_cast; rw [sub_mul, Real.rpow_sub zero_lt_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) n,
        ← Real.rpow_mul (by positivity)]; ring_nf
    have hlt1 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0)
    have hsum_real : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (((k - (n : ℤ) : ℤ) : ℝ) * p)) := by
      simp_rw [hgeom_term]; exact (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    simp_rw [hgeom_term]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1, ← div_eq_mul_inv,
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hle_max : ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) ≤ dyadicMaximal F x := by
      rw [← ENNReal.ofReal_toReal hx_fin]; exact ENNReal.ofReal_le_ofReal hk_lt.le
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * p))
        = ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) ^ p := by
          rw [Real.rpow_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ dyadicMaximal F x ^ p := ENNReal.rpow_le_rpow hle_max hp0.le

private theorem tsum_measure_le_of_pairwiseDisjoint {ι : Type*} [Countable ι]
    {s : ι → Set CantorDyadicGroup} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) {U : Set CantorDyadicGroup} (hsub : ∀ i, s i ⊆ U) :
    (∑' i, haar (s i)) ≤ haar U :=
  (measure_iUnion hd hm).symm.trans_le (measure_mono (iUnion_subset hsub))

private abbrev AtomDecompIdx := Option (ℤ × Σ L : ℕ, Fin (2 ^ L))

private def hasAtomBase (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ)
    (q : Σ L : ℕ, Fin (2 ^ L)) : Prop :=
  |F 0 0| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) ∧ mergedLevel F m (dyadicEnumRep q.1 q.2) = some q.1

private theorem le_of_mergedLevel_succ {F : ℕ → CantorDyadicGroup → ℝ}
    (hmart : IsDyadicMartingale F) {m : ℤ} {L L1 : ℕ} {x₀ : CantorDyadicGroup}
    (hml : mergedLevel F m x₀ = some L) (hmx0 : mergedLevel F (m + 1) x₀ = some L1) : L ≤ L1 := by
  classical
  by_contra hlt; push Not at hlt
  obtain ⟨⟨M₁, hM1_gt, hM1_le⟩, _⟩ := mergedLevel_eq_some_bounds hmx0
  have hLM1 := le_of_mergedLevel_of_gt_succ hml hM1_gt
  have hM1_eqL : M₁ = L := by omega
  have hL1_eq : L1 = L - 1 := by omega
  have hmx0' := hmx0; simp only [mergedLevel] at hmx0'
  split_ifs at hmx0' with hex1 hmerge1
  · obtain ⟨_, hsib1⟩ := hmerge1
    have hEq1 := Option.some.inj hmx0'
    have hfind1 : Nat.find hex1 = L := by omega
    rw [hfind1] at hsib1
    have hml0 := hml; simp only [mergedLevel] at hml0
    split_ifs at hml0 with hex0 hmerge0
    · have hEq0 := Option.some.inj hml0
      have hle0 : Nat.find hex0 ≤ L := Nat.find_min' hex0
        ⟨(Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans
          (hM1_eqL ▸ hM1_gt), (mergedLevel_eq_some_bounds hml).2⟩; omega
    · have hfind0 : Nat.find hex0 = L := hitsLevel_unique (Nat.find_spec hex0)
        ⟨(Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans
          (hM1_eqL ▸ hM1_gt), (mergedLevel_eq_some_bounds hml).2⟩
      refine hmerge0 ⟨by omega, ?_⟩
      rw [hfind0]
      refine ⟨(Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans hsib1.1,
        fun k hk ↦ ?_⟩
      have hmem_sib : x₀ + dyadicFlipCoord (L - 1) ∈ dyadicCoset (L - 1) x₀ := by
        rw [mem_dyadicCoset_iff]; intro i hi; simp [add_apply, dyadicFlipCoord, hi.ne]
      rw [hmart.isCosetConst k (dyadicCoset_antitone x₀ (by omega : k ≤ L - 1) hmem_sib)]
      exact (mergedLevel_eq_some_bounds hml).2 k hk
  · obtain ⟨rfl⟩ := Option.some.inj hmx0'
    have := le_of_mergedLevel_of_gt_succ hml (Nat.find_spec hex1).1; omega

private theorem exists_layer_atom_fn {F : ℕ → CantorDyadicGroup → ℝ} (hmart : IsDyadicMartingale F)
    {m : ℤ} {L : ℕ} {j : Fin (2 ^ L)} (hbase : hasAtomBase F m ⟨L, j⟩) :
    ∃ f : CantorDyadicGroup → ℝ, Measurable f ∧ (∀ x ∉ dyadicEnumCoset L j, f x = 0) ∧
      (∫ x in dyadicEnumCoset L j, f x ∂haar = 0) ∧ (∀ x, |f x| ≤ 9 * (2 : ℝ) ^ (m : ℝ)) ∧
      (∀ n x, walshPartialSum (2 ^ n) f x =
        (dyadicEnumCoset L j).indicator
          (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) x) := by
  classical
  have hm_c0 : |F 0 0| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) := hbase.1
  have hml : mergedLevel F m (dyadicEnumRep L j) = some L := hbase.2
  let K := dyadicEnumCoset L j; let x₀ := dyadicEnumRep L j
  have hK_eq : K = dyadicCoset L x₀ := dyadicEnumCoset_eq_dyadicCoset L j
  have hK_meas : MeasurableSet K := by rw [hK_eq]; exact measurableSet_dyadicCoset L x₀
  let g : ℕ → CantorDyadicGroup → ℝ :=
    fun n ↦ K.indicator (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y)
  have hmart_diff : IsDyadicMartingale (fun n y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) :=
    ⟨fun n ↦ ((isDyadicMartingale_stoppedVal hmart (m + 1)).isCosetConst n).sub
      ((isDyadicMartingale_stoppedVal hmart m).isCosetConst n), fun n x ↦ by
      rw [integral_sub
        ((isDyadicMartingale_stoppedVal hmart (m + 1)).integrable (n + 1)).integrableOn
        ((isDyadicMartingale_stoppedVal hmart m).integrable (n + 1)).integrableOn,
        (isDyadicMartingale_stoppedVal hmart (m + 1)).2 n x,
        (isDyadicMartingale_stoppedVal hmart m).2 n x]; ring⟩
  have hg_zero_lt : ∀ n < L, ∀ y, g n y = 0 := fun n hnL y ↦ by
    dsimp only [g]; by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have hyL : y ∈ dyadicCoset L x₀ := by rwa [← hK_eq]
      have hvm : stoppedVal F m n y = F n y := by
        rw [stoppedVal_of_some (mergedLevel_eq_some_of_mem hmart hml hyL),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hnL)]
      have hvm1 : stoppedVal F (m + 1) n y = F n y := by
        refine stoppedVal_eq_self fun L1 hL1n hmy1 ↦ ?_
        have hsub : dyadicCoset L y ⊆ dyadicCoset L1 y := dyadicCoset_antitone y (hL1n.trans hnL.le)
        have hmx0 := mergedLevel_eq_some_of_mem hmart hmy1 (hsub (dyadicCoset_mem_symm hyL))
        have := le_of_mergedLevel_succ hmart hml hmx0; omega
      rw [hvm, hvm1, sub_self]
    · exact indicator_of_notMem hy _
  have hg_mart : IsDyadicMartingale g := by
    refine ⟨fun n ↦ ?_, fun n x ↦ ?_⟩
    · by_cases hnL : n < L
      · intro x y _; rw [hg_zero_lt n hnL x, hg_zero_lt n hnL y]
      · push Not at hnL; intro x y hy; dsimp only [g]
        have hmem_iff : x ∈ K ↔ y ∈ K := by
          rw [hK_eq]
          exact ⟨fun hx ↦ (dyadicCoset_eq_iff.mpr hx) ▸ dyadicCoset_antitone x hnL hy,
            fun hyK ↦ (dyadicCoset_eq_iff.mpr hyK) ▸
              dyadicCoset_mem_symm (dyadicCoset_antitone x hnL hy)⟩
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, indicator_of_mem (hmem_iff.mp hx)]
          exact hmart_diff.isCosetConst n hy
        · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem_iff.mpr hx)]
    · by_cases hn1L : n + 1 < L
      · rw [hg_zero_lt n (by omega) x, mul_zero,
          setIntegral_congr_fun (measurableSet_dyadicCoset n x)
            (fun y _ ↦ hg_zero_lt (n + 1) hn1L y)]; simp
      · push Not at hn1L; rcases eq_or_lt_of_le hn1L with heqL | hLn
        · have hnL : n < L := by omega
          have hL_sub : L - 1 = n := by omega
          rw [hg_zero_lt n hnL x, mul_zero]
          rcases disjoint_or_eq_dyadicCoset n x x₀ with hdisj | hcoset_eq
          · rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x) fun y hy ↦
              indicator_of_notMem (fun hyK ↦ disjoint_left.mp hdisj hy
                (dyadicCoset_antitone x₀ hnL.le (by rwa [hK_eq] at hyK))) _]; simp
          · have hdiff_zero_off : ∀ y ∈ dyadicCoset n x \ K,
                stoppedVal F (m + 1) (n + 1) y - stoppedVal F m (n + 1) y = 0 := by
              intro y ⟨hy_n, _⟩
              have hy_cosL : y ∈ dyadicCoset (L - 1) x₀ := by rw [hL_sub, ← hcoset_eq]; exact hy_n
              have hvm : stoppedVal F m (n + 1) y = F (n + 1) y := by
                cases hmy : mergedLevel F m y with
                | none => exact stoppedVal_of_none hmy
                | some L' =>
                  rw [stoppedVal_of_some hmy]
                  by_cases hL' : L' ≤ n + 1
                  · rcases eq_or_lt_of_le hL' with rfl | hlt
                    · simp
                    · have hmx0 := mergedLevel_eq_some_of_mem hmart hmy
                        (dyadicCoset_antitone y (by omega : L' ≤ L - 1)
                          (dyadicCoset_mem_symm hy_cosL))
                      rw [hml] at hmx0; obtain ⟨rfl⟩ := Option.some.inj hmx0; omega
                  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hL'
              have hvm1 : stoppedVal F (m + 1) (n + 1) y = F (n + 1) y := by
                cases hmy1 : mergedLevel F (m + 1) y with
                | none => exact stoppedVal_of_none hmy1
                | some L1 =>
                  rw [stoppedVal_of_some hmy1]
                  by_cases hL1 : L1 ≤ n + 1
                  · rcases eq_or_lt_of_le hL1 with rfl | hlt
                    · simp
                    · have hmx0 := mergedLevel_eq_some_of_mem hmart hmy1
                        (dyadicCoset_antitone y (Nat.lt_succ_iff.mp hlt)
                          (dyadicCoset_mem_symm (hcoset_eq ▸ hy_n)))
                      have := le_of_mergedLevel_succ hmart hml hmx0; omega
                  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hL1
              rw [hvm1, hvm, sub_self]
            have hK_sub : K ⊆ dyadicCoset n x := by
              rw [hK_eq, hcoset_eq]; exact dyadicCoset_antitone x₀ hnL.le
            have hsplit_int := setIntegral_sdiff hK_meas
              ((hmart_diff.integrable (n + 1)).integrableOn) hK_sub
            rw [setIntegral_congr_fun ((measurableSet_dyadicCoset n x).diff hK_meas)
              hdiff_zero_off] at hsplit_int
            simp only [integral_zero] at hsplit_int
            have hsplit_g := setIntegral_sdiff hK_meas
              (((hmart_diff.integrable (n + 1)).indicator hK_meas).integrableOn) hK_sub
            rw [setIntegral_congr_fun ((measurableSet_dyadicCoset n x).diff hK_meas)
              (fun y hy ↦ indicator_of_notMem hy.2 _),
              setIntegral_congr_fun hK_meas (fun y hy ↦ indicator_of_mem hy _)] at hsplit_g
            simp only [integral_zero] at hsplit_g
            have hle_m : ∀ k ≤ n, |F k x| ≤ (2 : ℝ) ^ (m : ℝ) := fun k hk ↦ by
              have hx_in : x ∈ dyadicCoset (L - 1) x₀ := by
                rw [hL_sub, ← hcoset_eq]; exact self_mem_dyadicCoset n x
              rw [hmart.isCosetConst k (dyadicCoset_antitone x₀ (by omega) hx_in)]
              exact (mergedLevel_eq_some_bounds hml).2 k (by omega)
            rw [show ∫ y in dyadicCoset n x, g (n + 1) y ∂haar =
                ∫ y in dyadicCoset n x,
                  (stoppedVal F (m + 1) (n + 1) y - stoppedVal F m (n + 1) y) ∂haar by linarith,
              hmart_diff.2 n x]
            dsimp only
            rw [stoppedVal_eq_of_le_all (fun k hk ↦ (hle_m k hk).trans
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))),
              stoppedVal_eq_of_le_all hle_m, sub_self, mul_zero]
        · have hLn' : L ≤ n := Nat.lt_succ_iff.mp hLn; dsimp only [g]
          by_cases hx : x ∈ K
          · have hsub : dyadicCoset n x ⊆ K := by
              rw [hK_eq] at hx ⊢
              exact (dyadicCoset_antitone x hLn').trans (dyadicCoset_eq_iff.mpr hx).symm.le
            rw [indicator_of_mem hx, setIntegral_congr_fun (measurableSet_dyadicCoset n x)
              (fun y hy ↦ indicator_of_mem (hsub hy) _), hmart_diff.2 n x]
          · have hdisj : Disjoint (dyadicCoset n x) K := by
              rw [hK_eq] at hx ⊢
              exact Disjoint.mono_left (dyadicCoset_antitone x hLn')
                ((disjoint_or_eq_dyadicCoset L x x₀).resolve_right fun heq ↦
                  hx (heq ▸ self_mem_dyadicCoset L x))
            rw [indicator_of_notMem hx, mul_zero,
              setIntegral_congr_fun (measurableSet_dyadicCoset n x)
                (fun y hy ↦ indicator_of_notMem (disjoint_left.mp hdisj hy) _)]; simp
  have hg_bdd : ∀ n y, |g n y| ≤ 9 * (2 : ℝ) ^ (m : ℝ) := fun n y ↦ by
    dsimp only [g]; by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have hm1_c0 : |F 0 0| ≤ (2 : ℝ) ^ (((m + 1) + 1 : ℤ) : ℝ) :=
        hm_c0.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))
      have h1 := abs_stoppedVal_le hmart hm1_c0 n y
      have h0 := abs_stoppedVal_le hmart hm_c0 n y
      have h2m1 := two_pow_int_succ m
      calc |stoppedVal F (m + 1) n y - stoppedVal F m n y|
          ≤ |stoppedVal F (m + 1) n y| + |stoppedVal F m n y| := abs_sub _ _
        _ ≤ 3 * (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) + 3 * (2 : ℝ) ^ (m : ℝ) := add_le_add h1 h0
        _ = 9 * (2 : ℝ) ^ (m : ℝ) := by linarith
    · rw [indicator_of_notMem hy, abs_zero]; positivity
  obtain ⟨f, hf_meas, hf_supp, hf_bdd, hf_ps⟩ :=
    exists_measurable_of_bdd_martingale hg_mart (by positivity) hg_bdd hK_meas
      (fun n y hy ↦ indicator_of_notMem hy _)
  refine ⟨f, hf_meas, hf_supp, ?_, hf_bdd, hf_ps⟩
  have hf_int : Integrable f haar := Integrable.of_bound hf_meas.aestronglyMeasurable
    (9 * (2 : ℝ) ^ (m : ℝ))
    (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y)
  have h0_eq : walshPartialSum (2 ^ 0) f x₀ = 0 := by
    rw [hf_ps 0 x₀]; rcases Nat.eq_zero_or_pos L with hL0 | hLpos
    · dsimp only [g]
      have hx₀_mem : x₀ ∈ K := by rw [hK_eq, hL0]; exact self_mem_dyadicCoset 0 x₀
      rw [indicator_of_mem hx₀_mem, stoppedVal_zero, stoppedVal_zero, sub_self]
    · exact hg_zero_lt 0 hLpos x₀
  rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral hf_int 0 x₀, pow_zero, one_mul,
    dyadicCoset_zero_left, setIntegral_univ] at h0_eq
  have hsdiff := setIntegral_sdiff hK_meas hf_int.integrableOn (subset_univ K)
  rw [setIntegral_congr_fun (MeasurableSet.univ.diff hK_meas) (fun y hy ↦ hf_supp y hy.2),
    setIntegral_univ, h0_eq] at hsdiff
  simp only [integral_zero] at hsdiff; linarith

private noncomputable def atomLayerCoeff (F : ℕ → CantorDyadicGroup → ℝ) (p : ℝ) :
    AtomDecompIdx → ℝ := by
  classical
  exact fun idx ↦ idx.elim (F 0 0) fun ⟨m, L, j⟩ ↦
    if hasAtomBase F m ⟨L, j⟩ then 9 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / p) else 0

private noncomputable def atomLayerAtom {F : ℕ → CantorDyadicGroup → ℝ}
    (hmart : IsDyadicMartingale F) (p : ℝ) : AtomDecompIdx → CantorDyadicGroup → ℝ := by
  classical
  exact fun idx ↦ idx.elim (fun _ ↦ 1) fun ⟨m, L, j⟩ ↦
    if h : hasAtomBase F m ⟨L, j⟩ then
      (9 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / p))⁻¹ •
        Classical.choose (exists_layer_atom_fn hmart h)
    else fun _ ↦ 1

private noncomputable def layerDiffIndicator (F : ℕ → CantorDyadicGroup → ℝ) (m : ℤ)
    (L : ℕ) (j : Fin (2 ^ L)) (n : ℕ) (x : CantorDyadicGroup) : ℝ := by
  classical
  exact if hasAtomBase F m ⟨L, j⟩ then
    (dyadicEnumCoset L j).indicator
      (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) x
  else 0

private theorem isDyadicHardyAtom_atomLayerAtom {F : ℕ → CantorDyadicGroup → ℝ}
    (hmart : IsDyadicMartingale F) (p : ℝ) (idx : AtomDecompIdx) :
    IsDyadicHardyAtom p (atomLayerAtom hmart p idx) := by
  classical
  rcases idx with _ | ⟨m, L, j⟩
  · exact isDyadicHardyAtom_const_one p
  · dsimp only [atomLayerAtom, Option.elim]
    split_ifs with h
    · obtain ⟨hf_meas, hf_supp, hf_mean, hf_bdd, _⟩ :=
        Classical.choose_spec (exists_layer_atom_fn hmart h)
      have hc_pos : 0 < 9 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / p) := by positivity
      refine Or.inr ⟨L, dyadicEnumRep L j, hf_meas.const_smul _, ?_, ?_, ?_⟩
      · intro x hx; rw [← dyadicEnumCoset_eq_dyadicCoset] at hx
        simp only [Pi.smul_apply, smul_eq_mul, hf_supp x hx, mul_zero]
      · rw [← dyadicEnumCoset_eq_dyadicCoset]
        simp_rw [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, hf_mean, mul_zero]
      · intro x; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        rw [abs_of_pos (inv_pos.mpr hc_pos)]
        refine (mul_le_mul_of_nonneg_left (hf_bdd x) (inv_nonneg.mpr hc_pos.le)).trans_eq ?_
        rw [mul_inv, mul_inv, neg_div, Real.rpow_neg zero_le_two, inv_inv]
        ring_nf
        rw [mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (m : ℝ) ≠ 0), one_mul]
    · exact isDyadicHardyAtom_const_one p

private theorem atomLayerCoeff_mul_walshPartialSum {F : ℕ → CantorDyadicGroup → ℝ}
    (hmart : IsDyadicMartingale F) {p : ℝ} (m : ℤ) (L : ℕ) (j : Fin (2 ^ L))
    (n : ℕ) (x : CantorDyadicGroup) :
    atomLayerCoeff F p (some (m, ⟨L, j⟩)) *
      walshPartialSum (2 ^ n) (atomLayerAtom hmart p (some (m, ⟨L, j⟩))) x =
      layerDiffIndicator F m L j n x := by
  classical
  simp only [atomLayerCoeff, atomLayerAtom, layerDiffIndicator, Option.elim_some]
  by_cases h : hasAtomBase F m ⟨L, j⟩
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    obtain ⟨_, _, _, _, hf_ps⟩ := Classical.choose_spec (exists_layer_atom_fn hmart h)
    set coeff := 9 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / p)
    have hlin : walshPartialSum (2 ^ n)
        (coeff⁻¹ • Classical.choose (exists_layer_atom_fn hmart h)) x =
        coeff⁻¹ * walshPartialSum (2 ^ n) (Classical.choose (exists_layer_atom_fn hmart h)) x := by
      rw [walshPartialSum_def, walshPartialSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfun : (fun t ↦ (coeff⁻¹ • Classical.choose (exists_layer_atom_fn hmart h)) t *
            walsh k t) =
          fun t ↦ coeff⁻¹ * (Classical.choose (exists_layer_atom_fn hmart h) t * walsh k t) :=
        funext fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [walshCoeff_def, walshCoeff_def, hfun, integral_const_mul]; ring
    rw [hlin, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hf_ps n x]
  · simp only [h, ↓reduceDIte, ↓reduceIte, zero_mul]

/-- Weisz's dyadic atomic decomposition: every martingale `F ∈ H_p(G)` (`0 < p ≤ 1`) decomposes
as `F_n = ∑_{k=0}^∞ c_k S_{2^n}(a_k)` into dyadic `p`-atoms `(a_k)` with
`∑_k |c_k|^p ≤ (2 * 9^p / (1 - 2^{-p})) ‖F‖_{H_p}^p`. -/
theorem exists_dyadicHardyAtom_decomp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy p F) :
    ∃ (c : ℕ → ℝ) (a : ℕ → CantorDyadicGroup → ℝ),
      (∀ k, IsDyadicHardyAtom p (a k)) ∧ Summable (fun k ↦ |c k| ^ p) ∧
      (∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x)) ∧
      ENNReal.ofReal (∑' k, |c k| ^ p) ≤
        ENNReal.ofReal (2 * (9 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) * eDyadicHardyQuasiNorm p F := by
  classical
  have hmart : IsDyadicMartingale F := hF.1
  by_cases hzero_norm : eDyadicHardyQuasiNorm p F = 0
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ isDyadicHardyAtom_const_one p,
      by simp [Real.zero_rpow hp0.ne'], fun n x ↦ ?_, by simp⟩
    have hae_zero : ∀ᵐ y ∂haar, dyadicMaximal F y ^ p = 0 :=
      (lintegral_eq_zero_iff (Measurable.iSup (fun m ↦
        (hmart.isCosetConst m).measurable.norm.ennreal_ofReal) |>.pow_const p)).mp hzero_norm
    have hF_zero : F n x = 0 := by
      by_contra hne
      have hnonempty : (dyadicCoset n x ∩ {y | dyadicMaximal F y ^ p = 0}).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hle : haar (dyadicCoset n x) ≤ haar {y | dyadicMaximal F y ^ p ≠ 0} :=
          measure_mono fun y hy h0 ↦ Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hy, h0⟩
        have hpos : 0 < haar (dyadicCoset n x) := by
          rw [haar_dyadicCoset]
          exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n
        exact not_lt_of_ge (hle.trans (ae_iff.mp hae_zero).le) hpos
      obtain ⟨y, hy_coset, hy0⟩ := hnonempty
      dsimp only [mem_ofPred_eq] at hy0
      have hmax0 : dyadicMaximal F y = 0 := by
        by_contra hne_max
        have hfin : dyadicMaximal F y ≠ ∞ := fun htop ↦ by
          rw [htop, ENNReal.top_rpow_of_pos hp0] at hy0; exact ENNReal.top_ne_zero hy0
        exact lt_irrefl 0 (hy0 ▸ ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne_max) hfin)
      have hFny : F n y = 0 := by
        simpa using (le_iSup (fun m ↦ ENNReal.ofReal |F m y|) n).trans (le_of_eq hmax0)
      exact hne ((hmart.isCosetConst n hy_coset).symm.trans hFny)
    simp [hF_zero]
  · let c₀ : ℝ := F 0 0
    have hF0_const : ∀ x, F 0 x = c₀ := fun x ↦ hmart.isCosetConst 0 (by simp)
    have hlt1 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0)
    have hraw_rpow : ∀ (m : ℤ) (q : Σ L : ℕ, Fin (2 ^ L)),
        ENNReal.ofReal (|atomLayerCoeff F p (some (m, q))| ^ p) =
          if hasAtomBase F m q then
            ENNReal.ofReal ((9 : ℝ) ^ p) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (dyadicEnumCoset q.1 q.2))
          else 0 := fun m ⟨L, j⟩ ↦ by
      dsimp only [atomLayerCoeff, Option.elim]; split_ifs with h
      · have hc_pos : 0 < 9 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / p) := by positivity
        rw [abs_of_pos hc_pos, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne',
          Real.rpow_neg zero_le_two, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
          dyadicEnumCoset_eq_dyadicCoset, haar_dyadicCoset, ENNReal.inv_pow, mul_assoc]
      · simp [Real.zero_rpow hp0.ne']
    let S : ℤ → Set CantorDyadicGroup :=
      fun m ↦ {x | ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) < dyadicMaximal F x}
    have hinner_bound : ∀ m : ℤ,
        (∑' q : Σ L : ℕ, Fin (2 ^ L),
          ENNReal.ofReal (|atomLayerCoeff F p (some (m, q))| ^ p)) ≤
        ENNReal.ofReal ((9 : ℝ) ^ p) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m)) := fun m ↦ by
      simp_rw [hraw_rpow m]
      have hterm_eq : ∀ q : Σ L : ℕ, Fin (2 ^ L),
          (if hasAtomBase F m q then ENNReal.ofReal ((9 : ℝ) ^ p) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (dyadicEnumCoset q.1 q.2)) else 0) =
          (ENNReal.ofReal ((9 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p))) *
            haar (if hasAtomBase F m q then dyadicEnumCoset q.1 q.2 else ∅) := fun q ↦ by
        split_ifs <;> simp [mul_assoc]
      simp_rw [hterm_eq, ENNReal.tsum_mul_left, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (tsum_measure_le_of_pairwiseDisjoint ?_ ?_ ?_) zero_le
      · intro q; split_ifs
        · rw [dyadicEnumCoset_eq_dyadicCoset]; exact measurableSet_dyadicCoset _ _
        · exact MeasurableSet.empty
      · rintro ⟨L₁, j₁⟩ ⟨L₂, j₂⟩ hne; dsimp only [Function.onFun]
        by_cases h1 : hasAtomBase F m ⟨L₁, j₁⟩
        · by_cases h2 : hasAtomBase F m ⟨L₂, j₂⟩
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), disjoint_left]
            intro y hy1 hy2
            have hmy1 := mergedLevel_eq_some_of_mem hmart h1.2
              (dyadicEnumCoset_eq_dyadicCoset _ _ ▸ hy1)
            have hmy2 := mergedLevel_eq_some_of_mem hmart h2.2
              (dyadicEnumCoset_eq_dyadicCoset _ _ ▸ hy2)
            rw [hmy1] at hmy2; obtain ⟨rfl⟩ := Option.some.inj hmy2
            exact disjoint_left.mp (pairwise_disjoint_dyadicEnumCoset L₁
              (fun hj ↦ hne (by subst hj; rfl))) hy1 hy2
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; exact disjoint_bot_right
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]; exact disjoint_bot_left
      · intro q; split_ifs with hq
        · intro y hy
          have hmy := mergedLevel_eq_some_of_mem hmart hq.2
            (dyadicEnumCoset_eq_dyadicCoset _ _ ▸ hy)
          exact mergedLevel_ne_none_iff.mp (by rw [hmy]; simp)
        · exact empty_subset _
    let eSome : (ℤ × Σ L : ℕ, Fin (2 ^ L)) ↪ AtomDecompIdx :=
      ⟨some, fun _ _ h ↦ Option.some.inj h⟩
    have htotal_ennreal :
        (∑' idx : AtomDecompIdx, ENNReal.ofReal (|atomLayerCoeff F p idx| ^ p)) ≤
          ENNReal.ofReal (2 * (9 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) * eDyadicHardyQuasiNorm p F := by
      rw [tsum_eq_add_tsum_ite
        (f := fun idx : AtomDecompIdx ↦ ENNReal.ofReal (|atomLayerCoeff F p idx| ^ p)) none]
      have hnone_sub :
          ENNReal.ofReal (|atomLayerCoeff F p none| ^ p) = ENNReal.ofReal (|c₀| ^ p) := rfl
      rw [hnone_sub, ← embedding_tsum_eq eSome (fun idx hidx ↦ by
        cases idx with | none => simp | some p_idx => exact absurd ⟨p_idx, rfl⟩ hidx)]
      simp_rw [show ∀ i : ℤ × Σ L : ℕ, Fin (2 ^ L), eSome i = none ↔ False by
        intro i; simp [eSome], ite_false, tsum_prod']
      have htail_le : (∑' m : ℤ, ∑' q : Σ L : ℕ, Fin (2 ^ L),
            ENNReal.ofReal (|atomLayerCoeff F p (some (m, q))| ^ p)) ≤
          ENNReal.ofReal ((9 : ℝ) ^ p) *
            ∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hinner_bound
      have hc0_le : ENNReal.ofReal (|c₀| ^ p) ≤ ENNReal.ofReal ((9 : ℝ) ^ p) *
          ∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m) := by
        by_cases hc0 : c₀ = 0
        · simp [hc0, Real.zero_rpow hp0.ne']
        · obtain ⟨m₀, hm₀_lt, hm₀_le⟩ := exists_int_zpow_lt_and_le (abs_pos.mpr hc0)
          have hSm₀ : S m₀ = Set.univ := by
            ext x; simp only [S, mem_ofPred_eq, mem_univ, iff_true]
            exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
              (by rw [hF0_const]; exact hm₀_lt)).trans_le
              (le_iSup (fun n ↦ ENNReal.ofReal |F n x|) 0)
          have hle_term : ENNReal.ofReal (|c₀| ^ p) ≤ ENNReal.ofReal ((9 : ℝ) ^ p) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * p)) * haar (S m₀)) := by
            rw [hSm₀, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow2 : ((2 : ℝ) ^ ((m₀ + 1 : ℤ) : ℝ)) ^ p =
                (2 : ℝ) ^ p * (2 : ℝ) ^ ((m₀ : ℝ) * p) := by
              rw [two_pow_int_succ, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity)]
            calc |c₀| ^ p ≤ ((2 : ℝ) ^ ((m₀ + 1 : ℤ) : ℝ)) ^ p :=
                  Real.rpow_le_rpow (abs_nonneg _) hm₀_le hp0.le
              _ = (2 : ℝ) ^ p * (2 : ℝ) ^ ((m₀ : ℝ) * p) := hpow2
              _ ≤ (9 : ℝ) ^ p * (2 : ℝ) ^ ((m₀ : ℝ) * p) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (by positivity) (by norm_num) hp0.le) (by positivity)
          exact hle_term.trans (mul_le_mul_of_nonneg_left (le_tsum
            (fun m : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m)) m₀) zero_le)
      calc ENNReal.ofReal (|c₀| ^ p) + ∑' m : ℤ, ∑' q : Σ L : ℕ, Fin (2 ^ L),
              ENNReal.ofReal (|atomLayerCoeff F p (some (m, q))| ^ p)
          ≤ ENNReal.ofReal ((9 : ℝ) ^ p) *
              (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m)) +
            ENNReal.ofReal ((9 : ℝ) ^ p) *
              (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m)) :=
            add_le_add hc0_le htail_le
        _ = (ENNReal.ofReal ((9 : ℝ) ^ p) + ENNReal.ofReal ((9 : ℝ) ^ p)) *
              ∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * p)) * haar (S m) := by ring
        _ ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ p) *
              (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * eDyadicHardyQuasiNorm p F) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
            exact mul_le_mul_of_nonneg_left (lintegral_tsum_level_sets_le hp0 hF) zero_le
        _ = ENNReal.ofReal (2 * (9 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) *
              eDyadicHardyQuasiNorm p F := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    have hraw_summable : Summable (fun idx : AtomDecompIdx ↦ |atomLayerCoeff F p idx| ^ p) := by
      have hs := ENNReal.summable_toReal
        ((htotal_ennreal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)).ne)
      exact hs.congr fun idx ↦ ENNReal.toReal_ofReal (by positivity)
    have h_enc : Encodable AtomDecompIdx := Encodable.ofCountable AtomDecompIdx
    let emb : AtomDecompIdx ↪ ℕ := ⟨h_enc.encode, h_enc.encode_injective⟩
    let c : ℕ → ℝ := fun k ↦
      if h : ∃ idx, emb idx = k then atomLayerCoeff F p (Classical.choose h) else 0
    let a : ℕ → CantorDyadicGroup → ℝ := fun k ↦
      if h : ∃ idx, emb idx = k then atomLayerAtom hmart p (Classical.choose h) else fun _ ↦ 1
    have hc_emb : ∀ idx, c (emb idx) = atomLayerCoeff F p idx := fun idx ↦ by
      dsimp only [c]; split_ifs with h
      · rw [emb.injective (Classical.choose_spec h)]
      · exact absurd ⟨idx, rfl⟩ h
    have ha_emb : ∀ idx, a (emb idx) = atomLayerAtom hmart p idx := fun idx ↦ by
      dsimp only [a]; split_ifs with h
      · rw [emb.injective (Classical.choose_spec h)]
      · exact absurd ⟨idx, rfl⟩ h
    have hc_not_range : ∀ k ∉ Set.range emb, c k = 0 := fun k hk ↦
      dite_eq_right_iff.mpr fun h ↦ absurd h hk
    refine ⟨c, a, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [a]; split_ifs
      · exact isDyadicHardyAtom_atomLayerAtom hmart p _
      · exact isDyadicHardyAtom_const_one p
    · exact (embedding_summable_iff emb
        (fun k hk ↦ by simp [hc_not_range k hk, Real.zero_rpow hp0.ne'])).mp
        (by simpa [hc_emb] using hraw_summable)
    · intro n x
      refine (embedding_hasSum_iff emb (fun k hk ↦ by simp [hc_not_range k hk])).mp ?_
      simp_rw [hc_emb, ha_emb]
      let layerVal : ℤ → ℝ := fun m ↦
        if |c₀| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) then
          stoppedVal F (m + 1) n x - stoppedVal F m n x
        else 0
      have hinner_has : ∀ m : ℤ,
          HasSum (fun q : Σ L : ℕ, Fin (2 ^ L) ↦
            atomLayerCoeff F p (some (m, q)) *
              walshPartialSum (2 ^ n) (atomLayerAtom hmart p (some (m, q))) x)
            (layerVal m) := by
        intro m; simp_rw [atomLayerCoeff_mul_walshPartialSum hmart m]
        dsimp only [layerVal, layerDiffIndicator]
        by_cases hm : |c₀| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          cases hmx : mergedLevel F m x with
          | none =>
            have hnot_m : ¬∃ r, hitsLevel F m r x := fun hex ↦ by
              simp only [mergedLevel, dite_eq_left hex] at hmx; split_ifs at hmx
            have hmx1 : mergedLevel F (m + 1) x = none := by
              refine mergedLevel_eq_none_of_not_hits ?_
              rintro ⟨k, hk1, _⟩
              have hk0 : (2 : ℝ) ^ (m : ℝ) < |F k x| :=
                (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans hk1
              let P0 : ℕ → Prop := fun r ↦ (2 : ℝ) ^ (m : ℝ) < |F r x|
              have hexP0 : ∃ r, P0 r := ⟨k, hk0⟩
              exact hnot_m ⟨Nat.find hexP0, Nat.find_spec hexP0,
                fun r hr ↦ le_of_not_gt (Nat.find_min hexP0 hr)⟩
            rw [stoppedVal_of_none hmx1, stoppedVal_of_none hmx, sub_self]
            have h0 : ∀ q : Σ L : ℕ, Fin (2 ^ L),
                (if hasAtomBase F m q then (dyadicEnumCoset q.1 q.2).indicator
                  (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) x else 0) = 0 := by
              rintro ⟨L, j⟩; split_ifs with hq
              · refine indicator_of_notMem (fun hxK ↦ ?_) _
                have hmy := mergedLevel_eq_some_of_mem hmart hq.2
                  (dyadicEnumCoset_eq_dyadicCoset L j ▸ hxK)
                rw [hmx] at hmy; cases hmy
              · rfl
            simp_rw [h0]; exact hasSum_zero
          | some L =>
            have hx_mem : x ∈ ⋃ j, dyadicEnumCoset L j := by
              rw [iUnion_dyadicEnumCoset]; exact mem_univ x
            obtain ⟨j, hj⟩ := mem_iUnion.mp hx_mem
            let q₀ : Σ L : ℕ, Fin (2 ^ L) := ⟨L, j⟩
            have hq₀_base : hasAtomBase F m q₀ :=
              ⟨hm, mergedLevel_eq_some_of_mem hmart hmx
                (dyadicCoset_mem_symm (dyadicEnumCoset_eq_dyadicCoset L j ▸ hj))⟩
            have hval_q₀ : (if hasAtomBase F m q₀ then
                (dyadicEnumCoset q₀.1 q₀.2).indicator
                  (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) x else 0) =
                stoppedVal F (m + 1) n x - stoppedVal F m n x := by
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq₀_base h), indicator_of_mem hj]
            rw [← hval_q₀]
            refine hasSum_single q₀ fun q hq_ne ↦ ?_
            split_ifs with hq
            · refine indicator_of_notMem (fun hxK ↦ hq_ne ?_) _
              have hmy := mergedLevel_eq_some_of_mem hmart hq.2
                (dyadicEnumCoset_eq_dyadicCoset _ _ ▸ hxK)
              rw [hmx] at hmy
              have hL_eq : L = q.1 := Option.some.inj hmy
              obtain ⟨L', j'⟩ := q; dsimp only at hL_eq; subst hL_eq
              have hj_eq : j' = j := by
                by_contra hj_ne
                exact disjoint_left.mp (pairwise_disjoint_dyadicEnumCoset L hj_ne) hxK hj
              subst hj_eq; rfl
            · rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
          simp_rw [show ∀ q : Σ L : ℕ, Fin (2 ^ L),
            (if hasAtomBase F m ⟨q.1, q.2⟩ then (dyadicEnumCoset q.1 q.2).indicator
              (fun y ↦ stoppedVal F (m + 1) n y - stoppedVal F m n y) x else 0) = 0 from
            fun q ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hm]
          exact hasSum_zero
      have hsum_some_prod : Summable (fun p_idx : ℤ × Σ L : ℕ, Fin (2 ^ L) ↦
          atomLayerCoeff F p (some p_idx) *
            walshPartialSum (2 ^ n) (atomLayerAtom hmart p (some p_idx)) x) := by
        have hsub_abs := summable_abs_of_summable_rpow hp0 hp1
          (hraw_summable.comp_injective fun a b h ↦ Option.some.inj h)
        refine Summable.of_norm_bounded (g := fun p_idx ↦
            |atomLayerCoeff F p (some p_idx)| * (2 : ℝ) ^ ((n : ℝ) / p))
          (hsub_abs.mul_right _) fun p_idx ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_walshPartialSum_two_pow_atom_le_two_pow_div hp0
            (isDyadicHardyAtom_atomLayerAtom hmart p (some p_idx)) n x) (abs_nonneg _)
      let gsig : (Σ m : ℤ, Σ L : ℕ, Fin (2 ^ L)) → ℝ := fun p_idx ↦
        atomLayerCoeff F p (some (p_idx.1, p_idx.2)) *
          walshPartialSum (2 ^ n) (atomLayerAtom hmart p (some (p_idx.1, p_idx.2))) x
      have hsig_sum : Summable gsig :=
        hsum_some_prod.comp_injective (Equiv.sigmaEquivProd _ _).injective
      have hsig_has := hsig_sum.hasSum.sigma hinner_has
      have hhas_some : HasSum (fun p_idx : ℤ × Σ L : ℕ, Fin (2 ^ L) ↦
          atomLayerCoeff F p (some p_idx) *
            walshPartialSum (2 ^ n) (atomLayerAtom hmart p (some p_idx)) x)
          (∑' m : ℤ, layerVal m) := by
        rw [hsig_has.tsum_eq]
        exact (Equiv.sigmaEquivProd _ _).hasSum_iff.mp hsig_sum.hasSum
      have hhi_ex : ∃ m_hi : ℤ, ∀ m ≥ m_hi, stoppedVal F m n x = F n x := by
        let B_n : ℝ := ∑ k ∈ Finset.range (n + 1), |F k x|
        obtain ⟨m_hi, _⟩ := exists_int_zpow_lt_and_le (by positivity : 0 < B_n + 1)
        refine ⟨m_hi + 1, fun m hm ↦ stoppedVal_eq_of_le_all fun k hk ↦ ?_⟩
        have hFk_le : |F k x| ≤ B_n := Finset.single_le_sum (fun r _ ↦ abs_nonneg (F r x))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        have hpow_le : (2 : ℝ) ^ ((m_hi + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr hm); linarith
      obtain ⟨m_hi, hm_hi⟩ := hhi_ex
      have htel_total : c₀ + ∑' m : ℤ, layerVal m = F n x := by
        by_cases hc0 : c₀ = 0
        · have hlayer_all : layerVal = fun m ↦ stoppedVal F (m + 1) n x - stoppedVal F m n x :=
            funext fun m ↦ by
              dsimp only [layerVal]; rw [hc0, abs_zero]
              exact ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h
          rw [hc0, zero_add, hlayer_all]
          let eNeg := subNatEmb (m_hi - 1)
          have hsupp_neg : ∀ m ∉ Set.range eNeg,
              stoppedVal F (m + 1) n x - stoppedVal F m n x = 0 := fun m hm ↦ by
            have hge : m_hi ≤ m := by
              by_contra hlt; push Not at hlt
              exact hm ⟨(m_hi - 1 - m).toNat, by simp [eNeg]; omega⟩
            rw [hm_hi (m + 1) (by omega), hm_hi m hge, sub_self]
          rw [← embedding_tsum_eq eNeg hsupp_neg]
          have hsum_neg : Summable
              (fun k : ℕ ↦ stoppedVal F (eNeg k + 1) n x - stoppedVal F (eNeg k) n x) :=
            (embedding_summable_iff eNeg hsupp_neg).mpr
              (by rw [← hlayer_all]; exact hsig_has.summable)
          have hlim0 : Tendsto (fun N : ℕ ↦ stoppedVal F (m_hi - (N : ℤ)) n x) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (g := fun N : ℕ ↦ 3 * (2 : ℝ) ^ ((m_hi - (N : ℤ) : ℤ) : ℝ))
              (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
            · rw [Real.norm_eq_abs]
              have hc0_le : |F 0 0| ≤ (2 : ℝ) ^ (((m_hi - (N : ℤ)) + 1 : ℤ) : ℝ) := by
                rw [show F 0 0 = 0 from hc0, abs_zero]; positivity
              exact abs_stoppedVal_le hmart hc0_le n x
            · have hseq : (fun N : ℕ ↦ 3 * (2 : ℝ) ^ ((m_hi - (N : ℤ) : ℤ) : ℝ)) =
                  fun N : ℕ ↦ (3 * (2 : ℝ) ^ (m_hi : ℝ)) * ((2 : ℝ)⁻¹) ^ N := funext fun N ↦ by
                push_cast; rw [Real.rpow_sub zero_lt_two, Real.rpow_natCast, div_eq_mul_inv,
                  inv_pow]; ring
              rw [hseq]
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
                (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (3 * (2 : ℝ) ^ (m_hi : ℝ))
          have ht1 : Tendsto (fun N : ℕ ↦
              ∑ k ∈ Finset.range N, (stoppedVal F (eNeg k + 1) n x - stoppedVal F (eNeg k) n x))
              atTop (𝓝 (F n x)) := by
            have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N,
                (stoppedVal F (eNeg k + 1) n x - stoppedVal F (eNeg k) n x) =
                stoppedVal F m_hi n x - stoppedVal F (m_hi - (N : ℤ)) n x := fun N ↦ by
              have hstep : ∀ k : ℕ, eNeg k + 1 = m_hi - (k : ℤ) := fun k ↦ by simp [eNeg]; omega
              have hstep2 : ∀ k : ℕ, eNeg k = m_hi - ((k + 1 : ℕ) : ℤ) := fun k ↦ by
                simp [eNeg]; omega
              simp_rw [hstep, hstep2]
              exact (Finset.sum_range_sub' (fun k ↦ stoppedVal F (m_hi - (k : ℤ)) n x) N).trans
                (by simp)
            simp_rw [htel, hm_hi m_hi le_rfl]; simpa using tendsto_const_nhds.sub hlim0
          exact tendsto_nhds_unique hsum_neg.hasSum.tendsto_sum_nat ht1
        · obtain ⟨m₀, hm₀_lt, hm₀_le⟩ := exists_int_zpow_lt_and_le (abs_pos.mpr hc0)
          let M_hi : ℤ := max m₀ m_hi
          have hsupp_ico : ∀ m ∉ Finset.Ico m₀ M_hi, layerVal m = 0 := fun m hm ↦ by
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm; dsimp only [layerVal]
            rcases hm with hlt | hge
            · have hnot : ¬ (|c₀| ≤ (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ)) := by
                have := Real.rpow_le_rpow_of_exponent_le one_le_two
                  (Int.cast_le.mpr (show m + 1 ≤ m₀ by omega)); linarith
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
            · split_ifs
              · rw [hm_hi (m + 1) (by omega), hm_hi m (by omega), sub_self]
              · rfl
          rw [tsum_eq_sum hsupp_ico]
          have hcongr_ico : ∑ m ∈ Finset.Ico m₀ M_hi, layerVal m =
              ∑ m ∈ Finset.Ico m₀ M_hi, (stoppedVal F (m + 1) n x - stoppedVal F m n x) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_Ico] at hm; dsimp only [layerVal]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hm₀_le.trans
              (Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr (by omega)))) h
          rw [hcongr_ico]
          obtain ⟨d, hd⟩ : ∃ d : ℕ, M_hi = m₀ + (d : ℤ) := ⟨(M_hi - m₀).toNat, by omega⟩
          have hico_eq : ∑ m ∈ Finset.Ico m₀ M_hi,
              (stoppedVal F (m + 1) n x - stoppedVal F m n x) =
              stoppedVal F M_hi n x - stoppedVal F m₀ n x := by
            have hbi : ∑ m ∈ Finset.Ico m₀ M_hi, (stoppedVal F (m + 1) n x - stoppedVal F m n x) =
                ∑ k ∈ Finset.range d,
                  (stoppedVal F (m₀ + ((k + 1 : ℕ) : ℤ)) n x -
                    stoppedVal F (m₀ + (k : ℤ)) n x) := by
              refine Finset.sum_bij (fun m _ ↦ (m - m₀).toNat) (fun m hm ↦ ?_)
                (fun a ha b hb h ↦ ?_) (fun k hk ↦ ⟨m₀ + (k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by
                  rw [Finset.mem_range] at hk; dsimp [M_hi]; omega⟩, by omega⟩)
                (fun m hm ↦ ?_)
              · rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; dsimp [M_hi] at hm; omega
              · rw [Finset.mem_Ico] at ha hb; omega
              · rw [Finset.mem_Ico] at hm
                have h1 : m₀ + ((m - m₀).toNat : ℤ) = m := by omega
                have h2 : m₀ + (((m - m₀).toNat + 1 : ℕ) : ℤ) = m + 1 := by push_cast; omega
                rw [h1, h2]
            rw [hbi, Finset.sum_range_sub (fun k ↦ stoppedVal F (m₀ + (k : ℤ)) n x) d, ← hd]; simp
          rw [hico_eq, hm_hi M_hi (le_max_right _ _)]
          have hbase_val : stoppedVal F m₀ n x = c₀ := by
            have h0 : (2 : ℝ) ^ (m₀ : ℝ) < |F 0 x| := by rw [hF0_const]; exact hm₀_lt
            have hex0 : ∃ r, hitsLevel F m₀ r x := ⟨0, h0, fun r hr ↦ by omega⟩
            have hfind0 : Nat.find hex0 = 0 :=
              hitsLevel_unique (Nat.find_spec hex0) ⟨h0, fun r hr ↦ by omega⟩
            have hml0 : mergedLevel F m₀ x = some 0 := by
              simp only [mergedLevel, dite_eq_left_iff.mpr (fun h ↦ absurd hex0 h), hfind0]; simp
            rw [stoppedVal_of_some hml0,
              ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le n) h), hF0_const]
          linarith
      have hnone_val : atomLayerCoeff F p none *
          walshPartialSum (2 ^ n) (atomLayerAtom hmart p none) x = c₀ := by
        simp [atomLayerCoeff, atomLayerAtom, walshPartialSum_two_pow_const_one, c₀]
      rw [← htel_total, ← hnone_val]
      let f : AtomDecompIdx → ℝ := fun idx ↦
        atomLayerCoeff F p idx * walshPartialSum (2 ^ n) (atomLayerAtom hmart p idx) x
      have h1 : HasSum (fun idx ↦ if idx = none then f idx else 0) (f none) :=
        hasSum_single none fun idx h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
      have h2 : HasSum (fun idx ↦ if idx = none then 0 else f idx) (∑' m : ℤ, layerVal m) := by
        refine (embedding_hasSum_iff eSome (fun idx hidx ↦ ?_)).mp ?_
        · cases idx with | none => rfl | some p_idx => exact absurd ⟨p_idx, rfl⟩ hidx
        · refine hhas_some.congr_fun fun p_idx ↦ ?_
          simp only [f, eSome, reduceCtorEq, ↓reduceIte]; rfl
      exact (h1.add h2).congr_fun fun idx ↦ by cases idx <;> simp [f]
    · have htsum_eq : (∑' k : ℕ, |c k| ^ p) =
          ∑' idx : AtomDecompIdx, |atomLayerCoeff F p idx| ^ p := by
        rw [← embedding_tsum_eq emb
          (fun k hk ↦ by simp [hc_not_range k hk, Real.zero_rpow hp0.ne'])]
        simp [hc_emb]
      rw [htsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hraw_summable]
      exact htotal_ennreal

/-- Weisz's atomic boundedness criterion: any sublinear operator `T` from `H_p(G)` (`0 < p ≤ 1`)
to nonnegative measurable functions on `G` satisfying the uniform `L^∞` atom bound `(C_inf * B)^p`
and the off-support `L^1` atom bound `C_atom` satisfies
`∫⁻ x, T F x ∂haar ≤ ((C_inf^p + C_atom) * (2 * 9^p / (1 - 2^{-p}))) ‖F‖_{H_p}^p`. -/
theorem lintegral_rpow_le_of_isDyadicHardyAtom {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {T : (ℕ → CantorDyadicGroup → ℝ) → CantorDyadicGroup → ℝ≥0∞}
    (hT_zero : T 0 = 0)
    (hT_meas : ∀ {a : CantorDyadicGroup → ℝ}, IsDyadicHardyAtom p a →
      Measurable (T (fun n y ↦ walshPartialSum (2 ^ n) a y)))
    (hT_sub : ∀ (c : ℕ → ℝ) (a : ℕ → CantorDyadicGroup → ℝ) (F : ℕ → CantorDyadicGroup → ℝ),
      (∀ k, IsDyadicHardyAtom p (a k)) → Summable (fun k ↦ |c k| ^ p) →
      (∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x)) →
      ∀ x, T F x ≤ ∑' k, ENNReal.ofReal (|c k| ^ p) *
        T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x)
    {C_inf C_atom : ℝ} (hC_inf : 0 ≤ C_inf) (hC_atom : 0 ≤ C_atom)
    (hT_linf : ∀ {a : CantorDyadicGroup → ℝ}, IsDyadicHardyAtom p a →
      ∀ {B : ℝ}, (∀ x, |a x| ≤ B) →
      ∀ x, T (fun n y ↦ walshPartialSum (2 ^ n) a y) x ≤ ENNReal.ofReal ((C_inf * B) ^ p))
    (hT_atom : ∀ {M : ℕ} {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ},
      1 ≤ M → Measurable a → (∀ x ∉ dyadicCoset M x₀, a x = 0) →
      (∫ x in dyadicCoset M x₀, a x ∂haar = 0) →
      (∀ x, |a x| ≤ (2 : ℝ) ^ ((M : ℝ) / p)) →
      ∫⁻ x in (dyadicCoset M x₀)ᶜ, T (fun n y ↦ walshPartialSum (2 ^ n) a y) x ∂haar ≤
        ENNReal.ofReal C_atom)
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy p F) :
    ∫⁻ x, T F x ∂haar ≤
      ENNReal.ofReal ((C_inf ^ p + C_atom) * (2 * (9 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p)))) *
        eDyadicHardyQuasiNorm p F := by
  by_cases hF0 : F = 0
  · simp [hF0, hT_zero]
  · obtain ⟨c, a, ha, hc_sum, hF_sum, hc_bound⟩ := exists_dyadicHardyAtom_decomp hp0 hp1 hF
    let C₀ := 2 * (9 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))
    have hatom_int : ∀ k, ∫⁻ x, T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ∂haar ≤
        ENNReal.ofReal (C_inf ^ p + C_atom) := fun k ↦ by
      rcases ha k with h1 | ⟨M, x₀, hmeas, hsupp, hmean, hbdd⟩
      · refine (lintegral_mono fun x ↦ hT_linf (ha k) (B := 1) (fun y ↦ by simp [h1]) x).trans ?_
        simp only [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hC_atom)
      · rw [← lintegral_add_compl (T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y))
          (measurableSet_dyadicCoset M x₀)]
        have hin : ∫⁻ x in dyadicCoset M x₀,
            T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ∂haar ≤ ENNReal.ofReal (C_inf ^ p) := by
          refine (setLIntegral_mono' (measurableSet_dyadicCoset M x₀)
            fun x _ ↦ hT_linf (ha k) hbdd x).trans_eq ?_
          rw [setLIntegral_const, Real.mul_rpow hC_inf (by positivity),
            ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast,
            ENNReal.ofReal_mul (Real.rpow_nonneg hC_inf p), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat, haar_dyadicCoset, mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel (by positivity) ENNReal.ofNat_ne_top, one_pow, mul_one]
        have hout : ∫⁻ x in (dyadicCoset M x₀)ᶜ,
            T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ∂haar ≤ ENNReal.ofReal C_atom := by
          rcases Nat.eq_zero_or_pos M with rfl | hM1
          · simp [dyadicCoset_zero_left]
          · exact hT_atom hM1 hmeas hsupp hmean hbdd
        exact (add_le_add hin hout).trans_eq
          (ENNReal.ofReal_add (Real.rpow_nonneg hC_inf p) hC_atom).symm
    have hC₀_nn : 0 ≤ C₀ := div_nonneg (by positivity)
      (by have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0); linarith)
    calc ∫⁻ x, T F x ∂haar
        ≤ ∫⁻ x, ∑' k, ENNReal.ofReal (|c k| ^ p) *
            T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ∂haar :=
          lintegral_mono (hT_sub c a F ha hc_sum hF_sum)
      _ = ∑' k, ENNReal.ofReal (|c k| ^ p) *
            ∫⁻ x, T (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ∂haar := by
          rw [lintegral_tsum fun k ↦ ((hT_meas (ha k)).const_mul _).aemeasurable]
          exact tsum_congr fun k ↦ lintegral_const_mul _ (hT_meas (ha k))
      _ ≤ (∑' k, ENNReal.ofReal (|c k| ^ p)) * ENNReal.ofReal (C_inf ^ p + C_atom) :=
          (tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hatom_int k) zero_le).trans_eq
            ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k, |c k| ^ p) * ENNReal.ofReal (C_inf ^ p + C_atom) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hc_sum]
      _ ≤ (ENNReal.ofReal C₀ * eDyadicHardyQuasiNorm p F) * ENNReal.ofReal (C_inf ^ p + C_atom) :=
          mul_le_mul_of_nonneg_right hc_bound zero_le
      _ = ENNReal.ofReal ((C_inf ^ p + C_atom) * C₀) * eDyadicHardyQuasiNorm p F := by
          rw [mul_comm (ENNReal.ofReal C₀), mul_assoc, ← ENNReal.ofReal_mul hC₀_nn, mul_comm C₀,
            mul_comm (eDyadicHardyQuasiNorm p F)]

end CantorDyadicGroup
