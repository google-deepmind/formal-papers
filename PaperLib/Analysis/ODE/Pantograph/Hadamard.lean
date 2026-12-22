module

public import PaperLib.Analysis.ODE.Pantograph.BinomialDeformedPoly
public import PaperLib.Analysis.ODE.Pantograph.DeformedExp

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hadamard Factorization of Mahler's Deformed Exponential

Establishes locally uniform convergence of the rescaled binomial deformed polynomials
$F_{N, p}(z / N) \to f_p(z)$ as $N \to \infty$ for $|p| \le 1$, and proves by Tychonoff
sequential compactness that for every $0 < p < 1$ Mahler's deformed exponential $f_p$ admits the
real-rooted Hadamard infinite product factorization
\[
  f_p(z) = \prod_{i=0}^{\infty} \left(1 - \frac{z}{a_i}\right)
  = \prod_{i=0}^{\infty} (1 + c_i z), \qquad c_i = -\frac{1}{a_i} > 0,
\]
with $c_{i+1} \le p c_i$, $c_i \le p^i$, exact simplicity of every zero, all elementary symmetric
series $\sigma_k(c) = p^{\binom{k}{2}} / k!$, $\sum_{i=0}^{\infty} c_i = 1$,
$\sum_{i=0}^{\infty} c_i^2 = 1 - p$, and $c_0 \ge 1 - p$, together with the concrete
$p = 1 / 2$ benchmark $a_0 \in [-2, -1)$.

## Main declarations

- `Pantograph.tendsto_aeval_div_natCast_binomDeformedPoly`: pointwise convergence
  `F_{N, p}(z / N) → deformedExp p z` as `N → ∞` for `|p| ≤ 1`.
- `Pantograph.exists_deformedExp_hadamard_reciprocals`, `Pantograph.deformedExpReciprocals`,
  `Pantograph.deformedExpRoots`, `Pantograph.deformedExpRoots_def`: strictly decreasing positive
  reciprocal roots `(c_i)` and negative real roots `(a_i = -1 / c_i)` of `deformedExp p`.
- `Pantograph.hasProd_deformedExp`,
  `Pantograph.tprod_one_add_deformedExpReciprocals_eq_deformedExp`,
  `Pantograph.hasProd_one_sub_div_deformedExpRoots`,
  `Pantograph.tprod_one_sub_div_deformedExpRoots_eq_deformedExp`,
  `Pantograph.hasProd_realDeformedExp`,
  `Pantograph.tprod_one_add_deformedExpReciprocals_eq_realDeformedExp`,
  `Pantograph.deformedExp_eq_zero_iff`, `Pantograph.realDeformedExp_eq_zero_iff`,
  `Pantograph.im_eq_zero_of_deformedExp_eq_zero`, `Pantograph.re_neg_of_deformedExp_eq_zero`,
  `Pantograph.deriv_deformedExp_deformedExpRoots_ne_zero`: Hadamard product representations over
  `ℂ` and `ℝ`, complete zero characterization, and simplicity of every zero.
- `Pantograph.summable_prod_deformedExpReciprocals_card`,
  `Pantograph.tsum_prod_deformedExpReciprocals_card`, `Pantograph.hasSum_deformedExpReciprocals`,
  `Pantograph.tsum_deformedExpReciprocals`, `Pantograph.summable_sq_deformedExpReciprocals`,
  `Pantograph.tsum_sq_deformedExpReciprocals`, `Pantograph.deformedExpReciprocals_le_zero`,
  `Pantograph.one_sub_le_deformedExpReciprocals_zero`,
  `Pantograph.deformedExpRoots_half_zero_mem_Ico`: elementary symmetric series identities,
  `∑' i, c_i = 1`, `∑' i, c_i^2 = 1 - p`, `1 - p ≤ c_0`, and the `p = 1 / 2` benchmark.

## References

* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Metric Polynomial Set Topology
open scoped BigOperators Nat NNReal ENNReal

namespace Pantograph

open PaperLib.Pantograph

private lemma tendsto_choose_div_pow (j : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.choose j : ℝ) / (N : ℝ) ^ j) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have hdesc_le : ∀ N : ℕ, (N.descFactorial j : ℝ) ≤ (N : ℝ) ^ j := fun N ↦ by
    exact_mod_cast Nat.descFactorial_le_pow N j
  have hdesc_tendsto : Tendsto (fun N : ℕ ↦ (N.descFactorial j : ℝ) / (N : ℝ) ^ j)
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ ↦ (1 - (j : ℝ) / (N : ℝ)) ^ j) (h := fun _ : ℕ ↦ (1 : ℝ)) ?_
      tendsto_const_nhds ?_ ?_
    · have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1; simpa using h1.pow j
    · filter_upwards [eventually_ge_atTop (max 1 j)] with N hN
      have hN1 : 1 ≤ N := le_of_max_le_left hN
      have hjN : j ≤ N := le_of_max_le_right hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [show (1 - (j : ℝ) / (N : ℝ)) ^ j = ((N : ℝ) - (j : ℝ)) ^ j / (N : ℝ) ^ j by
        rw [← div_pow, sub_div, div_self hN_pos.ne'],
        div_le_div_iff_of_pos_right (pow_pos hN_pos j)]
      have hbase : (N : ℝ) - (j : ℝ) ≤ ((N + 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ N + 1), Nat.cast_add, Nat.cast_one]; linarith
      have hnonneg : 0 ≤ (N : ℝ) - (j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hjN)
      exact (pow_le_pow_left₀ hnonneg hbase j).trans
        (by exact_mod_cast Nat.pow_sub_le_descFactorial N j)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact (div_le_one (pow_pos (Nat.cast_pos.mpr hN) j)).mpr (hdesc_le N)
  have hrel : ∀ N : ℕ, (N.choose j : ℝ) / (N : ℝ) ^ j =
      (1 / (j.factorial : ℝ)) * ((N.descFactorial j : ℝ) / (N : ℝ) ^ j) := fun N ↦ by
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hid : (N.descFactorial j : ℝ) = (j.factorial : ℝ) * (N.choose j : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N j
    rw [hid]; field_simp [hfac_ne]
  simp_rw [hrel]; simpa using hdesc_tendsto.const_mul (1 / (j.factorial : ℝ))

private lemma choose_div_pow_le_inv_factorial (N j : ℕ) :
    (N.choose j : ℝ) / (N : ℝ) ^ j ≤ 1 / (j.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_div]; positivity
  · rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hN) j)
      (Nat.cast_pos.mpr (Nat.factorial_pos j)), one_mul, mul_comm,
      show (j.factorial : ℝ) * (N.choose j : ℝ) = (N.descFactorial j : ℝ) by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N j).symm]
    exact_mod_cast Nat.descFactorial_le_pow N j

/-- For `|p| ≤ 1` and every `z : ℂ`, the rescaled binomial deformed polynomials `F_{N, p}(z / N)`
converge to Mahler's deformed exponential `deformedExp p z` as `N → ∞`. -/
theorem tendsto_aeval_div_natCast_binomDeformedPoly {p : ℝ} (hp : |p| ≤ 1) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ Polynomial.aeval (z / (N : ℂ)) (binomDeformedPoly p N))
      atTop (𝓝 (deformedExp (p : ℂ) z)) := by
  let f : ℕ → ℕ → ℂ := fun N j ↦
    ((N.choose j : ℂ) / (N : ℂ) ^ j) * (p : ℂ) ^ j.choose 2 * z ^ j
  let g : ℕ → ℂ := fun j ↦ (p : ℂ) ^ j.choose 2 / (j.factorial : ℂ) * z ^ j
  let bound : ℕ → ℝ := fun j ↦ ‖z‖ ^ j / (j.factorial : ℝ)
  have hlim : ∀ j : ℕ, Tendsto (fun N : ℕ ↦ f N j) atTop (𝓝 (g j)) := fun j ↦ by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_choose_div_pow j)
    have hm : Tendsto (fun N : ℕ ↦ f N j) atTop
        (𝓝 (((1 / (j.factorial : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ j.choose 2 * z ^ j)) := by
      refine ((hc.mul_const ((p : ℂ) ^ j.choose 2)).mul_const (z ^ j)).congr fun N ↦ ?_
      dsimp [f, Function.comp_def]; push_cast; rfl
    have htarget : (((1 / (j.factorial : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ j.choose 2 * z ^ j) = g j := by
      dsimp [g]; push_cast; ring
    rwa [htarget] at hm
  have hle : ∀ N j : ℕ, ‖f N j‖ ≤ bound j := fun N j ↦ by
    dsimp [f, bound]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h1 := choose_div_pow_le_inv_factorial N j
    have h2 : |p| ^ j.choose 2 ≤ 1 := pow_le_one₀ (abs_nonneg p) hp
    calc (N.choose j : ℝ) / (N : ℝ) ^ j * |p| ^ j.choose 2 * ‖z‖ ^ j
        ≤ 1 / (j.factorial : ℝ) * 1 * ‖z‖ ^ j := by gcongr
      _ = ‖z‖ ^ j / (j.factorial : ℝ) := by ring
  have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial ‖z‖) hlim
    (Eventually.of_forall hle)
  rw [← deformedExp_def] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [tsum_eq_sum (s := Finset.range (N + 1)), aeval_binomDeformedPoly]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; rw [div_pow]; ring
  · intro j hj
    have hgt : N < j := by rw [Finset.mem_range, not_lt] at hj; omega
    simp [f, Nat.choose_eq_zero_of_lt hgt]

/-- **Existence of the Hadamard reciprocal-root sequence for `deformedExp`**: for `0 < p < 1`,
there exists a strictly decreasing sequence `c : ℕ → ℝ` of positive real numbers satisfying
`c (i + 1) ≤ p * c i`, `c i ≤ p ^ i`, `Summable c`, and
`(∏' i : ℕ, (1 + (c i : ℂ) * z)) = deformedExp p z` for every `z : ℂ`. -/
theorem exists_deformedExp_hadamard_reciprocals {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℕ → ℝ,
      (∀ i : ℕ, 0 < c i) ∧
      StrictAnti c ∧
      (∀ i : ℕ, c (i + 1) ≤ p * c i) ∧
      (∀ i : ℕ, c i ≤ p ^ i) ∧
      Summable c ∧
      (∀ z : ℂ, (∏' i : ℕ, (1 + (c i : ℂ) * z)) = deformedExp (p : ℂ) z) := by
  let u : ℕ → ℕ → ℝ := fun m i ↦
    if hi : i < m + 1 then binomDeformedPolyReciprocals p hp0 hp1 (m + 1) (by omega) ⟨i, hi⟩ else 0
  let K : Set (ℕ → ℝ) := Set.pi Set.univ fun i : ℕ ↦ Set.Icc (0 : ℝ) (p ^ i)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_mem : ∀ m : ℕ, u m ∈ K := fun m i _ ↦ by
    dsimp [u]; split_ifs with hi
    · exact ⟨(binomDeformedPolyReciprocals_pos p hp0 hp1 (m + 1) (by omega) ⟨i, hi⟩).le,
        binomDeformedPolyReciprocals_le_pow p hp0 hp1 (m + 1) (by omega) ⟨i, hi⟩⟩
    · exact ⟨le_rfl, pow_nonneg hp0.le i⟩
  rcases hK_compact.tendsto_subseq hu_mem with ⟨c, hc_mem, ns, hns_mono, hns_lim⟩
  have hc_coord : ∀ i : ℕ, Tendsto (fun k : ℕ ↦ u (ns k) i) atTop (𝓝 (c i)) :=
    tendsto_pi_nhds.mp hns_lim
  have hc_nonneg : ∀ i : ℕ, 0 ≤ c i := fun i ↦ (hc_mem i (Set.mem_univ i)).1
  have hc_le_pow : ∀ i : ℕ, c i ≤ p ^ i := fun i ↦ (hc_mem i (Set.mem_univ i)).2
  have hu_succ_le : ∀ m i : ℕ, u m (i + 1) ≤ p * u m i := fun m i ↦ by
    by_cases hi1 : i + 1 < m + 1
    · have hi0 : i < m + 1 := by omega
      simp only [u, hi1, hi0, ↓reduceDIte]
      exact (binomDeformedPolyReciprocals_succ_lt p hp0 hp1 (m + 1) (by omega) i hi1).le
    · simp only [u, hi1, ↓reduceDIte]
      by_cases hi0 : i < m + 1
      · simp only [hi0, ↓reduceDIte]
        exact mul_nonneg hp0.le
          (binomDeformedPolyReciprocals_pos p hp0 hp1 (m + 1) (by omega) ⟨i, hi0⟩).le
      · simp [hi0]
  have hc_succ_le : ∀ i : ℕ, c (i + 1) ≤ p * c i := fun i ↦
    le_of_tendsto_of_tendsto (hc_coord (i + 1)) ((hc_coord i).const_mul p)
      (Eventually.of_forall fun k ↦ hu_succ_le (ns k) i)
  have hp_sum : Summable (fun i : ℕ ↦ p ^ i) := summable_geometric_of_lt_one hp0.le hp1
  have hc_sum : Summable c := Summable.of_nonneg_of_le hc_nonneg hc_le_pow hp_sum
  have htprod_eq : ∀ z : ℂ, (∏' i : ℕ, (1 + (c i : ℂ) * z)) = deformedExp (p : ℂ) z := fun z ↦ by
    have hprod_lim : Tendsto (fun k : ℕ ↦ ∏' i : ℕ, (1 + (u (ns k) i : ℂ) * z)) atTop
        (𝓝 (∏' i : ℕ, (1 + (c i : ℂ) * z))) :=
      tendsto_tprod_one_add_of_dominated_convergence (bound := fun i : ℕ ↦ p ^ i * ‖z‖)
        (hp_sum.mul_right ‖z‖)
        (fun i ↦ (Complex.continuous_ofReal.continuousAt.tendsto.comp (hc_coord i)).mul_const z)
        (Eventually.of_forall fun k i ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hu_mem (ns k) i (Set.mem_univ i)).1]
          exact mul_le_mul_of_nonneg_right (hu_mem (ns k) i (Set.mem_univ i)).2 (norm_nonneg z))
    have hprod_eq_poly : ∀ k : ℕ, (∏' i : ℕ, (1 + (u (ns k) i : ℂ) * z)) =
        Polynomial.aeval (z / ((ns k + 1 : ℕ) : ℂ)) (binomDeformedPoly p (ns k + 1)) := fun k ↦ by
      rw [tprod_eq_prod (s := Finset.range (ns k + 1))]
      · rw [aeval_div_natCast_binomDeformedPoly p hp0 hp1 (ns k + 1) (by omega) z,
          ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [u, j.isLt, ↓reduceDIte]
      · intro i hi
        have hge : ¬ (i < ns k + 1) := by rwa [Finset.mem_range] at hi
        simp only [u, hge, ↓reduceDIte]
        simp
    simp_rw [hprod_eq_poly] at hprod_lim
    have hN_mono : StrictMono (fun k : ℕ ↦ ns k + 1) := fun a b hab ↦
      Nat.add_lt_add_right (hns_mono hab) 1
    exact tendsto_nhds_unique hprod_lim <|
      (tendsto_aeval_div_natCast_binomDeformedPoly (abs_le.mpr ⟨by linarith, hp1.le⟩) z).comp
        hN_mono.tendsto_atTop
  have hc_pos : ∀ i : ℕ, 0 < c i := fun M ↦ by
    rcases lt_or_eq_of_le (hc_nonneg M) with hpos | hzero
    · exact hpos
    · exfalso
      have hzero_tail : ∀ d : ℕ, c (M + d) = 0 := by
        intro d; induction d with
        | zero => simpa using hzero.symm
        | succ d ih =>
          have hle := hc_succ_le (M + d); rw [ih, mul_zero] at hle
          exact le_antisymm (by simpa [Nat.add_assoc] using hle) (hc_nonneg _)
      set C_M : ℝ := p ^ (M + 1).choose 2 / ((M + 1).factorial : ℝ)
      have hCM_pos : 0 < C_M :=
        div_pos (pow_pos hp0 _) (Nat.cast_pos.mpr (Nat.factorial_pos (M + 1)))
      set x : ℝ := max 1 ((2 : ℝ) ^ M / C_M + 1)
      have hx1 : 1 ≤ x := le_max_left _ _
      have hx_gt : (2 : ℝ) ^ M / C_M + 1 ≤ x := le_max_right _ _
      have hx_pos : 0 < x := by linarith
      have hreal_eq : realDeformedExp p x = ∏ i ∈ Finset.range M, (1 + c i * x) := by
        apply Complex.ofReal_inj.mp
        rw [ofReal_realDeformedExp, ← htprod_eq (x : ℂ), tprod_eq_prod (s := Finset.range M)]
        · push_cast; rfl
        · intro i hi
          have hge : M ≤ i := Nat.not_lt.mp (by rwa [Finset.mem_range] at hi)
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
          simp [hzero_tail d]
      have hprod_le : (∏ i ∈ Finset.range M, (1 + c i * x)) ≤ (2 : ℝ) ^ M * x ^ M := by
        calc (∏ i ∈ Finset.range M, (1 + c i * x))
            ≤ ∏ _i ∈ Finset.range M, (2 * x) := Finset.prod_le_prod₀ (fun i _ ↦ by
                have := hc_nonneg i; positivity) fun i _ ↦ by
                have hci1 : c i ≤ 1 := (hc_le_pow i).trans (pow_le_one₀ hp0.le hp1.le)
                have hcx : c i * x ≤ 1 * x := mul_le_mul_of_nonneg_right hci1 hx_pos.le
                linarith
          _ = (2 * x) ^ M := by simp
          _ = (2 : ℝ) ^ M * x ^ M := mul_pow 2 x M
      have hterm_le : C_M * x ^ (M + 1) ≤ realDeformedExp p x := by
        rw [realDeformedExp_def]
        exact Summable.le_tsum (summable_realDeformedExp_term (abs_le.mpr ⟨by linarith, hp1.le⟩) x)
          (M + 1) fun j _ ↦ by positivity
      have hCMx : (2 : ℝ) ^ M < C_M * x := by
        have h := mul_le_mul_of_nonneg_left hx_gt hCM_pos.le
        rw [mul_add, mul_div_cancel₀ _ hCM_pos.ne', mul_one] at h; linarith
      have hstrict : (2 : ℝ) ^ M * x ^ M < C_M * x ^ (M + 1) := by
        rw [pow_succ', ← mul_assoc]; exact mul_lt_mul_of_pos_right hCMx (pow_pos hx_pos M)
      linarith
  have hc_anti : StrictAnti c :=
    strictAnti_nat_of_succ_lt fun i ↦ (hc_succ_le i).trans_lt (mul_lt_of_lt_one_left (hc_pos i) hp1)
  exact ⟨c, hc_pos, hc_anti, hc_succ_le, hc_le_pow, hc_sum, htprod_eq⟩

/-- The strictly decreasing sequence `c : ℕ → ℝ` of positive reciprocal roots (`c_i = -1 / a_i`)
in the Hadamard product factorization of Mahler's deformed exponential `deformedExp p` for
`0 < p < 1`. -/
noncomputable def deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ℕ → ℝ :=
  Classical.choose (exists_deformedExp_hadamard_reciprocals hp0 hp1)

/-- The strictly decreasing sequence `a : ℕ → ℝ` of negative real zeros (`a_i = -1 / c_i`) of
Mahler's deformed exponential `deformedExp p` for `0 < p < 1`. -/
noncomputable def deformedExpRoots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) : ℝ :=
  -(1 / deformedExpReciprocals p hp0 hp1 i)

/-- Definitional unfolding of `Pantograph.deformedExpRoots`. -/
theorem deformedExpRoots_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpRoots p hp0 hp1 i = -(1 / deformedExpReciprocals p hp0 hp1 i) := by rfl

/-- Every Hadamard reciprocal root `c_i` of `deformedExp p` is strictly positive. -/
theorem deformedExpReciprocals_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    0 < deformedExpReciprocals p hp0 hp1 i :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).1 i

/-- `deformedExpReciprocals p hp0 hp1` is strictly decreasing. -/
theorem strictAnti_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAnti (deformedExpReciprocals p hp0 hp1) :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).2.1

/-- Every consecutive pair in `deformedExpReciprocals` satisfies `c (i + 1) ≤ p * c i`. -/
theorem deformedExpReciprocals_succ_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpReciprocals p hp0 hp1 (i + 1) ≤ p * deformedExpReciprocals p hp0 hp1 i :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).2.2.1 i

/-- Geometric upper bound `c i ≤ p ^ i` on `deformedExpReciprocals`. -/
theorem deformedExpReciprocals_le_pow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpReciprocals p hp0 hp1 i ≤ p ^ i :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).2.2.2.1 i

/-- The Hadamard reciprocal-root sequence `deformedExpReciprocals` is summable. -/
theorem summable_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (deformedExpReciprocals p hp0 hp1) :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).2.2.2.2.1

/-- **Hadamard product identity (`tprod` form)**: for `0 < p < 1` and every `z : ℂ`,
`∏' i : ℕ, (1 + c_i z) = deformedExp p z`. -/
theorem tprod_one_add_deformedExpReciprocals_eq_deformedExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (z : ℂ) :
    (∏' i : ℕ, (1 + (deformedExpReciprocals p hp0 hp1 i : ℂ) * z)) = deformedExp (p : ℂ) z :=
  (Classical.choose_spec (exists_deformedExp_hadamard_reciprocals hp0 hp1)).2.2.2.2.2 z

private lemma summable_norm_deformedExpReciprocals_mul (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (z : ℂ) : Summable (fun i : ℕ ↦ ‖(deformedExpReciprocals p hp0 hp1 i : ℂ) * z‖) := by
  have heq : (fun i : ℕ ↦ ‖(deformedExpReciprocals p hp0 hp1 i : ℂ) * z‖) =
      fun i : ℕ ↦ deformedExpReciprocals p hp0 hp1 i * ‖z‖ := funext fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (deformedExpReciprocals_pos p hp0 hp1 i)]
  rw [heq]; exact (summable_deformedExpReciprocals p hp0 hp1).mul_right ‖z‖

/-- **Hadamard product convergence (`HasProd` form)**: for `0 < p < 1` and every `z : ℂ`,
`HasProd (fun i : ℕ ↦ 1 + c_i z) (deformedExp p z)`. -/
theorem hasProd_deformedExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : ℂ) :
    HasProd (fun i : ℕ ↦ 1 + (deformedExpReciprocals p hp0 hp1 i : ℂ) * z)
      (deformedExp (p : ℂ) z) := by
  rw [← tprod_one_add_deformedExpReciprocals_eq_deformedExp p hp0 hp1 z]
  exact (multipliable_one_add_of_summable
    (summable_norm_deformedExpReciprocals_mul p hp0 hp1 z)).hasProd

/-- Every entry of `deformedExpRoots` is strictly negative. -/
theorem deformedExpRoots_neg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpRoots p hp0 hp1 i < 0 := by
  rw [deformedExpRoots_def]
  linarith [div_pos zero_lt_one (deformedExpReciprocals_pos p hp0 hp1 i)]

/-- `deformedExpRoots p hp0 hp1` is strictly decreasing (`0 > a_0 > a_1 > ⋯`). -/
theorem strictAnti_deformedExpRoots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAnti (deformedExpRoots p hp0 hp1) := fun i j hij ↦ by
  simp only [deformedExpRoots_def]
  have hinv := one_div_lt_one_div_of_lt (deformedExpReciprocals_pos p hp0 hp1 j)
    (strictAnti_deformedExpReciprocals p hp0 hp1 hij)
  linarith

private lemma one_sub_div_deformedExpRoots_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ)
    (z : ℂ) :
    1 - z / (deformedExpRoots p hp0 hp1 i : ℂ) =
      1 + (deformedExpReciprocals p hp0 hp1 i : ℂ) * z := by
  rw [deformedExpRoots_def]
  have hc_ne : (deformedExpReciprocals p hp0 hp1 i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (deformedExpReciprocals_pos p hp0 hp1 i).ne'
  push_cast; field_simp [hc_ne]; ring

/-- **Hadamard root-factor convergence (`HasProd` form)**: for `0 < p < 1` and every `z : ℂ`,
`HasProd (fun i : ℕ ↦ 1 - z / a_i) (deformedExp p z)`. -/
theorem hasProd_one_sub_div_deformedExpRoots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : ℂ) :
    HasProd (fun i : ℕ ↦ 1 - z / (deformedExpRoots p hp0 hp1 i : ℂ))
      (deformedExp (p : ℂ) z) := by
  simp_rw [one_sub_div_deformedExpRoots_eq]; exact hasProd_deformedExp p hp0 hp1 z

/-- **Hadamard root-factor identity (`tprod` form)**: for `0 < p < 1` and every `z : ℂ`,
`∏' i : ℕ, (1 - z / a_i) = deformedExp p z`. -/
theorem tprod_one_sub_div_deformedExpRoots_eq_deformedExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (z : ℂ) :
    (∏' i : ℕ, (1 - z / (deformedExpRoots p hp0 hp1 i : ℂ))) = deformedExp (p : ℂ) z :=
  (hasProd_one_sub_div_deformedExpRoots p hp0 hp1 z).tprod_eq

/-- **Real Hadamard product convergence (`HasProd` form)**: for `0 < p < 1` and every `x : ℝ`,
`HasProd (fun i : ℕ ↦ 1 + c_i * x) (realDeformedExp p x)`. -/
theorem hasProd_realDeformedExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    HasProd (fun i : ℕ ↦ 1 + deformedExpReciprocals p hp0 hp1 i * x) (realDeformedExp p x) := by
  have hsum : Summable (fun i : ℕ ↦ ‖deformedExpReciprocals p hp0 hp1 i * x‖) := by
    have heq : (fun i : ℕ ↦ ‖deformedExpReciprocals p hp0 hp1 i * x‖) =
        fun i : ℕ ↦ deformedExpReciprocals p hp0 hp1 i * |x| := funext fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (deformedExpReciprocals_pos p hp0 hp1 i)]
    rw [heq]; exact (summable_deformedExpReciprocals p hp0 hp1).mul_right |x|
  obtain ⟨L, hL⟩ := multipliable_one_add_of_summable hsum
  have hL_complex : HasProd (fun i : ℕ ↦ 1 + (deformedExpReciprocals p hp0 hp1 i : ℂ) * (x : ℂ))
      (L : ℂ) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hL).congr fun s ↦ by simp
  have hL_eq : (L : ℂ) = (realDeformedExp p x : ℂ) := by
    rw [ofReal_realDeformedExp]
    exact tendsto_nhds_unique hL_complex (hasProd_deformedExp p hp0 hp1 (x : ℂ))
  rwa [Complex.ofReal_inj.mp hL_eq] at hL

/-- **Real Hadamard product identity (`tprod` form)**: for `0 < p < 1` and every `x : ℝ`,
`∏' i : ℕ, (1 + c_i * x) = realDeformedExp p x`. -/
theorem tprod_one_add_deformedExpReciprocals_eq_realDeformedExp (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (x : ℝ) :
    (∏' i : ℕ, (1 + deformedExpReciprocals p hp0 hp1 i * x)) = realDeformedExp p x :=
  (hasProd_realDeformedExp p hp0 hp1 x).tprod_eq

/-- **Complex zero characterization**: for `0 < p < 1` and `z : ℂ`, `deformedExp p z = 0` if and
only if `z = a_i` for some `i : ℕ`. -/
theorem deformedExp_eq_zero_iff (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : ℂ) :
    deformedExp (p : ℂ) z = 0 ↔ ∃ i : ℕ, z = (deformedExpRoots p hp0 hp1 i : ℂ) := by
  rw [← tprod_one_add_deformedExpReciprocals_eq_deformedExp p hp0 hp1 z]
  have hfac_zero : ∀ i : ℕ, 1 + (deformedExpReciprocals p hp0 hp1 i : ℂ) * z = 0 ↔
      z = (deformedExpRoots p hp0 hp1 i : ℂ) := fun i ↦ by
    rw [← one_sub_div_deformedExpRoots_eq]
    have ha_ne : (deformedExpRoots p hp0 hp1 i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (deformedExpRoots_neg p hp0 hp1 i).ne
    exact ⟨fun h ↦ (div_eq_one_iff_eq ha_ne).mp (sub_eq_zero.mp h).symm,
      fun h ↦ by rw [h, div_self ha_ne, sub_self]⟩
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ tprod_of_exists_eq_zero ⟨i, (hfac_zero i).mpr hi⟩⟩
  by_contra! hne
  exact tprod_one_add_ne_zero_of_summable (fun i hi ↦ hne i ((hfac_zero i).mp hi))
    (summable_norm_deformedExpReciprocals_mul p hp0 hp1 z) h0

/-- **Real zero characterization**: for `0 < p < 1` and `x : ℝ`, `realDeformedExp p x = 0` if and
only if `x = a_i` for some `i : ℕ`. -/
theorem realDeformedExp_eq_zero_iff (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    realDeformedExp p x = 0 ↔ ∃ i : ℕ, x = deformedExpRoots p hp0 hp1 i := by
  rw [← Complex.ofReal_inj, Complex.ofReal_zero, ofReal_realDeformedExp,
    deformedExp_eq_zero_iff p hp0 hp1 (x : ℂ)]
  simp only [Complex.ofReal_inj]

/-- Every complex zero of `deformedExp p` (`0 < p < 1`) lies on the real axis. -/
theorem im_eq_zero_of_deformedExp_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : deformedExp (p : ℂ) z = 0) : z.im = 0 := by
  obtain ⟨i, rfl⟩ := (deformedExp_eq_zero_iff p hp0 hp1 z).mp hz
  exact Complex.ofReal_im _

/-- Every complex zero of `deformedExp p` (`0 < p < 1`) has strictly negative real part. -/
theorem re_neg_of_deformedExp_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : deformedExp (p : ℂ) z = 0) : z.re < 0 := by
  obtain ⟨i, rfl⟩ := (deformedExp_eq_zero_iff p hp0 hp1 z).mp hz
  simpa using deformedExpRoots_neg p hp0 hp1 i

/-- **Simplicity of every zero of `deformedExp`**: for `0 < p < 1` and every `i : ℕ`,
`deriv (deformedExp p) a_i ≠ 0`. -/
theorem deriv_deformedExp_deformedExpRoots_ne_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deriv (deformedExp (p : ℂ)) (deformedExpRoots p hp0 hp1 i : ℂ) ≠ 0 := by
  classical
  set c := deformedExpReciprocals p hp0 hp1
  set ai : ℂ := (deformedExpRoots p hp0 hp1 i : ℂ)
  let d : ℕ → ℝ := Function.update c i 0
  have hd_nonneg : ∀ j : ℕ, 0 ≤ d j := fun j ↦ by
    dsimp [d]; by_cases hji : j = i
    · simp [hji]
    · rw [Function.update_of_ne hji]; exact (deformedExpReciprocals_pos p hp0 hp1 j).le
  have hd_le_c : ∀ j : ℕ, d j ≤ c j := fun j ↦ by
    dsimp [d]; by_cases hji : j = i
    · rw [hji, Function.update_self]; exact (deformedExpReciprocals_pos p hp0 hp1 i).le
    · rw [Function.update_of_ne hji]
  have hd_sum : Summable d :=
    Summable.of_nonneg_of_le hd_nonneg hd_le_c (summable_deformedExpReciprocals p hp0 hp1)
  let g : ℂ → ℂ := fun z ↦ ∏' j : ℕ, (1 + (d j : ℂ) * z)
  have hg_hasProd : ∀ z : ℂ, HasProd (fun j : ℕ ↦ 1 + (d j : ℂ) * z) (g z) := fun z ↦ by
    have hsum : Summable (fun j : ℕ ↦ ‖(d j : ℂ) * z‖) := by
      have heq : (fun j : ℕ ↦ ‖(d j : ℂ) * z‖) = fun j : ℕ ↦ d j * ‖z‖ := funext fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nonneg j)]
      rw [heq]; exact hd_sum.mul_right ‖z‖
    exact (multipliable_one_add_of_summable hsum).hasProd
  have hf_eq : deformedExp (p : ℂ) = ((fun z : ℂ ↦ 1 + (c i : ℂ) * z) * g) := by
    ext z; change deformedExp (p : ℂ) z = (1 + (c i : ℂ) * z) * g z
    refine tendsto_nhds_unique (hasProd_deformedExp p hp0 hp1 z)
      (((hg_hasProd z).const_mul (1 + (c i : ℂ) * z)).congr' ?_)
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
    have hi_mem : i ∈ s := Finset.singleton_subset_iff.mp hs
    rw [← Finset.mul_prod_erase s (fun j ↦ 1 + (c j : ℂ) * z) hi_mem,
      ← Finset.mul_prod_erase s (fun j ↦ 1 + (d j : ℂ) * z) hi_mem,
      show 1 + (d i : ℂ) * z = 1 by simp [d], one_mul]
    congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [d, Finset.ne_of_mem_erase hj]
  let R : ℝ := ‖ai‖ + 1
  let U : Set ℂ := Metric.ball 0 R
  have hg_diffAt : DifferentiableAt ℂ g ai := by
    have hloc : HasProdLocallyUniformlyOn (fun j w ↦ 1 + (d j : ℂ) * w) g U :=
      Summable.hasProdLocallyUniformlyOn_nat_one_add (u := fun j ↦ d j * R) Metric.isOpen_ball
        (hd_sum.mul_right R)
        (Eventually.of_forall fun j w hw ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nonneg j)]
          exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (hd_nonneg j))
        (fun j ↦ (continuous_const.mul continuous_id).continuousOn)
    have hfin_diff : ∀ s : Finset ℕ,
        DifferentiableOn ℂ (fun w : ℂ ↦ ∏ j ∈ s, (1 + (d j : ℂ) * w)) U := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        have hlin : DifferentiableOn ℂ (fun w : ℂ ↦ 1 + (d a : ℂ) * w) U :=
          (differentiableOn_const (1 : ℂ)).add
            ((differentiableOn_const ((d a : ℂ))).mul differentiableOn_id)
        exact (hlin.mul ih).congr fun w _ ↦ Finset.prod_insert ha
    have hdiffOn : DifferentiableOn ℂ g U :=
      (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc).differentiableOn
        (Eventually.of_forall hfin_diff) Metric.isOpen_ball
    exact hdiffOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; dsimp [R]; linarith))
  have hg_ai_ne : g ai ≠ 0 := by
    have hsum : Summable (fun j : ℕ ↦ ‖(d j : ℂ) * ai‖) := by
      have heq : (fun j : ℕ ↦ ‖(d j : ℂ) * ai‖) = fun j : ℕ ↦ d j * ‖ai‖ := funext fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nonneg j)]
      rw [heq]; exact hd_sum.mul_right ‖ai‖
    refine tprod_one_add_ne_zero_of_summable (fun j hj0 ↦ ?_) hsum
    by_cases hji : j = i
    · simp [d, hji] at hj0
    · simp only [d, Function.update_of_ne hji] at hj0
      have hfac := one_sub_div_deformedExpRoots_eq p hp0 hp1 j ai
      dsimp [c] at hj0; rw [← hfac, sub_eq_zero] at hj0
      have haj_ne : (deformedExpRoots p hp0 hp1 j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (deformedExpRoots_neg p hp0 hp1 j).ne
      have heq_real : deformedExpRoots p hp0 hp1 i = deformedExpRoots p hp0 hp1 j :=
        Complex.ofReal_inj.mp ((div_eq_one_iff_eq haj_ne).mp hj0.symm)
      exact hji ((strictAnti_deformedExpRoots p hp0 hp1).injective heq_real).symm
  have hlin_zero : 1 + (c i : ℂ) * ai = 0 := by
    dsimp [c, ai]
    rw [← one_sub_div_deformedExpRoots_eq p hp0 hp1 i (deformedExpRoots p hp0 hp1 i : ℂ),
      div_self (Complex.ofReal_ne_zero.mpr (deformedExpRoots_neg p hp0 hp1 i).ne), sub_self]
  have hlin_deriv : HasDerivAt (fun z : ℂ ↦ 1 + (c i : ℂ) * z) (c i : ℂ) ai := by
    simpa using ((hasDerivAt_id ai).const_mul (c i : ℂ)).const_add (1 : ℂ)
  have hprod_deriv := hlin_deriv.mul hg_diffAt.hasDerivAt
  rw [hlin_zero, zero_mul, add_zero] at hprod_deriv
  rw [hf_eq, hprod_deriv.deriv]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (deformedExpReciprocals_pos p hp0 hp1 i).ne')
    hg_ai_ne

/-- **Summability of the `k`-th elementary symmetric series**: for `0 < p < 1` and every `k : ℕ`,
the family `A ↦ ∏ j ∈ A.1, c j` over `{A : Finset ℕ // A.card = k}` is summable. -/
theorem summable_prod_deformedExpReciprocals_card (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Summable (fun A : {A : Finset ℕ // A.card = k} ↦
      ∏ j ∈ A.val, deformedExpReciprocals p hp0 hp1 j) :=
  (summable_finsetProd_of_summable_nonneg
    (fun i ↦ (deformedExpReciprocals_pos p hp0 hp1 i).le)
    (summable_deformedExpReciprocals p hp0 hp1)).comp_injective Subtype.val_injective

/-- **Elementary symmetric series identity**: for `0 < p < 1` and every `k : ℕ`,
`∑' A : {A : Finset ℕ // A.card = k}, ∏ j ∈ A.1, c j = p ^ k.choose 2 / k!`. -/
theorem tsum_prod_deformedExpReciprocals_card (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (∑' A : {A : Finset ℕ // A.card = k},
      ∏ j ∈ A.val, deformedExpReciprocals p hp0 hp1 j) =
      p ^ k.choose 2 / (k.factorial : ℝ) := by
  set c := deformedExpReciprocals p hp0 hp1
  let σ : ℕ → ℝ := fun m ↦ ∑' A : {A : Finset ℕ // A.card = m}, ∏ j ∈ A.val, c j
  have hσ_nonneg : ∀ m : ℕ, 0 ≤ σ m := fun m ↦
    tsum_nonneg fun A ↦ Finset.prod_nonneg fun j _ ↦ (deformedExpReciprocals_pos p hp0 hp1 j).le
  let e : (Σ m : ℕ, {A : Finset ℕ // A.card = m}) ≃ Finset ℕ :=
    Equiv.sigmaFiberEquiv Finset.card
  let S : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun m : ℕ ↦ (σ m : ℂ))
  have hS_rad : S.radius = ∞ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    have hfin_sum : Summable (fun A : Finset ℕ ↦ ∏ j ∈ A, (c j * (r : ℝ))) :=
      summable_finsetProd_of_summable_nonneg
        (fun j ↦ mul_nonneg (deformedExpReciprocals_pos p hp0 hp1 j).le r.coe_nonneg)
        ((summable_deformedExpReciprocals p hp0 hp1).mul_right (r : ℝ))
    have hsig_sum : Summable (fun x : Σ m : ℕ, {A : Finset ℕ // A.card = m} ↦
        ∏ j ∈ x.2.val, (c j * (r : ℝ))) := e.summable_iff.mpr hfin_sum
    refine hsig_sum.sigma.congr fun m ↦ ?_
    calc (∑' A : {A : Finset ℕ // A.card = m}, ∏ j ∈ A.val, (c j * (r : ℝ)))
        = ∑' A : {A : Finset ℕ // A.card = m}, (∏ j ∈ A.val, c j) * (r : ℝ) ^ m :=
          tsum_congr fun A ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, A.property]
      _ = σ m * (r : ℝ) ^ m := tsum_mul_right
      _ = ‖S m‖ * (r : ℝ) ^ m := by
          rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hσ_nonneg m)]
  have hS_ball : HasFPowerSeriesOnBall (deformedExp (p : ℂ)) S 0 ∞ := by
    have hball := S.hasFPowerSeriesOnBall (by rw [hS_rad]; exact ENNReal.coe_lt_top)
    rw [hS_rad] at hball
    refine hball.congr fun z _ ↦ ?_
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    have hfin_cz : Summable (fun A : Finset ℕ ↦ ∏ j ∈ A, ((c j : ℂ) * z)) :=
      summable_finsetProd_of_summable_norm (summable_norm_deformedExpReciprocals_mul p hp0 hp1 z)
    have hsig_cz : Summable (fun x : Σ m : ℕ, {A : Finset ℕ // A.card = m} ↦
        ∏ j ∈ x.2.val, ((c j : ℂ) * z)) := e.summable_iff.mpr hfin_cz
    have htsum_eq : (∑' A : Finset ℕ, ∏ j ∈ A, ((c j : ℂ) * z)) =
        ∑' (m : ℕ) (A : {A : Finset ℕ // A.card = m}), ∏ j ∈ A.val, ((c j : ℂ) * z) := by
      rw [← e.tsum_eq]
      exact hsig_cz.tsum_sigma
    rw [← tprod_one_add_deformedExpReciprocals_eq_deformedExp p hp0 hp1 z,
      tprod_one_add hfin_cz, htsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [σ]
    rw [smul_eq_mul, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun A ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, A.property, Complex.ofReal_prod]
  have hp_norm : ‖(p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, hp1.le⟩
  have heq_series : S = deformedExpSeries (p : ℂ) :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries ⟨∞, hS_ball⟩
      (hasFPowerSeriesAt_deformedExp hp_norm)
  rw [deformedExpSeries_def] at heq_series
  have heq_fun : (fun m : ℕ ↦ (σ m : ℂ)) = fun j : ℕ ↦ (p : ℂ) ^ j.choose 2 / (j.factorial : ℂ) :=
    (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ (fun m : ℕ ↦ (σ m : ℂ)) _).mp heq_series
  have hk_eq := congrFun heq_fun k
  have hk_real : ((σ k : ℝ) : ℂ) = ((p ^ k.choose 2 / (k.factorial : ℝ) : ℝ) : ℂ) := by
    simpa using hk_eq
  exact Complex.ofReal_inj.mp hk_real

/-- **Unit sum of Hadamard reciprocal roots (`tsum` form)**: for `0 < p < 1`,
`∑' i : ℕ, c_i = 1`. -/
theorem tsum_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∑' i : ℕ, deformedExpReciprocals p hp0 hp1 i) = 1 := by
  let e1 : ℕ ≃ {A : Finset ℕ // A.card = 1} :=
    { toFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
      invFun := fun A ↦ A.val.min' (Finset.card_pos.mp (by rw [A.property]; exact zero_lt_one))
      left_inv := fun i ↦ by simp
      right_inv := fun A ↦ by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp A.property; ext y; simp [hx] }
  have h1 := tsum_prod_deformedExpReciprocals_card p hp0 hp1 1
  have hc12 : Nat.choose 1 2 = 0 := by decide
  rw [hc12, pow_zero, Nat.factorial_one, Nat.cast_one, div_one] at h1
  rw [← h1, ← e1.tsum_eq]
  exact tsum_congr fun i ↦ by simp [e1]

/-- **Unit sum of Hadamard reciprocal roots (`HasSum` form)**: for `0 < p < 1`,
`HasSum (deformedExpReciprocals p hp0 hp1) 1`. -/
theorem hasSum_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (deformedExpReciprocals p hp0 hp1) 1 := by
  rw [← tsum_deformedExpReciprocals p hp0 hp1]
  exact (summable_deformedExpReciprocals p hp0 hp1).hasSum

/-- Every entry of `deformedExpReciprocals` is bounded above by `c_0`. -/
theorem deformedExpReciprocals_le_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpReciprocals p hp0 hp1 i ≤ deformedExpReciprocals p hp0 hp1 0 :=
  (strictAnti_deformedExpReciprocals p hp0 hp1).antitone (Nat.zero_le i)

/-- Every Hadamard reciprocal root `c_i` satisfies `c_i < 1`. -/
theorem deformedExpReciprocals_lt_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    deformedExpReciprocals p hp0 hp1 i < 1 := by
  have hc01 : deformedExpReciprocals p hp0 hp1 0 + deformedExpReciprocals p hp0 hp1 1 ≤ 1 := by
    rw [← tsum_deformedExpReciprocals p hp0 hp1,
      show deformedExpReciprocals p hp0 hp1 0 + deformedExpReciprocals p hp0 hp1 1 =
        ∑ j ∈ ({0, 1} : Finset ℕ), deformedExpReciprocals p hp0 hp1 j by simp]
    exact (summable_deformedExpReciprocals p hp0 hp1).sum_le_tsum ({0, 1} : Finset ℕ)
      fun j _ ↦ (deformedExpReciprocals_pos p hp0 hp1 j).le
  have hc1_pos := deformedExpReciprocals_pos p hp0 hp1 1
  exact (deformedExpReciprocals_le_zero p hp0 hp1 i).trans_lt (by linarith)

/-- The squares of `deformedExpReciprocals` are summable. -/
theorem summable_sq_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun i : ℕ ↦ (deformedExpReciprocals p hp0 hp1 i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    (summable_deformedExpReciprocals p hp0 hp1)
  nlinarith [(deformedExpReciprocals_lt_one p hp0 hp1 i).le,
    (deformedExpReciprocals_pos p hp0 hp1 i).le]

/-- **Sum of squares of Hadamard reciprocal roots**: for `0 < p < 1`,
`∑' i : ℕ, c_i ^ 2 = 1 - p`. -/
theorem tsum_sq_deformedExpReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∑' i : ℕ, (deformedExpReciprocals p hp0 hp1 i) ^ 2) = 1 - p := by
  classical
  set c := deformedExpReciprocals p hp0 hp1
  have hc_sum : Summable c := summable_deformedExpReciprocals p hp0 hp1
  have hc_nonneg : ∀ i : ℕ, 0 ≤ c i := fun i ↦ (deformedExpReciprocals_pos p hp0 hp1 i).le
  have hprod_sum : Summable (fun x : ℕ × ℕ ↦ c x.1 * c x.2) :=
    Summable.mul_of_nonneg hc_sum hc_sum hc_nonneg hc_nonneg
  have hmul_eq : (1 : ℝ) = ∑' x : ℕ × ℕ, c x.1 * c x.2 := by
    have h := hc_sum.tsum_mul_tsum hc_sum hprod_sum
    rwa [tsum_deformedExpReciprocals p hp0 hp1, one_mul] at h
  let S_diag : Set (ℕ × ℕ) := {x : ℕ × ℕ | x.1 = x.2}
  have hsplit_diag := Summable.tsum_add_tsum_compl (s := S_diag)
    (hprod_sum.comp_injective Subtype.val_injective)
    (hprod_sum.comp_injective Subtype.val_injective)
  let ediag : ℕ ≃ S_diag :=
    { toFun := fun i ↦ ⟨(i, i), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by dsimp [S_diag] at hab; subst hab; rfl }
  have hdiag_eq : (∑' x : S_diag, c x.val.1 * c x.val.2) = ∑' i : ℕ, c i ^ 2 := by
    rw [← ediag.tsum_eq]; exact tsum_congr fun i ↦ (sq (c i)).symm
  have hoff_sum : Summable (fun x : ↑S_diagᶜ ↦ c x.val.1 * c x.val.2) :=
    hprod_sum.comp_injective Subtype.val_injective
  let S_lt : Set (↑S_diagᶜ) := {x : ↑S_diagᶜ | x.val.1 < x.val.2}
  have hsplit_lt := Summable.tsum_add_tsum_compl (s := S_lt)
    (hoff_sum.comp_injective Subtype.val_injective)
    (hoff_sum.comp_injective Subtype.val_injective)
  let elt1 : S_lt ≃ {x : ℕ × ℕ // x.1 < x.2} :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.ne⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let elt2 : ↑S_ltᶜ ≃ {x : ℕ × ℕ // x.1 < x.2} :=
    { toFun := fun x ↦ ⟨(x.val.val.2, x.val.val.1), by
        have hne : x.val.val.1 ≠ x.val.val.2 := x.val.property
        have hnlt : ¬ (x.val.val.1 < x.val.val.2) := x.property
        omega⟩
      invFun := fun y ↦ ⟨⟨(y.val.2, y.val.1), y.property.ne'⟩, not_lt_of_gt y.property⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hbij : Function.Bijective
      (fun x : {x : ℕ × ℕ // x.1 < x.2} ↦
        (⟨{x.val.1, x.val.2}, Finset.card_pair x.property.ne⟩ : {A : Finset ℕ // A.card = 2})) := by
    refine ⟨fun ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
    · have hset : ({a₁, b₁} : Finset ℕ) = {a₂, b₂} := Subtype.mk.inj heq
      have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by simpa using Finset.ext_iff.mp hset a₁
      have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by simpa using Finset.ext_iff.mp hset b₁
      have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := by simpa using (Finset.ext_iff.mp hset a₂).symm
      have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := by simpa using (Finset.ext_iff.mp hset b₂).symm
      ext <;> dsimp at h₁ h₂ ⊢ <;> omega
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨⟨(a, b), hlt⟩, rfl⟩
      · exact absurd rfl hab
      · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩
  let epair := Equiv.ofBijective _ hbij
  have hlt_eq_σ2 : (∑' x : {x : ℕ × ℕ // x.1 < x.2}, c x.val.1 * c x.val.2) = p / 2 := by
    have hσ2 := tsum_prod_deformedExpReciprocals_card p hp0 hp1 2
    have hc22 : Nat.choose 2 2 = 1 := by decide
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hc22, pow_one, hfac2] at hσ2
    rw [← hσ2, ← epair.tsum_eq]
    exact tsum_congr fun x ↦ (Finset.prod_pair x.property.ne).symm
  have hpart1 : (∑' x : S_lt, c x.val.val.1 * c x.val.val.2) = p / 2 := by
    rw [← hlt_eq_σ2, ← elt1.tsum_eq]; rfl
  have hpart2 : (∑' x : ↑S_ltᶜ, c x.val.val.1 * c x.val.val.2) = p / 2 := by
    rw [← hlt_eq_σ2, ← elt2.tsum_eq]; exact tsum_congr fun _ ↦ mul_comm _ _
  rw [hpart1, hpart2] at hsplit_lt
  rw [hdiag_eq, ← hsplit_lt, ← hmul_eq] at hsplit_diag
  linarith

/-- **Lower bound on the largest reciprocal root `c_0`**: for `0 < p < 1`,
`1 - p ≤ deformedExpReciprocals p hp0 hp1 0`. -/
theorem one_sub_le_deformedExpReciprocals_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - p ≤ deformedExpReciprocals p hp0 hp1 0 := by
  set c := deformedExpReciprocals p hp0 hp1
  rw [← tsum_sq_deformedExpReciprocals p hp0 hp1]
  have hle : (∑' i : ℕ, c i ^ 2) ≤ ∑' i : ℕ, c 0 * c i :=
    Summable.tsum_le_tsum
      (fun i ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (deformedExpReciprocals_le_zero p hp0 hp1 i)
          (deformedExpReciprocals_pos p hp0 hp1 i).le)
      (summable_sq_deformedExpReciprocals p hp0 hp1)
      ((summable_deformedExpReciprocals p hp0 hp1).mul_left (c 0))
  calc (∑' i : ℕ, c i ^ 2) ≤ ∑' i : ℕ, c 0 * c i := hle
    _ = c 0 * ∑' i : ℕ, c i := tsum_mul_left
    _ = c 0 := by rw [tsum_deformedExpReciprocals p hp0 hp1, mul_one]

/-- **Intended-domain benchmark at `p = 1 / 2`**: the least-magnitude negative zero `a_0` of
Mahler's deformed exponential `deformedExp (1 / 2)` lies in `[-2, -1)`. -/
theorem deformedExpRoots_half_zero_mem_Ico :
    deformedExpRoots (1 / 2) (by norm_num) (by norm_num) 0 ∈ Set.Ico (-2 : ℝ) (-1) := by
  set c0 := deformedExpReciprocals (1 / 2) (by norm_num) (by norm_num) 0
  have hc0_ge : 1 / 2 ≤ c0 := by
    linarith [one_sub_le_deformedExpReciprocals_zero (1 / 2) (by norm_num) (by norm_num)]
  have hc0_lt : c0 < 1 := deformedExpReciprocals_lt_one (1 / 2) (by norm_num) (by norm_num) 0
  have hc0_pos : 0 < c0 := deformedExpReciprocals_pos (1 / 2) (by norm_num) (by norm_num) 0
  rw [Set.mem_Ico, deformedExpRoots_def]
  exact ⟨by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hc0_ge],
    by linarith [one_div_lt_one_div_of_lt hc0_pos hc0_lt]⟩

end Pantograph
