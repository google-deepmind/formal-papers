module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import PaperLib.Combinatorics.Additive.Schnirelmann
import PaperLib.NumberTheory.Analytic.WeylSum.Differencing
import PaperLib.NumberTheory.Analytic.WeylSum.MajorArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.SumFourSquares

/-!
# Mean-Value Bounds for Waring Counts and Hilbert's Waring Theorem

This module proves Hilbert's Waring theorem unconditionally by combining Hardy–Littlewood Farey
dissection of the $L^{2s}$ circle mean value of degree-$k$ Weyl sums with Shnirel'man's additive
basis theorem, and develops the basic API, lower bounds, $k = 0$ sharpness counterexample, and
exact small-exponent evaluations for Waring's constant `Nat.waringNumber`.

## Main declarations

- `CircleMethod.exists_sum_waringRepCountTrunc_sq_le`: Hardy–Littlewood $L^2$ mean-value upper
  bound $\sum_{N=1}^{s P^k} R_{s,k}(N; P)^2 \le C P^{2s - k}$ for $k \ge 2$ and
  $s \ge 2 k \cdot 2^k$.
- `Nat.waringNumber`, `Nat.waringNumber_def`: Waring's constant $g(k)$, defined as the least
  $g \in \mathbb{N}$ such that every natural number is a sum of $g$ $k$-th powers.
- `Nat.hilbert_waring`, `Nat.exists_sum_pow_waringNumber`, `Nat.waringNumber_le_of_forall_exists`:
  Hilbert's Waring theorem for every $k \ge 1$ and the extremal characterization of $g(k)$.
- `Nat.one_le_waringNumber`, `Nat.two_pow_le_waringNumber`: lower bounds $1 \le g(k)$ ($k \ge 1$)
  and $2^k \le g(k)$ ($k \ge 2$).
- `Nat.not_exists_bound_sum_pow_zero`, `Nat.waringNumber_zero`, `Nat.waringNumber_one`,
  `Nat.waringNumber_two`: $k = 0$ sharpness counterexample and exact values $g(0) = 0$,
  $g(1) = 1$, and $g(2) = 4$.

## References

* Vitaly Aksenov, Eve Bodnia, Michael H. Freedman, Michael Mulligan, *Compression is all you
  need: Modeling Mathematics*, arXiv:2603.20396 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2603.20396):
  https://github.com/Aksenov239/lean-fun/blob/toy-math-model/LeanFun/theorem1.lean.
-/

public section

namespace CircleMethod

/-! ### Parseval identity and Farey mean-value upper bound -/

private lemma prod_stdExp_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, stdExp_add]

private lemma integral_zero_one_stdExp_mul_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp (α * m) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    set F : ℝ → ℂ := fun α ↦ stdExp (α * m) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (α * m)) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (m : ℝ)) (1 * (m : ℝ)) α :=
        (hasDerivAt_id α).mul_const (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp (α * m)).scomp α hlin).div_const c
      have hd_eq : ((1 * (m : ℝ)) • (2 * Real.pi * Complex.I * stdExp (α * m))) / c =
          stdExp (α * m) := by rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun α : ℝ ↦ stdExp (α * m)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun α : ℝ ↦ stdExp (α * m)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [one_mul, zero_mul]

private lemma sum_pow_mem_Icc {s k P : ℕ} (hs : 1 ≤ s)
    {x : Fin s → ℕ} (hx : x ∈ Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P) :
    (∑ i : Fin s, x i ^ k) ∈ Finset.Icc 1 (s * P ^ k) := by
  rw [Fintype.mem_piFinset] at hx
  let i₀ : Fin s := ⟨0, hs⟩
  have hlo : 1 ≤ ∑ i : Fin s, x i ^ k :=
    (one_le_pow₀ (Finset.mem_Icc.mp (hx i₀)).1).trans
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i ^ k)) (Finset.mem_univ i₀))
  have hhi : ∑ i : Fin s, x i ^ k ≤ s * P ^ k :=
    (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Finset.mem_Icc.mp (hx i)).2 k).trans_eq
      (by simp)
  exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

private lemma sum_waringRepCountTrunc_eq_pow {s k P : ℕ} (hs : 1 ≤ s) (hP : 1 ≤ P) :
    ∑ N ∈ Finset.Icc 1 (s * P ^ k), waringRepCountTrunc s k N P = P ^ s := by
  set B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P
  have hmaps : ∀ x ∈ B, (∑ i : Fin s, x i ^ k) ∈ Finset.Icc 1 (s * P ^ k) :=
    fun _ hx ↦ sum_pow_mem_Icc hs hx
  have hcardB : B.card = P ^ s := by
    dsimp [B]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc, show P + 1 - 1 = P by omega]
  simp_rw [waringRepCountTrunc_def]
  exact (Finset.card_eq_sum_card_fiberwise hmaps).symm.trans hcardB

private lemma sum_waringRepCountTrunc_sq_eq_card {s k P : ℕ} (hs : 1 ≤ s) :
    ∑ N ∈ Finset.Icc 1 (s * P ^ k), waringRepCountTrunc s k N P ^ 2 =
      (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P) ×ˢ
        (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P)).filter
          fun p ↦ ∑ i, p.1 i ^ k = ∑ i, p.2 i ^ k).card := by
  set B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P
  set f : (Fin s → ℕ) → ℕ := fun x ↦ ∑ i, x i ^ k
  have hmaps : ∀ x ∈ B, f x ∈ Finset.Icc 1 (s * P ^ k) := fun _ hx ↦ sum_pow_mem_Icc hs hx
  have hprod : ((B ×ˢ B).filter fun p ↦ f p.1 = f p.2).card =
      ∑ x ∈ B, (B.filter fun y ↦ f y = f x).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [eq_comm]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  have hconst : ∑ x ∈ B.filter (fun x ↦ f x = N), (B.filter fun y ↦ f y = f x).card =
      ∑ _x ∈ B.filter (fun x ↦ f x = N), (B.filter fun y ↦ f y = N).card :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, sq, waringRepCountTrunc_def]

private lemma sum_waringRepCountTrunc_sq_eq_integral {s k P : ℕ} (hs : 1 ≤ s) :
    ∑ N ∈ Finset.Icc 1 (s * P ^ k), (waringRepCountTrunc s k N P : ℝ) ^ 2 =
      ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 * s) := by
  set B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P
  set f : (Fin s → ℕ) → ℕ := fun x ↦ ∑ i, x i ^ k
  have hweyl_pow : ∀ α : ℝ, weylSum k P α ^ s = ∑ x ∈ B, stdExp (α * (f x : ℝ)) := fun α ↦ by
    have hpow : weylSum k P α ^ s =
        ∏ _i : Fin s, ∑ m ∈ Finset.Icc 1 P, stdExp (α * (m : ℝ) ^ k) := by
      rw [weylSum_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [prod_stdExp_finset, ← Finset.mul_sum]; dsimp [f]; push_cast; rfl
  have hexpand : ∀ α : ℝ, ((‖weylSum k P α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ p ∈ B ×ˢ B, stdExp (α * (((f p.1 : ℤ) - (f p.2 : ℤ) : ℤ) : ℝ)) := fun α ↦ by
    have hnorm : ((‖weylSum k P α‖ ^ (2 * s) : ℝ) : ℂ) =
        weylSum k P α ^ s * star (weylSum k P α ^ s) := by
      rw [mul_comm 2 s, pow_mul, ← norm_pow, Complex.ofReal_pow, Complex.star_def,
        Complex.mul_conj']
    rw [hnorm, hweyl_pow α, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_stdExp, ← stdExp_add]; congr 1; push_cast; ring
  have hintC : ∫ α in (0 : ℝ)..1, ((‖weylSum k P α‖ ^ (2 * s) : ℝ) : ℂ) =
      (((B ×ˢ B).filter fun p ↦ f p.1 = f p.2).card : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦ (by fun_prop : Continuous fun α : ℝ ↦
      stdExp (α * (((f p.1 : ℤ) - (f p.2 : ℤ) : ℤ) : ℝ))).intervalIntegrable 0 1]
    simp_rw [integral_zero_one_stdExp_mul_int]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : f p.1 = f p.2
    · simp [hp]
    · have hne : ((f p.1 : ℤ) - (f p.2 : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne hp)
      simp [hp, hne]
  rw [intervalIntegral.integral_ofReal] at hintC
  have hreal : (∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 * s)) =
      (((B ×ˢ B).filter fun p ↦ f p.1 = f p.2).card : ℝ) :=
    Complex.ofReal_injective (hintC.trans (Complex.ofReal_natCast _).symm)
  rw [hreal, ← sum_waringRepCountTrunc_sq_eq_card hs]; push_cast; rfl

private lemma setIntegral_majorArc_real_eq {q a : ℕ} {K : ℝ} {g : ℝ → ℝ}
    (hq1 : 1 ≤ q) (ha : a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q))
    (hK2 : 2 < K) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∫ α in majorArc q a K, g α =
      ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at ha; rcases ha with ⟨⟨ha1, haq⟩, hcop⟩
  by_cases hq_eq : q = 1
  · subst hq_eq
    obtain rfl : a = 1 := le_antisymm haq ha1; have hK_pos : 0 < K := by linarith
    have h1K_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
    have h1K_lt : 1 / K < 1 - 1 / K := by linarith [(one_div_lt_one_div hK_pos two_pos).mpr hK2]
    have hdisj : Disjoint (Set.Icc 0 (1 / K)) (Set.Ico (1 - 1 / K) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
    rw [majorArc_one_one_eq_union hK2, MeasureTheory.setIntegral_union hdisj measurableSet_Ico
      hg_cont.continuousOn.integrableOn_Icc
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
    have hI₁ : ∫ α in Set.Icc 0 (1 / K), g α = ∫ β in (0 : ℝ)..(1 / K), g (1 + β) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1K_pos.le]
      exact intervalIntegral.integral_congr fun β _ ↦ by simpa [add_comm] using (hg_per β).symm
    have hI₂ : ∫ α in Set.Ico (1 - 1 / K) 1, g α = ∫ β in (-(1 / K))..0, g (1 + β) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 1 - 1 / K ≤ 1),
        intervalIntegral.integral_comp_add_left g 1 (a := -(1 / K)) (b := 0)]
      simp [sub_eq_add_neg]
    rw [hI₁, hI₂, add_comm]; simp only [Nat.cast_one, div_one, one_mul]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  · have hq2 : 2 ≤ q := by omega
    have ha_lt : a < q := lt_of_le_of_ne haq (by rintro rfl; rw [Nat.coprime_self] at hcop; omega)
    have hrad_nn : 0 ≤ 1 / ((q : ℝ) * K) := by positivity
    rw [majorArc_eq_Icc hq2 ha1 ha_lt hK2.le, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left g ((a : ℝ) / q)
        (a := -(1 / ((q : ℝ) * K))) (b := 1 / ((q : ℝ) * K)), sub_eq_add_neg]

private lemma integral_zero_one_eq_farey_decomp_real {Q : ℕ} {K : ℝ} {g : ℝ → ℝ}
    (hK : 2 * (Q : ℝ) < K) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∫ α in (0 : ℝ)..1, g α =
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β)) +
      ∫ α in minorArcs Q K, g α := by
  have hint_Ico : MeasureTheory.IntegrableOn g (Set.Ico 0 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← majorArcUnion_union_minorArcs Q K,
    MeasureTheory.setIntegral_union (disjoint_majorArcUnion_minorArcs Q K)
      (measurableSet_minorArcs Q K)
      (hint_Ico.mono_set (majorArcUnion_subset_Ico Q K))
      (hint_Ico.mono_set (minorArcs_subset_Ico Q K))]
  congr 1
  set idx : Finset (Σ _q : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hunion_eq : majorArcUnion Q K = ⋃ p ∈ idx, majorArc p.1 p.2 K := by
    ext α; rw [mem_majorArcUnion_iff]
    simp only [idx, Set.mem_iUnion, Finset.mem_sigma, Finset.mem_filter, Sigma.exists]
    exact ⟨fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩,
      fun ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩⟩
  have hdisj : Set.Pairwise (idx : Set (Σ _q : ℕ, ℕ))
      (Function.onFun Disjoint fun p ↦ majorArc p.1 p.2 K) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, idx] at hp₁ hp₂
    exact disjoint_majorArc hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2 hK fun hprod ↦
      hne (Sigma.ext (Prod.mk.inj hprod).1 (heq_of_eq (Prod.mk.inj hprod).2))
  rw [hunion_eq, MeasureTheory.integral_biUnion_finset idx
      (fun p _ ↦ measurableSet_majorArc p.1 p.2 K) hdisj
      (fun p _ ↦ hint_Ico.mono_set (majorArc_subset_Ico p.1 p.2 K)), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at hq; have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.1.trans hq.2
  exact setIntegral_majorArc_real_eq hq.1 ha (by linarith) hg_cont hg_per

private lemma add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  have hle : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ n
      ≤ (2 * max x y) ^ n := pow_le_pow_left₀ (by positivity) hle n
    _ = 2 ^ n * (max x y) ^ n := mul_pow 2 (max x y) n
    _ ≤ 2 ^ n * (x ^ n + y ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
        · linarith [pow_nonneg hy n]
        · linarith [pow_nonneg hx n]

private lemma sum_Icc_inv_sq_le_two (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · have htelesc : ∀ m : ℕ, ∑ q ∈ Finset.Icc 1 (m + 1), (1 / (q : ℝ) ^ 2) ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m; induction m with
      | zero => norm_num
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, add_comm]
        refine (add_le_add ih le_rfl).trans ?_
        set x : ℝ := ((m + 1 : ℕ) : ℝ)
        have hx : 0 < x := by positivity
        have hstep : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by field_simp; nlinarith
        have hcast : ((m + 2 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
        rw [hcast]; linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ0
    exact (htelesc m).trans (by linarith [show 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity])

private lemma norm_weylOscIntegral_pow_le {k s P : ℕ} (hk : 2 ≤ k) (hs : k ≤ s) (hP : 1 ≤ P)
    (β : ℝ) :
    ‖weylOscIntegral k P β‖ ^ (2 * s) ≤
      2 ^ (2 * s + 1) * (P : ℝ) ^ (2 * s) / (1 + ((P : ℝ) ^ k * β) ^ 2) := by
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hk_pos : (0 : ℝ) < k := by positivity
  set u : ℝ := (P : ℝ) ^ k * |β|
  have hu_nn : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = ((P : ℝ) ^ k * β) ^ 2 := by
    dsimp [u]; rw [mul_pow, sq_abs, ← mul_pow]
  rcases le_or_gt u 1 with hu1 | hu1
  · have htriv : ‖weylOscIntegral k P β‖ ≤ (P : ℝ) := by
      by_cases hβ : β = 0
      · subst hβ; rw [weylOscIntegral_zero_freq, Complex.norm_natCast]
      · exact (norm_weylOscIntegral_le hk hβ).trans (min_le_left _ _)
    have hpow : ‖weylOscIntegral k P β‖ ^ (2 * s) ≤ (P : ℝ) ^ (2 * s) :=
      pow_le_pow_left₀ (norm_nonneg _) htriv (2 * s)
    have hden_pos : 0 < 1 + ((P : ℝ) ^ k * β) ^ 2 := by positivity
    have hden_le : 1 + ((P : ℝ) ^ k * β) ^ 2 ≤ 2 ^ (2 * s + 1) := by
      have h1 : 1 + u ^ 2 ≤ 2 := by nlinarith
      have h2 : (2 : ℝ) ≤ 2 ^ (2 * s + 1) := by
        simpa using (pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 (2 * s)) :
          (2 : ℝ) ^ 1 ≤ 2 ^ (2 * s + 1))
      rw [← hu_sq]; exact h1.trans h2
    exact hpow.trans ((le_div_iff₀ hden_pos).mpr
      ((mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq (mul_comm _ _)))
  · have hβ_pos : 0 < |β| := by
      by_contra! hle
      have h0 : |β| = 0 := le_antisymm hle (abs_nonneg β)
      simp [u, h0] at hu1; linarith
    have hβ_ne : β ≠ 0 := abs_pos.mp hβ_pos
    have hu_rpow : |β| ^ (-(1 / (k : ℝ))) = (P : ℝ) * u ^ (-(1 / (k : ℝ))) := by
      dsimp [u]
      rw [Real.mul_rpow (by positivity) hβ_pos.le, ← Real.rpow_natCast (P : ℝ) k,
        ← Real.rpow_mul hP_pos.le, show (k : ℝ) * -(1 / (k : ℝ)) = -1 by field_simp [hk_pos.ne'],
        Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]
    have hvdc := (norm_weylOscIntegral_le (P := P) hk hβ_ne).trans (min_le_right _ _)
    rw [hu_rpow] at hvdc
    have hvdc_pow : ‖weylOscIntegral k P β‖ ^ (2 * s) ≤
        2 ^ (2 * s) * (P : ℝ) ^ (2 * s) * (u ^ (-(1 / (k : ℝ)))) ^ (2 * s) :=
      (pow_le_pow_left₀ (norm_nonneg _) hvdc (2 * s)).trans_eq (by rw [mul_pow, mul_pow]; ring)
    have hu_exp : (u ^ (-(1 / (k : ℝ)))) ^ (2 * s) ≤ 2 / (1 + ((P : ℝ) ^ k * β) ^ 2) := by
      have hexp_le : -(1 / (k : ℝ)) * ((2 * s : ℕ) : ℝ) ≤ -2 := by
        have hks : (k : ℝ) ≤ s := by exact_mod_cast hs
        push_cast; rw [show -(1 / (k : ℝ)) * (2 * (s : ℝ)) = -(2 * (s : ℝ) / k) by ring]
        linarith [(le_div_iff₀ hk_pos).mpr (by linarith : 2 * (k : ℝ) ≤ 2 * (s : ℝ))]
      calc (u ^ (-(1 / (k : ℝ)))) ^ (2 * s)
          = u ^ (-(1 / (k : ℝ)) * ((2 * s : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hu_nn]
        _ ≤ u ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hexp_le
        _ = (u ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_nn, Real.rpow_natCast]
        _ ≤ 2 / (1 + u ^ 2) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = 2 / (1 + ((P : ℝ) ^ k * β) ^ 2) := by rw [hu_sq]
    exact hvdc_pow.trans ((mul_le_mul_of_nonneg_left hu_exp (by positivity)).trans_eq
      (by rw [pow_succ]; ring))

private lemma continuous_weylOscIntegral_aux (k P : ℕ) : Continuous (weylOscIntegral k P) := by
  rw [show weylOscIntegral k P = fun β : ℝ ↦ ∫ γ in (0 : ℝ)..P, stdExp (β * γ ^ k) from
    funext (weylOscIntegral_def k P)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 P

private lemma le_s_of_weyl_bound {k s : ℕ} (hk : 2 ≤ k) (hs : 2 * k * 2 ^ k ≤ s) :
    2 ≤ s ∧ k ≤ s ∧ k ≤ 2 * s := by
  have h4 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma two_mul_floor_rpow_lt {k P : ℕ} (hk : 2 ≤ k) (hP3 : 3 ≤ P) :
    2 * (⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) < (P : ℝ) ^ ((k : ℝ) - 1 / 4) := by
  have hQ_le : (⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
    Nat.floor_le (by positivity)
  have hP_pos : (0 : ℝ) < P := by positivity
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hP_gt2 : (2 : ℝ) < P := by exact_mod_cast (show 2 < P by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc 2 * (⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ)
      ≤ 2 * (P : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hQ_le zero_le_two
    _ < (P : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_right hP_gt2 (Real.rpow_pos_of_pos hP_pos _)
    _ = (P : ℝ) ^ (5 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_add hP_pos]; norm_num
    _ ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 4) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)

private lemma four_mul_le_mul_weylTheta {k s : ℕ} (hk : 2 ≤ k) (hs : 2 * k * 2 ^ k ≤ s) :
    4 * (k : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)) := by
  have hθ_inv : (2 : ℝ) ^ (1 - (k : ℝ)) = ((2 ^ (k - 1) : ℕ) : ℝ)⁻¹ := by
    rw [show 1 - (k : ℝ) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]; push_cast; rfl
  have hs_eq : 4 * k * 2 ^ (k - 1) ≤ s := by
    have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using pow_succ' 2 (k - 1)
    nlinarith
  have hsR : (4 * (k : ℝ)) * ((2 ^ (k - 1) : ℕ) : ℝ) ≤ s := by exact_mod_cast hs_eq
  rw [hθ_inv]; exact (le_div_iff₀ (by positivity)).mpr hsR

private lemma integral_weylOscIntegral_pow_le {k s P : ℕ} (hk : 2 ≤ k) (hs : k ≤ s) (hP : 1 ≤ P)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ β in (-R)..R, ‖weylOscIntegral k P β‖ ^ (2 * s) ≤
      2 ^ (2 * s + 1) * Real.pi * (P : ℝ) ^ (2 * s - k) := by
  set A : ℝ := (P : ℝ) ^ k
  have hA_pos : 0 < A := by have : (0 : ℝ) < P := Nat.cast_pos.mpr hP; positivity
  have hosc_cont : Continuous fun β : ℝ ↦ ‖weylOscIntegral k P β‖ ^ (2 * s) :=
    (continuous_norm.comp (continuous_weylOscIntegral_aux k P)).pow (2 * s)
  have hmaj_cont : Continuous fun β : ℝ ↦
      (2 : ℝ) ^ (2 * s + 1) * (P : ℝ) ^ (2 * s) / (1 + (A * β) ^ 2) :=
    continuous_const.div (by fun_prop) fun _ ↦ by positivity
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -R ≤ R) (hosc_cont.intervalIntegrable (-R) R)
    (hmaj_cont.intervalIntegrable (-R) R) fun β _ ↦ norm_weylOscIntegral_pow_le hk hs hP β
  set F : ℝ → ℝ := fun β ↦ A⁻¹ * Real.arctan (A * β)
  have hF_deriv : ∀ β ∈ Set.uIcc (-R) R, HasDerivAt F (1 / (1 + (A * β) ^ 2)) β := fun β _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ A * t) A β := by simpa using (hasDerivAt_id β).const_mul A
    have h2 := ((Real.hasDerivAt_arctan (A * β)).comp β h1).const_mul A⁻¹
    have hd : A⁻¹ * (1 / (1 + (A * β) ^ 2) * A) = 1 / (1 + (A * β) ^ 2) := by
      field_simp [hA_pos.ne']
    simpa only [Function.comp_def, hd] using h2
  have hint_rat : IntervalIntegrable (fun β : ℝ ↦ 1 / (1 + (A * β) ^ 2))
      MeasureTheory.volume (-R) R :=
    (continuous_const.div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rat
  have harctan_le : F R - F (-R) ≤ Real.pi / A := by
    dsimp [F]; rw [← mul_sub, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.arctan_lt_pi_div_two (A * R), Real.neg_pi_div_two_lt_arctan (A * (-R))])
      (inv_nonneg.mpr hA_pos.le)
  have hrew : ∫ β in (-R)..R, (2 : ℝ) ^ (2 * s + 1) * (P : ℝ) ^ (2 * s) / (1 + (A * β) ^ 2) =
      (2 : ℝ) ^ (2 * s + 1) * (P : ℝ) ^ (2 * s) * (F R - F (-R)) := by
    rw [show (fun β : ℝ ↦ (2 : ℝ) ^ (2 * s + 1) * (P : ℝ) ^ (2 * s) / (1 + (A * β) ^ 2)) =
      fun β : ℝ ↦ ((2 : ℝ) ^ (2 * s + 1) * (P : ℝ) ^ (2 * s)) * (1 / (1 + (A * β) ^ 2)) by
        ext β; ring,
      intervalIntegral.integral_const_mul, hFTC]
  have hP_split : (P : ℝ) ^ (2 * s) = (P : ℝ) ^ (2 * s - k) * A := by
    dsimp [A]; rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ 2 * s)]
  exact hmono.trans ((hrew ▸ mul_le_mul_of_nonneg_left harctan_le (by positivity)).trans_eq
    (by rw [hP_split]; field_simp [hA_pos.ne']))

private lemma minorArcs_integral_weylSum_pow_le {k s P : ℕ} (hk : 2 ≤ k)
    (hs : 2 * k * 2 ^ k ≤ s) (hP3 : 3 ≤ P) {C_W : ℝ} (hC_W_pos : 0 < C_W)
    (hweyl : ∀ (P' q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P' → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖weylSum k P' α‖ ≤ C_W * (P' : ℝ) ^ (1 + (2 : ℝ) ^ (1 - (k : ℝ)) / 8) *
          ((q : ℝ)⁻¹ + (P' : ℝ)⁻¹ + (q : ℝ) / (P' : ℝ) ^ k) ^ ((2 : ℝ) ^ (1 - (k : ℝ)))) :
    ∫ α in minorArcs ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊ ((P : ℝ) ^ ((k : ℝ) - 1 / 4)),
      ‖weylSum k P α‖ ^ (2 * s) ≤
      ((3 : ℝ) ^ ((2 : ℝ) ^ (1 - (k : ℝ))) * C_W) ^ (2 * s) * (P : ℝ) ^ (2 * s - k) := by
  set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hP_pos : (0 : ℝ) < P := by positivity
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  set Q : ℕ := ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 4)
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr (Real.one_le_rpow hP1 (by positivity))
  have hK_gt : 2 * (Q : ℝ) < K := two_mul_floor_rpow_lt hk hP3
  have hsθ : 4 * (k : ℝ) ≤ (s : ℝ) * θ := four_mul_le_mul_weylTheta hk hs
  have hk2s : k ≤ 2 * s := (le_s_of_weyl_bound hk hs).2.2
  set M_pt : ℝ := ((3 : ℝ) ^ θ * C_W) ^ (2 * s) * (P : ℝ) ^ (2 * s - k)
  have hpt : ∀ α ∈ minorArcs Q K, ‖weylSum k P α‖ ^ (2 * s) ≤ M_pt := fun α hα ↦ by
    obtain ⟨q, a, hcop, hQq, hqK, happrox⟩ := exists_rat_approx_of_mem_minorArcs hQ1 hK_gt hα
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have happrox_q2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
      happrox.trans (one_div_le_one_div_of_le (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hqK hq_pos.le))
    have hw := hweyl P q a α (by omega) hq1 hcop happrox_q2
    have hq_gt : (P : ℝ) ^ (1 / 4 : ℝ) < q :=
      (Nat.lt_floor_add_one ((P : ℝ) ^ (1 / 4 : ℝ))).trans_le
        (by exact_mod_cast (show Q + 1 ≤ q by omega))
    have hW1 : (q : ℝ)⁻¹ ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hP_pos.le]
      exact (inv_le_inv₀ hq_pos (Real.rpow_pos_of_pos hP_pos _)).mpr hq_gt.le
    have hW2 : (P : ℝ)⁻¹ ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hW3 : (q : ℝ) / (P : ℝ) ^ k ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (div_le_div_of_nonneg_right hqK (by positivity)).trans_eq
        (by dsimp [K]; rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_sub hP_pos]; congr 1; ring)
    have hW_rpow : ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ ≤
        (3 : ℝ) ^ θ * (P : ℝ) ^ (-(θ / 4)) := by
      calc ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ
          ≤ (3 * (P : ℝ) ^ (-(1 / 4 : ℝ))) ^ θ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hθ_pos.le
        _ = (3 : ℝ) ^ θ * (P : ℝ) ^ (-(θ / 4)) := by
            rw [Real.mul_rpow zero_le_three (by positivity), ← Real.rpow_mul hP_pos.le]
            congr 2; ring
    have hw' : ‖weylSum k P α‖ ≤ ((3 : ℝ) ^ θ * C_W) * (P : ℝ) ^ (1 - θ / 8) :=
      (hw.trans (mul_le_mul_of_nonneg_left hW_rpow (by positivity))).trans_eq (by
        rw [show C_W * (P : ℝ) ^ (1 + θ / 8) * ((3 : ℝ) ^ θ * (P : ℝ) ^ (-(θ / 4))) =
            ((3 : ℝ) ^ θ * C_W) * ((P : ℝ) ^ (1 + θ / 8) * (P : ℝ) ^ (-(θ / 4))) by ring,
          ← Real.rpow_add hP_pos]; congr 2; ring)
    refine (pow_le_pow_left₀ (norm_nonneg _) hw' (2 * s)).trans ?_
    rw [mul_pow]; dsimp [M_pt]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hP_pos.le,
      ← Real.rpow_natCast (P : ℝ) (2 * s - k)]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by rw [Nat.cast_sub hk2s]; push_cast; nlinarith)
  have hg_cont : Continuous fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 * s) :=
    (continuous_norm.comp (continuous_weylSum k P)).pow (2 * s)
  have hint_m : MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 * s))
      (minorArcs Q K) :=
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).mono_set
      (minorArcs_subset_Ico Q K)
  have hint_const : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M_pt) (Set.Ico (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  calc ∫ α in minorArcs Q K, ‖weylSum k P α‖ ^ (2 * s)
      ≤ ∫ _α in minorArcs Q K, M_pt :=
        MeasureTheory.setIntegral_mono_on hint_m
          (hint_const.mono_set (minorArcs_subset_Ico Q K)) (measurableSet_minorArcs Q K) hpt
    _ ≤ ∫ _α in Set.Ico (0 : ℝ) 1, M_pt :=
        MeasureTheory.setIntegral_mono_set hint_const
          (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall (minorArcs_subset_Ico Q K))
    _ = M_pt := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]; simp

private lemma majorArc_integral_weylSum_pow_le {k s P q a : ℕ} (hk : 2 ≤ k)
    (hs : 2 * k * 2 ^ k ≤ s) (hP3 : 3 ≤ P) (hq : q ∈ Finset.Icc 1 ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊)
    (ha : a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q)) {C_W : ℝ} (hC_W_pos : 0 < C_W)
    (hmod : ∀ (q' : ℕ) (a' : ℤ), 1 ≤ q' → IsCoprime a' (q' : ℤ) →
      ‖completeModSum k q' a'‖ ≤
        3 * C_W * (q' : ℝ) ^ (1 - (2 : ℝ) ^ (1 - (k : ℝ)) + (2 : ℝ) ^ (1 - (k : ℝ)) / 8)) :
    ∫ β in (-(1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))))..
        (1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))),
      ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) ≤
      2 ^ (2 * s) * (((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) * (1 / (q : ℝ) ^ 3)) *
        (P : ℝ) ^ (2 * s - k) + (2 * (2 + 2 * Real.pi * (k : ℝ)) ^ (2 * s)) *
          (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ))) := by
  set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hP_pos : (0 : ℝ) < P := by positivity
  set K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 4)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hP_pos _
  have hks : k ≤ s := (le_s_of_weyl_bound hk hs).2.1
  have hsθ : 8 ≤ (s : ℝ) * θ := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [four_mul_le_mul_weylTheta hk hs]
  rw [Finset.mem_Icc] at hq
  rw [Finset.mem_filter, Finset.mem_Icc] at ha
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq1R : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq.1
  set R : ℝ := 1 / ((q : ℝ) * K)
  have hR_pos : 0 < R := by positivity
  set M_fn : ℝ → ℂ := fun β ↦ (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β
  set E_fn : ℝ → ℂ := fun β ↦ weylSum k P ((a : ℝ) / q + β) - M_fn β
  have hosc_cont := continuous_weylOscIntegral_aux k P
  have hM_cont : Continuous fun β : ℝ ↦ ‖M_fn β‖ ^ (2 * s) :=
    (continuous_norm.comp (continuous_const.mul hosc_cont)).pow (2 * s)
  have hE_cont : Continuous fun β : ℝ ↦ ‖E_fn β‖ ^ (2 * s) :=
    (continuous_norm.comp (((continuous_weylSum k P).comp
      (continuous_const.add continuous_id)).sub (continuous_const.mul hosc_cont))).pow (2 * s)
  have hW_cont : Continuous fun β : ℝ ↦ ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) :=
    (continuous_norm.comp ((continuous_weylSum k P).comp
      (continuous_const.add continuous_id))).pow (2 * s)
  have hsplit_int : ∫ β in (-R)..R, ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) ≤
      2 ^ (2 * s) * ((∫ β in (-R)..R, ‖M_fn β‖ ^ (2 * s)) +
        ∫ β in (-R)..R, ‖E_fn β‖ ^ (2 * s)) := by
    have hpt : ∀ β ∈ Set.Icc (-R) R, ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) ≤
        (2 : ℝ) ^ (2 * s) * (‖M_fn β‖ ^ (2 * s) + ‖E_fn β‖ ^ (2 * s)) := fun β _ ↦
      (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [E_fn] using norm_add_le (M_fn β) (E_fn β)) (2 * s)).trans
        (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (2 * s))
    have hrhs_cont : Continuous fun β : ℝ ↦
        (2 : ℝ) ^ (2 * s) * (‖M_fn β‖ ^ (2 * s) + ‖E_fn β‖ ^ (2 * s)) :=
      continuous_const.mul (Continuous.add hM_cont hE_cont)
    exact (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
      (hW_cont.intervalIntegrable (-R) R) (hrhs_cont.intervalIntegrable (-R) R) hpt).trans_eq
      (by rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hM_cont.intervalIntegrable (-R) R)
          (hE_cont.intervalIntegrable (-R) R)])
  have hmod_le : ((q : ℝ)⁻¹ * ‖completeModSum k q a‖) ^ (2 * s) ≤
      (3 * C_W) ^ (2 * s) * (1 / (q : ℝ) ^ 3) := by
    have hm1 := hmod q a hq.1 (Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha.2))
    have hm2 : (q : ℝ)⁻¹ * ‖completeModSum k q a‖ ≤ 3 * C_W * (q : ℝ) ^ (-(θ / 2)) := by
      calc (q : ℝ)⁻¹ * ‖completeModSum k q a‖
          ≤ (q : ℝ)⁻¹ * (3 * C_W * (q : ℝ) ^ (1 - θ + θ / 8)) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = 3 * C_W * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (1 - θ + θ / 8)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 3 * C_W * (q : ℝ) ^ (-(7 * θ / 8)) := by
            rw [← Real.rpow_add hq_pos]; congr 2; ring
        _ ≤ 3 * C_W * (q : ℝ) ^ (-(θ / 2)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1R (by linarith)) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hm2 (2 * s)).trans ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((q : ℝ) ^ (-(θ / 2))) ^ (2 * s)
        = (q : ℝ) ^ (-((s : ℝ) * θ)) := by
          rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
      _ ≤ (q : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1R (by linarith)
      _ = 1 / (q : ℝ) ^ 3 := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
            Real.rpow_natCast, inv_eq_one_div]
  have hM_int : ∫ β in (-R)..R, ‖M_fn β‖ ^ (2 * s) ≤
      ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) * (1 / (q : ℝ) ^ 3)) *
        (P : ℝ) ^ (2 * s - k) := by
    have hM_rew : ∀ β : ℝ, ‖M_fn β‖ ^ (2 * s) =
        ((q : ℝ)⁻¹ * ‖completeModSum k q a‖) ^ (2 * s) * ‖weylOscIntegral k P β‖ ^ (2 * s) :=
      fun β ↦ by dsimp [M_fn]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    simp_rw [hM_rew]; rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul hmod_le (integral_weylOscIntegral_pow_le hk hks (by omega) hR_pos.le)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
      (by positivity)).trans_eq (by ring)
  set C_E : ℝ := 2 + 2 * Real.pi * (k : ℝ)
  have hE_int : ∫ β in (-R)..R, ‖E_fn β‖ ^ (2 * s) ≤
      (2 * C_E ^ (2 * s)) * (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ)) := by
    have hE_pt : ∀ β ∈ Set.Icc (-R) R, ‖E_fn β‖ ^ (2 * s) ≤
        C_E ^ (2 * s) * (P : ℝ) ^ ((s : ℝ) / 2) := fun β hβ ↦ by
      have habs : |β| ≤ R := abs_le.mpr hβ
      have hqP : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast hq.2 : (q : ℝ) ≤ ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊).trans
          (Nat.floor_le (by positivity))
      have hqβPk : (q : ℝ) * |β| * (P : ℝ) ^ k ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
        calc (q : ℝ) * |β| * (P : ℝ) ^ k
            ≤ (q : ℝ) * R * (P : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hq_pos.le) (by positivity)
          _ = (P : ℝ) ^ k / K := by dsimp [R]; field_simp [hq_pos.ne', hK_pos.ne']
          _ = (P : ℝ) ^ (1 / 4 : ℝ) := by
              dsimp [K]
              rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_sub hP_pos]; congr 1; ring
      have hE1 : ‖E_fn β‖ ≤ C_E * (P : ℝ) ^ (1 / 4 : ℝ) := by
        refine (norm_weylSum_sub_major_approx_le hq.1 (a : ℤ) β).trans ?_
        rw [show (q : ℝ) * (2 + 2 * Real.pi * k * |β| * (P : ℝ) ^ k) =
          2 * (q : ℝ) + 2 * Real.pi * (k : ℝ) * ((q : ℝ) * |β| * (P : ℝ) ^ k) by ring]
        dsimp [C_E]
        nlinarith [mul_le_mul_of_nonneg_left hqβPk (show 0 ≤ 2 * Real.pi * (k : ℝ) by positivity)]
      refine (pow_le_pow_left₀ (norm_nonneg _) hE1 (2 * s)).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (1 / 4 : ℝ)) (2 * s), ← Real.rpow_mul hP_pos.le]
      congr 2; push_cast; ring
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by linarith : -R ≤ R) (hE_cont.intervalIntegrable (-R) R) intervalIntegrable_const hE_pt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hint_le
    have hR_le : R ≤ (P : ℝ) ^ (1 / 4 - (k : ℝ)) :=
      (one_div_le_one_div_of_le hK_pos (by nlinarith)).trans_eq
        (by dsimp [K]; rw [one_div, ← Real.rpow_neg hP_pos.le]; congr 1; ring)
    refine hint_le.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR_le zero_le_two) (by positivity)).trans_eq ?_)
    rw [show (2 * (P : ℝ) ^ (1 / 4 - (k : ℝ))) * (C_E ^ (2 * s) * (P : ℝ) ^ ((s : ℝ) / 2)) =
      (2 * C_E ^ (2 * s)) * ((P : ℝ) ^ (1 / 4 - (k : ℝ)) * (P : ℝ) ^ ((s : ℝ) / 2)) by ring,
      ← Real.rpow_add hP_pos]; congr 2; ring
  exact hsplit_int.trans (mul_le_mul_of_nonneg_left (add_le_add hM_int hE_int) (by positivity))

private lemma majorArcs_sum_weylSum_pow_le {k s P : ℕ} (hk : 2 ≤ k)
    (hs : 2 * k * 2 ^ k ≤ s) (hP3 : 3 ≤ P) {C_W : ℝ} (hC_W_pos : 0 < C_W)
    (hmod : ∀ (q : ℕ) (a : ℤ), 1 ≤ q → IsCoprime a (q : ℤ) →
      ‖completeModSum k q a‖ ≤
        3 * C_W * (q : ℝ) ^ (1 - (2 : ℝ) ^ (1 - (k : ℝ)) + (2 : ℝ) ^ (1 - (k : ℝ)) / 8)) :
    ∑ q ∈ Finset.Icc 1 ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊,
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ β in (-(1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))))..
            (1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))),
          ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) ≤
      (2 ^ (2 * s) * ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 2) * Real.pi) +
        2 * (2 + 2 * Real.pi * (k : ℝ)) ^ (2 * s))) * (P : ℝ) ^ (2 * s - k) := by
  have hP_pos : (0 : ℝ) < P := by positivity
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  set Q : ℕ := ⌊(P : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 4)
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have ⟨hs_ge2, _, hk2s⟩ := le_s_of_weyl_bound hk hs
  set C_E : ℝ := 2 + 2 * Real.pi * (k : ℝ)
  have hsum_pair : ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
        ‖weylSum k P ((a : ℝ) / q + β)‖ ^ (2 * s) ≤
      ∑ q ∈ Finset.Icc 1 Q,
        (q : ℝ) * (2 ^ (2 * s) *
          (((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) * (1 / (q : ℝ) ^ 3)) *
            (P : ℝ) ^ (2 * s - k) +
          (2 * C_E ^ (2 * s)) * (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ)))) := by
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hcard_a : (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) ≤ q := by
      have h1 := (Finset.card_filter_le (Finset.Icc 1 q) (Nat.Coprime · q)).trans_eq
        (Nat.card_Icc 1 q)
      rw [Finset.mem_Icc] at hq; exact_mod_cast h1.trans_eq (by omega)
    exact (Finset.sum_le_sum fun a ha ↦
      majorArc_integral_weylSum_pow_le hk hs hP3 hq ha hC_W_pos hmod).trans
      ((by rw [Finset.sum_const, nsmul_eq_mul] :
          (∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), _) =
            (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) * _).trans_le
        (mul_le_mul_of_nonneg_right hcard_a (by positivity)))
  have hsum_split : (∑ q ∈ Finset.Icc 1 Q,
      (q : ℝ) * (2 ^ (2 * s) *
        (((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) * (1 / (q : ℝ) ^ 3)) *
          (P : ℝ) ^ (2 * s - k) +
        (2 * C_E ^ (2 * s)) * (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ))))) =
      2 ^ (2 * s) * ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) * (P : ℝ) ^ (2 * s - k) *
        ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ) ^ 2)) +
      2 ^ (2 * s) * (2 * C_E ^ (2 * s)) * (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ)) *
        ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq; have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_cube : (q : ℝ) * (1 / (q : ℝ) ^ 3) = 1 / (q : ℝ) ^ 2 := by field_simp [hq_ne]
    linear_combination (2 : ℝ) ^ (2 * s) * (3 * C_W) ^ (2 * s) *
      ((2 : ℝ) ^ (2 * s + 1) * Real.pi) * (P : ℝ) ^ (2 * s - k) * hq_cube
  have hsum_q : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
    calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) :=
          Finset.sum_le_sum fun q hq ↦ by exact_mod_cast (Finset.mem_Icc.mp hq).2
      _ = (Q : ℝ) ^ 2 := by
          rcases eq_or_ne Q 0 with hQ0 | hQ0
          · simp [hQ0]
          · simp [Nat.card_Icc, show Q + 1 - 1 = Q by omega, sq]
      _ ≤ ((P : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
      _ = (P : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
  have hP_err : (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ)) * (P : ℝ) ^ (1 / 2 : ℝ) ≤
      (P : ℝ) ^ (2 * s - k) := by
    rw [← Real.rpow_add hP_pos, ← Real.rpow_natCast (P : ℝ) (2 * s - k)]
    refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
    rw [Nat.cast_sub hk2s]; push_cast
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  refine hsum_pair.trans (hsum_split ▸ ?_)
  have hterm1 : 2 ^ (2 * s) * ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 1) * Real.pi) *
      (P : ℝ) ^ (2 * s - k) * ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ) ^ 2)) ≤
      2 ^ (2 * s) * ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 2) * Real.pi)) *
        (P : ℝ) ^ (2 * s - k) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two Q)
      (by positivity)) (by positivity)).trans_eq
      (by rw [show (2 : ℝ) ^ (2 * s + 2) = (2 : ℝ) ^ (2 * s + 1) * 2 from
        pow_succ (2 : ℝ) (2 * s + 1)]; ring)
  have hterm2 : 2 ^ (2 * s) * (2 * C_E ^ (2 * s)) *
      (P : ℝ) ^ ((s : ℝ) / 2 + 1 / 4 - (k : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ≤
      2 ^ (2 * s) * (2 * C_E ^ (2 * s)) * (P : ℝ) ^ (2 * s - k) := by
    rw [mul_assoc (2 ^ (2 * s) * (2 * C_E ^ (2 * s)))]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans hP_err) (by positivity)
  linarith

/-- Mean-value upper bound for truncated Waring representation counts: for every exponent
$k \ge 2$ and every variable count $s \ge 2 k \cdot 2^k$, there exists a constant $C > 0$ such
that $\sum_{N=1}^{s P^k} R_{s,k}(N; P)^2 \le C P^{2s - k}$ for all $P \ge 1$. -/
theorem exists_sum_waringRepCountTrunc_sq_le {k s : ℕ} (hk : 2 ≤ k)
    (hs : 2 * k * 2 ^ k ≤ s) :
    ∃ C > 0, ∀ P : ℕ, 1 ≤ P →
      ∑ N ∈ Finset.Icc 1 (s * P ^ k), (waringRepCountTrunc s k N P : ℝ) ^ 2 ≤
        C * (P : ℝ) ^ (2 * s - k) := by
  have ⟨hs2, _, hk2s⟩ := le_s_of_weyl_bound hk hs
  set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  obtain ⟨C_W, hC_W_pos, hweyl, hmod⟩ := exists_weyl_inequality hk (ε := θ / 8) (by positivity)
  set C_maj : ℝ := 2 ^ (2 * s) * ((3 * C_W) ^ (2 * s) * (2 ^ (2 * s + 2) * Real.pi) +
    2 * (2 + 2 * Real.pi * (k : ℝ)) ^ (2 * s))
  set C_min : ℝ := ((3 : ℝ) ^ θ * C_W) ^ (2 * s)
  set C : ℝ := max ((2 : ℝ) ^ k) (C_maj + C_min)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun P hP ↦ ?_⟩
  rw [sum_waringRepCountTrunc_sq_eq_integral (by omega)]
  have hg_cont : Continuous fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 * s) :=
    (continuous_norm.comp (continuous_weylSum k P)).pow (2 * s)
  rcases lt_or_ge P 3 with hP_small | hP3
  · have hP2 : (P : ℝ) ≤ 2 := by exact_mod_cast (show P ≤ 2 by omega)
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const fun α _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_weylSum_le k P α) (2 * s)
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint_le
    refine hint_le.trans ?_
    calc (P : ℝ) ^ (2 * s)
        = (P : ℝ) ^ k * (P : ℝ) ^ (2 * s - k) := by rw [← pow_add, Nat.add_sub_cancel' hk2s]
      _ ≤ (2 : ℝ) ^ k * (P : ℝ) ^ (2 * s - k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg P) hP2 k) (by positivity)
      _ ≤ C * (P : ℝ) ^ (2 * s - k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hg_per : Function.Periodic (fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 * s)) 1 :=
      fun α ↦ by dsimp only; rw [weylSum_periodic k P α]
    rw [integral_zero_one_eq_farey_decomp_real (two_mul_floor_rpow_lt hk hP3) hg_cont hg_per]
    refine (add_le_add (majorArcs_sum_weylSum_pow_le hk hs hP3 hC_W_pos hmod)
      (minorArcs_integral_weylSum_pow_le hk hs hP3 hC_W_pos hweyl)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CircleMethod

namespace Nat

/-! ### Waring's constant and Hilbert's Waring theorem -/

/-- Waring's constant $g(k)$, defined for $k \in \mathbb{N}$ as the least $g \in \mathbb{N}$ such
that every natural number is a sum of $g$ $k$-th powers of natural numbers (taking the value $0$ at
$k = 0$, where no finite bound exists). -/
noncomputable def waringNumber (k : ℕ) : ℕ :=
  sInf {g : ℕ | ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ k = n}

/-- Definitional unfolding of `Nat.waringNumber`. -/
theorem waringNumber_def (k : ℕ) :
    waringNumber k = sInf {g : ℕ | ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ k = n} := by rfl

private lemma exists_fin_sum_pow_of_mem_nsmulWithZero {k s : ℕ} (hk : 1 ≤ k) :
    ∀ {h n : ℕ},
      n ∈ Set.nsmulWithZero {x : ℕ | ∃ f : Fin s → ℕ, ∑ i, f i ^ k = x} h →
        ∃ m : Fin (h * s) → ℕ, ∑ j, m j ^ k = n
  | 0, n, hn => by
    rw [Set.nsmulWithZero_zero, Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨fun _ ↦ 0, by simp [Nat.zero_pow (by omega : 0 < k)]⟩
  | h + 1, n, hn => by
    set A : Set ℕ := {x : ℕ | ∃ f : Fin s → ℕ, ∑ i, f i ^ k = x}
    have h0A : (0 : ℕ) ∈ A := ⟨fun _ ↦ 0, by simp [Nat.zero_pow (by omega : 0 < k)]⟩
    rw [Set.nsmulWithZero_succ, Set.mem_addWithZero, Set.insert_zero_nsmulWithZero,
      Set.insert_eq_of_mem h0A] at hn
    rcases hn with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨m₁, hm₁⟩ := exists_fin_sum_pow_of_mem_nsmulWithZero hk ha
    obtain ⟨m₂, hm₂⟩ := hb
    let e : Fin (h * s) ⊕ Fin s ≃ Fin ((h + 1) * s) :=
      finSumFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv
    refine ⟨Sum.elim m₁ m₂ ∘ e.symm, ?_⟩
    dsimp only [Function.comp_apply]
    rw [← e.sum_comp (fun j ↦ (Sum.elim m₁ m₂ (e.symm j)) ^ k)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hm₁, hm₂]

/-- Hilbert's Waring theorem: for every integer $k \ge 1$, there exists $g \ge 1$ such that every
natural number is a sum of $g$ $k$-th powers of natural numbers. -/
theorem hilbert_waring {k : ℕ} (hk : 1 ≤ k) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ k = n := by
  rcases eq_or_lt_of_le hk with rfl | hk2_lt
  · exact ⟨1, le_rfl, fun n ↦ ⟨fun _ ↦ n, by simp⟩⟩
  · have hk2 : 2 ≤ k := hk2_lt
    set s : ℕ := 2 * k * 2 ^ k
    have hs2 : 2 ≤ s := by
      have : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2
      dsimp [s]; nlinarith
    have hk2s : k ≤ 2 * s := by
      have : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2
      dsimp [s]; nlinarith
    obtain ⟨C, hC_pos, hL2⟩ := CircleMethod.exists_sum_waringRepCountTrunc_sq_le hk2 le_rfl
    set A : Set ℕ := {n : ℕ | ∃ x : Fin s → ℕ, ∑ i, x i ^ k = n}
    have h1A : (1 : ℕ) ∈ A := by
      let i₀ : Fin s := ⟨0, by omega⟩
      refine ⟨fun i ↦ if i = i₀ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj, Nat.zero_pow (by omega : 0 < k)]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    set δ : ℝ := min (1 / (s : ℝ)) (1 / (C * (s : ℝ) * (2 : ℝ) ^ k))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le : δ ≤ Set.familyDensity Set.schnirelmannFamily A := by
      rw [Set.le_familyDensity_iff Set.schnirelmannFamily_nonempty]
      rintro J ⟨N, hN_pos, rfl⟩
      have hN_card : (Set.Ioc 0 N).ncard = N := by
        rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]
      rw [hN_card]
      rcases lt_or_ge N s with hNs | hsN
      · have h1_mem : (1 : ℕ) ∈ A ∩ Set.Ioc 0 N := ⟨h1A, Set.mem_Ioc.mpr ⟨zero_lt_one, hN_pos⟩⟩
        have hncard : (1 : ℝ) ≤ ((A ∩ Set.Ioc 0 N).ncard : ℝ) := by
          exact_mod_cast (Set.ncard_pos ((Set.finite_Ioc 0 N).inter_of_right A)).mpr ⟨1, h1_mem⟩
        have hdiv : 1 / (s : ℝ) ≤ ((A ∩ Set.Ioc 0 N).ncard : ℝ) / (N : ℝ) :=
          (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN_pos)
            (by exact_mod_cast hNs.le)).trans
            (div_le_div_of_nonneg_right hncard (Nat.cast_nonneg N))
        exact (min_le_left _ _).trans hdiv
      · set P : ℕ := Nat.findGreatest (fun p ↦ s * p ^ k ≤ N) N
        have h1_sat : s * 1 ^ k ≤ N := by simpa using hsN
        have hP1 : 1 ≤ P := Nat.le_findGreatest (by omega : 1 ≤ N) h1_sat
        have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP1
        have hPN : P ≤ N := Nat.findGreatest_le N
        have hsPk_le : s * P ^ k ≤ N :=
          Nat.findGreatest_spec (P := fun p ↦ s * p ^ k ≤ N) (by omega : 1 ≤ N) h1_sat
        have hP_lt_N : P < N := by
          by_contra! hNP
          have hPN_eq : P = N := le_antisymm hPN hNP
          have hpow : P ≤ P ^ k := Nat.le_self_pow (by omega) P
          nlinarith
        have hN_lt_succ : N < s * (P + 1) ^ k := by
          by_contra! hle
          have hcontra : P + 1 ≤ P :=
            Nat.le_findGreatest (P := fun p ↦ s * p ^ k ≤ N) (by omega : P + 1 ≤ N) hle
          omega
        have hN_lt : (N : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ k * (P : ℝ) ^ k := by
          have hnat : N ≤ s * (2 * P) ^ k :=
            hN_lt_succ.le.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (by omega) k))
          exact (by exact_mod_cast hnat : (N : ℝ) ≤ ((s * (2 * P) ^ k : ℕ) : ℝ)).trans_eq
            (by push_cast; ring)
        set H : Finset ℕ := (Finset.Icc 1 (s * P ^ k)).filter
          fun n ↦ 0 < CircleMethod.waringRepCountTrunc s k n P
        have hH_sub : (H : Set ℕ) ⊆ A ∩ Set.Ioc 0 N := by
          intro n hn
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
          rw [CircleMethod.waringRepCountTrunc_def, Finset.card_pos] at hn
          obtain ⟨x, hx⟩ := hn.2
          exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Set.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
        have hH_card_le : (H.card : ℝ) ≤ ((A ∩ Set.Ioc 0 N).ncard : ℝ) := by
          rw [← Set.ncard_coe_finset H]
          exact_mod_cast Set.ncard_le_ncard hH_sub ((Set.finite_Ioc 0 N).inter_of_right A)
        have hsum_H : ∑ n ∈ H, (CircleMethod.waringRepCountTrunc s k n P : ℝ) = (P : ℝ) ^ s := by
          have hfilt : ∑ n ∈ H, CircleMethod.waringRepCountTrunc s k n P =
              ∑ n ∈ Finset.Icc 1 (s * P ^ k), CircleMethod.waringRepCountTrunc s k n P :=
            Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ by
              have := mt (fun hpos ↦ Finset.mem_filter.mpr ⟨hn, hpos⟩) hnot
              omega
          exact_mod_cast hfilt.trans (CircleMethod.sum_waringRepCountTrunc_eq_pow (by omega) hP1)
        have hsum_sq_H : ∑ n ∈ H, (CircleMethod.waringRepCountTrunc s k n P : ℝ) ^ 2 ≤
            C * (P : ℝ) ^ (2 * s - k) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ sq_nonneg _).trans (hL2 P hP1)
        have hcs : ((P : ℝ) ^ s) ^ 2 ≤ (H.card : ℝ) * (C * (P : ℝ) ^ (2 * s - k)) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ ↦ (1 : ℝ))
            (fun n ↦ (CircleMethod.waringRepCountTrunc s k n P : ℝ))
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_H] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hsum_sq_H (Nat.cast_nonneg _))
        have hPk_le : (P : ℝ) ^ k ≤ C * (H.card : ℝ) := by
          have hlhs : ((P : ℝ) ^ s) ^ 2 = (P : ℝ) ^ k * (P : ℝ) ^ (2 * s - k) := by
            rw [← pow_mul, mul_comm s 2, ← pow_add, Nat.add_sub_cancel' hk2s]
          rw [hlhs, show (H.card : ℝ) * (C * (P : ℝ) ^ (2 * s - k)) =
            (C * (H.card : ℝ)) * (P : ℝ) ^ (2 * s - k) by ring] at hcs
          exact le_of_mul_le_mul_right hcs (by positivity)
        have hN_le_H : (N : ℝ) ≤ (H.card : ℝ) * (C * (s : ℝ) * (2 : ℝ) ^ k) :=
          hN_lt.trans ((mul_le_mul_of_nonneg_left hPk_le (by positivity)).trans_eq (by ring))
        have hdiv : 1 / (C * (s : ℝ) * (2 : ℝ) ^ k) ≤ (H.card : ℝ) / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hN_pos), one_mul]
          exact hN_le_H
        exact (min_le_right _ _).trans
          (hdiv.trans (div_le_div_of_nonneg_right hH_card_le (Nat.cast_nonneg N)))
    obtain ⟨h, hh1, huniv⟩ :=
      Set.exists_nsmulWithZero_eq_univ_of_familyDensity_pos (hδ_pos.trans_le hδ_le)
    refine ⟨h * s, Nat.mul_pos hh1 (by omega), fun n ↦ ?_⟩
    have hn_mem : n ∈ Set.nsmulWithZero A h := huniv.symm ▸ Set.mem_univ n
    exact exists_fin_sum_pow_of_mem_nsmulWithZero hk hn_mem

/-- For every $k \ge 1$ and every $n \in \mathbb{N}$, $n$ is a sum of `Nat.waringNumber k` $k$-th
powers of natural numbers. -/
theorem exists_sum_pow_waringNumber {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ m : Fin (waringNumber k) → ℕ, ∑ i, m i ^ k = n := by
  obtain ⟨g, _, hg⟩ := hilbert_waring hk
  rw [waringNumber_def]
  exact Nat.sInf_mem (s := {g : ℕ | ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ k = n}) ⟨g, hg⟩ n

/-- Any $g \in \mathbb{N}$ such that every natural number is a sum of $g$ $k$-th powers bounds
`Nat.waringNumber k` from above. -/
theorem waringNumber_le_of_forall_exists {k g : ℕ}
    (h : ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ k = n) :
    waringNumber k ≤ g := by
  rw [waringNumber_def]
  exact Nat.sInf_le h

/-- For every $k \ge 1$, Waring's constant satisfies $1 \le g(k)$. -/
theorem one_le_waringNumber {k : ℕ} (hk : 1 ≤ k) : 1 ≤ waringNumber k := by
  by_contra! hlt
  have h0 : waringNumber k = 0 := by omega
  have hex := exists_sum_pow_waringNumber hk 1
  rw [h0] at hex
  rcases hex with ⟨m, hm⟩
  simp at hm

private lemma two_pow_succ_le_three_pow {k : ℕ} (hk : 2 ≤ k) : 2 ^ (k + 1) ≤ 3 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 2 ^ (2 + (d + 1) + 1)
        = 2 * 2 ^ (2 + d + 1) := by ring
      _ ≤ 3 * 3 ^ (2 + d) := Nat.mul_le_mul (by omega) ih
      _ = 3 ^ (2 + (d + 1)) := by ring

/-- For every $k \ge 2$, Waring's constant satisfies $2^k \le g(k)$. -/
theorem two_pow_le_waringNumber {k : ℕ} (hk : 2 ≤ k) : 2 ^ k ≤ waringNumber k := by
  have h2_le_3 : 2 ^ (k + 1) ≤ 3 ^ k := two_pow_succ_le_three_pow hk
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set g : ℕ := waringNumber k
  set n : ℕ := 2 ^ (k + 1) - 1
  have hn_lt_3k : n < 3 ^ k := by dsimp [n]; omega
  obtain ⟨m, hm⟩ := exists_sum_pow_waringNumber (k := k) (by omega) n
  have hmi_le_2 : ∀ i : Fin g, m i ≤ 2 := fun i ↦ by
    have hpow_le : m i ^ k ≤ n :=
      hm ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j ^ k)) (Finset.mem_univ i)
    by_contra! hgt
    exact absurd (Nat.pow_le_pow_left hgt k) (not_le_of_gt (hpow_le.trans_lt hn_lt_3k))
  set S₂ : Finset (Fin g) := Finset.univ.filter fun i : Fin g ↦ m i = 2
  have hS₂_card : S₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    by_contra hne
    have hsub : ({i₁, i₂} : Finset (Fin g)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair_le : ∑ j ∈ ({i₁, i₂} : Finset (Fin g)), m j ^ k ≤ n :=
      hm ▸ Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2] at hpair_le
    have h2_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    dsimp [n] at hpair_le; omega
  have hpt : ∀ i : Fin g, m i ^ k ≤ 1 + if m i = 2 then 2 ^ k - 1 else 0 := fun i ↦ by
    by_cases h2 : m i = 2
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte, add_zero]
      have hle1 : m i ≤ 1 := by have := hmi_le_2 i; omega
      exact (Nat.pow_le_pow_left hle1 k).trans_eq (one_pow k)
  have hsum_le : n ≤ g + S₂.card * (2 ^ k - 1) := by
    calc n = ∑ i : Fin g, m i ^ k := hm.symm
      _ ≤ ∑ i : Fin g, (1 + if m i = 2 then 2 ^ k - 1 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = g + ∑ i : Fin g, (if m i = 2 then 2 ^ k - 1 else 0) := by
          rw [Finset.sum_add_distrib]; simp
      _ = g + S₂.card * (2 ^ k - 1) := by
          congr 1; dsimp [S₂]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hmul_le : S₂.card * (2 ^ k - 1) ≤ 2 ^ k - 1 := by
    simpa using Nat.mul_le_mul_right (2 ^ k - 1) hS₂_card
  have h2_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  dsimp [n] at hsum_le; omega

/-- Hypothesis-sharpness at $k = 0$: since $m^0 = 1$ for every $m \in \mathbb{N}$, no finite $g$
allows every natural number to be represented as a sum of $g$ zeroth powers. -/
theorem not_exists_bound_sum_pow_zero :
    ¬ ∃ g : ℕ, ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ 0 = n := by
  rintro ⟨g, hg⟩
  obtain ⟨m, hm⟩ := hg (g + 1)
  simp at hm

/-- At $k = 0$, the set of valid Waring bounds is empty, so `Nat.waringNumber 0 = 0`. -/
@[simp, grind =]
theorem waringNumber_zero : waringNumber 0 = 0 := by
  have hemp : {g : ℕ | ∀ n : ℕ, ∃ m : Fin g → ℕ, ∑ i, m i ^ 0 = n} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hg ↦ not_exists_bound_sum_pow_zero ⟨g, hg⟩
  rw [waringNumber_def, hemp, Nat.sInf_empty]

/-- Every natural number is a single first power ($n = n^1$), while $0$ summands cannot represent
$1$, so `Nat.waringNumber 1 = 1`. -/
@[simp, grind =]
theorem waringNumber_one : waringNumber 1 = 1 :=
  le_antisymm (waringNumber_le_of_forall_exists fun n ↦ ⟨fun _ ↦ n, by simp⟩)
    (one_le_waringNumber le_rfl)

/-- Lagrange's four-square theorem and the lower bound $2^2 \le g(2)$ give
`Nat.waringNumber 2 = 4`. -/
@[simp, grind =]
theorem waringNumber_two : waringNumber 2 = 4 := by
  refine le_antisymm (waringNumber_le_of_forall_exists fun n ↦ ?_)
    (by simpa using two_pow_le_waringNumber (le_refl 2))
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, c, d], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  exact habcd

end Nat
