module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Analytic and Order Convergence Criteria: Seidel–Stern, Pringsheim, and Worpitzky

General regular continued fractions `[h; b₀, b₁, …]` with arbitrary positive real partial
denominators `bₙ > 0` need not converge: Stern and Stolz discovered that summability of `(bₙ)`
causes the even and odd convergents to approach strictly separated limits, and Seidel proved that
divergence of `∑ bₙ` is both necessary and sufficient for convergence. Beyond the positive real
cone, for generalized continued fractions over an arbitrary complete normed field `K`, Pringsheim's
dominance condition `‖aₙ‖ + 1 ≤ ‖bₙ‖` and Worpitzky's disk condition `bₙ = 1, ‖aₙ‖ ≤ 1 / 4`
guarantee nonvanishing denominators, absolute convergence of Euler's series representation, and
sharp uniform disk bounds.

## Main declarations

* `ContFract.evenLimit`, `ContFract.oddLimit`: supremum and infimum limits of the even `(C₂ₖ)` and
  odd `(C₂ₖ₊₁)` convergent subsequences of a regular continued fraction over `ℝ`.
* `ContFract.bddAbove_range_convs_even`, `ContFract.bddBelow_range_convs_odd`,
  `ContFract.tendsto_convs_even`, `ContFract.tendsto_convs_odd`,
  `ContFract.convs_even_le_evenLimit`, `ContFract.oddLimit_le_convs_odd`,
  `ContFract.evenLimit_le_oddLimit`, `ContFract.tendsto_convs_evenLimit_iff`,
  `ContFract.exists_tendsto_convs_iff_evenLimit_eq_oddLimit`: subsequence convergence, sandwich
  inequalities, and equivalence of full convergence with `evenLimit = oddLimit`.
* `ContFract.dens_le_prod_one_add`, `ContFract.dens_le_exp_sum`, `ContFract.dens_le_exp_tsum`,
  `ContFract.exp_neg_two_mul_tsum_le_oddLimit_sub_evenLimit`,
  `ContFract.evenLimit_lt_oddLimit_of_summable`,
  `ContFract.not_exists_tendsto_convs_of_summable`: Stern–Stolz exponential denominator bound and
  gap `exp (-2 * ∑' k, b k) ≤ oddLimit - evenLimit` when `(bₙ)` is summable.
* `ContFract.evenLimit_eq_oddLimit_iff_not_summable`,
  `ContFract.exists_tendsto_convs_iff_not_summable`: Seidel–Stern complete convergence criterion.
* `GenContFract.IsPringsheim`, `GenContFract.IsWorpitzky`, `GenContFract.eulerTerm`: Pringsheim
  dominance and Worpitzky disk predicates alongside Euler's `i`-th series increment over `K`.
* `GenContFract.IsPringsheim.*` (`prod_norm_partNum_le_norm_dens_sub`, `monotone_norm_dens`,
  `one_le_norm_dens`, `dens_ne_zero`, `norm_convs_sub_convs_le`, `norm_convs_sub_h_le`,
  `norm_convs_sub_h_lt_one`, `summable_norm_eulerTerm`, `summable_eulerTerm`,
  `tsum_norm_eulerTerm_le_one`, `tendsto_convs`, `norm_limit_sub_convs_le`,
  `norm_limit_sub_h_le_one`): Pringsheim's convergence theorem and unit-disk bound.
* `GenContFract.IsWorpitzky.*` (`prod_four_mul_norm_partNum_le`, `monotone_two_pow_mul_norm_dens`,
  `one_le_two_pow_mul_norm_dens`, `two_pow_neg_le_norm_dens`, `dens_ne_zero`,
  `norm_convs_sub_convs_le`, `norm_convs_sub_h_le`, `norm_convs_sub_h_lt_half`,
  `summable_norm_eulerTerm`, `summable_eulerTerm`, `tsum_norm_eulerTerm_le_half`, `tendsto_convs`,
  `norm_limit_sub_convs_le`, `norm_limit_sub_h_le_half`): Worpitzky's circle theorem and
  radius-`1 / 2` disk bound.
* `ContFract.exists_divergent_and_convergent_real`,
  `GenContFract.exists_isWorpitzky_not_isPringsheim_real`,
  `GenContFract.exists_isPringsheim_not_isWorpitzky_real`: non-terminating real witnesses.

## References

* Xiaodong Cao, Hongmin Xu, Xu You, *Multiple-correction and Faster Approximation*,
  arXiv:1409.0968 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace ContFract

/-! ### Even and odd convergent limits and the Seidel–Stern criterion -/

private lemma contsAux_b_nonneg_and_dens_pos_real (c : ContFract ℝ) :
    ∀ n : ℕ, 0 ≤ ((c : GenContFract ℝ).contsAux n).b ∧ 0 < (c : GenContFract ℝ).dens n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk : 0 < (c : GenContFract ℝ).dens k := (ih k (Nat.lt_succ_self k)).2
      refine ⟨hk.le, ?_⟩
      rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt k) with hterm | hnterm
      · exact (GenContFract.dens_stable_of_terminated k.le_succ hterm).symm ▸ hk
      · obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hnterm
        have ha := (c : SimpContFract ℝ).property k gp.a (GenContFract.partNum_eq_s_a hs)
        have hrec := GenContFract.contsAux_recurrence hs
          (rfl : (c : GenContFract ℝ).contsAux k = _)
          (rfl : (c : GenContFract ℝ).contsAux (k + 1) = _)
        rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hrec]
        dsimp only
        rw [ha, one_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos (c.property k gp.b (GenContFract.partDen_eq_s_b hs))
          hk) (ih k (Nat.lt_succ_self k)).1

private lemma real_dens_pos (c : ContFract ℝ) (n : ℕ) : 0 < (c : GenContFract ℝ).dens n :=
  (contsAux_b_nonneg_and_dens_pos_real c n).2

private lemma real_convs_succ_sub (c : ContFract ℝ) {n : ℕ}
    (h : ¬(c : GenContFract ℝ).TerminatedAt n) :
    (c : GenContFract ℝ).convs (n + 1) - (c : GenContFract ℝ).convs n =
      (-1) ^ n / ((c : GenContFract ℝ).dens n * (c : GenContFract ℝ).dens (n + 1)) := by
  have hdet := (c : SimpContFract ℝ).determinant h
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den]
  set A₀ : ℝ := (c : GenContFract ℝ).nums n
  set B₀ : ℝ := (c : GenContFract ℝ).dens n
  set A₁ : ℝ := (c : GenContFract ℝ).nums (n + 1)
  set B₁ : ℝ := (c : GenContFract ℝ).dens (n + 1)
  rw [div_sub_div _ _ (real_dens_pos c (n + 1)).ne' (real_dens_pos c n).ne',
    show A₁ * B₀ - B₁ * A₀ = -(A₀ * B₁ - B₀ * A₁) by ring, hdet, pow_succ]
  ring

private lemma real_convs_add_two_sub (c : ContFract ℝ) {n : ℕ} {b : ℝ}
    (hb : (c : GenContFract ℝ).partDens.get? (n + 1) = some b) :
    (c : GenContFract ℝ).convs (n + 2) - (c : GenContFract ℝ).convs n =
      (-1) ^ n * b / ((c : GenContFract ℝ).dens n * (c : GenContFract ℝ).dens (n + 2)) := by
  obtain ⟨gp, hs, rfl⟩ := GenContFract.exists_s_b_of_partDen hb
  have ha := (c : SimpContFract ℝ).property (n + 1) gp.a (GenContFract.partNum_eq_s_a hs)
  have hn0 : ¬(c : GenContFract ℝ).TerminatedAt n := fun ht ↦ by
    have ht1 := GenContFract.terminated_stable n.le_succ ht
    rw [GenContFract.terminatedAt_iff_s_none] at ht1
    simp [ht1] at hs
  have hdet := (c : SimpContFract ℝ).determinant hn0
  have hA := GenContFract.nums_recurrence hs rfl rfl
  have hB := GenContFract.dens_recurrence hs rfl rfl
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den]
  set A₀ : ℝ := (c : GenContFract ℝ).nums n
  set B₀ : ℝ := (c : GenContFract ℝ).dens n
  set A₁ : ℝ := (c : GenContFract ℝ).nums (n + 1)
  set B₁ : ℝ := (c : GenContFract ℝ).dens (n + 1)
  set A₂ : ℝ := (c : GenContFract ℝ).nums (n + 2)
  set B₂ : ℝ := (c : GenContFract ℝ).dens (n + 2)
  rw [div_sub_div _ _ (real_dens_pos c (n + 2)).ne' (real_dens_pos c n).ne',
    show A₂ * B₀ - B₂ * A₀ = -(A₀ * B₁ - B₀ * A₁) * gp.b by rw [hA, hB, ha]; ring, hdet, pow_succ]
  ring

private lemma real_monotone_even (c : ContFract ℝ) :
    Monotone fun k ↦ (c : GenContFract ℝ).convs (2 * k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt (2 * k)) with ht0 | hnt0
  · exact (GenContFract.convs_stable_of_terminated (by omega) ht0).ge
  · rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt (2 * k + 1)) with ht1 | hnt1
    · rw [GenContFract.convs_stable_of_terminated (Nat.le_succ _) ht1]
      have hstep := real_convs_succ_sub c hnt0
      rw [pow_mul, neg_one_sq, one_pow] at hstep
      linarith [div_pos one_pos (mul_pos (real_dens_pos c (2 * k)) (real_dens_pos c (2 * k + 1)))]
    · rw [GenContFract.terminatedAt_iff_partDen_none] at hnt1
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnt1
      have hstep := real_convs_add_two_sub c hb
      rw [pow_mul, neg_one_sq, one_pow, one_mul] at hstep
      linarith [div_pos (c.property (2 * k + 1) b hb)
        (mul_pos (real_dens_pos c (2 * k)) (real_dens_pos c (2 * k + 2)))]

private lemma real_antitone_odd (c : ContFract ℝ) :
    Antitone fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring]
  rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt (2 * k + 1)) with ht1 | hnt1
  · exact (GenContFract.convs_stable_of_terminated (by omega) ht1).le
  · rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt (2 * k + 2)) with ht2 | hnt2
    · rw [GenContFract.convs_stable_of_terminated (Nat.le_succ _) ht2]
      have hstep := real_convs_succ_sub c hnt1
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_div] at hstep
      linarith [div_pos one_pos
        (mul_pos (real_dens_pos c (2 * k + 1)) (real_dens_pos c (2 * k + 2)))]
    · rw [GenContFract.terminatedAt_iff_partDen_none] at hnt2
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnt2
      have hstep := real_convs_add_two_sub c hb
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, neg_div] at hstep
      linarith [div_pos (c.property (2 * k + 2) b hb)
        (mul_pos (real_dens_pos c (2 * k + 1)) (real_dens_pos c (2 * k + 3)))]

private lemma real_even_le_odd (c : ContFract ℝ) (k m : ℕ) :
    (c : GenContFract ℝ).convs (2 * k) ≤ (c : GenContFract ℝ).convs (2 * m + 1) := by
  let N := max k m
  refine (real_monotone_even c (le_max_left k m)).trans (le_trans ?_
    (real_antitone_odd c (le_max_right k m)))
  rcases Decidable.em ((c : GenContFract ℝ).TerminatedAt (2 * N)) with ht | hnt
  · exact (GenContFract.convs_stable_of_terminated (Nat.le_succ _) ht).ge
  · have hstep := real_convs_succ_sub c hnt
    rw [pow_mul, neg_one_sq, one_pow] at hstep
    linarith [div_pos one_pos (mul_pos (real_dens_pos c (2 * N)) (real_dens_pos c (2 * N + 1)))]

private lemma tendsto_atTop_iff_even_and_odd {α : Type*} {f : ℕ → α} {l : Filter α} :
    Filter.Tendsto f Filter.atTop l ↔
      Filter.Tendsto (fun k ↦ f (2 * k)) Filter.atTop l ∧
        Filter.Tendsto (fun k ↦ f (2 * k + 1)) Filter.atTop l := by
  refine ⟨fun hf ↦ ⟨hf.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩),
    hf.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)⟩, ?_⟩
  rintro ⟨he, ho⟩ s hs
  obtain ⟨Ne, hNe⟩ := Filter.mem_atTop_sets.mp (he hs)
  obtain ⟨No, hNo⟩ := Filter.mem_atTop_sets.mp (ho hs)
  refine Filter.mem_atTop_sets.mpr ⟨max (2 * Ne) (2 * No + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> [exact hNe k (by omega); exact hNo k (by omega)]

/-- The even convergent limit `L_even(c) := sup { C_{2k} : k ∈ ℕ }` of `c : ContFract ℝ`. -/
noncomputable def evenLimit (c : ContFract ℝ) : ℝ :=
  sSup (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k))

/-- Explicit supremum definition of `ContFract.evenLimit`. -/
theorem evenLimit_def (c : ContFract ℝ) :
    c.evenLimit = sSup (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k)) := by rfl

/-- The odd convergent limit `L_odd(c) := inf { C_{2k+1} : k ∈ ℕ }` of `c : ContFract ℝ`. -/
noncomputable def oddLimit (c : ContFract ℝ) : ℝ :=
  sInf (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1))

/-- Explicit infimum definition of `ContFract.oddLimit`. -/
theorem oddLimit_def (c : ContFract ℝ) :
    c.oddLimit = sInf (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1)) := by rfl

/-- The range of even convergents `{ C_{2k} : k ∈ ℕ }` of `c : ContFract ℝ` is bounded above. -/
theorem bddAbove_range_convs_even (c : ContFract ℝ) :
    BddAbove (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k)) :=
  ⟨(c : GenContFract ℝ).convs 1, by rintro _ ⟨k, rfl⟩; simpa using real_even_le_odd c k 0⟩

/-- The range of odd convergents `{ C_{2k+1} : k ∈ ℕ }` of `c : ContFract ℝ` is bounded below. -/
theorem bddBelow_range_convs_odd (c : ContFract ℝ) :
    BddBelow (Set.range fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1)) :=
  ⟨(c : GenContFract ℝ).convs 0, by rintro _ ⟨m, rfl⟩; simpa using real_even_le_odd c 0 m⟩

/-- For every `c : ContFract ℝ`, the even convergent subsequence `C_{2k}` tends to `c.evenLimit`. -/
theorem tendsto_convs_even (c : ContFract ℝ) :
    Filter.Tendsto (fun k ↦ (c : GenContFract ℝ).convs (2 * k)) Filter.atTop
      (nhds c.evenLimit) := by
  rw [evenLimit_def, ← iSup]
  exact tendsto_atTop_ciSup (real_monotone_even c) c.bddAbove_range_convs_even

/-- For every `c : ContFract ℝ`, the odd convergent subsequence `C_{2k+1}` tends to `c.oddLimit`. -/
theorem tendsto_convs_odd (c : ContFract ℝ) :
    Filter.Tendsto (fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1)) Filter.atTop
      (nhds c.oddLimit) := by
  rw [oddLimit_def, ← iInf]
  exact tendsto_atTop_ciInf (real_antitone_odd c) c.bddBelow_range_convs_odd

/-- Every even convergent `C_{2k}` is bounded above by `c.evenLimit`. -/
theorem convs_even_le_evenLimit (c : ContFract ℝ) (k : ℕ) :
    (c : GenContFract ℝ).convs (2 * k) ≤ c.evenLimit :=
  le_csSup c.bddAbove_range_convs_even (Set.mem_range_self k)

/-- Every odd convergent `C_{2m+1}` bounds `c.oddLimit` from above. -/
theorem oddLimit_le_convs_odd (c : ContFract ℝ) (m : ℕ) :
    c.oddLimit ≤ (c : GenContFract ℝ).convs (2 * m + 1) :=
  csInf_le c.bddBelow_range_convs_odd (Set.mem_range_self m)

/-- For every regular continued fraction `c` over `ℝ`, `c.evenLimit ≤ c.oddLimit`. -/
theorem evenLimit_le_oddLimit (c : ContFract ℝ) : c.evenLimit ≤ c.oddLimit :=
  le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨m, rfl⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact real_even_le_odd c k m))

/-- `(c : GenContFract ℝ).convs` tends to `c.evenLimit` iff `c.evenLimit = c.oddLimit`. -/
theorem tendsto_convs_evenLimit_iff (c : ContFract ℝ) :
    Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds c.evenLimit) ↔
      c.evenLimit = c.oddLimit := by
  rw [tendsto_atTop_iff_even_and_odd (f := fun n ↦ (c : GenContFract ℝ).convs n)]
  exact ⟨fun ⟨_, ho⟩ ↦ (tendsto_nhds_unique c.tendsto_convs_odd ho).symm,
    fun h ↦ ⟨c.tendsto_convs_even, h ▸ c.tendsto_convs_odd⟩⟩

/-- `(c : GenContFract ℝ).convs` converges in `ℝ` if and only if `c.evenLimit = c.oddLimit`. -/
theorem exists_tendsto_convs_iff_evenLimit_eq_oddLimit (c : ContFract ℝ) :
    (∃ L : ℝ, Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds L)) ↔
      c.evenLimit = c.oddLimit := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun h ↦ ⟨c.evenLimit, c.tendsto_convs_evenLimit_iff.mpr h⟩⟩
  rw [tendsto_atTop_iff_even_and_odd (f := fun n ↦ (c : GenContFract ℝ).convs n)] at hL
  exact (tendsto_nhds_unique c.tendsto_convs_even hL.1).trans
    (tendsto_nhds_unique hL.2 c.tendsto_convs_odd)

private lemma pair_of_partDen_eq {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (n : ℕ) :
    (c : GenContFract ℝ).s.get? n = some ⟨1, b n⟩ ∧ 0 < b n ∧
      ¬(c : GenContFract ℝ).TerminatedAt n := by
  obtain ⟨⟨a, d⟩, hs, hd⟩ := GenContFract.exists_s_b_of_partDen (hb n)
  dsimp only at hd; subst hd
  obtain rfl : a = 1 := (c : SimpContFract ℝ).property n a (GenContFract.partNum_eq_s_a hs)
  exact ⟨hs, c.property n (b n) (hb n), by rw [GenContFract.terminatedAt_iff_s_none, hs]; simp⟩

/-- Multiplicative denominator bound `Bₙ ≤ ∏ k ∈ Finset.range n, (1 + b k)` for a non-terminating
regular continued fraction over `ℝ` with partial denominators `b`. -/
theorem dens_le_prod_one_add {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (n : ℕ) :
    (c : GenContFract ℝ).dens n ≤ ∏ k ∈ Finset.range n, (1 + b k) := by
  have hmax : ∀ m, max ((c : GenContFract ℝ).dens m) (((c : GenContFract ℝ).contsAux m).b) ≤
      ∏ k ∈ Finset.range m, (1 + b k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hs, hbm, _⟩ := pair_of_partDen_eq hb m
      set M := max ((c : GenContFract ℝ).dens m) (((c : GenContFract ℝ).contsAux m).b)
      have hM : 0 ≤ M := le_trans (real_dens_pos c m).le (le_max_left _ _)
      have hrec : (c : GenContFract ℝ).dens (m + 1) =
          b m * (c : GenContFract ℝ).dens m + ((c : GenContFract ℝ).contsAux m).b := by
        have hr := GenContFract.contsAux_recurrence hs
          (rfl : (c : GenContFract ℝ).contsAux m = _)
          (rfl : (c : GenContFract ℝ).contsAux (m + 1) = _)
        rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hr]
        dsimp only; rw [one_mul]; rfl
      rw [Finset.prod_range_succ, mul_comm _ (1 + b m)]
      change max ((c : GenContFract ℝ).dens (m + 1)) ((c : GenContFract ℝ).dens m) ≤ _
      refine max_le ?_ ((le_max_left _ _).trans ((le_mul_of_one_le_left hM (by linarith)).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))))
      rw [hrec]
      calc b m * (c : GenContFract ℝ).dens m + ((c : GenContFract ℝ).contsAux m).b
        _ ≤ b m * M + M :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hbm.le) (le_max_right _ _)
        _ = (1 + b m) * M := by ring
        _ ≤ (1 + b m) * ∏ k ∈ Finset.range m, (1 + b k) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
  exact (le_max_left _ _).trans (hmax n)

/-- Exponential denominator bound `Bₙ ≤ exp (∑ k ∈ Finset.range n, b k)` for a non-terminating
regular continued fraction over `ℝ` with partial denominators `b`. -/
theorem dens_le_exp_sum {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (n : ℕ) :
    (c : GenContFract ℝ).dens n ≤ Real.exp (∑ k ∈ Finset.range n, b k) := by
  refine (dens_le_prod_one_add hb n).trans ?_
  rw [Real.exp_sum]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih (by linarith [Real.add_one_le_exp (b k)])
      (by linarith [(pair_of_partDen_eq hb k).2.1]) ?_
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Uniform denominator upper bound `Bₙ ≤ exp (∑' k, b k)` when `b` is summable. -/
theorem dens_le_exp_tsum {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (hs : Summable b) (n : ℕ) :
    (c : GenContFract ℝ).dens n ≤ Real.exp (∑' k, b k) :=
  (dens_le_exp_sum hb n).trans (Real.exp_le_exp.mpr <|
    hs.sum_le_tsum (Finset.range n) fun k _ ↦ (pair_of_partDen_eq hb k).2.1.le)

/-- **Stern–Stolz gap inequality**: if a non-terminating regular continued fraction `c` over `ℝ` has
summable partial denominators `b`, then `exp (-2 * ∑' k, b k) ≤ c.oddLimit - c.evenLimit`. -/
theorem exp_neg_two_mul_tsum_le_oddLimit_sub_evenLimit {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (hs : Summable b) :
    Real.exp (-2 * ∑' k, b k) ≤ c.oddLimit - c.evenLimit := by
  refine ge_of_tendsto (c.tendsto_convs_odd.sub c.tendsto_convs_even)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [real_convs_succ_sub c (pair_of_partDen_eq hb (2 * k)).2.2, pow_mul, neg_one_sq, one_pow]
  have hB0 : 0 < (c : GenContFract ℝ).dens (2 * k) := real_dens_pos c (2 * k)
  have hB1 : 0 < (c : GenContFract ℝ).dens (2 * k + 1) := real_dens_pos c (2 * k + 1)
  have hprod : (c : GenContFract ℝ).dens (2 * k) * (c : GenContFract ℝ).dens (2 * k + 1) ≤
      Real.exp (2 * ∑' i, b i) := by
    calc (c : GenContFract ℝ).dens (2 * k) * (c : GenContFract ℝ).dens (2 * k + 1)
      _ ≤ Real.exp (∑' i, b i) * Real.exp (∑' i, b i) :=
          mul_le_mul (dens_le_exp_tsum hb hs (2 * k)) (dens_le_exp_tsum hb hs (2 * k + 1))
            hB1.le (Real.exp_pos _).le
      _ = Real.exp (2 * ∑' i, b i) := by rw [← Real.exp_add]; ring_nf
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos hB0 hB1) hprod

/-- If the partial denominators `b` of a non-terminating `c : ContFract ℝ` are summable, then
`c.evenLimit < c.oddLimit`. -/
theorem evenLimit_lt_oddLimit_of_summable {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (hs : Summable b) :
    c.evenLimit < c.oddLimit := by
  linarith [exp_neg_two_mul_tsum_le_oddLimit_sub_evenLimit hb hs, Real.exp_pos (-2 * ∑' k, b k)]

/-- **Stern–Stolz divergence theorem**: if the partial denominators `b` of a non-terminating regular
continued fraction `c` over `ℝ` are summable, then `(c : GenContFract ℝ).convs` diverges in `ℝ`. -/
theorem not_exists_tendsto_convs_of_summable {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) (hs : Summable b) :
    ¬∃ L : ℝ, Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds L) := by
  rw [c.exists_tendsto_convs_iff_evenLimit_eq_oddLimit]
  exact (evenLimit_lt_oddLimit_of_summable hb hs).ne

/-- **Seidel–Stern equality criterion**: for a non-terminating regular continued fraction `c` over
`ℝ` with partial denominators `b`, `c.evenLimit = c.oddLimit` if and only if `b` is not summable. -/
theorem evenLimit_eq_oddLimit_iff_not_summable {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) :
    c.evenLimit = c.oddLimit ↔ ¬Summable b := by
  refine ⟨fun heq hs ↦ (evenLimit_lt_oddLimit_of_summable hb hs).ne heq, fun hns ↦ ?_⟩
  let g : GenContFract ℝ := c
  let μ : ℝ := min 1 (b 0)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ (pair_of_partDen_eq hb n).2.1
  have hμ_pos : 0 < μ := lt_min one_pos (hb_pos 0)
  have hstep_dens : ∀ m, g.dens (m + 2) - g.dens m = b (m + 1) * g.dens (m + 1) := fun m ↦ by
    have hrec := GenContFract.dens_recurrence (pair_of_partDen_eq hb (m + 1)).1 rfl rfl
    dsimp only at hrec; linarith
  have hμ_le_dens : ∀ n, μ ≤ g.dens n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [g, μ]
      | 1 => rw [GenContFract.first_den_eq (pair_of_partDen_eq hb 0).1]; exact min_le_right 1 (b 0)
      | m + 2 =>
        linarith [ih m (by omega), hstep_dens m, mul_pos (hb_pos (m + 1)) (real_dens_pos c (m + 1))]
  have hsum_dens : ∀ n, μ * ∑ m ∈ Finset.range n, b (m + 1) ≤ g.dens (n + 1) + g.dens n := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      linarith [real_dens_pos c 1, real_dens_pos c 0]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 : μ * b (n + 1) ≤ g.dens (n + 2) - g.dens n := by
        rw [hstep_dens n, mul_comm μ]
        exact mul_le_mul_of_nonneg_left (hμ_le_dens (n + 1)) (hb_pos (n + 1)).le
      linarith
  have hprod_ge : ∀ k : ℕ, (μ ^ 2 / 2) * ∑ m ∈ Finset.range (2 * k), b (m + 1) ≤
      g.dens (2 * k) * g.dens (2 * k + 1) := fun k ↦ by
    set X := g.dens (2 * k); set Y := g.dens (2 * k + 1)
    have hX : μ ≤ X := hμ_le_dens (2 * k); have hY : μ ≤ Y := hμ_le_dens (2 * k + 1)
    have hXY : μ * (X + Y) / 2 ≤ X * Y := by
      rcases le_total X Y with hle | hle
      · linarith [mul_le_mul_of_nonneg_right hX (by linarith : 0 ≤ Y),
          mul_le_mul_of_nonneg_left hle hμ_pos.le]
      · linarith [mul_comm μ X ▸ mul_le_mul_of_nonneg_left hY (by linarith : 0 ≤ X),
          mul_le_mul_of_nonneg_left hle hμ_pos.le]
    calc (μ ^ 2 / 2) * ∑ m ∈ Finset.range (2 * k), b (m + 1)
      _ = (μ / 2) * (μ * ∑ m ∈ Finset.range (2 * k), b (m + 1)) := by ring
      _ ≤ (μ / 2) * (Y + X) := mul_le_mul_of_nonneg_left (hsum_dens (2 * k)) (by positivity)
      _ = μ * (X + Y) / 2 := by ring
      _ ≤ X * Y := hXY
  have hns1 : ¬Summable (fun m ↦ b (m + 1)) := by rwa [summable_nat_add_iff 1]
  have htend_2k : Filter.Tendsto (fun k ↦ ∑ m ∈ Finset.range (2 * k), b (m + 1))
      Filter.atTop Filter.atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun m ↦ (hb_pos (m + 1)).le).mp hns1).comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have htend_prod : Filter.Tendsto (fun k ↦ g.dens (2 * k) * g.dens (2 * k + 1))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hprod_ge (htend_2k.const_mul_atTop (by positivity))
  have htend_diff : Filter.Tendsto
      (fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1) - (c : GenContFract ℝ).convs (2 * k))
      Filter.atTop (nhds 0) := by
    have hfun : (fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1) -
          (c : GenContFract ℝ).convs (2 * k)) =
        fun k ↦ (g.dens (2 * k) * g.dens (2 * k + 1))⁻¹ := funext fun k ↦ by
      rw [real_convs_succ_sub c (pair_of_partDen_eq hb (2 * k)).2.2, pow_mul, neg_one_sq, one_pow,
        one_div]
    rw [hfun]
    exact Filter.Tendsto.inv_tendsto_atTop htend_prod
  linarith [tendsto_nhds_unique (c.tendsto_convs_odd.sub c.tendsto_convs_even) htend_diff]

/-- **Seidel–Stern Complete Convergence Criterion**: a non-terminating regular continued fraction
`c` over `ℝ` with partial denominators `b` converges in `ℝ` if and only if `b` is not summable. -/
theorem exists_tendsto_convs_iff_not_summable {c : ContFract ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, (c : GenContFract ℝ).partDens.get? n = some (b n)) :
    (∃ L : ℝ, Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds L)) ↔ ¬Summable b :=
  c.exists_tendsto_convs_iff_evenLimit_eq_oddLimit.trans (evenLimit_eq_oddLimit_iff_not_summable hb)

end ContFract

namespace GenContFract

/-! ### Pringsheim dominance, Worpitzky's disk condition, and Euler series increments -/

section Defs

variable {K : Type*} [NormedField K]

/-- A generalized continued fraction `g` over a normed field `K` satisfies the *Pringsheim dominance
condition* if `‖aₙ‖ + 1 ≤ ‖bₙ‖` for every active partial pair `(aₙ, bₙ)` of `g`. -/
def IsPringsheim (g : GenContFract K) : Prop :=
  ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → ‖gp.a‖ + 1 ≤ ‖gp.b‖

/-- Explicit definition of `GenContFract.IsPringsheim`. -/
theorem isPringsheim_def (g : GenContFract K) :
    g.IsPringsheim = ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → ‖gp.a‖ + 1 ≤ ‖gp.b‖ := by rfl

/-- Characterization of `GenContFract.IsPringsheim` on active partial pairs. -/
@[simp, grind =]
theorem isPringsheim_iff {g : GenContFract K} :
    g.IsPringsheim ↔ ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → ‖gp.a‖ + 1 ≤ ‖gp.b‖ :=
  Iff.rfl

/-- A generalized continued fraction `g` over a normed field `K` satisfies the *Worpitzky disk
condition* if `bₙ = 1` and `‖aₙ‖ ≤ 1 / 4` for every active partial pair `(aₙ, bₙ)` of `g`. -/
def IsWorpitzky (g : GenContFract K) : Prop :=
  ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → gp.b = 1 ∧ ‖gp.a‖ ≤ 1 / 4

/-- Explicit definition of `GenContFract.IsWorpitzky`. -/
theorem isWorpitzky_def (g : GenContFract K) :
    g.IsWorpitzky =
      ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → gp.b = 1 ∧ ‖gp.a‖ ≤ 1 / 4 := by rfl

/-- Characterization of `GenContFract.IsWorpitzky` on active partial pairs. -/
@[simp, grind =]
theorem isWorpitzky_iff {g : GenContFract K} :
    g.IsWorpitzky ↔
      ∀ (n : ℕ) (gp : Pair K), g.s.get? n = some gp → gp.b = 1 ∧ ‖gp.a‖ ≤ 1 / 4 :=
  Iff.rfl

/-- The `i`-th Euler telescoping increment `Δᵢ := -(∏_{j=0}^i (-âⱼ)) / (Bᵢ Bᵢ₊₁)` appearing in
Euler's series representation `Cₙ = h + ∑_{i=0}^{n-1} Δᵢ` (`convs_eq_sum_of_forall_le`). -/
noncomputable def eulerTerm (g : GenContFract K) (i : ℕ) : K :=
  -(∏ j ∈ Finset.range (i + 1), -(g.partNums.get? j).getD 0) / (g.dens i * g.dens (i + 1))

/-- Explicit formula for `GenContFract.eulerTerm`. -/
theorem eulerTerm_def (g : GenContFract K) (i : ℕ) :
    g.eulerTerm i =
      -(∏ j ∈ Finset.range (i + 1), -(g.partNums.get? j).getD 0) /
        (g.dens i * g.dens (i + 1)) := by rfl

/-- Norm of the `i`-th Euler increment `g.eulerTerm i`. -/
@[simp, grind =]
theorem norm_eulerTerm (g : GenContFract K) (i : ℕ) :
    ‖g.eulerTerm i‖ =
      (∏ j ∈ Finset.range (i + 1), ‖(g.partNums.get? j).getD 0‖) /
        (‖g.dens i‖ * ‖g.dens (i + 1)‖) := by
  simp [eulerTerm, norm_div, norm_prod, norm_mul]

private lemma eulerTerm_eq_zero_of_terminatedAt {g : GenContFract K} {i : ℕ}
    (ht : g.TerminatedAt i) : g.eulerTerm i = 0 := by
  rw [eulerTerm_def, Finset.prod_range_succ, partNum_none_iff_s_none.mpr ht, Option.getD_none,
    neg_zero, mul_zero, neg_zero, zero_div]

private lemma convs_sub_convs_eq_sum_eulerTerm {g : GenContFract K} (hB : ∀ k, g.dens k ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) :
    g.convs n - g.convs m = ∑ i ∈ Finset.Ico m n, g.eulerTerm i := by
  have hn := convs_eq_sum_of_forall_le (g := g) (n := n) (fun k _ ↦ hB k)
  have hm := convs_eq_sum_of_forall_le (g := g) (n := m) (fun k _ ↦ hB k)
  simp only [← eulerTerm_def] at hn hm
  rw [hn, hm, add_sub_add_left_eq_sub, ← Finset.sum_range_add_sum_Ico _ hmn]
  ring

private lemma sum_Ico_sub {f : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (f i - f (i + 1)) = f m - f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right m d), ih (Nat.le_add_right m d)]
    ring

private lemma norm_sub_norm_le_norm_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
  have h := norm_add_le (x + y) (-y); rw [add_neg_cancel_right, norm_neg] at h; linarith

end Defs

/-! ### Pringsheim's convergence theorem and unit-disk bound -/

section Pringsheim

variable {K : Type*} [NormedField K] {g : GenContFract K}

private lemma IsPringsheim.aux (hg : g.IsPringsheim) :
    ∀ n : ℕ, ¬g.TerminatedAt n →
      1 ≤ ‖g.dens n‖ ∧
        ∏ j ∈ Finset.range (n + 1), ‖(g.partNums.get? j).getD 0‖ ≤
          ‖g.dens (n + 1)‖ - ‖g.dens n‖ := by
  intro n
  induction n with
  | zero =>
    intro hn0
    obtain ⟨gp, hs0⟩ := Option.ne_none_iff_exists'.mp hn0
    refine ⟨by simp, ?_⟩
    rw [Finset.prod_range_one, partNum_eq_s_a hs0, Option.getD_some, first_den_eq hs0,
      zeroth_den_eq_one, norm_one]
    linarith [hg 0 gp hs0]
  | succ n ih =>
    intro hn1
    obtain ⟨_, hprod⟩ := ih (mt (terminated_stable n.le_succ) hn1)
    obtain ⟨gp, hs1⟩ := Option.ne_none_iff_exists'.mp hn1
    have hdom := hg (n + 1) gp hs1
    have hrev : ‖gp.b‖ * ‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖ ≤ ‖g.dens (n + 2)‖ := by
      rw [← norm_mul, ← norm_mul, dens_recurrence hs1 rfl rfl]
      exact norm_sub_norm_le_norm_add _ _
    refine ⟨by linarith [Finset.prod_nonneg fun (j : ℕ) (_ : j ∈ Finset.range (n + 1)) ↦
      norm_nonneg ((g.partNums.get? j).getD 0)], ?_⟩
    rw [Finset.prod_range_succ, partNum_eq_s_a hs1, Option.getD_some]
    calc (∏ j ∈ Finset.range (n + 1), ‖(g.partNums.get? j).getD 0‖) * ‖gp.a‖
      _ ≤ (‖g.dens (n + 1)‖ - ‖g.dens n‖) * ‖gp.a‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = (‖gp.a‖ + 1) * ‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖ - ‖g.dens (n + 1)‖ := by ring
      _ ≤ ‖gp.b‖ * ‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖ - ‖g.dens (n + 1)‖ := by
          linarith [mul_le_mul_of_nonneg_right hdom (norm_nonneg (g.dens (n + 1)))]
      _ ≤ ‖g.dens (n + 2)‖ - ‖g.dens (n + 1)‖ := by linarith

/-- Under Pringsheim dominance, whenever `g` has not terminated at `n`, the product of active
partial numerator norms up to index `n` is bounded by `‖g.dens (n + 1)‖ - ‖g.dens n‖`. -/
theorem IsPringsheim.prod_norm_partNum_le_norm_dens_sub (hg : g.IsPringsheim) {n : ℕ}
    (hn : ¬g.TerminatedAt n) :
    ∏ j ∈ Finset.range (n + 1), ‖(g.partNums.get? j).getD 0‖ ≤
      ‖g.dens (n + 1)‖ - ‖g.dens n‖ :=
  (hg.aux n hn).2

/-- Under Pringsheim dominance, `n ↦ ‖g.dens n‖` is monotone nondecreasing for all `n ∈ ℕ`. -/
theorem IsPringsheim.monotone_norm_dens (hg : g.IsPringsheim) :
    Monotone fun n ↦ ‖g.dens n‖ := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Decidable.em (g.TerminatedAt n) with ht | hnt
  · rw [dens_stable_of_terminated n.le_succ ht]
  · linarith [hg.prod_norm_partNum_le_norm_dens_sub hnt,
      Finset.prod_nonneg fun (j : ℕ) (_ : j ∈ Finset.range (n + 1)) ↦
        norm_nonneg ((g.partNums.get? j).getD 0)]

/-- Under Pringsheim dominance, every denominator continuant satisfies `1 ≤ ‖g.dens n‖`. -/
theorem IsPringsheim.one_le_norm_dens (hg : g.IsPringsheim) (n : ℕ) : 1 ≤ ‖g.dens n‖ := by
  simpa using hg.monotone_norm_dens (Nat.zero_le n)

/-- Under Pringsheim dominance, every denominator continuant `g.dens n` is nonzero. -/
theorem IsPringsheim.dens_ne_zero (hg : g.IsPringsheim) (n : ℕ) : g.dens n ≠ 0 := fun h0 ↦ by
  have h1 := hg.one_le_norm_dens n; rw [h0, norm_zero] at h1; linarith

private lemma IsPringsheim.norm_eulerTerm_le (hg : g.IsPringsheim) (i : ℕ) :
    ‖g.eulerTerm i‖ ≤ 1 / ‖g.dens i‖ - 1 / ‖g.dens (i + 1)‖ := by
  have hBi : 0 < ‖g.dens i‖ := zero_lt_one.trans_le (hg.one_le_norm_dens i)
  have hBi1 : 0 < ‖g.dens (i + 1)‖ := zero_lt_one.trans_le (hg.one_le_norm_dens (i + 1))
  rcases Decidable.em (g.TerminatedAt i) with ht | hnt
  · rw [eulerTerm_eq_zero_of_terminatedAt ht, dens_stable_of_terminated i.le_succ ht, norm_zero,
      sub_self]
  · rw [norm_eulerTerm]
    calc (∏ j ∈ Finset.range (i + 1), ‖(g.partNums.get? j).getD 0‖) /
          (‖g.dens i‖ * ‖g.dens (i + 1)‖)
      _ ≤ (‖g.dens (i + 1)‖ - ‖g.dens i‖) / (‖g.dens i‖ * ‖g.dens (i + 1)‖) :=
          div_le_div_of_nonneg_right (hg.prod_norm_partNum_le_norm_dens_sub hnt)
            (mul_pos hBi hBi1).le
      _ = 1 / ‖g.dens i‖ - 1 / ‖g.dens (i + 1)‖ := by rw [div_sub_div _ _ hBi.ne' hBi1.ne']; ring

private lemma IsPringsheim.sum_Ico_norm_eulerTerm_le (hg : g.IsPringsheim) {m n : ℕ}
    (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, ‖g.eulerTerm i‖ ≤ 1 / ‖g.dens m‖ - 1 / ‖g.dens n‖ :=
  (Finset.sum_le_sum fun i _ ↦ hg.norm_eulerTerm_le i).trans_eq (sum_Ico_sub hmn)

private lemma IsPringsheim.sum_norm_eulerTerm_le_one (hg : g.IsPringsheim) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖g.eulerTerm i‖ ≤ 1 := by
  have hle : ∑ i ∈ Finset.range n, ‖g.eulerTerm i‖ ≤ 1 - 1 / ‖g.dens n‖ := by
    rw [← Nat.Ico_zero_eq_range]
    simpa using hg.sum_Ico_norm_eulerTerm_le (Nat.zero_le n)
  linarith [show 0 ≤ 1 / ‖g.dens n‖ by positivity]

/-- Telescoping Cauchy estimate under Pringsheim dominance: for `m ≤ n`,
`‖g.convs n - g.convs m‖ ≤ 1 / ‖g.dens m‖ - 1 / ‖g.dens n‖`. -/
theorem IsPringsheim.norm_convs_sub_convs_le (hg : g.IsPringsheim) {m n : ℕ} (hmn : m ≤ n) :
    ‖g.convs n - g.convs m‖ ≤ 1 / ‖g.dens m‖ - 1 / ‖g.dens n‖ := by
  rw [convs_sub_convs_eq_sum_eulerTerm hg.dens_ne_zero hmn]
  exact (norm_sum_le _ _).trans (hg.sum_Ico_norm_eulerTerm_le hmn)

/-- Finite-step unit-disk bound `‖g.convs n - g.h‖ ≤ 1 - 1 / ‖g.dens n‖` under Pringsheim
dominance. -/
theorem IsPringsheim.norm_convs_sub_h_le (hg : g.IsPringsheim) (n : ℕ) :
    ‖g.convs n - g.h‖ ≤ 1 - 1 / ‖g.dens n‖ := by
  simpa using hg.norm_convs_sub_convs_le (Nat.zero_le n)

/-- Strict finite-step open unit-disk bound `‖g.convs n - g.h‖ < 1` for every `n ∈ ℕ` under
Pringsheim dominance. -/
theorem IsPringsheim.norm_convs_sub_h_lt_one (hg : g.IsPringsheim) (n : ℕ) :
    ‖g.convs n - g.h‖ < 1 := by
  linarith [hg.norm_convs_sub_h_le n,
    one_div_pos.mpr (zero_lt_one.trans_le (hg.one_le_norm_dens n))]

/-- Under Pringsheim dominance, `fun i ↦ ‖g.eulerTerm i‖` is summable in `ℝ`. -/
theorem IsPringsheim.summable_norm_eulerTerm (hg : g.IsPringsheim) :
    Summable fun i ↦ ‖g.eulerTerm i‖ :=
  summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hg.sum_norm_eulerTerm_le_one

/-- Under Pringsheim dominance, `∑' i, ‖g.eulerTerm i‖ ≤ 1`. -/
theorem IsPringsheim.tsum_norm_eulerTerm_le_one (hg : g.IsPringsheim) :
    (∑' i, ‖g.eulerTerm i‖) ≤ 1 :=
  hg.summable_norm_eulerTerm.tsum_le_of_sum_range_le hg.sum_norm_eulerTerm_le_one

section Complete

variable [CompleteSpace K]

/-- Over a complete normed field, Pringsheim dominance implies summability of `g.eulerTerm`. -/
theorem IsPringsheim.summable_eulerTerm (hg : g.IsPringsheim) : Summable g.eulerTerm :=
  hg.summable_norm_eulerTerm.of_norm

/-- **Pringsheim's Convergence Theorem**: over a complete normed field `K`, if `g` satisfies
Pringsheim dominance, then `g.convs` converges to `g.h + ∑' i, g.eulerTerm i`. -/
theorem IsPringsheim.tendsto_convs (hg : g.IsPringsheim) :
    Filter.Tendsto g.convs Filter.atTop (nhds (g.h + ∑' i, g.eulerTerm i)) := by
  have hfun : g.convs = fun n ↦ g.h + ∑ i ∈ Finset.range n, g.eulerTerm i := funext fun n ↦ by
    simpa only [← eulerTerm_def] using
      convs_eq_sum_of_forall_le (g := g) (n := n) (fun k _ ↦ hg.dens_ne_zero k)
  exact hfun ▸ tendsto_const_nhds.add hg.summable_eulerTerm.hasSum.tendsto_sum_nat

/-- Under Pringsheim dominance over a complete normed field,
`‖(g.h + ∑' i, g.eulerTerm i) - g.convs m‖ ≤ 1 / ‖g.dens m‖`. -/
theorem IsPringsheim.norm_limit_sub_convs_le (hg : g.IsPringsheim) (m : ℕ) :
    ‖(g.h + ∑' i, g.eulerTerm i) - g.convs m‖ ≤ 1 / ‖g.dens m‖ :=
  le_of_tendsto (hg.tendsto_convs.sub tendsto_const_nhds).norm
    (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ by
      linarith [hg.norm_convs_sub_convs_le hmn, show 0 ≤ 1 / ‖g.dens n‖ by positivity]⟩)

/-- Under Pringsheim dominance over a complete normed field, the limit lies in the closed unit disk
around `g.h`. -/
theorem IsPringsheim.norm_limit_sub_h_le_one (hg : g.IsPringsheim) :
    ‖(g.h + ∑' i, g.eulerTerm i) - g.h‖ ≤ 1 := by simpa using hg.norm_limit_sub_convs_le 0

end Complete

end Pringsheim

/-! ### Worpitzky's circle theorem and radius-`1 / 2` disk bound -/

section Worpitzky

variable {K : Type*} [NormedField K] {g : GenContFract K}

private lemma IsWorpitzky.aux (hg : g.IsWorpitzky) :
    ∀ n : ℕ, ¬g.TerminatedAt n →
      1 ≤ (2 : ℝ) ^ n * ‖g.dens n‖ ∧
        ∏ j ∈ Finset.range (n + 1), (4 * ‖(g.partNums.get? j).getD 0‖) ≤
          (2 : ℝ) ^ (n + 1) * ‖g.dens (n + 1)‖ - (2 : ℝ) ^ n * ‖g.dens n‖ := by
  intro n
  induction n with
  | zero =>
    intro hn0
    obtain ⟨gp, hs0⟩ := Option.ne_none_iff_exists'.mp hn0
    obtain ⟨hb0, ha0⟩ := hg 0 gp hs0
    refine ⟨by simp, ?_⟩
    rw [Finset.prod_range_one, partNum_eq_s_a hs0, Option.getD_some, first_den_eq hs0, hb0,
      zeroth_den_eq_one, norm_one]
    norm_num; linarith
  | succ n ih =>
    intro hn1
    obtain ⟨_, hprod⟩ := ih (mt (terminated_stable n.le_succ) hn1)
    have h1_succ : 1 ≤ (2 : ℝ) ^ (n + 1) * ‖g.dens (n + 1)‖ := by
      linarith [Finset.prod_nonneg fun (j : ℕ) (_ : j ∈ Finset.range (n + 1)) ↦
        (by positivity : 0 ≤ 4 * ‖(g.partNums.get? j).getD 0‖)]
    obtain ⟨gp, hs1⟩ := Option.ne_none_iff_exists'.mp hn1
    obtain ⟨hb1, ha1⟩ := hg (n + 1) gp hs1
    have hrev : ‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖ ≤ ‖g.dens (n + 2)‖ := by
      calc ‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖
        _ = ‖gp.b * g.dens (n + 1)‖ - ‖gp.a * g.dens n‖ := by rw [hb1, one_mul, norm_mul]
        _ ≤ ‖gp.b * g.dens (n + 1) + gp.a * g.dens n‖ := norm_sub_norm_le_norm_add _ _
        _ = ‖g.dens (n + 2)‖ := by rw [dens_recurrence hs1 rfl rfl]
    refine ⟨h1_succ, ?_⟩
    rw [Finset.prod_range_succ, partNum_eq_s_a hs1, Option.getD_some]
    set β₀ := (2 : ℝ) ^ n * ‖g.dens n‖
    set β₁ := (2 : ℝ) ^ (n + 1) * ‖g.dens (n + 1)‖
    set β₂ := (2 : ℝ) ^ (n + 2) * ‖g.dens (n + 2)‖
    have hβ_step : 2 * β₁ - (4 * ‖gp.a‖) * β₀ ≤ β₂ := by
      have hmul := mul_le_mul_of_nonneg_left hrev (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2))
      dsimp only [β₀, β₁, β₂]
      linarith [show 2 * ((2 : ℝ) ^ (n + 1) * ‖g.dens (n + 1)‖) -
          (4 * ‖gp.a‖) * ((2 : ℝ) ^ n * ‖g.dens n‖) =
        (2 : ℝ) ^ (n + 2) * (‖g.dens (n + 1)‖ - ‖gp.a‖ * ‖g.dens n‖) by ring]
    calc (∏ j ∈ Finset.range (n + 1), (4 * ‖(g.partNums.get? j).getD 0‖)) * (4 * ‖gp.a‖)
      _ ≤ (β₁ - β₀) * (4 * ‖gp.a‖) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ (β₁ - β₀) * (4 * ‖gp.a‖) + (1 - 4 * ‖gp.a‖) * β₁ :=
          le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
      _ = 2 * β₁ - (4 * ‖gp.a‖) * β₀ - β₁ := by ring
      _ ≤ β₂ - β₁ := by linarith

/-- Under Worpitzky's disk condition, whenever `g` has not terminated at `n`, the scaled partial
numerator product `∏ j ∈ Finset.range (n + 1), (4 * ‖âⱼ‖)` is bounded above by
`2 ^ (n + 1) * ‖g.dens (n + 1)‖ - 2 ^ n * ‖g.dens n‖`. -/
theorem IsWorpitzky.prod_four_mul_norm_partNum_le (hg : g.IsWorpitzky) {n : ℕ}
    (hn : ¬g.TerminatedAt n) :
    ∏ j ∈ Finset.range (n + 1), (4 * ‖(g.partNums.get? j).getD 0‖) ≤
      (2 : ℝ) ^ (n + 1) * ‖g.dens (n + 1)‖ - (2 : ℝ) ^ n * ‖g.dens n‖ :=
  (hg.aux n hn).2

/-- Under Worpitzky's disk condition, `n ↦ 2 ^ n * ‖g.dens n‖` is monotone nondecreasing. -/
theorem IsWorpitzky.monotone_two_pow_mul_norm_dens (hg : g.IsWorpitzky) :
    Monotone fun n ↦ (2 : ℝ) ^ n * ‖g.dens n‖ := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Decidable.em (g.TerminatedAt n) with ht | hnt
  · rw [dens_stable_of_terminated n.le_succ ht, pow_succ]
    linarith [show 0 ≤ (2 : ℝ) ^ n * ‖g.dens n‖ by positivity]
  · linarith [hg.prod_four_mul_norm_partNum_le hnt,
      Finset.prod_nonneg fun (j : ℕ) (_ : j ∈ Finset.range (n + 1)) ↦
        (by positivity : 0 ≤ 4 * ‖(g.partNums.get? j).getD 0‖)]

/-- Under Worpitzky's disk condition, `1 ≤ 2 ^ n * ‖g.dens n‖` for all `n ∈ ℕ`. -/
theorem IsWorpitzky.one_le_two_pow_mul_norm_dens (hg : g.IsWorpitzky) (n : ℕ) :
    1 ≤ (2 : ℝ) ^ n * ‖g.dens n‖ := by
  simpa using hg.monotone_two_pow_mul_norm_dens (Nat.zero_le n)

/-- Under Worpitzky's disk condition, `(2⁻¹) ^ n ≤ ‖g.dens n‖` for all `n ∈ ℕ`. -/
theorem IsWorpitzky.two_pow_neg_le_norm_dens (hg : g.IsWorpitzky) (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n ≤ ‖g.dens n‖ := by
  calc (2 : ℝ)⁻¹ ^ n
    _ ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * ‖g.dens n‖) :=
        le_mul_of_one_le_right (by positivity) (hg.one_le_two_pow_mul_norm_dens n)
    _ = ((2 : ℝ)⁻¹ * 2) ^ n * ‖g.dens n‖ := by rw [← mul_assoc, ← mul_pow]
    _ = ‖g.dens n‖ := by norm_num

/-- Under Worpitzky's disk condition, every denominator continuant `g.dens n` is nonzero. -/
theorem IsWorpitzky.dens_ne_zero (hg : g.IsWorpitzky) (n : ℕ) : g.dens n ≠ 0 := fun h0 ↦ by
  have h1 := hg.two_pow_neg_le_norm_dens n; rw [h0, norm_zero] at h1
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]

private lemma IsWorpitzky.norm_eulerTerm_le (hg : g.IsWorpitzky) (i : ℕ) :
    ‖g.eulerTerm i‖ ≤
      (1 / ((2 : ℝ) ^ i * ‖g.dens i‖) - 1 / ((2 : ℝ) ^ (i + 1) * ‖g.dens (i + 1)‖)) / 2 := by
  set β₀ := (2 : ℝ) ^ i * ‖g.dens i‖
  set β₁ := (2 : ℝ) ^ (i + 1) * ‖g.dens (i + 1)‖
  have hβ₀ : 0 < β₀ := zero_lt_one.trans_le (hg.one_le_two_pow_mul_norm_dens i)
  have hβ₁ : 0 < β₁ := zero_lt_one.trans_le (hg.one_le_two_pow_mul_norm_dens (i + 1))
  rcases Decidable.em (g.TerminatedAt i) with ht | hnt
  · rw [eulerTerm_eq_zero_of_terminatedAt ht, norm_zero]
    have hle : 1 / β₁ ≤ 1 / β₀ :=
      one_div_le_one_div_of_le hβ₀ (hg.monotone_two_pow_mul_norm_dens i.le_succ)
    linarith
  · rw [norm_eulerTerm]
    have hprod_eq : (4 : ℝ) ^ (i + 1) * ∏ j ∈ Finset.range (i + 1), ‖(g.partNums.get? j).getD 0‖ =
        ∏ j ∈ Finset.range (i + 1), (4 * ‖(g.partNums.get? j).getD 0‖) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hden_eq : (4 : ℝ) ^ (i + 1) * (‖g.dens i‖ * ‖g.dens (i + 1)‖) = 2 * (β₀ * β₁) := by
      dsimp only [β₀, β₁]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]; ring
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (i + 1) := by positivity
    calc (∏ j ∈ Finset.range (i + 1), ‖(g.partNums.get? j).getD 0‖) /
          (‖g.dens i‖ * ‖g.dens (i + 1)‖)
      _ = ((4 : ℝ) ^ (i + 1) * ∏ j ∈ Finset.range (i + 1), ‖(g.partNums.get? j).getD 0‖) /
            ((4 : ℝ) ^ (i + 1) * (‖g.dens i‖ * ‖g.dens (i + 1)‖)) := by
          rw [mul_div_mul_left _ _ h4pos.ne']
      _ = (∏ j ∈ Finset.range (i + 1), (4 * ‖(g.partNums.get? j).getD 0‖)) / (2 * (β₀ * β₁)) := by
          rw [hprod_eq, hden_eq]
      _ ≤ (β₁ - β₀) / (2 * (β₀ * β₁)) :=
          div_le_div_of_nonneg_right (hg.prod_four_mul_norm_partNum_le hnt) (by positivity)
      _ = (1 / β₀ - 1 / β₁) / 2 := by rw [div_sub_div _ _ hβ₀.ne' hβ₁.ne']; ring

private lemma IsWorpitzky.sum_Ico_norm_eulerTerm_le (hg : g.IsWorpitzky) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, ‖g.eulerTerm i‖ ≤
      (1 / ((2 : ℝ) ^ m * ‖g.dens m‖) - 1 / ((2 : ℝ) ^ n * ‖g.dens n‖)) / 2 := by
  let f : ℕ → ℝ := fun i ↦ (1 / ((2 : ℝ) ^ i * ‖g.dens i‖)) / 2
  calc ∑ i ∈ Finset.Ico m n, ‖g.eulerTerm i‖
    _ ≤ ∑ i ∈ Finset.Ico m n, (f i - f (i + 1)) :=
        Finset.sum_le_sum fun i _ ↦ by dsimp only [f]; rw [← sub_div]; exact hg.norm_eulerTerm_le i
    _ = f m - f n := sum_Ico_sub hmn
    _ = (1 / ((2 : ℝ) ^ m * ‖g.dens m‖) - 1 / ((2 : ℝ) ^ n * ‖g.dens n‖)) / 2 := by
        dsimp only [f]; ring

private lemma IsWorpitzky.sum_norm_eulerTerm_le_half (hg : g.IsWorpitzky) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖g.eulerTerm i‖ ≤ 1 / 2 := by
  have hle : ∑ i ∈ Finset.range n, ‖g.eulerTerm i‖ ≤
      (1 - 1 / ((2 : ℝ) ^ n * ‖g.dens n‖)) / 2 := by
    rw [← Nat.Ico_zero_eq_range]; simpa using hg.sum_Ico_norm_eulerTerm_le (Nat.zero_le n)
  linarith [show 0 ≤ 1 / ((2 : ℝ) ^ n * ‖g.dens n‖) by positivity]

/-- Telescoping Cauchy estimate under Worpitzky's disk condition: for `m ≤ n`,
`‖g.convs n - g.convs m‖ ≤ (1 / (2 ^ m * ‖g.dens m‖) - 1 / (2 ^ n * ‖g.dens n‖)) / 2`. -/
theorem IsWorpitzky.norm_convs_sub_convs_le (hg : g.IsWorpitzky) {m n : ℕ} (hmn : m ≤ n) :
    ‖g.convs n - g.convs m‖ ≤
      (1 / ((2 : ℝ) ^ m * ‖g.dens m‖) - 1 / ((2 : ℝ) ^ n * ‖g.dens n‖)) / 2 := by
  rw [convs_sub_convs_eq_sum_eulerTerm hg.dens_ne_zero hmn]
  exact (norm_sum_le _ _).trans (hg.sum_Ico_norm_eulerTerm_le hmn)

/-- Finite-step disk bound `‖g.convs n - g.h‖ ≤ (1 - 1 / (2 ^ n * ‖g.dens n‖)) / 2` under
Worpitzky's disk condition. -/
theorem IsWorpitzky.norm_convs_sub_h_le (hg : g.IsWorpitzky) (n : ℕ) :
    ‖g.convs n - g.h‖ ≤ (1 - 1 / ((2 : ℝ) ^ n * ‖g.dens n‖)) / 2 := by
  simpa using hg.norm_convs_sub_convs_le (Nat.zero_le n)

/-- Strict finite-step open disk bound `‖g.convs n - g.h‖ < 1 / 2` for every `n ∈ ℕ` under
Worpitzky's disk condition. -/
theorem IsWorpitzky.norm_convs_sub_h_lt_half (hg : g.IsWorpitzky) (n : ℕ) :
    ‖g.convs n - g.h‖ < 1 / 2 := by
  linarith [hg.norm_convs_sub_h_le n,
    one_div_pos.mpr (zero_lt_one.trans_le (hg.one_le_two_pow_mul_norm_dens n))]

/-- Under Worpitzky's disk condition, `fun i ↦ ‖g.eulerTerm i‖` is summable in `ℝ`. -/
theorem IsWorpitzky.summable_norm_eulerTerm (hg : g.IsWorpitzky) :
    Summable fun i ↦ ‖g.eulerTerm i‖ :=
  summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hg.sum_norm_eulerTerm_le_half

/-- Under Worpitzky's disk condition, `∑' i, ‖g.eulerTerm i‖ ≤ 1 / 2`. -/
theorem IsWorpitzky.tsum_norm_eulerTerm_le_half (hg : g.IsWorpitzky) :
    (∑' i, ‖g.eulerTerm i‖) ≤ 1 / 2 :=
  hg.summable_norm_eulerTerm.tsum_le_of_sum_range_le hg.sum_norm_eulerTerm_le_half

section Complete

variable [CompleteSpace K]

/-- Over a complete normed field, Worpitzky's condition implies summability of `g.eulerTerm`. -/
theorem IsWorpitzky.summable_eulerTerm (hg : g.IsWorpitzky) : Summable g.eulerTerm :=
  hg.summable_norm_eulerTerm.of_norm

/-- **Worpitzky's Circle Theorem**: over a complete normed field `K`, if `g` satisfies Worpitzky's
disk condition, then `g.convs` converges to `g.h + ∑' i, g.eulerTerm i`. -/
theorem IsWorpitzky.tendsto_convs (hg : g.IsWorpitzky) :
    Filter.Tendsto g.convs Filter.atTop (nhds (g.h + ∑' i, g.eulerTerm i)) := by
  have hfun : g.convs = fun n ↦ g.h + ∑ i ∈ Finset.range n, g.eulerTerm i := funext fun n ↦ by
    simpa only [← eulerTerm_def] using
      convs_eq_sum_of_forall_le (g := g) (n := n) (fun k _ ↦ hg.dens_ne_zero k)
  exact hfun ▸ tendsto_const_nhds.add hg.summable_eulerTerm.hasSum.tendsto_sum_nat

/-- Under Worpitzky's disk condition over a complete normed field,
`‖(g.h + ∑' i, g.eulerTerm i) - g.convs m‖ ≤ 1 / (2 ^ (m + 1) * ‖g.dens m‖)`. -/
theorem IsWorpitzky.norm_limit_sub_convs_le (hg : g.IsWorpitzky) (m : ℕ) :
    ‖(g.h + ∑' i, g.eulerTerm i) - g.convs m‖ ≤ 1 / ((2 : ℝ) ^ (m + 1) * ‖g.dens m‖) :=
  le_of_tendsto (hg.tendsto_convs.sub tendsto_const_nhds).norm
    (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ by
      have heq : (1 / ((2 : ℝ) ^ m * ‖g.dens m‖)) / 2 =
          1 / ((2 : ℝ) ^ (m + 1) * ‖g.dens m‖) := by rw [div_div, pow_succ]; ring
      linarith [hg.norm_convs_sub_convs_le hmn,
        show 0 ≤ 1 / ((2 : ℝ) ^ n * ‖g.dens n‖) by positivity]⟩)

/-- Under Worpitzky's disk condition over a complete normed field, the limit lies in the closed
disk of radius `1 / 2` centered at `g.h`. -/
theorem IsWorpitzky.norm_limit_sub_h_le_half (hg : g.IsWorpitzky) :
    ‖(g.h + ∑' i, g.eulerTerm i) - g.h‖ ≤ 1 / 2 := by simpa using hg.norm_limit_sub_convs_le 0

end Complete

end Worpitzky

end GenContFract

/-! ### Domain-authentic non-terminating real witnesses -/

namespace ContFract

private def ofPosSeq (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) : ContFract ℝ :=
  ⟨⟨⟨0, Stream'.Seq.ofStream fun n ↦ ⟨1, b n⟩⟩, fun n a ha ↦ by
      have hs : (⟨0, Stream'.Seq.ofStream fun n ↦ ⟨1, b n⟩⟩ : GenContFract ℝ).s.get? n =
          some ⟨1, b n⟩ := rfl
      rw [GenContFract.partNum_eq_s_a hs, Option.some.injEq] at ha; exact ha.symm⟩,
    fun n d hd ↦ by
      have hs : (⟨0, Stream'.Seq.ofStream fun n ↦ ⟨1, b n⟩⟩ : GenContFract ℝ).s.get? n =
          some ⟨1, b n⟩ := rfl
      rw [GenContFract.partDen_eq_s_b hs, Option.some.injEq] at hd; exact hd ▸ hb n⟩

private lemma partDens_ofPosSeq (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (n : ℕ) :
    (ofPosSeq b hb : GenContFract ℝ).partDens.get? n = some (b n) :=
  GenContFract.partDen_eq_s_b (s_nth_eq := (rfl : (ofPosSeq b hb : GenContFract ℝ).s.get? n = _))

/-- Domain-authentic real witness for Seidel–Stern and Stern–Stolz: the infinite regular continued
fraction with geometric partial denominators `bₙ = (1 / 2) ^ n` has `evenLimit < oddLimit` and
divergent convergents, whereas the golden-ratio continued fraction with `bₙ = 1` never terminates
and has convergent convergents. -/
theorem exists_divergent_and_convergent_real :
    (∃ c : ContFract ℝ, (∀ n, ¬(c : GenContFract ℝ).TerminatedAt n) ∧
      c.evenLimit < c.oddLimit ∧
      ¬∃ L : ℝ, Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds L)) ∧
    (∃ c : ContFract ℝ, (∀ n, ¬(c : GenContFract ℝ).TerminatedAt n) ∧
      c.evenLimit = c.oddLimit ∧
      ∃ L : ℝ, Filter.Tendsto (c : GenContFract ℝ).convs Filter.atTop (nhds L)) := by
  constructor
  · let b : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
    have hb_pos : ∀ n, 0 < b n := fun _ ↦ by positivity
    have hb_get := partDens_ofPosSeq b hb_pos
    have hs : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ⟨ofPosSeq b hb_pos, fun n ↦ (pair_of_partDen_eq hb_get n).2.2,
      evenLimit_lt_oddLimit_of_summable hb_get hs,
      not_exists_tendsto_convs_of_summable hb_get hs⟩
  · let b : ℕ → ℝ := fun _ ↦ 1
    have hb_pos : ∀ n, 0 < b n := fun _ ↦ one_pos
    have hb_get := partDens_ofPosSeq b hb_pos
    have hns : ¬Summable b := fun h ↦ by
      have heq := tendsto_nhds_unique h.tendsto_atTop_zero (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at heq
    exact ⟨ofPosSeq b hb_pos, fun n ↦ (pair_of_partDen_eq hb_get n).2.2,
      (evenLimit_eq_oddLimit_iff_not_summable hb_get).mpr hns,
      (exists_tendsto_convs_iff_not_summable hb_get).mpr hns⟩

end ContFract

namespace GenContFract

/-- Domain-authentic real witness: the infinite continued fraction `[0; (1 / 4, 1), (1 / 4, 1), …]`
over `ℝ` never terminates, satisfies Worpitzky's disk condition, and fails Pringsheim dominance. -/
theorem exists_isWorpitzky_not_isPringsheim_real :
    ∃ g : GenContFract ℝ, (∀ n, ¬g.TerminatedAt n) ∧ g.IsWorpitzky ∧ ¬g.IsPringsheim := by
  let g : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1 / 4, 1⟩⟩
  have hs : ∀ n, g.s.get? n = some ⟨1 / 4, 1⟩ := fun _ ↦ rfl
  refine ⟨g, fun n ↦ by rw [terminatedAt_iff_s_none, hs n]; simp, fun n gp hgp ↦ ?_, fun hp ↦ ?_⟩
  · rw [hs n, Option.some.injEq] at hgp; subst hgp; exact ⟨rfl, by norm_num⟩
  · have h0 := hp 0 ⟨1 / 4, 1⟩ (hs 0); norm_num at h0

/-- Domain-authentic real witness: the infinite continued fraction `[0; (1, 2), (1, 2), …]` over
`ℝ` never terminates, satisfies Pringsheim dominance, and fails Worpitzky's disk condition. -/
theorem exists_isPringsheim_not_isWorpitzky_real :
    ∃ g : GenContFract ℝ, (∀ n, ¬g.TerminatedAt n) ∧ g.IsPringsheim ∧ ¬g.IsWorpitzky := by
  let g : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1, 2⟩⟩
  have hs : ∀ n, g.s.get? n = some ⟨1, 2⟩ := fun _ ↦ rfl
  refine ⟨g, fun n ↦ by rw [terminatedAt_iff_s_none, hs n]; simp, fun n gp hgp ↦ ?_, fun hw ↦ ?_⟩
  · rw [hs n, Option.some.injEq] at hgp; subst hgp; norm_num
  · have h0 := (hw 0 ⟨1, 2⟩ (hs 0)).1; norm_num at h0

end GenContFract
