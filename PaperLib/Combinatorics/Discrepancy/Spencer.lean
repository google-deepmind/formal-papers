module

public import PaperLib.Combinatorics.Discrepancy.SetSystem

import PaperLib.Combinatorics.Discrepancy.BeckSpencer
import PaperLib.Combinatorics.Discrepancy.PartialColoring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spencer's Six-Standard-Deviations Discrepancy Theorem

This module proves Spencer's $O(\sqrt{T})$ discrepancy theorem for both finite set systems and
signed $\{-1, 1\}$ vector families, building on the Matoušek--Spencer entropy partial-coloring
theorem (`PaperLib.Combinatorics.Discrepancy.PartialColoring`), the iterated partial-to-full
coloring combinator (`PaperLib.Combinatorics.Discrepancy.SetSystem`), and the Beck--Spencer
fractional hypercube rounding machinery (`PaperLib.Combinatorics.Discrepancy.BeckSpencer`).

1. **Explicit discrepancy constants (`Discrepancy.spencerSetConst`,
   `Discrepancy.spencerVecConst`)**: explicit positive constants $C_{\mathrm{set}} = 1000$ and
   $C_{\mathrm{vec}} = 2 + 6 C_{\mathrm{set}} = 6002$ together with their definitional and
   positivity API lemmas.
2. **Unweighted subset and set-system Spencer theorems
   (`Discrepancy.exists_isSignVectorOn_discrepancy_le_sqrt`,
   `Discrepancy.hasSubsetDiscrepancyAtMost_sqrt_of_card_le`,
   `Discrepancy.hasSetDiscrepancyAtMost_sqrt_of_card_le`,
   `Discrepancy.setDiscrepancy_le_sqrt_of_card_le`)**: for any $T \ge 1$, any finite set $X$ with
   $|X| \le T$, and any family $\mathcal{A}$ with $|\mathcal{A}| \le T + 1$, iterated
   entropy partial coloring at contraction fraction $\gamma = 1/10$ and stage thresholds
   $\delta(m) = 2\sqrt{m \log(50(T + 1)/m)}$ yields a subset sign vector supported on $X$ of
   discrepancy at most $C_{\mathrm{set}}\sqrt{T}$ across all $S \in \mathcal{A}$. Specializing to
   $X = \mathrm{Finset.univ}$ over a finite ground type `[Fintype α]` bounds
   $\mathrm{disc}(\mathcal{A}) \le C_{\mathrm{set}}\sqrt{T}$ whenever $|\alpha| \le T$ and
   $|\mathcal{A}| \le T$.
3. **Signed-vector Spencer theorem
   (`Discrepancy.exists_isSignVector_sum_mul_le_sqrt_fintype`,
   `Discrepancy.exists_isSignVector_sum_mul_le_sqrt`)**: for any $m, T \in \mathbb{N}$ and any
   $v : \mathrm{Fin}\,T \to \mathrm{Fin}\,m \to \{-1, 1\}$, linear-algebraic Beck--Fiala floating
   reduction yields $u \in [0, 1]^m$ with at most $T$ floating coordinates satisfying
   $\sum_j v_{i,j}(2u_j - 1) = 0$ for all $i$, and dyadic carry rounding across $T$ binary
   stages using the subset Spencer theorem produces $\varepsilon \in \{-1, 1\}^m$ with
   $|\sum_j v_{i,j}\varepsilon_j| \le C_{\mathrm{vec}}\sqrt{T}$ for every $i \in \mathrm{Fin}\,T$.
4. **Nontrivial witnesses and sharpness checks
   (`Discrepancy.exists_nontrivial_spencer_witness_fin_four`,
   `Discrepancy.not_exists_isSignVector_sum_mul_lt_two_fin_two`,
   `Discrepancy.not_exists_isSignVector_sum_mul_lt_one_fin_two`,
   `Discrepancy.exists_isSignVector_sum_mul_le_two_fin_two`)**: explicit attainment and
   lower-bound witnesses on $\mathrm{Fin}\,4$ and orthogonal $\mathrm{Fin}\,2$ Hadamard rows
   showing that discrepancy $2$ is best possible on two orthogonal $\pm 1$ vectors of length $2$.

## Main declarations

- `Discrepancy.spencerSetConst`, `Discrepancy.spencerSetConst_def`,
  `Discrepancy.spencerSetConst_pos`, `Discrepancy.spencerSetConst_nonneg`,
  `Discrepancy.spencerVecConst`, `Discrepancy.spencerVecConst_def`,
  `Discrepancy.spencerVecConst_pos`, `Discrepancy.spencerVecConst_nonneg`: explicit Spencer
  discrepancy constants and positivity API.
- `Discrepancy.exists_isSignVectorOn_discrepancy_le_sqrt`,
  `Discrepancy.hasSubsetDiscrepancyAtMost_sqrt_of_card_le`,
  `Discrepancy.hasSetDiscrepancyAtMost_sqrt_of_card_le`,
  `Discrepancy.setDiscrepancy_le_sqrt_of_card_le`: unweighted subset and combinatorial
  set-system Spencer theorems.
- `Discrepancy.exists_isSignVector_sum_mul_le_sqrt_fintype`,
  `Discrepancy.exists_isSignVector_sum_mul_le_sqrt`: $\pm 1$-matrix signed-vector Spencer theorem
  over finite index types and `Fin T → Fin m → ℝ`.
- `Discrepancy.exists_nontrivial_spencer_witness_fin_four`,
  `Discrepancy.not_exists_isSignVector_sum_mul_lt_two_fin_two`,
  `Discrepancy.not_exists_isSignVector_sum_mul_lt_one_fin_two`,
  `Discrepancy.exists_isSignVector_sum_mul_le_two_fin_two`: concrete attainment and sharpness
  witnesses on `Fin 4` and `Fin 2`.

## References

* Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler, *The Success Probability in Levine’s Hat
  Problem, and Independent Sets in Graphs*, arXiv:2208.06858 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Discrepancy

/-! ### Section 1: Explicit Discrepancy Constants and Elementary Series Estimates -/

section Constants

/-- Explicit constant in Spencer's $O(\sqrt{T})$ set-system discrepancy theorem. -/
@[expose] def spencerSetConst : ℝ := 1000

/-- Explicit definitional formula for `Discrepancy.spencerSetConst`. -/
lemma spencerSetConst_def : spencerSetConst = 1000 := rfl

/-- `Discrepancy.spencerSetConst` is strictly positive. -/
lemma spencerSetConst_pos : 0 < spencerSetConst := by
  rw [spencerSetConst_def]; norm_num

/-- `Discrepancy.spencerSetConst` is nonnegative. -/
lemma spencerSetConst_nonneg : 0 ≤ spencerSetConst := spencerSetConst_pos.le

/-- Explicit constant in the signed-vector Spencer theorem for $\pm 1$ vector families. -/
@[expose] def spencerVecConst : ℝ := 2 + 6 * spencerSetConst

/-- Explicit definitional formula for `Discrepancy.spencerVecConst`. -/
lemma spencerVecConst_def : spencerVecConst = 2 + 6 * spencerSetConst := rfl

/-- `Discrepancy.spencerVecConst` is strictly positive. -/
lemma spencerVecConst_pos : 0 < spencerVecConst := by
  rw [spencerVecConst_def]; linarith [spencerSetConst_pos]

/-- `Discrepancy.spencerVecConst` is nonnegative. -/
lemma spencerVecConst_nonneg : 0 ≤ spencerVecConst := spencerVecConst_pos.le

end Constants

section AnalyticHelpers

private lemma mul_log_div_le_mul_log_div {N x y : ℝ} (hN : 0 < N) (hx : 0 < x)
    (hxy : x ≤ y) (hexp : Real.exp 1 ≤ N / y) :
    x * Real.log (N / x) ≤ y * Real.log (N / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hNy : 0 < N / y := div_pos hN hy
  have hyx : 0 < y / x := div_pos hy hx
  have hdiv : N / x = (N / y) * (y / x) := by field_simp [hx.ne', hy.ne']
  have hlog_eq : Real.log (N / x) = Real.log (N / y) + Real.log (y / x) := by
    rw [hdiv, Real.log_mul hNy.ne' hyx.ne']
  have hlog_yx : x * Real.log (y / x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hyx) hx.le
    calc x * Real.log (y / x) ≤ x * (y / x - 1) := h1
      _ = y - x := by field_simp [hx.ne']
  have hlog_ge_one : 1 ≤ Real.log (N / y) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have hprod : 0 ≤ (y - x) * (Real.log (N / y) - 1) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hlog_ge_one)
  rw [hlog_eq]
  linarith

private lemma log_hundred_le_seven : Real.log 100 ≤ 7 := by
  have h2_7 : (100 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
  have hpow : (2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
    pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
  have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlt : (100 : ℝ) < Real.exp 7 := h2_7.trans (hexp7 ▸ hpow)
  exact (Real.log_lt_log (by norm_num) hlt).le.trans_eq (Real.log_exp 7)

private lemma log_ten_ninths_le_one : Real.log (10 / 9 : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  linarith

private lemma sqrt_nine_tenths_le : √(9 / 10 : ℝ) ≤ 19 / 20 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = (√x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Real.sqrt_mul hx, ih, pow_succ']

private lemma sum_range_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne]
  have heq : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
    have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    field_simp [hrm1, h1mr.ne']; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) h1mr.le

private lemma sum_range_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) * r ^ j ≤ r / (1 - r) ^ 2 := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∀ n : ℕ,
      (1 - r) * (∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j) + (n : ℝ) * r ^ (n + 1) =
        r * ∑ j ∈ Finset.range n, r ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlhs : ∑ j ∈ Finset.range (n + 2), (j : ℝ) * r ^ j =
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j +
            ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) :=
        Finset.sum_range_succ (fun j ↦ (j : ℝ) * r ^ j) (n + 1)
      have hrhs : ∑ j ∈ Finset.range (n + 1), r ^ j =
          ∑ j ∈ Finset.range n, r ^ j + r ^ n :=
        Finset.sum_range_succ (fun j ↦ r ^ j) n
      have hpow1 : r ^ (n + 2) = r * r ^ (n + 1) := pow_succ' r (n + 1)
      have hpow2 : r * r ^ n = r ^ (n + 1) := (pow_succ' r n).symm
      rw [hlhs, hrhs]
      calc (1 - r) * (∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j +
              ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) + ((n + 1 : ℕ) : ℝ) * r ^ (n + 2)
          = ((1 - r) * (∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j) +
              (n : ℝ) * r ^ (n + 1)) + r ^ (n + 1) := by rw [hpow1]; push_cast; ring
        _ = r * ∑ j ∈ Finset.range n, r ^ j + r * r ^ n := by rw [ih, hpow2]
        _ = r * (∑ j ∈ Finset.range n, r ^ j + r ^ n) := by ring
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hr0 (sq_nonneg _)
  | succ n =>
    have hnonneg : 0 ≤ (n : ℝ) * r ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
    have hmul_le : (1 - r) * (∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j) ≤
        r / (1 - r) := by
      have hgeom := mul_le_mul_of_nonneg_left (sum_range_geom_le hr0 hr1 n) hr0
      rw [mul_one_div] at hgeom
      linarith [hid n]
    have hdiv := (le_div_iff₀ h1mr).mpr (by linarith :
      (∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j) * (1 - r) ≤ r / (1 - r))
    exact hdiv.trans_eq (by rw [div_div, sq])

end AnalyticHelpers

/-! ### Section 2: Unweighted Subset and Set-System Spencer Theorems -/

section SetSystemSpencer

/-- **Subset Spencer theorem**: for any ground type $\alpha$, finite subset $X : \mathrm{Finset}\,
\alpha$, finite family $\mathcal{A} : \mathrm{Finset}\,(\mathrm{Finset}\,\alpha)$, and integer
$T \ge 1$ with $|X| \le T$ and $|\mathcal{A}| \le T + 1$, there exists a subset sign vector $\chi$
supported on $X$ (`Discrepancy.IsSignVectorOn`) such that
$\bigl|\sum_{v \in S} \chi(v)\bigr| \le C_{\mathrm{set}}\sqrt{T}$ for every
$S \in \mathcal{A}$. -/
theorem exists_isSignVectorOn_discrepancy_le_sqrt {α : Type*} (X : Finset α)
    (𝒜 : Finset (Finset α)) {T : ℕ} (hT : 1 ≤ T) (hX : X.card ≤ T) (h𝒜 : 𝒜.card ≤ T + 1) :
    ∃ χ : α → ℝ, IsSignVectorOn (X : Set α) χ ∧
      ∀ S ∈ 𝒜, |∑ v ∈ S, χ v| ≤ spencerSetConst * √(T : ℝ) := by
  classical
  let N : ℝ := 50 * ((T + 1 : ℕ) : ℝ)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTp1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : 0 < N := by positivity
  let δ : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 2 * √((m : ℝ) * Real.log (N / (m : ℝ)))
  have hδ_nonneg : ∀ m : ℕ, 0 ≤ δ m := fun m ↦ by
    dsimp only [δ]; split_ifs <;> positivity
  have hstep : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ x ∉ Y, χ x = 0) ∧
        (1 / 10 : ℝ) * (Y.card : ℝ) ≤ ∑ x ∈ Y, |χ x| ∧
        ∀ A ∈ (𝒜 : Set (Finset α)), |∑ x ∈ A, χ x| ≤ δ Y.card := by
    intro Y hYX hYne
    let m : ℕ := Y.card
    have hm_pos : 0 < m := hYne.card_pos
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_T : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.card_le_card hYX).trans hX
    have hexp_le : Real.exp 1 ≤ N / (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (m : ℝ) :=
        (one_le_div hm_rpos).mpr (by push_cast; linarith)
      have hexp3 : Real.exp 1 < 50 := Real.exp_one_lt_three.trans (by norm_num)
      have h50 : (50 : ℝ) ≤ N / (m : ℝ) := by
        dsimp only [N]
        calc (50 : ℝ) = 50 * 1 := by ring
          _ ≤ 50 * (((T + 1 : ℕ) : ℝ) / (m : ℝ)) := by nlinarith
          _ = 50 * ((T + 1 : ℕ) : ℝ) / (m : ℝ) := by ring
      exact hexp3.le.trans h50
    have hlog_ge_one : 1 ≤ Real.log (N / (m : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp_le
    let C_Y : Finset (Finset α) := (𝒜.image (· ∩ Y)).filter Finset.Nonempty
    let Δ : Finset α → ℝ := fun _ ↦ δ m
    have hδ_eq : δ m = 2 * √((m : ℝ) * Real.log (N / (m : ℝ))) := by
      simp [δ, hm_pos.ne']
    have hΔ_ge : ∀ S ∈ C_Y, 2 * √(S.card : ℝ) ≤ Δ S := by
      intro S hS
      have hSY : S ⊆ Y := by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
        exact Finset.inter_subset_right
      have hS_le : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.card_le_card hSY
      dsimp only [Δ]
      rw [hδ_eq]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      calc (S.card : ℝ) ≤ (m : ℝ) := hS_le
        _ = (m : ℝ) * 1 := (mul_one _).symm
        _ ≤ (m : ℝ) * Real.log (N / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_ge_one hm_rpos.le
    have hCY_card : (C_Y.card : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
      have hle : C_Y.card ≤ 𝒜.card :=
        (Finset.card_filter_le _ _).trans Finset.card_image_le
      exact_mod_cast hle.trans h𝒜
    have hsum_exp :
        (∑ S ∈ C_Y with S.Nonempty, Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ)))) ≤
          (Y.card : ℝ) / 50 := by
      have hfilt : C_Y.filter Finset.Nonempty = C_Y :=
        Finset.filter_true_of_mem fun _ hS ↦ (Finset.mem_filter.mp hS).2
      rw [hfilt]
      have hterm : ∀ S ∈ C_Y,
          Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ))) ≤ (m : ℝ) / N := by
        intro S hS
        have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
        have hSY : S ⊆ Y := by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
          exact Finset.inter_subset_right
        have hS_le : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.card_le_card hSY
        have hΔsq : (Δ S) ^ 2 = 4 * ((m : ℝ) * Real.log (N / (m : ℝ))) := by
          dsimp only [Δ]
          rw [hδ_eq, mul_pow, Real.sq_sqrt (mul_nonneg hm_rpos.le (by linarith))]
          norm_num
        have hexp_arg : -(Δ S) ^ 2 / (4 * (S.card : ℝ)) ≤ -Real.log (N / (m : ℝ)) := by
          rw [hΔsq, neg_div]
          have hlog_nonneg : 0 ≤ Real.log (N / (m : ℝ)) := by linarith
          have h1 : Real.log (N / (m : ℝ)) ≤
              ((m : ℝ) * Real.log (N / (m : ℝ))) / (S.card : ℝ) := by
            rw [le_div_iff₀ hSpos, mul_comm]
            exact mul_le_mul_of_nonneg_right hS_le hlog_nonneg
          have h2 : 4 * ((m : ℝ) * Real.log (N / (m : ℝ))) / (4 * (S.card : ℝ)) =
              ((m : ℝ) * Real.log (N / (m : ℝ))) / (S.card : ℝ) := by
            field_simp [hSpos.ne']
          rw [h2, neg_le_neg_iff]
          exact h1
        calc Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ)))
            ≤ Real.exp (-Real.log (N / (m : ℝ))) := Real.exp_le_exp.mpr hexp_arg
          _ = (m : ℝ) / N := by
              rw [Real.exp_neg, Real.exp_log (div_pos hN_pos hm_rpos), inv_div]
      calc (∑ S ∈ C_Y, Real.exp (-(Δ S) ^ 2 / (4 * (S.card : ℝ))))
          ≤ ∑ _S ∈ C_Y, ((m : ℝ) / N) := Finset.sum_le_sum hterm
        _ = (C_Y.card : ℝ) * ((m : ℝ) / N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((T + 1 : ℕ) : ℝ) * ((m : ℝ) / N) :=
            mul_le_mul_of_nonneg_right hCY_card (div_nonneg hm_rpos.le hN_pos.le)
        _ = (Y.card : ℝ) / 50 := by
            dsimp only [N, m]; field_simp [hTp1_pos.ne']
    have hCX : ∀ S ∈ C_Y, S ⊆ Y := fun S hS ↦ by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
      exact Finset.inter_subset_right
    obtain ⟨χ, hχ, hsupp, hmass, hdisc⟩ :=
      exists_partial_coloring_on_finset_of_sum_exp_le Y C_Y hCX Δ hΔ_ge hsum_exp
    refine ⟨χ, hχ, hsupp, by linarith, fun A hA ↦ ?_⟩
    have hsum_eq : ∑ x ∈ A, χ x = ∑ x ∈ A ∩ Y, χ x := by
      refine (Finset.sum_subset Finset.inter_subset_left fun x hxA hxAY ↦ ?_).symm
      exact hsupp x fun hxY ↦ hxAY (Finset.mem_inter.mpr ⟨hxA, hxY⟩)
    rw [hsum_eq]
    by_cases hAY : (A ∩ Y).Nonempty
    · have hmem : A ∩ Y ∈ C_Y :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (· ∩ Y) hA, hAY⟩
      exact hdisc (A ∩ Y) hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hAY
      rw [hAY, Finset.sum_empty, abs_zero]
      exact hδ_nonneg m
  obtain ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc⟩ :=
    exists_isSignVectorOn_of_partial_coloring (by norm_num : (0 : ℝ) < 1 / 10) hstep
  have hm_decay : ∀ j : ℕ, ∀ hj : j < k,
      (m ⟨j, hj⟩ : ℝ) ≤ (9 / 10 : ℝ) ^ j * (T : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [hm0 hj, pow_zero, one_mul]
      exact_mod_cast hX
    | succ j ih =>
      intro hj
      have hj' := Nat.lt_of_succ_lt hj
      have h1 : (m ⟨j + 1, hj⟩ : ℝ) ≤ (9 / 10 : ℝ) * (m ⟨j, hj'⟩ : ℝ) := by
        have h0 := hm_geom j hj
        linarith
      calc (m ⟨j + 1, hj⟩ : ℝ)
          ≤ (9 / 10 : ℝ) * (m ⟨j, hj'⟩ : ℝ) := h1
        _ ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ j * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih hj') (by norm_num)
        _ = (9 / 10 : ℝ) ^ (j + 1) * (T : ℝ) := by rw [pow_succ']; ring
  have hδ_bound : ∀ j : ℕ, ∀ hj : j < k,
      δ (m ⟨j, hj⟩) ≤ 2 * √(T : ℝ) *
        (3 * (19 / 20 : ℝ) ^ j + (j : ℝ) * (19 / 20 : ℝ) ^ j) := by
    intro j hj
    have hmj_pos : (0 : ℝ) < (m ⟨j, hj⟩ : ℝ) := Nat.cast_pos.mpr (hm_bounds ⟨j, hj⟩).1
    have hmj_ne : m ⟨j, hj⟩ ≠ 0 := Nat.ne_of_gt (hm_bounds ⟨j, hj⟩).1
    let u : ℝ := (9 / 10 : ℝ) ^ j * (T : ℝ)
    have hu_pos : 0 < u := mul_pos (pow_pos (by norm_num) j) hT_pos
    have hu_le_T : u ≤ (T : ℝ) := by
      have hpow : (9 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc u = (9 / 10 : ℝ) ^ j * (T : ℝ) := rfl
        _ ≤ 1 * (T : ℝ) := mul_le_mul_of_nonneg_right hpow hT_pos.le
        _ = (T : ℝ) := one_mul _
    have hexp_u : Real.exp 1 ≤ N / u := by
      have h1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / u :=
        (one_le_div hu_pos).mpr (by push_cast; linarith)
      have hexp3 : Real.exp 1 < 50 := Real.exp_one_lt_three.trans (by norm_num)
      have h50 : (50 : ℝ) ≤ N / u := by
        dsimp only [N]
        calc (50 : ℝ) = 50 * 1 := by ring
          _ ≤ 50 * (((T + 1 : ℕ) : ℝ) / u) := by nlinarith
          _ = 50 * ((T + 1 : ℕ) : ℝ) / u := by ring
      exact hexp3.le.trans h50
    have hmul_log := mul_log_div_le_mul_log_div hN_pos hmj_pos (hm_decay j hj) hexp_u
    have hNu_le : N / u ≤ 100 * (10 / 9 : ℝ) ^ j := by
      have hT1_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hT_div : ((T + 1 : ℕ) : ℝ) / (T : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hT_pos]; push_cast; linarith
      have hinv_pow : ((9 / 10 : ℝ) ^ j)⁻¹ = (10 / 9 : ℝ) ^ j := by
        rw [← inv_pow]; norm_num
      calc N / u = (50 * (((T + 1 : ℕ) : ℝ) / (T : ℝ))) * ((9 / 10 : ℝ) ^ j)⁻¹ := by
            dsimp only [N, u]; field_simp [hT_pos.ne']
        _ = 50 * (((T + 1 : ℕ) : ℝ) / (T : ℝ)) * (10 / 9 : ℝ) ^ j := by rw [hinv_pow]
        _ ≤ 50 * 2 * (10 / 9 : ℝ) ^ j := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 100 * (10 / 9 : ℝ) ^ j := by ring
    have hlog_Nu : Real.log (N / u) ≤ 7 + (j : ℝ) := by
      have h1 : Real.log (N / u) ≤ Real.log (100 * (10 / 9 : ℝ) ^ j) :=
        Real.log_le_log (div_pos hN_pos hu_pos) hNu_le
      have h2 : Real.log (100 * (10 / 9 : ℝ) ^ j) =
          Real.log 100 + (j : ℝ) * Real.log (10 / 9 : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero j (by norm_num)), Real.log_pow]
      have h3 : (j : ℝ) * Real.log (10 / 9 : ℝ) ≤ (j : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left log_ten_ninths_le_one (Nat.cast_nonneg j)
      linarith [log_hundred_le_seven]
    have hsqrt_log : √(7 + (j : ℝ)) ≤ 3 + (j : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      linarith [sq_nonneg (j : ℝ)]
    have hpow_sqrt : (√(9 / 10 : ℝ)) ^ j ≤ (19 / 20 : ℝ) ^ j :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_nine_tenths_le j
    have hsqrt_pow : √((9 / 10 : ℝ) ^ j) = (√(9 / 10 : ℝ)) ^ j :=
      sqrt_pow_of_nonneg (by norm_num) j
    calc δ (m ⟨j, hj⟩)
        = 2 * √((m ⟨j, hj⟩ : ℝ) * Real.log (N / (m ⟨j, hj⟩ : ℝ))) := by
            simp [δ, hmj_ne]
      _ ≤ 2 * √(u * Real.log (N / u)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul_log) (by norm_num)
      _ ≤ 2 * √(u * (7 + (j : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_Nu hu_pos.le)) (by norm_num)
      _ = 2 * √(T : ℝ) * √((9 / 10 : ℝ) ^ j) * √(7 + (j : ℝ)) := by
            have heq : u * (7 + (j : ℝ)) = (T : ℝ) * (9 / 10 : ℝ) ^ j * (7 + (j : ℝ)) := by
              dsimp only [u]; ring
            rw [heq, Real.sqrt_mul (mul_nonneg hT_pos.le (by positivity)),
              Real.sqrt_mul hT_pos.le]; ring
      _ ≤ 2 * √(T : ℝ) * (19 / 20 : ℝ) ^ j * (3 + (j : ℝ)) := by
            rw [hsqrt_pow]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_sqrt (by positivity))
              hsqrt_log (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * √(T : ℝ) * (3 * (19 / 20 : ℝ) ^ j + (j : ℝ) * (19 / 20 : ℝ) ^ j) := by ring
  have hsum_δ : ∑ j : Fin k, δ (m j) ≤ spencerSetConst * √(T : ℝ) := by
    let f : ℕ → ℝ := fun j ↦
      if hj : j < k then δ (m ⟨j, hj⟩) else 0
    have hsum_eq : ∑ j : Fin k, δ (m j) = ∑ j ∈ Finset.range k, f j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [f, j.isLt]
    rw [hsum_eq]
    have hsum_le : ∑ j ∈ Finset.range k, f j ≤
        ∑ j ∈ Finset.range k,
          2 * √(T : ℝ) * (3 * (19 / 20 : ℝ) ^ j + (j : ℝ) * (19 / 20 : ℝ) ^ j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      simpa [f, hjk] using hδ_bound j hjk
    have hg1 : ∑ j ∈ Finset.range k, (19 / 20 : ℝ) ^ j ≤ 20 := by
      simpa [show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num] using
        sum_range_geom_le (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num) k
    have hg2 : ∑ j ∈ Finset.range k, (j : ℝ) * (19 / 20 : ℝ) ^ j ≤ 380 := by
      simpa [show (19 / 20 : ℝ) / (1 - 19 / 20 : ℝ) ^ 2 = 380 by norm_num] using
        sum_range_mul_geom_le (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num) k
    calc ∑ j ∈ Finset.range k, f j
        ≤ 2 * √(T : ℝ) * (3 * ∑ j ∈ Finset.range k, (19 / 20 : ℝ) ^ j +
            ∑ j ∈ Finset.range k, (j : ℝ) * (19 / 20 : ℝ) ^ j) := by
          refine hsum_le.trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * √(T : ℝ) * (3 * 20 + 380) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ spencerSetConst * √(T : ℝ) := by
          rw [spencerSetConst_def]
          have hsqrt : 0 ≤ √(T : ℝ) := Real.sqrt_nonneg _
          nlinarith
  exact ⟨χ, hχ, fun S hS ↦ (hdisc S hS).trans hsum_δ⟩

/-- Subset discrepancy form of `Discrepancy.exists_isSignVectorOn_discrepancy_le_sqrt`. -/
theorem hasSubsetDiscrepancyAtMost_sqrt_of_card_le {α : Type*} (X : Finset α)
    (𝒜 : Finset (Finset α)) {T : ℕ} (hT : 1 ≤ T) (hX : X.card ≤ T) (h𝒜 : 𝒜.card ≤ T + 1) :
    HasSubsetDiscrepancyAtMost (X : Set α) (𝒜 : Set (Finset α))
      (spencerSetConst * √(T : ℝ)) :=
  hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn.mpr
    (exists_isSignVectorOn_discrepancy_le_sqrt X 𝒜 hT hX h𝒜)

/-- Global set-system discrepancy existence form of Spencer's theorem over a finite ground type
`[Fintype α]` with $|\alpha| \le T$ and $|\mathcal{A}| \le T + 1$. -/
theorem hasSetDiscrepancyAtMost_sqrt_of_card_le {α : Type*} [Fintype α]
    (𝒜 : Finset (Finset α)) {T : ℕ} (hT : 1 ≤ T) (hα : Fintype.card α ≤ T)
    (h𝒜 : 𝒜.card ≤ T + 1) :
    HasSetDiscrepancyAtMost (𝒜 : Set (Finset α)) (spencerSetConst * √(T : ℝ)) := by
  have hX : (Finset.univ : Finset α).card ≤ T := by simpa using hα
  have hsub := hasSubsetDiscrepancyAtMost_sqrt_of_card_le Finset.univ 𝒜 hT hX h𝒜
  simpa [Finset.coe_univ, hasSubsetDiscrepancyAtMost_univ_iff] using hsub

/-- **Spencer's six-standard-deviations set-system theorem**: for any finite ground type
`[Fintype α]`, any $T \ge 1$ with $|\alpha| \le T$, and any finite family
$\mathcal{A} : \mathrm{Finset}\,(\mathrm{Finset}\,\alpha)$ with $|\mathcal{A}| \le T$,
$\mathrm{disc}(\mathcal{A}) \le C_{\mathrm{set}}\sqrt{T}$. -/
theorem setDiscrepancy_le_sqrt_of_card_le {α : Type*} [Fintype α] (𝒜 : Finset (Finset α))
    {T : ℕ} (hT : 1 ≤ T) (hα : Fintype.card α ≤ T) (h𝒜 : 𝒜.card ≤ T) :
    setDiscrepancy (𝒜 : Set (Finset α)) ≤ spencerSetConst * √(T : ℝ) :=
  setDiscrepancy_le_of_hasSetDiscrepancyAtMost
    (mul_nonneg spencerSetConst_nonneg (Real.sqrt_nonneg _))
    (hasSetDiscrepancyAtMost_sqrt_of_card_le 𝒜 hT hα (h𝒜.trans (Nat.le_succ T)))

end SetSystemSpencer

/-! ### Section 3: Signed-Vector Spencer Theorem via Beck–Fiala Reduction and Dyadic Rounding -/

section VectorSpencer

private lemma exists_balanced_hypercube_point {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) :
    ∃ u : κ → ℝ, u ∈ Set.Icc (0 : κ → ℝ) 1 ∧
      (floatingCoords u).card ≤ Fintype.card ι ∧
      ∀ i : ι, ∑ j : κ, v i j * (2 * u j - 1) = 0 := by
  classical
  have hind : ∀ n : ℕ, ∀ u : κ → ℝ, u ∈ Set.Icc (0 : κ → ℝ) 1 →
      (floatingCoords u).card ≤ n → (∀ i : ι, ∑ j : κ, v i j * (2 * u j - 1) = 0) →
      ∃ u' : κ → ℝ, u' ∈ Set.Icc (0 : κ → ℝ) 1 ∧
        (floatingCoords u').card ≤ Fintype.card ι ∧
        ∀ i : ι, ∑ j : κ, v i j * (2 * u' j - 1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro u hu hn hzero
      exact ⟨u, hu, by omega, hzero⟩
    | succ n ih =>
      intro u hu hn hzero
      by_cases hle : (floatingCoords u).card ≤ Fintype.card ι
      · exact ⟨u, hu, hle, hzero⟩
      · have hlt : Fintype.card ι < (floatingCoords u).card := Nat.lt_of_not_ge hle
        let F := floatingCoords u
        let L : (F → ℝ) →ₗ[ℝ] (ι → ℝ) :=
          { toFun := fun d i ↦ ∑ j : F, v i j.val * d j
            map_add' := fun d₁ d₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c d ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }
        have hfr : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (F → ℝ) := by
          rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
            Fintype.card_coe]
          exact hlt
        obtain ⟨d, hd_ker, hd_ne⟩ :=
          (Submodule.ne_bot_iff (LinearMap.ker L)).mp (LinearMap.ker_ne_bot_of_finrank_lt hfr)
        rw [LinearMap.mem_ker] at hd_ker
        have hd_orth : ∀ i : ι, ∑ j : F, v i j.val * d j = 0 := fun i ↦ congr_fun hd_ker i
        let dExt : κ → ℝ := extendFromFinset F d
        have hexists : ∃ j ∈ F, dExt j ≠ 0 := by
          by_contra! hall
          apply hd_ne
          ext ⟨j, hj⟩
          simpa [dExt, extendFromFinset_of_mem d hj] using hall j hj
        let S : Finset κ := F.filter fun j ↦ dExt j ≠ 0
        have hS_ne : S.Nonempty := by
          obtain ⟨j, hjF, hdj⟩ := hexists
          exact ⟨j, Finset.mem_filter.mpr ⟨hjF, hdj⟩⟩
        let tStar : ℝ := S.inf' hS_ne fun j ↦ boundaryStep (u j) (dExt j)
        have htStar_pos : 0 < tStar := by
          rw [Finset.lt_inf'_iff]
          intro j hjS
          obtain ⟨hjF, hdj⟩ := Finset.mem_filter.mp hjS
          obtain ⟨hu0, hu1⟩ := mem_floatingCoords_iff.mp hjF
          exact boundaryStep_pos hu0 hu1 hdj
        let u1 : κ → ℝ := u + fun j ↦ tStar * dExt j
        have hu1_cube : u1 ∈ Set.Icc (0 : κ → ℝ) 1 := by
          have hpt : ∀ j : κ, u1 j ∈ Set.Icc (0 : ℝ) 1 := by
            intro j
            by_cases hjS : j ∈ S
            · have ht_le := Finset.inf'_le (fun k ↦ boundaryStep (u k) (dExt k)) hjS
              exact mem_Icc_of_le_boundaryStep ⟨hu.1 j, hu.2 j⟩ htStar_pos.le ht_le
            · have hdj : dExt j = 0 := by
                by_cases hjF : j ∈ F
                · exact not_not.mp fun hne ↦ hjS (Finset.mem_filter.mpr ⟨hjF, hne⟩)
                · exact extendFromFinset_of_notMem d hjF
              simpa [u1, hdj] using ⟨hu.1 j, hu.2 j⟩
          exact ⟨fun j ↦ (hpt j).1, fun j ↦ (hpt j).2⟩
        have hu1_sub : floatingCoords u1 ⊆ F := by
          intro j hj1
          by_contra hjF
          have heq : u1 j = u j := by simp [u1, dExt, extendFromFinset_of_notMem d hjF]
          rw [mem_floatingCoords_iff, heq] at hj1
          exact hjF (mem_floatingCoords_iff.mpr hj1)
        obtain ⟨jStar, hjStarS, hjStar_eq⟩ :=
          Finset.exists_mem_eq_inf' hS_ne fun j ↦ boundaryStep (u j) (dExt j)
        have hjStarF : jStar ∈ F := (Finset.mem_filter.mp hjStarS).1
        have hjStar_ne : dExt jStar ≠ 0 := (Finset.mem_filter.mp hjStarS).2
        have hjStar_notMem : jStar ∉ floatingCoords u1 := by
          rw [mem_floatingCoords_iff]
          have hbd := eq_zero_or_eq_one_of_eq_boundaryStep (u jStar) hjStar_ne
          have hu1j :
              u1 jStar = u jStar + boundaryStep (u jStar) (dExt jStar) * dExt jStar := by
            dsimp [u1, tStar]; rw [hjStar_eq]
          rcases hbd with h0 | h1 <;> rw [hu1j]
          · rw [h0]; simp
          · rw [h1]; simp
        have hu1_ssub : floatingCoords u1 ⊂ F :=
          Finset.ssubset_iff_of_subset hu1_sub |>.mpr ⟨jStar, hjStarF, hjStar_notMem⟩
        have hu1_card : (floatingCoords u1).card ≤ n := by
          have hlt' : (floatingCoords u1).card < F.card := Finset.card_lt_card hu1_ssub
          dsimp only [F] at hlt'
          omega
        have hu1_zero : ∀ i : ι, ∑ j : κ, v i j * (2 * u1 j - 1) = 0 := by
          intro i
          have hsplit : ∑ j : κ, v i j * (2 * u1 j - 1) =
              (∑ j : κ, v i j * (2 * u j - 1)) +
                2 * tStar * ∑ j : κ, v i j * dExt j := by
            have hpt : ∀ j : κ, v i j * (2 * u1 j - 1) =
                v i j * (2 * u j - 1) + 2 * tStar * (v i j * dExt j) := fun j ↦ by
              dsimp only [u1, Pi.add_apply]; ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsplit, hzero i, sum_mul_extendFromFinset F (v i) d, hd_orth i, mul_zero, add_zero]
        exact ih u1 hu1_cube hu1_card hu1_zero
  exact hind (floatingCoords (fun _ : κ ↦ (1 / 2 : ℝ))).card (fun _ ↦ 1 / 2)
    (half_mem_Icc κ) le_rfl (fun i ↦ by simp)

private lemma exists_dyadic_round_finset {ι κ : Type*} [Fintype ι]
    {T : ℕ} (hT : 1 ≤ T) (hcardι : Fintype.card ι ≤ T) (v : ι → κ → ℝ)
    (hv : ∀ i j, v i j = 1 ∨ v i j = -1) (F : Finset κ) (hcardF : F.card ≤ T) :
    ∀ b : ℕ, ∀ a : κ → ℕ, (∀ j ∈ F, a j ≤ 2 ^ b) →
      ∃ a₀ : κ → ℕ, (∀ j ∈ F, a₀ j ≤ 1) ∧
        ∀ i : ι, |∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a j : ℝ) / (2 : ℝ) ^ b)| ≤
          (3 * spencerSetConst * √(T : ℝ)) * (1 - (1 / 2 : ℝ) ^ b) := by
  classical
  intro b
  induction b with
  | zero =>
    intro a ha
    refine ⟨a, fun j hj ↦ by simpa using ha j hj, fun i ↦ by simp⟩
  | succ b ih =>
    intro a ha
    let B : Finset κ := F.filter fun j ↦ a j % 2 = 1
    have hBF : B ⊆ F := Finset.filter_subset _ _
    have hBT : B.card ≤ T := (Finset.card_le_card hBF).trans hcardF
    let 𝒜_step : Finset (Finset κ) :=
      insert B (Finset.univ.image fun i : ι ↦ B.filter fun j ↦ v i j = 1)
    have h𝒜_card : 𝒜_step.card ≤ T + 1 := by
      calc 𝒜_step.card
          ≤ (Finset.univ.image fun i : ι ↦ B.filter fun j ↦ v i j = 1).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset ι).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = Fintype.card ι + 1 := by rw [Finset.card_univ]
        _ ≤ T + 1 := Nat.add_le_add_right hcardι 1
    obtain ⟨χ, hχ, hdisc⟩ :=
      exists_isSignVectorOn_discrepancy_le_sqrt B 𝒜_step hT hBT h𝒜_card
    have hstep_disc : ∀ i : ι, |∑ j ∈ F, v i j * χ j| ≤ 3 * spencerSetConst * √(T : ℝ) := by
      intro i
      let S_i : Finset κ := B.filter fun j ↦ v i j = 1
      have hFB : ∑ j ∈ F, v i j * χ j = ∑ j ∈ B, v i j * χ j := by
        refine (Finset.sum_subset hBF fun j hjF hjB ↦ ?_).symm
        have hjnot : j ∉ (B : Set κ) := fun h ↦ hjB (Finset.mem_coe.mp h)
        rw [hχ.2 j hjnot, mul_zero]
      have hB_eq : ∑ j ∈ B, v i j * χ j = 2 * ∑ j ∈ S_i, χ j - ∑ j ∈ B, χ j := by
        have hpt : ∀ j ∈ B, v i j * χ j = 2 * (if j ∈ S_i then χ j else 0) - χ j := by
          intro j hjB
          rcases hv i j with h1 | hm1
          · have hjS : j ∈ S_i := Finset.mem_filter.mpr ⟨hjB, h1⟩
            simp [hjS, h1]; ring
          · have hjS : j ∉ S_i := by
              intro h; have := (Finset.mem_filter.mp h).2; linarith
            simp [hjS, hm1]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      have hB_mem : B ∈ 𝒜_step := Finset.mem_insert_self _ _
      have hSi_mem : S_i ∈ 𝒜_step :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hB_bd := hdisc B hB_mem
      have hSi_bd := hdisc S_i hSi_mem
      rw [hFB, hB_eq]
      calc |2 * ∑ j ∈ S_i, χ j - ∑ j ∈ B, χ j|
          ≤ |2 * ∑ j ∈ S_i, χ j| + |-(∑ j ∈ B, χ j)| := abs_add_le _ _
        _ = 2 * |∑ j ∈ S_i, χ j| + |∑ j ∈ B, χ j| := by
            rw [abs_mul, abs_neg]; norm_num
        _ ≤ 3 * spencerSetConst * √(T : ℝ) := by linarith
    let a' : κ → ℕ := fun j ↦
      if j ∈ B then (if χ j = 1 then (a j + 1) / 2 else (a j - 1) / 2) else a j / 2
    have ha' : ∀ j ∈ F, a' j ≤ 2 ^ b := by
      intro j hjF
      have hj_le : a j ≤ 2 * 2 ^ b := by simpa [pow_succ'] using ha j hjF
      by_cases hjB : j ∈ B
      · have hmod : a j % 2 = 1 := (Finset.mem_filter.mp hjB).2
        have hj_lt : a j < 2 * 2 ^ b := by omega
        dsimp only [a']
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjB h]
        split_ifs <;> omega
      · dsimp only [a']
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjB]
        omega
    have ha'_diff : ∀ j ∈ F,
        (a' j : ℝ) / (2 : ℝ) ^ b - (a j : ℝ) / (2 : ℝ) ^ (b + 1) =
          χ j / (2 : ℝ) ^ (b + 1) := by
      intro j hjF
      have h2pow : (2 : ℝ) ^ (b + 1) = 2 * (2 : ℝ) ^ b := pow_succ' 2 b
      have h2ne : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
      by_cases hjB : j ∈ B
      · have hmod : a j % 2 = 1 := (Finset.mem_filter.mp hjB).2
        have hsign := hχ.1 j (Finset.mem_coe.mpr hjB)
        rcases hsign with h1 | hm1
        · have ha'j : a' j = (a j + 1) / 2 := by simp [a', hjB, h1]
          have htwo : 2 * a' j = a j + 1 := by omega
          have hreal : (a' j : ℝ) = ((a j : ℝ) + 1) / 2 := by
            have hcast : (2 : ℝ) * (a' j : ℝ) = (a j : ℝ) + 1 := by exact_mod_cast htwo
            linarith
          rw [h1, hreal, h2pow]
          field_simp [h2ne]; ring
        · have hne1 : χ j ≠ 1 := by linarith
          have ha'j : a' j = (a j - 1) / 2 := by simp [a', hjB, hne1]
          have htwo : 2 * a' j + 1 = a j := by omega
          have hreal : (a' j : ℝ) = ((a j : ℝ) - 1) / 2 := by
            have hcast : (2 : ℝ) * (a' j : ℝ) + 1 = (a j : ℝ) := by exact_mod_cast htwo
            linarith
          rw [hm1, hreal, h2pow]
          field_simp [h2ne]; ring
      · have hjnot : j ∉ (B : Set κ) := fun h ↦ hjB (Finset.mem_coe.mp h)
        have hχ0 : χ j = 0 := hχ.2 j hjnot
        have hmod : a j % 2 = 0 := by
          have : ¬ (a j % 2 = 1) := fun h ↦ hjB (Finset.mem_filter.mpr ⟨hjF, h⟩)
          omega
        have ha'j : a' j = a j / 2 := by simp [a', hjB]
        have htwo : 2 * a' j = a j := by omega
        have hreal : (a' j : ℝ) = (a j : ℝ) / 2 := by
          have hcast : (2 : ℝ) * (a' j : ℝ) = (a j : ℝ) := by exact_mod_cast htwo
          linarith
        rw [hχ0, hreal, h2pow]
        field_simp [h2ne]; ring
    obtain ⟨a₀, ha₀_le, ha₀_bd⟩ := ih a' ha'
    refine ⟨a₀, ha₀_le, fun i ↦ ?_⟩
    have hsum_split :
        ∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a j : ℝ) / (2 : ℝ) ^ (b + 1)) =
          (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b)) +
            (∑ j ∈ F, v i j * χ j) / (2 : ℝ) ^ (b + 1) := by
      have hpt : ∀ j ∈ F, v i j * ((a₀ j : ℝ) - (a j : ℝ) / (2 : ℝ) ^ (b + 1)) =
          v i j * ((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b) +
            (v i j * χ j) / (2 : ℝ) ^ (b + 1) := fun j hjF ↦ by
        have hd := ha'_diff j hjF
        calc v i j * ((a₀ j : ℝ) - (a j : ℝ) / (2 : ℝ) ^ (b + 1))
            = v i j * (((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b) +
                ((a' j : ℝ) / (2 : ℝ) ^ b - (a j : ℝ) / (2 : ℝ) ^ (b + 1))) := by ring
          _ = v i j * (((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b) +
                χ j / (2 : ℝ) ^ (b + 1)) := by rw [hd]
          _ = v i j * ((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b) +
                (v i j * χ j) / (2 : ℝ) ^ (b + 1) := by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum_split]
    have hstep1 := ha₀_bd i
    have hstep2 := hstep_disc i
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b + 1) := by positivity
    have hdiv_le : |(∑ j ∈ F, v i j * χ j) / (2 : ℝ) ^ (b + 1)| ≤
        (3 * spencerSetConst * √(T : ℝ)) * (1 / 2 : ℝ) ^ (b + 1) := by
      rw [abs_div, abs_of_pos h2pos, one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hstep2 h2pos.le
    calc |∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b) +
            (∑ j ∈ F, v i j * χ j) / (2 : ℝ) ^ (b + 1)|
        ≤ |∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a' j : ℝ) / (2 : ℝ) ^ b)| +
            |(∑ j ∈ F, v i j * χ j) / (2 : ℝ) ^ (b + 1)| := abs_add_le _ _
      _ ≤ (3 * spencerSetConst * √(T : ℝ)) * (1 - (1 / 2 : ℝ) ^ b) +
            (3 * spencerSetConst * √(T : ℝ)) * (1 / 2 : ℝ) ^ (b + 1) :=
          add_le_add hstep1 hdiv_le
      _ = (3 * spencerSetConst * √(T : ℝ)) * (1 - (1 / 2 : ℝ) ^ (b + 1)) := by
          rw [pow_succ' (1 / 2 : ℝ) b]; ring

/-- **Signed-vector Spencer theorem over finite index types**: for any finite index types
`[Fintype ι]` and `[Fintype κ]`, any $T \in \mathbb{N}$ with $|\iota| \le T$, and any family of
$\pm 1$ vectors $v : \iota \to \kappa \to \mathbb{R}$, there exists a sign vector
$\varepsilon : \kappa \to \mathbb{R}$ (`Discrepancy.IsSignVector`) such that
$\bigl|\sum_{j \in \kappa} v_{i,j} \varepsilon_j\bigr| \le C_{\mathrm{vec}}\sqrt{T}$ for every
$i \in \iota$. -/
theorem exists_isSignVector_sum_mul_le_sqrt_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (v : ι → κ → ℝ) (hv : ∀ i j, v i j = 1 ∨ v i j = -1)
    (hι : Fintype.card ι ≤ T) :
    ∃ ε : κ → ℝ, IsSignVector ε ∧
      ∀ i : ι, |∑ j : κ, v i j * ε j| ≤ spencerVecConst * √(T : ℝ) := by
  classical
  cases T with
  | zero =>
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hι)
    exact ⟨fun _ ↦ 1, isSignVector_const_one κ, fun i ↦ IsEmpty.elim hempty i⟩
  | succ T' =>
    let T := T' + 1
    have hT1 : 1 ≤ T := Nat.succ_pos T'
    obtain ⟨u, hu_cube, hF_le, hu_zero⟩ := exists_balanced_hypercube_point v
    let F := floatingCoords u
    have hFT : F.card ≤ T := hF_le.trans hι
    let a_T : κ → ℕ := fun j ↦ Nat.floor ((2 : ℝ) ^ T * u j)
    have ha_T_le : ∀ j ∈ F, a_T j ≤ 2 ^ T := by
      intro j hj
      obtain ⟨_, hu1⟩ := mem_floatingCoords_iff.mp hj
      have hle : (2 : ℝ) ^ T * u j ≤ ((2 ^ T : ℕ) : ℝ) := by
        push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ T by positivity]
      exact Nat.floor_le_of_le hle
    have ha_T_err : ∀ j ∈ F, |(a_T j : ℝ) / (2 : ℝ) ^ T - u j| ≤ 1 / (2 : ℝ) ^ T := by
      intro j hj
      obtain ⟨hu0, _⟩ := mem_floatingCoords_iff.mp hj
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have hlo : (a_T j : ℝ) ≤ (2 : ℝ) ^ T * u j :=
        Nat.floor_le (mul_nonneg h2pos.le hu0.le)
      have hhi : (2 : ℝ) ^ T * u j < (a_T j : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlo_div : (a_T j : ℝ) / (2 : ℝ) ^ T ≤ u j := by
        rw [div_le_iff₀ h2pos, mul_comm]; exact hlo
      have hhi_div : u j < (a_T j : ℝ) / (2 : ℝ) ^ T + 1 / (2 : ℝ) ^ T := by
        rw [← add_div, lt_div_iff₀ h2pos, mul_comm]; exact hhi
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨a₀, ha₀_le, ha₀_bd⟩ := exists_dyadic_round_finset hT1 hι v hv F hFT T a_T ha_T_le
    let ε : κ → ℝ := fun j ↦ if j ∈ F then 2 * (a₀ j : ℝ) - 1 else 2 * u j - 1
    have hε : IsSignVector ε := by
      intro j
      by_cases hjF : j ∈ F
      · have hj_le := ha₀_le j hjF
        have h01 : a₀ j = 0 ∨ a₀ j = 1 := by omega
        rcases h01 with h0 | h1
        · right; simp [ε, hjF, h0]
        · left; simp [ε, hjF, h1]; norm_num
      · have hu01 := eq_zero_or_eq_one_of_notMem_floatingCoords hu_cube hjF
        rcases hu01 with h0 | h1
        · right; simp [ε, hjF, h0]
        · left; simp [ε, hjF, h1]; norm_num
    refine ⟨ε, hε, fun i ↦ ?_⟩
    have hdiff_sum : ∑ j : κ, v i j * ε j =
        2 * (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T)) +
          2 * (∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)) := by
      have hsub0 : ∑ j : κ, v i j * ε j = ∑ j : κ, v i j * (ε j - (2 * u j - 1)) := by
        have hpt : ∀ j : κ, v i j * (ε j - (2 * u j - 1)) =
            v i j * ε j - v i j * (2 * u j - 1) := fun j ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, hu_zero i, sub_zero]
      rw [hsub0]
      have hsub_F : ∑ j : κ, v i j * (ε j - (2 * u j - 1)) =
          ∑ j ∈ F, v i j * (2 * ((a₀ j : ℝ) - u j)) := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        · refine Finset.sum_congr rfl fun j hjF ↦ ?_
          dsimp only [ε]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjF h]
          ring
        · intro j _ hjF
          dsimp only [ε]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjF, sub_self, mul_zero]
      rw [hsub_F]
      have hsplit_F : ∑ j ∈ F, v i j * (2 * ((a₀ j : ℝ) - u j)) =
          2 * (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T)) +
            2 * (∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)) := by
        have hpt : ∀ j ∈ F, v i j * (2 * ((a₀ j : ℝ) - u j)) =
            2 * (v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T)) +
              2 * (v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)) := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact hsplit_F
    rw [hdiff_sum]
    have hbd1 : |2 * (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T))| ≤
        6 * spencerSetConst * √(T : ℝ) := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ T := by positivity
      have h1_le : 1 - (1 / 2 : ℝ) ^ T ≤ 1 := by linarith
      have h3pos : 0 ≤ 3 * spencerSetConst * √(T : ℝ) := by
        have := spencerSetConst_nonneg; positivity
      have hmain : |∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T)| ≤
          3 * spencerSetConst * √(T : ℝ) :=
        (ha₀_bd i).trans (by
          calc (3 * spencerSetConst * √(T : ℝ)) * (1 - (1 / 2 : ℝ) ^ T)
              ≤ (3 * spencerSetConst * √(T : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left h1_le h3pos
            _ = 3 * spencerSetConst * √(T : ℝ) := mul_one _)
      linarith
    have hbd2 : |2 * (∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j))| ≤ 2 * √(T : ℝ) := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have hsum_err : |∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)| ≤
          (F.card : ℝ) * (1 / (2 : ℝ) ^ T) := by
        calc |∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)|
            ≤ ∑ j ∈ F, |v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ F, |(a_T j : ℝ) / (2 : ℝ) ^ T - u j| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul]
              rcases hv i j with h1 | hm1 <;> simp [*]
          _ ≤ ∑ _j ∈ F, (1 / (2 : ℝ) ^ T) := Finset.sum_le_sum ha_T_err
          _ = (F.card : ℝ) * (1 / (2 : ℝ) ^ T) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hT_le_pow : (T : ℝ) ≤ (2 : ℝ) ^ T := by
        exact_mod_cast (Nat.lt_two_pow_self (n := T)).le
      have hFT_real : (F.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hFT
      have hdiv_le_one : (F.card : ℝ) * (1 / (2 : ℝ) ^ T) ≤ 1 := by
        calc (F.card : ℝ) * (1 / (2 : ℝ) ^ T)
            ≤ (T : ℝ) * (1 / (2 : ℝ) ^ T) := mul_le_mul_of_nonneg_right hFT_real (by positivity)
          _ ≤ (2 : ℝ) ^ T * (1 / (2 : ℝ) ^ T) :=
              mul_le_mul_of_nonneg_right hT_le_pow (by positivity)
          _ = 1 := mul_one_div_cancel h2pos.ne'
      have h1_le_sqrt : (1 : ℝ) ≤ √(T : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hT1)
      have hstep : |∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j)| ≤ √(T : ℝ) :=
        hsum_err.trans (hdiv_le_one.trans h1_le_sqrt)
      linarith
    calc |2 * (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T)) +
            2 * (∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j))|
        ≤ |2 * (∑ j ∈ F, v i j * ((a₀ j : ℝ) - (a_T j : ℝ) / (2 : ℝ) ^ T))| +
            |2 * (∑ j ∈ F, v i j * ((a_T j : ℝ) / (2 : ℝ) ^ T - u j))| := abs_add_le _ _
      _ ≤ 6 * spencerSetConst * √(T : ℝ) + 2 * √(T : ℝ) := add_le_add hbd1 hbd2
      _ = spencerVecConst * √(T : ℝ) := by rw [spencerVecConst_def]; ring

/-- **Signed-vector Spencer theorem**: for all $m, T \in \mathbb{N}$ and any family
$v : \mathrm{Fin}\,T \to \mathrm{Fin}\,m \to \mathbb{R}$ with entries in $\{-1, 1\}$, there exists
a sign vector $\varepsilon : \mathrm{Fin}\,m \to \mathbb{R}$ (`Discrepancy.IsSignVector`)
such that $\bigl|\sum_{j : \mathrm{Fin}\,m} v_{i,j} \varepsilon_j\bigr| \le
C_{\mathrm{vec}}\sqrt{T}$ for every $i : \mathrm{Fin}\,T$. -/
theorem exists_isSignVector_sum_mul_le_sqrt (m T : ℕ) (v : Fin T → Fin m → ℝ)
    (hv : ∀ i j, v i j = 1 ∨ v i j = -1) :
    ∃ ε : Fin m → ℝ, IsSignVector ε ∧
      ∀ i : Fin T, |∑ j : Fin m, v i j * ε j| ≤ spencerVecConst * √(T : ℝ) :=
  exists_isSignVector_sum_mul_le_sqrt_fintype v hv (by simp)

end VectorSpencer

/-! ### Section 4: Nontrivial Witnesses and Sharpness Checks -/

section Witnesses

/-- Non-vacuity and non-triviality witness on $\mathrm{Fin}\,4$: the family of all four
$3$-element subsets of $\mathrm{Fin}\,4$ admits a non-constant sign vector with discrepancy at
most $1$, while every sign vector on $\mathrm{Fin}\,4$ has discrepancy at least $1$ on this
family. -/
theorem exists_nontrivial_spencer_witness_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)), 𝒜.card = 4 ∧
      (∃ χ : Fin 4 → ℝ, IsSignVector χ ∧ (∃ i j : Fin 4, χ i ≠ χ j) ∧
        ∀ S ∈ 𝒜, |∑ x ∈ S, χ x| ≤ 1) ∧
      (∀ χ : Fin 4 → ℝ, IsSignVector χ → ∃ S ∈ 𝒜, 1 ≤ |∑ x ∈ S, χ x|) := by
  let S₀ : Finset (Fin 4) := {0, 1, 2}
  let S₁ : Finset (Fin 4) := {0, 1, 3}
  let S₂ : Finset (Fin 4) := {0, 2, 3}
  let S₃ : Finset (Fin 4) := {1, 2, 3}
  let 𝒜 : Finset (Finset (Fin 4)) := {S₀, S₁, S₂, S₃}
  have hcard : 𝒜.card = 4 := by decide
  refine ⟨𝒜, hcard, ?_, ?_⟩
  · let χ : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else -1
    have hχ : IsSignVector χ := fun i ↦ by fin_cases i <;> simp [χ]
    have hne : ∃ i j : Fin 4, χ i ≠ χ j := ⟨0, 2, by norm_num [χ]⟩
    refine ⟨χ, hχ, hne, fun S hS ↦ ?_⟩
    simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · norm_num [S₀, χ]
    · norm_num [S₁, χ]
    · norm_num [S₂, χ]
    · norm_num [S₃, χ]
  · intro χ hχ
    refine ⟨S₀, Finset.mem_insert_self _ _, ?_⟩
    rcases hχ 0 with h0 | h0 <;> rcases hχ 1 with h1 | h1 <;> rcases hχ 2 with h2 | h2 <;>
      norm_num [S₀, h0, h1, h2]

/-- Sharpness witness on $\mathrm{Fin}\,2$: the two orthogonal $\pm 1$ Hadamard rows
$(1, 1)$ and $(1, -1)$ cannot be given discrepancy strictly less than $2$ by any sign vector. -/
theorem not_exists_isSignVector_sum_mul_lt_two_fin_two :
    let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    ¬ ∃ ε : Fin 2 → ℝ, IsSignVector ε ∧ ∀ i : Fin 2, |∑ j : Fin 2, v i j * ε j| < 2 := by
  intro v ⟨ε, hε, hbound⟩
  have h0 := hbound 0
  have h1 := hbound 1
  simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, one_mul,
    and_self, neg_mul, v] at h0 h1
  rcases hε 0 with e0 | e0 <;> rcases hε 1 with e1 | e1 <;>
    rw [e0, e1] at h0 h1 <;> norm_num at h0 <;> norm_num at h1

/-- Non-vacuity and sharpness witness on $\mathrm{Fin}\,2$: the two orthogonal $\pm 1$ Hadamard
rows $(1, 1)$ and $(1, -1)$ admit no sign vector of discrepancy strictly less than $1$. -/
theorem not_exists_isSignVector_sum_mul_lt_one_fin_two :
    let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    ¬ ∃ ε : Fin 2 → ℝ, IsSignVector ε ∧ ∀ i : Fin 2, |∑ j : Fin 2, v i j * ε j| < 1 := by
  intro v ⟨ε, hε, hbound⟩
  exact not_exists_isSignVector_sum_mul_lt_two_fin_two
    ⟨ε, hε, fun i ↦ (hbound i).trans (by norm_num)⟩

/-- Attainment witness on $\mathrm{Fin}\,2$: the two orthogonal $\pm 1$ Hadamard rows
$(1, 1)$ and $(1, -1)$ achieve discrepancy at most $2$ under a sign vector. -/
theorem exists_isSignVector_sum_mul_le_two_fin_two :
    let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    ∃ ε : Fin 2 → ℝ, IsSignVector ε ∧ ∀ i : Fin 2, |∑ j : Fin 2, v i j * ε j| ≤ 2 := by
  intro v
  refine ⟨fun _ ↦ 1, isSignVector_const_one (Fin 2), fun i ↦ ?_⟩
  fin_cases i <;> norm_num [v, Fin.sum_univ_two]

end Witnesses

end Discrepancy
