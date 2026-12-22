module

public import PaperLib.NumberTheory.Analytic.HilbertInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Per-Index Weighted Montgomery–Vaughan Hilbert Inequality

Formalizes the pointwise minimum spacing `AnalyticNumberTheory.minSpacing` of a finite real
sequence, the symmetric lower-spacing predicate `AnalyticNumberTheory.IsMinSpacedBy`, the weighted
Preissmann $L^2$ partial-fractions identity, discrete Riesz sunrise and Hardy–Littlewood maximal
bounds, the weighted Montgomery–Vaughan Hilbert inequalities with constant $3\pi / 2$ (both for
general `IsMinSpacedBy` weights and directly in terms of `minSpacing`), and the resulting
short-interval $L^2$ mean-value bounds for finite exponential sums.

## Main declarations

- `AnalyticNumberTheory.minSpacing`, `AnalyticNumberTheory.IsMinSpacedBy`: pointwise minimum
  spacing and lower-spacing predicates, with `@[simp]` subsingleton guard, injectivity iff
  positivity on `[Nontrivial]`, comparison with `AnalyticNumberTheory.IsWellSpaced`, and positive
  and negative `[Nontrivial]` witnesses.
- `AnalyticNumberTheory.norm_sum_weighted_hilbert_complex_le`,
  `AnalyticNumberTheory.norm_sum_weighted_hilbert_complex_conj_le`,
  `AnalyticNumberTheory.norm_sum_weighted_hilbert_complex_self_le`,
  `AnalyticNumberTheory.abs_sum_weighted_hilbert_le`,
  `AnalyticNumberTheory.norm_sum_hilbert_complex_self_le_minSpacing`: weighted Montgomery–Vaughan
  Hilbert inequalities with constant $3\pi / 2$.
- `AnalyticNumberTheory.intervalIntegral_norm_expSum_sq_le`,
  `AnalyticNumberTheory.integral_norm_exp_neg_mul_I_sum_sq_le_minSpacing`: short-interval $L^2$
  mean-value corollaries on $[t_0, t_0 + D]$ and $[0, D]$.
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Minimum Spacing and Pointwise Lower-Spacing Predicates -/

/-- The pointwise minimum spacing $\min_{m \ne n} |f(m) - f(n)|$ of $f : \iota \to \mathbb{R}$
at $n \in \iota$, guarded to $0$ when $\iota \setminus \{n\}$ is empty. -/
noncomputable def minSpacing {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) : ℝ := by
  classical exact if h : (Finset.univ.erase n).Nonempty then
    (Finset.univ.erase n).inf' h fun m ↦ |f m - f n| else 0

/-- Definitional expansion of `AnalyticNumberTheory.minSpacing`. -/
theorem minSpacing_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (n : ι) :
    minSpacing f n = if h : (Finset.univ.erase n).Nonempty then
      (Finset.univ.erase n).inf' h fun m ↦ |f m - f n| else 0 := by
  classical simp only [minSpacing]; convert rfl

/-- When `ι` is a subsingleton, `AnalyticNumberTheory.minSpacing` evaluates to $0$. -/
@[simp, grind =]
theorem minSpacing_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (f : ι → ℝ) (n : ι) :
    minSpacing f n = 0 := by
  classical
  have hemp : ¬ (Finset.univ.erase n).Nonempty := fun ⟨m, hm⟩ ↦
    (Finset.ne_of_mem_erase hm) (Subsingleton.elim m n)
  simp [minSpacing_def, hemp]

/-- Nonnegativity of `AnalyticNumberTheory.minSpacing`. -/
theorem minSpacing_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) : 0 ≤ minSpacing f n := by
  classical
  rw [minSpacing_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- For any $m \ne n$, `AnalyticNumberTheory.minSpacing f n ≤ |f m - f n|`. -/
theorem minSpacing_le_abs_sub {ι : Type*} [Fintype ι] (f : ι → ℝ) {m n : ι} (hmn : m ≠ n) :
    minSpacing f n ≤ |f m - f n| := by
  classical
  have hmem : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩
  have hne : (Finset.univ.erase n).Nonempty := ⟨m, hmem⟩
  simp only [minSpacing_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun k ↦ |f k - f n|) hmem

/-- On a nontrivial finite index type, `AnalyticNumberTheory.minSpacing` is attained at some
index $m \ne n$. -/
theorem exists_ne_abs_sub_eq_minSpacing {ι : Type*} [Fintype ι] [Nontrivial ι] (f : ι → ℝ)
    (n : ι) : ∃ m ≠ n, |f m - f n| = minSpacing f n := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_ne n
  have hne : (Finset.univ.erase n).Nonempty :=
    ⟨m₀, Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ m₀⟩⟩
  simp only [minSpacing_def, hne, ↓reduceDIte]
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' hne fun k ↦ |f k - f n|
  exact ⟨m, Finset.ne_of_mem_erase hm, heq.symm⟩

/-- Positivity of `AnalyticNumberTheory.minSpacing` for injective $f$ on a nontrivial finite
index type. -/
theorem minSpacing_pos {ι : Type*} [Fintype ι] [Nontrivial ι] {f : ι → ℝ}
    (hf : Function.Injective f) (n : ι) : 0 < minSpacing f n := by
  obtain ⟨m, hmn, heq⟩ := exists_ne_abs_sub_eq_minSpacing f n
  rw [← heq]; exact abs_sub_pos.mpr (hf.ne hmn)

/-- On a nontrivial finite index type, `0 < minSpacing f n` holds for all `n` if and only if `f`
is injective. -/
theorem forall_minSpacing_pos_iff_injective {ι : Type*} [Fintype ι] [Nontrivial ι] {f : ι → ℝ} :
    (∀ n, 0 < minSpacing f n) ↔ Function.Injective f := by
  refine ⟨fun hpos m n hmn ↦ by_contra fun hne ↦ ?_, minSpacing_pos⟩
  have hle := minSpacing_le_abs_sub f hne
  rw [hmn, sub_self, abs_zero] at hle
  linarith [hpos n]

/-- Under uniform $\delta$-well-spacing on a nontrivial finite index type,
$\delta \le \mathrm{minSpacing}(f, n)$ for every $n$. -/
theorem IsWellSpaced.le_minSpacing {ι : Type*} [Fintype ι] [Nontrivial ι] {f : ι → ℝ} {δ : ℝ}
    (hf : IsWellSpaced f δ) (n : ι) : δ ≤ minSpacing f n := by
  obtain ⟨m, hmn, heq⟩ := exists_ne_abs_sub_eq_minSpacing f n
  exact heq ▸ hf.le_abs_sub hmn

/-- Negating $f$ preserves `AnalyticNumberTheory.minSpacing`. -/
@[simp, grind =]
theorem minSpacing_neg {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ι) :
    minSpacing (-f) n = minSpacing f n := by
  classical simp only [minSpacing_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Non-vacuity evaluation witness: on `Fin 2`, the standard inclusion has `minSpacing` equal
to $1$ everywhere. -/
theorem minSpacing_fin_two (n : Fin 2) : minSpacing (fun i : Fin 2 ↦ (i : ℝ)) n = 1 := by
  obtain ⟨m, hmn, heq⟩ := exists_ne_abs_sub_eq_minSpacing (fun i : Fin 2 ↦ (i : ℝ)) n
  rw [← heq]; fin_cases n <;> fin_cases m <;> simp at hmn ⊢

/-- A real sequence $f : \iota \to \mathbb{R}$ is minimum-spaced by $\delta : \iota \to \mathbb{R}$
if $\delta(n) > 0$ for every $n$ and $|f(m) - f(n)| \ge \max(\delta(m), \delta(n))$ for all
distinct $m \ne n$. -/
def IsMinSpacedBy {ι : Type*} (f δ : ι → ℝ) : Prop :=
  (∀ n, 0 < δ n) ∧ Pairwise fun m n ↦ max (δ m) (δ n) ≤ |f m - f n|

/-- Definitional equality for `AnalyticNumberTheory.IsMinSpacedBy`. -/
theorem isMinSpacedBy_def {ι : Type*} (f δ : ι → ℝ) :
    IsMinSpacedBy f δ = ((∀ n, 0 < δ n) ∧ Pairwise fun m n ↦ max (δ m) (δ n) ≤ |f m - f n|) := rfl

/-- Equivalent one-sided characterization of `AnalyticNumberTheory.IsMinSpacedBy`:
$\delta(n) > 0$ for all $n$ and $\delta(n) \le |f(m) - f(n)|$ for all $m \ne n$. -/
@[simp, grind =]
theorem isMinSpacedBy_iff {ι : Type*} {f δ : ι → ℝ} :
    IsMinSpacedBy f δ ↔ (∀ n, 0 < δ n) ∧ ∀ ⦃m n : ι⦄, m ≠ n → δ n ≤ |f m - f n| := by
  refine ⟨fun ⟨hpos, hpair⟩ ↦ ⟨hpos, fun m n hmn ↦ (le_max_right _ _).trans (hpair hmn)⟩,
    fun ⟨hpos, hle⟩ ↦ ⟨hpos, fun m n hmn ↦ max_le ?_ (hle hmn)⟩⟩
  rw [abs_sub_comm]; exact hle hmn.symm

/-- Positivity of $\delta(n)$ under `AnalyticNumberTheory.IsMinSpacedBy`. -/
theorem IsMinSpacedBy.pos {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ) (n : ι) : 0 < δ n :=
  h.1 n

/-- Symmetric separation $\max(\delta(m), \delta(n)) \le |f(m) - f(n)|$ for $m \ne n$. -/
theorem IsMinSpacedBy.max_le_abs_sub {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ)
    {m n : ι} (hmn : m ≠ n) : max (δ m) (δ n) ≤ |f m - f n| := h.2 hmn

/-- Right-index separation $\delta(n) \le |f(m) - f(n)|$ for $m \ne n$. -/
theorem IsMinSpacedBy.le_abs_sub_right {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ)
    {m n : ι} (hmn : m ≠ n) : δ n ≤ |f m - f n| := (le_max_right _ _).trans (h.max_le_abs_sub hmn)

/-- Left-index separation $\delta(m) \le |f(m) - f(n)|$ for $m \ne n$. -/
theorem IsMinSpacedBy.le_abs_sub_left {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ)
    {m n : ι} (hmn : m ≠ n) : δ m ≤ |f m - f n| := (le_max_left _ _).trans (h.max_le_abs_sub hmn)

/-- Any sequence satisfying `AnalyticNumberTheory.IsMinSpacedBy` is injective. -/
theorem IsMinSpacedBy.injective {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ) :
    Function.Injective f := fun _ n heq ↦ by_contra fun hne ↦ by
  have hle := h.le_abs_sub_right hne; rw [heq, sub_self, abs_zero] at hle; linarith [h.pos n]

/-- Negating the frequency sequence preserves `AnalyticNumberTheory.IsMinSpacedBy`. -/
theorem IsMinSpacedBy.neg {ι : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ) :
    IsMinSpacedBy (-f) δ := ⟨h.pos, fun _ _ hmn ↦ by
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h.max_le_abs_sub hmn⟩

/-- Precomposition with an injective map preserves `AnalyticNumberTheory.IsMinSpacedBy`. -/
theorem IsMinSpacedBy.comp_injective {ι κ : Type*} {f δ : ι → ℝ} (h : IsMinSpacedBy f δ)
    {g : κ → ι} (hg : Function.Injective g) : IsMinSpacedBy (f ∘ g) (δ ∘ g) :=
  ⟨fun k ↦ h.pos (g k), fun _ _ hmn ↦ h.max_le_abs_sub (hg.ne hmn)⟩

/-- Monotonicity in the spacing lower bound. -/
theorem IsMinSpacedBy.mono {ι : Type*} {f δ δ' : ι → ℝ} (h : IsMinSpacedBy f δ)
    (hpos : ∀ n, 0 < δ' n) (hle : ∀ n, δ' n ≤ δ n) : IsMinSpacedBy f δ' :=
  isMinSpacedBy_iff.mpr ⟨hpos, fun _ n hmn ↦ (hle n).trans (h.le_abs_sub_right hmn)⟩

/-- Uniform $\delta_0$-well-spacing implies `AnalyticNumberTheory.IsMinSpacedBy` with constant
spacing $\delta_0$. -/
theorem IsWellSpaced.isMinSpacedBy {ι : Type*} {f : ι → ℝ} {δ₀ : ℝ} (h : IsWellSpaced f δ₀) :
    IsMinSpacedBy f (fun _ ↦ δ₀) :=
  isMinSpacedBy_iff.mpr ⟨fun _ ↦ h.pos, fun _ _ hmn ↦ h.le_abs_sub hmn⟩

/-- On any nontrivial finite index type, every injective sequence $f : \iota \to \mathbb{R}$ is
minimum-spaced by `AnalyticNumberTheory.minSpacing f`. -/
theorem isMinSpacedBy_minSpacing {ι : Type*} [Fintype ι] [Nontrivial ι] {f : ι → ℝ}
    (hf : Function.Injective f) : IsMinSpacedBy f (minSpacing f) :=
  isMinSpacedBy_iff.mpr ⟨minSpacing_pos hf, fun _ _ hmn ↦ minSpacing_le_abs_sub f hmn⟩

/-- Non-vacuity witness: on `Fin 3`, $i \mapsto i^2$ has non-uniform spacing $(1, 1, 3)$. -/
theorem exists_isMinSpacedBy_fin_three :
    ∃ f δ : Fin 3 → ℝ, IsMinSpacedBy f δ ∧ δ 0 ≠ δ 2 := by
  refine ⟨fun i ↦ (i : ℝ) ^ 2, ![1, 1, 3], isMinSpacedBy_iff.mpr ⟨fun n ↦ by
    fin_cases n <;> norm_num, fun m n hmn ↦ by
    fin_cases m <;> fin_cases n <;> simp at hmn ⊢ <;> norm_num⟩, by simp⟩

/-- Non-tautology witness: on any nontrivial index type, a constant sequence is not
minimum-spaced by any weight $\delta$. -/
theorem exists_not_isMinSpacedBy {ι : Type*} [Nontrivial ι] :
    ∃ f δ : ι → ℝ, ¬ IsMinSpacedBy f δ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := exists_pair_ne ι; exact hmn (h.injective rfl)

/-! ### Weighted Preissmann Identity and Discrete Maximal Bounds -/

private noncomputable def weightedHilbertOp {ι : Type*} [Fintype ι] (f w u : ι → ℝ) (m : ι) : ℝ :=
  Real.sqrt (w m) * hilbertOp f (fun n ↦ Real.sqrt (w n) * u n) m

private lemma weightedHilbertOp_smul {ι : Type*} [Fintype ι] (f w : ι → ℝ) (c : ℝ) (u : ι → ℝ)
    (m : ι) : weightedHilbertOp f w (c • u) m = c * weightedHilbertOp f w u m := by
  dsimp [weightedHilbertOp]
  rw [show (fun n ↦ Real.sqrt (w n) * (c * u n)) = c • fun n ↦ Real.sqrt (w n) * u n by
    ext n; simp [Pi.smul_apply, smul_eq_mul]; ring, hilbertOp_smul]; ring

private lemma weightedHilbertOp_add {ι : Type*} [Fintype ι] (f w u v : ι → ℝ) (m : ι) :
    weightedHilbertOp f w (u + v) m = weightedHilbertOp f w u m + weightedHilbertOp f w v m := by
  dsimp [weightedHilbertOp]
  rw [show (fun n ↦ Real.sqrt (w n) * (u n + v n)) =
    (fun n ↦ Real.sqrt (w n) * u n) + fun n ↦ Real.sqrt (w n) * v n by
      ext n; simp [Pi.add_apply]; ring, hilbertOp_add]; ring

private lemma hilbertKernel_mul_hilbertKernel_aux {ι : Type*} {f : ι → ℝ}
    (hf : Function.Injective f) (m n k : ι) :
    hilbertKernel f m n * hilbertKernel f m k =
      (by classical exact if n = k then hilbertKernel f m n ^ 2 else 0) +
        hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k) +
        (by classical exact if m = n then hilbertKernel f n k ^ 2 else 0) +
        (by classical exact if m = k then hilbertKernel f n k ^ 2 else 0) := by
  classical
  by_cases hnk : n = k
  · subst hnk; simp [sq]
  · simp only [hnk, ↓reduceIte, zero_add]
    by_cases hmn : m = n
    · subst hmn; simp [hnk, sq]
    · by_cases hmk : m = k
      · subst hmk; simp only [hmn, ↓reduceIte, hilbertKernel_self, sub_zero, mul_zero, add_zero]
        rw [hilbertKernel_swap f m n]; ring
      · simp only [hmn, ↓reduceIte, hmk, add_zero]
        rw [hilbertKernel_of_ne f hmn, hilbertKernel_of_ne f hmk, hilbertKernel_of_ne f hnk]
        have hne {a b : ι} (hab : a ≠ b) : f a - f b ≠ 0 := sub_ne_zero.mpr (hf.ne hab)
        field_simp [hne hmn, hne hmk, hne hnk]; ring

private lemma weighted_preissmann_identity {ι : Type*} [Fintype ι] {f w : ι → ℝ}
    (hf : Function.Injective f) (hw : ∀ n, 0 ≤ w n) (u : ι → ℝ) :
    ∑ m : ι, weightedHilbertOp f w u m ^ 2 =
      2 * ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * u n * weightedHilbertOp f w u n +
        ∑ n : ι, w n * (∑ m : ι, w m * hilbertKernel f m n ^ 2) * u n ^ 2 +
          ∑ n : ι, ∑ k : ι, (w n + w k) * Real.sqrt (w n * w k) *
            hilbertKernel f n k ^ 2 * (u n * u k) := by
  classical
  set v : ι → ℝ := fun n ↦ Real.sqrt (w n) * u n
  have hlhs : ∑ m : ι, weightedHilbertOp f w u m ^ 2 =
      ∑ m : ι, ∑ n : ι, ∑ k : ι,
        w m * (hilbertKernel f m n * hilbertKernel f m k) * (v n * v k) :=
    Finset.sum_congr rfl fun m _ ↦ by
      change (Real.sqrt (w m) * hilbertOp f v m) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hw m), hilbertOp_def, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      w m * (if n = k then hilbertKernel f m n ^ 2 else 0) * (v n * v k) =
      ∑ n : ι, w n * (∑ m : ι, w m * hilbertKernel f m n ^ 2) * u n ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hvn : v n * v n = w n * u n ^ 2 := by
      dsimp [v]; rw [show Real.sqrt (w n) * u n * (Real.sqrt (w n) * u n) =
        Real.sqrt (w n) ^ 2 * u n ^ 2 by ring, Real.sq_sqrt (hw n)]
    simp_rw [hvn, ← Finset.sum_mul]; ring
  have h2 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      w m * (hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k)) * (v n * v k) =
      2 * ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * u n * weightedHilbertOp f w u n := by
    have hsplit : ∀ m n k : ι,
        w m * (hilbertKernel f n k * (hilbertKernel f m n - hilbertKernel f m k)) * (v n * v k) =
          w m * hilbertKernel f m n * (hilbertKernel f n k * v k * v n) -
            w m * hilbertKernel f m k * (hilbertKernel f n k * v n * v k) := fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hterm : ∀ n : ι, v n * hilbertOp f v n = u n * weightedHilbertOp f w u n := fun n ↦ by
      change Real.sqrt (w n) * u n * hilbertOp f v n = u n * (Real.sqrt (w n) * hilbertOp f v n)
      ring
    have ha : ∑ m : ι, ∑ n : ι, ∑ k : ι,
        w m * hilbertKernel f m n * (hilbertKernel f n k * v k * v n) =
        ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * u n * weightedHilbertOp f w u n := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hilbertOp_def]
      rw [show (∑ m : ι, w m * hilbertKernel f m n) * (hilbertOp f v n * v n) =
        (∑ m : ι, w m * hilbertKernel f m n) * (v n * hilbertOp f v n) by ring, hterm n, mul_assoc]
    have hb : ∑ m : ι, ∑ n : ι, ∑ k : ι,
        w m * hilbertKernel f m k * (hilbertKernel f n k * v n * v k) =
        -(∑ k : ι, (∑ m : ι, w m * hilbertKernel f m k) * u k * weightedHilbertOp f w u k) := by
      have heq : ∀ m n k : ι, w m * hilbertKernel f m k * (hilbertKernel f n k * v n * v k) =
          -(w m * hilbertKernel f m k * (hilbertKernel f k n * v n * v k)) := fun m n k ↦ by
        rw [hilbertKernel_swap f n k]; ring
      simp_rw [heq, Finset.sum_neg_distrib]; congr 1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hilbertOp_def]
      rw [show (∑ m : ι, w m * hilbertKernel f m k) * (hilbertOp f v k * v k) =
        (∑ m : ι, w m * hilbertKernel f m k) * (v k * hilbertOp f v k) by ring, hterm k, mul_assoc]
    rw [ha, hb]; ring
  have h3 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      w m * (if m = n then hilbertKernel f n k ^ 2 else 0) * (v n * v k) =
      ∑ n : ι, ∑ k : ι, w n * hilbertKernel f n k ^ 2 * (v n * v k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)
  have h4 : ∑ m : ι, ∑ n : ι, ∑ k : ι,
      w m * (if m = k then hilbertKernel f n k ^ 2 else 0) * (v n * v k) =
      ∑ n : ι, ∑ k : ι, w k * hilbertKernel f n k ^ 2 * (v n * v k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)
  have h34 : ∑ n : ι, ∑ k : ι, w n * hilbertKernel f n k ^ 2 * (v n * v k) +
      ∑ n : ι, ∑ k : ι, w k * hilbertKernel f n k ^ 2 * (v n * v k) =
      ∑ n : ι, ∑ k : ι, (w n + w k) * Real.sqrt (w n * w k) *
        hilbertKernel f n k ^ 2 * (u n * u k) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      dsimp [v]; rw [Real.sqrt_mul (hw n)]; ring
  have hlhs2 : ∑ m : ι, weightedHilbertOp f w u m ^ 2 =
      ∑ n : ι, w n * (∑ m : ι, w m * hilbertKernel f m n ^ 2) * u n ^ 2 +
        2 * ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * u n * weightedHilbertOp f w u n +
        ∑ n : ι, ∑ k : ι, w n * hilbertKernel f n k ^ 2 * (v n * v k) +
        ∑ n : ι, ∑ k : ι, w k * hilbertKernel f n k ^ 2 * (v n * v k) := by
    rw [hlhs]; simp_rw [hilbertKernel_mul_hilbertKernel_aux hf, mul_add, add_mul,
      Finset.sum_add_distrib]; rw [h1, h2, h3, h4]
  linarith [hlhs2, h34]

private lemma norm_sq_weightedHilbertOp_le_of_quad_bound {ι : Type*} [Fintype ι] {f w : ι → ℝ}
    (hf : Function.Injective f) (hw : ∀ n, 0 ≤ w n) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ u : ι → ℝ,
      ∑ n : ι, w n * (∑ m : ι, w m * hilbertKernel f m n ^ 2) * u n ^ 2 +
        ∑ n : ι, ∑ k : ι, (w n + w k) * Real.sqrt (w n * w k) *
          hilbertKernel f n k ^ 2 * (u n * u k) ≤ M * ∑ n : ι, u n ^ 2)
    (u : ι → ℝ) :
    ∑ m : ι, weightedHilbertOp f w u m ^ 2 ≤ M * ∑ n : ι, u n ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · set S : Set (ι → ℝ) := {v : ι → ℝ | ∑ n : ι, v n ^ 2 = 1}
    set Q : (ι → ℝ) → ℝ := fun v ↦ ∑ m : ι, weightedHilbertOp f w v m ^ 2
    set N : (ι → ℝ) → ℝ := fun v ↦ ∑ n : ι, v n ^ 2
    have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hv
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
      (isClosed_singleton.preimage (show Continuous N by dsimp [N]; fun_prop)) hS_sub
    obtain ⟨u₀, hu₀_norm, hu₀_max⟩ := hS_compact.exists_isMaxOn
      ⟨fun i ↦ if i = i₀ then 1 else 0, by simp [S]⟩
      (show Continuous Q by simp only [Q, weightedHilbertOp, hilbertOp_def]; fun_prop).continuousOn
    have hall : ∀ v : ι → ℝ, Q v ≤ Q u₀ * N v := fun v ↦ by
      by_cases hNv : N v = 0
      · have hv0 : ∀ i, v i = 0 := fun i ↦
          (Finset.sum_sq_eq_zero_iff Finset.univ v).mp hNv i (Finset.mem_univ i)
        simp [Q, weightedHilbertOp, hilbertOp_def, hv0, hNv]
      · have hNv_pos : 0 < N v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hNv)
        set c : ℝ := (Real.sqrt (N v))⁻¹
        have hc2 : c ^ 2 = (N v)⁻¹ := by simp [c, Real.sq_sqrt hNv_pos.le]
        have hQv' : Q (c • v) ≤ Q u₀ := hu₀_max (by
          change ∑ n : ι, (c * v n) ^ 2 = 1; simp_rw [mul_pow, ← Finset.mul_sum]
          change c ^ 2 * N v = 1; rw [hc2, inv_mul_cancel₀ hNv])
        rw [show Q (c • v) = c ^ 2 * Q v by
          simp_rw [Q, weightedHilbertOp_smul, mul_pow, ← Finset.mul_sum],
          hc2, inv_mul_eq_div, div_le_iff₀ hNv_pos] at hQv'
        exact hQv'
    let μSq : ℝ := Q u₀
    have hμSq_nn : 0 ≤ μSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hu₀_eq : Q u₀ = μSq * N u₀ := by dsimp [μSq, N]; rw [hu₀_norm, mul_one]
    have hadj : ∀ x y : ι → ℝ, ∑ m : ι, weightedHilbertOp f w x m * weightedHilbertOp f w y m =
        -(∑ n : ι, weightedHilbertOp f w (weightedHilbertOp f w x) n * y n) := fun x y ↦ by
      have hexp : ∀ m : ι, weightedHilbertOp f w x m * weightedHilbertOp f w y m =
          ∑ n : ι, weightedHilbertOp f w x m *
            (Real.sqrt (w m) * hilbertKernel f m n * Real.sqrt (w n) * y n) := fun m ↦ by
        rw [show weightedHilbertOp f w y m =
          Real.sqrt (w m) * ∑ n : ι, hilbertKernel f m n * (Real.sqrt (w n) * y n) from rfl,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      have hswap : ∀ n : ι, ∑ m : ι, weightedHilbertOp f w x m *
          (Real.sqrt (w m) * hilbertKernel f m n * Real.sqrt (w n) * y n) =
          -(weightedHilbertOp f w (weightedHilbertOp f w x) n * y n) := fun n ↦ by
        rw [show weightedHilbertOp f w (weightedHilbertOp f w x) n =
          Real.sqrt (w n) * ∑ m : ι,
            hilbertKernel f n m * (Real.sqrt (w m) * weightedHilbertOp f w x m) from rfl,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [hilbertKernel_swap f n m]; ring
      simp_rw [hswap, Finset.sum_neg_distrib]
    have hquad : ∀ y : ι → ℝ,
        ∑ m : ι, weightedHilbertOp f w u₀ m * weightedHilbertOp f w y m -
          μSq * ∑ n : ι, u₀ n * y n = 0 := fun y ↦ by
      set a : ℝ := ∑ m : ι, weightedHilbertOp f w u₀ m * weightedHilbertOp f w y m -
        μSq * ∑ n : ι, u₀ n * y n
      set b : ℝ := μSq * N y - Q y
      have hineq : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b := fun t ↦ by
        have hsq (p q : ℝ) : (p + t * q) ^ 2 = p ^ 2 + 2 * t * (p * q) + t ^ 2 * q ^ 2 := by ring
        have hpert := hall (u₀ + t • y)
        have hQt : Q (u₀ + t • y) = Q u₀ +
            2 * t * (∑ m, weightedHilbertOp f w u₀ m * weightedHilbertOp f w y m) +
              t ^ 2 * Q y := by
          simp_rw [Q, weightedHilbertOp_add, weightedHilbertOp_smul, hsq, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        have hNt : N (u₀ + t • y) = N u₀ + 2 * t * (∑ n, u₀ n * y n) + t ^ 2 * N y := by
          simp_rw [N, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hQt, hNt, show Q u₀ * (N u₀ + 2 * t * (∑ n, u₀ n * y n) + t ^ 2 * N y) =
          μSq * N u₀ + 2 * t * (μSq * ∑ n, u₀ n * y n) + t ^ 2 * (μSq * N y) by
            dsimp [μSq]; ring, ← hu₀_eq] at hpert
        dsimp [a, b]; linarith
      by_contra ha0
      have hb1 : 0 < b + 1 := by linarith [sub_nonneg.mpr (hall y)]
      have hmul := mul_le_mul_of_nonneg_right (hineq (a / (b + 1))) (sq_nonneg (b + 1))
      field_simp [hb1.ne'] at hmul; nlinarith [sq_pos_of_ne_zero ha0, sub_nonneg.mpr (hall y)]
    set z₀ : ι → ℝ := fun n ↦ -(weightedHilbertOp f w (weightedHilbertOp f w u₀) n + μSq * u₀ n)
    have hz₀ := hquad z₀
    rw [hadj u₀ z₀, show -(∑ n, weightedHilbertOp f w (weightedHilbertOp f w u₀) n * z₀ n) -
      μSq * ∑ n, u₀ n * z₀ n = ∑ n, z₀ n ^ 2 by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp [z₀]; ring] at hz₀
    have heig : ∀ n : ι, weightedHilbertOp f w (weightedHilbertOp f w u₀) n = -(μSq * u₀ n) :=
      fun n ↦ by
        have hn := (Finset.sum_sq_eq_zero_iff Finset.univ z₀).mp hz₀ n (Finset.mem_univ n)
        dsimp [z₀] at hn; linarith
    let v₀ : ι → ℝ := weightedHilbertOp f w u₀
    have hQv₀ : Q v₀ = μSq ^ 2 := by
      dsimp [Q, v₀]; simp_rw [heig, neg_sq, mul_pow, ← Finset.mul_sum]; rw [hu₀_norm, mul_one]
    let C : ℝ := ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * u₀ n * v₀ n
    have hC_v₀ : ∑ n : ι, (∑ m : ι, w m * hilbertKernel f m n) * v₀ n *
        weightedHilbertOp f w v₀ n = -μSq * C := by
      dsimp [C, v₀]; simp_rw [heig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hp_u₀ := weighted_preissmann_identity hf hw u₀
    have hp_v₀ := weighted_preissmann_identity hf hw v₀
    have hQ_u₀ := hQ u₀; have hQ_v₀ := hQ v₀
    change N u₀ = 1 at hu₀_norm
    rw [show ∑ m, weightedHilbertOp f w u₀ m ^ 2 = μSq from rfl] at hp_u₀
    rw [show ∑ m, weightedHilbertOp f w v₀ m ^ 2 = μSq ^ 2 from hQv₀, hC_v₀] at hp_v₀
    rw [show ∑ n, u₀ n ^ 2 = 1 from hu₀_norm, mul_one] at hQ_u₀
    rw [show ∑ n, v₀ n ^ 2 = μSq from rfl] at hQ_v₀
    have hu_ineq : μSq - 2 * C ≤ M := by linarith
    have hv_ineq : μSq ^ 2 + 2 * μSq * C ≤ M * μSq := by linarith
    have hμSq_le : μSq ≤ M := by
      by_cases h0 : μSq = 0
      · rw [h0]; exact hM
      · nlinarith [mul_le_mul_of_nonneg_left hu_ineq hμSq_nn, lt_of_le_of_ne hμSq_nn (Ne.symm h0)]
    exact (hall u).trans (mul_le_mul_of_nonneg_right hμSq_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private noncomputable def maxRightAvg (N : ℕ) (g y : ℕ → ℝ) (r : ℕ) : ℝ :=
  if hr : r < N then
    (Finset.Icc r (N - 1)).sup' ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩⟩
      fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) / (∑ j ∈ Finset.Icc r m, g j)
  else 0

private lemma maxRightAvg_nonneg {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    (hy : ∀ j < N, 0 ≤ y j) (r : ℕ) : 0 ≤ maxRightAvg N g y r := by
  dsimp [maxRightAvg]
  split_ifs with hr
  · refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) /
      (∑ j ∈ Finset.Icc r m, g j)) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩))
    exact div_nonneg (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hr)).le
        (hy j ((Finset.mem_Icc.mp hj).2.trans_lt hr)))
      (Finset.sum_nonneg fun j hj ↦ (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hr)).le)
  · exact le_rfl

private lemma sum_mul_le_maxRightAvg_mul_sum {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    {r m : ℕ} (hrm : r ≤ m) (hm : m < N) :
    ∑ j ∈ Finset.Icc r m, g j * y j ≤ maxRightAvg N g y r * ∑ j ∈ Finset.Icc r m, g j := by
  have hr : r < N := lt_of_le_of_lt hrm hm
  have hden : 0 < ∑ j ∈ Finset.Icc r m, g j :=
    Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hm))
      ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hrm⟩⟩
  rw [← div_le_iff₀ hden]
  simp only [maxRightAvg, hr, ↓reduceDIte]
  exact Finset.le_sup'
    (f := fun k ↦ (∑ j ∈ Finset.Icc r k, g j * y j) / (∑ j ∈ Finset.Icc r k, g j))
    (Finset.mem_Icc.mpr ⟨hrm, Nat.le_sub_one_of_lt hm⟩)

private lemma exists_le_sum_ge_of_le_maxRightAvg {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    {r : ℕ} (hr : r < N) {t : ℝ} (ht : t ≤ maxRightAvg N g y r) :
    ∃ s ∈ Finset.Icc r (N - 1), t * ∑ j ∈ Finset.Icc r s, g j ≤
      ∑ j ∈ Finset.Icc r s, g j * y j := by
  have hne : (Finset.Icc r (N - 1)).Nonempty :=
    ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩⟩
  simp only [maxRightAvg, hr, ↓reduceDIte] at ht
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' hne
    (fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) / (∑ j ∈ Finset.Icc r m, g j))
  have hs_lt : s < N := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hs).2 (Nat.sub_lt hr.bot_lt one_pos)
  have hden : 0 < ∑ j ∈ Finset.Icc r s, g j :=
    Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hs_lt))
      ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hs).1⟩⟩
  exact ⟨s, hs, (le_div_iff₀ hden).mp (ht.trans_eq hsup)⟩

private lemma discrete_riesz_sunrise {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j) (t : ℝ) :
    ∀ a : ℕ, t * ∑ r ∈ (Finset.Ico a N).filter (fun r ↦ t ≤ maxRightAvg N g y r), g r ≤
      ∑ r ∈ (Finset.Ico a N).filter (fun r ↦ t ≤ maxRightAvg N g y r), g r * y r := by
  intro a
  induction hlen : N - a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    classical
    set E := (Finset.Ico a N).filter (fun r ↦ t ≤ maxRightAvg N g y r)
    by_cases hE : E.Nonempty
    · let r₀ := E.min' hE
      have hr₀_mem : r₀ ∈ E := Finset.min'_mem E hE
      have ha_r₀ : a ≤ r₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₀_mem).1).1
      have hr₀_N : r₀ < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₀_mem).1).2
      have hr₀_ge : t ≤ maxRightAvg N g y r₀ := (Finset.mem_filter.mp hr₀_mem).2
      obtain ⟨s_wit, hs_wit_mem, hs_wit_ineq⟩ := exists_le_sum_ge_of_le_maxRightAvg hg hr₀_N hr₀_ge
      let S := (Finset.Icc r₀ (N - 1)).filter
        (fun s ↦ t * ∑ j ∈ Finset.Icc r₀ s, g j ≤ ∑ j ∈ Finset.Icc r₀ s, g j * y j)
      have hS_ne : S.Nonempty := ⟨s_wit, Finset.mem_filter.mpr ⟨hs_wit_mem, hs_wit_ineq⟩⟩
      let s₀ := S.min' hS_ne
      have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hS_ne
      have hs₀_Icc : s₀ ∈ Finset.Icc r₀ (N - 1) := (Finset.mem_filter.mp hs₀_mem).1
      have hr₀_s₀ : r₀ ≤ s₀ := (Finset.mem_Icc.mp hs₀_Icc).1
      have hs₀_N : s₀ < N :=
        Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hs₀_Icc).2 (Nat.sub_lt hr₀_N.bot_lt one_pos)
      have hs₀_ineq : t * ∑ j ∈ Finset.Icc r₀ s₀, g j ≤ ∑ j ∈ Finset.Icc r₀ s₀, g j * y j :=
        (Finset.mem_filter.mp hs₀_mem).2
      have hall_Icc : ∀ j ∈ Finset.Icc r₀ s₀, t ≤ maxRightAvg N g y j := fun j hj ↦ by
        have hr₀j : r₀ ≤ j := (Finset.mem_Icc.mp hj).1
        have hjs₀ : j ≤ s₀ := (Finset.mem_Icc.mp hj).2
        rcases eq_or_lt_of_le hr₀j with rfl | hgt
        · exact hr₀_ge
        · have hj1_lt : j - 1 < s₀ := by omega
          have hj1_notMem : j - 1 ∉ S := fun hmem ↦
            lt_irrefl _ (hj1_lt.trans_le (Finset.min'_le S _ hmem))
          have hj1_Icc : j - 1 ∈ Finset.Icc r₀ (N - 1) :=
            Finset.mem_Icc.mpr ⟨by omega, (Nat.le_of_lt hj1_lt).trans (Finset.mem_Icc.mp hs₀_Icc).2⟩
          have hlt_pre : ∑ i ∈ Finset.Icc r₀ (j - 1), g i * y i <
              t * ∑ i ∈ Finset.Icc r₀ (j - 1), g i := by
            by_contra hge; exact hj1_notMem (Finset.mem_filter.mpr ⟨hj1_Icc, not_lt.mp hge⟩)
          have hIcc_eq : Finset.Icc r₀ s₀ = Finset.Icc r₀ (j - 1) ∪ Finset.Icc j s₀ := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hIcc_disj : Disjoint (Finset.Icc r₀ (j - 1)) (Finset.Icc j s₀) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
          have hsplit_g := Finset.sum_union (f := g) hIcc_disj
          have hsplit_gy := Finset.sum_union (f := fun i ↦ g i * y i) hIcc_disj
          rw [← hIcc_eq] at hsplit_g hsplit_gy
          rw [hsplit_g, hsplit_gy, mul_add] at hs₀_ineq
          have htail : t * ∑ i ∈ Finset.Icc j s₀, g i ≤ ∑ i ∈ Finset.Icc j s₀, g i * y i := by
            linarith
          have hden : 0 < ∑ i ∈ Finset.Icc j s₀, g i :=
            Finset.sum_pos (fun i hi ↦ hg i ((Finset.mem_Icc.mp hi).2.trans_lt hs₀_N))
              ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, hjs₀⟩⟩
          exact ((le_div_iff₀ hden).mpr htail).trans
            ((div_le_iff₀ hden).mpr (sum_mul_le_maxRightAvg_mul_sum hg hjs₀ hs₀_N))
      let E_tail := (Finset.Ico (s₀ + 1) N).filter (fun r ↦ t ≤ maxRightAvg N g y r)
      have hE_eq : E = Finset.Icc r₀ s₀ ∪ E_tail := by
        ext x
        simp only [E, E_tail, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hax, hxN⟩, htx⟩
          have hr₀_le_x : r₀ ≤ x :=
            Finset.min'_le E x (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hax, hxN⟩, htx⟩)
          by_cases hxs₀ : x ≤ s₀
          · exact Or.inl ⟨hr₀_le_x, hxs₀⟩
          · exact Or.inr ⟨⟨by omega, hxN⟩, htx⟩
        · rintro (⟨hr₀x, hxs₀⟩ | ⟨⟨hs₀x, hxN⟩, htx⟩)
          · exact ⟨⟨by omega, Nat.lt_of_le_of_lt hxs₀ hs₀_N⟩,
              hall_Icc x (Finset.mem_Icc.mpr ⟨hr₀x, hxs₀⟩)⟩
          · exact ⟨⟨by omega, hxN⟩, htx⟩
      have hdisj : Disjoint (Finset.Icc r₀ s₀) E_tail :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
      have htail_ih := ih (N - (s₀ + 1)) (by omega) (s₀ + 1) rfl
      rw [hE_eq, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
      exact add_le_add hs₀_ineq htail_ih
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp

private lemma sum_mul_maxRightAvg_sq_le {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    (hy : ∀ j < N, 0 ≤ y j) :
    ∑ r ∈ Finset.range N, g r * maxRightAvg N g y r ^ 2 ≤
      4 * ∑ j ∈ Finset.range N, g j * y j ^ 2 := by
  classical
  let M : ℕ → ℝ := maxRightAvg N g y
  let V : Finset ℝ := insert 0 ((Finset.range N).image M)
  let L : ℕ := V.card
  let v : Fin L ↪o ℝ := V.orderEmbOfFin rfl
  let vf : ℕ → ℝ := fun i ↦ if hi : i < L then v ⟨i, hi⟩ else 0
  have h0_mem : (0 : ℝ) ∈ V := Finset.mem_insert_self 0 _
  have hL_pos : 0 < L := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hv_nonneg : ∀ i : Fin L, 0 ≤ v i := fun i ↦ by
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem V rfl i) with heq | hmem'
    · exact heq.ge
    · obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hmem'
      exact hr_eq ▸ maxRightAvg_nonneg hg hy r
  have hv0 : vf 0 = 0 := by
    simp only [vf, hL_pos, ↓reduceDIte]
    apply le_antisymm _ (hv_nonneg ⟨0, hL_pos⟩)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
      rw [Finset.image_orderEmbOfFin_univ V rfl]; exact h0_mem)
    exact (v.monotone (Nat.zero_le i.val)).trans_eq hi
  have htelescope : ∀ (φ : ℝ → ℝ), φ 0 = 0 → ∀ r ∈ Finset.range N,
      φ (M r) = ∑ i ∈ Finset.range (L - 1),
        if vf (i + 1) ≤ M r then φ (vf (i + 1)) - φ (vf i) else 0 := fun φ hφ0 r hr ↦ by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (by
      rw [Finset.image_orderEmbOfFin_univ V rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem M hr))
    have hfilter : ∑ i ∈ Finset.range (L - 1),
        (if vf (i + 1) ≤ M r then φ (vf (i + 1)) - φ (vf i) else 0) =
        ∑ i ∈ Finset.range q.val, (φ (vf (i + 1)) - φ (vf i)) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_sub_one_of_lt q.isLt))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < q.val := Finset.mem_range.mp hi
        have hi1_lt : i + 1 < L := by omega
        have hle : vf (i + 1) ≤ M r := by
          simp only [vf, hi1_lt, ↓reduceDIte]
          exact (v.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hi_lt))).trans_eq hq
        simp [hle]
      · intro i hi hnot
        have hi1_lt : i + 1 < L := by have := Finset.mem_range.mp hi; omega
        have hlt_v : M r < vf (i + 1) := by
          simp only [vf, hi1_lt, ↓reduceDIte]
          have hgt : q < (⟨i + 1, hi1_lt⟩ : Fin L) := Fin.mk_lt_mk.mpr (by
            have := not_lt.mp (mt Finset.mem_range.mpr hnot); omega)
          exact hq ▸ v.strictMono hgt
        simp [not_le.mpr hlt_v]
    have htel : ∀ m, ∑ i ∈ Finset.range m, (φ (vf (i + 1)) - φ (vf i)) = φ (vf m) - φ (vf 0) :=
      fun m ↦ by induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    rw [hfilter, htel q.val, hv0, hφ0, sub_zero, show vf q.val = M r by
      have hqL : q.val < L := q.isLt; simp only [vf, hqL, ↓reduceDIte]; exact hq]
  have hlayer : ∑ r ∈ Finset.range N, g r * M r ^ 2 ≤
      2 * ∑ r ∈ Finset.range N, g r * y r * M r := by
    have hlhs : ∑ r ∈ Finset.range N, g r * M r ^ 2 =
        ∑ i ∈ Finset.range (L - 1), (vf (i + 1) ^ 2 - vf i ^ 2) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r := by
      rw [Nat.Ico_zero_eq_range]
      calc ∑ r ∈ Finset.range N, g r * M r ^ 2
          = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (L - 1),
              g r * (if vf (i + 1) ≤ M r then vf (i + 1) ^ 2 - vf i ^ 2 else 0) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [htelescope (fun x ↦ x ^ 2) (by norm_num) r hr, Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (L - 1), ∑ r ∈ Finset.range N,
              if vf (i + 1) ≤ M r then (vf (i + 1) ^ 2 - vf i ^ 2) * g r else 0 :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              split_ifs <;> ring)
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hrhs : 2 * ∑ r ∈ Finset.range N, g r * y r * M r =
        ∑ i ∈ Finset.range (L - 1), 2 * (vf (i + 1) - vf i) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r * y r := by
      rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
      calc ∑ r ∈ Finset.range N, 2 * (g r * y r * M r)
          = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (L - 1),
              2 * (g r * y r) * (if vf (i + 1) ≤ M r then vf (i + 1) - vf i else 0) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [show 2 * (g r * y r * M r) = 2 * (g r * y r) * M r by ring, ← Finset.mul_sum]
              exact congr_arg (2 * (g r * y r) * ·) (htelescope id rfl r hr)
        _ = ∑ i ∈ Finset.range (L - 1), ∑ r ∈ Finset.range N,
              if vf (i + 1) ≤ M r then 2 * (vf (i + 1) - vf i) * (g r * y r) else 0 :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              split_ifs <;> ring)
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hlhs, hrhs]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < L - 1 := Finset.mem_range.mp hi
    have hi1_lt : i + 1 < L := by omega
    have hi0_lt : i < L := by omega
    have hv_le : vf i ≤ vf (i + 1) := by
      simp only [vf, hi0_lt, hi1_lt, ↓reduceDIte]
      exact v.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i))
    have hdiff_nn : 0 ≤ vf (i + 1) - vf i := sub_nonneg.mpr hv_le
    have hsum_g_nn : 0 ≤ ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r :=
      Finset.sum_nonneg fun r hr ↦ (hg r (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2).le
    have hsq_le : vf (i + 1) ^ 2 - vf i ^ 2 ≤ 2 * (vf (i + 1) - vf i) * vf (i + 1) := by nlinarith
    calc (vf (i + 1) ^ 2 - vf i ^ 2) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r
        ≤ 2 * (vf (i + 1) - vf i) * (vf (i + 1) *
            ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r) := by nlinarith
      _ ≤ 2 * (vf (i + 1) - vf i) *
            ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r * y r :=
          mul_le_mul_of_nonneg_left (discrete_riesz_sunrise hg (vf (i + 1)) 0)
            (mul_nonneg zero_le_two hdiff_nn)
  set S_M : ℝ := ∑ r ∈ Finset.range N, g r * M r ^ 2
  set S_y : ℝ := ∑ r ∈ Finset.range N, g r * y r ^ 2
  have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun r hr ↦
    mul_nonneg (hg r (Finset.mem_range.mp hr)).le (sq_nonneg _)
  have hcs : (∑ r ∈ Finset.range N, g r * y r * M r) ^ 2 ≤ S_y * S_M := by
    rw [show ∑ r ∈ Finset.range N, g r * y r * M r =
      ∑ r ∈ Finset.range N, (Real.sqrt (g r) * y r) * (Real.sqrt (g r) * M r) from
        Finset.sum_congr rfl fun r hr ↦ by
          have hg0 := (hg r (Finset.mem_range.mp hr)).le
          rw [show (Real.sqrt (g r) * y r) * (Real.sqrt (g r) * M r) =
            Real.sqrt (g r) ^ 2 * y r * M r by ring, Real.sq_sqrt hg0]]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) _ _).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun r hr ↦ ?_ <;>
      rw [mul_pow, Real.sq_sqrt (hg r (Finset.mem_range.mp hr)).le]
  by_cases h0 : S_M = 0
  · rw [h0]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hg r (Finset.mem_range.mp hr)).le (sq_nonneg _))
  · nlinarith [lt_of_le_of_ne hSM_nn (Ne.symm h0)]

private lemma sum_filter_gt_weighted_hilbertKernel_sq_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (n : ι) :
    δ n * ∑ m ∈ Finset.univ.filter (fun m ↦ f n < f m), δ m * hilbertKernel f m n ^ 2 ≤ 2 := by
  classical
  set S : Finset ι := Finset.univ.filter (fun m ↦ f n < f m)
  by_cases hS : S.Nonempty
  · set T : Finset ℝ := S.image f
    let K : ℕ := T.card
    set e : Fin K ↪o ℝ := T.orderEmbOfFin rfl
    have hK_pos : 0 < K := Finset.card_pos.mpr (hS.image f)
    have hmem_S : ∀ i : Fin K, ∃ m ∈ S, f m = e i := fun i ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl i)
    let idx : Fin K → ι := fun i ↦ Classical.choose (hmem_S i)
    have hidx_S : ∀ i : Fin K, idx i ∈ S := fun i ↦ (Classical.choose_spec (hmem_S i)).1
    have hidx_eq : ∀ i : Fin K, f (idx i) = e i := fun i ↦ (Classical.choose_spec (hmem_S i)).2
    have hidx_inj : Function.Injective idx := fun i j hij ↦
      e.injective (by rw [← hidx_eq i, ← hidx_eq j, hij])
    have hbij : ∑ m ∈ S, δ m * hilbertKernel f m n ^ 2 =
        ∑ i : Fin K, δ (idx i) / (e i - f n) ^ 2 := by
      have himg : (Finset.univ : Finset (Fin K)).image idx = S := by
        ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hm⟩ ↦ hm ▸ hidx_S i, fun hm ↦ ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
          rw [Finset.image_orderEmbOfFin_univ T rfl]; exact Finset.mem_image_of_mem f hm)
        exact ⟨i, hf.injective (by rw [hidx_eq i, hi])⟩
      conv_lhs => rw [← himg, Finset.sum_image fun i _ j _ h ↦ hidx_inj h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : f n < f (idx i) := (Finset.mem_filter.mp (hidx_S i)).2
      rw [hilbertKernel_of_ne f (fun heq ↦ lt_irrefl _ (heq ▸ hlt)), hidx_eq i, inv_pow,
        div_eq_mul_inv]
    let a : ℕ → ℝ := fun j ↦ if hj : j < K then e ⟨j, hj⟩ - f n - δ (idx ⟨j, hj⟩) / 2 else 1
    let b : ℕ → ℝ := fun j ↦ if hj : j < K then e ⟨j, hj⟩ - f n + δ (idx ⟨j, hj⟩) / 2 else 2
    have ha_pos : ∀ j (hj : j < K), δ n / 2 ≤ a j := fun j hj ↦ by
      simp only [a, hj, ↓reduceDIte]
      have hlt : f n < f (idx ⟨j, hj⟩) := (Finset.mem_filter.mp (hidx_S ⟨j, hj⟩)).2
      have hne : idx ⟨j, hj⟩ ≠ n := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
      have h1 := hf.le_abs_sub_right hne
      have h2 := hf.le_abs_sub_left hne
      rw [abs_of_pos (sub_pos.mpr hlt), hidx_eq] at h1 h2; linarith
    have hab_lt : ∀ j (hj : j < K), a j < b j := fun j hj ↦ by
      simp only [a, b, hj, ↓reduceDIte]; linarith [hf.pos (idx ⟨j, hj⟩)]
    have hb_le_a : ∀ j (hj : j + 1 < K), b j ≤ a (j + 1) := fun j hj ↦ by
      have hj0 : j < K := by omega
      simp only [a, b, hj0, hj, ↓reduceDIte]
      have hlt : e ⟨j, hj0⟩ < e ⟨j + 1, hj⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hne : idx ⟨j + 1, hj⟩ ≠ idx ⟨j, hj0⟩ := fun heq ↦
        (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))) (hidx_inj heq).symm
      have hsep := hf.max_le_abs_sub hne
      rw [hidx_eq, hidx_eq, abs_of_pos (sub_pos.mpr hlt)] at hsep
      linarith [(le_max_left _ _).trans hsep, (le_max_right _ _).trans hsep]
    have hterm_le : ∀ i : Fin K, δ (idx i) / (e i - f n) ^ 2 ≤ (a i.val)⁻¹ - (b i.val)⁻¹ :=
      fun i ↦ by
      have hai : 0 < a i.val := lt_of_lt_of_le (half_pos (hf.pos n)) (ha_pos i.val i.isLt)
      have hbi : 0 < b i.val := hai.trans (hab_lt i.val i.isLt)
      have hab_mul : a i.val * b i.val ≤ (e i - f n) ^ 2 := by
        simp only [a, b, i.isLt, ↓reduceDIte]; nlinarith [sq_nonneg (δ (idx i))]
      calc δ (idx i) / (e i - f n) ^ 2
          ≤ δ (idx i) / (a i.val * b i.val) :=
            div_le_div_of_nonneg_left (hf.pos (idx i)).le (mul_pos hai hbi) hab_mul
        _ = (b i.val - a i.val) / (a i.val * b i.val) := by
          simp only [a, b, i.isLt, ↓reduceDIte]; ring
        _ = (a i.val)⁻¹ - (b i.val)⁻¹ := by field_simp [hai.ne', hbi.ne']
    have htel : ∀ m (hm : m < K),
        ∑ j ∈ Finset.range (m + 1), ((a j)⁻¹ - (b j)⁻¹) ≤ (a 0)⁻¹ - (b m)⁻¹ := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [Finset.sum_range_succ]
        have hbm_pos : 0 < b m :=
          (lt_of_lt_of_le (half_pos (hf.pos n)) (ha_pos m (by omega))).trans (hab_lt m (by omega))
        linarith [ihm (Nat.lt_of_succ_lt hm), inv_anti₀ hbm_pos (hb_le_a m hm)]
    have hsum_le : ∑ i : Fin K, δ (idx i) / (e i - f n) ^ 2 ≤ (δ n / 2)⁻¹ := by
      have htelK : ∑ j ∈ Finset.range K, ((a j)⁻¹ - (b j)⁻¹) ≤ (a 0)⁻¹ - (b (K - 1))⁻¹ := by
        have h := htel (K - 1) (Nat.sub_lt hK_pos one_pos)
        rwa [show K - 1 + 1 = K by omega] at h
      calc ∑ i : Fin K, δ (idx i) / (e i - f n) ^ 2
          ≤ ∑ i : Fin K, ((a i.val)⁻¹ - (b i.val)⁻¹) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ∑ j ∈ Finset.range K, ((a j)⁻¹ - (b j)⁻¹) :=
            Fin.sum_univ_eq_sum_range (fun j ↦ (a j)⁻¹ - (b j)⁻¹) K
        _ ≤ (a 0)⁻¹ - (b (K - 1))⁻¹ := htelK
        _ ≤ (a 0)⁻¹ := by
            have hb_pos : 0 < b (K - 1) :=
              (lt_of_lt_of_le (half_pos (hf.pos n))
                (ha_pos _ (Nat.sub_lt hK_pos one_pos))).trans (hab_lt _ (Nat.sub_lt hK_pos one_pos))
            linarith [inv_pos.mpr hb_pos]
        _ ≤ (δ n / 2)⁻¹ := inv_anti₀ (half_pos (hf.pos n)) (ha_pos 0 hK_pos)
    rw [hbij]
    refine (mul_le_mul_of_nonneg_left hsum_le (hf.pos n).le).trans_eq ?_
    have hdn := (hf.pos n).ne'
    field_simp [hdn]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

private lemma weighted_hilbertRowSqSum_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (n : ι) :
    δ n * ∑ m : ι, δ m * hilbertKernel f m n ^ 2 ≤ 4 := by
  classical
  have hsplit : ∑ m : ι, δ m * hilbertKernel f m n ^ 2 =
      ∑ m ∈ Finset.univ.filter (fun m ↦ f n < f m), δ m * hilbertKernel f m n ^ 2 +
        ∑ m ∈ Finset.univ.filter (fun m ↦ (-f) n < (-f) m), δ m * hilbertKernel (-f) m n ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hilbertKernel_neg, neg_sq, Pi.neg_apply, neg_lt_neg_iff]
    rcases lt_trichotomy (f n) (f m) with h | h | h
    · simp [h, h.not_gt]
    · obtain rfl := hf.injective h.symm; simp
    · simp [h, h.not_gt]
  rw [hsplit, mul_add]
  linarith [sum_filter_gt_weighted_hilbertKernel_sq_le hf n,
    sum_filter_gt_weighted_hilbertKernel_sq_le hf.neg n]

private lemma abel_inner_bound {M : ℕ} {g y x : ℕ → ℝ} (hg : ∀ r < M, 0 < g r)
    (hy : ∀ r < M, 0 ≤ y r) {n : ℕ} (hn : n < M)
    (hx_eq : ∀ m, n ≤ m → m < M → x m = ∑ j ∈ Finset.Icc n m, g j) :
    ∑ k ∈ Finset.Icc n (M - 1), g k * y k / x k ^ 2 ≤ 2 * maxRightAvg M g y n / g n := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le n) hn
  let P : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc n m, g j * y j
  have hx_pos : ∀ m, n ≤ m → m < M → 0 < x m := fun m hnm hm ↦ by
    rw [hx_eq m hnm hm]
    exact Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hm))
      ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩⟩
  have hP_le : ∀ m, n ≤ m → m < M → P m ≤ maxRightAvg M g y n * x m := fun m hnm hm ↦ by
    rw [hx_eq m hnm hm]; exact sum_mul_le_maxRightAvg_mul_sum hg hnm hm
  have habel : ∀ m, n ≤ m → ∑ k ∈ Finset.Icc n m, g k * y k / x k ^ 2 =
      (∑ k ∈ Finset.Ico n m, P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)) + P m / x m ^ 2 := by
    intro m
    induction m with
    | zero => intro hnm; obtain rfl := Nat.eq_zero_of_le_zero hnm; simp [P]
    | succ m ihm =>
      intro hnm
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp [P]
      · have hIcc : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico n (m + 1) = insert m (Finset.Ico n m) := by
          ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hPm1 : P (m + 1) = P m + g (m + 1) * y (m + 1) := by
          dsimp [P]; rw [hIcc, Finset.sum_insert (by simp)]; ring
        rw [hIcc, Finset.sum_insert (by simp), ihm (by omega), hIco, Finset.sum_insert (by simp),
          hPm1]; ring
  have htel : ∀ m, n ≤ m → ∑ k ∈ Finset.Ico n m, (2 / x k - 2 / x (k + 1)) = 2 / x n - 2 / x m :=
    fun m ↦ by
      induction m with
      | zero => intro hnm; obtain rfl := Nat.eq_zero_of_le_zero hnm; simp
      | succ m ihm =>
        intro hnm
        rcases eq_or_lt_of_le hnm with rfl | hlt
        · simp
        · have hIco : Finset.Ico n (m + 1) = insert m (Finset.Ico n m) := by
            ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ihm (by omega)]; ring
  have hstep : ∀ {a b : ℝ}, 0 < a → a ≤ b → a * (1 / a ^ 2 - 1 / b ^ 2) ≤ 2 / a - 2 / b :=
    fun {a b} ha hab ↦ by
      have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [show a * (1 / a ^ 2 - 1 / b ^ 2) = (b ^ 2 - a ^ 2) / (a * b ^ 2) by
          field_simp [ha.ne', hb.ne'],
        show 2 / a - 2 / b = (2 * b * (b - a)) / (a * b ^ 2) by field_simp [ha.ne', hb.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (b - a)]) (by positivity)
  have hnM : n ≤ M - 1 := Nat.le_sub_one_of_lt hn
  have hM1 : M - 1 < M := Nat.sub_lt hM_pos one_pos
  rw [habel (M - 1) hnM]
  have hsum_Ico : ∑ k ∈ Finset.Ico n (M - 1), P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2) ≤
      maxRightAvg M g y n * (2 / x n - 2 / x (M - 1)) := by
    rw [← htel (M - 1) hnM, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    have hk1 : k + 1 < M := by have := (Finset.mem_Ico.mp hk).2; omega
    have hxk_pos : 0 < x k := hx_pos k hnk (by omega)
    have hxk_le : x k ≤ x (k + 1) := by
      rw [hx_eq k hnk (by omega), hx_eq (k + 1) (by omega) hk1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
        fun j hj _ ↦ (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hk1)).le
    have hinv_nn : 0 ≤ 1 / x k ^ 2 - 1 / x (k + 1) ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hxk_pos 2)
        (pow_le_pow_left₀ hxk_pos.le hxk_le 2))
    calc P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)
        ≤ (maxRightAvg M g y n * x k) * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (hP_le k hnk (by omega)) hinv_nn
      _ = maxRightAvg M g y n * (x k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)) := by ring
      _ ≤ maxRightAvg M g y n * (2 / x k - 2 / x (k + 1)) :=
          mul_le_mul_of_nonneg_left (hstep hxk_pos hxk_le) (maxRightAvg_nonneg hg hy n)
  have hlast : P (M - 1) / x (M - 1) ^ 2 ≤ 2 * maxRightAvg M g y n / x (M - 1) := by
    have hxM := hx_pos (M - 1) hnM hM1
    have hMn_nn := maxRightAvg_nonneg hg hy n
    calc P (M - 1) / x (M - 1) ^ 2
        ≤ (maxRightAvg M g y n * x (M - 1)) / x (M - 1) ^ 2 :=
          div_le_div_of_nonneg_right (hP_le (M - 1) hnM hM1) (sq_nonneg _)
      _ = maxRightAvg M g y n / x (M - 1) := by field_simp [hxM.ne']
      _ ≤ 2 * maxRightAvg M g y n / x (M - 1) := div_le_div_of_nonneg_right (by linarith) hxM.le
  have hxn : x n = g n := by rw [hx_eq n le_rfl hn]; simp
  rw [hxn] at hsum_Ico
  have hring : maxRightAvg M g y n * (2 / g n - 2 / x (M - 1)) +
      2 * maxRightAvg M g y n / x (M - 1) = 2 * maxRightAvg M g y n / g n := by ring
  linarith

private lemma sum_upper_weighted_offDiag_sorted_le {N : ℕ} {e d u : Fin N → ℝ}
    (he : StrictMono e) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (hsep : ∀ i j : Fin N, i ≠ j → max (d i) (d j) ≤ |e i - e j|) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * hilbertKernel e i j ^ 2 * (u i * u j) ≤
      4 * ∑ i : Fin N, u i ^ 2 := by
  classical
  by_cases hN1 : N ≤ 1
  · have hzero : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * hilbertKernel e i j ^ 2 * (u i * u j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have : i < j := he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2; omega
    rw [hzero]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · push Not at hN1
    let M : ℕ := N - 1
    have hM_pos : 0 < M := by omega
    let ef : ℕ → ℝ := fun r ↦ if hr : r < N then e ⟨r, hr⟩ else 0
    let df : ℕ → ℝ := fun r ↦ if hr : r < N then d ⟨r, hr⟩ else 1
    let uf : ℕ → ℝ := fun r ↦ if hr : r < N then u ⟨r, hr⟩ else 0
    let g : ℕ → ℝ := fun r ↦ if r < M then ef (r + 1) - ef r else 1
    let y : ℕ → ℝ := fun r ↦ if r < M then Real.sqrt (df (r + 1)) * uf (r + 1) / g r else 0
    have hdf_pos : ∀ r < N, 0 < df r := fun r hr ↦ by simp only [df, hr, ↓reduceDIte]; exact hd _
    have huf_nn : ∀ r < N, 0 ≤ uf r := fun r hr ↦ by simp only [uf, hr, ↓reduceDIte]; exact hu _
    have hg_pos : ∀ r < M, 0 < g r := fun r hr ↦ by
      have hr0 : r < N := by omega
      have hr1 : r + 1 < N := by omega
      simp only [g, ef, hr, hr0, hr1, ↓reduceIte, ↓reduceDIte]
      exact sub_pos.mpr (he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
    have hy_nn : ∀ r < M, 0 ≤ y r := fun r hr ↦ by
      simp only [y, hr, ↓reduceIte]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (r + 1) (by omega)))
        (hg_pos r hr).le
    have hsep_adj : ∀ r < M, max (df r) (df (r + 1)) ≤ g r := fun r hr ↦ by
      have hr0 : r < N := by omega
      have hr1 : r + 1 < N := by omega
      simp only [g, ef, df, hr, hr0, hr1, ↓reduceIte, ↓reduceDIte]
      have hlt : e ⟨r, hr0⟩ < e ⟨r + 1, hr1⟩ := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hne : (⟨r + 1, hr1⟩ : Fin N) ≠ ⟨r, hr0⟩ :=
        Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hs := hsep _ _ hne
      rwa [abs_of_pos (sub_pos.mpr hlt), max_comm] at hs
    have hsum_g : ∀ n m, n ≤ m → m < M → ∑ j ∈ Finset.Icc n m, g j = ef (m + 1) - ef n := by
      intro n m
      induction m with
      | zero => intro hnm hm; obtain rfl := Nat.eq_zero_of_le_zero hnm; simp [g, hm]
      | succ m ihm =>
        intro hnm hm
        rcases eq_or_lt_of_le hnm with rfl | hlt
        · simp [g, hm]
        · have hIcc : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihm (by omega) (by omega)]
          simp only [g, hm, ↓reduceIte]; ring
    let A : ℕ → ℝ := fun n ↦ df n * Real.sqrt (df n) *
      ∑ k ∈ Finset.Icc n (M - 1), Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2
    have hA_sq : ∀ n ∈ Finset.range M,
        A n ^ 2 ≤ 4 * g n * maxRightAvg M g y n ^ 2 := fun n hn_m ↦ by
      have hn : n < M := Finset.mem_range.mp hn_m
      have hgn_pos := hg_pos n hn
      have hAn_nn : 0 ≤ A n :=
        mul_nonneg (mul_nonneg (hdf_pos n (by omega)).le (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun k hk ↦ div_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (k + 1) (by
              have := (Finset.mem_Icc.mp hk).2; omega))) (sq_nonneg _))
      have hinner : ∑ k ∈ Finset.Icc n (M - 1),
          Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2 ≤
          2 * maxRightAvg M g y n / g n := by
        have heq : ∑ k ∈ Finset.Icc n (M - 1),
            Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2 =
            ∑ k ∈ Finset.Icc n (M - 1), g k * y k / (ef (k + 1) - ef n) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkM : k < M := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2
              (Nat.sub_lt hM_pos one_pos)
            simp only [y, hkM, ↓reduceIte, mul_div_cancel₀ _ (hg_pos k hkM).ne']
        rw [heq]
        exact abel_inner_bound hg_pos hy_nn hn fun m hnm hm ↦ (hsum_g n m hnm hm).symm
      have hdn_g : df n ≤ g n := (le_max_left _ _).trans (hsep_adj n hn)
      have hAn_le : A n ≤ 2 * Real.sqrt (g n) * maxRightAvg M g y n := by
        calc A n
            ≤ (g n * Real.sqrt (g n)) * (2 * maxRightAvg M g y n / g n) :=
              mul_le_mul
                (mul_le_mul hdn_g (Real.sqrt_le_sqrt hdn_g) (Real.sqrt_nonneg _) hgn_pos.le)
                hinner (Finset.sum_nonneg fun k hk ↦ div_nonneg
                  (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (k + 1) (by
                    have := (Finset.mem_Icc.mp hk).2; omega))) (sq_nonneg _))
                (mul_nonneg hgn_pos.le (Real.sqrt_nonneg _))
          _ = 2 * Real.sqrt (g n) * maxRightAvg M g y n := by field_simp [hgn_pos.ne']
      calc A n ^ 2 ≤ (2 * Real.sqrt (g n) * maxRightAvg M g y n) ^ 2 :=
            pow_le_pow_left₀ hAn_nn hAn_le 2
        _ = 4 * g n * maxRightAvg M g y n ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hgn_pos.le]; ring
    have hsum_uf_eq : ∑ r ∈ Finset.range N, uf r ^ 2 = ∑ i : Fin N, u i ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ uf r ^ 2) N]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [uf, i.isLt]
    have hsum_gy2 : ∑ j ∈ Finset.range M, g j * y j ^ 2 ≤ ∑ i : Fin N, u i ^ 2 := by
      calc ∑ j ∈ Finset.range M, g j * y j ^ 2
          ≤ ∑ j ∈ Finset.range M, uf (j + 1) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            have hjM : j < M := Finset.mem_range.mp hj
            have hgj := hg_pos j hjM
            simp only [y, hjM, ↓reduceIte, div_pow, mul_pow,
              Real.sq_sqrt (hdf_pos (j + 1) (by omega)).le]
            rw [show g j * (df (j + 1) * uf (j + 1) ^ 2 / g j ^ 2) =
              (df (j + 1) / g j) * uf (j + 1) ^ 2 by field_simp [hgj.ne']]
            exact mul_le_of_le_one_left (sq_nonneg _)
              ((div_le_one hgj).mpr ((le_max_right _ _).trans (hsep_adj j hjM)))
        _ = ∑ r ∈ Finset.Ico 1 N, uf r ^ 2 := by
            rw [show N = M + 1 by omega]
            exact Finset.sum_bij (fun j _ ↦ j + 1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
                by have := Finset.mem_Ico.mp hr; omega⟩) (fun _ _ ↦ rfl)
        _ ≤ ∑ r ∈ Finset.range N, uf r ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i : Fin N, u i ^ 2 := hsum_uf_eq
    have hlhs_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * hilbertKernel e i j ^ 2 * (u i * u j) =
        ∑ n ∈ Finset.range M, uf n * A n := by
      let G : ℕ → ℝ := fun n ↦ if hn : n < N then
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e ⟨n, hn⟩ < e j),
          d ⟨n, hn⟩ * Real.sqrt (d ⟨n, hn⟩ * d j) *
            hilbertKernel e ⟨n, hn⟩ j ^ 2 * (u ⟨n, hn⟩ * u j) else 0
      have hstep1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
          d i * Real.sqrt (d i * d j) * hilbertKernel e i j ^ 2 * (u i * u j) =
          ∑ n ∈ Finset.range N, G n := by
        rw [← Fin.sum_univ_eq_sum_range G N]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [G, i.isLt]
      rw [hstep1, show N = M + 1 by omega, Finset.sum_range_succ]
      have hlast0 : G M = 0 := by
        have hMN : M < N := by omega
        simp only [G, hMN, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hjlt : M < j.val := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2)
          have hj2 := j.isLt; omega
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun n hn_m ↦ ?_
      have hn : n < M := Finset.mem_range.mp hn_m
      have hnN : n < N := by omega
      simp only [G, hnN, ↓reduceDIte, A, uf, df]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j.val - 1)
        (fun j hj ↦ by
          have hjlt : n < j.val := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2)
          have hj2 := j.isLt
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          have ha' : n < a.val := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp ha).2)
          have hb' : n < b.val := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hb).2)
          exact Fin.ext (by omega))
        (fun k hk ↦ by
          have hnk : n ≤ k := (Finset.mem_Ico.mp (Finset.Icc_subset_Ico_right
            (Nat.sub_lt hM_pos one_pos) hk)).1
          have hk1N : k + 1 < N := by have := (Finset.mem_Icc.mp hk).2; omega
          exact ⟨⟨k + 1, hk1N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            he (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).1))⟩, by simp⟩)
        (fun j hj ↦ by
          have hlt : (⟨n, hnN⟩ : Fin N) < j := he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2
          have hjlt : n < j.val := Fin.mk_lt_mk.mp hlt
          have hj2 := j.isLt
          have hj1 : j.val - 1 + 1 < N := by omega
          have hfin : (⟨j.val - 1 + 1, hj1⟩ : Fin N) = j :=
            Fin.ext (Nat.sub_add_cancel (Nat.one_le_of_lt hjlt))
          simp only [ef, hnN, hj1, ↓reduceDIte, hfin]
          rw [hilbertKernel_of_ne e (Fin.ne_of_lt hlt), Real.sqrt_mul (hd _).le,
            show (e ⟨n, hnN⟩ - e j)⁻¹ ^ 2 = ((e j - e ⟨n, hnN⟩) ^ 2)⁻¹ by
              rw [inv_pow]; congr 1; ring, div_eq_mul_inv]
          ring)
    have hsum_u_le : ∑ n ∈ Finset.range M, uf n ^ 2 ≤ ∑ i : Fin N, u i ^ 2 := by
      rw [← hsum_uf_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ sq_nonneg _
    have hsum_A2 : ∑ n ∈ Finset.range M, A n ^ 2 ≤ 16 * ∑ i : Fin N, u i ^ 2 := by
      calc ∑ n ∈ Finset.range M, A n ^ 2
          ≤ ∑ n ∈ Finset.range M, 4 * g n * maxRightAvg M g y n ^ 2 := Finset.sum_le_sum hA_sq
        _ = 4 * ∑ n ∈ Finset.range M, g n * maxRightAvg M g y n ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * (4 * ∑ j ∈ Finset.range M, g j * y j ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_mul_maxRightAvg_sq_le hg_pos hy_nn) (by norm_num)
        _ ≤ 4 * (4 * ∑ i : Fin N, u i ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_gy2 (by norm_num))
              (by norm_num)
        _ = 16 * ∑ i : Fin N, u i ^ 2 := by ring
    have hcs_sq : (∑ n ∈ Finset.range M, uf n * A n) ^ 2 ≤ (4 * ∑ i : Fin N, u i ^ 2) ^ 2 := by
      calc (∑ n ∈ Finset.range M, uf n * A n) ^ 2
          ≤ (∑ n ∈ Finset.range M, uf n ^ 2) * ∑ n ∈ Finset.range M, A n ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) _ _
        _ ≤ (∑ i : Fin N, u i ^ 2) * (16 * ∑ i : Fin N, u i ^ 2) :=
            mul_le_mul hsum_u_le hsum_A2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (4 * ∑ i : Fin N, u i ^ 2) ^ 2 := by ring
    rw [hlhs_eq]
    exact (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (Real.sqrt_sq (by positivity))

private lemma sum_upper_weighted_offDiag_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) {u : ι → ℝ} (hu : ∀ n, 0 ≤ u n) :
    ∑ n : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ f n < f k),
        δ n * Real.sqrt (δ n * δ k) * hilbertKernel f n k ^ 2 * (u n * u k) ≤
      4 * ∑ n : ι, u n ^ 2 := by
  classical
  set T : Finset ℝ := Finset.univ.image f
  let N : ℕ := T.card
  set e : Fin N ↪o ℝ := T.orderEmbOfFin rfl
  have hmem_T : ∀ i : Fin N, ∃ m : ι, f m = e i := fun i ↦ by
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl i)
    exact ⟨m, hm⟩
  let idx : Fin N → ι := fun i ↦ Classical.choose (hmem_T i)
  have hidx_eq : ∀ i : Fin N, f (idx i) = e i := fun i ↦ Classical.choose_spec (hmem_T i)
  have hidx_bij : Function.Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).mpr ⟨fun i j hij ↦
      e.injective (by rw [← hidx_eq i, ← hidx_eq j, hij]), ?_⟩
    simp [N, T, Finset.card_image_of_injective _ hf.injective]
  let eqv : Fin N ≃ ι := Equiv.ofBijective idx hidx_bij
  have hfe : ∀ i : Fin N, f (eqv i) = e i := hidx_eq
  have hred := sum_upper_weighted_offDiag_sorted_le e.strictMono (fun i ↦ hf.pos (eqv i))
    (fun i ↦ hu (eqv i)) (fun i j hij ↦ by
      simpa only [hfe] using hf.max_le_abs_sub (eqv.injective.ne hij))
  rw [Equiv.sum_comp eqv (fun m ↦ u m ^ 2)] at hred
  refine le_trans (le_of_eq ?_) hred
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hfe]
  by_cases hlt : e i < e j
  · simp only [hlt, ↓reduceIte]
    have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt)
    rw [hilbertKernel_of_ne f (eqv.injective.ne hne), hilbertKernel_of_ne e hne, hfe, hfe]
  · simp [hlt]

private lemma sum_weightedHilbertOp_sq_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (u : ι → ℝ) :
    ∑ m : ι, weightedHilbertOp f δ u m ^ 2 ≤ (3 * Real.pi / 2) ^ 2 * ∑ n : ι, u n ^ 2 := by
  classical
  have hQ_twenty : ∀ v : ι → ℝ,
      ∑ n : ι, δ n * (∑ m : ι, δ m * hilbertKernel f m n ^ 2) * v n ^ 2 +
        ∑ n : ι, ∑ k : ι, (δ n + δ k) * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (v n * v k) ≤ 20 * ∑ n : ι, v n ^ 2 := fun v ↦ by
    let va : ι → ℝ := fun n ↦ |v n|
    have hva_sq : ∑ n : ι, va n ^ 2 = ∑ n : ι, v n ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ sq_abs (v n)
    have h1 : ∑ n : ι, δ n * (∑ m : ι, δ m * hilbertKernel f m n ^ 2) * v n ^ 2 ≤
        4 * ∑ n : ι, v n ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_right (weighted_hilbertRowSqSum_le hf n) (sq_nonneg _)
    have h2_abs : ∑ n : ι, ∑ k : ι, (δ n + δ k) * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (v n * v k) ≤
        ∑ n : ι, ∑ k : ι, (δ n + δ k) * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) :=
      Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ((le_abs_self (v n * v k)).trans_eq (abs_mul (v n) (v k)))
          (mul_nonneg (mul_nonneg (add_nonneg (hf.pos n).le (hf.pos k).le) (Real.sqrt_nonneg _))
            (sq_nonneg _))
    have h2_sym : ∑ n : ι, ∑ k : ι, (δ n + δ k) * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) =
        2 * ∑ n : ι, ∑ k : ι, δ n * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) := by
      have hsplit : ∀ n k : ι, (δ n + δ k) * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) =
          δ n * Real.sqrt (δ n * δ k) * hilbertKernel f n k ^ 2 * (va n * va k) +
            δ k * Real.sqrt (δ n * δ k) * hilbertKernel f n k ^ 2 * (va n * va k) :=
        fun _ _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∑ n : ι, ∑ k : ι, δ k * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) =
          ∑ k : ι, ∑ n : ι, δ k * Real.sqrt (δ k * δ n) *
            hilbertKernel f k n ^ 2 * (va k * va n) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by
          rw [mul_comm (δ n) (δ k), hilbertKernel_swap f n k, neg_sq]; ring
      rw [hswap]; ring
    have h2_tri : ∑ n : ι, ∑ k : ι, δ n * Real.sqrt (δ n * δ k) *
          hilbertKernel f n k ^ 2 * (va n * va k) =
        ∑ n : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ f n < f k),
          δ n * Real.sqrt (δ n * δ k) * hilbertKernel f n k ^ 2 * (va n * va k) +
        ∑ n : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ (-f) n < (-f) k),
          δ n * Real.sqrt (δ n * δ k) * hilbertKernel (-f) n k ^ 2 * (va n * va k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hilbertKernel_neg, neg_sq, Pi.neg_apply, neg_lt_neg_iff]
      rcases lt_trichotomy (f n) (f k) with h | h | h
      · simp [h, h.not_gt]
      · obtain rfl := hf.injective h; simp
      · simp [h, h.not_gt]
    have hva_nn : ∀ n, 0 ≤ va n := fun n ↦ abs_nonneg (v n)
    have hup := sum_upper_weighted_offDiag_le hf hva_nn
    have hlo := sum_upper_weighted_offDiag_le hf.neg hva_nn
    rw [hva_sq] at hup hlo; linarith
  have h20_le : (20 : ℝ) ≤ (3 * Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  exact (norm_sq_weightedHilbertOp_le_of_quad_bound hf.injective (fun n ↦ (hf.pos n).le)
    (by norm_num) hQ_twenty u).trans
    (mul_le_mul_of_nonneg_right h20_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-! ### Weighted Montgomery–Vaughan Hilbert Inequalities ($3\pi / 2$) -/

/-- **Weighted Montgomery–Vaughan Hilbert inequality (complex bilinear form)**: if $f$ is
minimum-spaced by $\delta$ on a finite index type $\iota$, then for all
$z, w : \iota \to \mathbb{C}$,
$$\|\sum_{m, n} z_m w_n K_f(m, n)\| \le \frac{3\pi}{2}
  \left(\sum_m \frac{\|z_m\|^2}{\delta_m}\right)^{1/2}
  \left(\sum_n \frac{\|w_n\|^2}{\delta_n}\right)^{1/2}.$$ -/
theorem norm_sum_weighted_hilbert_complex_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (z w : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, z m * w n * (hilbertKernel f m n : ℂ)‖ ≤
      (3 * Real.pi / 2) * (∑ m : ι, ‖z m‖ ^ 2 / δ m) ^ (1 / 2 : ℝ) *
        (∑ n : ι, ‖w n‖ ^ 2 / δ n) ^ (1 / 2 : ℝ) := by
  let x : ι → ℂ := fun m ↦ z m / (Real.sqrt (δ m) : ℂ)
  let y : ι → ℂ := fun n ↦ w n / (Real.sqrt (δ n) : ℂ)
  let Wy : ι → ℂ := fun m ↦ (Real.sqrt (δ m) : ℂ) *
    hilbertComplexOp f (fun n ↦ (Real.sqrt (δ n) : ℂ) * y n) m
  have hWy_re : ∀ m : ι, (Wy m).re = weightedHilbertOp f δ (fun n ↦ (y n).re) m := fun m ↦ by
    dsimp [Wy, weightedHilbertOp]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_hilbertComplexOp]
    congr 1; exact congr_arg (hilbertOp f · m) (funext fun n ↦ by simp)
  have hWy_im : ∀ m : ι, (Wy m).im = weightedHilbertOp f δ (fun n ↦ (y n).im) m := fun m ↦ by
    dsimp [Wy, weightedHilbertOp]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      im_hilbertComplexOp]
    congr 1; exact congr_arg (hilbertOp f · m) (funext fun n ↦ by simp)
  have hWy_norm_sq : ∑ m : ι, ‖Wy m‖ ^ 2 ≤ (3 * Real.pi / 2) ^ 2 * ∑ n : ι, ‖y n‖ ^ 2 := by
    simp_rw [Complex.sq_norm, Complex.normSq_apply, ← sq, hWy_re, hWy_im,
      Finset.sum_add_distrib, mul_add]
    exact add_le_add (sum_weightedHilbertOp_sq_le hf _) (sum_weightedHilbertOp_sq_le hf _)
  have hx_sq : ∑ m : ι, ‖x m‖ ^ 2 = ∑ m : ι, ‖z m‖ ^ 2 / δ m :=
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp [x]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (hf.pos m).le]
  have hy_sq : ∑ n : ι, ‖y n‖ ^ 2 = ∑ n : ι, ‖w n‖ ^ 2 / δ n :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp [y]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (hf.pos n).le]
  have hsum_eq : ∑ m : ι, ∑ n : ι, z m * w n * (hilbertKernel f m n : ℂ) =
      ∑ m : ι, x m * Wy m := Finset.sum_congr rfl fun m _ ↦ by
    have hsm : (Real.sqrt (δ m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hf.pos m)).ne'
    dsimp [x, y, Wy]
    rw [hilbertComplexOp_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsn : (Real.sqrt (δ n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hf.pos n)).ne'
    field_simp [hsm, hsn]
  have htri : ‖∑ m : ι, x m * Wy m‖ ≤ ∑ m : ι, ‖x m‖ * ‖Wy m‖ :=
    (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  have hAx : 0 ≤ ∑ m : ι, ‖x m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBy : 0 ≤ ∑ n : ι, ‖y n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : (∑ m : ι, ‖x m‖ * ‖Wy m‖) ^ 2 ≤
      ((3 * Real.pi / 2) * Real.sqrt (∑ m : ι, ‖x m‖ ^ 2) *
        Real.sqrt (∑ n : ι, ‖y n‖ ^ 2)) ^ 2 := by
    calc (∑ m : ι, ‖x m‖ * ‖Wy m‖) ^ 2
        ≤ (∑ m : ι, ‖x m‖ ^ 2) * ∑ m : ι, ‖Wy m‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ m : ι, ‖x m‖ ^ 2) * ((3 * Real.pi / 2) ^ 2 * ∑ n : ι, ‖y n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hWy_norm_sq hAx
      _ = ((3 * Real.pi / 2) * Real.sqrt (∑ m : ι, ‖x m‖ ^ 2) *
            Real.sqrt (∑ n : ι, ‖y n‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hAx, Real.sq_sqrt hBy]; ring
  rw [hsum_eq, ← hx_sq, ← hy_sq]
  simp only [← Real.sqrt_eq_rpow]
  have hc_nn : 0 ≤ 3 * Real.pi / 2 := by positivity
  exact htri.trans ((Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Weighted Montgomery–Vaughan Hilbert inequality (complex sesquilinear form)**: if $f$ is
minimum-spaced by $\delta$ on a finite index type $\iota$, then for all
$z, w : \iota \to \mathbb{C}$,
$$\|\sum_{m, n} z_m \overline{w_n} K_f(m, n)\| \le \frac{3\pi}{2}
  \left(\sum_m \frac{\|z_m\|^2}{\delta_m}\right)^{1/2}
  \left(\sum_n \frac{\|w_n\|^2}{\delta_n}\right)^{1/2}.$$ -/
theorem norm_sum_weighted_hilbert_complex_conj_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (z w : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, z m * star (w n) * (hilbertKernel f m n : ℂ)‖ ≤
      (3 * Real.pi / 2) * (∑ m : ι, ‖z m‖ ^ 2 / δ m) ^ (1 / 2 : ℝ) *
        (∑ n : ι, ‖w n‖ ^ 2 / δ n) ^ (1 / 2 : ℝ) := by
  simpa only [norm_star] using norm_sum_weighted_hilbert_complex_le hf z (fun n ↦ star (w n))

/-- **Weighted Montgomery–Vaughan Hilbert inequality (diagonal Hermitian form)**: if $f$ is
minimum-spaced by $\delta$ on a finite index type $\iota$, then for every
$z : \iota \to \mathbb{C}$,
$$\|\sum_{m, n} z_m \overline{z_n} K_f(m, n)\| \le \frac{3\pi}{2}
  \sum_n \frac{\|z_n\|^2}{\delta_n}.$$ -/
theorem norm_sum_weighted_hilbert_complex_self_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (z : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, z m * star (z n) * (hilbertKernel f m n : ℂ)‖ ≤
      (3 * Real.pi / 2) * ∑ n : ι, ‖z n‖ ^ 2 / δ n := by
  have h := norm_sum_weighted_hilbert_complex_conj_le hf z z
  have hnn : 0 ≤ ∑ n : ι, ‖z n‖ ^ 2 / δ n :=
    Finset.sum_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) (hf.pos n).le
  refine h.trans_eq ?_
  rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hnn]

/-- **Weighted Montgomery–Vaughan Hilbert inequality (real bilinear form)**: if $f$ is
minimum-spaced by $\delta$ on a finite index type $\iota$, then for all
$u, v : \iota \to \mathbb{R}$,
$$\left|\sum_{m, n} u_m v_n K_f(m, n)\right| \le \frac{3\pi}{2}
  \left(\sum_m \frac{u_m^2}{\delta_m}\right)^{1/2}
  \left(\sum_n \frac{v_n^2}{\delta_n}\right)^{1/2}.$$ -/
theorem abs_sum_weighted_hilbert_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (u v : ι → ℝ) :
    |∑ m : ι, ∑ n : ι, u m * v n * hilbertKernel f m n| ≤
      (3 * Real.pi / 2) * (∑ m : ι, u m ^ 2 / δ m) ^ (1 / 2 : ℝ) *
        (∑ n : ι, v n ^ 2 / δ n) ^ (1 / 2 : ℝ) := by
  have h := norm_sum_weighted_hilbert_complex_le hf (fun m ↦ (u m : ℂ)) (fun n ↦ (v n : ℂ))
  rw [show (∑ m : ι, ∑ n : ι, (u m : ℂ) * (v n : ℂ) * (hilbertKernel f m n : ℂ)) =
    ((∑ m : ι, ∑ n : ι, u m * v n * hilbertKernel f m n : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-! ### Short-Interval $L^2$ Mean-Value Theorems -/

private lemma intervalIntegral_exp_neg_I_mul_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (-((ω * b : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((ω * a : ℝ) : ℂ) * Complex.I)) / (-(ω : ℂ) * Complex.I) := by
  have hden : -(ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hω)) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (-((ω * x : ℝ) : ℂ) * Complex.I) /
          (-(ω : ℂ) * Complex.I))
        (Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)) t := fun t _ ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ ↦ -((ω * x : ℝ) : ℂ) * Complex.I)
        (-(ω : ℂ) * Complex.I) t := by
      rw [show (fun x : ℝ ↦ -((ω * x : ℝ) : ℂ) * Complex.I) =
        fun x : ℝ ↦ (-(ω : ℂ) * Complex.I) * (x : ℂ) by ext x; push_cast; ring]
      simpa using h0.const_mul (-(ω : ℂ) * Complex.I)
    exact (h1.cexp.div_const (-(ω : ℂ) * Complex.I)).congr_deriv (mul_div_cancel_right₀ _ hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable a b), sub_div]

private lemma exp_neg_I_mul_star (A B : ℂ) (x y t : ℝ) :
    (A * Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I)) *
        star (B * Complex.exp (-((y * t : ℝ) : ℂ) * Complex.I)) =
      A * star B * Complex.exp (-(((x - y) * t : ℝ) : ℂ) * Complex.I) := by
  change (A * Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I)) *
      starRingEnd ℂ (B * Complex.exp (-((y * t : ℝ) : ℂ) * Complex.I)) = _
  rw [map_mul, ← Complex.exp_conj,
    show starRingEnd ℂ (-((y * t : ℝ) : ℂ) * Complex.I) = ((y * t : ℝ) : ℂ) * Complex.I by simp,
    show (A * Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I)) *
      (starRingEnd ℂ B * Complex.exp (((y * t : ℝ) : ℂ) * Complex.I)) =
      A * starRingEnd ℂ B * (Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((y * t : ℝ) : ℂ) * Complex.I)) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Reduction of the short-interval $L^2$ norm of a finite exponential sum to a uniform bound on
the associated time-modulated Hilbert bilinear form. -/
theorem intervalIntegral_norm_expSum_sq_le_of_hilbert {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : Function.Injective f) (b : ι → ℂ) {t₀ D C : ℝ} (hD : 0 ≤ D)
    (hH : ∀ t : ℝ, ‖∑ m : ι, ∑ n : ι,
        (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
          star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)) *
          (hilbertKernel f m n : ℂ)‖ ≤ C) :
    ∫ t in t₀..(t₀ + D), ‖∑ n : ι, b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      D * ∑ n : ι, ‖b n‖ ^ 2 + 2 * C := by
  classical
  let S : ℝ → ℂ := fun t ↦ ∑ n : ι, b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)
  let H : ℝ → ℂ := fun t ↦ ∑ m : ι, ∑ n : ι,
    (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
      star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)) * (hilbertKernel f m n : ℂ)
  have hnorm2 : ∀ t : ℝ, ((‖S t‖ ^ 2 : ℝ) : ℂ) =
      (∑ n : ι, ((‖b n‖ ^ 2 : ℝ) : ℂ)) +
        ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          b p.1 * star (b p.2) * Complex.exp (-(((f p.1 - f p.2) * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have h1 : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * star (S t) := by
      change ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t)
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, show S t = ∑ n : ι, b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I) from rfl,
      star_sum, Finset.sum_mul]
    have hprod : (∑ m : ι, (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
          ∑ n : ι, star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I))) =
        ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
          b p.1 * star (b p.2) *
            Complex.exp (-(((f p.1 - f p.2) * t : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ exp_neg_I_mul_star (b m) (b n) (f m) (f n) t
    rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    congr 1; rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change b n * starRingEnd ℂ (b n) * _ = _; simp [Complex.mul_conj', ← Complex.ofReal_pow]
  have hH_eq : ∀ t : ℝ, H t = ∑ p ∈ (Finset.univ : Finset ι).offDiag,
      b p.1 * star (b p.2) * Complex.exp (-(((f p.1 - f p.2) * t : ℝ) : ℂ) * Complex.I) /
        ((f p.1 : ℂ) - (f p.2 : ℂ)) := fun t ↦ by
    change (∑ m : ι, ∑ n : ι,
      (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
        star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)) *
        (hilbertKernel f m n : ℂ)) = _
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    have hdiag0 : ∑ p ∈ (Finset.univ : Finset ι).diag,
        (b p.1 * Complex.exp (-((f p.1 * t : ℝ) : ℂ) * Complex.I)) *
          star (b p.2 * Complex.exp (-((f p.2 * t : ℝ) : ℂ) * Complex.I)) *
          (hilbertKernel f p.1 p.2 : ℂ) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rw [(Finset.mem_diag.mp hp).2, hilbertKernel_self, Complex.ofReal_zero, mul_zero]
    rw [hdiag0, zero_add]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [exp_neg_I_mul_star, hilbertKernel_of_ne f (Finset.mem_offDiag.mp hp).2.2,
      Complex.ofReal_inv, Complex.ofReal_sub, div_eq_mul_inv]
  have hint_eval : (∫ t in t₀..(t₀ + D), ((‖S t‖ ^ 2 : ℝ) : ℂ)) =
      (D : ℂ) * (∑ n : ι, ((‖b n‖ ^ 2 : ℝ) : ℂ)) + (-Complex.I)⁻¹ * (H (t₀ + D) - H t₀) := by
    simp_rw [hnorm2]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, show t₀ + D - t₀ = D by ring, Complex.real_smul]
    congr 1
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _,
      hH_eq (t₀ + D), hH_eq t₀, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : f p.1 - f p.2 ≠ 0 := sub_ne_zero.mpr (hf.ne (Finset.mem_offDiag.mp hp).2.2)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_I_mul_of_ne_zero hne t₀ (t₀ + D), Complex.ofReal_sub]
    set Δ : ℂ := (f p.1 : ℂ) - (f p.2 : ℂ)
    rw [show -Δ * Complex.I = Δ * (-Complex.I) by ring, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]; ring
  have hint_nn : 0 ≤ ∫ t in t₀..(t₀ + D), ‖S t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hdiag_norm : ‖(D : ℂ) * ∑ n : ι, ((‖b n‖ ^ 2 : ℝ) : ℂ)‖ = D * ∑ n : ι, ‖b n‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hD (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have htri1 := norm_add_le ((D : ℂ) * ∑ n : ι, ((‖b n‖ ^ 2 : ℝ) : ℂ))
    ((-Complex.I)⁻¹ * (H (t₀ + D) - H t₀))
  rw [hdiag_norm, norm_mul, norm_inv, norm_neg, Complex.norm_I, inv_one, one_mul] at htri1
  have htri2 := norm_sub_le (H (t₀ + D)) (H t₀)
  calc ∫ t in t₀..(t₀ + D), ‖S t‖ ^ 2
      = ‖∫ t in t₀..(t₀ + D), ((‖S t‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_of_nonneg hint_nn]
    _ = ‖(D : ℂ) * ∑ n : ι, ((‖b n‖ ^ 2 : ℝ) : ℂ) + (-Complex.I)⁻¹ * (H (t₀ + D) - H t₀)‖ := by
        rw [hint_eval]
    _ ≤ D * ∑ n : ι, ‖b n‖ ^ 2 + 2 * C := by linarith [hH (t₀ + D), hH t₀]

/-- **Weighted short-interval $L^2$ mean-value theorem (finite exponential sum)**: if $f$ is
minimum-spaced by $\delta$ on a finite index type $\iota$, then for any coefficients
$b : \iota \to \mathbb{C}$, any $t_0 \in \mathbb{R}$, and any $D \ge 0$,
$$\int_{t_0}^{t_0 + D} \Bigl\|\sum_{n : \iota} b_n e^{-i f(n) t}\Bigr\|^2\,dt \le
  \sum_{n : \iota} \|b_n\|^2 \Bigl(D + \frac{3\pi}{\delta(n)}\Bigr).$$ -/
theorem intervalIntegral_norm_expSum_sq_le {ι : Type*} [Fintype ι] {f δ : ι → ℝ}
    (hf : IsMinSpacedBy f δ) (b : ι → ℂ) (t₀ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∫ t in t₀..(t₀ + D), ‖∑ n : ι, b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      ∑ n : ι, ‖b n‖ ^ 2 * (D + 3 * Real.pi / δ n) := by
  have hH : ∀ t : ℝ, ‖∑ m : ι, ∑ n : ι,
      (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
        star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)) * (hilbertKernel f m n : ℂ)‖ ≤
      (3 * Real.pi / 2) * ∑ n : ι, ‖b n‖ ^ 2 / δ n := fun t ↦ by
    refine (norm_sum_weighted_hilbert_complex_self_le hf _).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, show -((f n * t : ℝ) : ℂ) * Complex.I = ((-(f n * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (intervalIntegral_norm_expSum_sq_le_of_hilbert hf.injective b hD hH).trans_eq ?_
  rw [Finset.mul_sum, show 2 * ((3 * Real.pi / 2) * ∑ n : ι, ‖b n‖ ^ 2 / δ n) =
    ∑ n : ι, ‖b n‖ ^ 2 * (3 * Real.pi / δ n) by
      rw [← mul_assoc, show 2 * (3 * Real.pi / 2) = 3 * Real.pi by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Weighted Montgomery–Vaughan Hilbert inequality (`minSpacing` form)**: for any injective
sequence $f : \iota \to \mathbb{R}$ on a nontrivial finite index type $\iota$ and any
$z : \iota \to \mathbb{C}$,
$$\|\sum_{m, n} z_m \overline{z_n} K_f(m, n)\| \le \frac{3\pi}{2}
  \sum_n \frac{\|z_n\|^2}{\mathrm{minSpacing}(f, n)}.$$ -/
theorem norm_sum_hilbert_complex_self_le_minSpacing {ι : Type*} [Fintype ι] [Nontrivial ι]
    {f : ι → ℝ} (hf : Function.Injective f) (z : ι → ℂ) :
    ‖∑ m : ι, ∑ n : ι, z m * star (z n) * (hilbertKernel f m n : ℂ)‖ ≤
      (3 * Real.pi / 2) * ∑ n : ι, ‖z n‖ ^ 2 / minSpacing f n :=
  norm_sum_weighted_hilbert_complex_self_le (isMinSpacedBy_minSpacing hf) z

/-- **Short-interval $L^2$ mean-value corollary (`minSpacing` form on $[0, D]$)**: for any
injective sequence $f : \iota \to \mathbb{R}$ on a nontrivial finite index type $\iota$, any
$z : \iota \to \mathbb{C}$, and any $D \ge 0$,
$$\int_0^D \Bigl\|\sum_{n : \iota} z_n e^{-i f(n) t}\Bigr\|^2\,dt \le
  \sum_{n : \iota} \Bigl(D + \frac{3\pi}{\mathrm{minSpacing}(f, n)}\Bigr)\|z_n\|^2.$$ -/
theorem integral_norm_exp_neg_mul_I_sum_sq_le_minSpacing {ι : Type*} [Fintype ι] [Nontrivial ι]
    {f : ι → ℝ} (hf : Function.Injective f) (z : ι → ℂ) {D : ℝ} (hD : 0 ≤ D) :
    ∫ t in (0 : ℝ)..D, ‖∑ n : ι, z n * Complex.exp (-((f n : ℂ) * (t : ℂ) * Complex.I))‖ ^ 2 ≤
      ∑ n : ι, (D + 3 * Real.pi / minSpacing f n) * ‖z n‖ ^ 2 := by
  have h := intervalIntegral_norm_expSum_sq_le (isMinSpacedBy_minSpacing hf) z 0 hD
  rw [zero_add] at h
  have heq : (fun t : ℝ ↦ ‖∑ n : ι, z n * Complex.exp (-((f n : ℂ) * (t : ℂ) * Complex.I))‖ ^ 2) =
      fun t : ℝ ↦ ‖∑ n : ι, z n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    ext t; congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 2; push_cast; ring
  rw [heq]
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)

end AnalyticNumberTheory
