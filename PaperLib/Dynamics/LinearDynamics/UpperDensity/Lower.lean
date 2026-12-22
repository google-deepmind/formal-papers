module

public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lower Natural Density

Further calculus for `Dynamics.lowerNaturalDensity` (defined together with its basic unit-interval
bounds and monotonicity in `PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity`),
complementing `PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic` and
`PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction`: zero-based `[0, n)` boundedness and
coboundedness guards on conditionally complete `ℝ`, equivalence of the one-based `[1, N]` and
zero-based `[0, n)` conventions, complement duality with `Dynamics.upperNaturalDensity`,
finite-perturbation invariance, asymptotic and subsequence bounds, simultaneous strictly monotone
subsequence attainment, translation invariance, superadditivity and intersection laws, and
extremal separation witnesses.

## Main declarations

- `Dynamics.isBoundedUnder_ge_prefixCard_div`,
  `Dynamics.isCoboundedUnder_ge_prefixCard_div`,
  `Dynamics.lowerNaturalDensity_eq_liminf_prefixCard`.
- `Dynamics.lowerNaturalDensity_compl`, `Dynamics.upperNaturalDensity_compl`,
  `Dynamics.lowerNaturalDensity_eq_zero_of_finite`,
  `Dynamics.lowerNaturalDensity_diff_finite`, `Dynamics.lowerNaturalDensity_union_finite`,
  `Dynamics.infinite_of_lowerNaturalDensity_pos`.
- `Dynamics.lowerNaturalDensity_eq_of_tendsto_prefixCardIcc`,
  `Dynamics.lowerNaturalDensity_eq_of_tendsto_prefixCard`,
  `Dynamics.upperNaturalDensity_eq_of_tendsto_prefixCardIcc`,
  `Dynamics.upperNaturalDensity_eq_of_tendsto_prefixCard`,
  `Dynamics.le_lowerNaturalDensity_of_eventually_le_liminf`,
  `Dynamics.le_lowerNaturalDensity_of_eventually_le_const_Icc`,
  `Dynamics.le_lowerNaturalDensity_of_eventually_le_const`,
  `Dynamics.lowerNaturalDensity_le_of_tendsto_subseq_Icc`,
  `Dynamics.lowerNaturalDensity_le_of_tendsto_subseq`,
  `Dynamics.exists_strictMono_pos_tendsto_lowerNaturalDensity_Icc`,
  `Dynamics.exists_strictMono_pos_tendsto_lowerNaturalDensity_both`,
  `Dynamics.exists_strictMono_pos_tendsto_lowerNaturalDensity`,
  `Dynamics.lowerNaturalDensity_preimage_add`.
- `Dynamics.add_sub_one_le_lowerNaturalDensity_inter`,
  `Dynamics.add_le_lowerNaturalDensity_union_of_disjoint`,
  `Dynamics.lowerNaturalDensity_inter_eq_left_of_eq_one`.
- `Dynamics.lowerNaturalDensity_even`,
  `Dynamics.exists_lowerNaturalDensity_eq_zero_and_upperNaturalDensity_eq_one`.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section LowerNaturalDensityBasic

/-- Explicit lower-boundedness guard for `Filter.liminf` of `(prefixCard A n : ℝ) / (n : ℝ)` on
conditionally complete `ℝ`. -/
theorem isBoundedUnder_ge_prefixCard_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, prefixCard_div_nonneg A⟩

/-- Explicit coboundedness guard for `Filter.liminf` of `(prefixCard A n : ℝ) / (n : ℝ)` on
conditionally complete `ℝ`. -/
theorem isCoboundedUnder_ge_prefixCard_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCard_div_le_one A)

private lemma liminf_le_liminf_of_eventually_le_add_tendsto_zero {u v err : ℕ → ℝ}
    (hu : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u)
    (hv_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v)
    (hv_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop v)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ v n + err n) :
    Filter.liminf u Filter.atTop ≤ Filter.liminf v Filter.atTop := by
  calc Filter.liminf u Filter.atTop
      ≤ Filter.liminf (err + v) Filter.atTop :=
        Filter.liminf_le_liminf (hle.mono fun n hn ↦ by dsimp; linarith) hu
          (Filter.isCoboundedUnder_ge_add herr.isBoundedUnder_le hv_cobdd)
    _ ≤ Filter.limsup err Filter.atTop + Filter.liminf v Filter.atTop :=
        liminf_add_le herr.isBoundedUnder_ge herr.isBoundedUnder_le hv_bdd hv_cobdd
    _ = Filter.liminf v Filter.atTop := by rw [herr.limsup_eq, zero_add]

private lemma liminf_div_le_of_le_add_const {a b : ℕ → ℕ} {c : ℕ}
    (ha : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)))
    (hb_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)))
    (hb_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)))
    (hle : ∀ n : ℕ, a n ≤ b n + c) :
    Filter.liminf (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) Filter.atTop := by
  refine liminf_le_liminf_of_eventually_le_add_tendsto_zero ha hb_bdd hb_cobdd
    (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle n) (Nat.cast_nonneg n)

/-- Lower natural density computed on $\{1, \dots, N\}$ coincides with the lower limit of
$|A \cap [0, n)| / n$ as $n \to \infty$. -/
theorem lowerNaturalDensity_eq_liminf_prefixCard (A : Set ℕ) :
    lowerNaturalDensity A =
      Filter.liminf (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop := by
  have herr : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hle₁ : ∀ᶠ N : ℕ in Filter.atTop,
      (prefixCardIcc A N : ℝ) / (N : ℝ) ≤ (prefixCard A N : ℝ) / (N : ℝ) + 1 / (N : ℝ) :=
    Filter.Eventually.of_forall fun N ↦ by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have habs := (abs_le.mp (abs_prefixCard_sub_prefixCardIcc_le_one A N)).1
      linarith
  have hle₂ : ∀ᶠ N : ℕ in Filter.atTop,
      (prefixCard A N : ℝ) / (N : ℝ) ≤ (prefixCardIcc A N : ℝ) / (N : ℝ) + 1 / (N : ℝ) :=
    Filter.Eventually.of_forall fun N ↦ by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have habs := (abs_le.mp (abs_prefixCard_sub_prefixCardIcc_le_one A N)).2
      linarith
  rw [lowerNaturalDensity_def]
  exact le_antisymm
    (liminf_le_liminf_of_eventually_le_add_tendsto_zero (isBoundedUnder_ge_prefixCardIcc_div A)
      (isBoundedUnder_ge_prefixCard_div A) (isCoboundedUnder_ge_prefixCard_div A) herr hle₁)
    (liminf_le_liminf_of_eventually_le_add_tendsto_zero (isBoundedUnder_ge_prefixCard_div A)
      (isBoundedUnder_ge_prefixCardIcc_div A) (isCoboundedUnder_ge_prefixCardIcc_div A) herr hle₂)

end LowerNaturalDensityBasic

section BoundsMonotonicityDuality

/-- Complement duality: $\underline{d}(A^c) = 1 - \overline{d}(A)$. -/
theorem lowerNaturalDensity_compl (A : Set ℕ) :
    lowerNaturalDensity Aᶜ = 1 - upperNaturalDensity A := by
  rw [lowerNaturalDensity_eq_liminf_prefixCard, upperNaturalDensity_eq_limsup_prefixCard]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (prefixCard Aᶜ n : ℝ) / (n : ℝ) = 1 - (prefixCard A n : ℝ) / (n : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : (prefixCard A n : ℝ) + (prefixCard Aᶜ n : ℝ) = (n : ℝ) := by
      exact_mod_cast prefixCard_add_prefixCard_compl A n
    rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsum, div_self hpos.ne']
  rw [Filter.liminf_congr hev]
  exact liminf_const_sub Filter.atTop (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) 1
    (isBoundedUnder_prefixCard_div A) (isCoboundedUnder_prefixCard_div A)

/-- Complement duality: $\overline{d}(A^c) = 1 - \underline{d}(A)$. -/
theorem upperNaturalDensity_compl (A : Set ℕ) :
    upperNaturalDensity Aᶜ = 1 - lowerNaturalDensity A := by
  have h := lowerNaturalDensity_compl Aᶜ
  rw [compl_compl] at h
  linarith

/-- Every finite subset of $\mathbb{N}$ has lower natural density $0$. -/
theorem lowerNaturalDensity_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    lowerNaturalDensity A = 0 :=
  le_antisymm
    ((lowerNaturalDensity_le_upperNaturalDensity A).trans_eq
      (upperNaturalDensity_eq_zero_of_finite hA))
    (lowerNaturalDensity_nonneg A)

/-- Removing a finite subset leaves lower natural density unchanged. -/
theorem lowerNaturalDensity_diff_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    lowerNaturalDensity (A \ F) = lowerNaturalDensity A := by
  have hcompl : (A \ F)ᶜ = Aᶜ ∪ F := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    tauto
  have h1 := upperNaturalDensity_compl (A \ F)
  have h2 := upperNaturalDensity_compl A
  rw [hcompl, upperNaturalDensity_union_finite Aᶜ hF] at h1
  linarith

/-- Taking the union with a finite subset leaves lower natural density unchanged. -/
theorem lowerNaturalDensity_union_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    lowerNaturalDensity (A ∪ F) = lowerNaturalDensity A := by
  have hcompl : (A ∪ F)ᶜ = Aᶜ \ F := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  have h1 := upperNaturalDensity_compl (A ∪ F)
  have h2 := upperNaturalDensity_compl A
  rw [hcompl, upperNaturalDensity_diff_finite Aᶜ hF] at h1
  linarith

/-- Every subset $A \subseteq \mathbb{N}$ with positive lower natural density is infinite. -/
theorem infinite_of_lowerNaturalDensity_pos {A : Set ℕ} (hA : 0 < lowerNaturalDensity A) :
    A.Infinite := fun hfin ↦ hA.ne' (lowerNaturalDensity_eq_zero_of_finite hfin)

end BoundsMonotonicityDuality

section LimitsComparisonsAndShifts

/-- If the one-based prefix ratios $|A \cap \{1, \dots, N\}| / N$ converge to $d$, then
$\underline{d}(A) = d$. -/
theorem lowerNaturalDensity_eq_of_tendsto_prefixCardIcc {A : Set ℕ} {d : ℝ}
    (h : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop (nhds d)) :
    lowerNaturalDensity A = d := by
  rw [lowerNaturalDensity_def]
  exact h.liminf_eq

/-- If the zero-based prefix ratios $|A \cap [0, n)| / n$ converge to $d$, then
$\underline{d}(A) = d$. -/
theorem lowerNaturalDensity_eq_of_tendsto_prefixCard {A : Set ℕ} {d : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop (nhds d)) :
    lowerNaturalDensity A = d := by
  rw [lowerNaturalDensity_eq_liminf_prefixCard]
  exact h.liminf_eq

/-- If the one-based prefix ratios $|A \cap \{1, \dots, N\}| / N$ converge to $d$, then
$\overline{d}(A) = d$. -/
theorem upperNaturalDensity_eq_of_tendsto_prefixCardIcc {A : Set ℕ} {d : ℝ}
    (h : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop (nhds d)) :
    upperNaturalDensity A = d := by
  rw [upperNaturalDensity_def]
  exact h.limsup_eq

/-- If the zero-based prefix ratios $|A \cap [0, n)| / n$ converge to $d$, then
$\overline{d}(A) = d$. -/
theorem upperNaturalDensity_eq_of_tendsto_prefixCard {A : Set ℕ} {d : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop (nhds d)) :
    upperNaturalDensity A = d := by
  rw [upperNaturalDensity_eq_limsup_prefixCard]
  exact h.limsup_eq

/-- Asymptotic lower-bound comparison for `lowerNaturalDensity`: if $u : \mathbb{N} \to \mathbb{R}$
is bounded below along `Filter.atTop` with $c \le \liminf_{N \to \infty} u_N$ and
$u_N \le |A \cap \{1, \dots, N\}| / N$ eventually, then $c \le \underline{d}(A)$. -/
theorem le_lowerNaturalDensity_of_eventually_le_liminf {A : Set ℕ} {u : ℕ → ℝ} {c : ℝ}
    (hu : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u)
    (hlim : c ≤ Filter.liminf u Filter.atTop)
    (hle : ∀ᶠ N : ℕ in Filter.atTop, u N ≤ (prefixCardIcc A N : ℝ) / (N : ℝ)) :
    c ≤ lowerNaturalDensity A :=
  hlim.trans (Filter.liminf_le_liminf hle hu (isCoboundedUnder_ge_prefixCardIcc_div A))

/-- If $c \le |A \cap \{1, \dots, N\}| / N$ for all sufficiently large $N$, then
$c \le \underline{d}(A)$. -/
theorem le_lowerNaturalDensity_of_eventually_le_const_Icc {A : Set ℕ} {c : ℝ}
    (hle : ∀ᶠ N : ℕ in Filter.atTop, c ≤ (prefixCardIcc A N : ℝ) / (N : ℝ)) :
    c ≤ lowerNaturalDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCardIcc_div A) hle

/-- If $c \le |A \cap [0, n)| / n$ for all sufficiently large $n$, then
$c \le \underline{d}(A)$. -/
theorem le_lowerNaturalDensity_of_eventually_le_const {A : Set ℕ} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop, c ≤ (prefixCard A n : ℝ) / (n : ℝ)) :
    c ≤ lowerNaturalDensity A := by
  rw [lowerNaturalDensity_eq_liminf_prefixCard]
  exact Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCard_div A) hle

/-- Subsequence convergence upper bound for `lowerNaturalDensity` via `prefixCardIcc`: if
`seq k → +∞` and $|A \cap \{1, \dots, \mathrm{seq}_k\}| / \mathrm{seq}_k \to c$, then
$\underline{d}(A) \le c$. -/
theorem lowerNaturalDensity_le_of_tendsto_subseq_Icc {A : Set ℕ} {seq : ℕ → ℕ} {c : ℝ}
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hc : Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
      Filter.atTop (nhds c)) :
    lowerNaturalDensity A ≤ c := by
  let u : ℕ → ℝ := fun N ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)
  calc lowerNaturalDensity A = Filter.liminf u Filter.atTop := rfl
    _ ≤ Filter.liminf (u ∘ seq) Filter.atTop :=
        hseq.liminf_le_liminf_comp
          (Filter.isCoboundedUnder_ge_of_le (Filter.map seq Filter.atTop)
            (prefixCardIcc_div_le_one A))
          (isBoundedUnder_ge_prefixCardIcc_div A)
    _ = c := hc.liminf_eq

/-- Subsequence convergence upper bound for `lowerNaturalDensity` via `prefixCard`: if
`seq k → +∞` and $|A \cap [0, \mathrm{seq}_k)| / \mathrm{seq}_k \to c$, then
$\underline{d}(A) \le c$. -/
theorem lowerNaturalDensity_le_of_tendsto_subseq {A : Set ℕ} {seq : ℕ → ℕ} {c : ℝ}
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hc : Filter.Tendsto (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
      Filter.atTop (nhds c)) :
    lowerNaturalDensity A ≤ c := by
  let u : ℕ → ℝ := fun n ↦ (prefixCard A n : ℝ) / (n : ℝ)
  calc lowerNaturalDensity A = Filter.liminf u Filter.atTop :=
        lowerNaturalDensity_eq_liminf_prefixCard A
    _ ≤ Filter.liminf (u ∘ seq) Filter.atTop :=
        hseq.liminf_le_liminf_comp
          (Filter.isCoboundedUnder_ge_of_le (Filter.map seq Filter.atTop)
            (prefixCard_div_le_one A))
          (isBoundedUnder_ge_prefixCard_div A)
    _ = c := hc.liminf_eq

private lemma exists_strictMono_pos_tendsto_liminf {u : ℕ → ℝ}
    (hc : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u)
    (hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ u (seq k)) Filter.atTop
        (nhds (Filter.liminf u Filter.atTop)) := by
  let d : ℝ := Filter.liminf u Filter.atTop
  have hfreq : ∀ k : ℕ, ∃ᶠ N : ℕ in Filter.atTop,
      0 < N ∧ |u N - d| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hf1 : ∃ᶠ N : ℕ in Filter.atTop, u N < d + 1 / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt hc (lt_add_of_pos_right d hpos)
    have he1 : ∀ᶠ N : ℕ in Filter.atTop, d - 1 / ((k : ℝ) + 1) < u N :=
      Filter.eventually_lt_of_lt_liminf (sub_lt_self d hpos) hb
    have he2 : ∀ᶠ N : ℕ in Filter.atTop, 0 < N := Filter.eventually_gt_atTop 0
    exact (hf1.and_eventually (he1.and he2)).mono fun N ⟨h1, h2, h3⟩ ↦
      ⟨h3, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨seq, hmono, hspec⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨seq, hmono, fun k ↦ (hspec k).1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq]
  exact (hspec k).2.trans hk

/-- Every $A \subseteq \mathbb{N}$ admits a strictly increasing sequence $(N_k)_{k \in \mathbb{N}}$
of positive integers along which $|A \cap \{1, \dots, N_k\}| / N_k \to \underline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_lowerNaturalDensity_Icc (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (lowerNaturalDensity A)) :=
  exists_strictMono_pos_tendsto_liminf (isCoboundedUnder_ge_prefixCardIcc_div A)
    (isBoundedUnder_ge_prefixCardIcc_div A)

/-- Every $A \subseteq \mathbb{N}$ admits a single strictly increasing sequence
$(N_k)_{k \in \mathbb{N}}$ of positive integers along which both $|A \cap \{1, \dots, N_k\}| / N_k$
and $|A \cap [0, N_k)| / N_k$ converge to $\underline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_lowerNaturalDensity_both (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (lowerNaturalDensity A)) ∧
      Filter.Tendsto (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (lowerNaturalDensity A)) := by
  obtain ⟨seq, hmono, hpos, hlimIcc⟩ := exists_strictMono_pos_tendsto_lowerNaturalDensity_Icc A
  refine ⟨seq, hmono, hpos, hlimIcc, ?_⟩
  let diff : ℕ → ℝ :=
    fun k ↦ ((prefixCard A (seq k) : ℝ) - (prefixCardIcc A (seq k) : ℝ)) / (seq k : ℝ)
  have hdiff : Filter.Tendsto diff Filter.atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hmono.tendsto_atTop).eventually (gt_mem_nhds hε)
    refine hev.mono fun k hk ↦ ?_
    dsimp only [diff, Function.comp_def] at hk ⊢
    have hdenom : |(seq k : ℝ)| = (seq k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (seq k))
    rw [Real.dist_eq, sub_zero, abs_div, hdenom]
    exact (div_le_div_of_nonneg_right (abs_prefixCard_sub_prefixCardIcc_le_one A (seq k))
      (Nat.cast_nonneg (seq k))).trans_lt hk
  have hsum : Filter.Tendsto
      (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ) + diff k)
      Filter.atTop (nhds (lowerNaturalDensity A)) := by
    simpa only [add_zero] using hlimIcc.add hdiff
  refine hsum.congr fun k ↦ ?_
  dsimp only [diff]
  rw [← add_div, add_sub_cancel]

/-- Every $A \subseteq \mathbb{N}$ admits a strictly increasing sequence $(n_k)_{k \in \mathbb{N}}$
of positive integers along which $|A \cap [0, n_k)| / n_k \to \underline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_lowerNaturalDensity (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (lowerNaturalDensity A)) := by
  obtain ⟨seq, hmono, hpos, _, hlim⟩ := exists_strictMono_pos_tendsto_lowerNaturalDensity_both A
  exact ⟨seq, hmono, hpos, hlim⟩

private lemma prefixCard_le_prefixCard_preimage_add_add (A : Set ℕ) (m n : ℕ) :
    prefixCard A n ≤ prefixCard ((· + m) ⁻¹' A) n + m := by
  have hsub : A ∩ Set.Iio n ⊆
      ((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)) ∪ Set.Iio m := by
    intro k ⟨hkA, hkn⟩
    by_cases hkm : k < m
    · exact Or.inr hkm
    · refine Or.inl ⟨k - m, ⟨?_, lt_of_le_of_lt (Nat.sub_le k m) hkn⟩,
        Nat.sub_add_cancel (Nat.le_of_not_lt hkm)⟩
      rw [Set.mem_preimage, Nat.sub_add_cancel (Nat.le_of_not_lt hkm)]
      exact hkA
  have hfin1 : ((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)).Finite :=
    ((Set.finite_Iio n).subset Set.inter_subset_right).image _
  calc prefixCard A n = (A ∩ Set.Iio n).ncard := prefixCard_def A n
    _ ≤ (((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)) ∪ Set.Iio m).ncard :=
        Set.ncard_le_ncard hsub (hfin1.union (Set.finite_Iio m))
    _ ≤ ((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)).ncard + (Set.Iio m).ncard :=
        Set.ncard_union_le _ _
    _ ≤ prefixCard ((· + m) ⁻¹' A) n + m := by
        have himg : ((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)).ncard =
            prefixCard ((· + m) ⁻¹' A) n := by
          rw [Set.ncard_image_of_injective _ (add_left_injective m), prefixCard_def]
        have hm : (Set.Iio m).ncard = m := by
          rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
        rw [himg, hm]

private lemma prefixCard_preimage_add_le_prefixCard_add (A : Set ℕ) (m n : ℕ) :
    prefixCard ((· + m) ⁻¹' A) n ≤ prefixCard A n + m := by
  have hsub : (fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n) ⊆
      (A ∩ Set.Iio n) ∪ Set.Ico n (n + m) := by
    rintro _ ⟨r, ⟨hrA, hrn⟩, rfl⟩
    by_cases hrm : r + m < n
    · exact Or.inl ⟨hrA, hrm⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hrm, Nat.add_lt_add_right hrn m⟩
  have hfin1 : (A ∩ Set.Iio n).Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  calc prefixCard ((· + m) ⁻¹' A) n
      = ((fun r ↦ r + m) '' (((· + m) ⁻¹' A) ∩ Set.Iio n)).ncard := by
        rw [Set.ncard_image_of_injective _ (add_left_injective m), prefixCard_def]
    _ ≤ ((A ∩ Set.Iio n) ∪ Set.Ico n (n + m)).ncard :=
        Set.ncard_le_ncard hsub (hfin1.union (Set.finite_Ico n (n + m)))
    _ ≤ (A ∩ Set.Iio n).ncard + (Set.Ico n (n + m)).ncard := Set.ncard_union_le _ _
    _ = prefixCard A n + m := by
        have hIco : (Set.Ico n (n + m)).ncard = m := by
          rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]
        rw [prefixCard_def, hIco]

/-- Translating a subset $A \subseteq \mathbb{N}$ by $m \in \mathbb{N}$ leaves its lower natural
density invariant: $\underline{d}(\{n \in \mathbb{N} \mid n + m \in A\}) = \underline{d}(A)$. -/
theorem lowerNaturalDensity_preimage_add (A : Set ℕ) (m : ℕ) :
    lowerNaturalDensity ((· + m) ⁻¹' A) = lowerNaturalDensity A := by
  rw [lowerNaturalDensity_eq_liminf_prefixCard, lowerNaturalDensity_eq_liminf_prefixCard]
  exact le_antisymm
    (liminf_div_le_of_le_add_const (isBoundedUnder_ge_prefixCard_div _)
      (isBoundedUnder_ge_prefixCard_div A) (isCoboundedUnder_ge_prefixCard_div A)
      (prefixCard_preimage_add_le_prefixCard_add A m))
    (liminf_div_le_of_le_add_const (isBoundedUnder_ge_prefixCard_div A)
      (isBoundedUnder_ge_prefixCard_div _) (isCoboundedUnder_ge_prefixCard_div _)
      (prefixCard_le_prefixCard_preimage_add_add A m))

end LimitsComparisonsAndShifts

section SuperadditivityAndIntersections

private lemma prefixCardIcc_union_add_inter (A B : Set ℕ) (N : ℕ) :
    prefixCardIcc (A ∪ B) N + prefixCardIcc (A ∩ B) N =
      prefixCardIcc A N + prefixCardIcc B N := by
  have h1 : (A ∪ B) ∩ Set.Icc 1 N = (A ∩ Set.Icc 1 N) ∪ (B ∩ Set.Icc 1 N) :=
    Set.union_inter_distrib_right A B (Set.Icc 1 N)
  have h2 : (A ∩ B) ∩ Set.Icc 1 N = (A ∩ Set.Icc 1 N) ∩ (B ∩ Set.Icc 1 N) := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have hfinA : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hfinB : (B ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  rw [prefixCardIcc_def, prefixCardIcc_def, prefixCardIcc_def, prefixCardIcc_def, h1, h2]
  exact Set.ncard_union_add_ncard_inter _ _ hfinA hfinB

/-- Superadditivity of lower natural density on intersections:
$\underline{d}(A) + \underline{d}(B) - 1 \le \underline{d}(A \cap B)$. -/
theorem add_sub_one_le_lowerNaturalDensity_inter (A B : Set ℕ) :
    lowerNaturalDensity A + lowerNaturalDensity B - 1 ≤ lowerNaturalDensity (A ∩ B) := by
  let u : ℕ → ℝ := fun N ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)
  let v : ℕ → ℝ := fun N ↦ (prefixCardIcc B N : ℝ) / (N : ℝ)
  let w : ℕ → ℝ := fun N ↦ (prefixCardIcc (A ∩ B) N : ℝ) / (N : ℝ)
  have huv_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (u + v) :=
    Filter.isBoundedUnder_of ⟨0, fun N ↦
      add_nonneg (prefixCardIcc_div_nonneg A N) (prefixCardIcc_div_nonneg B N)⟩
  have huv_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (u + v) :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop fun N ↦ by
      have h1 := prefixCardIcc_div_le_one A N
      have h2 := prefixCardIcc_div_le_one B N
      change u N + v N ≤ 2
      linarith
  have hsub_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N ↦ u N + v N - 1) :=
    Filter.isBoundedUnder_of ⟨-1, fun N ↦ by
      have h1 := prefixCardIcc_div_nonneg A N
      have h2 := prefixCardIcc_div_nonneg B N
      change -1 ≤ u N + v N - 1
      linarith⟩
  have hev : ∀ᶠ N : ℕ in Filter.atTop, u N + v N - 1 ≤ w N := by
    refine (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hnat : prefixCardIcc A N + prefixCardIcc B N ≤ N + prefixCardIcc (A ∩ B) N := by
      have hinc := prefixCardIcc_union_add_inter A B N
      have hle := prefixCardIcc_le (A ∪ B) N
      omega
    have hreal : (prefixCardIcc A N : ℝ) + (prefixCardIcc B N : ℝ) ≤
        (N : ℝ) + (prefixCardIcc (A ∩ B) N : ℝ) := by
      exact_mod_cast hnat
    dsimp only [u, v, w]
    rw [← div_self hpos.ne', ← add_div, ← sub_div, div_le_div_iff_of_pos_right hpos]
    linarith
  calc lowerNaturalDensity A + lowerNaturalDensity B - 1
      = (Filter.liminf u Filter.atTop + Filter.liminf v Filter.atTop) - 1 := rfl
    _ ≤ Filter.liminf (u + v) Filter.atTop - 1 :=
        sub_le_sub_right
          (le_liminf_add (isBoundedUnder_ge_prefixCardIcc_div A)
            (isBoundedUnder_prefixCardIcc_div A) (isBoundedUnder_ge_prefixCardIcc_div B)
            (isCoboundedUnder_ge_prefixCardIcc_div B)) 1
    _ = Filter.liminf (fun N ↦ u N + v N - 1) Filter.atTop :=
        (liminf_sub_const Filter.atTop (u + v) 1 huv_cobdd huv_bdd).symm
    _ ≤ Filter.liminf w Filter.atTop :=
        Filter.liminf_le_liminf hev hsub_bdd (isCoboundedUnder_ge_prefixCardIcc_div (A ∩ B))
    _ = lowerNaturalDensity (A ∩ B) := rfl

/-- Superadditivity of lower natural density on disjoint sets: if `Disjoint A B`, then
$\underline{d}(A) + \underline{d}(B) \le \underline{d}(A \cup B)$. -/
theorem add_le_lowerNaturalDensity_union_of_disjoint {A B : Set ℕ} (h : Disjoint A B) :
    lowerNaturalDensity A + lowerNaturalDensity B ≤ lowerNaturalDensity (A ∪ B) := by
  let u : ℕ → ℝ := fun N ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)
  let v : ℕ → ℝ := fun N ↦ (prefixCardIcc B N : ℝ) / (N : ℝ)
  have hsum_eq : u + v = fun N ↦ (prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ) := by
    funext N
    have hinter : prefixCardIcc (A ∩ B) N = 0 := by
      rw [h.inter_eq, prefixCardIcc_empty]
    have hcard : prefixCardIcc (A ∪ B) N = prefixCardIcc A N + prefixCardIcc B N := by
      have hinc := prefixCardIcc_union_add_inter A B N
      omega
    simp only [Pi.add_apply, u, v, hcard, Nat.cast_add, add_div]
  calc lowerNaturalDensity A + lowerNaturalDensity B
      = Filter.liminf u Filter.atTop + Filter.liminf v Filter.atTop := rfl
    _ ≤ Filter.liminf (u + v) Filter.atTop :=
        le_liminf_add (isBoundedUnder_ge_prefixCardIcc_div A) (isBoundedUnder_prefixCardIcc_div A)
          (isBoundedUnder_ge_prefixCardIcc_div B) (isCoboundedUnder_ge_prefixCardIcc_div B)
    _ = lowerNaturalDensity (A ∪ B) := by rw [hsum_eq, lowerNaturalDensity_def]

/-- Intersecting with a subset of lower natural density $1$ preserves lower natural density. -/
theorem lowerNaturalDensity_inter_eq_left_of_eq_one {A B : Set ℕ} (hB : lowerNaturalDensity B = 1) :
    lowerNaturalDensity (A ∩ B) = lowerNaturalDensity A := by
  refine le_antisymm (lowerNaturalDensity_mono Set.inter_subset_left) ?_
  have h := add_sub_one_le_lowerNaturalDensity_inter A B
  rw [hB] at h
  linarith

end SuperadditivityAndIntersections

section NontrivialWitnesses

private lemma prefixCardIcc_even (N : ℕ) :
    prefixCardIcc {n : ℕ | Even n} N = N / 2 := by
  have himg : {n : ℕ | Even n} ∩ Set.Icc 1 N = (fun m : ℕ ↦ 2 * m) '' Set.Icc 1 (N / 2) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, even_iff_exists_two_mul, Set.mem_Icc,
      Set.mem_image]
    constructor
    · rintro ⟨⟨m, rfl⟩, hn1, hnN⟩
      exact ⟨m, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      exact ⟨⟨m, rfl⟩, by omega, by omega⟩
  rw [prefixCardIcc_def, himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ by omega),
    ← Set.univ_inter (Set.Icc 1 (N / 2)), ← prefixCardIcc_def, prefixCardIcc_univ]

/-- Intermediate `[Nontrivial]` witness: the set of even natural numbers has lower natural density
$1 / 2$. -/
theorem lowerNaturalDensity_even : lowerNaturalDensity {n : ℕ | Even n} = 1 / 2 := by
  refine lowerNaturalDensity_eq_of_tendsto_prefixCardIcc (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (N : ℝ) < ε :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_ge_atTop 1, hev1] with N hN hNε
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
  have h2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
  rw [prefixCardIcc_even, Real.dist_eq]
  have hupper : ((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 ≤ 0 := by
    have hle : ((N / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith
  have hlower : -(1 / (N : ℝ)) ≤ ((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 := by
    have hge : (1 : ℝ) / 2 ≤ (((N / 2 : ℕ) : ℝ) + 1) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    rw [add_div] at hge
    linarith
  exact abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg hNε) hlower, lt_of_le_of_lt hupper hε⟩

/-- Separation `[Nontrivial]` witness: there exists a subset $A \subseteq \mathbb{N}$ satisfying
$\underline{d}(A) = 0$ and $\overline{d}(A) = 1$. -/
theorem exists_lowerNaturalDensity_eq_zero_and_upperNaturalDensity_eq_one :
    ∃ A : Set ℕ, lowerNaturalDensity A = 0 ∧ upperNaturalDensity A = 1 := by
  let B : ℕ → ℕ := fun m ↦ 2 ^ (2 ^ m)
  let A : Set ℕ := ⋃ k : ℕ, Set.Ioc (B (2 * k)) (B (2 * k + 1))
  have hB_mono : StrictMono B :=
    fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two h)
  have hB_pos : ∀ m : ℕ, 0 < B m := fun m ↦ Nat.pow_pos (by norm_num)
  have hB_sq : ∀ m : ℕ, B (m + 1) = (B m) ^ 2 := fun m ↦ by
    dsimp only [B]
    rw [pow_succ, pow_mul]
  have hB_inv_tendsto : Filter.Tendsto (fun m : ℕ ↦ 1 / (B m : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hB_mono.tendsto_atTop
  refine ⟨A, le_antisymm ?_ (lowerNaturalDensity_nonneg A),
    le_antisymm (upperNaturalDensity_le_one A) ?_⟩
  · have hsub0 : ∀ k : ℕ, A ∩ Set.Icc 1 (B (2 * k + 2)) ⊆ Set.Icc 1 (B (2 * k + 1)) := by
      rintro k n ⟨hnA, hn1, hn_le⟩
      refine ⟨hn1, ?_⟩
      obtain ⟨j, hjn⟩ := Set.mem_iUnion.mp hnA
      have hjk : j ≤ k := by
        by_contra hlt
        have hle : 2 * k + 2 ≤ 2 * j := by omega
        have hB_le : B (2 * k + 2) ≤ B (2 * j) := hB_mono.monotone hle
        exact absurd (lt_of_le_of_lt hB_le hjn.1) (not_lt.mpr hn_le)
      exact le_trans hjn.2 (hB_mono.monotone (by omega))
    have hlim0 : Filter.Tendsto
        (fun k : ℕ ↦ (prefixCardIcc A (B (2 * k + 2)) : ℝ) / (B (2 * k + 2) : ℝ))
        Filter.atTop (nhds 0) := by
      have h2k1 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
        StrictMono.tendsto_atTop fun _ _ h ↦ by omega
      refine squeeze_zero (fun k ↦ prefixCardIcc_div_nonneg A (B (2 * k + 2))) (fun k ↦ ?_)
        (hB_inv_tendsto.comp h2k1)
      have hcard : prefixCardIcc A (B (2 * k + 2)) ≤ B (2 * k + 1) := by
        calc prefixCardIcc A (B (2 * k + 2))
            = (A ∩ Set.Icc 1 (B (2 * k + 2))).ncard := prefixCardIcc_def A _
          _ ≤ (Set.Icc 1 (B (2 * k + 1))).ncard :=
              Set.ncard_le_ncard (hsub0 k) (Set.finite_Icc 1 (B (2 * k + 1)))
          _ = B (2 * k + 1) := by
              rw [← Set.univ_inter (Set.Icc 1 (B (2 * k + 1))), ← prefixCardIcc_def,
                prefixCardIcc_univ]
      have hpos : (0 : ℝ) < B (2 * k + 2) := Nat.cast_pos.mpr (hB_pos _)
      have hC_pos : (B (2 * k + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hB_pos _)).ne'
      have hsq : (B (2 * k + 2) : ℝ) = (B (2 * k + 1) : ℝ) * (B (2 * k + 1) : ℝ) := by
        rw [hB_sq (2 * k + 1), sq, Nat.cast_mul]
      calc (prefixCardIcc A (B (2 * k + 2)) : ℝ) / (B (2 * k + 2) : ℝ)
          ≤ (B (2 * k + 1) : ℝ) / (B (2 * k + 2) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hpos.le
        _ = 1 / (B (2 * k + 1) : ℝ) := by
            rw [hsq]
            field_simp [hC_pos]
    have h2k2 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 2) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ by omega
    exact lowerNaturalDensity_le_of_tendsto_subseq_Icc (hB_mono.tendsto_atTop.comp h2k2) hlim0
  · have h2k : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ by omega
    have h2k1 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ by omega
    have hlim1 : Filter.Tendsto
        (fun k : ℕ ↦ (prefixCardIcc A (B (2 * k + 1)) : ℝ) / (B (2 * k + 1) : ℝ))
        Filter.atTop (nhds 1) := by
      have hlow : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / (B (2 * k) : ℝ)) Filter.atTop (nhds 1) := by
        simpa only [sub_zero, Function.comp_def] using
          tendsto_const_nhds.sub (hB_inv_tendsto.comp h2k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_)
        (fun k ↦ prefixCardIcc_div_le_one A (B (2 * k + 1)))
      have hsub1 : Set.Ioc (B (2 * k)) (B (2 * k + 1)) ⊆ A ∩ Set.Icc 1 (B (2 * k + 1)) :=
        fun n ⟨h1, h2⟩ ↦ ⟨Set.mem_iUnion.mpr ⟨k, h1, h2⟩,
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩
      have hcard : B (2 * k + 1) - B (2 * k) ≤ prefixCardIcc A (B (2 * k + 1)) := by
        calc B (2 * k + 1) - B (2 * k)
            = (Set.Ioc (B (2 * k)) (B (2 * k + 1))).ncard := by
              rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
          _ ≤ (A ∩ Set.Icc 1 (B (2 * k + 1))).ncard :=
              Set.ncard_le_ncard hsub1 ((Set.finite_Icc 1 (B (2 * k + 1))).subset
                Set.inter_subset_right)
          _ = prefixCardIcc A (B (2 * k + 1)) := (prefixCardIcc_def A _).symm
      have hpos : (0 : ℝ) < B (2 * k + 1) := Nat.cast_pos.mpr (hB_pos _)
      have hB_ne : (B (2 * k) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hB_pos _)).ne'
      have hnat : B (2 * k + 1) ≤ prefixCardIcc A (B (2 * k + 1)) + B (2 * k) := by omega
      have hreal : (B (2 * k + 1) : ℝ) - (B (2 * k) : ℝ) ≤
          (prefixCardIcc A (B (2 * k + 1)) : ℝ) := by
        have hcast : (B (2 * k + 1) : ℝ) ≤
            (prefixCardIcc A (B (2 * k + 1)) : ℝ) + (B (2 * k) : ℝ) := by exact_mod_cast hnat
        linarith
      have hsq : (B (2 * k + 1) : ℝ) = (B (2 * k) : ℝ) * (B (2 * k) : ℝ) := by
        rw [hB_sq (2 * k), sq, Nat.cast_mul]
      have hdiv_eq : 1 - 1 / (B (2 * k) : ℝ) =
          ((B (2 * k + 1) : ℝ) - (B (2 * k) : ℝ)) / (B (2 * k + 1) : ℝ) := by
        rw [hsq]
        field_simp [hB_ne]
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right hreal hpos.le
    exact le_upperNaturalDensity_of_le_liminf_subseq_Icc
      (hB_mono.tendsto_atTop.comp h2k1) hlim1.liminf_eq.ge

end NontrivialWitnesses

end Dynamics
