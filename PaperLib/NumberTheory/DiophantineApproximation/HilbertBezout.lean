module
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Veronese
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.KrullDimension.FiniteType
/-!
# Graded Hilbert–Serre Polynomials and Effective Bézout Decomposition

This module proves the graded prime filtration, the Hilbert–Serre polynomial theorem in the integer
binomial basis, equality of Krull dimension and Hilbert dimension plus one for relevant homogeneous
prime ideals in $K[X_0, \dots, X_{M-1}]$, and an effective graded Bézout decomposition for slicing
a relevant homogeneous prime ideal by a non-contained homogeneous form.

## Main declarations

- `MvPolynomial.IsEventuallyBinomCombo`, `MvPolynomial.isEventuallyBinomCombo_hilbertFunction`:
  every homogeneous ideal $J \subseteq K[X_0, \dots, X_{M-1}]$ has a Hilbert function that is
  eventually a $\mathbb{Z}$-linear combination of binomial coefficients $\binom{t}{k}$.
- `MvPolynomial.exists_graded_prime_filtration`:
  graded prime filtration of $S / J$ with additive shifted Hilbert functions and product
  containment.
- `MvPolynomial.exists_hasHilbertDimDeg_of_relevant_prime`:
  every relevant homogeneous prime ideal $Q \subseteq K[X_0, \dots, X_{M-1}]$ admits an asymptotic
  Hilbert dimension $m$ and positive integer projective degree $\mathrm{deg} \ge 1$.
- `MvPolynomial.ringKrullDim_quotient_eq_hilbertDim_add_one`:
  for every relevant homogeneous prime ideal $Q$ with `HasHilbertDimDeg Q m deg`,
  `ringKrullDim (MvPolynomial (Fin M) K ⧸ Q) = (m + 1 : ℕ)`.
- `MvPolynomial.exists_minimalPrimes_bezout_decomp`:
  for a relevant homogeneous prime ideal $I$ with `HasHilbertDimDeg I n deg` ($n \ge 1$) and a
  homogeneous polynomial $F \in S_D \setminus I$ ($D \ge 1$), every minimal prime $P$ of
  $I \sqcup (F)$ is homogeneous, relevant, and of Hilbert dimension $n - 1$, their degrees sum to
  at most $\mathrm{deg} \cdot D$, and their zero loci cover $V(I) \cap V(F)$.
-/
public section

open Filter Topology MvPolynomial
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### Part 1: Binomial-basis Hilbert polynomials and asymptotics -/

section BinomialPolynomials

/-- A sequence `f : ℕ → ℕ` is eventually a `ℤ`-linear combination of binomial coefficients
`t.choose k`. -/
def IsEventuallyBinomCombo (f : ℕ → ℕ) : Prop :=
  ∃ (m t₀ : ℕ) (c : ℕ → ℤ),
    ∀ t : ℕ, t₀ ≤ t → (f t : ℤ) = ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ)

/-- Unfolding equation for `MvPolynomial.IsEventuallyBinomCombo`. -/
theorem isEventuallyBinomCombo_def (f : ℕ → ℕ) :
    IsEventuallyBinomCombo f =
      (∃ (m t₀ : ℕ) (c : ℕ → ℤ),
        ∀ t : ℕ, t₀ ≤ t →
          (f t : ℤ) = ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ)) := by rfl

private lemma isEventuallyBinomCombo_of_eventually_zero {f : ℕ → ℕ} {t₀ : ℕ}
    (hf : ∀ t, t₀ ≤ t → f t = 0) : IsEventuallyBinomCombo f :=
  ⟨0, t₀, fun _ ↦ 0, fun t ht ↦ by simp [hf t ht]⟩

private lemma isEventuallyBinomCombo_add {f g : ℕ → ℕ}
    (hf : IsEventuallyBinomCombo f) (hg : IsEventuallyBinomCombo g) :
    IsEventuallyBinomCombo (fun t ↦ f t + g t) := by
  rcases hf with ⟨m₁, t₁, c₁, hf⟩
  rcases hg with ⟨m₂, t₂, c₂, hg⟩
  let m := max m₁ m₂
  let c : ℕ → ℤ := fun k ↦ (if k ≤ m₁ then c₁ k else 0) + (if k ≤ m₂ then c₂ k else 0)
  refine ⟨m, max t₁ t₂, c, fun t ht ↦ ?_⟩
  have hext (m' : ℕ) (hm' : m' ≤ m) (c' : ℕ → ℤ) :
      ∑ k ∈ Finset.range (m + 1), (if k ≤ m' then c' k else 0) * (t.choose k : ℤ) =
        ∑ k ∈ Finset.range (m' + 1), c' k * (t.choose k : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm'))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hk']
    · intro k _ hk'
      have hnot : ¬ k ≤ m' := fun h ↦ hk' (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hnot]
  rw [Nat.cast_add, hf t (le_trans (le_max_left _ _) ht), hg t (le_trans (le_max_right _ _) ht)]
  simp only [c, add_mul, Finset.sum_add_distrib]
  rw [hext m₁ (le_max_left _ _) c₁, hext m₂ (le_max_right _ _) c₂]

private lemma choose_pred_eq_alt_sum {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ((t - 1).choose k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (t.choose j : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpas : t.choose (k + 1) = (t - 1).choose k + (t - 1).choose (k + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, Nat.choose_succ_succ]
    have hsub : ((t - 1).choose (k + 1) : ℤ) =
        (t.choose (k + 1) : ℤ) - ((t - 1).choose k : ℤ) := by omega
    rw [hsub, ih, Finset.sum_range_succ (fun j ↦ (-1 : ℤ) ^ (k + 1 - j) * (t.choose j : ℤ)) (k + 1),
      Nat.sub_self, pow_zero, one_mul, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring

private lemma isEventuallyBinomCombo_shift_one {f : ℕ → ℕ} (hf : IsEventuallyBinomCombo f) :
    IsEventuallyBinomCombo (fun t ↦ if 1 ≤ t then f (t - 1) else 0) := by
  rcases hf with ⟨m, t₀, c, hf⟩
  let c' : ℕ → ℤ := fun j ↦
    ∑ k ∈ Finset.range (m + 1), if j ≤ k then c k * (-1 : ℤ) ^ (k - j) else 0
  refine ⟨m, t₀ + 1, c', fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := by omega
  simp only [ht1, ↓reduceIte]
  rw [hf (t - 1) (by omega)]
  have h1 : ∑ k ∈ Finset.range (m + 1), c k * ((t - 1).choose k : ℤ) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        (if j ≤ k then c k * (-1 : ℤ) ^ (k - j) else 0) * (t.choose j : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [choose_pred_eq_alt_sum ht1 k, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hjk, mul_assoc]
    · intro j _ hj'
      have hnot : ¬ j ≤ k := fun h ↦ hj' (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hnot]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]

private lemma isEventuallyBinomCombo_shift {f : ℕ → ℕ} (a : ℕ)
    (hf : IsEventuallyBinomCombo f) :
    IsEventuallyBinomCombo (fun t ↦ if a ≤ t then f (t - a) else 0) := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    obtain ⟨m, t₀, c, hc⟩ := isEventuallyBinomCombo_shift_one ih
    refine ⟨m, t₀, c, fun t ht ↦ ?_⟩
    have hfun : (if a + 1 ≤ t then f (t - (a + 1)) else 0) =
        (if 1 ≤ t then if a ≤ t - 1 then f (t - 1 - a) else 0 else 0) := by
      by_cases h1 : a + 1 ≤ t
      · have h2 : 1 ≤ t := by omega
        have h3 : a ≤ t - 1 := by omega
        have hsub : t - (a + 1) = t - 1 - a := by omega
        simp [h1, h2, h3, hsub]
      · by_cases h2 : 1 ≤ t
        · have h3 : ¬ a ≤ t - 1 := by omega
          simp [h1, h2, h3]
        · simp [h1, h2]
    dsimp only
    rw [hfun]
    exact hc t ht

private lemma isEventuallyBinomCombo_of_diff {f : ℕ → ℕ}
    (hmono : ∀ t, 1 ≤ t → f (t - 1) ≤ f t)
    (hdiff : IsEventuallyBinomCombo (fun t ↦ if 1 ≤ t then f t - f (t - 1) else 0)) :
    IsEventuallyBinomCombo f := by
  rcases hdiff with ⟨m, t₀, c, hc⟩
  let t₁ := max t₀ 1
  let g : ℕ → ℤ := fun t ↦ ∑ k ∈ Finset.range (m + 1), c k * ((t + 1).choose (k + 1) : ℤ)
  have hg_diff : ∀ t, t₁ ≤ t → g t - g (t - 1) = (f t : ℤ) - (f (t - 1) : ℤ) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
    have hft : ((if 1 ≤ t then f t - f (t - 1) else 0 : ℕ) : ℤ) =
        (f t : ℤ) - (f (t - 1) : ℤ) := by
      simp only [ht1, ↓reduceIte]
      exact Nat.cast_sub (hmono t ht1)
    rw [← hft, hc t ht0]
    simp only [g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub]
    congr 1
    have hpas : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) :=
      Nat.choose_succ_succ t k
    rw [show t - 1 + 1 = t by omega]
    omega
  let C : ℤ := (f t₁ : ℤ) - g t₁
  have hfg : ∀ t, t₁ ≤ t → (f t : ℤ) = g t + C := by
    intro t ht
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction r with
    | zero => simp [C]
    | succ r ih =>
      have hstep := hg_diff (t₁ + r + 1) (by omega)
      have hpred : t₁ + r + 1 - 1 = t₁ + r := by omega
      rw [hpred] at hstep
      have hr : t₁ + (r + 1) = t₁ + r + 1 := by omega
      rw [hr]
      linarith [ih (by omega)]
  let d : ℕ → ℤ := fun j ↦
    (if j = 0 then C else 0) + (if j ≤ m then c j else 0) + (if 1 ≤ j then c (j - 1) else 0)
  refine ⟨m + 1, t₁, d, fun t ht ↦ ?_⟩
  rw [hfg t ht]
  have hg_expand : g t =
      (∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ)) +
        (∑ k ∈ Finset.range (m + 1), c k * (t.choose (k + 1) : ℤ)) := by
    simp only [g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]
  rw [hg_expand]
  simp only [d, add_mul, Finset.sum_add_distrib]
  have hterm0 : ∑ j ∈ Finset.range (m + 2), (if j = 0 then C else 0) * (t.choose j : ℤ) = C := by
    rw [Finset.sum_range_succ']
    simp
  have hterm1 : ∑ j ∈ Finset.range (m + 2),
      (if j ≤ m then c j else 0) * (t.choose j : ℤ) =
      ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ) := by
    rw [Finset.sum_range_succ]
    have hlast : ¬ (m + 1 ≤ m) := by omega
    simp only [hlast, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hkm]
  have hterm2 : ∑ j ∈ Finset.range (m + 2),
      (if 1 ≤ j then c (j - 1) else 0) * (t.choose j : ℤ) =
      ∑ k ∈ Finset.range (m + 1), c k * (t.choose (k + 1) : ℤ) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hterm0, hterm1, hterm2]
  ring

private lemma tendsto_choose_shift_mul_factorial_div_pow (m a b : ℕ) :
    Tendsto (fun t : ℕ ↦ (((t + a - b).choose m : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m)
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun t : ℕ ↦
      ∏ j ∈ Finset.range m, (1 + ((a : ℝ) - (b : ℝ) - (j : ℝ)) * (t : ℝ)⁻¹))
      atTop (𝓝 (∏ _j ∈ Finset.range m, (1 : ℝ))) :=
    tendsto_finsetProd _ fun j _ ↦ by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hev : (fun t : ℕ ↦
        ∏ j ∈ Finset.range m, (1 + ((a : ℝ) - (b : ℝ) - (j : ℝ)) * (t : ℝ)⁻¹)) =ᶠ[atTop]
      (fun t : ℕ ↦ (((t + a - b).choose m : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop (b + m + 1)] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc : (((t + a - b).choose m : ℝ) * (m.factorial : ℝ)) =
        ((t + a - b).descFactorial m : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have hdesc_prod : ((t + a - b).descFactorial m : ℝ) =
        ∏ j ∈ Finset.range m, ((t : ℝ) + (a : ℝ) - (b : ℝ) - (j : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : j ≤ t + a - b), Nat.cast_sub (by omega : b ≤ t + a),
        Nat.cast_add]
    rw [hdesc, hdesc_prod, show (t : ℝ) ^ m = ∏ _j ∈ Finset.range m, (t : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [ht0]; ring
  simpa using hprod.congr' hev

private lemma tendsto_choose_shift_mul_factorial_div_pow_zero {k m : ℕ} (hkm : k < m) (a b : ℕ) :
    Tendsto (fun t : ℕ ↦ (((t + a - b).choose k : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m)
      atTop (𝓝 0) := by
  have hk1 := tendsto_choose_shift_mul_factorial_div_pow k a b
  have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (m - k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  have hprod := (hk1.mul_const ((m.factorial : ℝ) / (k.factorial : ℝ))).mul hinv
  have hev : (fun t : ℕ ↦
      ((((t + a - b).choose k : ℝ) * (k.factorial : ℝ)) / (t : ℝ) ^ k) *
        ((m.factorial : ℝ) / (k.factorial : ℝ)) * ((t : ℝ) ^ (m - k))⁻¹) =ᶠ[atTop]
      (fun t : ℕ ↦ (((t + a - b).choose k : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show (t : ℝ) ^ m = (t : ℝ) ^ k * (t : ℝ) ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le hkm.le]]
    field_simp [ht0, hfk]
  simpa using hprod.congr' hev

private lemma exists_dim_deg_of_isEventuallyBinomCombo {f : ℕ → ℕ}
    (hf : IsEventuallyBinomCombo f) (hne : ∀ t₀, ∃ t, t₀ ≤ t ∧ f t ≠ 0) :
    ∃ (m deg : ℕ), 1 ≤ deg ∧
      Tendsto (fun t : ℕ ↦ (f t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m) atTop (𝓝 (deg : ℝ)) ∧
      ∃ (t₀ : ℕ) (c : ℕ → ℤ), c m = (deg : ℤ) ∧
        ∀ t : ℕ, t₀ ≤ t → (f t : ℤ) = ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ) := by
  classical
  rcases hf with ⟨M, t₀, c, hc⟩
  let S : Finset ℕ := (Finset.range (M + 1)).filter fun k ↦ c k ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨t, ht, hft⟩ := hne t₀
    have h0 : (f t : ℤ) = 0 := by
      rw [hc t ht]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hck : c k = 0 := by
        by_contra hne0
        have : k ∈ S := Finset.mem_filter.mpr ⟨hk, hne0⟩
        rw [hempty] at this
        exact Finset.notMem_empty k this
      simp [hck]
    exact hft (Int.ofNat_eq_zero.mp h0)
  let m : ℕ := S.max' hS
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_le_M : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hc' : ∀ t, t₀ ≤ t → (f t : ℤ) = ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ) := by
    intro t ht
    rw [hc t ht]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm_le_M)) fun k hkM hkm ↦ ?_
    have hgt : m < k := by
      have : ¬ k < m + 1 := by simpa [Finset.mem_range] using hkm
      omega
    have hc0 : c k = 0 := by
      by_contra hne0
      exact not_lt_of_ge (Finset.le_max' S k (Finset.mem_filter.mpr ⟨hkM, hne0⟩)) hgt
    simp [hc0]
  have hlim : Tendsto (fun t : ℕ ↦ (f t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m)
      atTop (𝓝 (c m : ℝ)) := by
    have hsum : Tendsto (fun t : ℕ ↦
        ∑ k ∈ Finset.range (m + 1),
          (c k : ℝ) * (((t.choose k : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m))
        atTop (𝓝 (∑ k ∈ Finset.range (m + 1), (c k : ℝ) * (if k = m then (1 : ℝ) else 0))) := by
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      by_cases hkm : k = m
      · subst hkm
        simpa using tendsto_const_nhds.mul (tendsto_choose_shift_mul_factorial_div_pow m 0 0)
      · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkm
        simpa [hkm] using
          tendsto_const_nhds.mul (tendsto_choose_shift_mul_factorial_div_pow_zero hlt 0 0)
    have hev : (fun t : ℕ ↦
        ∑ k ∈ Finset.range (m + 1),
          (c k : ℝ) * (((t.choose k : ℝ) * (m.factorial : ℝ)) / (t : ℝ) ^ m)) =ᶠ[atTop]
        (fun t : ℕ ↦ (f t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hft_r : (f t : ℝ) = ∑ k ∈ Finset.range (m + 1), (c k : ℝ) * (t.choose k : ℝ) := by
        have hcast := congrArg (Int.cast : ℤ → ℝ) (hc' t ht)
        simpa using hcast
      rw [hft_r, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have htarget : (∑ k ∈ Finset.range (m + 1), (c k : ℝ) * (if k = m then (1 : ℝ) else 0)) =
        (c m : ℝ) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    rw [htarget] at hsum
    exact hsum.congr' hev
  have hnonneg : (0 : ℝ) ≤ (c m : ℝ) := ge_of_tendsto' hlim fun _ ↦ by positivity
  have hpos_int : 0 < c m := by
    have hnn : (0 : ℤ) ≤ c m := by exact_mod_cast hnonneg
    omega
  let deg : ℕ := (c m).toNat
  have hdeg_cast : (deg : ℤ) = c m := Int.toNat_of_nonneg hpos_int.le
  have hdeg_real : (deg : ℝ) = (c m : ℝ) := by exact_mod_cast hdeg_cast
  exact ⟨m, deg, by omega, hdeg_real ▸ hlim, t₀, c, hdeg_cast.symm, hc'⟩

private lemma choose_sub_choose_eq_sum (k t D : ℕ) (hD : D ≤ t) (hk : 1 ≤ k) :
    t.choose k - (t - D).choose k = ∑ j ∈ Finset.range D, (t - D + j).choose (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  induction D with
  | zero => simp
  | succ D ih =>
    have hD' : D ≤ t := by omega
    rw [Finset.sum_range_succ']
    have hstep : (t - D).choose (r + 1) =
        (t - (D + 1)).choose r + (t - (D + 1)).choose (r + 1) := by
      rw [show t - D = (t - (D + 1)) + 1 by omega, Nat.choose_succ_succ]
    have hle1 : (t - (D + 1)).choose (r + 1) ≤ (t - D).choose (r + 1) :=
      Nat.choose_le_choose (r + 1) (by omega)
    have hle2 : (t - D).choose (r + 1) ≤ t.choose (r + 1) :=
      Nat.choose_le_choose (r + 1) (by omega)
    have hshift : ∑ j ∈ Finset.range D, (t - (D + 1) + (j + 1)).choose r =
        ∑ j ∈ Finset.range D, (t - D + j).choose r :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    rw [hshift, ← ih hD']
    simp only [add_zero]
    omega

private lemma tendsto_diff_of_binom_combo {f : ℕ → ℕ} {m deg D t₀ : ℕ}
    {c : ℕ → ℤ} (hm : 1 ≤ m) (hlast : c m = (deg : ℤ))
    (hc : ∀ t, t₀ ≤ t → (f t : ℤ) = ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ))
    (hmono : ∀ t, D ≤ t → f (t - D) ≤ f t) :
    Tendsto (fun t : ℕ ↦
        ((f t - f (t - D) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) / (t : ℝ) ^ (m - 1))
      atTop (𝓝 ((deg : ℝ) * (D : ℝ))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hsum : Tendsto (fun t : ℕ ↦
      ∑ k ∈ Finset.range (r + 1), (c (k + 1) : ℝ) *
        ∑ j ∈ Finset.range D,
          ((((t + j - D).choose k : ℝ) * (r.factorial : ℝ)) / (t : ℝ) ^ r))
      atTop (𝓝 (∑ k ∈ Finset.range (r + 1), (c (k + 1) : ℝ) *
        ∑ _j ∈ Finset.range D, (if k = r then (1 : ℝ) else 0))) := by
    refine tendsto_finsetSum _ fun k hk ↦ tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ ?_)
    by_cases hkr : k = r
    · subst hkr
      simpa using tendsto_choose_shift_mul_factorial_div_pow _ j D
    · have hlt : k < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkr
      simpa [hkr] using tendsto_choose_shift_mul_factorial_div_pow_zero hlt j D
  have hev : (fun t : ℕ ↦
      ∑ k ∈ Finset.range (r + 1), (c (k + 1) : ℝ) *
        ∑ j ∈ Finset.range D,
          ((((t + j - D).choose k : ℝ) * (r.factorial : ℝ)) / (t : ℝ) ^ r)) =ᶠ[atTop]
      (fun t : ℕ ↦ ((f t - f (t - D) : ℕ) : ℝ) * (r.factorial : ℝ) / (t : ℝ) ^ r) := by
    filter_upwards [eventually_ge_atTop (t₀ + D)] with t ht
    have hDt : D ≤ t := by omega
    have hdiff_z : ((f t - f (t - D) : ℕ) : ℤ) =
        ∑ k ∈ Finset.range (r + 1),
          c (k + 1) * ∑ j ∈ Finset.range D, ((t + j - D).choose k : ℤ) := by
      rw [Nat.cast_sub (hmono t hDt), hc t (by omega), hc (t - D) (by omega),
        ← Finset.sum_sub_distrib, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub]
      congr 1
      have hle : (t - D).choose (k + 1) ≤ t.choose (k + 1) :=
        Nat.choose_le_choose _ (Nat.sub_le t D)
      rw [← Nat.cast_sub hle, choose_sub_choose_eq_sum (k + 1) t D hDt (Nat.succ_pos _),
        Nat.add_sub_cancel, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : t - D + j = t + j - D := by omega
      simp [heq]
    have hdiff_r : ((f t - f (t - D) : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (r + 1),
          (c (k + 1) : ℝ) * ∑ j ∈ Finset.range D, ((t + j - D).choose k : ℝ) := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hdiff_z
      simpa using hcast
    rw [hdiff_r, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htarget : (∑ k ∈ Finset.range (r + 1), (c (k + 1) : ℝ) *
      ∑ _j ∈ Finset.range D, (if k = r then (1 : ℝ) else 0)) = (deg : ℝ) * (D : ℝ) := by
    rw [Finset.sum_eq_single r]
    · simp [hlast]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  rw [htarget] at hsum
  exact hsum.congr' hev

end BinomialPolynomials

/-! ### Part 2: Graded quotient exact sequences and graded prime filtration -/

section GradedPrimeFiltration

variable {σ K : Type*} [Field K]

private lemma homogeneousComponent_mul_of_homogeneous {e : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous e) (g : MvPolynomial σ K) (k : ℕ) :
    homogeneousComponent (k + e) (g * f) = homogeneousComponent k g * f := by
  rw [hf.homogeneousComponent_mul_right g (k + e)]
  simp

private lemma hilbertFunction_eq_zero_of_idealHomogeneousSubmodule_eq_top
    {J : Ideal (MvPolynomial σ K)} {t : ℕ} (htop : idealHomogeneousSubmodule J t = ⊤) :
    hilbertFunction J t = 0 := by
  rw [hilbertFunction_def]
  have : Subsingleton (GradedQuotient J t) := Submodule.Quotient.subsingleton_iff.mpr htop
  exact Module.finrank_zero_of_subsingleton

/-- Multiplication by a homogeneous element `f ∈ S_a` induces an exact sequence
`0 → (S / (J : f))_{t - a} → (S / J)_t → (S / (J ⊔ (f)))_t → 0` of `K`-vector spaces, yielding the
exact Hilbert function identity. -/
theorem hilbertFunction_eq_add_colon [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    {a : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous a) (t : ℕ) :
    hilbertFunction J t =
      hilbertFunction (J ⊔ Ideal.span {f}) t +
        if a ≤ t then hilbertFunction (J.colon ({f} : Set (MvPolynomial σ K))) (t - a) else 0 := by
  let J' : Ideal (MvPolynomial σ K) := J ⊔ Ideal.span {f}
  let Q : Ideal (MvPolynomial σ K) := J.colon ({f} : Set (MvPolynomial σ K))
  let qJJ' : GradedQuotient J t →ₗ[K] GradedQuotient J' t :=
    (idealHomogeneousSubmodule J t).liftQ (mkGradedQuotient J' t) fun g hg ↦
      (mkGradedQuotient_eq_zero_iff J' t g).mpr (Ideal.mem_sup_left hg)
  have hq_surj : Function.Surjective qJJ' := fun y ↦ by
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J' t y
    exact ⟨mkGradedQuotient J t g, rfl⟩
  split_ifs with hat
  · let mulF0 : homogeneousSubmodule σ K (t - a) →ₗ[K] GradedQuotient J t :=
      { toFun := fun g ↦ mkGradedQuotient J t
          ⟨g.val * f, by
            have hmul := ((mem_homogeneousSubmodule (t - a) g.val).mp g.property).mul hf
            rwa [Nat.sub_add_cancel hat] at hmul⟩
        map_add' := fun u v ↦ by
          rw [← map_add]; congr 1; exact Subtype.ext (add_mul u.val v.val f)
        map_smul' := fun r u ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1
          exact Subtype.ext (smul_mul_assoc r u.val f) }
    let mulF : GradedQuotient Q (t - a) →ₗ[K] GradedQuotient J t :=
      (idealHomogeneousSubmodule Q (t - a)).liftQ mulF0 fun g hg ↦ by
        simp only [LinearMap.mem_ker, mulF0, LinearMap.coe_mk, AddHom.coe_mk,
          mkGradedQuotient_eq_zero_iff]
        exact Submodule.mem_colon_singleton.mp hg
    have hmul_inj : Function.Injective mulF := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective Q (t - a) x
      change mulF0 g = 0 at hx
      simp only [mulF0, LinearMap.coe_mk, AddHom.coe_mk, mkGradedQuotient_eq_zero_iff] at hx
      exact (mkGradedQuotient_eq_zero_iff Q (t - a) g).mpr (Submodule.mem_colon_singleton.mpr hx)
    have hrange_le : LinearMap.range mulF ≤ LinearMap.ker qJJ' := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective Q (t - a) x
      change mkGradedQuotient J' t _ = 0
      rw [mkGradedQuotient_eq_zero_iff]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g.val, mul_comm g.val f⟩)
    have hker_le : LinearMap.ker qJJ' ≤ LinearMap.range mulF := by
      intro x hx
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J t x
      change mkGradedQuotient J' t g = 0 at hx
      rw [mkGradedQuotient_eq_zero_iff] at hx
      rcases Submodule.mem_sup.mp hx with ⟨u, huJ, v, hvF, huv⟩
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hvF
      refine ⟨mkGradedQuotient Q (t - a)
        ⟨homogeneousComponent (t - a) q, homogeneousComponent_mem (t - a) q⟩, ?_⟩
      change mkGradedQuotient J t _ = mkGradedQuotient J t g
      rw [← sub_eq_zero, ← map_sub, mkGradedQuotient_eq_zero_iff]
      have hcomp := congrArg (homogeneousComponent t) huv
      rw [map_add, homogeneousComponent_eq_self ((mem_homogeneousSubmodule t g.val).mp g.property),
        hq, mul_comm f q, hf.homogeneousComponent_mul_right q t] at hcomp
      simp only [hat, ↓reduceIte] at hcomp
      have hu_t : homogeneousComponent t u ∈ J := homogeneousComponent_mem_of_mem hJ huJ t
      have hsub : homogeneousComponent (t - a) q * f - g.val = -homogeneousComponent t u := by
        rw [← hcomp]; ring
      change homogeneousComponent (t - a) q * f - g.val ∈ J
      rw [hsub]
      exact J.neg_mem hu_t
    have hker_eq : LinearMap.ker qJJ' = LinearMap.range mulF := le_antisymm hker_le hrange_le
    have h1 := LinearMap.finrank_range_add_finrank_ker qJJ'
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hker_eq,
      LinearMap.finrank_range_of_inj hmul_inj] at h1
    simpa [hilbertFunction_def] using h1.symm
  · have hker_bot : LinearMap.ker qJJ' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J t x
      change mkGradedQuotient J' t g = 0 at hx
      rw [mkGradedQuotient_eq_zero_iff] at hx
      rcases Submodule.mem_sup.mp hx with ⟨u, huJ, v, hvF, huv⟩
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hvF
      have hcomp := congrArg (homogeneousComponent t) huv
      rw [map_add, homogeneousComponent_eq_self ((mem_homogeneousSubmodule t g.val).mp g.property),
        hq, mul_comm f q, hf.homogeneousComponent_mul_right q t] at hcomp
      simp only [hat, ↓reduceIte, add_zero] at hcomp
      rw [mkGradedQuotient_eq_zero_iff, ← hcomp]
      exact homogeneousComponent_mem_of_mem hJ huJ t
    have h1 := LinearMap.finrank_range_add_finrank_ker qJJ'
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hker_bot, finrank_bot, add_zero] at h1
    simpa [hilbertFunction_def] using h1.symm

/-- For a homogeneous prime ideal `I` and homogeneous `f ∈ S_a \ I`, the Hilbert function of
`I ⊔ Ideal.span {f}` is exact: `H_{S/(I ⊔ (f))}(t) + H_{S/I}(t - a) = H_{S/I}(t)` for `a ≤ t`. -/
theorem hilbertFunction_sup_span_singleton_prime [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hIPrime : I.IsPrime) {a : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous a) (hfI : f ∉ I) (t : ℕ) :
    hilbertFunction I t =
      hilbertFunction (I ⊔ Ideal.span {f}) t + if a ≤ t then hilbertFunction I (t - a) else 0 := by
  have hcol : I.colon ({f} : Set (MvPolynomial σ K)) = I := by
    ext g
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact ⟨fun h ↦ (hIPrime.mem_or_mem h).resolve_right hfI, fun h ↦ I.mul_mem_right f h⟩
  simpa [hcol] using hilbertFunction_eq_add_colon hI hf t

private lemma isHomogeneous_colon_homogeneous
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    {a : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous a) :
    (J.colon ({f} : Set (MvPolynomial σ K))).IsHomogeneous (homogeneousSubmodule σ K) := by
  intro k g hg
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hg ⊢
  have hmem := homogeneousComponent_mem_of_mem hJ hg (k + a)
  rw [homogeneousComponent_mul_of_homogeneous hf g k] at hmem
  have hcoe : (DirectSum.decompose (homogeneousSubmodule σ K) g k : MvPolynomial σ K) =
      homogeneousComponent k g := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply g k
  rwa [hcoe]

private lemma isHomogeneous_span_singleton_of_isHomogeneous {a : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous a) :
    (Ideal.span ({f} : Set (MvPolynomial σ K))).IsHomogeneous (homogeneousSubmodule σ K) := by
  refine Ideal.homogeneous_span (homogeneousSubmodule σ K) {f} ?_
  rintro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact ⟨a, (mem_homogeneousSubmodule a g).mpr hf⟩

/-- **Graded Prime Filtration**: over `S = K[X_0, ..., X_{M-1}]` (`Finite σ`), every homogeneous
ideal `J` admits a finite list of pairs `(Q, a)` with each `Q` a homogeneous prime ideal containing
`J`, such that the product `∏ Q` is contained in `J` and the Hilbert function decomposes additively
as `H_{S/J}(t) = ∑ (Q, a), (if a ≤ t then H_{S/Q}(t - a) else 0)`. -/
theorem exists_graded_prime_filtration [Finite σ]
    (J : Ideal (MvPolynomial σ K)) (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃ L : List (Ideal (MvPolynomial σ K) × ℕ),
      (∀ p ∈ L, p.1.IsHomogeneous (homogeneousSubmodule σ K) ∧ p.1.IsPrime ∧ J ≤ p.1) ∧
      (L.map Prod.fst).prod ≤ J ∧
      ∀ t : ℕ, hilbertFunction J t =
        (L.map fun p ↦ if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0).sum := by
  classical
  have hwf : WellFounded ((· > ·) : Ideal (MvPolynomial σ K) → Ideal (MvPolynomial σ K) → Prop) :=
    IsNoetherian.wellFoundedGT (R := MvPolynomial σ K) (M := MvPolynomial σ K)
  refine hwf.induction J (C := fun J ↦
    J.IsHomogeneous (homogeneousSubmodule σ K) →
      ∃ L : List (Ideal (MvPolynomial σ K) × ℕ),
        (∀ p ∈ L, p.1.IsHomogeneous (homogeneousSubmodule σ K) ∧ p.1.IsPrime ∧ J ≤ p.1) ∧
        (L.map Prod.fst).prod ≤ J ∧
        ∀ t : ℕ, hilbertFunction J t =
          (L.map fun p ↦ if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0).sum) ?_ hJ
  intro J ih hJ
  by_cases htop : J = ⊤
  · subst htop
    refine ⟨[], by simp, by simp, fun t ↦ ?_⟩
    simp only [List.map_nil, List.sum_nil]
    refine hilbertFunction_eq_zero_of_idealHomogeneousSubmodule_eq_top ?_
    ext g; simp [mem_idealHomogeneousSubmodule_iff]
  · let 𝒞 : Set (Ideal (MvPolynomial σ K)) :=
      {Q | ∃ (a : ℕ) (f : MvPolynomial σ K),
        f.IsHomogeneous a ∧ f ∉ J ∧ Q = J.colon ({f} : Set (MvPolynomial σ K))}
    have h𝒞_ne : 𝒞.Nonempty := by
      refine ⟨J, 0, 1, isHomogeneous_one σ K,
        fun h1 ↦ htop (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one), ?_⟩
      ext g; simp [Submodule.mem_colon_singleton]
    obtain ⟨Q, hQ𝒞, hQmax⟩ :=
      set_has_maximal_iff_noetherian.mpr
        (inferInstance : IsNoetherianRing (MvPolynomial σ K)) 𝒞 h𝒞_ne
    rcases hQ𝒞 with ⟨a, f, hf_hom, hfJ, rfl⟩
    have hQ_hom :
        (J.colon ({f} : Set (MvPolynomial σ K))).IsHomogeneous (homogeneousSubmodule σ K) :=
      isHomogeneous_colon_homogeneous hJ hf_hom
    have hQ_ne_top : J.colon ({f} : Set (MvPolynomial σ K)) ≠ ⊤ := fun htopQ ↦ by
      have h1 : (1 : MvPolynomial σ K) ∈ J.colon ({f} : Set (MvPolynomial σ K)) := by
        rw [htopQ]; exact Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hfJ h1
    have hQ_prime : (J.colon ({f} : Set (MvPolynomial σ K))).IsPrime := by
      refine hQ_hom.isPrime_of_homogeneous_mem_or_mem hQ_ne_top ?_
      rintro g h ⟨dg, hg⟩ ⟨dh, hh⟩ hgh
      by_cases hhQ : h ∈ J.colon ({f} : Set (MvPolynomial σ K))
      · exact Or.inr hhQ
      · left
        have hhfJ : h * f ∉ J := fun hmem ↦ hhQ (Submodule.mem_colon_singleton.mpr hmem)
        have hhf_hom : (h * f).IsHomogeneous (dh + a) :=
          ((mem_homogeneousSubmodule dh h).mp hh).mul hf_hom
        have hmem𝒞 : J.colon ({h * f} : Set (MvPolynomial σ K)) ∈ 𝒞 :=
          ⟨dh + a, h * f, hhf_hom, hhfJ, rfl⟩
        have hle : J.colon ({f} : Set (MvPolynomial σ K)) ≤
            J.colon ({h * f} : Set (MvPolynomial σ K)) := by
          intro x hx
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx ⊢
          rw [← mul_assoc, mul_comm x h, mul_assoc]
          exact J.mul_mem_left h hx
        have heq : J.colon ({f} : Set (MvPolynomial σ K)) =
            J.colon ({h * f} : Set (MvPolynomial σ K)) :=
          le_antisymm hle (by
            by_contra hnot
            exact hQmax _ hmem𝒞 (lt_of_le_of_ne hle fun h ↦ hnot h.ge))
        rw [heq, Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
        exact Submodule.mem_colon_singleton.mp hgh
    have hJQ : J ≤ J.colon ({f} : Set (MvPolynomial σ K)) := fun g hg ↦
      Submodule.mem_colon_singleton.mpr (J.mul_mem_right f hg)
    let J' : Ideal (MvPolynomial σ K) := J ⊔ Ideal.span {f}
    have hJ'_hom : J'.IsHomogeneous (homogeneousSubmodule σ K) :=
      hJ.sup (isHomogeneous_span_singleton_of_isHomogeneous hf_hom)
    have hJJ' : J < J' := lt_of_le_of_ne le_sup_left fun heq ↦
      hfJ (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
    obtain ⟨L', hL'_props, hL'_prod, hL'_hilb⟩ := ih J' hJJ' hJ'_hom
    refine ⟨(J.colon ({f} : Set (MvPolynomial σ K)), a) :: L', ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hQ_hom, hQ_prime, hJQ⟩
      · obtain ⟨h1, h2, h3⟩ := hL'_props p hp'
        exact ⟨h1, h2, le_trans le_sup_left h3⟩
    · rw [List.map_cons, List.prod_cons]
      refine le_trans (Ideal.mul_mono_right hL'_prod) ?_
      rw [Ideal.mul_le]
      intro r hr s hs
      rcases Submodule.mem_sup.mp hs with ⟨u, huJ, v, hvF, rfl⟩
      rw [mul_add]
      refine J.add_mem (J.mul_mem_left r huJ) ?_
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvF
      have hrf : r * f ∈ J := Submodule.mem_colon_singleton.mp hr
      rw [show r * (f * q) = (r * f) * q by ring]
      exact J.mul_mem_right q hrf
    · intro t
      rw [List.map_cons, List.sum_cons, ← hL'_hilb t, add_comm]
      exact hilbertFunction_eq_add_colon hJ hf_hom t

end GradedPrimeFiltration

/-! ### Part 3: Hilbert–Serre polynomial theorem and existence of Hilbert dimension & degree -/

section HilbertSerre

variable {K : Type*} [Field K]

private lemma isHomogeneous_rename {σ τ : Type*} {φ : σ → τ} {t : ℕ}
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous t) : (rename φ p).IsHomogeneous t := by
  rw [← homogeneousComponent_eq_self hp, rename_homogeneousComponent]
  exact homogeneousComponent_isHomogeneous t _

private lemma isHomogeneous_aeval_degree_one {σ τ : Type*} {v : σ → MvPolynomial τ K}
    (hv : ∀ i, (v i).IsHomogeneous 1) {t : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous t) :
    (aeval v p).IsHomogeneous t := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = t := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (d.prod fun i k ↦ v i ^ k).IsHomogeneous (∑ i ∈ d.support, d i) := by
    rw [Finsupp.prod]
    refine IsHomogeneous.prod d.support (fun i ↦ v i ^ d i) (fun i ↦ d i) fun i _ ↦ ?_
    simpa using (hv i).pow (d i)
  simpa [hdeg] using (isHomogeneous_C τ (p.coeff d)).mul hprod

private lemma hilbertFunction_anti {M : ℕ} {I J : Ideal (MvPolynomial (Fin M) K)}
    (hIJ : I ≤ J) (t : ℕ) : hilbertFunction J t ≤ hilbertFunction I t := by
  rw [hilbertFunction_def, hilbertFunction_def]
  let q : GradedQuotient I t →ₗ[K] GradedQuotient J t :=
    (idealHomogeneousSubmodule I t).liftQ (mkGradedQuotient J t) fun g hg ↦
      (mkGradedQuotient_eq_zero_iff J t g).mpr (hIJ hg)
  have hsurj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J t y
    exact ⟨mkGradedQuotient I t g, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

private lemma hilbertFunction_eq_comap_castSucc {M : ℕ}
    {I : Ideal (MvPolynomial (Fin (M + 1)) K)} (hlast : X (Fin.last M) ∈ I) (t : ℕ) :
    hilbertFunction I t =
      hilbertFunction (I.comap (rename (Fin.castSucc : Fin M → Fin (M + 1))).toRingHom) t := by
  let ι : MvPolynomial (Fin M) K →ₐ[K] MvPolynomial (Fin (M + 1)) K :=
    rename (Fin.castSucc : Fin M → Fin (M + 1))
  let I' : Ideal (MvPolynomial (Fin M) K) := I.comap ι.toRingHom
  let φ0 : homogeneousSubmodule (Fin M) K t →ₗ[K] GradedQuotient I t :=
    { toFun := fun g ↦ mkGradedQuotient I t
        ⟨ι g.val, (mem_homogeneousSubmodule t _).mpr
          (isHomogeneous_rename ((mem_homogeneousSubmodule t g.val).mp g.property))⟩
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; exact Subtype.ext (map_add ι a.val b.val)
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (map_smul ι r a.val) }
  let φ : GradedQuotient I' t →ₗ[K] GradedQuotient I t :=
    (idealHomogeneousSubmodule I' t).liftQ φ0 fun g hg ↦ by
      simp only [LinearMap.mem_ker, φ0, LinearMap.coe_mk, AddHom.coe_mk,
        mkGradedQuotient_eq_zero_iff]
      exact hg
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I' t x
      change φ0 g = 0 at hx
      simp only [φ0, LinearMap.coe_mk, AddHom.coe_mk, mkGradedQuotient_eq_zero_iff] at hx
      exact (mkGradedQuotient_eq_zero_iff I' t g).mpr hx
    · intro y
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I t y
      let v : Fin (M + 1) → MvPolynomial (Fin M) K :=
        Fin.lastCases (0 : MvPolynomial (Fin M) K) (fun j : Fin M ↦ X j)
      let π : MvPolynomial (Fin (M + 1)) K →ₐ[K] MvPolynomial (Fin M) K := aeval v
      have hv_hom : ∀ i : Fin (M + 1), (v i).IsHomogeneous 1 := fun i ↦
        Fin.lastCases (by simpa [v] using isHomogeneous_zero (Fin M) K 1)
          (fun j ↦ by simpa [v] using isHomogeneous_X K j) i
      have hπ_hom : (π g.val).IsHomogeneous t :=
        isHomogeneous_aeval_degree_one hv_hom ((mem_homogeneousSubmodule t g.val).mp g.property)
      have hsubI : ι (π g.val) - g.val ∈ I := by
        have hcomp : ∀ p : MvPolynomial (Fin (M + 1)) K, ι (π p) - p ∈ I := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C r => simp [ι, π]
          | add p q hp hq =>
            rw [map_add, map_add, show ι (π p) + ι (π q) - (p + q) =
              (ι (π p) - p) + (ι (π q) - q) by ring]
            exact I.add_mem hp hq
          | mul_X p i hp =>
            rw [map_mul, map_mul]
            have hXi : ι (π (X i)) - X i ∈ I := by
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [π, v, aeval_X, Fin.lastCases_last, map_zero, zero_sub]
                exact I.neg_mem hlast
              · simp [π, v, ι]
            have hident : ι (π p) * ι (π (X i)) - p * X i =
                (ι (π p) - p) * ι (π (X i)) + p * (ι (π (X i)) - X i) := by ring
            rw [hident]
            exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hXi)
        exact hcomp g.val
      refine ⟨mkGradedQuotient I' t ⟨π g.val, (mem_homogeneousSubmodule t _).mpr hπ_hom⟩, ?_⟩
      change mkGradedQuotient I t _ = mkGradedQuotient I t g
      rw [← sub_eq_zero, ← map_sub, mkGradedQuotient_eq_zero_iff]
      exact hsubI
  rw [hilbertFunction_def, hilbertFunction_def]
  exact (LinearEquiv.ofBijective φ hbij).finrank_eq.symm

private lemma isHomogeneous_comap_castSucc {M : ℕ}
    {I : Ideal (MvPolynomial (Fin (M + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) K)) :
    (I.comap (rename (Fin.castSucc : Fin M → Fin (M + 1))).toRingHom).IsHomogeneous
      (homogeneousSubmodule (Fin M) K) := by
  intro k g hg
  rw [Ideal.mem_comap] at hg ⊢
  have hcoe : (DirectSum.decompose (homogeneousSubmodule (Fin M) K) g k : MvPolynomial (Fin M) K) =
      homogeneousComponent k g := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply g k
  rw [hcoe]
  change (rename (Fin.castSucc : Fin M → Fin (M + 1))) (homogeneousComponent k g) ∈ I
  rw [rename_homogeneousComponent]
  exact homogeneousComponent_mem_of_mem hI hg k

/-- **Hilbert–Serre Polynomial Theorem**: for every homogeneous ideal `J` in
`MvPolynomial (Fin M) K`, its Hilbert function is eventually a `ℤ`-linear combination of binomial
coefficients `t.choose k`. -/
theorem isEventuallyBinomCombo_hilbertFunction {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin M) K)) :
    IsEventuallyBinomCombo (hilbertFunction J) := by
  induction M with
  | zero =>
    refine isEventuallyBinomCombo_of_eventually_zero (t₀ := 1) fun t ht ↦ ?_
    have hsub := hilbertFunction_anti (bot_le : (⊥ : Ideal (MvPolynomial (Fin 0) K)) ≤ J) t
    rw [hilbertFunction_bot, Fintype.card_fin] at hsub
    have h0 : Nat.multichoose 0 t = 0 := by
      cases t with
      | zero => omega
      | succ t => simp [Nat.multichoose_zero_succ]
    omega
  | succ M ih =>
    obtain ⟨L, hL_props, -, hL_hilb⟩ := exists_graded_prime_filtration J hJ
    suffices hlist : ∀ L' : List (Ideal (MvPolynomial (Fin (M + 1)) K) × ℕ),
        (∀ p ∈ L', p.1.IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) K) ∧ p.1.IsPrime) →
        IsEventuallyBinomCombo (fun t ↦
          (L'.map fun p ↦ if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0).sum) by
      have hEq : hilbertFunction J = fun t ↦
          (L.map fun p ↦ if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0).sum :=
        funext hL_hilb
      rw [hEq]
      exact hlist L fun p hp ↦ ⟨(hL_props p hp).1, (hL_props p hp).2.1⟩
    intro L' hL'
    induction L' with
    | nil =>
      exact isEventuallyBinomCombo_of_eventually_zero (t₀ := 0) fun _ _ ↦ rfl
    | cons p rest ihL =>
      have hhead : IsEventuallyBinomCombo (hilbertFunction p.1) := by
        obtain ⟨hp_hom, hp_prime⟩ := hL' p (List.mem_cons_self ..)
        by_cases hlast : X (Fin.last M) ∈ p.1
        · have hEq : hilbertFunction p.1 = hilbertFunction
              (p.1.comap (rename (Fin.castSucc : Fin M → Fin (M + 1))).toRingHom) :=
            funext fun t ↦ hilbertFunction_eq_comap_castSucc hlast t
          rw [hEq]
          exact ih _ (isHomogeneous_comap_castSucc hp_hom)
        · have hdiff_eq : ∀ t, 1 ≤ t →
              hilbertFunction p.1 t =
                hilbertFunction (p.1 ⊔ Ideal.span {X (Fin.last M)}) t +
                  hilbertFunction p.1 (t - 1) := by
            intro t ht
            simpa [ht] using hilbertFunction_sup_span_singleton_prime hp_hom hp_prime
              (isHomogeneous_X K (Fin.last M)) hlast t
          have hmono : ∀ t, 1 ≤ t → hilbertFunction p.1 (t - 1) ≤ hilbertFunction p.1 t := by
            intro t ht; have := hdiff_eq t ht; omega
          have hdiff_fun : (fun t ↦
              if 1 ≤ t then hilbertFunction p.1 t - hilbertFunction p.1 (t - 1) else 0) =
              fun t ↦ if 1 ≤ t then
                hilbertFunction ((p.1 ⊔ Ideal.span {X (Fin.last M)}).comap
                  (rename (Fin.castSucc : Fin M → Fin (M + 1))).toRingHom) t
              else 0 := by
            funext t
            split_ifs with ht
            · have h1 := hdiff_eq t ht
              have h2 : hilbertFunction (p.1 ⊔ Ideal.span {X (Fin.last M)}) t =
                  hilbertFunction ((p.1 ⊔ Ideal.span {X (Fin.last M)}).comap
                    (rename (Fin.castSucc : Fin M → Fin (M + 1))).toRingHom) t :=
                hilbertFunction_eq_comap_castSucc
                  (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))) t
              omega
            · rfl
          have hsup_hom : (p.1 ⊔ Ideal.span {X (Fin.last M)}).IsHomogeneous
              (homogeneousSubmodule (Fin (M + 1)) K) :=
            hp_hom.sup (isHomogeneous_span_singleton_of_isHomogeneous (isHomogeneous_X K _))
          have hcomap := ih _ (isHomogeneous_comap_castSucc hsup_hom)
          refine isEventuallyBinomCombo_of_diff hmono ?_
          rw [hdiff_fun]
          rcases hcomap with ⟨m, t₀, c, hc⟩
          exact ⟨m, max t₀ 1, c, fun t ht ↦ by
            have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
            simp only [ht1, ↓reduceIte]
            exact hc t (le_trans (le_max_left _ _) ht)⟩
      have hhead_shift := isEventuallyBinomCombo_shift p.2 hhead
      have htail := ihL fun q hq ↦ hL' q (List.mem_cons_of_mem p hq)
      simpa [List.map_cons, List.sum_cons] using isEventuallyBinomCombo_add hhead_shift htail

private lemma ker_eval_zero_le_of_forall_X_mem {M : ℕ}
    {P : Ideal (MvPolynomial (Fin M) K)} (hX : ∀ i : Fin M, X i ∈ P) :
    RingHom.ker (MvPolynomial.eval (0 : Fin M → K)) ≤ P := by
  intro f hf
  have hconst : f.coeff 0 = 0 := by
    have h0 : MvPolynomial.eval (0 : Fin M → K) f = 0 := hf
    rwa [eval_zero] at h0
  rw [f.as_sum]
  refine Ideal.sum_mem P fun d _ ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hconst]
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd0
    have hj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hj
    have hd_eq : d = Finsupp.single j 1 + (d - Finsupp.single j 1) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [hkj]
    have hprod_eq : (d.prod fun n e ↦ (X n : MvPolynomial (Fin M) K) ^ e) =
        X j * ((d - Finsupp.single j 1).prod fun n e ↦ X n ^ e) := by
      conv_lhs => rw [hd_eq]
      rw [Finsupp.prod_add_index' (by simp) (by intros; ring),
        Finsupp.prod_single_index (by simp), pow_one]
    rw [monomial_eq, hprod_eq, mul_left_comm]
    exact P.mul_mem_right _ (hX j)

/-- For an irrelevant homogeneous ideal (containing every variable `X i`), `hilbertFunction Q t = 0`
for all `1 ≤ t`. -/
theorem hilbertFunction_eq_zero_of_forall_X_mem {M : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)} (hX : ∀ i : Fin M, X i ∈ Q) {t : ℕ} (ht : 1 ≤ t) :
    hilbertFunction Q t = 0 := by
  refine hilbertFunction_eq_zero_of_idealHomogeneousSubmodule_eq_top ?_
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  rw [mem_idealHomogeneousSubmodule_iff]
  have hker : g ∈ RingHom.ker (MvPolynomial.eval (0 : Fin M → K)) := by
    rw [RingHom.mem_ker, eval_zero]
    have hg_hom := (mem_homogeneousSubmodule t g).mp hg
    exact hg_hom.coeff_eq_zero (by simp; omega)
  exact ker_eval_zero_le_of_forall_X_mem hX hker

/-- Every relevant homogeneous prime ideal `Q ⊆ K[X_0, ..., X_{M-1}]` has `hilbertFunction Q t ≥ 1`
for all `t`. -/
theorem one_le_hilbertFunction_of_relevant_prime {M : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)} (hQPrime : Q.IsPrime)
    (hRel : ∃ i : Fin M, X i ∉ Q) (t : ℕ) :
    1 ≤ hilbertFunction Q t := by
  rcases hRel with ⟨i, hi⟩
  have hnot : (X i : MvPolynomial (Fin M) K) ^ t ∉ Q := fun hmem ↦
    hi (hQPrime.mem_of_pow_mem t hmem)
  have hne : mkGradedQuotient Q t ⟨X i ^ t, (mem_homogeneousSubmodule t _).mpr
      (isHomogeneous_X_pow i t)⟩ ≠ 0 := by
    rw [ne_eq, mkGradedQuotient_eq_zero_iff]
    exact hnot
  have hnt : Nontrivial (GradedQuotient Q t) := ⟨⟨_, 0, hne⟩⟩
  rw [hilbertFunction_def]
  exact Module.finrank_pos

/-- Every relevant homogeneous prime ideal `Q ⊆ K[X_0, ..., X_{M-1}]` has an asymptotic Hilbert
dimension `m` and projective degree `deg ≥ 1` (`HasHilbertDimDeg Q m deg`). -/
theorem exists_hasHilbertDimDeg_of_relevant_prime {M : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hQPrime : Q.IsPrime) (hRel : ∃ i : Fin M, X i ∉ Q) :
    ∃ (m deg : ℕ), HasHilbertDimDeg Q m deg := by
  have hne : ∀ t₀, ∃ t, t₀ ≤ t ∧ hilbertFunction Q t ≠ 0 := fun t₀ ↦
    ⟨t₀, le_rfl, Nat.pos_iff_ne_zero.mp (one_le_hilbertFunction_of_relevant_prime hQPrime hRel t₀)⟩
  obtain ⟨m, deg, hdeg, hlim, -⟩ :=
    exists_dim_deg_of_isEventuallyBinomCombo (isEventuallyBinomCombo_hilbertFunction Q hQHom) hne
  exact ⟨m, deg, (hasHilbertDimDeg_iff Q m deg).mpr ⟨hdeg, hlim⟩⟩

/-- Every homogeneous ideal `I` with `HasHilbertDimDeg I n deg` satisfies the binomial
representation of degree `n` with leading coefficient `deg`. -/
private lemma exists_binom_combo_of_hasHilbertDimDeg {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIDimDeg : HasHilbertDimDeg I n deg) :
    ∃ (t₀ : ℕ) (c : ℕ → ℤ), c n = (deg : ℤ) ∧
      ∀ t : ℕ, t₀ ≤ t → (hilbertFunction I t : ℤ) =
        ∑ k ∈ Finset.range (n + 1), c k * (t.choose k : ℤ) := by
  have hne : ∀ t₀, ∃ t, t₀ ≤ t ∧ hilbertFunction I t ≠ 0 := by
    intro t₀
    have hpos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hIDimDeg.one_le_deg
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hIDimDeg.tendsto.eventually (Ioi_mem_nhds hpos))
    refine ⟨max t₀ (max t₁ 1), le_max_left _ _, fun h0 ↦ ?_⟩
    have hval := ht₁ (max t₀ (max t₁ 1)) (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [h0] at hval
    simp at hval
  obtain ⟨m, d, hd, hlim, t₀, c, hlast, hc⟩ :=
    exists_dim_deg_of_isEventuallyBinomCombo (isEventuallyBinomCombo_hilbertFunction I hIHom) hne
  have hmd : HasHilbertDimDeg I m d := (hasHilbertDimDeg_iff I m d).mpr ⟨hd, hlim⟩
  have hm : m = n := hmd.dim_eq hIDimDeg
  have hdeq : d = deg := hmd.deg_eq hIDimDeg
  subst hm; subst hdeq
  exact ⟨t₀, c, hlast, hc⟩

/-- If `I` is a homogeneous prime ideal with `HasHilbertDimDeg I n deg` (`n ≥ 1`) and `F ∈ S_D \ I`
is homogeneous of degree `D`, then the normalized Hilbert function of `I ⊔ Ideal.span {F}` in
dimension `n - 1` converges to `deg * D`. -/
theorem tendsto_hilbertFunction_sup_span_singleton {M n deg D : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIDimDeg : HasHilbertDimDeg I n deg) (hn : 1 ≤ n)
    {F : MvPolynomial (Fin M) K} (hF : F.IsHomogeneous D) (hFI : F ∉ I) :
    Tendsto (fun t : ℕ ↦
        (hilbertFunction (I ⊔ Ideal.span {F}) t : ℝ) * ((n - 1).factorial : ℝ) /
          (t : ℝ) ^ (n - 1))
      atTop (𝓝 ((deg : ℝ) * (D : ℝ))) := by
  obtain ⟨t₀, c, hlast, hc⟩ := exists_binom_combo_of_hasHilbertDimDeg hIHom hIDimDeg
  have hmono : ∀ t, D ≤ t → hilbertFunction I (t - D) ≤ hilbertFunction I t := by
    intro t ht
    have h := hilbertFunction_sup_span_singleton_prime hIHom hIPrime hF hFI t
    simp only [ht, ↓reduceIte] at h
    omega
  have hlim := tendsto_diff_of_binom_combo hn hlast hc hmono
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop D] with t ht
  have h := hilbertFunction_sup_span_singleton_prime hIHom hIPrime hF hFI t
  simp only [ht, ↓reduceIte] at h
  have hsub : hilbertFunction I t - hilbertFunction I (t - D) =
      hilbertFunction (I ⊔ Ideal.span {F}) t := by omega
  rw [hsub]

private lemma tendsto_shifted_hilbertFunction {M m deg a : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)} (hQ : HasHilbertDimDeg Q m deg) :
    Tendsto (fun t : ℕ ↦
        ((if a ≤ t then hilbertFunction Q (t - a) else 0 : ℕ) : ℝ) *
          (m.factorial : ℝ) / (t : ℝ) ^ m)
      atTop (𝓝 (deg : ℝ)) := by
  have hsub : Tendsto (fun t : ℕ ↦ t - a) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h a)
      fun b ↦ ⟨b + a, by omega⟩
  have hratio : Tendsto (fun t : ℕ ↦ ((t - a : ℕ) : ℝ) ^ m / (t : ℝ) ^ m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - (a : ℝ) * (t : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hpow : Tendsto (fun t : ℕ ↦ ((1 : ℝ) - (a : ℝ) * (t : ℝ)⁻¹) ^ m) atTop (𝓝 (1 ^ m)) :=
      h1.pow m
    rw [one_pow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← div_pow, Nat.cast_sub (by omega), sub_div, div_self ht0, div_eq_mul_inv]
  have hprod := (hQ.tendsto.comp hsub).mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with t ht
  have hat : a ≤ t := by omega
  have hta0 : ((t - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [hat, ↓reduceIte, Function.comp_apply]
  field_simp [hta0]

private lemma tendsto_shifted_hilbertFunction_zero_of_lt {M m₁ m₂ deg a : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)} (hQ : HasHilbertDimDeg Q m₁ deg) (hlt : m₁ < m₂) :
    Tendsto (fun t : ℕ ↦
        ((if a ≤ t then hilbertFunction Q (t - a) else 0 : ℕ) : ℝ) *
          (m₂.factorial : ℝ) / (t : ℝ) ^ m₂)
      atTop (𝓝 0) := by
  have h1 := tendsto_shifted_hilbertFunction (a := a) hQ
  have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (m₂ - m₁))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  have hprod := (h1.mul_const ((m₂.factorial : ℝ) / (m₁.factorial : ℝ))).mul hinv
  have hev : (fun t : ℕ ↦
      (((if a ≤ t then hilbertFunction Q (t - a) else 0 : ℕ) : ℝ) * (m₁.factorial : ℝ) /
        (t : ℝ) ^ m₁) * ((m₂.factorial : ℝ) / (m₁.factorial : ℝ)) * ((t : ℝ) ^ (m₂ - m₁))⁻¹)
      =ᶠ[atTop]
      (fun t : ℕ ↦
        ((if a ≤ t then hilbertFunction Q (t - a) else 0 : ℕ) : ℝ) * (m₂.factorial : ℝ) /
          (t : ℝ) ^ m₂) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfm : (m₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₁)
    rw [show (t : ℝ) ^ m₂ = (t : ℝ) ^ m₁ * (t : ℝ) ^ (m₂ - m₁) by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]]
    field_simp [ht0, hfm]
  simpa using hprod.congr' hev

private lemma hilbertDim_le_of_le_tendsto {M m deg a r : ℕ} {L : ℝ}
    {Q : Ideal (MvPolynomial (Fin M) K)} (hQ : HasHilbertDimDeg Q m deg)
    {g : ℕ → ℕ}
    (hle : ∀ t, (if a ≤ t then hilbertFunction Q (t - a) else 0) ≤ g t)
    (hg : Tendsto (fun t : ℕ ↦ (g t : ℝ) * (r.factorial : ℝ) / (t : ℝ) ^ r) atTop (𝓝 L)) :
    m ≤ r := by
  by_contra hnot
  have hrm : r < m := by omega
  have hQlim := tendsto_shifted_hilbertFunction (a := a) hQ
  have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (m - r))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  have hg_zero : Tendsto (fun t : ℕ ↦ (g t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m)
      atTop (𝓝 0) := by
    have hprod := (hg.mul_const ((m.factorial : ℝ) / (r.factorial : ℝ))).mul hinv
    have hev : (fun t : ℕ ↦
        ((g t : ℝ) * (r.factorial : ℝ) / (t : ℝ) ^ r) *
          ((m.factorial : ℝ) / (r.factorial : ℝ)) * ((t : ℝ) ^ (m - r))⁻¹) =ᶠ[atTop]
        (fun t : ℕ ↦ (g t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [show (t : ℝ) ^ m = (t : ℝ) ^ r * (t : ℝ) ^ (m - r) by
        rw [← pow_add, Nat.add_sub_of_le hrm.le]]
      field_simp [ht0, hfr]
    simpa using hprod.congr' hev
  have hle_lim : (deg : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hQlim hg_zero (Eventually.of_forall fun t ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle t)) (by positivity)
  have hdeg_pos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hQ.one_le_deg
  linarith

end HilbertSerre

/-! ### Part 4: Krull dimension equals Hilbert dimension plus one, and Theorem BD -/

section KrullAndBezout

variable {K : Type*} [Field K]

private lemma homogeneous_prime_le_ker_eval_zero {M : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K)) (hQPrime : Q.IsPrime) :
    Q ≤ RingHom.ker (MvPolynomial.eval (0 : Fin M → K)) := by
  intro f hf
  rw [RingHom.mem_ker]
  have h0 : homogeneousComponent 0 f ∈ Q := homogeneousComponent_mem_of_mem hQHom hf 0
  have hconst : homogeneousComponent 0 f = C (MvPolynomial.eval 0 f) := by
    rw [homogeneousComponent_zero, eval_zero, constantCoeff_eq]
  rw [hconst] at h0
  by_contra hne
  exact hQPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h0 ((IsUnit.mk0 _ hne).map C))

private lemma exists_mem_list_le_of_prod_le {R : Type*} [CommRing R]
    {L : List (Ideal R × ℕ)} {P : Ideal R} (hP : P.IsPrime)
    (hprod : (L.map Prod.fst).prod ≤ P) : ∃ q ∈ L, q.1 ≤ P := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Ideal.one_eq_top] at hprod
    exact False.elim (hP.ne_top (top_le_iff.mp hprod))
  | cons q rest ih =>
    rw [List.map_cons, List.prod_cons] at hprod
    rcases hP.mul_le.mp hprod with hq | hrest
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · obtain ⟨r, hr, hrP⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem q hr, hrP⟩

private lemma height_map_eq_one_of_mem_minimalPrimes_sup_singleton {R : Type*}
    [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} (hIPrime : I.IsPrime) {x : R} (hx : x ∉ I)
    (hP : P ∈ (I ⊔ Ideal.span {x}).minimalPrimes) :
    (P.map (Ideal.Quotient.mk I)).height = 1 := by
  have : P.IsPrime := hP.1.1
  have hle1 : (P.map (Ideal.Quotient.mk I)).height ≤ 1 :=
    Ideal.map_height_le_one_of_mem_minimalPrimes hP
  have hIP : I ≤ P := le_trans le_sup_left hP.1.2
  have : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hIPrime
  have hne_bot : P.map (Ideal.Quotient.mk I) ≠ ⊥ := by
    intro hbot
    have hxP : x ∈ P := (le_trans le_sup_right hP.1.2) (Ideal.subset_span (Set.mem_singleton x))
    have hmem : Ideal.Quotient.mk I x ∈ P.map (Ideal.Quotient.mk I) := Ideal.mem_map_of_mem _ hxP
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
    exact hx hmem
  have hne0 : (P.map (Ideal.Quotient.mk I)).height ≠ 0 :=
    fun h0 ↦ hne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  exact le_antisymm hle1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))

private lemma tendsto_list_sum_zero {α : Type*} {L : List α} {m : ℕ} {g : α → ℕ → ℕ}
    (hg : ∀ p ∈ L, Tendsto (fun t : ℕ ↦ (g p t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m)
      atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ ((L.map fun p ↦ g p t).sum : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m)
      atTop (𝓝 0) := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    have h1 := hg p (List.mem_cons_self ..)
    have h2 := ih fun q hq ↦ hg q (List.mem_cons_of_mem p hq)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    ring

private lemma one_add_ringKrullDim_quotient_eq {M : ℕ}
    {Q P : Ideal (MvPolynomial (Fin M) K)} (hQPrime : Q.IsPrime)
    {x : MvPolynomial (Fin M) K} (hx : x ∉ Q)
    (hPmin : P ∈ (Q ⊔ Ideal.span {x}).minimalPrimes) :
    (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin M) K ⧸ P) =
      ringKrullDim (MvPolynomial (Fin M) K ⧸ Q) := by
  have hQP : Q ≤ P := le_trans le_sup_left hPmin.1.2
  have hht : (P.map (Ideal.Quotient.mk Q)).height = 1 :=
    height_map_eq_one_of_mem_minimalPrimes_sup_singleton hQPrime hx hPmin
  have : IsDomain (MvPolynomial (Fin M) K ⧸ Q) :=
    (Ideal.Quotient.isDomain_iff_prime Q).mpr hQPrime
  have : IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin M) K ⧸ Q)) :=
    PrimeSpectrum.irreducibleSpace
  have : Algebra.FiniteType K (MvPolynomial (Fin M) K ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Q) Ideal.Quotient.mk_surjective
  have : P.IsPrime := hPmin.1.1
  have : (P.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hdim := Ideal.height_add_ringKrullDim_quotient_of_finiteType K
    (P.map (Ideal.Quotient.mk Q))
  rw [hht, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hQP)] at hdim
  simpa using hdim

/-- For every relevant homogeneous prime ideal `Q ⊆ K[X_0, ..., X_{M-1}]` with
`HasHilbertDimDeg Q m deg`, the Krull dimension of `K[X_0, ..., X_{M-1}] ⧸ Q` is `m + 1`. -/
theorem ringKrullDim_quotient_eq_hilbertDim_add_one {M m deg : ℕ}
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hQPrime : Q.IsPrime) (hRel : ∃ i : Fin M, X i ∉ Q)
    (hQDimDeg : HasHilbertDimDeg Q m deg) :
    ringKrullDim (MvPolynomial (Fin M) K ⧸ Q) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  induction m generalizing Q deg with
  | zero =>
    rcases hRel with ⟨i₀, hi₀⟩
    let J : Ideal (MvPolynomial (Fin M) K) := Q ⊔ Ideal.span {X i₀}
    obtain ⟨t₀, c, -, hc⟩ := exists_binom_combo_of_hasHilbertDimDeg hQHom hQDimDeg
    have hJzero : ∀ t, t₀ + 1 ≤ t → hilbertFunction J t = 0 := by
      intro t ht
      have h1 := hilbertFunction_sup_span_singleton_prime hQHom hQPrime (isHomogeneous_X K i₀) hi₀ t
      have ht1 : 1 ≤ t := by omega
      simp only [ht1, ↓reduceIte] at h1
      have hconst1 : (hilbertFunction Q t : ℤ) = c 0 := by simpa using hc t (by omega)
      have hconst2 : (hilbertFunction Q (t - 1) : ℤ) = c 0 := by simpa using hc (t - 1) (by omega)
      change hilbertFunction (Q ⊔ Ideal.span {X i₀}) t = 0
      omega
    let 𝔪 : Ideal (MvPolynomial (Fin M) K) := RingHom.ker (MvPolynomial.eval (0 : Fin M → K))
    have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin M → K)) := fun r ↦ ⟨C r, by simp⟩
    have hquotK : MvPolynomial (Fin M) K ⧸ 𝔪 ≃+* K := RingHom.quotientKerEquivOfSurjective hsurj
    have h𝔪_max : 𝔪.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪).mpr
        (hquotK.toMulEquiv.isField (Field.toIsField K))
    have hJ_le_𝔪 : J ≤ 𝔪 := sup_le (homogeneous_prime_le_ker_eval_zero hQHom hQPrime)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [𝔪])))
    have h𝔪_min : 𝔪 ∈ J.minimalPrimes := by
      refine ⟨⟨h𝔪_max.isPrime, hJ_le_𝔪⟩, fun P ⟨hPPrime, hJP⟩ _ ↦ ?_⟩
      refine ker_eval_zero_le_of_forall_X_mem fun j ↦ hPPrime.mem_of_pow_mem (t₀ + 1) (hJP ?_)
      have h0 : Module.finrank K (GradedQuotient J (t₀ + 1)) = 0 := by
        rw [← hilbertFunction_def]; exact hJzero (t₀ + 1) le_rfl
      have : Subsingleton (GradedQuotient J (t₀ + 1)) := Module.finrank_zero_iff.mp h0
      exact (mkGradedQuotient_eq_zero_iff J (t₀ + 1) ⟨X j ^ (t₀ + 1),
        (mem_homogeneousSubmodule (t₀ + 1) _).mpr (isHomogeneous_X_pow j (t₀ + 1))⟩).mp
          (Subsingleton.elim _ _)
    have hdim := one_add_ringKrullDim_quotient_eq hQPrime hi₀ h𝔪_min
    have hquot : ringKrullDim (MvPolynomial (Fin M) K ⧸ 𝔪) = 0 := by
      rw [ringKrullDim_eq_of_ringEquiv hquotK]
      exact ringKrullDim_eq_zero_of_field K
    rw [hquot, add_zero] at hdim
    simpa using hdim.symm
  | succ m ih =>
    rcases hRel with ⟨i₀, hi₀⟩
    let J : Ideal (MvPolynomial (Fin M) K) := Q ⊔ Ideal.span {X i₀}
    have hJHom : J.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
      hQHom.sup (isHomogeneous_span_singleton_of_isHomogeneous (isHomogeneous_X K i₀))
    have hJlim := tendsto_hilbertFunction_sup_span_singleton hQHom hQPrime hQDimDeg (Nat.succ_pos m)
      (isHomogeneous_X K i₀) hi₀
    simp only [Nat.add_sub_cancel, Nat.cast_one, mul_one] at hJlim
    obtain ⟨L, hL_props, hL_prod, hL_hilb⟩ := exists_graded_prime_filtration J hJHom
    have hterm_le : ∀ p ∈ L, ∀ t,
        (if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0) ≤ hilbertFunction J t := fun p hp t ↦
      hL_hilb t ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hex_m : ∃ p ∈ L, (∃ j : Fin M, X j ∉ p.1) ∧ ∃ d, HasHilbertDimDeg p.1 m d := by
      by_contra hall
      push Not at hall
      have hterm0 : ∀ p ∈ L, Tendsto (fun t : ℕ ↦
          ((if p.2 ≤ t then hilbertFunction p.1 (t - p.2) else 0 : ℕ) : ℝ) *
            (m.factorial : ℝ) / (t : ℝ) ^ m) atTop (𝓝 0) := by
        intro p hp
        by_cases hrelP : ∃ j : Fin M, X j ∉ p.1
        · obtain ⟨mP, dP, hPdim⟩ :=
            exists_hasHilbertDimDeg_of_relevant_prime (hL_props p hp).1 (hL_props p hp).2.1 hrelP
          have hle_m : mP ≤ m := hilbertDim_le_of_le_tendsto hPdim (hterm_le p hp) hJlim
          exact tendsto_shifted_hilbertFunction_zero_of_lt hPdim
            (lt_of_le_of_ne hle_m fun heq ↦ hall p hp hrelP dP (heq ▸ hPdim))
        · push Not at hrelP
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (p.2 + 1)] with t ht
          simp [show p.2 ≤ t by omega,
            hilbertFunction_eq_zero_of_forall_X_mem hrelP (show 1 ≤ t - p.2 by omega)]
      have hsum0' : Tendsto (fun t : ℕ ↦
          (hilbertFunction J t : ℝ) * (m.factorial : ℝ) / (t : ℝ) ^ m) atTop (𝓝 0) :=
        (tendsto_list_sum_zero hterm0).congr' (Eventually.of_forall fun t ↦ by rw [← hL_hilb t])
      have hdeg0 : (deg : ℝ) = 0 := tendsto_nhds_unique hJlim hsum0'
      have hdeg_pos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hQDimDeg.one_le_deg
      linarith
    rcases hex_m with ⟨p₀, hp₀L, hrel_p₀, d₀, hp₀_dim⟩
    have : p₀.1.IsPrime := (hL_props p₀ hp₀L).2.1
    obtain ⟨P, hP_min, hP_le_p₀⟩ := Ideal.exists_minimalPrimes_le (hL_props p₀ hp₀L).2.2
    have hP_hom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
      hJHom.isHomogeneous_of_mem_minimalPrimes hP_min
    have hP_prime : P.IsPrime := hP_min.1.1
    have hP_rel : ∃ j : Fin M, X j ∉ P :=
      let ⟨j, hj⟩ := hrel_p₀; ⟨j, fun hmem ↦ hj (hP_le_p₀ hmem)⟩
    obtain ⟨mP, dP, hP_dim⟩ := exists_hasHilbertDimDeg_of_relevant_prime hP_hom hP_prime hP_rel
    obtain ⟨q, hqL, hqP⟩ :=
      exists_mem_list_le_of_prod_le hP_prime (le_trans hL_prod hP_min.1.2)
    have hEqP : P = q.1 :=
      le_antisymm (hP_min.2 ⟨(hL_props q hqL).2.1, (hL_props q hqL).2.2⟩ hqP) hqP
    have hmP_eq : mP = m := le_antisymm
      (hilbertDim_le_of_le_tendsto (hEqP ▸ hP_dim) (hterm_le q hqL) hJlim)
      (hilbertDim_le_of_le_tendsto (a := 0) hp₀_dim
        (fun t ↦ by simpa using hilbertFunction_anti hP_le_p₀ t) hP_dim.tendsto)
    subst hmP_eq
    have hP_krull := ih hP_hom hP_prime hP_rel hP_dim
    have hdim := one_add_ringKrullDim_quotient_eq hQPrime hi₀ hP_min
    rw [hP_krull] at hdim
    rw [← hdim]; norm_cast; omega

private lemma list_map_sum_eq_sum_get {α : Type*} (L : List α) (g : α → ℕ) :
    (L.map g).sum = ∑ i : Fin L.length, g (L.get i) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    change g a + (rest.map g).sum = ∑ i : Fin (rest.length + 1), g ((a :: rest).get i)
    rw [Fin.sum_univ_succ, ih]
    rfl

/-- **Theorem BD (Effective Graded Bézout Decomposition)**: given a relevant homogeneous prime ideal
`I ⊆ K[X_0, ..., X_{M-1}]` with `HasHilbertDimDeg I n deg` (`n ≥ 1`) and a homogeneous polynomial
`F` of degree `D` with `F ∉ I`, the finite set of minimal primes `Pset` of `I ⊔ Ideal.span {F}`
consists exclusively of relevant homogeneous prime ideals of Hilbert dimension `n - 1` whose
projective degrees sum to at most `deg * D` and whose projective zero loci cover
`V(I) ∩ V(F)`. -/
theorem exists_minimalPrimes_bezout_decomp {M n deg D : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, X i ∉ I)
    (hIDimDeg : HasHilbertDimDeg I n deg) (hn : 1 ≤ n)
    {F : MvPolynomial (Fin M) K} (hF : F.IsHomogeneous D) (hFI : F ∉ I) :
    ∃ (Pset : Finset (Ideal (MvPolynomial (Fin M) K)))
      (degOf : Ideal (MvPolynomial (Fin M) K) → ℕ),
      (∀ P ∈ Pset, P ∈ (I ⊔ Ideal.span {F}).minimalPrimes) ∧
      (∀ P, P ∈ (I ⊔ Ideal.span {F}).minimalPrimes → P ∈ Pset) ∧
      (∀ P ∈ Pset,
        P.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧
        P.IsPrime ∧
        (∃ i : Fin M, X i ∉ P) ∧
        I ≤ P ∧ F ∈ P ∧
        HasHilbertDimDeg P (n - 1) (degOf P)) ∧
      (∑ P ∈ Pset, degOf P) ≤ deg * D ∧
      ∀ p : ℙ K (Fin M → K),
        p ∈ Projectivization.idealZeroLocus I →
        MvPolynomial.eval p.rep F = 0 →
        ∃ P ∈ Pset, p ∈ Projectivization.idealZeroLocus P := by
  classical
  let J : Ideal (MvPolynomial (Fin M) K) := I ⊔ Ideal.span {F}
  have hJHom : J.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
    hIHom.sup (isHomogeneous_span_singleton_of_isHomogeneous hF)
  have hfin : J.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin M) K) J
  let Pset : Finset (Ideal (MvPolynomial (Fin M) K)) := hfin.toFinset
  have hmem_Pset : ∀ P, P ∈ Pset ↔ P ∈ J.minimalPrimes := fun P ↦ Set.Finite.mem_toFinset hfin
  have hI_krull := ringKrullDim_quotient_eq_hilbertDim_add_one hIHom hIPrime hIRel hIDimDeg
  have hP_info : ∀ P ∈ Pset,
      P.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧
      P.IsPrime ∧ (∃ i : Fin M, X i ∉ P) ∧ I ≤ P ∧ F ∈ P ∧
      ∃ d, HasHilbertDimDeg P (n - 1) d := by
    intro P hP
    have hPmin : P ∈ J.minimalPrimes := (hmem_Pset P).mp hP
    have hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
      hJHom.isHomogeneous_of_mem_minimalPrimes hPmin
    have hPPrime : P.IsPrime := hPmin.1.1
    have hIP : I ≤ P := le_trans le_sup_left hPmin.1.2
    have hFP : F ∈ P := (le_trans le_sup_right hPmin.1.2) (Ideal.subset_span (Set.mem_singleton F))
    have hdim := one_add_ringKrullDim_quotient_eq hIPrime hFI hPmin
    rw [hI_krull] at hdim
    have hP_krull : ringKrullDim (MvPolynomial (Fin M) K ⧸ P) = (n : WithBot ℕ∞) := by
      have h1 : (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin M) K ⧸ P) =
          (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) := by
        simpa [Nat.cast_add, add_comm] using hdim
      cases hval : ringKrullDim (MvPolynomial (Fin M) K ⧸ P) with
      | bot =>
        rw [hval] at h1
        have hbot : (1 : WithBot ℕ∞) + ⊥ = ⊥ := rfl
        rw [hbot] at h1
        have h1' : (⊥ : WithBot ℕ∞) = (((1 + n : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          h1.trans (by norm_cast)
        exact False.elim (WithBot.bot_ne_coe h1')
      | coe a =>
        cases a with
        | top =>
          rw [hval] at h1
          have htop : (1 : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) =
              ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
          rw [htop] at h1
          have h1' : (⊤ : ℕ∞) = ((1 + n : ℕ) : ℕ∞) :=
            WithBot.coe_injective (h1.trans (by norm_cast))
          exact False.elim (ENat.top_ne_natCast (1 + n) h1')
        | coe k =>
          rw [hval] at h1
          have hnat : 1 + k = 1 + n := by exact_mod_cast h1
          have hk : k = n := by omega
          subst hk; rfl
    have hPRel : ∃ i : Fin M, X i ∉ P := by
      by_contra hall
      push Not at hall
      let 𝔪 : Ideal (MvPolynomial (Fin M) K) := RingHom.ker (MvPolynomial.eval (0 : Fin M → K))
      have hP_eq_𝔪 : P = 𝔪 :=
        le_antisymm (homogeneous_prime_le_ker_eval_zero hPHom hPPrime)
          (ker_eval_zero_le_of_forall_X_mem hall)
      have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin M → K)) := fun r ↦ ⟨C r, by simp⟩
      have h0 : ringKrullDim (MvPolynomial (Fin M) K ⧸ P) = 0 := by
        rw [hP_eq_𝔪, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
        exact ringKrullDim_eq_zero_of_field K
      rw [h0] at hP_krull
      have : (0 : ℕ) = n := by exact_mod_cast hP_krull
      omega
    obtain ⟨mP, dP, hPdim⟩ := exists_hasHilbertDimDeg_of_relevant_prime hPHom hPPrime hPRel
    have hkrullP := ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime hPRel hPdim
    rw [hP_krull] at hkrullP
    have hmP : mP + 1 = n := by exact_mod_cast hkrullP.symm
    have hmP' : mP = n - 1 := by omega
    subst hmP'
    exact ⟨hPHom, hPPrime, hPRel, hIP, hFP, dP, hPdim⟩
  let degOf : Ideal (MvPolynomial (Fin M) K) → ℕ := fun P ↦
    if hP : P ∈ Pset then (hP_info P hP).2.2.2.2.2.choose else 0
  have hdegOf_spec : ∀ P (hP : P ∈ Pset), HasHilbertDimDeg P (n - 1) (degOf P) := fun P hP ↦ by
    simp only [degOf, hP, ↓reduceDIte]
    exact (hP_info P hP).2.2.2.2.2.choose_spec
  have hsum_deg : (∑ P ∈ Pset, degOf P) ≤ deg * D := by
    obtain ⟨L, hL_props, hL_prod, hL_hilb⟩ := exists_graded_prime_filtration J hJHom
    have hJlim := tendsto_hilbertFunction_sup_span_singleton hIHom hIPrime hIDimDeg hn hF hFI
    have hmem_L : ∀ P ∈ Pset, ∃ i : Fin L.length, (L.get i).1 = P := by
      intro P hP
      have hPmin : P ∈ J.minimalPrimes := (hmem_Pset P).mp hP
      obtain ⟨q, hqL, hqP⟩ :=
        exists_mem_list_le_of_prod_le hPmin.1.1 (le_trans hL_prod hPmin.1.2)
      have hEq : P = q.1 :=
        le_antisymm (hPmin.2 ⟨(hL_props q hqL).2.1, (hL_props q hqL).2.2⟩ hqP) hqP
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hqL
      exact ⟨i, (congrArg Prod.fst hi).trans hEq.symm⟩
    by_cases hPset_empty : Pset = ∅
    · simp [hPset_empty]
    · obtain ⟨P₀, hP₀⟩ := Finset.ne_empty_iff_nonempty.mp hPset_empty
      obtain ⟨i₀, -⟩ := hmem_L P₀ hP₀
      let pick : Ideal (MvPolynomial (Fin M) K) → Fin L.length := fun P ↦
        if hP : P ∈ Pset then (hmem_L P hP).choose else i₀
      have hpick_eq : ∀ P (hP : P ∈ Pset), (L.get (pick P)).1 = P := fun P hP ↦ by
        simp only [pick, hP, ↓reduceDIte]; exact (hmem_L P hP).choose_spec
      have hpick_inj : Set.InjOn pick (Pset : Set (Ideal (MvPolynomial (Fin M) K))) := by
        intro P₁ hP₁ P₂ hP₂ heq
        have h1 := hpick_eq P₁ hP₁; rw [heq] at h1; exact h1.symm.trans (hpick_eq P₂ hP₂)
      have hle_sum : ∀ t : ℕ,
          ∑ P ∈ Pset,
            (if (L.get (pick P)).2 ≤ t then hilbertFunction P (t - (L.get (pick P)).2) else 0) ≤
            hilbertFunction J t := by
        intro t
        rw [hL_hilb t, list_map_sum_eq_sum_get]
        let fterm : Fin L.length → ℕ := fun i ↦
          if (L.get i).2 ≤ t then hilbertFunction (L.get i).1 (t - (L.get i).2) else 0
        calc ∑ P ∈ Pset,
              (if (L.get (pick P)).2 ≤ t then hilbertFunction P (t - (L.get (pick P)).2) else 0)
            = ∑ P ∈ Pset, fterm (pick P) :=
              Finset.sum_congr rfl fun P hP ↦ by simp only [fterm, hpick_eq P hP]
          _ = ∑ i ∈ Pset.image pick, fterm i :=
              (Finset.sum_image (f := fterm) (fun P₁ hP₁ P₂ hP₂ heq ↦ hpick_inj hP₁ hP₂ heq)).symm
          _ ≤ ∑ i : Fin L.length, fterm i :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hlhs_lim : Tendsto (fun t : ℕ ↦
          ((∑ P ∈ Pset, if (L.get (pick P)).2 ≤ t then
              hilbertFunction P (t - (L.get (pick P)).2) else 0 : ℕ) : ℝ) *
            ((n - 1).factorial : ℝ) / (t : ℝ) ^ (n - 1))
          atTop (𝓝 (∑ P ∈ Pset, (degOf P : ℝ))) := by
        refine (tendsto_finsetSum Pset fun P hP ↦
          tendsto_shifted_hilbertFunction (a := (L.get (pick P)).2) (hdegOf_spec P hP)).congr'
            (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
      have hreal_le : (∑ P ∈ Pset, (degOf P : ℝ)) ≤ (deg : ℝ) * (D : ℝ) :=
        le_of_tendsto_of_tendsto hlhs_lim hJlim (Eventually.of_forall fun t ↦
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle_sum t)) (by positivity))
            (by positivity))
      exact_mod_cast hreal_le
  refine ⟨Pset, degOf, fun P hP ↦ (hmem_Pset P).mp hP, fun P hP ↦ (hmem_Pset P).mpr hP,
    fun P hP ↦ by
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hP_info P hP
      exact ⟨h1, h2, h3, h4, h5, hdegOf_spec P hP⟩,
    hsum_deg, fun p hpI hpF ↦ ?_⟩
  let 𝔭 : Ideal (MvPolynomial (Fin M) K) := RingHom.ker (MvPolynomial.eval p.rep)
  have : 𝔭.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval p.rep)
  have hJ_le_𝔭 : J ≤ 𝔭 := sup_le
    (fun g hg ↦ (Projectivization.mem_idealZeroLocus_iff_eval_rep hIHom p).mp hpI g hg)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpF))
  obtain ⟨P, hPmin, hP_le_𝔭⟩ := Ideal.exists_minimalPrimes_le hJ_le_𝔭
  have hP_mem : P ∈ Pset := (hmem_Pset P).mpr hPmin
  exact ⟨P, hP_mem, (Projectivization.mem_idealZeroLocus_iff_eval_rep (hP_info P hP_mem).1 p).mpr
    fun g hg ↦ hP_le_𝔭 hg⟩

end KrullAndBezout

end MvPolynomial
