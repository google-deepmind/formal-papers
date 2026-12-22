module

public import PaperLib.Combinatorics.BooleanFunction.LinearThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.SignCubeArrangement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Littlewood--Offord Concentration and Zuev's Asymptotic Theorem

Proves the Erdős--Sperner Littlewood--Offord point-concentration inequality, the central binomial
estimate $\binom{s}{\lfloor s / 2 \rfloor} / 2^s \le 2 / \sqrt{s}$, random two-block sign-matrix
rowspace sparsity, and Zuev's (1989) asymptotic theorem
$\lim_{d \to \infty} d^{-2} \log_2 M(d) = \lim_{d \to \infty} d^{-2} \log_2 T(d) = 1$
together with the corresponding signed-permutation equivalence-class limits.

## Main declarations

- `BooleanFunction.card_boolSignVec_dotProduct_eq_le`,
  `BooleanFunction.choose_half_div_two_pow_le`.
- `BooleanFunction.eventually_le_logb_two_selfDualThresholdCount`,
  `BooleanFunction.tendsto_logb_two_selfDualThresholdCount_div_sq`,
  `BooleanFunction.tendsto_logb_two_thresholdCount_div_sq`,
  `BooleanFunction.tendsto_logb_two_selfDualThresholdClassCount_div_sq`,
  `BooleanFunction.tendsto_logb_two_thresholdClassCount_div_sq`.

## References

* Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
  arXiv:2210.12405 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### Erdős--Sperner Littlewood--Offord Inequality and Central Binomial Bound -/

section SpernerLittlewoodOfford

/-- Erdős--Sperner Littlewood--Offord inequality: for any $\alpha \in \mathbb{R}^p$ with
$s = |\{i \mid \alpha_i \ne 0\}|$ and any $t \in \mathbb{R}$, at most $2^{p - s}
\binom{s}{\lfloor s / 2 \rfloor}$ sign vectors $c \in \{-1, +1\}^p$ satisfy
$\langle \alpha, c \rangle = t$. -/
theorem card_boolSignVec_dotProduct_eq_le {p : ℕ} (α : Fin p → ℝ) (t : ℝ)
    [DecidablePred fun c : Fin p → Bool ↦ α ⬝ᵥ boolSignVec c = t]
    [DecidablePred fun i : Fin p ↦ α i ≠ 0] :
    (Finset.univ.filter fun c : Fin p → Bool ↦ α ⬝ᵥ boolSignVec c = t).card ≤
      2 ^ (p - (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card) *
        (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card.choose
          ((Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card / 2) := by
  classical
  let I : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ α i ≠ 0; let s := I.card
  let res : (Fin p → Bool) → (↥I → Bool) := fun c i ↦ c i.val
  have hdot : ∀ c : Fin p → Bool,
      α ⬝ᵥ boolSignVec c = ∑ i : ↥I, α i.val * boolSignVec (res c) i := fun c ↦ by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin p ↦ α i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ α i ≠ 0), α i * boolSignVec c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero, ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [res, boolSignVec_apply]
  let S_all := Finset.univ.filter fun c : Fin p → Bool ↦ α ⬝ᵥ boolSignVec c = t
  let S_I := Finset.univ.filter fun u : ↥I → Bool ↦ ∑ i : ↥I, α i.val * boolSignVec u i = t
  have hfib : ∀ u ∈ S_I, (S_all.filter fun c ↦ res c = u).card = 2 ^ (p - s) := fun u hu ↦ by
    let e : ↥(S_all.filter fun c ↦ res c = u) ≃ ({j : Fin p // j ∉ I} → Bool) :=
      { toFun := fun c j ↦ c.val j.val
        invFun := fun v ↦ ⟨fun i ↦ if hi : i ∈ I then u ⟨i, hi⟩ else v ⟨i, hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hdot, show res (fun i ↦ if hi : i ∈ I then u ⟨i, hi⟩ else v ⟨i, hi⟩) = u from
              funext fun ⟨i, hi⟩ ↦ by simp [res, hi]]
            exact (Finset.mem_filter.mp hu).2⟩, funext fun ⟨i, hi⟩ ↦ by simp [res, hi]⟩⟩
        left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ I
          · simp [hi, ← congr_fun (Finset.mem_filter.mp hc).2 ⟨i, hi⟩, res]
          · simp [hi])
        right_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hcard_eq : S_all.card = S_I.card * 2 ^ (p - s) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := res) (s := S_all) (t := S_I) fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← hdot c]; exact (Finset.mem_filter.mp hc).2⟩,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hS_le : S_I.card ≤ s.choose (s / 2) := by
    let Φ : (↥I → Bool) → Finset ↥I :=
      fun u ↦ Finset.univ.filter fun i ↦ 0 < α i.val * boolSignVec u i
    have hα_ne : ∀ i : ↥I, α i.val ≠ 0 := fun i ↦ (Finset.mem_filter.mp i.property).2
    have hΦ_inj : Function.Injective Φ := fun u₁ u₂ hΦ ↦ funext fun i ↦ by
      have hmem : (i ∈ Φ u₁) ↔ (i ∈ Φ u₂) := by rw [hΦ]
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; by_contra hne
      have hflip : boolSignVec u₂ i = -boolSignVec u₁ i := by
        cases hu₁ : u₁ i <;> cases hu₂ : u₂ i <;> simp_all [boolSignVec_apply]
      rw [hflip, mul_neg] at hmem
      have hnz : α i.val * boolSignVec u₁ i ≠ 0 :=
        mul_ne_zero (hα_ne i) (by cases h : u₁ i <;> simp [boolSignVec_apply, h])
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · exact absurd (hmem.mpr (neg_pos.mpr hneg)) (not_lt.mpr hneg.le)
      · exact absurd (hmem.mp hpos) (not_lt.mpr (neg_nonpos.mpr hpos.le))
    let β : ↥I → ℝ := fun i ↦ |α i.val|
    have hsum_Φ : ∀ u : ↥I → Bool,
        ∑ i : ↥I, α i.val * boolSignVec u i = 2 * (∑ i ∈ Φ u, β i) - ∑ i : ↥I, β i := fun u ↦ by
      have hterm : ∀ i : ↥I,
          α i.val * boolSignVec u i = (if i ∈ Φ u then 2 * β i else 0) - β i := by
        intro i; have habs : |α i.val * boolSignVec u i| = β i := by
          rw [abs_mul, show |boolSignVec u i| = 1 by cases h : u i <;> simp [boolSignVec_apply, h],
            mul_one]
        by_cases hi : i ∈ Φ u
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← habs,
            abs_of_pos (Finset.mem_filter.mp hi).2]; ring
        · have hle : α i.val * boolSignVec u i ≤ 0 := by
            have := hi; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact not_lt.mp this
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← habs, abs_of_nonpos hle]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.mul_sum]
    let 𝒜 : Finset (Finset ↥I) := S_I.image Φ
    have h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ↥I)) := fun A₁ hA₁ A₂ hA₂ hne hsub ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₁) with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₂) with ⟨u₂, hu₂, rfl⟩
      have heq1 := (Finset.mem_filter.mp hu₁).2; rw [hsum_Φ u₁] at heq1
      have heq2 := (Finset.mem_filter.mp hu₂).2; rw [hsum_Φ u₂] at heq2
      have hdiff_ne : (Φ u₂ \ Φ u₁).Nonempty := Finset.nonempty_of_ne_empty fun h0 ↦
        hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h0))
      have hsum_sdiff : ∑ i ∈ Φ u₁, β i + ∑ i ∈ Φ u₂ \ Φ u₁, β i = ∑ i ∈ Φ u₂, β i := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
      linarith [Finset.sum_pos (fun i _ ↦ abs_pos.mpr (hα_ne i)) hdiff_ne]
    calc S_I.card = 𝒜.card := (Finset.card_image_of_injective S_I hΦ_inj).symm
      _ ≤ s.choose (s / 2) := by simpa [Fintype.card_coe] using h𝒜.sperner
  rw [← show S_all.card = (Finset.filter (fun c : Fin p → Bool ↦ α ⬝ᵥ boolSignVec c = t)
      Finset.univ).card from congr_arg Finset.card (by ext c; simp [S_all]), hcard_eq, mul_comm,
    ← show s = (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card from
      congr_arg Finset.card (by ext i; simp [I])]
  exact Nat.mul_le_mul_left _ hS_le

private lemma centralBinom_div_four_pow_le (m : ℕ) :
    ((2 * m).choose m : ℝ) / 4 ^ m ≤ 1 / Real.sqrt (2 * m + 1) := by
  have hsq : (2 * m + 1 : ℝ) * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 ≤ 1 := by
    induction m with | zero => norm_num | succ m ih =>
      have hrec : ((m + 1 : ℝ)) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * m + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      let u : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
      have hstep : ((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1) =
          (2 * (m : ℝ) + 1) / (2 * m + 2) * u := by
        dsimp only [u]; rw [pow_succ']; field_simp [hm1.ne']; linarith [hrec]
      have hfrac : ((2 * (m : ℝ) + 3) * (2 * m + 1)) / (2 * m + 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * (((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1)) ^ 2
          = ((2 * (m : ℝ) + 3) * (2 * m + 1) / (2 * m + 2) ^ 2) * ((2 * m + 1) * u ^ 2) := by
            rw [hstep, Nat.cast_add, Nat.cast_one]; field_simp [hne]; ring
        _ ≤ 1 * 1 := mul_le_mul hfrac ih (by positivity) zero_le_one
        _ = 1 := one_mul 1
  have hle : Real.sqrt (2 * m + 1) * (((2 * m).choose m : ℝ) / 4 ^ m) ≤ 1 := by
    by_contra hlt; push Not at hlt
    have : 1 < (Real.sqrt (2 * m + 1) * (((2 * m).choose m : ℝ) / 4 ^ m)) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith

/-- Central binomial estimate: for every integer $s \ge 1$, $\binom{s}{\lfloor s / 2 \rfloor} /
2^s \le 2 / \sqrt{s}$. -/
theorem choose_half_div_two_pow_le {s : ℕ} (hs : 1 ≤ s) :
    (s.choose (s / 2) : ℝ) / 2 ^ s ≤ 2 / Real.sqrt s := by
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right m zero_lt_two, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    refine (centralBinom_div_four_pow_le m).trans ?_
    have hpos : (0 : ℝ) < Real.sqrt (2 * m : ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast hs)
    calc (1 : ℝ) / Real.sqrt (2 * m + 1) ≤ 1 / Real.sqrt (2 * m : ℕ) :=
          div_le_div_of_nonneg_left zero_le_one hpos (Real.sqrt_le_sqrt (by push_cast; linarith))
      _ ≤ 2 / Real.sqrt (2 * m : ℕ) := div_le_div_of_nonneg_right (by norm_num) hpos.le
  · have hchoose : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ,
        show (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1),
            show 2 * m + 1 - m = m + 1 by omega]]; ring
    have heq : ((2 * m + 1).choose m : ℝ) / 2 ^ (2 * m + 1) =
        ((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1) := by
      rw [show (2 : ℝ) ^ (2 * m + 1) = 4 ^ (m + 1) / 2 by rw [pow_succ, pow_mul]; norm_num; ring,
        hchoose]; push_cast; ring
    rw [show (2 * m + 1) / 2 = m by omega, heq]
    refine (centralBinom_div_four_pow_le (m + 1)).trans ?_
    have hpos : (0 : ℝ) < Real.sqrt (2 * m + 1 : ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast hs)
    calc (1 : ℝ) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / Real.sqrt (2 * m + 1 : ℕ) :=
          div_le_div_of_nonneg_left zero_le_one hpos (Real.sqrt_le_sqrt (by push_cast; linarith))
      _ ≤ 2 / Real.sqrt (2 * m + 1 : ℕ) := div_le_div_of_nonneg_right (by norm_num) hpos.le

end SpernerLittlewoodOfford

/-! ### Zuev's Asymptotic Theorem -/

section ZuevAsymptotics

private def signMat {p q : ℕ} (M : Fin p → Fin q → Bool) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ boolSignVec (M i) j

private def blockSplitEquiv (p d d₁ d₂ : ℕ) (hd : d₁ + d₂ = d) :
    (Fin p → Fin d → Bool) ≃ (Fin p → Fin d₁ → Bool) × (Fin p → Fin d₂ → Bool) where
  toFun M := (fun i j₁ ↦ M i ⟨j₁.val, by omega⟩, fun i j₂ ↦ M i ⟨d₁ + j₂.val, by omega⟩)
  invFun q i j := if h : j.val < d₁ then q.1 i ⟨j.val, h⟩ else q.2 i ⟨j.val - d₁, by omega⟩
  left_inv M := funext fun i ↦ funext fun j ↦ by
    by_cases h : j.val < d₁
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
  right_inv q := Prod.ext (funext fun i ↦ funext fun j₁ ↦ by simp [j₁.isLt])
    (funext fun i ↦ funext fun j₂ ↦ by
      have hn : ¬ d₁ + j₂.val < d₁ := by omega
      simp only [hn, ↓reduceDIte]
      exact congrArg (q.2 i) (Fin.ext (Nat.add_sub_cancel_left d₁ j₂.val)))

private lemma vecMul_signMat_split_fst {p d d₁ d₂ : ℕ} (hd : d₁ + d₂ = d)
    (M₁ : Fin p → Fin d₁ → Bool) (M₂ : Fin p → Fin d₂ → Bool) (α : Fin p → ℝ) (j₁ : Fin d₁) :
    Matrix.vecMul α (signMat ((blockSplitEquiv p d d₁ d₂ hd).symm (M₁, M₂))) ⟨j₁.val, by omega⟩ =
      Matrix.vecMul α (signMat M₁) j₁ := by
  simp [Matrix.vecMul, dotProduct, signMat, blockSplitEquiv, boolSignVec_apply, j₁.isLt]

private lemma vecMul_signMat_split_snd {p d d₁ d₂ : ℕ} (hd : d₁ + d₂ = d)
    (M₁ : Fin p → Fin d₁ → Bool) (M₂ : Fin p → Fin d₂ → Bool) (α : Fin p → ℝ) (j₂ : Fin d₂) :
    Matrix.vecMul α (signMat ((blockSplitEquiv p d d₁ d₂ hd).symm (M₁, M₂)))
        ⟨d₁ + j₂.val, by omega⟩ = Matrix.vecMul α (signMat M₂) j₂ := by
  have hn : ¬ d₁ + j₂.val < d₁ := by omega
  simp [Matrix.vecMul, dotProduct, signMat, blockSplitEquiv, boolSignVec_apply, hn]

private lemma vecMul_signMat_split_mem_range_iff {p d d₁ d₂ : ℕ} (hd : d₁ + d₂ = d)
    (M₁ : Fin p → Fin d₁ → Bool) (M₂ : Fin p → Fin d₂ → Bool) (α : Fin p → ℝ) :
    Matrix.vecMul α (signMat ((blockSplitEquiv p d d₁ d₂ hd).symm (M₁, M₂))) ∈
        Set.range (@boolSignVec (Fin d)) ↔
      Matrix.vecMul α (signMat M₁) ∈ Set.range (@boolSignVec (Fin d₁)) ∧
        Matrix.vecMul α (signMat M₂) ∈ Set.range (@boolSignVec (Fin d₂)) := by
  simp only [mem_range_boolSignVec_iff]
  refine ⟨fun h ↦ ⟨fun j₁ ↦ ?_, fun j₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ j ↦ ?_⟩
  · rw [← vecMul_signMat_split_fst hd M₁ M₂ α j₁]; exact h ⟨j₁.val, by omega⟩
  · rw [← vecMul_signMat_split_snd hd M₁ M₂ α j₂]; exact h ⟨d₁ + j₂.val, by omega⟩
  · by_cases hj : j.val < d₁
    · have := h₁ ⟨j.val, hj⟩; rwa [← vecMul_signMat_split_fst hd M₁ M₂ α ⟨j.val, hj⟩] at this
    · have := h₂ ⟨j.val - d₁, by omega⟩
      have hjeq : (⟨d₁ + (j.val - d₁), by omega⟩ : Fin d) = j := Fin.ext (by simp; omega)
      rw [← hjeq]; rwa [← vecMul_signMat_split_snd hd M₁ M₂ α ⟨j.val - d₁, by omega⟩] at this

private lemma exists_mem_span_prefix_of_not_linearIndependent {p : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] {v : Fin p → V} (h : ¬ LinearIndependent ℝ v) :
    ∃ k : Fin p, v k ∈ Submodule.span ℝ {x | ∃ j : Fin p, j < k ∧ v j = x} := by
  by_contra hcon; push Not at hcon
  have hpref : ∀ m (hm : m ≤ p),
      LinearIndependent ℝ (fun j : Fin m ↦ v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
    intro m hm; induction m with | zero => exact linearIndependent_empty_type | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hm); rw [Fintype.linearIndependent_iff] at ihm ⊢
      intro c hc
      have hltp : ∀ j : Fin m, j.val < p := fun j ↦ Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)
      have hcm : c ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        by_contra hne
        have hsum : ∑ j : Fin m, c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ • v ⟨j.val, hltp j⟩ +
            c ⟨m, Nat.lt_succ_self m⟩ • v ⟨m, hm⟩ = 0 := by
          rw [Fin.sum_univ_castSucc] at hc; exact hc
        have h1 := eq_neg_of_add_eq_zero_right hsum
        have hv_eq : v ⟨m, hm⟩ = ∑ j : Fin m,
            (-(c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ / c ⟨m, Nat.lt_succ_self m⟩)) •
              v ⟨j.val, hltp j⟩ := by
          have h2 : v ⟨m, hm⟩ = (c ⟨m, Nat.lt_succ_self m⟩)⁻¹ •
              (-∑ j : Fin m, c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ • v ⟨j.val, hltp j⟩) := by
            rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul, ← neg_smul]; congr 1; ring
        have hmem : v ⟨m, hm⟩ ∈ Submodule.span ℝ {x | ∃ j : Fin p, j < ⟨m, hm⟩ ∧ v j = x} := by
          rw [hv_eq]; exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, hltp j⟩, j.isLt, rfl⟩)
        exact hcon ⟨m, hm⟩ hmem
      have hsum0 : ∑ j : Fin m, c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ • v ⟨j.val, hltp j⟩ = 0 := by
        rw [Fin.sum_univ_castSucc] at hc; have hlast : c (Fin.last m) = 0 := hcm
        rw [hlast, zero_smul, add_zero] at hc; exact hc
      have hrest := ihm (fun j ↦ c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hsum0
      intro i; by_cases hi : i.val < m
      · exact hrest ⟨i.val, hi⟩
      · exact (show i = ⟨m, Nat.lt_succ_self m⟩ from
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp hi))) ▸ hcm
  exact h (hpref p le_rfl)

private lemma sum_two_pow_range_lt (p : ℕ) : ∑ k ∈ Finset.range p, 2 ^ k < 2 ^ p := by
  induction p with | zero => simp | succ p ih => rw [Finset.sum_range_succ, pow_succ]; omega

private noncomputable def badRankM₁ (p d₁ : ℕ) : Finset (Fin p → Fin d₁ → Bool) := by
  classical
  exact Finset.univ.filter fun M₁ : Fin p → Fin d₁ → Bool ↦
    ¬ LinearIndependent ℝ (fun i ↦ boolSignVec (M₁ i))

private lemma mem_badRankM₁ {p d₁ : ℕ} {M₁ : Fin p → Fin d₁ → Bool} :
    M₁ ∈ badRankM₁ p d₁ ↔ ¬ LinearIndependent ℝ (fun i ↦ boolSignVec (M₁ i)) := by
  classical
  rw [badRankM₁]; simp

private noncomputable def badSupportM₂ (K p d₁ d₂ : ℕ) (M₁ : Fin p → Fin d₁ → Bool) :
    Finset (Fin p → Fin d₂ → Bool) := by
  classical
  exact Finset.univ.filter fun M₂ : Fin p → Fin d₂ → Bool ↦ ∃ α : Fin p → ℝ,
    K + 1 ≤ (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card ∧
    Matrix.vecMul α (signMat M₁) ∈ Set.range (@boolSignVec (Fin d₁)) ∧
    Matrix.vecMul α (signMat M₂) ∈ Set.range (@boolSignVec (Fin d₂))

private lemma mem_badSupportM₂ {K p d₁ d₂ : ℕ} {M₁ : Fin p → Fin d₁ → Bool}
    {M₂ : Fin p → Fin d₂ → Bool} : M₂ ∈ badSupportM₂ K p d₁ d₂ M₁ ↔ ∃ α : Fin p → ℝ,
      K + 1 ≤ (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card ∧
      Matrix.vecMul α (signMat M₁) ∈ Set.range (@boolSignVec (Fin d₁)) ∧
      Matrix.vecMul α (signMat M₂) ∈ Set.range (@boolSignVec (Fin d₂)) := by
  classical
  rw [badSupportM₂]; simp

private lemma card_badRank_le {p d₁ : ℕ} (hd₁ : p + 3 ≤ d₁) :
    (badRankM₁ p d₁).card * 8 < 2 ^ (p * d₁) := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [show badRankM₁ 0 d₁ = ∅ from Finset.eq_empty_of_forall_notMem fun _ h ↦
      mem_badRankM₁.mp h linearIndependent_empty_type]; simp
  · let B : Fin p → Finset (Fin p → Fin d₁ → Bool) := fun k ↦ Finset.univ.filter fun M₁ ↦
      boolSignVec (M₁ k) ∈ Submodule.span ℝ {x | ∃ j : Fin p, j < k ∧ boolSignVec (M₁ j) = x}
    have hsub : badRankM₁ p d₁ ⊆ Finset.univ.biUnion B := fun M₁ hM₁ ↦ by
      rcases exists_mem_span_prefix_of_not_linearIndependent (mem_badRankM₁.mp hM₁) with ⟨k, hk⟩
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hBk : ∀ k : Fin p, (B k).card ≤ 2 ^ ((p - 1) * d₁) * 2 ^ k.val := fun k ↦ by
      let rest : (Fin p → Fin d₁ → Bool) → ({i : Fin p // i ≠ k} → Fin d₁ → Bool) :=
        fun M i ↦ M i.val
      let W : ({i : Fin p // i ≠ k} → Fin d₁ → Bool) → Submodule ℝ (Fin d₁ → ℝ) := fun q ↦
        Submodule.span ℝ (Set.range fun j : Fin k.val ↦
          boolSignVec (q ⟨⟨j.val, Nat.lt_trans j.isLt k.isLt⟩, Fin.ne_of_lt j.isLt⟩))
      have hfib : ∀ q ∈ (B k).image rest, ((B k).filter fun M ↦ rest M = q).card ≤ 2 ^ k.val := by
        intro q _; have hinj : Set.InjOn (fun (M : Fin p → Fin d₁ → Bool) ↦ M k)
            ↑((B k).filter fun M ↦ rest M = q) := fun M₁ h₁ M₂ h₂ hk_eq ↦ by
          ext i j; by_cases hik : i = k
          · rw [hik]; exact congr_fun hk_eq j
          · exact (congr_fun (congr_fun (Finset.mem_filter.mp h₁).2 ⟨i, hik⟩) j).trans
              (congr_fun (congr_fun (Finset.mem_filter.mp h₂).2 ⟨i, hik⟩) j).symm
        have himg : (((B k).filter fun M ↦ rest M = q).image fun M ↦ M k) ⊆
            Finset.univ.filter fun r : Fin d₁ → Bool ↦ boolSignVec r ∈ W q := by
          intro r hr; rcases Finset.mem_image.mp hr with ⟨M, hM, rfl⟩
          have hM' := Finset.mem_filter.mp hM; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hset : {x | ∃ j : Fin p, j < k ∧ boolSignVec (M j) = x} = Set.range
              (fun j : Fin k.val ↦
                boolSignVec (q ⟨⟨j.val, Nat.lt_trans j.isLt k.isLt⟩, Fin.ne_of_lt j.isLt⟩)) := by
            ext x; exact ⟨fun ⟨j, hj, hjx⟩ ↦ ⟨⟨j.val, hj⟩, by rw [← hjx, ← hM'.2]⟩,
              fun ⟨j, hjx⟩ ↦ ⟨⟨j.val, Nat.lt_trans j.isLt k.isLt⟩, j.isLt, by rw [← hjx, ← hM'.2]⟩⟩
          dsimp only [W]; rw [← hset]; exact (Finset.mem_filter.mp hM'.1).2
        calc ((B k).filter fun M ↦ rest M = q).card =
              (((B k).filter fun M ↦ rest M = q).image fun M ↦ M k).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter fun r : Fin d₁ → Bool ↦ boolSignVec r ∈ W q).card :=
              Finset.card_le_card himg
          _ ≤ 2 ^ Module.finrank ℝ (W q) := card_signCube_mem_submodule_le (W q)
          _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) ((finrank_span_le_card _).trans (by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Finset.card_fin k.val)))
      calc (B k).card = ∑ q ∈ (B k).image rest, ((B k).filter fun M ↦ rest M = q).card :=
            Finset.card_eq_sum_card_image rest (B k)
        _ ≤ ∑ _q ∈ (B k).image rest, 2 ^ k.val := Finset.sum_le_sum hfib
        _ = ((B k).image rest).card * 2 ^ k.val := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ ((p - 1) * d₁) * 2 ^ k.val :=
            Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq
              (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
                Fintype.card_fin, Fintype.card_subtype_eq, ← pow_mul]; rw [mul_comm]))
    have hsum : (badRankM₁ p d₁).card ≤ 2 ^ ((p - 1) * d₁) * ∑ k ∈ Finset.range p, 2 ^ k :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun k _ ↦ hBk k).trans_eq
          (by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range])))
    have hlt : (badRankM₁ p d₁).card * 8 < 2 ^ ((p - 1) * d₁ + p + 3) := by
      have h2 := lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_left (sum_two_pow_range_lt p)
        (pow_pos (by norm_num : 0 < 2) ((p - 1) * d₁)))
      rw [← pow_add] at h2
      exact (Nat.mul_lt_mul_of_pos_right h2 (by norm_num : 0 < 2 ^ 3)).trans_eq (by rw [← pow_add])
    have hexp : (p - 1) * d₁ + p + 3 ≤ p * d₁ := by
      have : p * d₁ = (p - 1 + 1) * d₁ := by rw [Nat.sub_add_cancel hp]
      have : p * d₁ = (p - 1) * d₁ + d₁ := by rw [this]; ring
      omega
    exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) hexp)

private lemma card_badSupport_fiber_le {δ : ℝ} (hδ : 0 < δ) {K p d d₁ d₂ : ℕ}
    (hp : p ≤ d) (hd₆ : 6 ≤ d) (hK_sqrt : 4 / Real.sqrt (K + 1) < (2 : ℝ) ^ (-(6 / δ)))
    (hd₂ : δ * (d : ℝ) / 3 < d₂) (M₁ : Fin p → Fin d₁ → Bool)
    (hM₁ : LinearIndependent ℝ (fun i ↦ boolSignVec (M₁ i))) :
    ((badSupportM₂ K p d₁ d₂ M₁).card : ℝ) * 8 < (2 : ℝ) ^ (p * d₂) := by
  classical
  let Φ : (Fin p → ℝ) →ₗ[ℝ] (Fin d₁ → ℝ) := (signMat M₁).vecMulLinear
  have hΦ_inj : Function.Injective Φ := Matrix.vecMul_injective_iff.mpr hM₁
  let U₁ := Submodule.span ℝ (Set.range fun i ↦ boolSignVec (M₁ i))
  let cand := (Finset.univ.filter fun x : Fin d₁ → Bool ↦ boolSignVec x ∈ U₁).image
    (Function.invFun Φ ∘ boolSignVec)
  have hcand_card : cand.card ≤ 2 ^ p := Finset.card_image_le.trans
    (((finrank_span_eq_card hM₁).trans (Fintype.card_fin p)) ▸ card_signCube_mem_submodule_le U₁)
  have hcand_mem : ∀ α : Fin p → ℝ,
      Matrix.vecMul α (signMat M₁) ∈ Set.range (@boolSignVec (Fin d₁)) → α ∈ cand := by
    rintro α ⟨x, hx⟩; have hxU : boolSignVec x ∈ U₁ := by
      rw [hx, Matrix.vecMul_eq_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU⟩, ?_⟩
    change Function.invFun Φ (boolSignVec x) = α
    rw [hx]; exact Function.leftInverse_invFun hΦ_inj α
  let candL := cand.filter fun α : Fin p → ℝ ↦ K + 1 ≤ (Finset.univ.filter fun i ↦ α i ≠ 0).card
  let fiber : (Fin p → ℝ) → Finset (Fin p → Fin d₂ → Bool) := fun α ↦
    Finset.univ.filter fun M₂ ↦ Matrix.vecMul α (signMat M₂) ∈ Set.range (@boolSignVec (Fin d₂))
  have hsub : badSupportM₂ K p d₁ d₂ M₁ ⊆ candL.biUnion fiber := fun M₂ hM₂ ↦ by
    rcases mem_badSupportM₂.mp hM₂ with ⟨α, hs, h₁, h₂⟩
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hcand_mem α h₁, hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M₂, h₂⟩⟩
  have hfib_le : ∀ α ∈ candL, ((fiber α).card : ℝ) <
      (2 : ℝ) ^ (p * d₂) * (2 : ℝ) ^ (-2 * (d : ℝ)) := fun α hα ↦ by
    let s := (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card
    have hs_ge : K + 1 ≤ s := (Finset.mem_filter.mp hα).2
    have hs_le : s ≤ p := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin p)
    let Col := Finset.univ.filter fun c : Fin p → Bool ↦
      α ⬝ᵥ boolSignVec c = 1 ∨ α ⬝ᵥ boolSignVec c = -1
    have hCol_real : (Col.card : ℝ) < (2 : ℝ) ^ p * (2 : ℝ) ^ (-(6 / δ)) := by
      have hU : Col ⊆ (Finset.univ.filter fun c ↦ α ⬝ᵥ boolSignVec c = 1) ∪
          (Finset.univ.filter fun c ↦ α ⬝ᵥ boolSignVec c = -1) := fun c hc ↦
        (Finset.mem_filter.mp hc).2.elim
          (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩))
          (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩))
      have hCol_card : Col.card ≤ 2 * (2 ^ (p - s) * s.choose (s / 2)) :=
        ((Finset.card_le_card hU).trans (Finset.card_union_le _ _)).trans
          ((Nat.add_le_add (card_boolSignVec_dotProduct_eq_le α 1)
            (card_boolSignVec_dotProduct_eq_le α (-1))).trans_eq (by ring))
      have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
      have h1 : (Col.card : ℝ) ≤ (2 : ℝ) ^ p * (4 / Real.sqrt s) := calc
        (Col.card : ℝ) ≤ 2 * ((2 : ℝ) ^ (p - s) * (s.choose (s / 2) : ℝ)) := by
            exact_mod_cast hCol_card
        _ = ((2 : ℝ) ^ (p - s) * (2 : ℝ) ^ s) * (2 * ((s.choose (s / 2) : ℝ) / (2 : ℝ) ^ s)) := by
            field_simp [h2s]
        _ ≤ (2 : ℝ) ^ p * (4 / Real.sqrt s) := by
            rw [← pow_add, Nat.sub_add_cancel hs_le]
            have := choose_half_div_two_pow_le (by omega : 1 ≤ s)
            calc _ ≤ (2 : ℝ) ^ p * (2 * (2 / Real.sqrt s)) := by gcongr
              _ = _ := by ring
      have h2 : 4 / Real.sqrt s ≤ 4 / Real.sqrt (K + 1 : ℕ) := div_le_div_of_nonneg_left
        (by norm_num) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast hs_ge))
      exact h1.trans_lt (mul_lt_mul_of_pos_left
        (h2.trans_lt (by push_cast; exact hK_sqrt)) (by positivity))
    have hfib_eq : (fiber α).card = Col.card ^ d₂ := by
      have hcol_val : ∀ (M₂ : Fin p → Fin d₂ → Bool) (j : Fin d₂),
          Matrix.vecMul α (signMat M₂) j = α ⬝ᵥ boolSignVec (fun i ↦ M₂ i j) := fun M₂ j ↦ by
        simp [Matrix.vecMul, dotProduct, signMat, boolSignVec_apply]
      let eCol : ↥(fiber α) ≃ (Fin d₂ → ↥Col) :=
        { toFun := fun M₂ j ↦ ⟨fun i ↦ M₂.val i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (mem_range_boolSignVec_iff.mp (Finset.mem_filter.mp M₂.property).2) j
            rwa [hcol_val] at this⟩⟩
          invFun := fun g ↦ ⟨fun i j ↦ (g j).val i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_range_boolSignVec_iff.mpr fun j ↦ by
              rw [hcol_val]; exact (Finset.mem_filter.mp (g j).property).2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      rw [← Fintype.card_coe (fiber α), Fintype.card_congr eCol, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin]
    have hd₂_pos : 0 < d₂ := by exact_mod_cast (lt_trans (by positivity) hd₂ : (0 : ℝ) < d₂)
    have hexp : -(6 / δ) * (d₂ : ℝ) < -2 * (d : ℝ) := by
      have : 2 * (d : ℝ) = (6 / δ) * (δ * (d : ℝ) / 3) := by field_simp [hδ.ne']; ring
      linarith [mul_lt_mul_of_pos_left hd₂ (show (0 : ℝ) < 6 / δ by positivity)]
    calc ((fiber α).card : ℝ) = (Col.card : ℝ) ^ d₂ := by rw [hfib_eq, Nat.cast_pow]
      _ < ((2 : ℝ) ^ p * (2 : ℝ) ^ (-(6 / δ))) ^ d₂ :=
          pow_lt_pow_left₀ hCol_real (by positivity) hd₂_pos.ne'
      _ = (2 : ℝ) ^ (p * d₂) * (2 : ℝ) ^ (-(6 / δ) * (d₂ : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(6 / δ))) d₂,
            ← Real.rpow_mul (by positivity)]
      _ ≤ (2 : ℝ) ^ (p * d₂) * (2 : ℝ) ^ (-2 * (d : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp.le) (by positivity)
  have hbad_real : ((badSupportM₂ K p d₁ d₂ M₁).card : ℝ) ≤
      (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (p * d₂) * (2 : ℝ) ^ (-2 * (d : ℝ))) :=
    (calc ((badSupportM₂ K p d₁ d₂ M₁).card : ℝ)
        ≤ ((candL.biUnion fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ α ∈ candL, (fiber α).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ α ∈ candL, ((fiber α).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _α ∈ candL, _ := Finset.sum_le_sum fun α hα ↦ (hfib_le α hα).le
      _ = (candL.card : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]).trans
      (mul_le_mul_of_nonneg_right (by
        rw [Real.rpow_natCast]; exact_mod_cast (Finset.card_filter_le _ _).trans
          (hcand_card.trans (Nat.pow_le_pow_right (by norm_num) hp))) (by positivity))
  have htwo_d : (2 : ℝ) ^ (-(d : ℝ)) * 8 < 1 := by
    have h64 : (8 : ℝ) < (2 : ℝ) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_lt_pow_right (a := 2) (by norm_num) (by omega : 3 < d)
    exact (mul_lt_mul_of_pos_left h64 (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero])
  have hpow : (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-2 * (d : ℝ)) = (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc ((badSupportM₂ K p d₁ d₂ M₁).card : ℝ) * 8 ≤
        (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (p * d₂) * (2 : ℝ) ^ (-2 * (d : ℝ))) * 8 :=
        mul_le_mul_of_nonneg_right hbad_real (by norm_num)
    _ = (2 : ℝ) ^ (p * d₂) * ((2 : ℝ) ^ (-(d : ℝ)) * 8) := by rw [← hpow]; ring
    _ < (2 : ℝ) ^ (p * d₂) * 1 := mul_lt_mul_of_pos_left htwo_d (by positivity)
    _ = (2 : ℝ) ^ (p * d₂) := mul_one _

private lemma card_signCube_mem_rowSpan_le {K p d d₁ d₂ : ℕ} (hd : d₁ + d₂ = d)
    (hKp : K ≤ p) (hpd : p ≤ d) (M₁ : Fin p → Fin d₁ → Bool) (M₂ : Fin p → Fin d₂ → Bool)
    (hM₁ : LinearIndependent ℝ (fun i ↦ boolSignVec (M₁ i))) (hno : M₂ ∉ badSupportM₂ K p d₁ d₂ M₁)
    [DecidablePred fun x : Fin d → Bool ↦ boolSignVec x ∈ Submodule.span ℝ
      (Set.range fun i ↦ boolSignVec ((blockSplitEquiv p d d₁ d₂ hd).symm (M₁, M₂) i))] :
    let M := (blockSplitEquiv p d d₁ d₂ hd).symm (M₁, M₂)
    (Finset.univ.filter fun x : Fin d → Bool ↦
      boolSignVec x ∈ Submodule.span ℝ (Set.range fun i ↦ boolSignVec (M i))).card ≤
        (2 * d) ^ K := by
  classical
  intro M
  let U := Submodule.span ℝ (Set.range fun i ↦ boolSignVec (M i))
  let S := Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ U
  let P_K := (Finset.univ : Finset (Fin p)).powersetCard K
  let S_I : Finset (Fin p) → Finset (Fin d → Bool) := fun I ↦ Finset.univ.filter fun x ↦
    ∃ α : Fin p → ℝ, (∀ i, i ∉ I → α i = 0) ∧ Matrix.vecMul α (signMat M) = boolSignVec x
  have hS_sub : S ⊆ P_K.biUnion S_I := fun x hx ↦ by
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Finset.mem_filter.mp hx).2 with ⟨α, hα⟩
    have hα' : Matrix.vecMul α (signMat M) = boolSignVec x := by rw [Matrix.vecMul_eq_sum]; exact hα
    rcases (vecMul_signMat_split_mem_range_iff hd M₁ M₂ α).mp ⟨x, hα'.symm⟩ with ⟨h₁, h₂⟩
    have hsupp_le : (Finset.univ.filter fun i : Fin p ↦ α i ≠ 0).card ≤ K := by
      by_contra hgt; exact hno (mem_badSupportM₂.mpr ⟨α, by omega, h₁, h₂⟩)
    obtain ⟨I, hsub_I, hcard_I⟩ := Finset.exists_superset_card_eq
      (s := Finset.univ.filter fun i : Fin p ↦ α i ≠ 0) hsupp_le
      (by simpa [Finset.card_univ] using hKp)
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hcard_I⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, α, fun i hi ↦ by
        by_contra hne; exact hi (hsub_I (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)), hα'⟩⟩
  have hSI_le : ∀ I ∈ P_K, (S_I I).card ≤ 2 ^ K := fun I hI ↦ by
    have hI_card : I.card = K := (Finset.mem_powersetCard.mp hI).2
    let W_I := Submodule.span ℝ (Set.range fun i : ↥I ↦ boolSignVec (M₁ i.val))
    have hW_dim : Module.finrank ℝ W_I ≤ K := by
      refine (finrank_span_le_card (Set.range fun i : ↥I ↦ boolSignVec (M₁ i.val))).trans ?_
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (by simp [hI_card])
    let proj : (Fin d → Bool) → (Fin d₁ → Bool) := fun x j₁ ↦ x ⟨j₁.val, by omega⟩
    have hinj : Set.InjOn proj ↑(S_I I) := fun x hx y hy hxy ↦ by
      rcases (Finset.mem_filter.mp hx).2 with ⟨α, _, hα⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨β, _, hβ⟩
      have hvec_eq : Matrix.vecMul α (signMat M₁) = Matrix.vecMul β (signMat M₁) := by
        ext j₁; have hxj := congr_fun hxy j₁; dsimp only [proj] at hxj
        rw [← vecMul_signMat_split_fst hd M₁ M₂ α j₁, ← vecMul_signMat_split_fst hd M₁ M₂ β j₁,
          hα, hβ]; simp only [boolSignVec_apply, hxj]
      exact boolSignVec_injective
        (hα.symm.trans ((Matrix.vecMul_injective_iff.mpr hM₁ hvec_eq) ▸ hβ))
    have hsub_W : (S_I I).image proj ⊆ Finset.univ.filter fun y : Fin d₁ → Bool ↦
        boolSignVec y ∈ W_I := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨α, hsupp, hα⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show boolSignVec (proj x) = Matrix.vecMul α (signMat M₁) from by
        ext j₁; rw [← vecMul_signMat_split_fst hd M₁ M₂ α j₁, hα]; rfl, Matrix.vecMul_eq_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [hsupp i hi, zero_smul]; exact Submodule.zero_mem _
    calc (S_I I).card = ((S_I I).image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun y : Fin d₁ → Bool ↦ boolSignVec y ∈ W_I).card :=
          Finset.card_le_card hsub_W
      _ ≤ 2 ^ Module.finrank ℝ W_I := card_signCube_mem_submodule_le W_I
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hW_dim
  rw [show (Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ U).card = S.card from
    congr_arg Finset.card (by ext; simp [S])]
  calc S.card ≤ (P_K.biUnion S_I).card := Finset.card_le_card hS_sub
    _ ≤ ∑ I ∈ P_K, (S_I I).card := Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ P_K, 2 ^ K := Finset.sum_le_sum hSI_le
    _ = p.choose K * 2 ^ K := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ d ^ K * 2 ^ K := Nat.mul_le_mul_right _
        ((Nat.choose_le_pow p K).trans (Nat.pow_le_pow_left hpd K))
    _ = (2 * d) ^ K := by rw [← mul_pow, mul_comm]

private lemma card_goodMat_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K d : ℕ} (hK_sqrt : 4 / Real.sqrt (K + 1) < (2 : ℝ) ^ (-(6 / δ)))
    (hd₆ : 6 ≤ δ * (d : ℝ)) (hKp : K ≤ Nat.floor ((1 - δ) * (d : ℝ))) :
    let p := Nat.floor ((1 - δ) * (d : ℝ))
    2 ^ (p * d - 1) ≤ selfDualThresholdCount d * (2 * d) ^ (K * p) := by
  classical
  intro p
  have hd_pos : 1 ≤ d := by exact_mod_cast (by nlinarith : (1 : ℝ) < d).le
  have hd6_nat : 6 ≤ d := by exact_mod_cast (by nlinarith : (6 : ℝ) < d).le
  have hp_r : (p : ℝ) ≤ (1 - δ) * (d : ℝ) := Nat.floor_le (by nlinarith)
  have hp_le_d : p ≤ d := by exact_mod_cast (by nlinarith : (p : ℝ) < (d : ℝ)).le
  let d₂ := Nat.floor (δ * (d : ℝ) / 2); let d₁ := d - d₂
  have hd₂_r : (d₂ : ℝ) ≤ δ * (d : ℝ) / 2 := Nat.floor_le (by positivity)
  have hd_split : d₁ + d₂ = d :=
    Nat.sub_add_cancel (by exact_mod_cast (by nlinarith : (d₂ : ℝ) ≤ (d : ℝ)) : d₂ ≤ d)
  have hp_d₁ : p + 3 ≤ d₁ := by
    have : p + d₂ + 3 ≤ d := by exact_mod_cast (by linarith : (p : ℝ) + (d₂ : ℝ) + 3 ≤ (d : ℝ))
    omega
  have hd₂_gt : δ * (d : ℝ) / 3 < d₂ := by
    have hlt := Nat.lt_floor_add_one (δ * (d : ℝ) / 2); change _ < (d₂ : ℝ) + 1 at hlt; linarith
  let E₁ := badRankM₁ p d₁; let E₂_fib := badSupportM₂ K p d₁ d₂
  let 𝒢 := Finset.univ.filter fun q : (Fin p → Fin d₁ → Bool) × (Fin p → Fin d₂ → Bool) ↦
    q.1 ∉ E₁ ∧ q.2 ∉ E₂_fib q.1
  let E := Finset.univ.filter fun q : (Fin p → Fin d₁ → Bool) × (Fin p → Fin d₂ → Bool) ↦
    q.1 ∈ E₁ ∨ (q.1 ∉ E₁ ∧ q.2 ∈ E₂_fib q.1)
  have hE_real : (E.card : ℝ) * 8 < 2 * (2 : ℝ) ^ (p * d) := by
    let T₂ := (Finset.univ.filter (· ∉ E₁)).biUnion fun M₁ ↦ ({M₁} ×ˢ E₂_fib M₁)
    have hE_sub : E ⊆ (E₁ ×ˢ Finset.univ) ∪ T₂ := fun ⟨M₁, M₂⟩ hq ↦
      (Finset.mem_filter.mp hq).2.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩))
        (fun ⟨h1, h2⟩ ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M₁,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, h2⟩⟩))
    have hpart2 : (T₂.card : ℝ) * 8 ≤ (2 : ℝ) ^ (p * d₁) * (2 : ℝ) ^ (p * d₂) := by
      have hnat : T₂.card ≤ ∑ M₁ ∈ Finset.univ.filter (· ∉ E₁), (E₂_fib M₁).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ by simp)
      calc (T₂.card : ℝ) * 8 ≤ ∑ M₁ ∈ Finset.univ.filter (· ∉ E₁), ((E₂_fib M₁).card : ℝ) * 8 := by
            simpa [Finset.sum_mul] using
              (by exact_mod_cast Nat.mul_le_mul_right 8 hnat : (T₂.card : ℝ) * 8 ≤
                ((∑ M₁ ∈ Finset.univ.filter (· ∉ E₁), (E₂_fib M₁).card : ℕ) : ℝ) * 8)
        _ ≤ ∑ _M₁ ∈ Finset.univ.filter (· ∉ E₁), (2 : ℝ) ^ (p * d₂) := by
            refine Finset.sum_le_sum fun M₁ hM₁ ↦ (card_badSupport_fiber_le hδ0 hp_le_d hd6_nat
              hK_sqrt hd₂_gt M₁ ?_).le
            by_contra h; exact (Finset.mem_filter.mp hM₁).2 (mem_badRankM₁.mpr h)
        _ ≤ (2 : ℝ) ^ (p * d₁) * (2 : ℝ) ^ (p * d₂) := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            exact_mod_cast (Finset.card_le_univ _).trans_eq (by
              simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
              rw [mul_comm])
    have hpart1 : ((E₁ ×ˢ (Finset.univ : Finset (Fin p → Fin d₂ → Bool))).card : ℝ) * 8 <
        (2 : ℝ) ^ (p * d₁) * (2 : ℝ) ^ (p * d₂) := by
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul]; rw [mul_comm d₂ p]; push_cast; rw [mul_right_comm]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast card_badRank_le hp_d₁) (by positivity)
    calc (E.card : ℝ) * 8 ≤ ((E₁ ×ˢ (Finset.univ : Finset (Fin p → Fin d₂ → Bool))).card : ℝ) * 8
          + (T₂.card : ℝ) * 8 := by
            exact_mod_cast (show E.card * 8 ≤
              (E₁ ×ˢ (Finset.univ : Finset (Fin p → Fin d₂ → Bool))).card * 8 + T₂.card * 8 by
              have := (Finset.card_le_card hE_sub).trans (Finset.card_union_le _ _); omega)
      _ < _ := add_lt_add_of_lt_of_le hpart1 hpart2
      _ = 2 * (2 : ℝ) ^ (p * d) := by rw [← pow_add, ← mul_add, hd_split, two_mul]
  have h𝒢_low : 2 ^ (p * d - 1) ≤ 𝒢.card := by
    have hsum_EG : E.card + 𝒢.card = 2 ^ (p * d) := by
      rw [show 𝒢 = Finset.univ.filter fun q : (Fin p → Fin d₁ → Bool) × (Fin p → Fin d₂ → Bool) ↦
          ¬ (q.1 ∈ E₁ ∨ (q.1 ∉ E₁ ∧ q.2 ∈ E₂_fib q.1)) from by ext ⟨M₁, M₂⟩; simp [𝒢]; tauto,
        Finset.card_filter_add_card_filter_not (s := Finset.univ), Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_mul]; rw [mul_comm d₁ p, mul_comm d₂ p, ← pow_add, ← mul_add, hd_split]
    have hE_nat : E.card * 8 < 2 * 2 ^ (p * d) := by exact_mod_cast hE_real
    have h2 : 2 ^ (p * d) ≤ 2 * 𝒢.card := by omega
    rcases Nat.eq_zero_or_pos (p * d) with h0 | hpos
    · rw [h0]; omega
    · rw [show 2 ^ (p * d) = 2 * 2 ^ (p * d - 1) from by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']] at h2; omega
  let rowSpan : (Fin p → Fin d₁ → Bool) × (Fin p → Fin d₂ → Bool) → Submodule ℝ (Fin d → ℝ) :=
    fun q ↦ Submodule.span ℝ (Set.range fun i ↦
      boolSignVec ((blockSplitEquiv p d d₁ d₂ hd_split).symm q i))
  let 𝒰 := 𝒢.image rowSpan
  have h𝒰_card : 𝒰.card ≤ selfDualThresholdCount d :=
    card_subspaces_spanned_by_posSignHalfCube_le hd_pos 𝒰 fun U hU ↦ by
      rcases Finset.mem_image.mp hU with ⟨q, _, rfl⟩
      exact submodule_eq_span_posSignHalfCube (fun v ⟨i, hi⟩ ↦ ⟨_, hi⟩)
  have hfib_row : ∀ U ∈ 𝒰, (𝒢.filter fun q ↦ rowSpan q = U).card ≤ (2 * d) ^ (K * p) := by
    intro U hU; rcases Finset.mem_image.mp hU with ⟨q₀, hq₀, rfl⟩
    have hq₀' := (Finset.mem_filter.mp hq₀).2
    let S_U := Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ rowSpan q₀
    calc (𝒢.filter fun q ↦ rowSpan q = rowSpan q₀).card
        = ((𝒢.filter fun q ↦ rowSpan q = rowSpan q₀).image
            fun q i ↦ (blockSplitEquiv p d d₁ d₂ hd_split).symm q i).card :=
          (Finset.card_image_of_injOn fun _ _ _ _ hq ↦
            (blockSplitEquiv p d d₁ d₂ hd_split).symm.injective hq).symm
      _ ≤ ((Finset.univ : Finset (Fin p → ↥S_U)).image (fun f i ↦ (f i).val)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun q hq ↦ Finset.mem_image.mpr
            ⟨fun i ↦ ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hq).2 ▸ Submodule.subset_span ⟨i, rfl⟩⟩⟩,
              Finset.mem_univ _, rfl⟩)
      _ ≤ (Finset.univ : Finset (Fin p → ↥S_U)).card := Finset.card_image_le
      _ = S_U.card ^ p := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ ≤ ((2 * d) ^ K) ^ p := Nat.pow_le_pow_left
          (card_signCube_mem_rowSpan_le hd_split hKp hp_le_d q₀.1 q₀.2
            (by by_contra h; exact hq₀'.1 (mem_badRankM₁.mpr h)) hq₀'.2) p
      _ = (2 * d) ^ (K * p) := by rw [← pow_mul]
  calc 2 ^ (p * d - 1) ≤ 𝒢.card := h𝒢_low
    _ = ∑ U ∈ 𝒰, (𝒢.filter fun q ↦ rowSpan q = U).card := Finset.card_eq_sum_card_image rowSpan 𝒢
    _ ≤ ∑ _U ∈ 𝒰, (2 * d) ^ (K * p) := Finset.sum_le_sum hfib_row
    _ = 𝒰.card * (2 * d) ^ (K * p) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ selfDualThresholdCount d * (2 * d) ^ (K * p) := Nat.mul_le_mul_right _ h𝒰_card

private lemma tendsto_logb_two_mul_div_atTop :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (2 * (d : ℝ)) / (d : ℝ)) Filter.atTop (nhds 0) := by
  refine (show Filter.Tendsto (fun d : ℕ ↦ 2 * (Real.logb 2 (2 * (d : ℝ)) / (2 * (d : ℝ))))
      Filter.atTop (nhds 0) from by simpa using
        ((Real.isLittleO_logb_id_atTop (b := 2) |>.tendsto_div_nhds_zero).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
            tendsto_natCast_atTop_atTop)).const_mul 2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd_pos]

/-- Zuev's lower bound: for every $\varepsilon > 0$, $(1 - \varepsilon) d^2 \le
\log_2 M(d)$ holds for all sufficiently large $d \in \mathbb{N}$. -/
theorem eventually_le_logb_two_selfDualThresholdCount (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) * (d : ℝ) ^ 2 ≤ Real.logb 2 (selfDualThresholdCount d : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hM : (1 : ℝ) ≤ selfDualThresholdCount d := by
      exact_mod_cast (one_le_selfDualThresholdClassCount hd).trans
        (selfDualThresholdClassCount_le_selfDualThresholdCount d)
    linarith [Real.logb_nonneg (b := 2) (by norm_num) hM,
      mul_nonpos_of_nonpos_of_nonneg (show 1 - ε ≤ 0 by linarith) (sq_nonneg (d : ℝ))]
  · push Not at hε1; let δ : ℝ := ε / 2; have hδ0 : 0 < δ := half_pos hε
    have hδ1 : δ < 1 := by dsimp only [δ]; linarith
    let K : ℕ := Nat.ceil (16 * (2 : ℝ) ^ (12 / δ))
    have hK_sqrt : 4 / Real.sqrt (K + 1) < (2 : ℝ) ^ (-(6 / δ)) := by
      have hsq : (4 * (2 : ℝ) ^ (6 / δ)) ^ 2 < (K : ℝ) + 1 := by
        have hpow : ((2 : ℝ) ^ (6 / δ)) ^ 2 = (2 : ℝ) ^ (12 / δ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (6 / δ)) 2, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        have := Nat.le_ceil (16 * (2 : ℝ) ^ (12 / δ))
        calc _ = 16 * ((2 : ℝ) ^ (6 / δ)) ^ 2 := by ring
          _ = 16 * (2 : ℝ) ^ (12 / δ) := by rw [hpow]
          _ < (K : ℝ) + 1 := by linarith
      have hlt_sqrt : 4 * (2 : ℝ) ^ (6 / δ) < Real.sqrt (K + 1) := by
        rw [← Real.sqrt_sq (show 0 ≤ 4 * (2 : ℝ) ^ (6 / δ) by positivity)]
        exact Real.sqrt_lt_sqrt (by positivity) hsq
      rw [Real.rpow_neg (by positivity)]
      exact (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by positivity) hlt_sqrt).trans_eq
        (by ring)
    have hev1 := (tendsto_natCast_atTop_atTop.const_mul_atTop hδ0).eventually_ge_atTop 6
    have hev2 : ∀ᶠ d : ℕ in Filter.atTop, K ≤ Nat.floor ((1 - δ) * (d : ℝ)) :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (show 0 < 1 - δ by linarith)).eventually_ge_atTop (K : ℝ)).mono fun _ ↦ Nat.le_floor
    have hev3 : ∀ᶠ d : ℕ in Filter.atTop,
        1 / (d : ℝ) + 1 / (d : ℝ) ^ 2 + (K : ℝ) * (Real.logb 2 (2 * (d : ℝ)) / (d : ℝ)) ≤ δ := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        simpa [pow_two, div_eq_mul_inv] using h1.mul h1
      exact (by simpa using (h1.add h2).add (tendsto_logb_two_mul_div_atTop.const_mul (K : ℝ)) :
        Filter.Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) + 1 / (d : ℝ) ^ 2 +
          (K : ℝ) * (Real.logb 2 (2 * (d : ℝ)) / (d : ℝ))) Filter.atTop (nhds 0)).eventually
        (Iic_mem_nhds hδ0)
    filter_upwards [hev1, hev2, hev3, Filter.eventually_ge_atTop 1] with d hd6 hKp htail hd1
    let p := Nat.floor ((1 - δ) * (d : ℝ))
    have hM_pos : (1 : ℝ) ≤ selfDualThresholdCount d := by
      exact_mod_cast (one_le_selfDualThresholdClassCount hd1).trans
        (selfDualThresholdClassCount_le_selfDualThresholdCount d)
    have hlog_le : ((p * d - 1 : ℕ) : ℝ) ≤
        Real.logb 2 (selfDualThresholdCount d : ℝ) + (K * p : ℝ) * Real.logb 2 (2 * d) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (show (2 : ℝ) ^ (p * d - 1) ≤ (selfDualThresholdCount d : ℝ) * (2 * d) ^ (K * p) by
          exact_mod_cast card_goodMat_lower_bound hδ0 hδ1 hK_sqrt hd6 hKp)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1
      push_cast at h1; exact h1
    have hp_lo : (1 - δ) * (d : ℝ) - 1 < (p : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - δ) * (d : ℝ)); change _ < (p : ℝ) + 1 at this; linarith
    have hp_hi : (p : ℝ) ≤ (d : ℝ) := by
      have : (p : ℝ) ≤ (1 - δ) * (d : ℝ) := Nat.floor_le (by positivity); nlinarith
    have hpd_ge : 1 ≤ p * d := Nat.mul_pos ((Nat.one_le_cast.mp ((by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (12 / δ) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith : (1 : ℝ) ≤ 16 * (2 : ℝ) ^ (12 / δ)).trans (Nat.le_ceil _))).trans hKp) hd1
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd_real
    rw [Nat.cast_sub hpd_ge, Nat.cast_mul, Nat.cast_one] at hlog_le
    have hKp_bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp_hi (Nat.cast_nonneg K))
      (Real.logb_nonneg (b := 2) (by norm_num) (by linarith : (1 : ℝ) ≤ 2 * d))
    have hmain : (1 - δ) * (d : ℝ) ^ 2 - (d : ℝ) - 1 - (K : ℝ) * (d : ℝ) * Real.logb 2 (2 * d) ≤
        Real.logb 2 (selfDualThresholdCount d : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hp_lo.le hd_pos.le]
    have htail_mul : (d : ℝ) + 1 + (K : ℝ) * (d : ℝ) * Real.logb 2 (2 * d) ≤ δ * (d : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right htail (sq_nonneg (d : ℝ))
      field_simp [hd_pos.ne'] at this ⊢; linarith
    linarith [show (1 - ε) * (d : ℝ) ^ 2 = (1 - δ) * (d : ℝ) ^ 2 - δ * (d : ℝ) ^ 2 from by
      dsimp only [δ]; ring]

private lemma tendsto_logb_two_div_sq_one {f : ℕ → ℕ}
    (hpos : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ f d)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (1 - ε) * (d : ℝ) ^ 2 ≤ Real.logb 2 (f d : ℝ))
    (hhi : ∀ d : ℕ, f d ≤ (2 ^ d + 1) ^ (d + 1)) :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (f d : ℝ) / (d : ℝ) ^ 2) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := min (ε / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hev_hi : ∀ᶠ d : ℕ in Filter.atTop, ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ 1 + δ := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      simpa [pow_two, div_eq_mul_inv] using h1.mul h1
    filter_upwards [(by simpa using (h1.const_mul 2).add h2 : Filter.Tendsto
      (fun d : ℕ ↦ 2 * (1 / (d : ℝ)) + 1 / (d : ℝ) ^ 2) Filter.atTop (nhds 0)).eventually
      (Iic_mem_nhds hδ), Filter.eventually_ge_atTop 1] with d hd hd1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]
    have hd' := mul_le_mul_of_nonneg_right (Set.mem_Iic.mp hd) (sq_nonneg (d : ℝ))
    field_simp [hd_pos.ne'] at hd'; linarith
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hpos, hlo δ hδ, hev_hi, Filter.eventually_ge_atTop 1] with d hfd hflo hfhi hd1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hf_pos : (0 : ℝ) < f d := by exact_mod_cast hfd
  have hlo_div := (le_div_iff₀ (sq_pos_of_pos hd_pos)).mpr hflo
  have hupper : f d ≤ 2 ^ ((d + 1) ^ 2) := (hhi d).trans (by
    calc (2 ^ d + 1) ^ (d + 1) ≤ (2 ^ (d + 1)) ^ (d + 1) :=
          Nat.pow_le_pow_left (by rw [pow_succ]; linarith [Nat.one_le_two_pow (n := d)]) _
      _ = 2 ^ ((d + 1) ^ 2) := by rw [← pow_mul, sq])
  have hlog_hi : Real.logb 2 (f d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hf_pos
      (show (f d : ℝ) ≤ (2 : ℝ) ^ ((d + 1) ^ 2) by exact_mod_cast hupper)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] at h1
  have hhi_div := (div_le_div_of_nonneg_right hlog_hi (sq_nonneg (d : ℝ))).trans hfhi
  rw [Real.dist_eq, abs_lt]; have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨by linarith, by linarith⟩

private lemma eventually_logb_sub_factorial_le {f : ℕ → ℕ}
    (hmul : ∀ d : ℕ, selfDualThresholdCount d ≤ d.factorial * 2 ^ d * f d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) * (d : ℝ) ^ 2 ≤ Real.logb 2 (f d : ℝ) := by
  intro ε hε
  filter_upwards [eventually_le_logb_two_selfDualThresholdCount (ε / 2) (half_pos hε),
    tendsto_logb_two_mul_div_atTop.eventually (Iic_mem_nhds (half_pos hε)),
    Filter.eventually_ge_atTop 1] with d hM hlog hd1
  have hM_pos : (1 : ℝ) ≤ selfDualThresholdCount d := by
    exact_mod_cast (one_le_selfDualThresholdClassCount hd1).trans
      (selfDualThresholdClassCount_le_selfDualThresholdCount d)
  have hf_pos : (0 : ℝ) < f d := by
    by_contra hle; have hf0 : f d = 0 := by
      have : ¬ 0 < f d := fun h ↦ hle (by exact_mod_cast h); omega
    have := hmul d; rw [hf0, mul_zero] at this
    have : (1 : ℕ) ≤ 0 := (one_le_selfDualThresholdClassCount hd1).trans
      ((selfDualThresholdClassCount_le_selfDualThresholdCount d).trans this); omega
  have hlog_cmp : Real.logb 2 (selfDualThresholdCount d : ℝ) ≤
      (d : ℝ) * Real.logb 2 (2 * d) + Real.logb 2 (f d : ℝ) := by
    have hbound := (hmul d).trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
      d.factorial_le_pow).trans_eq (by rw [← mul_pow, mul_comm])))
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show (selfDualThresholdCount d : ℝ) ≤ (2 * (d : ℝ)) ^ d * (f d : ℝ) by exact_mod_cast hbound)
    rwa [Real.logb_mul (by positivity) hf_pos.ne', Real.logb_pow] at hle
  have htail_mul : (d : ℝ) * Real.logb 2 (2 * d) ≤ (ε / 2) * (d : ℝ) ^ 2 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have := mul_le_mul_of_nonneg_right hlog (sq_nonneg (d : ℝ))
    field_simp [hd_pos.ne'] at this ⊢; exact this
  linarith [show (1 - ε) * (d : ℝ) ^ 2 = (1 - ε / 2) * (d : ℝ) ^ 2 - (ε / 2) * (d : ℝ) ^ 2 from by
    ring]

/-- Zuev's asymptotic theorem for self-dual threshold functions:
$\lim_{d \to \infty} d^{-2} \log_2 M(d) = 1$. -/
theorem tendsto_logb_two_selfDualThresholdCount_div_sq :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (selfDualThresholdCount d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  refine tendsto_logb_two_div_sq_one ?_ eventually_le_logb_two_selfDualThresholdCount fun d ↦
    (selfDualThresholdCount_le_thresholdCount d).trans (thresholdCount_le_pow d)
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  exact (one_le_selfDualThresholdClassCount hd).trans
    (selfDualThresholdClassCount_le_selfDualThresholdCount d)

/-- Zuev's asymptotic theorem for linear threshold functions:
$\lim_{d \to \infty} d^{-2} \log_2 T(d) = 1$. -/
theorem tendsto_logb_two_thresholdCount_div_sq :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdCount d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  refine tendsto_logb_two_div_sq_one ?_ (fun ε hε ↦ ?_) thresholdCount_le_pow
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    exact (one_le_selfDualThresholdClassCount hd).trans
      ((selfDualThresholdClassCount_le_selfDualThresholdCount d).trans
        (selfDualThresholdCount_le_thresholdCount d))
  · filter_upwards [eventually_le_logb_two_selfDualThresholdCount ε hε,
      Filter.eventually_ge_atTop 1] with d hM hd1
    have hM_pos : (0 : ℝ) < selfDualThresholdCount d := by
      exact_mod_cast (one_le_selfDualThresholdClassCount hd1).trans
        (selfDualThresholdClassCount_le_selfDualThresholdCount d)
    exact hM.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_pos
      (by exact_mod_cast selfDualThresholdCount_le_thresholdCount d))

/-- Zuev's asymptotic theorem for signed-permutation classes of self-dual threshold functions:
$\lim_{d \to \infty} d^{-2} \log_2 M_{\pm}(d) = 1$. -/
theorem tendsto_logb_two_selfDualThresholdClassCount_div_sq :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (selfDualThresholdClassCount d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) :=
  tendsto_logb_two_div_sq_one (Filter.eventually_ge_atTop 1 |>.mono fun _ ↦
      one_le_selfDualThresholdClassCount)
    (eventually_logb_sub_factorial_le selfDualThresholdCount_le_mul_classCount)
    fun d ↦ ((selfDualThresholdClassCount_le_selfDualThresholdCount d).trans
      (selfDualThresholdCount_le_thresholdCount d)).trans (thresholdCount_le_pow d)

/-- Zuev's asymptotic theorem for signed-permutation classes of linear threshold functions:
$\lim_{d \to \infty} d^{-2} \log_2 T_{\pm}(d) = 1$. -/
theorem tendsto_logb_two_thresholdClassCount_div_sq :
    Filter.Tendsto (fun d : ℕ ↦ Real.logb 2 (thresholdClassCount d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  refine tendsto_logb_two_div_sq_one ?_ (eventually_logb_sub_factorial_le fun d ↦
    (selfDualThresholdCount_le_thresholdCount d).trans (thresholdCount_le_mul_classCount d))
    fun d ↦ (thresholdClassCount_le_thresholdCount d).trans (thresholdCount_le_pow d)
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  by_contra hlt; have h0 : thresholdClassCount d = 0 := by omega
  have hT := thresholdCount_le_mul_classCount d; rw [h0, mul_zero] at hT
  have := (one_le_selfDualThresholdClassCount hd).trans
    ((selfDualThresholdClassCount_le_selfDualThresholdCount d).trans
      ((selfDualThresholdCount_le_thresholdCount d).trans hT)); omega

end ZuevAsymptotics

end BooleanFunction
