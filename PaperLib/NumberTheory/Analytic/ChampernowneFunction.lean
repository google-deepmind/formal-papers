module

public import PaperLib.NumberTheory.Analytic.GrowthExponent
public import PaperLib.NumberTheory.Analytic.SubwordConcentration

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Champernowne Functions and the Szüsz–Volkmann Normality Criterion

This module proves the Szüsz–Volkmann–Pollack–Vandehey normality criterion: every function
$f : \mathbb{R} \to \mathbb{R}$ that is eventually differentiable, monotonically increasing, and
positive with existing asymptotic logarithmic growth exponents $\eta(f) \in (0, 1]$ and
$\eta(f')$ (and $f'(x) > 0$ eventually) is a Champernowne function, i.e., the concatenated
base-$g$ constant $\alpha_g(f) = 0.\lfloor f(1)\rfloor \lfloor f(2)\rfloor \ldots$ is normal in
every integer base $g \ge 2$. As corollaries, $x \mapsto x$ and $x \mapsto \sqrt{x}$ are
Champernowne functions.

## Main declarations

- `Real.isChampernowneFunction_of_hasGrowthExponent`: Szüsz–Volkmann–Pollack–Vandehey theorem
  proving that any eventually differentiable, monotone, positive function with $0 < \eta(f) \le 1$
  and existing $\eta(f')$ (with $f'(x) > 0$ eventually) is a Champernowne function.
- `Real.isChampernowneFunction_id`, `Real.isChampernowneFunction_sqrt`: Champernowne property of
  the identity function $x \mapsto x$ and the square-root function $x \mapsto \sqrt{x}$.

## References

* John M. Campbell, *The prime-counting Copeland-Erdős constant*, arXiv:2309.13520 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### 1. Digit-Stream Identification and Fiber Bounds -/

private lemma wordOfBaseDigits_injective {g L : ℕ} [NeZero g] (hg : 2 ≤ g) (hL : 1 ≤ L) :
    Function.Injective (fun m : {m : ℕ // g ^ (L - 1) ≤ m ∧ m < g ^ L} ↦
      (fun j : Fin L ↦ (Nat.baseDigits g m.val).getD j.val 0)) := by
  intro m₁ m₂ heq
  have hlen1 : (Nat.baseDigits g m₁.val).length = L :=
    Nat.length_baseDigits_eq_of_pow_le_lt hg hL m₁.property.1 m₁.property.2
  have hlen2 : (Nat.baseDigits g m₂.val).length = L :=
    Nat.length_baseDigits_eq_of_pow_le_lt hg hL m₂.property.1 m₂.property.2
  have hlist : Nat.baseDigits g m₁.val = Nat.baseDigits g m₂.val := by
    rw [List.ext_getElem_iff]
    refine ⟨hlen1.trans hlen2.symm, fun i hi1 hi2 ↦ ?_⟩
    have hget := congrFun heq ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2] using hget
  have h1 := Nat.ofDigits_baseDigits (m := m₁.val) hg
  have h2 := Nat.ofDigits_baseDigits (m := m₂.val) hg
  exact Subtype.ext (by rw [← h1, ← h2, hlist])

private lemma eq_pow_length_sub_one_of_forall_ge_sub_one {g m : ℕ} [NeZero g] (hg : 2 ≤ g)
    (hall : ∀ d ∈ Nat.baseDigits g m, g - 1 ≤ d.val) :
    m = g ^ (Nat.baseDigits g m).length - 1 := by
  have hof := Nat.ofDigits_baseDigits (m := m) hg
  have hval_all : (Nat.baseDigits g m).reverse.map Fin.val =
      List.replicate (Nat.baseDigits g m).length (g - 1) := by
    rw [List.ext_getElem_iff]
    refine ⟨by simp, fun i hi1 hi2 ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_replicate]
    have hi : i < (Nat.baseDigits g m).length := by simpa using hi2
    have hidx : (Nat.baseDigits g m).length - 1 - i < (Nat.baseDigits g m).length := by omega
    have hmem : (Nat.baseDigits g m)[(Nat.baseDigits g m).length - 1 - i]'hidx ∈
        Nat.baseDigits g m := List.getElem_mem _
    have hge := hall _ hmem
    have hlt := ((Nat.baseDigits g m)[(Nat.baseDigits g m).length - 1 - i]'hidx).isLt
    omega
  rw [hval_all] at hof
  have hrep : ∀ r : ℕ, Nat.ofDigits g (List.replicate r (g - 1)) = g ^ r - 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ihr]
      have hpow : 1 ≤ g ^ r := Nat.one_le_pow r g (by omega)
      have hpow1 : 1 ≤ g ^ (r + 1) := Nat.one_le_pow (r + 1) g (by omega)
      zify [hpow, hpow1, (show 1 ≤ g by omega)]
      ring
  rw [hrep] at hof
  exact hof.symm

private lemma digits_alphaBase_eq_of_growth {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {f : ℝ → ℝ} (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x)
    (hf_pos : ∀ᶠ x : ℝ in atTop, 0 < f x) (hd_pos : ∀ᶠ x : ℝ in atTop, 0 < deriv f x)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hf_exp : HasGrowthExponent f α) (hβ_exp : HasGrowthExponent (deriv f) (α - 1)) :
    Real.digits (alphaBase g f) g = Nat.concatSeqDigits g (fun n ↦ Nat.floor (f n)) := by
  have hf_top : Tendsto f atTop atTop := hf_exp.tendsto_atTop hf_pos hα_pos
  refine Real.digits_concatSeq hg ?_
  rw [frequently_atTop]
  intro B
  set ε : ℝ := α / 4
  have hε : 0 < ε := by positivity
  have hf_lo := hf_exp.eventually_le_rpow hf_pos hε
  have hd_up := hβ_exp.eventually_rpow_le hd_pos hε
  rw [eventually_atTop] at hdiff hf_pos hd_pos hf_lo hd_up
  obtain ⟨X₁, hX₁⟩ := hdiff
  obtain ⟨X₂, hX₂⟩ := hf_pos
  obtain ⟨X₃, hX₃⟩ := hd_pos
  obtain ⟨X₄, hX₄⟩ := hf_lo
  obtain ⟨X₅, hX₅⟩ := hd_up
  let X₀ : ℝ := max 64 (max X₁ (max X₂ (max X₃ (max X₄ X₅))))
  obtain ⟨n₂, hn₂⟩ := tendsto_atTop_atTop.mp (hf_top.comp tendsto_natCast_atTop_atTop)
    ((g : ℝ) ^ 4 + 2)
  let n₃ := max (max B (Nat.ceil X₀ + 2)) n₂
  by_cases h_n3 : ∃ d ∈ Nat.baseDigits g (Nat.floor (f n₃)), d.val < g - 1
  · exact ⟨n₃, le_trans (le_max_left _ _) (le_max_left _ _), h_n3⟩
  · push Not at h_n3
    let m₃ := Nat.floor (f n₃)
    have hfn₃_ge : g ^ 4 ≤ m₃ := by
      have h1 : (g : ℝ) ^ 4 + 2 ≤ f n₃ := hn₂ n₃ (le_max_right _ _)
      exact Nat.le_floor (by exact_mod_cast (show ((g ^ 4 : ℕ) : ℝ) ≤ f n₃ by push_cast; linarith))
    have hm₃_ne : m₃ ≠ 0 := by
      have : 0 < g ^ 4 := pow_pos (by omega) 4
      omega
    let L := (Nat.baseDigits g m₃).length
    have hL_ge4 : 4 ≤ L := by
      by_contra hlt
      push Not at hlt
      have hlt' : (Nat.digits g m₃).length ≤ 3 := by
        rw [← Nat.length_baseDigits_of_ne_zero hm₃_ne]
        omega
      have hb : m₃ < g ^ 3 := (Nat.digits_length_le_iff (by omega) m₃).mp hlt'
      have hpow : g ^ 3 ≤ g ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hm₃_eq : m₃ = g ^ L - 1 := eq_pow_length_sub_one_of_forall_ge_sub_one hg h_n3
    have hex_ge : ∃ n : ℕ, n₃ < n ∧ (g : ℝ) ^ L ≤ f (n : ℝ) := by
      obtain ⟨n_big, hn_big⟩ :=
        tendsto_atTop_atTop.mp (hf_top.comp tendsto_natCast_atTop_atTop) ((g : ℝ) ^ L)
      refine ⟨max (n₃ + 1) n_big, ?_, hn_big _ (le_max_right _ _)⟩
      have := le_max_left (n₃ + 1) n_big
      omega
    classical
    let n₄ := Nat.find hex_ge
    have hn₄_spec : n₃ < n₄ ∧ (g : ℝ) ^ L ≤ f (n₄ : ℝ) := Nat.find_spec hex_ge
    let k₀ := n₄ - 1
    have hk₀_ge_n₃ : n₃ ≤ k₀ := by omega
    have hk₀_succ : k₀ + 1 = n₄ := by omega
    have hk₀_ge_X₀ : X₀ ≤ (k₀ : ℝ) := by
      have h1 : Nat.ceil X₀ ≤ k₀ := by
        have := le_max_left (Nat.ceil X₀ + 2) n₂
        have := le_max_right B (Nat.ceil X₀ + 2)
        omega
      exact le_trans (Nat.le_ceil X₀) (by exact_mod_cast h1)
    have hk₀_ge64 : (64 : ℝ) ≤ (k₀ : ℝ) := le_trans (le_max_left _ _) hk₀_ge_X₀
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by linarith
    have hfk₀_pos : 0 < f (k₀ : ℝ) := hX₂ _ (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hk₀_ge_X₀)
    have hfk₀_lt : f (k₀ : ℝ) < (g : ℝ) ^ L := by
      by_cases hk₀_eq : k₀ = n₃
      · rw [hk₀_eq]
        have hlt1 : f (n₃ : ℝ) < (m₃ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow1 : 1 ≤ g ^ L := Nat.one_le_pow L g (by omega)
        have hm₃_real : (m₃ : ℝ) = (g : ℝ) ^ L - 1 := by
          rw [hm₃_eq, Nat.cast_sub hpow1]
          push_cast
          ring
        linarith
      · have hmin := Nat.find_min hex_ge (by omega : k₀ < n₄)
        push Not at hmin
        exact hmin (by omega)
    have hcont : ContinuousOn f (Set.Icc (k₀ : ℝ) ((k₀ : ℝ) + 1)) := fun t ht ↦
      (hX₁ t (by
        have : X₁ ≤ X₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [ht.1])).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (k₀ : ℝ) ((k₀ : ℝ) + 1), HasDerivAt f (deriv f t) t := fun t ht ↦
      (hX₁ t (by
        have : X₁ ≤ X₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [ht.1])).hasDerivAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope f (deriv f) (by linarith) hcont hderiv
    have hd_ξ_le : deriv f ξ ≤ ξ ^ ((α - 1) + ε) :=
      hX₅ ξ (by
        have : X₅ ≤ X₀ := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
        linarith [hξ_mem.1])
    have hξ_pow_le : ξ ^ ((α - 1) + ε) ≤ 2 * (k₀ : ℝ) ^ ((α - 1) + ε) := by
      by_cases hp : (α - 1) + ε ≤ 0
      · have h1 := Real.rpow_le_rpow_of_nonpos hk₀_pos hξ_mem.1.le hp
        have h2 : 0 < (k₀ : ℝ) ^ ((α - 1) + ε) := Real.rpow_pos_of_pos hk₀_pos _
        linarith
      · push Not at hp
        have hξ_le2 : ξ ≤ 2 * (k₀ : ℝ) := by linarith [hξ_mem.2]
        have h1 : ξ ^ ((α - 1) + ε) ≤ (2 * (k₀ : ℝ)) ^ ((α - 1) + ε) :=
          Real.rpow_le_rpow (by linarith [hξ_mem.1]) hξ_le2 hp.le
        rw [Real.mul_rpow (by norm_num) hk₀_pos.le] at h1
        have hp_le1 : (α - 1) + ε ≤ 1 := by dsimp [ε]; linarith
        have h2pow : (2 : ℝ) ^ ((α - 1) + ε) ≤ 2 := by
          calc
            (2 : ℝ) ^ ((α - 1) + ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le1
            _ = 2 := Real.rpow_one 2
        have hpos_k : 0 < (k₀ : ℝ) ^ ((α - 1) + ε) := Real.rpow_pos_of_pos hk₀_pos _
        nlinarith
    have hfk₀_lo : (k₀ : ℝ) ^ (α - ε) ≤ f (k₀ : ℝ) :=
      hX₄ _ (le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hk₀_ge_X₀)
    have hsqrt_ge : (8 : ℝ) ≤ (k₀ : ℝ) ^ ((1 : ℝ) / 2) := by
      calc
        (8 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (k₀ : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hk₀_ge64 (by norm_num)
    have hstep_le : f ((k₀ : ℝ) + 1) - f (k₀ : ℝ) ≤ (1 / 4 : ℝ) * f (k₀ : ℝ) := by
      have hslope : f ((k₀ : ℝ) + 1) - f (k₀ : ℝ) = deriv f ξ := by
        have hsub1 : ((k₀ : ℝ) + 1) - (k₀ : ℝ) = 1 := by ring
        rw [hsub1, div_one] at hξ_eq
        exact hξ_eq.symm
      have hexp_cmp : (α - 1) + ε ≤ (α - ε) - 1 / 2 := by dsimp [ε]; linarith
      calc
        f ((k₀ : ℝ) + 1) - f (k₀ : ℝ) = deriv f ξ := hslope
        _ ≤ 2 * (k₀ : ℝ) ^ ((α - 1) + ε) := hd_ξ_le.trans hξ_pow_le
        _ ≤ 2 * (k₀ : ℝ) ^ ((α - ε) - 1 / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_cmp) (by norm_num)
        _ = 2 * ((k₀ : ℝ) ^ (α - ε) / (k₀ : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Real.rpow_sub hk₀_pos]
        _ ≤ 2 * (f (k₀ : ℝ) / 8) := by gcongr
        _ = (1 / 4 : ℝ) * f (k₀ : ℝ) := by ring
    have hcast_n₄ : (n₄ : ℝ) = (k₀ : ℝ) + 1 := by rw [← hk₀_succ]; push_cast; ring
    have hfn₄_hi : f (n₄ : ℝ) < ((g ^ (L + 1) - 1 : ℕ) : ℝ) := by
      rw [hcast_n₄]
      have hpow2 : 1 ≤ g ^ (L + 1) := Nat.one_le_pow (L + 1) g (by omega)
      have hgl1_real : ((g ^ (L + 1) - 1 : ℕ) : ℝ) = (g : ℝ) * (g : ℝ) ^ L - 1 := by
        rw [Nat.cast_sub hpow2, pow_succ']; push_cast; ring
      have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have hgl_ge4 : (4 : ℝ) ≤ (g : ℝ) ^ L := by
        have hnat : 4 ≤ g ^ L := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ g ^ 2 := Nat.pow_le_pow_left hg 2
            _ ≤ g ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hnat
      have hmul_g : 2 * (g : ℝ) ^ L ≤ (g : ℝ) * (g : ℝ) ^ L := by nlinarith
      linarith
    have hmn₄_lo : g ^ L ≤ Nat.floor (f (n₄ : ℝ)) :=
      Nat.le_floor (by exact_mod_cast hn₄_spec.2)
    have hmn₄_hi : Nat.floor (f (n₄ : ℝ)) < g ^ (L + 1) - 1 :=
      (Nat.floor_lt (by linarith [hn₄_spec.2, (show (0 : ℝ) ≤ (g : ℝ) ^ L by positivity)])).mpr
        hfn₄_hi
    refine ⟨n₄, ?_, ?_⟩
    · have hB_le : B ≤ n₃ := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    · by_contra hall_ge
      push Not at hall_ge
      let m' := Nat.floor (f (n₄ : ℝ))
      have hm'_lt : m' < g ^ (L + 1) := by
        have h1 : 1 ≤ g ^ (L + 1) := Nat.one_le_pow (L + 1) g (by omega)
        omega
      have hL'_eq : (Nat.baseDigits g m').length = L + 1 :=
        Nat.length_baseDigits_eq_of_pow_le_lt hg (by omega) hmn₄_lo hm'_lt
      have hm'_eq : m' = g ^ (L + 1) - 1 := by
        rw [← hL'_eq]
        exact eq_pow_length_sub_one_of_forall_ge_sub_one hg hall_ge
      omega

private lemma card_le_diam_add_one {F : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ F, ∀ y ∈ F, (y : ℝ) - (x : ℝ) < D) :
    (F.card : ℝ) ≤ D + 1 := by
  by_cases hF : F = ∅
  · subst hF; simp; linarith
  · have hne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hF
    let x₀ := F.min' hne
    let x₁ := F.max' hne
    have hsub : F ⊆ Finset.Icc x₀ x₁ := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
    have hcard : F.card ≤ x₁ + 1 - x₀ := le_trans (Finset.card_le_card hsub) (by simp)
    have hle : x₀ ≤ x₁ := Finset.min'_le F x₁ (Finset.max'_mem F hne)
    have hcard_real : (F.card : ℝ) ≤ (x₁ : ℝ) - (x₀ : ℝ) + 1 := by
      have h1 : (F.card : ℝ) ≤ ((x₁ + 1 - x₀ : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((x₁ + 1 - x₀ : ℕ) : ℝ) = (x₁ : ℝ) + 1 - (x₀ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have hd := hdiam x₀ (Finset.min'_mem F hne) x₁ (Finset.max'_mem F hne)
    linarith

private lemma fiber_card_le_of_growth {X₀ α η : ℝ} (hX₀_pos : 0 < X₀)
    (hα_le : α ≤ 1) (hη_pos : 0 < η) (hη_lt : η < α) {f : ℝ → ℝ}
    (hdiff : ∀ x : ℝ, X₀ ≤ x → DifferentiableAt ℝ f x)
    (hf_lo : ∀ x : ℝ, X₀ ≤ x → x ^ (α - η) ≤ f x)
    (hd_lo : ∀ x : ℝ, X₀ ≤ x → x ^ (α - 1 - η) ≤ deriv f x)
    {g ℓ m : ℕ} (hg : 2 ≤ g) (hm_lo : g ^ (ℓ - 1) ≤ m) (hm_hi : m < g ^ ℓ)
    (N₁ N : ℕ) (hN₁ : X₀ ≤ (N₁ : ℝ)) :
    (((Finset.Ico N₁ N).filter (fun n : ℕ ↦ Nat.floor (f (n : ℝ)) = m)).card : ℝ) ≤
      2 * (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η)) := by
  let D : ℝ := (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η))
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hexp1 : 0 ≤ (1 + η - α) / (α - η) := by
    have : 0 ≤ 1 + η - α := by linarith
    have : 0 < α - η := by linarith
    positivity
  have hD_ge1 : 1 ≤ D := by
    refine Real.one_le_rpow ?_ hexp1
    have : (1 : ℝ) ≤ (g : ℝ) ^ ℓ := one_le_pow₀ hg_ge1
    linarith
  have hdiam : ∀ x ∈ (Finset.Ico N₁ N).filter (fun n : ℕ ↦ Nat.floor (f (n : ℝ)) = m),
      ∀ y ∈ (Finset.Ico N₁ N).filter (fun n : ℕ ↦ Nat.floor (f (n : ℝ)) = m),
      (y : ℝ) - (x : ℝ) < D := by
    intro x hx y hy
    by_cases hxy : y ≤ x
    · have : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxy
      linarith
    · push Not at hxy
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
      have hxX₀ : X₀ ≤ (x : ℝ) := le_trans hN₁ (by exact_mod_cast hx.1.1)
      have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hX₀_pos hxX₀
      have hxy_real : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
      have hm_pos_nat : 1 ≤ m := le_trans (Nat.one_le_pow _ g (by omega)) hm_lo
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hfy_lt_2m : f (y : ℝ) < 2 * (m : ℝ) := by
        have h1 : f (y : ℝ) < (m : ℝ) + 1 := by rw [← hy.2]; exact Nat.lt_floor_add_one _
        linarith
      have hcont : ContinuousOn f (Set.Icc (x : ℝ) (y : ℝ)) := fun t ht ↦
        (hdiff t (le_trans hxX₀ ht.1)).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (x : ℝ) (y : ℝ), HasDerivAt f (deriv f t) t := fun t ht ↦
        (hdiff t (le_trans hxX₀ ht.1.le)).hasDerivAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy_real hcont hderiv
      have hξ_pos : 0 < ξ := lt_trans hx_pos hξ_mem.1
      have hξ_rpow_le : ξ ^ (α - η) ≤ 2 * (m : ℝ) := by
        have h1 : ξ ^ (α - η) ≤ (y : ℝ) ^ (α - η) :=
          Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le (by linarith)
        have h2 : (y : ℝ) ^ (α - η) ≤ f (y : ℝ) := hf_lo _ (le_trans hxX₀ hxy_real.le)
        linarith
      have hξ_le_rpow : ξ ≤ (2 * (m : ℝ)) ^ ((1 : ℝ) / (α - η)) := by
        have hsub_pos : 0 < α - η := by linarith
        calc
          ξ = (ξ ^ (α - η)) ^ ((1 : ℝ) / (α - η)) := by
                rw [← Real.rpow_mul hξ_pos.le, mul_one_div_cancel hsub_pos.ne', Real.rpow_one]
          _ ≤ (2 * (m : ℝ)) ^ ((1 : ℝ) / (α - η)) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le _) hξ_rpow_le (by positivity)
      have hd_ge : (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)) ≤ deriv f ξ := by
        have hsub_ne : α - η ≠ 0 := by linarith
        have h1 : (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)) ≤ ξ ^ (α - 1 - η) := by
          calc
            (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η))
                = ((2 * (m : ℝ)) ^ ((1 : ℝ) / (α - η))) ^ (α - 1 - η) := by
                  rw [← Real.rpow_mul (by positivity)]
                  congr 1
                  field_simp
            _ ≤ ξ ^ (α - 1 - η) :=
                  Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le_rpow (by linarith : α - 1 - η ≤ 0)
        exact h1.trans (hd_lo ξ (le_trans hxX₀ hξ_mem.1.le))
      have hfx_nonneg : 0 ≤ f (x : ℝ) := by
        by_contra hneg
        push Not at hneg
        have : Nat.floor (f (x : ℝ)) = 0 := Nat.floor_of_nonpos hneg.le
        omega
      have hm_le_fx : (m : ℝ) ≤ f (x : ℝ) := by rw [← hx.2]; exact Nat.floor_le hfx_nonneg
      have hfy_lt_m1 : f (y : ℝ) < (m : ℝ) + 1 := by rw [← hy.2]; exact Nat.lt_floor_add_one _
      have hslope : deriv f ξ * ((y : ℝ) - (x : ℝ)) = f (y : ℝ) - f (x : ℝ) :=
        ((div_eq_iff (by linarith)).mp hξ_eq.symm).symm
      have hprod_lt : (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)) * ((y : ℝ) - (x : ℝ)) < 1 := by
        calc
          (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)) * ((y : ℝ) - (x : ℝ))
              ≤ deriv f ξ * ((y : ℝ) - (x : ℝ)) :=
                mul_le_mul_of_nonneg_right hd_ge (by linarith)
          _ = f (y : ℝ) - f (x : ℝ) := hslope
          _ < 1 := by linarith
      have hm_inv_eq : ((2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)))⁻¹ =
          (2 * (m : ℝ)) ^ ((1 + η - α) / (α - η)) := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring
      have hlt_m : (y : ℝ) - (x : ℝ) < (2 * (m : ℝ)) ^ ((1 + η - α) / (α - η)) := by
        have hpos_pow : 0 < (2 * (m : ℝ)) ^ ((α - 1 - η) / (α - η)) :=
          Real.rpow_pos_of_pos (by positivity) _
        rw [← hm_inv_eq, inv_eq_one_div, lt_div_iff₀' hpos_pow]
        exact hprod_lt
      have hm_le_g : 2 * (m : ℝ) ≤ 2 * (g : ℝ) ^ ℓ := by
        have : (m : ℝ) ≤ (g : ℝ) ^ ℓ := by exact_mod_cast hm_hi.le
        linarith
      exact lt_of_lt_of_le hlt_m (Real.rpow_le_rpow (by positivity) hm_le_g hexp1)
  exact (card_le_diam_add_one (by linarith) hdiam).trans (by linarith)

private lemma pow_sub_one_le_and_lt_pow_of_length_baseDigits_eq {g ℓ m : ℕ} [NeZero g]
    (hg : 2 ≤ g) (hm : m ≠ 0) (hlen : (Nat.baseDigits g m).length = ℓ) :
    g ^ (ℓ - 1) ≤ m ∧ m < g ^ ℓ := by
  rw [Nat.length_baseDigits_of_ne_zero hm] at hlen
  refine ⟨?_, (Nat.digits_length_le_iff (by omega) m).mp (by omega)⟩
  by_contra hlt
  push Not at hlt
  have hle : (Nat.digits g m).length ≤ ℓ - 1 :=
    (Nat.digits_length_le_iff (by omega) m).mpr hlt
  have hpos : 1 ≤ (Nat.digits g m).length := by
    cases h : Nat.digits g m with
    | nil => exact absurd (Nat.digits_eq_nil_iff_eq_zero.mp h) hm
    | cons _ _ => simp
  omega

private lemma tail_nat_mul_pow_le {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∑ ℓ ∈ Finset.Icc L₀ L, (ℓ : ℝ) * r ^ ℓ ≤ ε := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine ⟨1, fun L _ ↦ ?_⟩
    have hsum0 : ∑ ℓ ∈ Finset.Icc 1 L, (ℓ : ℝ) * (0 : ℝ) ^ ℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        simp [zero_pow (by omega : ℓ ≠ 0)]
    linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    set q : ℝ := (r + 1) / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hq_lt1 : q < 1 := by dsimp [q]; linarith
    have hrq_lt1 : r / q < 1 := (div_lt_one hq_pos).mpr (by dsimp [q]; linarith)
    have htend1 : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) * (r / q) ^ ℓ) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (by positivity) hrq_lt1
    have hev1 : ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) * (r / q) ^ ℓ ≤ 1 :=
      ((tendsto_order.mp htend1).2 1 zero_lt_one).mono fun _ h ↦ h.le
    rw [eventually_atTop] at hev1
    obtain ⟨L₁, hL₁⟩ := hev1
    have htend2 : Tendsto (fun N : ℕ ↦ q ^ N / (1 - q)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).div_const (1 - q)
    have hev2 : ∀ᶠ N : ℕ in atTop, q ^ N / (1 - q) ≤ ε :=
      ((tendsto_order.mp htend2).2 ε hε).mono fun _ h ↦ h.le
    rw [eventually_atTop] at hev2
    obtain ⟨L₂, hL₂⟩ := hev2
    refine ⟨max L₁ L₂, fun L hL ↦ ?_⟩
    let L₀ := max L₁ L₂
    have hterm : ∀ ℓ ∈ Finset.Icc L₀ L, (ℓ : ℝ) * r ^ ℓ ≤ q ^ ℓ := by
      intro ℓ hℓ
      have hℓ1 : L₁ ≤ ℓ := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hℓ).1
      have h1 := hL₁ ℓ hℓ1
      rw [div_pow, mul_div_assoc', div_le_one (pow_pos hq_pos ℓ)] at h1
      exact h1
    calc
      ∑ ℓ ∈ Finset.Icc L₀ L, (ℓ : ℝ) * r ^ ℓ
          ≤ ∑ ℓ ∈ Finset.Icc L₀ L, q ^ ℓ := Finset.sum_le_sum hterm
      _ ≤ q ^ L₀ / (1 - q) := by
          have hsub : Finset.Icc L₀ L ⊆ Finset.Ico L₀ (L + 1) := fun x hx ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hx ⊢; omega
          calc
            ∑ ℓ ∈ Finset.Icc L₀ L, q ^ ℓ
                ≤ ∑ ℓ ∈ Finset.Ico L₀ (L + 1), q ^ ℓ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq_pos.le _
            _ = (q ^ L₀ - q ^ (L + 1)) / (1 - q) := by
                  rw [geom_sum_Ico (by linarith) (by omega : L₀ ≤ L + 1)]
                  have hne : q - 1 ≠ 0 := by linarith
                  have hne' : 1 - q ≠ 0 := by linarith
                  field_simp; ring
            _ ≤ q ^ L₀ / (1 - q) := by gcongr; linarith [pow_nonneg hq_pos.le (L + 1)]
      _ ≤ ε := hL₂ L₀ (le_max_right _ _)

private lemma nat_cube_le_two_pow_add_ten : ∀ n : ℕ, n ^ 3 ≤ 2 ^ (n + 10)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | n + 6 => by
    have ih := nat_cube_le_two_pow_add_ten (n + 5)
    have hpow : 2 ^ (n + 6 + 10) = 2 * 2 ^ (n + 5 + 10) := by
      rw [show n + 6 + 10 = (n + 5 + 10) + 1 by omega, pow_succ']
    have hcube : (n + 6) ^ 3 ≤ 2 * (n + 5) ^ 3 := by
      have hsq : 0 ≤ n ^ 2 := sq_nonneg n
      have hcb : 0 ≤ n ^ 3 := by positivity
      nlinarith
    omega

private lemma fract_alphaBase_eq_self {g : ℕ} [NeZero g] (hg : 2 ≤ g) {f : ℝ → ℝ}
    (hf_top : Tendsto f atTop atTop)
    (hdigits_eq : Real.digits (alphaBase g f) g =
      Nat.concatSeqDigits g (fun n ↦ Nat.floor (f n))) :
    Int.fract (alphaBase g f) = alphaBase g f := by
  by_cases h1 : alphaBase g f = 1
  · exfalso
    let a : ℕ → ℕ := fun n ↦ Nat.floor (f n)
    let S : ℕ → ℕ := Nat.concatBlockStart g a
    have ha_top : Tendsto a atTop atTop :=
      tendsto_nat_floor_atTop.comp (hf_top.comp tendsto_natCast_atTop_atTop)
    obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp ha_top 1
    let n := max 1 n₀
    have hn1 : 1 ≤ n := le_max_left _ _
    have han_ne : a n ≠ 0 := by have := hn₀ n (le_max_right _ _); omega
    have hhead_ne : (Nat.baseDigits g (a n))[0]'(by
        have := Nat.one_le_length_baseDigits g (a n); omega) ≠ 0 := by
      rw [← List.head_eq_getElem]
      exact Nat.baseDigits_head_ne_zero hg han_ne (Nat.baseDigits_ne_nil g (a n))
    have hdig_at := congrFun hdigits_eq (S n + 0)
    rw [Nat.concatSeqDigits_concatBlockStart_add g a hn1
      (Nat.one_le_length_baseDigits g (a n)), h1] at hdig_at
    have hd0 : Real.digits (1 : ℝ) g (S n + 0) = 0 := by
      ext
      simp only [Real.digits, add_zero, one_mul, Fin.val_zero]
      rw [← Nat.cast_pow, Nat.floor_natCast, Fin.val_ofNat, pow_succ', Nat.mul_mod_right]
    exact hhead_ne (hd0.symm.trans hdig_at).symm
  · exact Int.fract_eq_self.mpr ⟨(alphaBase_mem_Icc g f).1,
      lt_of_le_of_ne (alphaBase_mem_Icc g f).2 h1⟩

private lemma concatBlockStart_growth_of_tendsto {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) (M : ℕ) (hM : 1 ≤ M) :
    ∃ N_M : ℕ, ∀ N : ℕ, N_M ≤ N →
      (N : ℝ) * (M : ℝ) ≤ (Nat.concatBlockStart g a N : ℝ) := by
  obtain ⟨n_M, hn_M⟩ := tendsto_atTop_atTop.mp ha_top (g ^ (2 * M))
  let n₀ := max 1 n_M
  refine ⟨2 * n₀ + 2, fun N hN ↦ ?_⟩
  have hlen_ge : ∀ n : ℕ, n₀ ≤ n → 2 * M ≤ (Nat.baseDigits g (a n)).length := by
    intro n hn
    have h1 : g ^ (2 * M) ≤ a n := hn_M n (le_trans (le_max_right _ _) hn)
    have han_ne : a n ≠ 0 := by have : 0 < g ^ (2 * M) := pow_pos (by omega) (2 * M); omega
    rw [Nat.length_baseDigits_of_ne_zero han_ne]
    by_contra hlt
    push Not at hlt
    have hle : (Nat.digits g (a n)).length ≤ 2 * M - 1 := by omega
    have hbound : a n < g ^ (2 * M - 1) := (Nat.digits_length_le_iff (by omega) (a n)).mp hle
    have hpow : g ^ (2 * M - 1) ≤ g ^ (2 * M) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hS_nat : (N - n₀) * (2 * M) ≤ Nat.concatBlockStart g a N := by
    rw [Nat.concatBlockStart_def]
    have hsub : Finset.Ico n₀ N ⊆ Finset.Ico 1 N := fun x hx ↦ by
      simp only [Finset.mem_Ico] at hx ⊢; have : 1 ≤ n₀ := le_max_left _ _; omega
    calc
      (N - n₀) * (2 * M) = ∑ _n ∈ Finset.Ico n₀ N, 2 * M := by simp
      _ ≤ ∑ n ∈ Finset.Ico n₀ N, (Nat.baseDigits g (a n)).length :=
          Finset.sum_le_sum fun n hn ↦ hlen_ge n (Finset.mem_Ico.mp hn).1
      _ ≤ ∑ n ∈ Finset.Ico 1 N, (Nat.baseDigits g (a n)).length :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have h2n : N ≤ (N - n₀) * 2 := by omega
  have hnat_mul : N * M ≤ Nat.concatBlockStart g a N := le_trans (Nat.mul_le_mul_right M h2n) (by
    calc
      (N - n₀) * 2 * M = (N - n₀) * (2 * M) := by ring
      _ ≤ Nat.concatBlockStart g a N := hS_nat)
  exact_mod_cast hnat_mul

/-! ### 2. Shell Deviation and Block-Boundary Convergence -/

private lemma bad_shell_length_sum_le {X₀ α η δ C_bad ρ : ℝ}
    (hX₀_pos : 0 < X₀) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hη_pos : 0 < η) (hη_lt : η ≤ α / 4) (hδ : 0 < δ) (hC_bad_pos : 0 < C_bad)
    (hρ_pos : 0 < ρ)
    {f : ℝ → ℝ}
    (hdiff : ∀ x : ℝ, X₀ ≤ x → DifferentiableAt ℝ f x)
    (hmono : ∀ x y : ℝ, X₀ ≤ x → x ≤ y → f x ≤ f y)
    (hf_pos : ∀ x : ℝ, X₀ ≤ x → 0 < f x)
    (hf_lo : ∀ x : ℝ, X₀ ≤ x → x ^ (α - η) ≤ f x)
    (hf_up : ∀ x : ℝ, X₀ ≤ x → f x ≤ x ^ (α + η))
    (hd_lo : ∀ x : ℝ, X₀ ≤ x → x ^ (α - 1 - η) ≤ deriv f x)
    {g k : ℕ} [NeZero g] (hg : 2 ≤ g) (hk : 1 ≤ k) (E : Fin k → Fin g)
    (hbad_words : ∀ L : ℕ, k ≤ L →
      (((Finset.univ.filter fun w : Fin L → Fin g ↦
          |(List.overlapCount (List.ofFn E) (List.ofFn w) : ℝ) -
            ((L + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (L : ℝ)).card : ℝ)) ≤
        C_bad * (g : ℝ) ^ L * ρ ^ L)
    {L_tail L₀ N₁ N : ℕ}
    (hL_tail : ∀ L : ℕ, L_tail ≤ L →
      ∑ ℓ ∈ Finset.Icc L_tail L, (ℓ : ℝ) * ((g : ℝ) ^ (8 * η / (3 * α ^ 2)) * ρ) ^ ℓ ≤
        δ / (4 * (2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) *
          (g : ℝ) ^ ((1 : ℝ) / (α + η)))))
    (hL₀_k : k + 2 ≤ L₀) (hL₀_tail : L_tail ≤ L₀)
    (hN₁_X₀ : X₀ ≤ (N₁ : ℝ))
    (ha_ge_L₀ : ∀ n : ℕ, N₁ ≤ n → L₀ ≤ (Nat.baseDigits g (Nat.floor (f (n : ℝ)))).length)
    (hN : N₁ + 4 ≤ N) :
    ∑ n ∈ (Finset.Ico N₁ N).filter (fun n : ℕ ↦
        let ℓ := (Nat.baseDigits g (Nat.floor (f (n : ℝ)))).length
        |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (Nat.floor (f (n : ℝ)))) : ℝ) -
          ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)),
      ((Nat.baseDigits g (Nat.floor (f (n : ℝ)))).length : ℝ) ≤ (δ / 4) * (N : ℝ) := by
  let a : ℕ → ℕ := fun n ↦ Nat.floor (f (n : ℝ))
  let r : ℝ := (g : ℝ) ^ (8 * η / (3 * α ^ 2)) * ρ
  let C_shell : ℝ :=
    2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) * (g : ℝ) ^ ((1 : ℝ) / (α + η))
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hC_shell_pos : 0 < C_shell := by positivity
  have ha_ne : ∀ n : ℕ, N₁ ≤ n → a n ≠ 0 := by
    intro n hn
    have hlen := ha_ge_L₀ n hn
    intro h0
    simp [a, h0] at hlen
    omega
  let BadSet := (Finset.Ico N₁ N).filter (fun n : ℕ ↦
    let ℓ := (Nat.baseDigits g (a n)).length
    |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
      ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ))
  let L_max := (Nat.baseDigits g (a (N - 1))).length
  have hL_max_ge : L₀ ≤ L_max := ha_ge_L₀ (N - 1) (by omega)
  have hL_max_bounds : g ^ (L_max - 1) ≤ a (N - 1) ∧ a (N - 1) < g ^ L_max :=
    pow_sub_one_le_and_lt_pow_of_length_baseDigits_eq hg (ha_ne (N - 1) (by omega)) rfl
  have hlen_le_L_max : ∀ n ∈ BadSet,
      (Nat.baseDigits g (a n)).length ∈ Finset.Icc L₀ L_max := by
    intro n hn
    simp only [BadSet, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    have hlo : L₀ ≤ (Nat.baseDigits g (a n)).length := ha_ge_L₀ n hn.1.1
    refine ⟨hlo, ?_⟩
    have han_ne : a n ≠ 0 := ha_ne n hn.1.1
    have ha_le : a n ≤ a (N - 1) := by
      have hxX₀ : X₀ ≤ (n : ℝ) := le_trans hN₁_X₀ (by exact_mod_cast hn.1.1)
      exact Nat.floor_mono (hmono _ _ hxX₀ (by exact_mod_cast (show n ≤ N - 1 by omega)))
    have han_lt : a n < g ^ L_max := lt_of_le_of_lt ha_le hL_max_bounds.2
    rw [Nat.length_baseDigits_of_ne_zero han_ne]
    exact (Nat.digits_length_le_iff (by omega) (a n)).mpr han_lt
  have hgLmax_le_N : (g : ℝ) ^ ((L_max : ℝ) / (α + η)) ≤
      (g : ℝ) ^ ((1 : ℝ) / (α + η)) * (N : ℝ) := by
    have h1 : ((g : ℝ) ^ (L_max - 1)) ≤ (N : ℝ) ^ (α + η) := by
      have hcast1 : ((g : ℝ) ^ (L_max - 1)) ≤ (a (N - 1) : ℝ) := by exact_mod_cast hL_max_bounds.1
      have hN1_sub : X₀ ≤ ((N - 1 : ℕ) : ℝ) :=
        le_trans hN₁_X₀ (by exact_mod_cast (show N₁ ≤ N - 1 by omega))
      have hcast2 : (a (N - 1) : ℝ) ≤ f ((N - 1 : ℕ) : ℝ) := Nat.floor_le (hf_pos _ hN1_sub).le
      have hcast3 : f ((N - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ (α + η) := hf_up _ hN1_sub
      have hcast4 : ((N - 1 : ℕ) : ℝ) ^ (α + η) ≤ (N : ℝ) ^ (α + η) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) (by positivity)
      linarith
    have h2 : (g : ℝ) ^ (((L_max - 1 : ℕ) : ℝ) / (α + η)) ≤ (N : ℝ) := by
      calc
        (g : ℝ) ^ (((L_max - 1 : ℕ) : ℝ) / (α + η))
            = ((g : ℝ) ^ (L_max - 1)) ^ ((1 : ℝ) / (α + η)) := by
              rw [← Real.rpow_natCast (g : ℝ) (L_max - 1), ← Real.rpow_mul hg_pos.le]; congr 1; ring
        _ ≤ ((N : ℝ) ^ (α + η)) ^ ((1 : ℝ) / (α + η)) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (N : ℝ) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel (by positivity),
                Real.rpow_one]
    have hsub_eq : (L_max : ℝ) / (α + η) =
        (1 : ℝ) / (α + η) + ((L_max - 1 : ℕ) : ℝ) / (α + η) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hsub_eq, Real.rpow_add hg_pos]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hg_pos.le _)
  let ShellBad := fun ℓ : ℕ ↦ BadSet.filter (fun n ↦ (Nat.baseDigits g (a n)).length = ℓ)
  have hpart :
      ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) =
        ∑ ℓ ∈ Finset.Icc L₀ L_max, (ℓ : ℝ) * ((ShellBad ℓ).card : ℝ) := by
    have h1 : ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) =
        ∑ ℓ ∈ Finset.Icc L₀ L_max,
          ∑ n ∈ ShellBad ℓ, ((Nat.baseDigits g (a n)).length : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext n
        simp only [ShellBad, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun hn ↦ ⟨(Nat.baseDigits g (a n)).length, hlen_le_L_max n hn, hn, rfl⟩,
          fun ⟨_, _, hn, _⟩ ↦ hn⟩
      · intro ℓ₁ _ ℓ₂ _ hne
        refine Finset.disjoint_left.mpr fun n hn1 hn2 ↦ ?_
        simp only [ShellBad, Finset.mem_filter] at hn1 hn2
        exact hne (hn1.2.symm.trans hn2.2)
    rw [h1]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hconst : ∑ n ∈ ShellBad ℓ, ((Nat.baseDigits g (a n)).length : ℝ) =
        ∑ _n ∈ ShellBad ℓ, (ℓ : ℝ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      exact_mod_cast (Finset.mem_filter.mp hn).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshell_le : ∀ ℓ ∈ Finset.Icc L₀ L_max,
      ((ShellBad ℓ).card : ℝ) ≤ C_shell * (N : ℝ) * r ^ ℓ := by
    intro ℓ hℓ
    have hℓ_ge : L₀ ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓ_le : ℓ ≤ L_max := (Finset.mem_Icc.mp hℓ).2
    have hℓ_ge_k : k ≤ ℓ := by omega
    let BadM := (Finset.Ico (g ^ (ℓ - 1)) (g ^ ℓ)).filter fun m ↦
      |(List.overlapCount (List.ofFn E) (Nat.baseDigits g m) : ℝ) -
        ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)
    have hBadM_le : (BadM.card : ℝ) ≤ C_bad * (g : ℝ) ^ ℓ * ρ ^ ℓ := by
      let BadW := Finset.univ.filter fun w : Fin ℓ → Fin g ↦
        |(List.overlapCount (List.ofFn E) (List.ofFn w) : ℝ) -
          ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)
      let φ : BadM → BadW := fun ⟨m, hm⟩ ↦
        have hm' := Finset.mem_filter.mp hm
        have hm_ico := Finset.mem_Ico.mp hm'.1
        have hlen_m : (Nat.baseDigits g m).length = ℓ :=
          Nat.length_baseDigits_eq_of_pow_le_lt hg (by omega) hm_ico.1 hm_ico.2
        ⟨fun j : Fin ℓ ↦ (Nat.baseDigits g m).getD j.val 0, by
          simp only [BadW, Finset.mem_filter, Finset.mem_univ, true_and]
          have hofFn_eq : List.ofFn (fun j : Fin ℓ ↦ (Nat.baseDigits g m).getD j.val 0) =
              Nat.baseDigits g m := by
            rw [List.ext_getElem_iff]
            refine ⟨by simp [hlen_m], fun idx h1 h2 ↦ ?_⟩
            simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h2, Option.getD_some]
          rw [hofFn_eq]; exact hm'.2⟩
      have hφ_inj : Function.Injective φ := by
        intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
        have hm₁_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1
        have hm₂_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1
        have hfun : (fun j : Fin ℓ ↦ (Nat.baseDigits g m₁).getD j.val 0) =
            (fun j : Fin ℓ ↦ (Nat.baseDigits g m₂).getD j.val 0) :=
          congrArg Subtype.val heq
        have hsub_eq := wordOfBaseDigits_injective hg (by omega : 1 ≤ ℓ)
          (a₁ := ⟨m₁, hm₁_ico.1, hm₁_ico.2⟩) (a₂ := ⟨m₂, hm₂_ico.1, hm₂_ico.2⟩) hfun
        exact Subtype.ext (congrArg (fun x : {m : ℕ // g ^ (ℓ - 1) ≤ m ∧
            m < g ^ ℓ} ↦ x.val) hsub_eq)
      have hcard_le : BadM.card ≤ BadW.card := by
        have := Fintype.card_le_of_injective φ hφ_inj; simpa using this
      exact (by exact_mod_cast hcard_le : (BadM.card : ℝ) ≤ (BadW.card : ℝ)).trans
        (hbad_words ℓ hℓ_ge_k)
    have hsub_bi : ShellBad ℓ ⊆
        BadM.biUnion (fun m ↦ (Finset.Ico N₁ N).filter (fun n : ℕ ↦ a n = m)) := by
      intro n hn
      simp only [ShellBad, BadSet, Finset.mem_filter, Finset.mem_Ico] at hn
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico, BadM]
      have hm_bounds := pow_sub_one_le_and_lt_pow_of_length_baseDigits_eq hg
        (ha_ne n hn.1.1.1) hn.2
      refine ⟨a n, ⟨⟨hm_bounds.1, hm_bounds.2⟩, ?_⟩, ⟨hn.1.1.1, hn.1.1.2⟩, rfl⟩
      have h2 := hn.1.2; rw [hn.2] at h2; exact h2
    have hcard_shell : ((ShellBad ℓ).card : ℝ) ≤
        (BadM.card : ℝ) * (2 * (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η))) := by
      calc
        ((ShellBad ℓ).card : ℝ)
            ≤ ((BadM.biUnion (fun m ↦ (Finset.Ico N₁ N).filter (fun n : ℕ ↦ a n = m))).card : ℝ) :=
              by exact_mod_cast Finset.card_le_card hsub_bi
        _ ≤ ∑ m ∈ BadM, (((Finset.Ico N₁ N).filter (fun n : ℕ ↦ a n = m)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ BadM, 2 * (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η)) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
              exact fiber_card_le_of_growth hX₀_pos hα_le hη_pos (by linarith)
                hdiff hf_lo hd_lo hg hm_ico.1 hm_ico.2 N₁ N hN₁_X₀
        _ = (BadM.card : ℝ) * (2 * (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hpow_combine :
        (g : ℝ) ^ ℓ * (g : ℝ) ^ ((ℓ : ℝ) * (1 + η - α) / (α - η)) * ρ ^ ℓ ≤
          (g : ℝ) ^ ((L_max : ℝ) / (α + η)) * r ^ ℓ := by
      have hg_exp_eq :
          (g : ℝ) ^ ℓ * (g : ℝ) ^ ((ℓ : ℝ) * (1 + η - α) / (α - η)) =
            (g : ℝ) ^ ((ℓ : ℝ) / (α + η)) *
              (g : ℝ) ^ ((ℓ : ℝ) * (2 * η / ((α - η) * (α + η)))) := by
        rw [← Real.rpow_natCast (g : ℝ) ℓ, ← Real.rpow_add hg_pos, ← Real.rpow_add hg_pos]
        congr 1
        have h1 : α - η ≠ 0 := by linarith
        have h2 : α + η ≠ 0 := by linarith
        field_simp
        ring
      have h1 : (g : ℝ) ^ ((ℓ : ℝ) / (α + η)) ≤ (g : ℝ) ^ ((L_max : ℝ) / (α + η)) := by
        refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_; gcongr
      have h2 :
          (g : ℝ) ^ ((ℓ : ℝ) * (2 * η / ((α - η) * (α + η)))) ≤
            (g : ℝ) ^ ((ℓ : ℝ) * (8 * η / (3 * α ^ 2))) := by
        refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ℓ)
        have hsub_pos : 0 < α - η := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsub_ge : (3 / 4 : ℝ) * α ≤ α - η := by linarith
        have hadd_ge : α ≤ α + η := by linarith
        have hprod : 3 * α ^ 2 ≤ 4 * ((α - η) * (α + η)) := by nlinarith
        nlinarith
      have h3 : (g : ℝ) ^ ((ℓ : ℝ) * (8 * η / (3 * α ^ 2))) * ρ ^ ℓ = r ^ ℓ := by
        dsimp [r]; rw [mul_pow]; congr 1
        conv_rhs =>
          rw [← Real.rpow_natCast ((g : ℝ) ^ (8 * η / (3 * α ^ 2))) ℓ,
            ← Real.rpow_mul hg_pos.le, mul_comm (8 * η / (3 * α ^ 2)) (ℓ : ℝ)]
      calc
        (g : ℝ) ^ ℓ * (g : ℝ) ^ ((ℓ : ℝ) * (1 + η - α) / (α - η)) * ρ ^ ℓ
            = (g : ℝ) ^ ((ℓ : ℝ) / (α + η)) *
                ((g : ℝ) ^ ((ℓ : ℝ) * (2 * η / ((α - η) * (α + η)))) * ρ ^ ℓ) := by
              rw [hg_exp_eq]; ring
        _ ≤ (g : ℝ) ^ ((L_max : ℝ) / (α + η)) *
                ((g : ℝ) ^ ((ℓ : ℝ) * (8 * η / (3 * α ^ 2))) * ρ ^ ℓ) := by gcongr
        _ = (g : ℝ) ^ ((L_max : ℝ) / (α + η)) * r ^ ℓ := by rw [h3]
    have hsplit_2g :
        (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η)) =
          (2 : ℝ) ^ ((1 + η - α) / (α - η)) * (g : ℝ) ^ ((ℓ : ℝ) * (1 + η - α) / (α - η)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (g : ℝ) ℓ,
        ← Real.rpow_mul hg_pos.le]
      congr 2; ring
    calc
      ((ShellBad ℓ).card : ℝ)
          ≤ (C_bad * (g : ℝ) ^ ℓ * ρ ^ ℓ) *
              (2 * (2 * (g : ℝ) ^ ℓ) ^ ((1 + η - α) / (α - η))) :=
            hcard_shell.trans (mul_le_mul_of_nonneg_right hBadM_le (by positivity))
      _ = 2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) *
            ((g : ℝ) ^ ℓ * (g : ℝ) ^ ((ℓ : ℝ) * (1 + η - α) / (α - η)) * ρ ^ ℓ) := by
            rw [hsplit_2g]; ring
      _ ≤ 2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) *
            ((g : ℝ) ^ ((L_max : ℝ) / (α + η)) * r ^ ℓ) := by gcongr
      _ ≤ 2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) *
            (((g : ℝ) ^ ((1 : ℝ) / (α + η)) * (N : ℝ)) * r ^ ℓ) := by gcongr
      _ = C_shell * (N : ℝ) * r ^ ℓ := by dsimp [C_shell]; ring
  have hsub_tail : Finset.Icc L₀ L_max ⊆ Finset.Icc L_tail L_max := fun ℓ hℓ ↦ by
    simp only [Finset.mem_Icc] at hℓ ⊢; omega
  change ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) ≤ (δ / 4) * (N : ℝ)
  rw [hpart]
  calc
    ∑ ℓ ∈ Finset.Icc L₀ L_max, (ℓ : ℝ) * ((ShellBad ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc L₀ L_max, (ℓ : ℝ) * (C_shell * (N : ℝ) * r ^ ℓ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            mul_le_mul_of_nonneg_left (hshell_le ℓ hℓ) (Nat.cast_nonneg _)
    _ = C_shell * (N : ℝ) * ∑ ℓ ∈ Finset.Icc L₀ L_max, (ℓ : ℝ) * r ^ ℓ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ ≤ C_shell * (N : ℝ) * ∑ ℓ ∈ Finset.Icc L_tail L_max, (ℓ : ℝ) * r ^ ℓ := by gcongr
    _ ≤ C_shell * (N : ℝ) * (δ / (4 * C_shell)) := by
          gcongr; exact hL_tail L_max (le_trans hL₀_tail hL_max_ge)
    _ = (δ / 4) * (N : ℝ) := by field_simp

private lemma good_overlap_sum_dev_le {g k L₀ N₁ N : ℕ} [NeZero g] (hg : 2 ≤ g) (hk : 1 ≤ k)
    (E : Fin k → Fin g) (a : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) (hN₁ : 1 ≤ N₁)
    (hL₀_ge_k : k ≤ L₀) (hk_le_δL₀ : ((k - 1 : ℕ) : ℝ) ≤ δ * (L₀ : ℝ))
    (ha_ge_L₀ : ∀ n : ℕ, N₁ ≤ n → L₀ ≤ (Nat.baseDigits g (a n)).length) :
    |∑ n ∈ (Finset.Ico N₁ N).filter (fun n ↦
          let ℓ := (Nat.baseDigits g (a n)).length
          ¬ (|(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
              ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ))),
        (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
      ((g : ℝ) ^ k)⁻¹ *
        ∑ n ∈ (Finset.Ico N₁ N).filter (fun n ↦
            let ℓ := (Nat.baseDigits g (a n)).length
            ¬ (|(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
                ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ))),
          ((Nat.baseDigits g (a n)).length : ℝ)| ≤
      2 * δ * (Nat.concatBlockStart g a N : ℝ) := by
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  let Good := (Finset.Ico N₁ N).filter (fun n ↦
    let ℓ := (Nat.baseDigits g (a n)).length
    ¬ (|(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
        ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)))
  change |∑ n ∈ Good, (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
    ((g : ℝ) ^ k)⁻¹ * ∑ n ∈ Good, ((Nat.baseDigits g (a n)).length : ℝ)| ≤ _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ n ∈ Good, ((List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
        ((g : ℝ) ^ k)⁻¹ * ((Nat.baseDigits g (a n)).length : ℝ))|
        ≤ ∑ n ∈ Good, |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
            ((g : ℝ) ^ k)⁻¹ * ((Nat.baseDigits g (a n)).length : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Good, 2 * δ * ((Nat.baseDigits g (a n)).length : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simp only [Good, Finset.mem_filter, Finset.mem_Ico, not_lt] at hn
          set ℓ := (Nat.baseDigits g (a n)).length
          have hℓ_ge : L₀ ≤ ℓ := ha_ge_L₀ n hn.1.1
          have hℓ_ge_k : k ≤ ℓ := le_trans hL₀_ge_k hℓ_ge
          have hk_le_δℓ : ((k - 1 : ℕ) : ℝ) ≤ δ * (ℓ : ℝ) :=
            le_trans hk_le_δL₀ (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ_ge) hδ.le)
          have hsub_cast : ((ℓ + 1 - k : ℕ) : ℝ) = (ℓ : ℝ) - ((k - 1 : ℕ) : ℝ) := by
            have h1 : ℓ + 1 - k = ℓ - (k - 1) := by omega
            rw [h1, Nat.cast_sub (by omega)]
          have hinv_le1 : ((g : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hg_gt1.le)
          have hshift :
              |((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹ -
                ((g : ℝ) ^ k)⁻¹ * (ℓ : ℝ)| ≤ δ * (ℓ : ℝ) := by
            rw [hsub_cast]
            have heq : ((ℓ : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((g : ℝ) ^ k)⁻¹ -
                ((g : ℝ) ^ k)⁻¹ * (ℓ : ℝ) = -(((k - 1 : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹) := by ring
            rw [heq, abs_neg, abs_of_nonneg (by positivity)]
            calc
              ((k - 1 : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹
                  ≤ ((k - 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv_le1 (Nat.cast_nonneg _)
              _ = ((k - 1 : ℕ) : ℝ) := mul_one _
              _ ≤ δ * (ℓ : ℝ) := hk_le_δℓ
          have htri := abs_add_le
            ((List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
              ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹)
            (((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹ -
              ((g : ℝ) ^ k)⁻¹ * (ℓ : ℝ))
          have hsum_id :
              (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
                ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹ +
                (((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹ -
                  ((g : ℝ) ^ k)⁻¹ * (ℓ : ℝ)) =
                (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
                  ((g : ℝ) ^ k)⁻¹ * (ℓ : ℝ) := by ring
          rw [hsum_id] at htri
          linarith [hn.2]
    _ = 2 * δ * ∑ n ∈ Good, ((Nat.baseDigits g (a n)).length : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 2 * δ * (Nat.concatBlockStart g a N : ℝ) := by
          gcongr
          rw [Nat.concatBlockStart_def, Nat.cast_sum]
          have hsub : Good ⊆ Finset.Ico 1 N := fun x hx ↦ by
            simp only [Good, Finset.mem_filter, Finset.mem_Ico] at hx ⊢; omega
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _

private lemma blockCount_concatBlockStart_dist_lt {g k N₁ N : ℕ} [NeZero g] (hg : 2 ≤ g)
    (hk : 1 ≤ k) (E : Fin k → Fin g) (a : ℕ → ℕ) (x : ℝ)
    (hblock_eq : ∀ n : ℕ,
      blockCount g E x n =
        List.overlapCount (List.ofFn E) (List.ofFn fun i : Fin n ↦ Nat.concatSeqDigits g a i.val))
    {δ ε : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ ε / 8)
    (hN₁_ge1 : 1 ≤ N₁) (hN₁_le_N : N₁ ≤ N)
    (hSN_pos : (0 : ℝ) < (Nat.concatBlockStart g a N : ℝ))
    (hC_init_le : ∑ n ∈ Finset.Ico 1 N₁, ((Nat.baseDigits g (a n)).length : ℝ) ≤
      δ * (Nat.concatBlockStart g a N : ℝ))
    (hNk_le : (N : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ δ * (Nat.concatBlockStart g a N : ℝ))
    (hgood_bound :
      |∑ n ∈ (Finset.Ico N₁ N).filter (fun n ↦
            let ℓ := (Nat.baseDigits g (a n)).length
            ¬ (|(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
                ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ))),
          (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
        ((g : ℝ) ^ k)⁻¹ *
          ∑ n ∈ (Finset.Ico N₁ N).filter (fun n ↦
              let ℓ := (Nat.baseDigits g (a n)).length
              ¬ (|(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
                  ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ))),
            ((Nat.baseDigits g (a n)).length : ℝ)| ≤
        2 * δ * (Nat.concatBlockStart g a N : ℝ))
    (hbad_len_le :
      ∑ n ∈ (Finset.Ico N₁ N).filter (fun n ↦
            let ℓ := (Nat.baseDigits g (a n)).length
            |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
              ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)),
          ((Nat.baseDigits g (a n)).length : ℝ) ≤
        δ * (Nat.concatBlockStart g a N : ℝ)) :
    dist ((blockCount g E x (Nat.concatBlockStart g a N) : ℝ) /
        (Nat.concatBlockStart g a N : ℝ)) (((g : ℝ) ^ k)⁻¹) < ε := by
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  let S : ℕ → ℕ := Nat.concatBlockStart g a
  let C_init : ℝ := ∑ n ∈ Finset.Ico 1 N₁, ((Nat.baseDigits g (a n)).length : ℝ)
  have hC_init_nonneg : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hIco_split : Finset.Ico 1 N = Finset.Ico 1 N₁ ∪ Finset.Ico N₁ N := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hIco_disj : _root_.Disjoint (Finset.Ico 1 N₁) (Finset.Ico N₁ N) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by simp only [Finset.mem_Ico] at hm1 hm2; omega
  let BadPred : ℕ → Prop := fun n ↦
    let ℓ := (Nat.baseDigits g (a n)).length
    |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
      ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)
  let Good := (Finset.Ico N₁ N).filter (fun n ↦ ¬ BadPred n)
  let BadSet := (Finset.Ico N₁ N).filter BadPred
  have hgb : Finset.Ico N₁ N = Good ∪ BadSet := by
    ext m; simp only [Good, BadSet, Finset.mem_filter, Finset.mem_union]; tauto
  have hgb_disj : _root_.Disjoint Good BadSet :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Good, BadSet, Finset.mem_filter] at hm1 hm2; exact hm1.2 hm2.2
  have hsplit_len :
      (S N : ℝ) =
        C_init + (∑ n ∈ Good, ((Nat.baseDigits g (a n)).length : ℝ)) +
          (∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ)) := by
    dsimp only [S]
    rw [Nat.concatBlockStart_def, hIco_split, Finset.sum_union hIco_disj, hgb,
      Finset.sum_union hgb_disj]
    simp only [Nat.cast_add, Nat.cast_sum, C_init]; ring
  have hsplit_ov :
      (∑ n ∈ Finset.Ico 1 N,
        (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) =
        (∑ n ∈ Finset.Ico 1 N₁,
          (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) +
        (∑ n ∈ Good,
          (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) +
        (∑ n ∈ BadSet,
          (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) := by
    rw [hIco_split, Finset.sum_union hIco_disj, hgb, Finset.sum_union hgb_disj]; ring
  have hinit_ov_le :
      (∑ n ∈ Finset.Ico 1 N₁,
        (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) ≤ C_init :=
    Finset.sum_le_sum fun n _ ↦ by exact_mod_cast List.overlapCount_le_length (by simp [hk])
  have hbad_ov_le :
      (∑ n ∈ BadSet,
        (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) ≤
        ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) :=
    Finset.sum_le_sum fun n _ ↦ by exact_mod_cast List.overlapCount_le_length (by simp [hk])
  have hblock_lo :
      (∑ n ∈ Finset.Ico 1 N,
        (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) ≤
        (blockCount g E x (S N) : ℝ) := by
    rw [hblock_eq, ← Nat.cast_sum]; exact_mod_cast List.le_overlapCount_concatBlockPrefix a E hk N
  have hblock_hi :
      (blockCount g E x (S N) : ℝ) ≤
        (∑ n ∈ Finset.Ico 1 N,
          (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ)) +
          (N : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    rw [hblock_eq, ← Nat.cast_sum]; exact_mod_cast List.overlapCount_concatBlockPrefix_le a E hk N
  have hinv_le1 : ((g : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hg_gt1.le)
  have hgood_lo :
      ((g : ℝ) ^ k)⁻¹ * (∑ n ∈ Good, ((Nat.baseDigits g (a n)).length : ℝ)) - 2 * δ * (S N : ℝ) ≤
        ∑ n ∈ Good, (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) := by
    linarith [(abs_le.mp hgood_bound).1]
  have hgood_hi :
      ∑ n ∈ Good, (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) ≤
        ((g : ℝ) ^ k)⁻¹ * (∑ n ∈ Good, ((Nat.baseDigits g (a n)).length : ℝ)) +
          2 * δ * (S N : ℝ) := by
    linarith [(abs_le.mp hgood_bound).2]
  have hbad_nonneg : 0 ≤ ∑ n ∈ BadSet,
      (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hinit_nonneg : 0 ≤ ∑ n ∈ Finset.Ico 1 N₁,
      (List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbad_len_nonneg : 0 ≤ ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have htotal_lo :
      ((g : ℝ) ^ k)⁻¹ * (S N : ℝ) - 4 * δ * (S N : ℝ) ≤
        (blockCount g E x (S N) : ℝ) := by
    have hmul_c : ((g : ℝ) ^ k)⁻¹ * C_init ≤ C_init := mul_le_of_le_one_left hC_init_nonneg hinv_le1
    have hmul_b : ((g : ℝ) ^ k)⁻¹ * (∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ)) ≤
        ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) :=
      mul_le_of_le_one_left hbad_len_nonneg hinv_le1
    conv_lhs => lhs; rhs; rw [hsplit_len]
    linarith
  have htotal_hi :
      (blockCount g E x (S N) : ℝ) ≤
        ((g : ℝ) ^ k)⁻¹ * (S N : ℝ) + 5 * δ * (S N : ℝ) := by
    have hmul_c : 0 ≤ ((g : ℝ) ^ k)⁻¹ * C_init := by positivity
    have hmul_b : 0 ≤ ((g : ℝ) ^ k)⁻¹ * (∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ)) :=
      by positivity
    conv_rhs => lhs; rhs; rw [hsplit_len]
    linarith
  have habs_num :
      |(blockCount g E x (S N) : ℝ) - ((g : ℝ) ^ k)⁻¹ * (S N : ℝ)| ≤
        5 * δ * (S N : ℝ) := by
    rw [abs_le]; refine ⟨by linarith, by linarith⟩
  dsimp only [S] at habs_num hSN_pos ⊢
  rw [Real.dist_eq]
  have hdiv_eq :
      (blockCount g E x (Nat.concatBlockStart g a N) : ℝ) /
          (Nat.concatBlockStart g a N : ℝ) - ((g : ℝ) ^ k)⁻¹ =
        ((blockCount g E x (Nat.concatBlockStart g a N) : ℝ) -
            ((g : ℝ) ^ k)⁻¹ * (Nat.concatBlockStart g a N : ℝ)) /
          (Nat.concatBlockStart g a N : ℝ) := by
    field_simp
  rw [hdiv_eq, abs_div, abs_of_pos hSN_pos, div_lt_iff₀ hSN_pos]
  nlinarith

private lemma tendsto_blockCount_concatBlockStart_div {g k : ℕ} [NeZero g] (hg : 2 ≤ g)
    (hk : 1 ≤ k) (E : Fin k → Fin g)
    {f : ℝ → ℝ} (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x)
    (hmono : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → f x ≤ f y)
    (hf_pos : ∀ᶠ x : ℝ in atTop, 0 < f x) (hd_pos : ∀ᶠ x : ℝ in atTop, 0 < deriv f x)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hf_exp : HasGrowthExponent f α) (hβ_exp : HasGrowthExponent (deriv f) (α - 1)) :
    Tendsto (fun N : ℕ ↦
      (blockCount g E (alphaBase g f)
          (Nat.concatBlockStart g (fun n ↦ Nat.floor (f n)) N) : ℝ) /
        (Nat.concatBlockStart g (fun n ↦ Nat.floor (f n)) N : ℝ))
      atTop (𝓝 (((g : ℝ) ^ k)⁻¹)) := by
  have hf_top : Tendsto f atTop atTop := hf_exp.tendsto_atTop hf_pos hα_pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hlog_g_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hdigits_eq : Real.digits (alphaBase g f) g =
      Nat.concatSeqDigits g (fun n ↦ Nat.floor (f n)) :=
    digits_alphaBase_eq_of_growth hg hdiff hf_pos hd_pos hα_pos hα_le hf_exp hβ_exp
  let a : ℕ → ℕ := fun n ↦ Nat.floor (f n)
  let S : ℕ → ℕ := Nat.concatBlockStart g a
  have ha_top : Tendsto a atTop atTop :=
    tendsto_nat_floor_atTop.comp (hf_top.comp tendsto_natCast_atTop_atTop)
  have hfract_eq : Int.fract (alphaBase g f) = alphaBase g f :=
    fract_alphaBase_eq_self hg hf_top hdigits_eq
  have hblock_eq : ∀ n : ℕ,
      blockCount g E (alphaBase g f) n =
        List.overlapCount (List.ofFn E)
          (List.ofFn fun i : Fin n ↦ Nat.concatSeqDigits g a i.val) := by
    intro n; rw [blockCount_eq_overlapCount_ofFn]; simp [hfract_eq, hdigits_eq, a]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨C_bad, hC_bad_pos, ρ, hρ_pos, hρ_lt1, hbad_words⟩ :=
    List.card_overlapCount_dev_le hg hk E hδ
  have hlog_inv_ρ : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ_pos hρ_lt1)
  set η : ℝ := min (α / 4) (3 * α ^ 2 * Real.log (1 / ρ) / (16 * Real.log (g : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hf_lo := hf_exp.eventually_le_rpow hf_pos hη_pos
  have hf_up := hf_exp.eventually_rpow_le hf_pos hη_pos
  have hd_lo := hβ_exp.eventually_le_rpow hd_pos hη_pos
  rw [eventually_atTop] at hdiff hmono hf_pos hd_pos hf_lo hf_up hd_lo
  obtain ⟨X₁, hX₁⟩ := hdiff
  obtain ⟨X₂, hX₂⟩ := hmono
  obtain ⟨X₃, hX₃⟩ := hf_pos
  obtain ⟨X₄, hX₄⟩ := hf_lo
  obtain ⟨X₅, hX₅⟩ := hf_up
  obtain ⟨X₆, hX₆⟩ := hd_lo
  let X₀ : ℝ := max 2 (max X₁ (max X₂ (max X₃ (max X₄ (max X₅ X₆)))))
  have hX₀_pos : 0 < X₀ := by have : (2 : ℝ) ≤ X₀ := le_max_left _ _; linarith
  have hX₁' : ∀ x, X₀ ≤ x → DifferentiableAt ℝ f x := fun x hx ↦
    hX₁ x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx))
  have hX₂' : ∀ x y, X₀ ≤ x → x ≤ y → f x ≤ f y := fun x y hx hxy ↦
    hX₂ x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hx))) y hxy
  have hX₃' : ∀ x, X₀ ≤ x → 0 < f x := fun x hx ↦
    hX₃ x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))))
  have hX₄' : ∀ x, X₀ ≤ x → x ^ (α - η) ≤ f x := fun x hx ↦
    hX₄ x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)))))
  have hX₅' : ∀ x, X₀ ≤ x → f x ≤ x ^ (α + η) := fun x hx ↦
    hX₅ x (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))))))
  have hX₆' : ∀ x, X₀ ≤ x → x ^ (α - 1 - η) ≤ deriv f x := fun x hx ↦
    hX₆ x ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      |>.trans hx)
  set r : ℝ := (g : ℝ) ^ (8 * η / (3 * α ^ 2)) * ρ
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    have hexp_le : 8 * η / (3 * α ^ 2) ≤ Real.log (1 / ρ) / (2 * Real.log (g : ℝ)) := by
      have hη_le : η ≤ 3 * α ^ 2 * Real.log (1 / ρ) / (16 * Real.log (g : ℝ)) := min_le_right _ _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [div_mul_cancel₀ (3 * α ^ 2 * Real.log (1 / ρ))
        (show 16 * Real.log (g : ℝ) ≠ 0 by positivity)]
    have hg_pow_le : (g : ℝ) ^ (8 * η / (3 * α ^ 2)) ≤ (1 / ρ) ^ ((1 : ℝ) / 2) := by
      calc
        (g : ℝ) ^ (8 * η / (3 * α ^ 2))
            ≤ (g : ℝ) ^ (Real.log (1 / ρ) / (2 * Real.log (g : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le hg_gt1.le hexp_le
        _ = Real.exp (Real.log (g : ℝ) * (Real.log (1 / ρ) / (2 * Real.log (g : ℝ)))) :=
              Real.rpow_def_of_pos hg_pos _
        _ = Real.exp (Real.log (1 / ρ) * (1 / 2 : ℝ)) := by congr 1; field_simp
        _ = (1 / ρ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_def_of_pos (by positivity)]
    have h1_div_eq : (1 / ρ) ^ ((1 : ℝ) / 2) * ρ = ρ ^ ((1 : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow hρ_pos.le]
      have hρ_split : ρ = ρ ^ ((1 : ℝ) / 2) * ρ ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hρ_pos]; norm_num
      conv_lhs => rhs; rw [hρ_split]
      have hne : ρ ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
      field_simp
    have hρ_half_lt1 : ρ ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt1 (by norm_num)
    calc
      r = (g : ℝ) ^ (8 * η / (3 * α ^ 2)) * ρ := rfl
      _ ≤ (1 / ρ) ^ ((1 : ℝ) / 2) * ρ := mul_le_mul_of_nonneg_right hg_pow_le hρ_pos.le
      _ = ρ ^ ((1 : ℝ) / 2) := h1_div_eq
      _ < 1 := hρ_half_lt1
  let C_shell : ℝ :=
    2 * C_bad * (2 : ℝ) ^ ((1 + η - α) / (α - η)) * (g : ℝ) ^ ((1 : ℝ) / (α + η))
  have hC_shell_pos : 0 < C_shell := by positivity
  obtain ⟨L_tail, hL_tail⟩ :=
    tail_nat_mul_pow_le hr_pos.le hr_lt1 (by positivity : 0 < δ / (4 * C_shell))
  let L₀ : ℕ := max (max (k + 2) L_tail) (Nat.ceil ((k : ℝ) / δ) + 2)
  have hL₀_ge_k : k ≤ L₀ := by
    have h1 : k + 2 ≤ L₀ := le_trans (le_max_left (k + 2) L_tail) (le_max_left _ _)
    omega
  have hk_le_δL₀ : ((k - 1 : ℕ) : ℝ) ≤ δ * (L₀ : ℝ) := by
    have h1 : (k : ℝ) / δ ≤ (L₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((k : ℝ) / δ) ≤ L₀ by
        have := le_max_right (max (k + 2) L_tail) (Nat.ceil ((k : ℝ) / δ) + 2)
        dsimp only [L₀]; omega))
    have h2 : (k : ℝ) ≤ (L₀ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    have h3 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    linarith
  obtain ⟨n_L₀, hn_L₀⟩ := tendsto_atTop_atTop.mp ha_top (g ^ L₀)
  let N₁ : ℕ := max (Nat.ceil X₀ + 2) n_L₀
  have hN₁_ge_X₀ : X₀ ≤ (N₁ : ℝ) := by
    have : Nat.ceil X₀ ≤ N₁ := by have := le_max_left (Nat.ceil X₀ + 2) n_L₀; omega
    exact le_trans (Nat.le_ceil X₀) (by exact_mod_cast this)
  have ha_ge_L₀ : ∀ n : ℕ, N₁ ≤ n → L₀ ≤ (Nat.baseDigits g (a n)).length := by
    intro n hn
    have h1 : g ^ L₀ ≤ a n := hn_L₀ n (le_trans (le_max_right _ _) hn)
    have han_ne : a n ≠ 0 := by have : 0 < g ^ L₀ := pow_pos (by omega) L₀; omega
    rw [Nat.length_baseDigits_of_ne_zero han_ne]
    by_contra hlt; push Not at hlt
    have hle : (Nat.digits g (a n)).length ≤ L₀ - 1 := by omega
    have hbound : a n < g ^ (L₀ - 1) := (Nat.digits_length_le_iff (by omega) (a n)).mp hle
    have hpow : g ^ (L₀ - 1) ≤ g ^ L₀ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let C_init : ℝ := ∑ n ∈ Finset.Ico 1 N₁, ((Nat.baseDigits g (a n)).length : ℝ)
  have hC_init_nonneg : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let M_big : ℕ := Nat.ceil (((k : ℝ) + C_init) / δ) + 2
  obtain ⟨N_big, hN_big⟩ := concatBlockStart_growth_of_tendsto hg ha_top M_big (by omega)
  refine ⟨max (N₁ + 4) N_big, fun N hN ↦ ?_⟩
  have hN_ge_N₁ : N₁ + 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_big : N_big ≤ N := le_trans (le_max_right _ _) hN
  have hSN_ge_N : (N : ℝ) ≤ (S N : ℝ) := by
    have h1 : (N : ℝ) * (M_big : ℝ) ≤ (S N : ℝ) := hN_big N hN_ge_big
    have hM1 : (1 : ℝ) ≤ (M_big : ℝ) := by exact_mod_cast (show 1 ≤ M_big by omega)
    nlinarith
  have hSN_pos : (0 : ℝ) < (S N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have hkC_le_M : (k : ℝ) + C_init ≤ (M_big : ℝ) * δ := by
    have h1 : ((k : ℝ) + C_init) / δ ≤ (M_big : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (((k : ℝ) + C_init) / δ) ≤ M_big by
        dsimp [M_big]; omega))
    exact (div_le_iff₀ hδ).mp h1
  have hC_init_le : C_init ≤ δ * (S N : ℝ) := by
    have h3 : (N : ℝ) * (M_big : ℝ) ≤ (S N : ℝ) := hN_big N hN_ge_big
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hM0_real : (0 : ℝ) ≤ (M_big : ℝ) := Nat.cast_nonneg M_big
    nlinarith
  have hNk_le : (N : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ δ * (S N : ℝ) := by
    have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h3 : (N : ℝ) * (M_big : ℝ) ≤ (S N : ℝ) := hN_big N hN_ge_big
    nlinarith
  let BadPred : ℕ → Prop := fun n ↦
    let ℓ := (Nat.baseDigits g (a n)).length
    |(List.overlapCount (List.ofFn E) (Nat.baseDigits g (a n)) : ℝ) -
      ((ℓ + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (ℓ : ℝ)
  let BadSet := (Finset.Ico N₁ N).filter BadPred
  have hN₁_ge1 : 1 ≤ N₁ := by
    have : Nat.ceil X₀ + 2 ≤ N₁ := le_max_left _ _; omega
  have hgood_bound :=
    good_overlap_sum_dev_le (N := N) hg hk E a hδ hN₁_ge1 hL₀_ge_k hk_le_δL₀ ha_ge_L₀
  have hbad_len_le :
      ∑ n ∈ BadSet, ((Nat.baseDigits g (a n)).length : ℝ) ≤ δ * (S N : ℝ) := by
    have hshell := bad_shell_length_sum_le hX₀_pos hα_pos hα_le hη_pos (min_le_left _ _)
      hδ hC_bad_pos hρ_pos hX₁' hX₂' hX₃' hX₄' hX₅' hX₆' hg hk E hbad_words hL_tail
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      hN₁_ge_X₀ ha_ge_L₀ hN_ge_N₁
    exact hshell.trans (by nlinarith)
  exact blockCount_concatBlockStart_dist_lt hg hk E a (alphaBase g f) hblock_eq hδ
    (min_le_left _ _) hN₁_ge1 (by omega) hSN_pos hC_init_le hNk_le hgood_bound hbad_len_le

private lemma dist_div_lt_of_blockStart_close {p ε s n r bs bn : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hs : 0 < s) (hn : 0 < n)
    (hr0 : 0 ≤ r) (hr_small : r ≤ (ε / 4) * s)
    (hsn : s ≤ n) (hnsr : n ≤ s + r)
    (hbn_lo : bs ≤ bn) (hbn_hi : bn ≤ bs + r)
    (hlim : |bs / s - p| < ε / 4) :
    dist (bn / n) p < ε := by
  have hbounds := abs_lt.mp hlim
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn]
    have h1 : (p - ε / 4) * s < bs := (lt_div_iff₀ hs).mp (by linarith [hbounds.1])
    have h_upper : (-ε + p) * n ≤ (p - ε / 4) * s := by
      have heq : (-ε + p) = p - ε := by ring
      rw [heq]
      by_cases hsign : 0 ≤ p - ε
      · have h2 : (p - ε) * n ≤ (p - ε) * (s + r) := mul_le_mul_of_nonneg_left hnsr hsign
        have h3 : (p - ε) * (s + r) ≤ (p - ε / 4) * s := by
          have hmul1 : p * r ≤ (ε / 4) * s := (mul_le_of_le_one_left hr0 hp1).trans hr_small
          have hmul2 : 0 ≤ ε * r := mul_nonneg hε.le hr0
          linarith [show (p - ε) * (s + r) = p * s + p * r - ε * s - ε * r by ring,
            show (p - ε / 4) * s = p * s - (ε / 4) * s by ring]
        exact h2.trans h3
      · push Not at hsign
        have h2 : (p - ε) * n ≤ (p - ε) * s := mul_le_mul_of_nonpos_left hsn hsign.le
        have h3 : (p - ε) * s ≤ (p - ε / 4) * s :=
          mul_le_mul_of_nonneg_right (by linarith) hs.le
        exact h2.trans h3
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn]
    have h1 : bs < (p + ε / 4) * s := (div_lt_iff₀ hs).mp (by linarith [hbounds.2])
    have h2 : (p + ε / 4) * s + r ≤ (ε + p) * n := by
      have hmul : (ε + p) * s ≤ (ε + p) * n := mul_le_mul_of_nonneg_left hsn (by positivity)
      linarith [show (ε + p) * s = p * s + ε * s by ring,
        show (p + ε / 4) * s = p * s + (ε / 4) * s by ring]
    linarith

private lemma tendsto_blockCount_div_of_blockStart {g k : ℕ} [NeZero g] (hg : 2 ≤ g)
    (hk : 1 ≤ k) (E : Fin k → Fin g)
    {f : ℝ → ℝ} (hf_pos : ∀ᶠ x : ℝ in atTop, 0 < f x)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hf_exp : HasGrowthExponent f α)
    (hdigits_eq : Real.digits (alphaBase g f) g =
      Nat.concatSeqDigits g (fun n ↦ Nat.floor (f n)))
    (hlim_block : Tendsto (fun N : ℕ ↦
      (blockCount g E (alphaBase g f)
          (Nat.concatBlockStart g (fun n ↦ Nat.floor (f n)) N) : ℝ) /
        (Nat.concatBlockStart g (fun n ↦ Nat.floor (f n)) N : ℝ))
      atTop (𝓝 (((g : ℝ) ^ k)⁻¹))) :
    Tendsto (fun n : ℕ ↦ (blockCount g E (alphaBase g f) n : ℝ) / (n : ℝ))
      atTop (𝓝 (((g : ℝ) ^ k)⁻¹)) := by
  have hf_top : Tendsto f atTop atTop := hf_exp.tendsto_atTop hf_pos hα_pos
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  let a : ℕ → ℕ := fun n ↦ Nat.floor (f n)
  let S : ℕ → ℕ := Nat.concatBlockStart g a
  have hfract_eq : Int.fract (alphaBase g f) = alphaBase g f :=
    fract_alphaBase_eq_self hg hf_top hdigits_eq
  have hblock_eq : ∀ n : ℕ,
      blockCount g E (alphaBase g f) n =
        List.overlapCount (List.ofFn E)
          (List.ofFn fun i : Fin n ↦ Nat.concatSeqDigits g a i.val) := by
    intro n; rw [blockCount_eq_overlapCount_ofFn]; simp [hfract_eq, hdigits_eq, a]
  rw [Metric.tendsto_atTop] at hlim_block ⊢
  intro ε hε
  obtain ⟨N_lim, hN_lim⟩ := hlim_block (ε / 4) (by positivity)
  have hf_up2 := hf_exp.eventually_rpow_le hf_pos zero_lt_one
  rw [eventually_atTop] at hf_up2
  obtain ⟨X_up, hX_up⟩ := hf_up2
  let K_step : ℕ := Nat.ceil ((16 * ((k : ℝ) + 4)) / ε) + 4
  let M_step : ℕ := 16 * K_step
  let N_start : ℕ := max (max (N_lim + 2) (Nat.ceil X_up + 2)) (max (M_step ^ 3) 4)
  refine ⟨S N_start + 1, fun n hn ↦ ?_⟩
  let N := Nat.concatBlockIndex g a n
  obtain ⟨hN1, hSN_le, hn_lt_SN1⟩ := Nat.concatBlockIndex_spec g a n
  have hN_ge_start : N_start ≤ N := by
    by_contra hlt; push Not at hlt
    have hmono_S := (Nat.concatBlockStart_strictMono g a).monotone
    have h4 : 4 ≤ N_start := by
      dsimp [N_start]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hidx_le : N ≤ N_start - 1 := by dsimp only [N] at hlt ⊢; omega
    have hstep := hmono_S hidx_le
    dsimp only at hstep
    rw [show N_start - 1 + 1 = N_start by omega] at hstep
    change Nat.concatBlockStart g a N_start + 1 ≤ n at hn
    dsimp only [N] at hstep; omega
  have hN_ge_lim : N_lim ≤ N := by
    have hst : N_lim + 2 ≤ N_start := by
      dsimp [N_start]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hN_ge_Xup : X_up ≤ (N : ℝ) := by
    have hst : Nat.ceil X_up + 2 ≤ N_start := by
      dsimp [N_start]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans (Nat.le_ceil X_up) (by exact_mod_cast (show Nat.ceil X_up ≤ N by omega))
  have hN_ge_M3 : M_step ^ 3 ≤ N :=
    le_trans (by dsimp [N_start]; exact le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge_start
  have hN_ge4 : 4 ≤ N :=
    le_trans (by dsimp [N_start]; exact le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge_start
  let L := (Nat.baseDigits g (a N)).length
  have hL_ge1 : 1 ≤ L := Nat.one_le_length_baseDigits g (a N)
  have hrem_lt : n - S N < L := by
    have hsucc := Nat.concatBlockStart_succ g a hN1; dsimp only [L, S, N] at hsucc ⊢; omega
  have haN_le_N2 : a N ≤ N ^ 2 := by
    have hfN_le : f (N : ℝ) ≤ (N : ℝ) ^ (α + 1) := hX_up _ hN_ge_Xup
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hpow_le : (N : ℝ) ^ (α + 1) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hreal : (a N : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by
      push_cast; rw [← Real.rpow_natCast (N : ℝ) 2, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      by_cases hneg : f (N : ℝ) < 0
      · simp only [a, Nat.floor_of_nonpos hneg.le, Nat.cast_zero]; positivity
      · push Not at hneg; have ha_le_f : (a N : ℝ) ≤ f (N : ℝ) := Nat.floor_le hneg; linarith
    exact_mod_cast hreal
  have hL_mul_K : (L - 1) * K_step ≤ N := by
    by_cases hL_small : L ≤ 1
    · simp [show L - 1 = 0 by omega]
    · have haN_ne : a N ≠ 0 := by
        intro h0; dsimp only [L] at hL_small; rw [h0] at hL_small; simp at hL_small
      have hpow_g : g ^ (L - 1) ≤ a N :=
        (pow_sub_one_le_and_lt_pow_of_length_baseDigits_eq hg haN_ne rfl).1
      have hpow2 : 2 ^ (L - 1) ≤ g ^ (L - 1) := Nat.pow_le_pow_left hg (L - 1)
      have hcube : (L - 1) ^ 3 ≤ 2 ^ ((L - 1) + 10) := nat_cube_le_two_pow_add_ten (L - 1)
      have h2_10 : 2 ^ ((L - 1) + 10) = 1024 * 2 ^ (L - 1) := by rw [pow_add]; ring
      have hprod_cube : ((L - 1) * K_step) ^ 3 ≤ N ^ 3 := by
        have h16 : K_step ^ 3 * 1024 ≤ M_step ^ 3 := by
          dsimp [M_step]; have hsq : 0 ≤ K_step ^ 2 := sq_nonneg K_step
          have hcb : 0 ≤ K_step ^ 3 := by positivity
          nlinarith
        calc
          ((L - 1) * K_step) ^ 3 = (L - 1) ^ 3 * K_step ^ 3 := by ring
          _ ≤ (1024 * 2 ^ (L - 1)) * K_step ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (L - 1) * (K_step ^ 3 * 1024) := by ring
          _ ≤ N ^ 2 * M_step ^ 3 := Nat.mul_le_mul (by omega) h16
          _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hN_ge_M3
          _ = N ^ 3 := by ring
      by_contra hgt; push Not at hgt
      have hlt : N ^ 3 < ((L - 1) * K_step) ^ 3 := Nat.pow_lt_pow_left hgt (by omega)
      omega
  have hSN_ge_Nsub1 : N - 1 ≤ S N := Nat.sub_one_le_concatBlockStart g a hN1
  have hSN_pos_nat : 1 ≤ S N := by omega
  have hSN_pos : (0 : ℝ) < (S N : ℝ) := by exact_mod_cast hSN_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans hSN_pos_nat hSN_le; exact_mod_cast this
  have hLk_small : ((L + k : ℕ) : ℝ) ≤ (ε / 4) * (S N : ℝ) := by
    have hK_real : (16 * ((k : ℝ) + 4)) / ε ≤ (K_step : ℝ) :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast (show Nat.ceil ((16 * ((k : ℝ) + 4)) / ε) ≤ K_step by dsimp [K_step]; omega))
    have h1 : 16 * ((k : ℝ) + 4) ≤ ε * (K_step : ℝ) := by
      have := (div_le_iff₀ hε).mp hK_real; linarith
    have hLK_real : ((L - 1 : ℕ) : ℝ) * (K_step : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_mul_K
    have hN_le_2SN : (N : ℝ) ≤ 2 * (S N : ℝ) := by
      have h1' : ((N - 1 : ℕ) : ℝ) ≤ (S N : ℝ) := by exact_mod_cast hSN_ge_Nsub1
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1'
      have hSN1_real : (1 : ℝ) ≤ (S N : ℝ) := by exact_mod_cast hSN_pos_nat
      linarith
    have hK_le_2SN : (K_step : ℝ) ≤ 2 * (S N : ℝ) := by
      have hK_le_N : (K_step : ℝ) ≤ (N : ℝ) := by
        have h1' : K_step ≤ M_step ^ 3 :=
          le_trans (show K_step ≤ M_step by dsimp [M_step]; omega)
            (Nat.le_self_pow (by omega) M_step)
        exact_mod_cast le_trans h1' hN_ge_M3
      linarith
    have hL_cast : ((L + k : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) + (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hL_ge1, Nat.cast_one]; ring
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hL1_nonneg : (0 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h16_bound : 16 * ((L + k : ℕ) : ℝ) ≤ 4 * ε * (S N : ℝ) := by
      calc
        16 * ((L + k : ℕ) : ℝ) = 16 * (((L - 1 : ℕ) : ℝ) + (k : ℝ) + 1) := by rw [hL_cast]
        _ ≤ ((L - 1 : ℕ) : ℝ) * (16 * ((k : ℝ) + 4)) + 16 * ((k : ℝ) + 4) := by nlinarith
        _ ≤ ((L - 1 : ℕ) : ℝ) * (ε * (K_step : ℝ)) + ε * (K_step : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hL1_nonneg) h1
        _ = ε * (((L - 1 : ℕ) : ℝ) * (K_step : ℝ)) + ε * (K_step : ℝ) := by ring
        _ ≤ ε * (2 * (S N : ℝ)) + ε * (2 * (S N : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hLK_real.trans hN_le_2SN) hε.le)
                (mul_le_mul_of_nonneg_left hK_le_2SN hε.le)
        _ = 4 * ε * (S N : ℝ) := by ring
    linarith
  have hprefix_split :
      (List.ofFn fun i : Fin n ↦ Nat.concatSeqDigits g a i.val) =
        (List.ofFn fun i : Fin (S N) ↦ Nat.concatSeqDigits g a i.val) ++
          (List.ofFn fun i : Fin (n - S N) ↦ Nat.concatSeqDigits g a (S N + i.val)) := by
    rw [List.ext_getElem_iff]
    refine ⟨by simp only [List.length_ofFn, List.length_append]
               dsimp only [S, N] at hSN_le ⊢; omega, fun idx h1 h2 ↦ ?_⟩
    rw [List.getElem_ofFn]
    by_cases hidx : idx < S N
    · rw [List.getElem_append_left (by simpa using hidx), List.getElem_ofFn]
    · push Not at hidx
      rw [List.getElem_append_right (by simpa using hidx)]
      simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega
  have hbc_ge : blockCount g E (alphaBase g f) (S N) ≤ blockCount g E (alphaBase g f) n := by
    rw [hblock_eq n, hblock_eq (S N), hprefix_split]
    exact le_trans (Nat.le_add_right _ _) (List.le_overlapCount_append (by simp [hk]) _ _)
  have hbc_le : blockCount g E (alphaBase g f) n ≤
      blockCount g E (alphaBase g f) (S N) + (L + k) := by
    rw [hblock_eq n, hblock_eq (S N), hprefix_split]
    have h1 := List.overlapCount_append_le (List.ofFn E)
      (List.ofFn fun i : Fin (S N) ↦ Nat.concatSeqDigits g a i.val)
      (List.ofFn fun i : Fin (n - S N) ↦ Nat.concatSeqDigits g a (S N + i.val))
    have h2 := List.overlapCount_le_length
      (by simp only [List.length_ofFn]; omega : 1 ≤ (List.ofFn E).length)
      (w := List.ofFn fun i : Fin (n - S N) ↦ Nat.concatSeqDigits g a (S N + i.val))
    simp only [List.length_ofFn] at h1 h2; dsimp only [L] at hrem_lt ⊢; omega
  have hlim_N :
      |(blockCount g E (alphaBase g f) (S N) : ℝ) / (S N : ℝ) - ((g : ℝ) ^ k)⁻¹| < ε / 4 := by
    have := hN_lim N hN_ge_lim; rw [Real.dist_eq] at this; exact this
  have hn_le_SN_Lk : n ≤ S N + (L + k) := by dsimp only [L] at hrem_lt ⊢; omega
  exact dist_div_lt_of_blockStart_close (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hg_gt1.le)) hε hSN_pos hn_pos (Nat.cast_nonneg _)
    hLk_small (by exact_mod_cast hSN_le) (by exact_mod_cast hn_le_SN_Lk)
    (by exact_mod_cast hbc_ge) (by exact_mod_cast hbc_le) hlim_N

/-! ### 3. The Szüsz–Volkmann–Pollack–Vandehey Theorem and Classical Examples -/

/-- **Szüsz–Volkmann–Pollack–Vandehey Theorem**: Suppose `f : ℝ → ℝ` is differentiable for all
sufficiently large `x`, monotonically increasing and positive for all sufficiently large `x`, and
both `η(f)` and `η(deriv f)` exist with `0 < η(f) ≤ 1` (and `deriv f > 0` eventually). Then `f`
is a Champernowne function. -/
theorem isChampernowneFunction_of_hasGrowthExponent {f : ℝ → ℝ}
    (hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x)
    (hmono : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → f x ≤ f y)
    (hf_pos : ∀ᶠ x : ℝ in atTop, 0 < f x)
    (hd_pos : ∀ᶠ x : ℝ in atTop, 0 < deriv f x)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hf_exp : HasGrowthExponent f α)
    (hd_exp : ExistsGrowthExponent (deriv f)) :
    IsChampernowneFunction f := by
  have hf_top : Tendsto f atTop atTop := hf_exp.tendsto_atTop hf_pos hα_pos
  obtain ⟨β, hβ_exp⟩ := hd_exp
  have hβ_eq : β = α - 1 :=
    HasGrowthExponent.deriv_eq_sub_one hdiff hf_pos hd_pos hα_pos hf_exp hβ_exp
  subst hβ_eq
  refine ⟨hf_top, fun g _ hg ↦ ⟨hg, fun k hk ↦ ⟨hg, fun E ↦ ?_⟩⟩⟩
  have hdigits_eq := digits_alphaBase_eq_of_growth hg hdiff hf_pos hd_pos hα_pos hα_le hf_exp hβ_exp
  have hlim_block :=
    tendsto_blockCount_concatBlockStart_div hg hk E hdiff hmono hf_pos hd_pos hα_pos hα_le
      hf_exp hβ_exp
  exact tendsto_blockCount_div_of_blockStart hg hk E hf_pos hα_pos hα_le hf_exp hdigits_eq
    hlim_block

/-- The identity function `x ↦ x` is a Champernowne function (with `η(id) = 1` and `η(id') = 0`),
implying in particular the normality of Champernowne's constant `0.1234567891011...` in every
base `g ≥ 2`. -/
theorem isChampernowneFunction_id : IsChampernowneFunction id := by
  have hd_eq : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext x; exact deriv_id x
  have hf_exp : HasGrowthExponent id 1 := by
    rw [hasGrowthExponent_iff]
    refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx; simp [div_self (Real.log_pos hx).ne']
  exact isChampernowneFunction_of_hasGrowthExponent
    (Eventually.of_forall fun _ ↦ differentiableAt_id)
    (Eventually.of_forall fun _ _ hxy ↦ hxy) (eventually_gt_atTop 0)
    (by rw [hd_eq]; exact Eventually.of_forall fun _ ↦ zero_lt_one)
    zero_lt_one le_rfl hf_exp ⟨0, by rw [hasGrowthExponent_iff, hd_eq]; simp⟩

/-- The square-root function `x ↦ √x` is a Champernowne function (with `η(√·) = 1/2` and
`η((√·)') = -1/2`), implying the normality of `0.1112222233333334...` in every base `g ≥ 2`. -/
theorem isChampernowneFunction_sqrt : IsChampernowneFunction Real.sqrt := by
  have hdiff : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ Real.sqrt x :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ (Real.hasDerivAt_sqrt hx.ne').differentiableAt
  have hf_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.sqrt x :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ Real.sqrt_pos.mpr hx
  have hd_pos : ∀ᶠ x : ℝ in atTop, 0 < deriv Real.sqrt x :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ by
      rw [(Real.hasDerivAt_sqrt hx.ne').deriv]; positivity
  have hd_exp : ExistsGrowthExponent (deriv Real.sqrt) := by
    refine ⟨-(1 / 2), ?_⟩; rw [hasGrowthExponent_iff]
    have hev : ∀ᶠ x : ℝ in atTop,
        Real.log (deriv Real.sqrt x) / Real.log x = -(Real.log 2 / Real.log x) - 1 / 2 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      rw [(Real.hasDerivAt_sqrt hx_pos.ne').deriv, one_div, Real.log_inv,
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx_pos).ne', Real.log_sqrt hx_pos.le]
      field_simp; ring
    refine tendsto_congr' hev |>.mpr ?_
    have hterm : Tendsto (fun x : ℝ ↦ Real.log 2 / Real.log x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    simpa using hterm.neg.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  exact isChampernowneFunction_of_hasGrowthExponent hdiff
    (Eventually.of_forall fun _ _ hxy ↦ Real.sqrt_le_sqrt hxy) hf_pos hd_pos
    (by norm_num) (by norm_num) hasGrowthExponent_sqrt hd_exp

end Real
