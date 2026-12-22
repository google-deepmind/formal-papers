module

public import PaperLib.Analysis.Asymptotics.Karamata

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regularly Varying Sequences (Bojanic--Seneta and Galambos--Seneta Theory)

Building on `PaperLib.Analysis.Asymptotics.RegularVariation` and
`PaperLib.Analysis.Asymptotics.Karamata`, this module develops Karamata's theory of regularly
varying sequences (Bojanic--Seneta 1973, Galambos--Seneta 1973): core algebraic closure,
Bojanic--Seneta's ratio theorem $u_{n+1}/u_n \to 1$, bridge to continuous regular variation on
$\mathbb{R}$, Bojanic--Seneta Theorems 4 and 6, Galambos--Seneta Condition (B), and sharpness
counterexamples.

## Main declarations

- `Asymptotics.IsRegularlyVaryingSeq`, `Asymptotics.isRegularlyVaryingSeq_iff`,
  `Asymptotics.isRegularlyVaryingSeq_def`, `Asymptotics.IsRegularlyVaryingSeq.index_unique`,
  `Asymptotics.IsRegularlyVaryingSeq.of_isEquivalent`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_succ_div_one`,
  `Asymptotics.IsRegularlyVaryingSeq.shift_succ`, `Asymptotics.IsRegularlyVaryingSeq.shift_pred`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_atTop_of_pos`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_zero_of_neg`.
- `Asymptotics.isRegularlyVaryingSeq_iff_isRegularlyVarying_floor`,
  `Asymptotics.isRegularlyVaryingSeq_of_isRegularlyVarying`,
  `Asymptotics.IsRegularlyVaryingSeq.exists_measurable_isRegularlyVarying`.
- `Asymptotics.tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div`,
  `Asymptotics.isRegularlyVaryingSeq_of_tendsto_mul_one_sub_div`,
  `Asymptotics.isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div`.
- `Asymptotics.IsRegularlyVaryingSeq.isEquivalent_sum_Icc`,
  `Asymptotics.IsRegularlyVaryingSeq.isEquivalent_sum_Ico`,
  `Asymptotics.isRegularlyVaryingSeq_iff_tendsto_sum_div`,
  `Asymptotics.IsRegularlyVaryingSeq.isRegularlyVaryingSeq_sum_Icc`,
  `Asymptotics.IsRegularlyVaryingSeq.isRegularlyVaryingSeq_sum_Ico`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_mul_one_sub_div_sum_Icc`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_mul_succ_div_sub_one_sum_Icc`,
  `Asymptotics.IsRegularlyVaryingSeq.tendsto_mul_one_sub_div_sum_Ico`.
- `Asymptotics.eventually_strictMono_rpow_neg_mul_of_tendsto_mul_one_sub_div`,
  `Asymptotics.eventually_strictAnti_rpow_neg_mul_of_tendsto_mul_one_sub_div`,
  `Asymptotics.isRegularlyVaryingSeq_of_eventually_monotone`,
  `Asymptotics.isRegularlyVaryingSeq_iff_exists_isEquivalent_eventually_monotone`.
- `Asymptotics.exists_isRegularlyVaryingSeq`, `Asymptotics.not_isRegularlyVaryingSeq_exp`,
  `Asymptotics.exists_not_isRegularlyVaryingSeq`,
  `Asymptotics.exists_isRegularlyVaryingSeq_zero_not_tendsto_mul_succ_div_sub_one`.

## References

* Marco Bertenghi, Lucile Laulin, *A universal scaling limit for diffusive amnesic
  step-reinforced random walks*, arXiv:2402.09202 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Core Predicate and Basic API -/

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is regularly varying of index $\rho \in \mathbb{R}$
if $u_n > 0$ eventually as $n \to \infty$ and $\lim_{n \to \infty} u_{\lfloor c n \rfloor} / u_n =
c^\rho$ for every $c > 0$. -/
@[expose]
def IsRegularlyVaryingSeq (u : ℕ → ℝ) (ρ : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < u n) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ u ⌊c * (n : ℝ)⌋₊ / u n) atTop (𝓝 (c ^ ρ))

/-- Characterization of `IsRegularlyVaryingSeq u ρ`. -/
lemma isRegularlyVaryingSeq_iff {u : ℕ → ℝ} {ρ : ℝ} :
    IsRegularlyVaryingSeq u ρ ↔
      (∀ᶠ n in atTop, 0 < u n) ∧
        ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ u ⌊c * (n : ℝ)⌋₊ / u n) atTop (𝓝 (c ^ ρ)) := Iff.rfl

/-- Definitional unfolding of `IsRegularlyVaryingSeq u ρ`. -/
lemma isRegularlyVaryingSeq_def (u : ℕ → ℝ) (ρ : ℝ) :
    IsRegularlyVaryingSeq u ρ = ((∀ᶠ n in atTop, 0 < u n) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ u ⌊c * (n : ℝ)⌋₊ / u n) atTop (𝓝 (c ^ ρ))) := rfl

/-- A regularly varying sequence is eventually strictly positive. -/
lemma IsRegularlyVaryingSeq.eventually_pos {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : ∀ᶠ n in atTop, 0 < u n := hu.1

/-- A regularly varying sequence is eventually nonzero. -/
lemma IsRegularlyVaryingSeq.eventually_ne_zero {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : ∀ᶠ n in atTop, u n ≠ 0 := hu.1.mono fun _ hn ↦ hn.ne'

/-- Floor-scaled ratio limit $u_{\lfloor c n \rfloor} / u_n \to c^\rho$ for $c > 0$. -/
lemma IsRegularlyVaryingSeq.tendsto_div_floor {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ u ⌊c * (n : ℝ)⌋₊ / u n) atTop (𝓝 (c ^ ρ)) := hu.2 c hc

private lemma tendsto_floor_const_mul_natCast {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ⌊c * (n : ℝ)⌋₊) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun (M : ℕ) ↦ ⟨(⌈(M : ℝ) / c⌉₊ : ℕ), fun n hn ↦ Nat.le_floor ?_⟩
  have h1 : (M : ℝ) / c ≤ n := (Nat.le_ceil ((M : ℝ) / c)).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at h1; linarith

private lemma tendsto_floor_const_mul_div_natCast {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  have h_lo : Tendsto (fun n : ℕ ↦ c - 1 / (n : ℝ)) atTop (𝓝 c) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]; exact Nat.floor_le (by positivity)

/-- Regular variation of sequences is invariant under eventual equality along `atTop`. -/
theorem IsRegularlyVaryingSeq.congr {u₁ u₂ : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u₁ ρ) (heq : u₁ =ᶠ[atTop] u₂) : IsRegularlyVaryingSeq u₂ ρ :=
  ⟨hu.1.mp (heq.mono fun _ h hpos ↦ h ▸ hpos), fun c hc ↦ (hu.tendsto_div_floor hc).congr'
    (((tendsto_floor_const_mul_natCast hc).eventually heq).mp
      (heq.mono fun _ h₂ h₁ ↦ by dsimp only; rw [h₁, h₂]))⟩

/-- Regular variation of sequences is preserved under asymptotic equivalence `~[atTop]`. -/
theorem IsRegularlyVaryingSeq.of_isEquivalent {u v : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hvu : v ~[atTop] u) : IsRegularlyVaryingSeq v ρ := by
  have hlim1 := (isEquivalent_iff_tendsto_one hu.eventually_ne_zero).mp hvu
  have hv_pos : ∀ᶠ n in atTop, 0 < v n :=
    (hu.1.and (hlim1.eventually (Ioi_mem_nhds zero_lt_one))).mono fun _ ⟨hun, hdiv⟩ ↦
      (div_pos_iff_of_pos_right hun).mp hdiv
  refine ⟨hv_pos, fun c hc ↦ ?_⟩
  have hprod := ((hlim1.comp (tendsto_floor_const_mul_natCast hc)).mul
    (hu.tendsto_div_floor hc)).mul (hlim1.inv₀ one_ne_zero)
  rw [one_mul, inv_one, mul_one] at hprod
  refine hprod.congr' (hu.eventually_ne_zero.and
    (((tendsto_floor_const_mul_natCast hc).eventually hu.eventually_ne_zero).and hv_pos) |>.mono
    fun n ⟨hun, hucn, hvn⟩ ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply]; field_simp [hun, hucn, hvn.ne'])

/-- Uniqueness of the index of regular variation for sequences. -/
theorem IsRegularlyVaryingSeq.index_unique {u : ℕ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hu₁ : IsRegularlyVaryingSeq u ρ₁) (hu₂ : IsRegularlyVaryingSeq u ρ₂) : ρ₁ = ρ₂ := by
  have hlog := congr_arg Real.log
    (tendsto_nhds_unique (hu₁.tendsto_div_floor two_pos) (hu₂.tendsto_div_floor two_pos))
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hlog
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hlog

/-- Every positive constant sequence $n \mapsto c$ ($c > 0$) is regularly varying of index $0$. -/
theorem isRegularlyVaryingSeq_const {c : ℝ} (hc : 0 < c) : IsRegularlyVaryingSeq (fun _ ↦ c) 0 :=
  ⟨Eventually.of_forall fun _ ↦ hc, fun _ _ ↦ by simp [hc.ne']⟩

/-- For every $\rho \in \mathbb{R}$, $n \mapsto n^\rho$ is regularly varying of index $\rho$. -/
theorem isRegularlyVaryingSeq_rpow (ρ : ℝ) : IsRegularlyVaryingSeq (fun n : ℕ ↦ (n : ℝ) ^ ρ) ρ :=
  ⟨(eventually_gt_atTop 0).mono fun n hn ↦ Real.rpow_pos_of_pos (by exact_mod_cast hn) ρ,
    fun c hc ↦ ((tendsto_floor_const_mul_div_natCast hc).rpow_const (p := ρ)
      (Or.inl hc.ne')).congr' ((eventually_gt_atTop 0).and
        ((tendsto_floor_const_mul_natCast hc).eventually (eventually_gt_atTop 0)) |>.mono
        fun _ ⟨_, _⟩ ↦ Real.div_rpow (by positivity) (by positivity) ρ)⟩

/-- Product closure for regularly varying sequences. -/
theorem IsRegularlyVaryingSeq.mul {u v : ℕ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ₁) (hv : IsRegularlyVaryingSeq v ρ₂) :
    IsRegularlyVaryingSeq (fun n ↦ u n * v n) (ρ₁ + ρ₂) := by
  refine ⟨(hu.1.and hv.1).mono fun _ ⟨h₁, h₂⟩ ↦ mul_pos h₁ h₂, fun c hc ↦ ?_⟩
  have hlim := (hu.tendsto_div_floor hc).mul (hv.tendsto_div_floor hc)
  rw [← Real.rpow_add hc] at hlim; exact hlim.congr fun n ↦ (mul_div_mul_comm _ _ _ _).symm

/-- Reciprocal closure for regularly varying sequences. -/
theorem IsRegularlyVaryingSeq.inv {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : IsRegularlyVaryingSeq (fun n ↦ (u n)⁻¹) (-ρ) := by
  refine ⟨hu.1.mono fun _ hn ↦ inv_pos.mpr hn, fun c hc ↦ ?_⟩
  have hlim := (hu.tendsto_div_floor hc).inv₀ (Real.rpow_pos_of_pos hc ρ).ne'
  rw [← Real.rpow_neg hc.le] at hlim
  exact hlim.congr fun n ↦ by dsimp only; rw [inv_div, inv_div_inv]

/-- Quotient closure for regularly varying sequences. -/
theorem IsRegularlyVaryingSeq.div {u v : ℕ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ₁) (hv : IsRegularlyVaryingSeq v ρ₂) :
    IsRegularlyVaryingSeq (fun n ↦ u n / v n) (ρ₁ - ρ₂) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hu.mul hv.inv

/-- Real power closure for regularly varying sequences. -/
theorem IsRegularlyVaryingSeq.rpow_const {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (α : ℝ) :
    IsRegularlyVaryingSeq (fun n ↦ (u n) ^ α) (α * ρ) := by
  refine ⟨hu.1.mono fun _ hn ↦ Real.rpow_pos_of_pos hn α, fun c hc ↦ ?_⟩
  have hlim :=
    (hu.tendsto_div_floor hc).rpow_const (p := α) (Or.inl (Real.rpow_pos_of_pos hc ρ).ne')
  rw [← Real.rpow_mul hc.le, mul_comm ρ α] at hlim
  exact hlim.congr' (hu.1.and ((tendsto_floor_const_mul_natCast hc).eventually hu.1) |>.mono
    fun _ ⟨hun, hucn⟩ ↦ Real.div_rpow hucn.le hun.le α)

/-- Natural power closure for regularly varying sequences. -/
theorem IsRegularlyVaryingSeq.pow_nat {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (k : ℕ) :
    IsRegularlyVaryingSeq (fun n ↦ u n ^ k) ((k : ℝ) * ρ) :=
  (hu.rpow_const k).congr (Eventually.of_forall fun n ↦ Real.rpow_natCast (u n) k)

/-- Sum closure for regularly varying sequences of the same index $\rho$. -/
theorem IsRegularlyVaryingSeq.add {u v : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hv : IsRegularlyVaryingSeq v ρ) :
    IsRegularlyVaryingSeq (fun n ↦ u n + v n) ρ := by
  refine ⟨(hu.1.and hv.1).mono fun _ ⟨h₁, h₂⟩ ↦ add_pos h₁ h₂, fun c hc ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| hu.1.and <| hv.1.and <|
    ((hu.tendsto_div_floor hc).eventually (Metric.ball_mem_nhds _ hε)).and
      ((hv.tendsto_div_floor hc).eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hun, hvn, hdu, hdv⟩ := hN n hn; rw [Real.dist_eq] at hdu hdv
  have hsum : 0 < u n + v n := add_pos hun hvn
  have h1 := (div_lt_iff₀ hun).mp (by rwa [div_sub' hun.ne', abs_div, abs_of_pos hun] at hdu)
  have h2 := (div_lt_iff₀ hvn).mp (by rwa [div_sub' hvn.ne', abs_div, abs_of_pos hvn] at hdv)
  dsimp only; rw [Real.dist_eq, div_sub' hsum.ne', abs_div, abs_of_pos hsum, div_lt_iff₀ hsum,
    show u ⌊c * (n : ℝ)⌋₊ + v ⌊c * (n : ℝ)⌋₊ - (u n + v n) * c ^ ρ =
      (u ⌊c * (n : ℝ)⌋₊ - u n * c ^ ρ) + (v ⌊c * (n : ℝ)⌋₊ - v n * c ^ ρ) by ring]
  linarith [abs_add_le (u ⌊c * (n : ℝ)⌋₊ - u n * c ^ ρ) (v ⌊c * (n : ℝ)⌋₊ - v n * c ^ ρ)]

private lemma volume_bad_floor_step_le {m : ℕ} (hm : 100 ≤ m) :
    volume {c ∈ Icc (1 / 4 : ℝ) (1 / 2) | ⌊c * (m : ℝ)⌋₊ ≠ ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊} ≤
      ENNReal.ofReal (5 / 32) := by
  let J : Finset ℕ := Finset.Icc (m / 4) ((m + 1) / 2)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm4 : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 4
  have hB_sub : {c ∈ Icc (1 / 4 : ℝ) (1 / 2) | ⌊c * (m : ℝ)⌋₊ ≠ ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊} ⊆
      ⋃ j ∈ J, Ico ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ((j : ℝ) / (m : ℝ)) := by
    intro c ⟨hc_mem, hne⟩; have hc0 : 0 ≤ c := by linarith [hc_mem.1]
    have hlt := lt_of_le_of_ne (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ m) hc0)) hne
    let j : ℕ := ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊
    have hj_le : (j : ℝ) ≤ c * ((m + 1 : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hc0 hm1_pos.le)
    have hcm_lt : c * (m : ℝ) < j := by
      by_contra hcon; push Not at hcon; exact absurd (Nat.le_floor hcon) hlt.not_ge
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨
      by exact_mod_cast (show ((m / 4 : ℕ) : ℝ) < j by nlinarith [hc_mem.1]).le,
      by have h2' : 2 * j ≤ m + 1 := by exact_mod_cast
          (by nlinarith [hj_le, hc_mem.2] : (2 : ℝ) * j ≤ ((m + 1 : ℕ) : ℝ))
         omega⟩) ⟨(div_le_iff₀ hm1_pos).mpr hj_le, (lt_div_iff₀ hm_pos).mpr hcm_lt⟩
  calc volume _ ≤ volume (⋃ j ∈ J, Ico ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ((j : ℝ) / (m : ℝ))) :=
        measure_mono hB_sub
    _ ≤ ∑ j ∈ J, volume (Ico ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ((j : ℝ) / (m : ℝ))) :=
        measure_biUnion_finset_le J _
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal (1 / (2 * (m : ℝ))) := Finset.sum_le_sum fun j hj ↦ by
        rw [Real.volume_Ico]; refine ENNReal.ofReal_le_ofReal ?_
        have hj2 : (2 : ℝ) * j ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hj).2; omega : 2 * j ≤ m + 1)
        have hdiff : (j : ℝ) / (m : ℝ) - (j : ℝ) / ((m + 1 : ℕ) : ℝ) =
            (j : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
        rw [hdiff, div_le_div_iff₀ (mul_pos hm_pos hm1_pos) (mul_pos two_pos hm_pos)]; nlinarith
    _ = (J.card : ENNReal) * ENNReal.ofReal (1 / (2 * (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (5 / 32) := by
        have hcard : J.card ≤ m / 4 + 3 := by dsimp only [J]; rw [Nat.card_Icc]; omega
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard' : (J.card : ℝ) ≤ ((m / 4 : ℕ) : ℝ) + 3 := by
          have := (Nat.cast_le (α := ℝ)).mpr hcard; push_cast at this; linarith
        have hm100 : (100 : ℝ) ≤ m := by exact_mod_cast hm
        rw [mul_one_div, div_le_iff₀ (mul_pos two_pos hm_pos)]; nlinarith

/-- Bojanic--Seneta ratio-to-one theorem: for any regularly varying sequence $u$,
$u_{n+1} / u_n \to 1$ as $n \to \infty$. -/
theorem IsRegularlyVaryingSeq.tendsto_succ_div_one {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : Tendsto (fun n : ℕ ↦ u (n + 1) / u n) atTop (𝓝 1) := by
  by_contra h_not; rw [Metric.tendsto_atTop] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu.1
  have h_seq : ∀ k : ℕ, ∃ m : ℕ, max (4 * N₀ + 100) k ≤ m ∧ ε ≤ |u (m + 1) / u m - 1| := fun k ↦
    let ⟨m, hm, hd⟩ := h_bad (max (4 * N₀ + 100) k); ⟨m, hm, by simpa [Real.dist_eq] using hd⟩
  choose n hn_ge hn_dist using h_seq
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_right _ _).trans (hn_ge k)) tendsto_id
  let s : Set ℝ := Icc (1 / 4 : ℝ) (1 / 2)
  have hmeas : ∀ seq : ℕ → ℕ, ∀ k, StronglyMeasurable
      (fun c : ℝ ↦ u ⌊c * (seq k : ℝ)⌋₊ / u (seq k)) := fun seq k ↦
    (((measurable_of_countable u).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))).div_const _).stronglyMeasurable
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 32) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (hmeas n) (measurable_id.pow_const ρ).stronglyMeasurable (s := s) measurableSet_Icc
    measure_Icc_lt_top.ne (Eventually.of_forall fun c hc ↦
      (hu.tendsto_div_floor (by linarith [hc.1])).comp hn_top) hδ
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (hmeas (fun k ↦ n k + 1)) (measurable_id.pow_const ρ).stronglyMeasurable (s := s)
    measurableSet_Icc measure_Icc_lt_top.ne (Eventually.of_forall fun c hc ↦
      (hu.tendsto_div_floor (by linarith [hc.1])).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_succ _) hn_top)) hδ
  let m₀ : ℝ := min ((1 / 4 : ℝ) ^ ρ) ((1 / 2 : ℝ) ^ ρ)
  have hm₀_pos : 0 < m₀ :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) ρ) (Real.rpow_pos_of_pos (by norm_num) ρ)
  let η : ℝ := min (m₀ / 2) (ε * m₀ / 4)
  have hη_pos : 0 < η := lt_min (half_pos hm₀_pos) (div_pos (mul_pos hε hm₀_pos) (by norm_num))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₁_unif η hη_pos)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₂_unif η hη_pos)
  let k : ℕ := max K₁ K₂; let m : ℕ := n k
  have hm_ge : 4 * N₀ + 100 ≤ m := (le_max_left _ _).trans (hn_ge k)
  let B : Set ℝ := {c ∈ s | ⌊c * (m : ℝ)⌋₊ ≠ ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊}
  have h_good : (s \ (t₁ ∪ t₂ ∪ B)).Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hvol := (measure_mono (fun c hc ↦ by by_contra hn; exact h_empty.subset ⟨hc, hn⟩)).trans
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le t₁ t₂).trans (add_le_add ht₁_le ht₂_le))
        (volume_bad_floor_step_le (by omega : 100 ≤ m))))
    rw [show volume s = ENNReal.ofReal (1 / 4) by dsimp only [s]; rw [Real.volume_Icc]; norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hvol
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hvol; norm_num at h_real
  obtain ⟨c, hc_s, hc_not⟩ := h_good
  have hfloor_eq : ⌊c * (m : ℝ)⌋₊ = ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊ := by
    by_contra hne; exact hc_not (Or.inr ⟨hc_s, hne⟩)
  let fc : ℝ := u ⌊c * (m : ℝ)⌋₊ / u m; let gc : ℝ := u ⌊c * ((m + 1 : ℕ) : ℝ)⌋₊ / u (m + 1)
  have hf_close : |fc - c ^ ρ| < η := by
    simpa [Real.dist_eq, abs_sub_comm, fc, m] using
      hK₁ k (le_max_left _ _) c ⟨hc_s, fun h ↦ hc_not (Or.inl (Or.inl h))⟩
  have hg_close : |gc - c ^ ρ| < η := by
    simpa [Real.dist_eq, abs_sub_comm, gc, m] using
      hK₂ k (le_max_right _ _) c ⟨hc_s, fun h ↦ hc_not (Or.inl (Or.inr h))⟩
  have hc_rpow_ge : m₀ ≤ c ^ ρ := by
    rcases le_or_gt 0 ρ with hρ | hρ
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hc_s.1 hρ)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith [hc_s.1]) hc_s.2 hρ.le)
  have hg_pos : m₀ / 2 < gc := by
    linarith [(abs_lt.mp hg_close).1, min_le_left (m₀ / 2) (ε * m₀ / 4)]
  have hg0 : 0 < gc := lt_trans (half_pos hm₀_pos) hg_pos
  have h_uc_pos : 0 < u ⌊c * (m : ℝ)⌋₊ := hN₀ _ (Nat.le_floor <| by
    have : (4 * N₀ : ℝ) ≤ m := by exact_mod_cast (by omega : 4 * N₀ ≤ m)
    nlinarith [hc_s.1])
  have h_ratio_eq : u (m + 1) / u m = fc / gc := by
    dsimp only [fc, gc]; rw [← hfloor_eq]
    field_simp [(hN₀ m (by omega)).ne', (hN₀ (m + 1) (by omega)).ne', h_uc_pos.ne']
  have h_err : |u (m + 1) / u m - 1| < ε := by
    rw [h_ratio_eq, div_sub_one hg0.ne', abs_div, abs_of_pos hg0]
    have h_num : |fc - gc| < 2 * η := by
      rw [show fc - gc = (fc - c ^ ρ) - (gc - c ^ ρ) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    calc |fc - gc| / gc < (2 * η) / gc := div_lt_div_of_pos_right h_num hg0
      _ ≤ (2 * η) / (m₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hm₀_pos) hg_pos.le
      _ = 4 * η / m₀ := by ring
      _ ≤ 4 * (ε * m₀ / 4) / m₀ := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp [hm₀_pos.ne']
  exact lt_irrefl ε ((hn_dist k).trans_lt h_err)

private lemma IsRegularlyVaryingSeq.isEquivalent_shift_pred {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : (fun n ↦ u (n - 1)) ~[atTop] u := by
  refine isEquivalent_of_tendsto_one ?_
  have h_sub_top : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by omega⟩
  have h1 := (hu.tendsto_succ_div_one.comp h_sub_top).inv₀ one_ne_zero; rw [inv_one] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply, Pi.div_apply]; rw [inv_div, Nat.sub_add_cancel hn]

/-- Shifting a regularly varying sequence forward by $1$ preserves regular variation and index. -/
theorem IsRegularlyVaryingSeq.shift_succ {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : IsRegularlyVaryingSeq (fun n ↦ u (n + 1)) ρ :=
  hu.of_isEquivalent (isEquivalent_of_tendsto_one hu.tendsto_succ_div_one)

/-- Shifting a regularly varying sequence backward by $1$ preserves regular variation and index. -/
theorem IsRegularlyVaryingSeq.shift_pred {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) : IsRegularlyVaryingSeq (fun n ↦ u (n - 1)) ρ :=
  hu.of_isEquivalent hu.isEquivalent_shift_pred

/-! ### 2. Bridge to Continuous Regular Variation on `ℝ` -/

private lemma tendsto_add_nat_div_self {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ u (m + j) / u m) atTop (𝓝 1) := by
  induction j with
  | zero => exact tendsto_const_nhds.congr' (hu.eventually_ne_zero.mono fun m hm ↦ by simp [hm])
  | succ j ih =>
    have hstep := (hu.tendsto_succ_div_one.comp (tendsto_add_atTop_nat j)).mul ih
    rw [one_mul] at hstep
    exact hstep.congr' (((tendsto_add_atTop_nat j).eventually hu.eventually_ne_zero).mono
      fun m hm ↦ by dsimp only [Function.comp_apply]; rw [← add_assoc, div_mul_div_cancel₀ hm])

/-- Bridge theorem: $u : \mathbb{N} \to \mathbb{R}$ is regularly varying of index $\rho$ if and
only if its piecewise-constant floor extension $x \mapsto u_{\lfloor x \rfloor}$ is regularly
varying of index $\rho$ on $\mathbb{R}$. -/
theorem isRegularlyVaryingSeq_iff_isRegularlyVarying_floor {u : ℕ → ℝ} {ρ : ℝ} :
    IsRegularlyVaryingSeq u ρ ↔ IsRegularlyVarying (fun x : ℝ ↦ u ⌊x⌋₊) ρ := by
  constructor
  · intro hu
    have hfloor_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun x hx ↦ Nat.le_floor hx⟩
    refine ⟨hfloor_top.eventually hu.1, fun c hc ↦ ?_⟩
    let M : ℕ := ⌈c⌉₊
    have h_fin : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ j ≤ M, |u (m + j) / u m - 1| < ε := fun ε hε ↦
      (eventually_all_finset (Finset.Iic M)).mpr
        (fun j _ ↦ (tendsto_add_nat_div_self hu j).eventually (Metric.ball_mem_nhds 1 hε))
        |>.mono fun m hm j hj ↦ by simpa [Real.dist_eq] using hm j (Finset.mem_Iic.mpr hj)
    have h_cn_top : Tendsto (fun x : ℝ ↦ ⌊c * (⌊x⌋₊ : ℝ)⌋₊) atTop atTop :=
      (tendsto_floor_const_mul_natCast hc).comp hfloor_top
    have h_unif : Tendsto (fun x : ℝ ↦ u ⌊c * x⌋₊ / u ⌊c * (⌊x⌋₊ : ℝ)⌋₊) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
        ((eventually_ge_atTop (0 : ℝ)).and (h_cn_top.eventually (h_fin ε hε)))
      refine ⟨X₀, fun x hx ↦ ?_⟩
      obtain ⟨hx0, hm_all⟩ := hX₀ x hx
      have h_lo : ⌊c * (⌊x⌋₊ : ℝ)⌋₊ ≤ ⌊c * x⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hc.le)
      have h_hi : ⌊c * x⌋₊ ≤ ⌊c * (⌊x⌋₊ : ℝ)⌋₊ + M := by
        rw [← Nat.floor_add_natCast (by positivity)]
        exact Nat.floor_mono (by have := Nat.lt_floor_add_one x; have := Nat.le_ceil c; nlinarith)
      let j : ℕ := ⌊c * x⌋₊ - ⌊c * (⌊x⌋₊ : ℝ)⌋₊
      have hj_add : ⌊c * x⌋₊ = ⌊c * (⌊x⌋₊ : ℝ)⌋₊ + j := by omega
      simpa only [Real.dist_eq, hj_add] using hm_all j (by omega)
    have hprod := h_unif.mul ((hu.tendsto_div_floor hc).comp hfloor_top)
    rw [one_mul] at hprod
    exact hprod.congr' ((h_cn_top.eventually hu.eventually_ne_zero).mono fun _ hx ↦
      div_mul_div_cancel₀ hx)
  · intro hf
    exact ⟨(tendsto_natCast_atTop_atTop.eventually hf.eventually_pos).mono fun n hn ↦ by
      simpa only [Nat.floor_natCast] using hn, fun c hc ↦
      ((hf.tendsto_div hc).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.floor_natCast]⟩

/-- Any sequence eventually agreeing with a Borel measurable regularly varying function on
$\mathbb{R}$ is regularly varying of the same index (via Karamata's Uniform Convergence Theorem). -/
theorem isRegularlyVaryingSeq_of_isRegularlyVarying {u : ℕ → ℝ} {R : ℝ → ℝ} {ρ : ℝ}
    (hmeas : Measurable R) (hR : IsRegularlyVarying R ρ)
    (heq : ∀ᶠ n : ℕ in atTop, u n = R n) : IsRegularlyVaryingSeq u ρ := by
  refine IsRegularlyVaryingSeq.congr ?_ (EventuallyEq.symm heq)
  refine ⟨tendsto_natCast_atTop_atTop.eventually hR.eventually_pos, fun c hc ↦ ?_⟩
  have h_unif := hR.tendstoUniformlyOn_div hmeas (half_pos hc) (b := 2 * c)
  rw [Metric.tendstoUniformlyOn_iff] at h_unif
  have h_cn := tendsto_floor_const_mul_div_natCast hc
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_gt_atTop 0).and <|
    (h_cn.eventually (Icc_mem_nhds (a := c / 2) (b := 2 * c) (half_lt_self hc) (by linarith))).and
      ((tendsto_natCast_atTop_atTop.eventually (h_unif (ε / 2) (half_pos hε))).and
        ((h_cn.rpow_const (p := ρ) (Or.inl hc.ne')).eventually
          (Metric.ball_mem_nhds _ (half_pos hε))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_pos, hc_mem, h_uct, h_lim⟩ := hN n hn
  have h_u := h_uct ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) hc_mem
  rw [div_mul_cancel₀ _ (by exact_mod_cast hn_pos.ne'), dist_comm] at h_u
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h_u h_lim).trans_eq (add_halves ε))

/-- Every regularly varying sequence admits a Borel measurable regularly varying extension to
$\mathbb{R}$ agreeing with it at every natural number. -/
theorem IsRegularlyVaryingSeq.exists_measurable_isRegularlyVarying {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) :
    ∃ R : ℝ → ℝ, Measurable R ∧ IsRegularlyVarying R ρ ∧ ∀ n : ℕ, u n = R n :=
  ⟨fun x ↦ u ⌊x⌋₊, (measurable_of_countable u).comp Nat.measurable_floor,
    isRegularlyVaryingSeq_iff_isRegularlyVarying_floor.mp hu, fun n ↦ by simp [Nat.floor_natCast]⟩

/-- A regularly varying sequence of positive index $\rho > 0$ diverges to $+\infty$. -/
theorem IsRegularlyVaryingSeq.tendsto_atTop_of_pos {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : 0 < ρ) : Tendsto u atTop atTop := by
  obtain ⟨R, hR_meas, hR_rv, huR⟩ := hu.exists_measurable_isRegularlyVarying
  have hL := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hR_rv
  refine ((hL.tendsto_rpow_mul_atTop ((measurable_id.pow_const (-ρ)).mul hR_meas) hρ).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul, huR n]

/-- A regularly varying sequence of negative index $\rho < 0$ converges to $0$. -/
theorem IsRegularlyVaryingSeq.tendsto_zero_of_neg {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : ρ < 0) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨R, hR_meas, hR_rv, huR⟩ := hu.exists_measurable_isRegularlyVarying
  have hL := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hR_rv
  refine ((hL.tendsto_rpow_neg_mul_nhds_zero ((measurable_id.pow_const (-ρ)).mul hR_meas)
    (neg_pos.mpr hρ)).comp tendsto_natCast_atTop_atTop).congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  rw [neg_neg, ← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul, huR n]

/-! ### 3. Bojanic--Seneta (1973) Theorem 4 -/

private lemma tendsto_nat_mul_one_sub_one_sub_inv_rpow (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ α)) atTop (𝓝 α) := by
  have h_slope := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α) (Or.inl one_ne_zero))
    |>.tendsto_slope_zero
  rw [Real.one_rpow, Real.one_rpow, mul_one] at h_slope
  have h_neg : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg,
      (eventually_gt_atTop 0).mono fun n hn ↦
        neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hn.ne'))⟩
  refine (h_slope.comp h_neg).congr' ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, inv_neg, inv_inv, neg_mul, ← mul_neg, neg_sub, ← sub_eq_add_neg, one_div]

/-- Forward difference ratio limit from backward difference ratio limit: if $v_n > 0$ eventually
and $n (1 - v_{n-1} / v_n) \to \rho$, then $n (v_{n+1} / v_n - 1) \to \rho$. -/
theorem tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div {v : ℕ → ℝ} {ρ : ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (v (n + 1) / v n - 1)) atTop (𝓝 ρ) := by
  have h_shift := hv_lim.comp (tendsto_add_atTop_nat 1)
  have h_one_sub : Tendsto (fun n : ℕ ↦ 1 - v n / v (n + 1)) atTop (𝓝 0) :=
    (h_shift.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr'
      ((eventually_gt_atTop 0).mono fun n _ ↦
        mul_div_cancel_left₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0))
  have h_inv_ratio : Tendsto (fun n : ℕ ↦ v n / v (n + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ 1 - (1 - v n / v (n + 1))) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub h_one_sub
    rw [sub_zero] at h; exact h.congr fun n ↦ by ring
  have h_ratio : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1) := by
    have h := h_inv_ratio.inv₀ one_ne_zero; rw [inv_one] at h; exact h.congr fun n ↦ inv_div _ _
  have h_n_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hinv := h1.inv₀ one_ne_zero; rw [inv_one] at hinv
    refine hinv.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    push_cast; field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  have h_prod := (h_n_div.mul h_ratio).mul h_shift; rw [one_mul, one_mul] at h_prod
  refine h_prod.congr' (eventually_gt_atTop 0 |>.and
    (hv_pos.and ((tendsto_add_atTop_nat 1).eventually hv_pos)) |>.mono fun n ⟨_, hvn, hvn1⟩ ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel]
  field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), hvn.ne', hvn1.ne']

private lemma sum_Ico_inv_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ k ∈ Finset.Ico a b, (k : ℝ)⁻¹ ∧
      ∑ k ∈ Finset.Ico a b, (k : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have h_step : ∀ k ∈ Finset.Ico a b, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ∧
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (ha.trans (Finset.mem_Ico.mp hk).1)
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hk_pos.ne']
    have h1 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hk_pos.ne']; ring
    have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
      push_cast; field_simp [hk_pos.ne']; ring
    exact ⟨h1 ▸ Real.one_sub_inv_le_log_of_pos hpos, h2 ▸ Real.log_le_sub_one_of_pos hpos⟩
  have h_lo := Finset.sum_le_sum fun k hk ↦ (h_step k hk).2
  have h_hi := Finset.sum_le_sum fun k hk ↦ (h_step k hk).1
  have h_tele_log : ∑ k ∈ Finset.Ico a b, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
      Real.log ((b : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hab, Real.log_div hb_pos.ne' ha_pos.ne']
  have h_tele_inv : ∑ k ∈ Finset.Ico a b, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
      (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
    simpa only [neg_sub_neg, sub_neg_eq_add, neg_add_eq_sub] using
      Finset.sum_Ico_sub (fun k : ℕ ↦ -((k : ℝ)⁻¹)) hab
  rw [Finset.sum_sub_distrib] at h_tele_inv; rw [h_tele_log] at h_lo h_hi
  have hb0 : 0 ≤ (b : ℝ)⁻¹ := by positivity
  exact ⟨h_lo, by linarith⟩

private lemma tendsto_div_of_tendsto_mul_log_div {v : ℕ → ℝ} {ρ L : ℝ} (hL : 0 < L)
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (h_log_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (v (n + 1) / v n)) atTop (𝓝 ρ))
    {a b : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hdiv : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (a n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ v (b n) / v (a n)) atTop (𝓝 (L ^ ρ)) := by
  have h_log : Tendsto (fun n ↦ Real.log ((b n : ℝ) / (a n : ℝ))) atTop (𝓝 (Real.log L)) :=
    ((Real.continuousAt_log hL.ne').tendsto.comp hdiv).congr fun _ ↦ rfl
  have h_inv_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (a n) (b n), (k : ℝ)⁻¹)
      atTop (𝓝 (Real.log L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_log (by
      simpa only [add_zero] using h_log.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ha_top))) ?_ ?_
    · filter_upwards [ha_top.eventually (eventually_ge_atTop 1), hab] with n ha1 hle
      exact (sum_Ico_inv_bounds ha1 hle).1
    · filter_upwards [ha_top.eventually (eventually_ge_atTop 1), hab] with n ha1 hle
      exact (sum_Ico_inv_bounds ha1 hle).2
  have h_diff_zero : Tendsto (fun n : ℕ ↦ Real.log (v (b n) / v (a n)) -
      ρ * ∑ k ∈ Finset.Ico (a n) (b n), (k : ℝ)⁻¹) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := |Real.log L| + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hv_pos
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (h_log_lim.eventually (Metric.ball_mem_nhds ρ (div_pos hε (mul_pos two_pos hM_pos))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (ha_top.eventually (eventually_ge_atTop (max (max N₀ N₁) 1))).and <|
        hab.and (h_inv_lim.eventually (Metric.ball_mem_nhds (Real.log L) zero_lt_one))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨han_ge, hle, h_inv_close⟩ := hN n hn; rw [Real.dist_eq] at h_inv_close
    have h_pos_f : ∀ k ∈ Finset.Ico (a n) (b n + 1), 0 < v k := fun k hk ↦ hN₀ k
      ((le_max_left _ _).trans ((le_max_left _ _).trans (han_ge.trans (Finset.mem_Ico.mp hk).1)))
    have h_tele : Real.log (v (b n) / v (a n)) =
        ∑ k ∈ Finset.Ico (a n) (b n), Real.log (v (k + 1) / v k) := by
      rw [Real.log_div (h_pos_f (b n) (Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self _⟩)).ne'
        (h_pos_f (a n) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hle⟩)).ne',
        ← Finset.sum_Ico_sub (fun k ↦ Real.log (v k)) hle]
      refine (Finset.sum_congr rfl fun k hk ↦ Real.log_div
        (h_pos_f (k + 1) (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1.trans k.le_succ,
          Nat.succ_lt_succ (Finset.mem_Ico.mp hk).2⟩)).ne'
        (h_pos_f k (Finset.mem_Ico.mp hk |> fun h ↦
          Finset.mem_Ico.mpr ⟨h.1, Nat.lt_succ_of_lt h.2⟩)).ne').symm
    let S : ℝ := ∑ k ∈ Finset.Ico (a n) (b n), (k : ℝ)⁻¹
    have hS_le : S ≤ M := by linarith [(abs_lt.mp h_inv_close).2, le_abs_self (Real.log L)]
    rw [Real.dist_eq, sub_zero, h_tele,
      show ρ * S = ∑ k ∈ Finset.Ico (a n) (b n), ρ * (k : ℝ)⁻¹ by rw [← Finset.mul_sum],
      ← Finset.sum_sub_distrib]
    have h_sum_le : |∑ k ∈ Finset.Ico (a n) (b n), (Real.log (v (k + 1) / v k) - ρ * (k : ℝ)⁻¹)| ≤
        (ε / (2 * M)) * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.mul_sum _ _ _).symm.le)
      have hk_ge : N₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans
        (han_ge.trans (Finset.mem_Ico.mp hk).1))
      have hk_pos : (0 : ℝ) < k := by
        exact_mod_cast (le_max_right _ _).trans (han_ge.trans (Finset.mem_Ico.mp hk).1)
      have hd := hN₁ k hk_ge
      rw [Real.dist_eq, show (k : ℝ) * Real.log (v (k + 1) / v k) - ρ =
        (k : ℝ) * (Real.log (v (k + 1) / v k) - ρ * (k : ℝ)⁻¹) by field_simp [hk_pos.ne'],
        abs_mul, abs_of_pos hk_pos] at hd
      simpa only [div_eq_mul_inv] using ((lt_div_iff₀' hk_pos).mpr hd).le
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
    calc _ ≤ (ε / (2 * M)) * S := h_sum_le
      _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  have h_log_v : Tendsto (fun n : ℕ ↦ Real.log (v (b n) / v (a n))) atTop (𝓝 (ρ * Real.log L)) := by
    have h := h_diff_zero.add (h_inv_lim.const_mul ρ); rw [zero_add] at h
    exact h.congr fun n ↦ by ring
  have hexp := (Real.continuous_exp.tendsto (ρ * Real.log L)).comp h_log_v
  rw [mul_comm ρ, ← Real.rpow_def_of_pos hL] at hexp
  exact hexp.congr' ((ha_top.eventually hv_pos).and
    ((tendsto_atTop_mono' atTop hab ha_top).eventually hv_pos) |>.mono fun _ ⟨han, hbn⟩ ↦
      Real.exp_log (div_pos hbn han))

/-- Sufficiency in Bojanic--Seneta Theorem 4: if $v_n > 0$ eventually and
$n (1 - v_{n-1} / v_n) \to \rho$, then $v$ is regularly varying of index $\rho$. -/
theorem isRegularlyVaryingSeq_of_tendsto_mul_one_sub_div {v : ℕ → ℝ} {ρ : ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 ρ)) :
    IsRegularlyVaryingSeq v ρ := by
  have h_succ := tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div hv_pos hv_lim
  have h_ratio : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ v (n + 1) / v n - 1) atTop (𝓝 0) :=
      (h_succ.div_atTop tendsto_natCast_atTop_atTop).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne'))
    simpa only [sub_add_cancel, zero_add] using h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h_log_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (v (n + 1) / v n)) atTop (𝓝 ρ) := by
    have h_lo : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (v (n + 1) / v n - 1)) / (v (n + 1) / v n))
        atTop (𝓝 ρ) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (v (n + 1) / v n - 1)) / (v (n + 1) / v n))
          atTop (𝓝 (ρ / 1)) := h_succ.div h_ratio one_ne_zero
      rwa [div_one] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_succ ?_ ?_
    · filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
      have hy : 0 < v (n + 1) / v n := div_pos hvn1 hvn
      rw [mul_div_assoc, show (v (n + 1) / v n - 1) / (v (n + 1) / v n) =
        1 - (v (n + 1) / v n)⁻¹ by field_simp [hy.ne']]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) (Nat.cast_nonneg n)
    · filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hvn1 hvn)) (Nat.cast_nonneg n)
  refine ⟨hv_pos, fun c hc ↦ ?_⟩
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · have h_inv := (tendsto_div_of_tendsto_mul_log_div (inv_pos.mpr hc) hv_pos h_log_lim
      (tendsto_floor_const_mul_natCast hc)
      (Eventually.of_forall fun n ↦ Nat.floor_le_of_le (by nlinarith))
      (((tendsto_floor_const_mul_div_natCast hc).inv₀ hc.ne').congr fun _ ↦ inv_div _ _)).inv₀
      (Real.rpow_pos_of_pos (inv_pos.mpr hc) ρ).ne'
    rw [Real.inv_rpow hc.le, inv_inv] at h_inv
    exact h_inv.congr fun n ↦ inv_div (v n) (v ⌊c * (n : ℝ)⌋₊)
  · exact tendsto_const_nhds.congr' (hv_pos.mono fun n hn ↦ by simp [hn.ne'])
  · exact tendsto_div_of_tendsto_mul_log_div hc hv_pos h_log_lim tendsto_id
      (Eventually.of_forall fun n ↦ Nat.le_floor (by nlinarith))
      (tendsto_floor_const_mul_div_natCast hc)

private lemma intervalIntegrable_div_of_bddAbove {ε : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmeas : Measurable ε) (hbdd : BddAbove ((fun t ↦ |ε t|) '' Ici x₀))
    {a b : ℝ} (ha : x₀ ≤ a) (hb : x₀ ≤ b) : IntervalIntegrable (fun t ↦ ε t / t) volume a b := by
  obtain ⟨M, hM⟩ := hbdd
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ uIoc_subset_uIcc)
  refine (integrableOn_const (C := max M 0 / x₀) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_x₀ : x₀ ≤ t := (le_min ha hb).trans ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans_le ht_x₀)]
  exact div_le_div₀ (le_max_right M 0)
    ((hM (mem_image_of_mem _ ht_x₀)).trans (le_max_left M 0)) hx₀ ht_x₀

private lemma tendsto_mul_one_sub_exp_neg_zero {I : ℕ → ℝ}
    (hI_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * I n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-I n))) atTop (𝓝 0) := by
  have hI_zero : Tendsto I atTop (𝓝 0) := by
    simpa only [zero_div] using (hI_mul.div_atTop tendsto_natCast_atTop_atTop).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne'))
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * |I n|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_zero_iff_norm_tendsto_zero.mp hI_mul).congr fun n ↦ by simp [Real.norm_eq_abs])
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h2 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hI_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with n hIn
  rw [Real.dist_eq, sub_zero] at hIn
  have hbd := Real.abs_exp_sub_one_le (x := -I n) (by simpa [abs_neg] using hIn.le)
  rw [abs_neg, abs_sub_comm] at hbd
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Bojanic--Seneta (1973) Theorem 4: an eventually positive sequence $u$ is regularly varying of
index $\rho$ if and only if it is asymptotically equivalent to a positive sequence $v$ satisfying
$n (1 - v_{n-1} / v_n) \to \rho$. -/
theorem isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div {u : ℕ → ℝ} {ρ : ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) :
    IsRegularlyVaryingSeq u ρ ↔
      ∃ v : ℕ → ℝ, (∀ᶠ n in atTop, 0 < v n) ∧ u ~[atTop] v ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 ρ) := by
  constructor
  · intro hu
    obtain ⟨R, hR_meas, hR_rv, huR⟩ := hu.exists_measurable_isRegularlyVarying
    have hL := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hR_rv
    obtain ⟨c, ε, x₀, c₀, hx₀, hc₀, hc_lim, hε_meas, hε_bdd, hε_lim, hrep⟩ :=
      hL.hasKaramataRepresentation ((measurable_id.pow_const (-ρ)).mul hR_meas)
    let v : ℕ → ℝ := fun n ↦ c₀ * (n : ℝ) ^ ρ * Real.exp (∫ t in x₀..(n : ℝ), ε t / t)
    refine ⟨v, (eventually_gt_atTop 0).mono fun n hn ↦ mul_pos (mul_pos hc₀
      (Real.rpow_pos_of_pos (by exact_mod_cast hn) ρ)) (Real.exp_pos _), ?_, ?_⟩
    · refine isEquivalent_of_tendsto_one ?_
      have hc_div : Tendsto (fun n : ℕ ↦ c (n : ℝ) / c₀) atTop (𝓝 1) := by
        have h : Tendsto (fun n : ℕ ↦ c (n : ℝ) / c₀) atTop (𝓝 (c₀ / c₀)) :=
          (hc_lim.comp tendsto_natCast_atTop_atTop).div_const c₀
        rwa [div_self hc₀.ne'] at h
      refine hc_div.congr' ((eventually_ge_atTop (⌈x₀⌉₊ + 1)).mono fun n hn ↦ ?_)
      have hn_x₀ : x₀ ≤ n := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ n))
      have hn_pos : (0 : ℝ) < n := hx₀.trans_le hn_x₀
      have hLn : (n : ℝ) ^ (-ρ) * R (n : ℝ) = c n * Real.exp (∫ t in x₀..(n : ℝ), ε t / t) :=
        hrep n hn_x₀
      have hu_eq : u n = (n : ℝ) ^ ρ * ((n : ℝ) ^ (-ρ) * R (n : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul, huR n]
      change c (n : ℝ) / c₀ = u n / v n; dsimp only [v]; rw [hu_eq, hLn]
      field_simp [hc₀.ne', (Real.rpow_pos_of_pos hn_pos ρ).ne', (Real.exp_pos _).ne']
    · let I : ℕ → ℝ := fun n ↦ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), ε t / t
      have hI_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * I n) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨T, hT⟩ := eventually_atTop.mp
          (hε_lim.eventually (Metric.ball_mem_nhds 0 (div_pos hδ (by norm_num : (0 : ℝ) < 4))))
        refine ⟨max (⌈T⌉₊ + 2) 2, fun n hn ↦ ?_⟩
        have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
        have hn1_T : T ≤ ((n - 1 : ℕ) : ℝ) :=
          (Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ n - 1))
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
          linarith
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) (C := (δ / 4) / ((n : ℝ) / 2))
          (f := fun t ↦ ε t / t) fun t ht ↦ by
            rw [uIoc_of_le (by exact_mod_cast Nat.sub_le n 1)] at ht
            have ht_pos : 0 < t := (by positivity : (0 : ℝ) < (n : ℝ) / 2).trans_le
              (hn1_ge.trans ht.1.le)
            have hεt : |ε t| < δ / 4 := by simpa [Real.dist_eq] using hT t (hn1_T.trans ht.1.le)
            rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
            exact div_le_div₀ (by positivity) hεt.le (by positivity) (hn1_ge.trans ht.1.le)
        have h_len : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
        rw [Real.norm_eq_abs, h_len, abs_one, mul_one] at hle
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hn_pos]
        have : (n : ℝ) * ((δ / 4) / ((n : ℝ) / 2)) = δ / 2 := by field_simp [hn_pos.ne']; ring
        nlinarith [mul_le_mul_of_nonneg_left hle hn_pos.le]
      have hI_zero : Tendsto I atTop (𝓝 0) := by
        simpa only [zero_div] using (hI_mul.div_atTop tendsto_natCast_atTop_atTop).congr'
          ((eventually_gt_atTop 0).mono fun n hn ↦
            mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne'))
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-I n)) atTop (𝓝 1) := by
        change Tendsto (Real.exp ∘ fun n : ℕ ↦ -I n) atTop (𝓝 1)
        rw [← Real.exp_zero]
        exact (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hI_zero.neg)
      have h_comb := ((tendsto_nat_mul_one_sub_one_sub_inv_rpow ρ).mul hexp_lim).add
        (tendsto_mul_one_sub_exp_neg_zero hI_mul)
      rw [mul_one, add_zero] at h_comb
      refine h_comb.congr' ((eventually_ge_atTop (⌈x₀⌉₊ + 2)).mono fun n hn ↦ ?_)
      have hn1_x₀ : x₀ ≤ ((n - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ n - 1))
      have hn_x₀ : x₀ ≤ (n : ℝ) := hn1_x₀.trans (by exact_mod_cast Nat.sub_le n 1)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd le_rfl hn1_x₀)
        (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd hn1_x₀ hn_x₀)
      have h_ratio_v : v (n - 1) / v n = (1 - 1 / (n : ℝ)) ^ ρ * Real.exp (-I n) := by
        dsimp only [v, I]
        have h_base : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
          rw [Nat.add_sub_cancel]; push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
        rw [← h_base, Real.div_rpow (hx₀.trans_le hn1_x₀).le (hx₀.trans_le hn_x₀).le,
          ← hadj, Real.exp_add, Real.exp_neg]
        field_simp [hc₀.ne', (Real.rpow_pos_of_pos (hx₀.trans_le hn_x₀) ρ).ne',
          (Real.exp_pos _).ne']
      dsimp only; rw [h_ratio_v]; ring
  · rintro ⟨v, hv_pos, huv, hv_lim⟩
    exact (isRegularlyVaryingSeq_of_tendsto_mul_one_sub_div hv_pos hv_lim).of_isEquivalent
      (huv.congr_left (hu_pos.mono fun _ _ ↦ rfl))

/-! ### 4. Bojanic--Seneta (1973) Theorem 6: Karamata Discrete Summation -/

private lemma sum_Icc_pred_add (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, u k = ∑ k ∈ Finset.Icc 1 (n - 1), u k + u n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) u

private lemma Ico_one_eq_Icc_pred {n : ℕ} (hn : 1 ≤ n) :
    Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using Finset.Ico_add_one_right_eq_Icc 1 m

/-- Karamata's discrete summation asymptotic ($\rho > -1$):
$\sum_{k=1}^n u_k \sim \frac{n u_n}{\rho + 1}$ as $n \to \infty$. -/
theorem IsRegularlyVaryingSeq.isEquivalent_sum_Icc {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, u k) ~[atTop] (fun n : ℕ ↦ (n : ℝ) * u n / (ρ + 1)) := by
  obtain ⟨R, hR_meas, hR_rv, huR⟩ := hu.exists_measurable_isRegularlyVarying
  let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * R x
  have h_sum := (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
    hR_rv).isEquivalent_sum_Icc_rpow_mul ((measurable_id.pow_const (-ρ)).mul hR_meas) hρ
  have h_lhs : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ ρ * L k) =
      fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, u k := by
    ext n; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, one_mul, huR k]
  rw [h_lhs] at h_sum
  refine h_sum.trans_eventuallyEq ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [L]
  rw [← mul_assoc, ← Real.rpow_add hn_pos, show ρ + 1 + -ρ = 1 by ring, Real.rpow_one, huR n]

/-- Partial sums over `Finset.Icc 1 n` of a regularly varying sequence of index $\rho > -1$ are
regularly varying of index $\rho + 1$. -/
theorem IsRegularlyVaryingSeq.isRegularlyVaryingSeq_sum_Icc {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    IsRegularlyVaryingSeq (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, u k) (ρ + 1) := by
  have h := ((isRegularlyVaryingSeq_rpow 1).mul hu).div
    (isRegularlyVaryingSeq_const (c := ρ + 1) (by linarith))
  rw [add_comm 1 ρ, sub_zero] at h
  exact (h.congr (Eventually.of_forall fun n ↦ by simp only [Real.rpow_one])).of_isEquivalent
    (hu.isEquivalent_sum_Icc hρ)

/-- Shifted open-right partial sum asymptotic ($\rho > -1$):
$\sum_{k=1}^{n-1} u_k \sim \frac{n u_n}{\rho + 1}$ as $n \to \infty$. -/
theorem IsRegularlyVaryingSeq.isEquivalent_sum_Ico {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 n, u k) ~[atTop] (fun n : ℕ ↦ (n : ℝ) * u n / (ρ + 1)) := by
  have h_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 n, u k) =ᶠ[atTop]
      fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (n - 1), u k :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by dsimp only; rw [Ico_one_eq_Icc_pred hn]
  exact h_eq.trans_isEquivalent
    ((hu.isRegularlyVaryingSeq_sum_Icc hρ).isEquivalent_shift_pred.trans
      (hu.isEquivalent_sum_Icc hρ))

/-- Partial sums over `Finset.Ico 1 n` of a regularly varying sequence of index $\rho > -1$ are
regularly varying of index $\rho + 1$. -/
theorem IsRegularlyVaryingSeq.isRegularlyVaryingSeq_sum_Ico {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    IsRegularlyVaryingSeq (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 n, u k) (ρ + 1) :=
  (hu.isRegularlyVaryingSeq_sum_Icc hρ).of_isEquivalent
    ((hu.isEquivalent_sum_Ico hρ).trans (hu.isEquivalent_sum_Icc hρ).symm)

/-- Bojanic--Seneta (1973) Theorem 6: for an eventually positive sequence $u$ and $\rho > -1$,
$u$ is regularly varying of index $\rho$ if and only if
$(\sum_{k=1}^n u_k) / (n u_n) \to 1 / (\rho + 1)$. -/
theorem isRegularlyVaryingSeq_iff_tendsto_sum_div {u : ℕ → ℝ} {ρ : ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) (hρ : -1 < ρ) :
    IsRegularlyVaryingSeq u ρ ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, u k) / ((n : ℝ) * u n))
        atTop (𝓝 (1 / (ρ + 1))) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  constructor
  · intro hu
    have h_rhs_ne : ∀ᶠ n : ℕ in atTop, (n : ℝ) * u n / (ρ + 1) ≠ 0 :=
      (eventually_gt_atTop 0).and hu.1 |>.mono fun n ⟨hn, hun⟩ ↦
        div_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') hun.ne') hρ1.ne'
    have h1 := ((isEquivalent_iff_tendsto_one h_rhs_ne).mp
      (hu.isEquivalent_sum_Icc hρ)).div_const (ρ + 1)
    rw [one_div] at h1 ⊢
    refine h1.congr' ((eventually_gt_atTop 0).and hu.1 |>.mono fun n ⟨hn, hun⟩ ↦ ?_)
    dsimp only [Pi.div_apply]
    field_simp [hρ1.ne', (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), hun.ne']
  · intro hsum
    let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, u k
    have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
      filter_upwards [eventually_gt_atTop 0, hu_pos,
        hsum.eventually (Ioi_mem_nhds (one_div_pos.mpr hρ1))] with n hn hun hdiv
      exact (div_pos_iff_of_pos_right (mul_pos (by exact_mod_cast hn) hun)).mp hdiv
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * u n) / S n) atTop (𝓝 (ρ + 1)) := by
      have h := hsum.inv₀ (one_div_ne_zero hρ1.ne'); rw [one_div, inv_inv] at h
      exact h.congr fun n ↦ inv_div (S n) ((n : ℝ) * u n)
    have hS_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - S (n - 1) / S n)) atTop (𝓝 (ρ + 1)) := by
      refine h_inv.congr' ((eventually_ge_atTop 1).and hS_pos |>.mono fun n ⟨hn1, hSn⟩ ↦ ?_)
      have h_sub : S n - S (n - 1) = u n := by linarith [sum_Icc_pred_add u hn1]
      dsimp only; rw [one_sub_div hSn.ne', h_sub, mul_div_assoc']
    have hS_rv := isRegularlyVaryingSeq_of_tendsto_mul_one_sub_div hS_pos hS_diff
    have h_u_equiv : u ~[atTop] (fun n : ℕ ↦ (ρ + 1) * S n / (n : ℝ)) := by
      refine isEquivalent_of_tendsto_one ?_
      have h := h_inv.div_const (ρ + 1); rw [div_self hρ1.ne'] at h
      refine h.congr' ((eventually_gt_atTop 0).and hS_pos |>.mono fun n ⟨hn, hSn⟩ ↦ ?_)
      change ((n : ℝ) * u n) / S n / (ρ + 1) = u n / ((ρ + 1) * S n / (n : ℝ))
      field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), hSn.ne', hρ1.ne']
    have h := ((isRegularlyVaryingSeq_const hρ1).mul hS_rv).div (isRegularlyVaryingSeq_rpow 1)
    rw [zero_add, add_sub_cancel_right] at h
    exact (h.congr (Eventually.of_forall fun n ↦ by simp only [Real.rpow_one])).of_isEquivalent
      h_u_equiv

/-- Backward difference ratio limit for `Finset.Icc 1 n` partial sums:
$n (1 - (\sum_{k=1}^{n-1} u_k) / (\sum_{k=1}^n u_k)) \to \rho + 1$. -/
theorem IsRegularlyVaryingSeq.tendsto_mul_one_sub_div_sum_Icc {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (1 - (∑ k ∈ Finset.Icc 1 (n - 1), u k) / (∑ k ∈ Finset.Icc 1 n, u k)))
        atTop (𝓝 (ρ + 1)) := by
  have h_inv := ((isRegularlyVaryingSeq_iff_tendsto_sum_div hu.1 hρ).mp hu).inv₀
    (one_div_ne_zero (by linarith : ρ + 1 ≠ 0))
  rw [one_div, inv_inv] at h_inv
  refine h_inv.congr' ((eventually_ge_atTop 1).and
    (hu.isRegularlyVaryingSeq_sum_Icc hρ).eventually_pos |>.mono fun n ⟨hn1, hSn⟩ ↦ ?_)
  have h_sub : (∑ k ∈ Finset.Icc 1 n, u k) - (∑ k ∈ Finset.Icc 1 (n - 1), u k) = u n := by
    linarith [sum_Icc_pred_add u hn1]
  dsimp only; rw [inv_div, one_sub_div hSn.ne', h_sub, mul_div_assoc']

/-- Forward difference ratio limit for `Finset.Icc 1 n` partial sums:
$n ((\sum_{k=1}^{n+1} u_k) / (\sum_{k=1}^n u_k) - 1) \to \rho + 1$. -/
theorem IsRegularlyVaryingSeq.tendsto_mul_succ_div_sub_one_sum_Icc {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ((∑ k ∈ Finset.Icc 1 (n + 1), u k) / (∑ k ∈ Finset.Icc 1 n, u k) - 1))
        atTop (𝓝 (ρ + 1)) :=
  tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div
    (v := fun n ↦ ∑ k ∈ Finset.Icc 1 n, u k)
    (hu.isRegularlyVaryingSeq_sum_Icc hρ).eventually_pos (hu.tendsto_mul_one_sub_div_sum_Icc hρ)

/-- Backward difference ratio limit for `Finset.Ico 1 n` partial sums:
$n (1 - (\sum_{k=1}^{n-2} u_k) / (\sum_{k=1}^{n-1} u_k)) \to \rho + 1$. -/
theorem IsRegularlyVaryingSeq.tendsto_mul_one_sub_div_sum_Ico {u : ℕ → ℝ} {ρ : ℝ}
    (hu : IsRegularlyVaryingSeq u ρ) (hρ : -1 < ρ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (1 - (∑ k ∈ Finset.Ico 1 (n - 1), u k) / (∑ k ∈ Finset.Ico 1 n, u k)))
        atTop (𝓝 (ρ + 1)) := by
  have h_sub_top : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by omega⟩
  have h_n_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hinv := h1.inv₀ one_ne_zero; rw [inv_one] at hinv
    refine hinv.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    rw [show n = (m + 1) + 1 by omega]; dsimp only; rw [Nat.add_sub_cancel]; push_cast
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 1 + 1 ≠ 0)]; ring
  have h_prod := h_n_div.mul ((hu.tendsto_mul_one_sub_div_sum_Icc hρ).comp h_sub_top)
  rw [one_mul] at h_prod
  refine h_prod.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Ico_one_eq_Icc_pred (by omega), Ico_one_eq_Icc_pred (by omega), ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast (by omega : n - 1 ≠ 0) : ((n - 1 : ℕ) : ℝ) ≠ 0)]

/-! ### 5. Galambos--Seneta (1973) Condition (B) -/

private lemma strictMono_tail_of_lt_succ {f : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k ≥ N, f k < f (k + 1)) : ∀ m n, N ≤ m → m < n → f m < f n := by
  intro m n hm hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => exact hstep m hm
  | succ d ih => exact (ih (by omega)).trans (hstep (m + d + 1) (by omega))

private lemma one_sub_inv_succ_rpow_eq (k : ℕ) (hk : 1 ≤ k) (α : ℝ) :
    (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ α = (((k + 1 : ℕ) : ℝ) ^ (-α)) / ((k : ℝ) ^ (-α)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [show 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) by
      push_cast; field_simp [hk1_pos.ne']; ring,
    Real.div_rpow hk_pos.le hk1_pos.le, Real.rpow_neg hk_pos.le, Real.rpow_neg hk1_pos.le]
  field_simp [(Real.rpow_pos_of_pos hk_pos α).ne', (Real.rpow_pos_of_pos hk1_pos α).ne']

/-- If $v_n > 0$ eventually and $n (1 - v_{n-1} / v_n) \to \rho$, then for every $\sigma < \rho$,
$n \mapsto n^{-\sigma} v_n$ is eventually strictly increasing. -/
theorem eventually_strictMono_rpow_neg_mul_of_tendsto_mul_one_sub_div {v : ℕ → ℝ} {ρ σ : ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 ρ))
    (hσ : σ < ρ) :
    ∃ N : ℕ, ∀ m n, N ≤ m → m < n → (m : ℝ) ^ (-σ) * v m < (n : ℝ) ^ (-σ) * v n := by
  have h_cmp := (((hv_lim.comp (tendsto_add_atTop_nat 1)).sub
    ((tendsto_nat_mul_one_sub_one_sub_inv_rpow σ).comp (tendsto_add_atTop_nat 1))).eventually
      (Ioi_mem_nhds (sub_pos.mpr hσ))).mono fun k hk ↦ by
        dsimp only [Function.comp_apply] at hk; rw [Nat.add_sub_cancel] at hk; exact sub_pos.mp hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 1).and <| ((tendsto_add_atTop_nat 1).eventually hv_pos).and h_cmp
  refine ⟨N, strictMono_tail_of_lt_succ fun k hk ↦ ?_⟩
  obtain ⟨hk1, hvk1, hlt⟩ := hN k hk
  have h_cancel := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mp hlt
  have h_sub : v k / v (k + 1) < ((k + 1 : ℕ) : ℝ) ^ (-σ) / (k : ℝ) ^ (-σ) := by
    rw [← one_sub_inv_succ_rpow_eq k hk1 σ]; linarith
  rw [div_lt_div_iff₀ hvk1 (Real.rpow_pos_of_pos (by exact_mod_cast hk1) (-σ))] at h_sub; linarith

/-- If $v_n > 0$ eventually and $n (1 - v_{n-1} / v_n) \to \rho$, then for every $\tau > \rho$,
$n \mapsto n^{-\tau} v_n$ is eventually strictly decreasing. -/
theorem eventually_strictAnti_rpow_neg_mul_of_tendsto_mul_one_sub_div {v : ℕ → ℝ} {ρ τ : ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 ρ))
    (hτ : ρ < τ) :
    ∃ N : ℕ, ∀ m n, N ≤ m → m < n → (n : ℝ) ^ (-τ) * v n < (m : ℝ) ^ (-τ) * v m := by
  have h_cmp := ((((tendsto_nat_mul_one_sub_one_sub_inv_rpow τ).comp (tendsto_add_atTop_nat 1)).sub
    (hv_lim.comp (tendsto_add_atTop_nat 1))).eventually (Ioi_mem_nhds (sub_pos.mpr hτ))).mono
      fun k hk ↦ by
        dsimp only [Function.comp_apply] at hk; rw [Nat.add_sub_cancel] at hk; exact sub_pos.mp hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 1).and <| ((tendsto_add_atTop_nat 1).eventually hv_pos).and h_cmp
  have h_strict := strictMono_tail_of_lt_succ (f := fun n ↦ -((n : ℝ) ^ (-τ) * v n)) fun k hk ↦ by
    obtain ⟨hk1, hvk1, hlt⟩ := hN k hk
    have h_cancel := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mp hlt
    have h_sub : ((k + 1 : ℕ) : ℝ) ^ (-τ) / (k : ℝ) ^ (-τ) < v k / v (k + 1) := by
      rw [← one_sub_inv_succ_rpow_eq k hk1 τ]; linarith
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hk1) (-τ)) hvk1] at h_sub
    linarith
  exact ⟨N, fun m n hm hmn ↦ neg_lt_neg_iff.mp (h_strict m n hm hmn)⟩

private lemma rpow_div_le_of_rpow_neg_mul_le {a b u w α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (h : a ^ (-α) * u ≤ b ^ (-α) * w) :
    (b / a) ^ α ≤ w / u := by
  calc (b / a) ^ α = (b ^ α * (a ^ (-α) * u)) / u := by
        rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le]
        field_simp [hu.ne', (Real.rpow_pos_of_pos ha α).ne']
    _ ≤ (b ^ α * (b ^ (-α) * w)) / u := by gcongr
    _ = w / u := by rw [← mul_assoc, ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma div_le_rpow_of_rpow_neg_mul_le {a b u w α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (h : a ^ (-α) * u ≤ b ^ (-α) * w) :
    u / w ≤ (a / b) ^ α := by
  calc u / w = (a ^ α * (a ^ (-α) * u)) / w := by
        rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (a ^ α * (b ^ (-α) * w)) / w := by gcongr
    _ = (a / b) ^ α := by
        rw [Real.div_rpow ha.le hb.le, Real.rpow_neg hb.le]
        field_simp [hw.ne', (Real.rpow_pos_of_pos hb α).ne']

/-- Galambos--Seneta sufficiency: if $u_n > 0$ eventually, $n^{-\sigma} u_n$ is eventually
nondecreasing for every $\sigma < \rho$, and $n^{-\tau} u_n$ is eventually nonincreasing for every
$\tau > \rho$, then $u$ is regularly varying of index $\rho$. -/
theorem isRegularlyVaryingSeq_of_eventually_monotone {u : ℕ → ℝ} {ρ : ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hmono : ∀ σ < ρ, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → (m : ℝ) ^ (-σ) * u m ≤ (n : ℝ) ^ (-σ) * u n)
    (hanti : ∀ τ > ρ, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → (n : ℝ) ^ (-τ) * u n ≤ (m : ℝ) ^ (-τ) * u m) :
    IsRegularlyVaryingSeq u ρ := by
  refine ⟨hu_pos, fun c hc ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_const_rpow hc.ne').continuousAt (x := ρ)) ε hε
  let σ : ℝ := ρ - δ / 2; let τ : ℝ := ρ + δ / 2
  obtain ⟨N₁, hN₁⟩ := hmono σ (by dsimp only [σ]; linarith)
  obtain ⟨N₂, hN₂⟩ := hanti τ (by dsimp only [τ]; linarith)
  have h_cn := tendsto_floor_const_mul_div_natCast hc
  have h_err_σ : dist (c ^ σ) (c ^ ρ) < ε := hδ (by
    rw [Real.dist_eq, show σ - ρ = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have h_err_τ : dist (c ^ τ) (c ^ ρ) < ε := hδ (by
    rw [Real.dist_eq, show τ - ρ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_ge_atTop (max (max N₁ N₂) 1)).and <|
    ((tendsto_floor_const_mul_natCast hc).eventually
      (eventually_ge_atTop (max (max N₁ N₂) 1))).and <| hu_pos.and <|
      ((h_cn.rpow_const (p := σ) (Or.inl hc.ne')).eventually
        (Metric.ball_mem_nhds _ (sub_pos.mpr h_err_σ))).and
        ((h_cn.rpow_const (p := τ) (Or.inl hc.ne')).eventually
          (Metric.ball_mem_nhds _ (sub_pos.mpr h_err_τ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, hfn_ge, hun, hdσ, hdτ⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn_ge
  have hfn_pos : (0 : ℝ) < ⌊c * (n : ℝ)⌋₊ := by exact_mod_cast (le_max_right _ _).trans hfn_ge
  have h_bound : ∀ a b : ℝ, a ≤ u ⌊c * (n : ℝ)⌋₊ / u n → u ⌊c * (n : ℝ)⌋₊ / u n ≤ b →
      dist a (c ^ ρ) < ε → dist b (c ^ ρ) < ε → dist (u ⌊c * (n : ℝ)⌋₊ / u n) (c ^ ρ) < ε := by
    intro a b ha hb hda hdb
    rw [Real.dist_eq, abs_sub_lt_iff] at hda hdb ⊢; exact ⟨by linarith, by linarith⟩
  rcases le_total n ⌊c * (n : ℝ)⌋₊ with h_le | h_le
  · exact h_bound _ _ (rpow_div_le_of_rpow_neg_mul_le hn_pos hfn_pos hun
        (hN₁ n _ ((le_max_left _ _).trans ((le_max_left _ _).trans hn_ge)) h_le))
      (div_le_rpow_of_rpow_neg_mul_le hfn_pos hn_pos hun
        (hN₂ n _ ((le_max_right _ _).trans ((le_max_left _ _).trans hn_ge)) h_le))
      ((dist_triangle _ (c ^ σ) (c ^ ρ)).trans_lt (by linarith))
      ((dist_triangle _ (c ^ τ) (c ^ ρ)).trans_lt (by linarith))
  · exact h_bound _ _ (rpow_div_le_of_rpow_neg_mul_le hn_pos hfn_pos hun
        (hN₂ _ n ((le_max_right _ _).trans ((le_max_left _ _).trans hfn_ge)) h_le))
      (div_le_rpow_of_rpow_neg_mul_le hfn_pos hn_pos hun
        (hN₁ _ n ((le_max_left _ _).trans ((le_max_left _ _).trans hfn_ge)) h_le))
      ((dist_triangle _ (c ^ τ) (c ^ ρ)).trans_lt (by linarith))
      ((dist_triangle _ (c ^ σ) (c ^ ρ)).trans_lt (by linarith))

/-- Galambos--Seneta (1973) Condition (B): an eventually positive sequence $u$ is regularly
varying of index $\rho$ if and only if there exists an asymptotically equivalent positive sequence
$v \sim u$ such that $n^{-\sigma} v_n$ is eventually nondecreasing for every $\sigma < \rho$ and
$n^{-\tau} v_n$ is eventually nonincreasing for every $\tau > \rho$. -/
theorem isRegularlyVaryingSeq_iff_exists_isEquivalent_eventually_monotone {u : ℕ → ℝ} {ρ : ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) :
    IsRegularlyVaryingSeq u ρ ↔
      ∃ v : ℕ → ℝ, (∀ᶠ n in atTop, 0 < v n) ∧ u ~[atTop] v ∧
        (∀ σ < ρ, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → (m : ℝ) ^ (-σ) * v m ≤ (n : ℝ) ^ (-σ) * v n) ∧
        (∀ τ > ρ, ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n → (n : ℝ) ^ (-τ) * v n ≤ (m : ℝ) ^ (-τ) * v m) := by
  constructor
  · intro hu
    obtain ⟨v, hv_pos, huv, hv_lim⟩ :=
      (isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div hu_pos).mp hu
    refine ⟨v, hv_pos, huv, fun σ hσ ↦ ?_, fun τ hτ ↦ ?_⟩
    · obtain ⟨N, hN⟩ :=
        eventually_strictMono_rpow_neg_mul_of_tendsto_mul_one_sub_div hv_pos hv_lim hσ
      exact ⟨N, fun m n hm hmn ↦ (lt_or_eq_of_le hmn).elim (fun h ↦ (hN m n hm h).le) (· ▸ le_rfl)⟩
    · obtain ⟨N, hN⟩ :=
        eventually_strictAnti_rpow_neg_mul_of_tendsto_mul_one_sub_div hv_pos hv_lim hτ
      exact ⟨N, fun m n hm hmn ↦ (lt_or_eq_of_le hmn).elim (fun h ↦ (hN m n hm h).le) (· ▸ le_rfl)⟩
  · rintro ⟨v, hv_pos, huv, hmono, hanti⟩
    exact (isRegularlyVaryingSeq_of_eventually_monotone hv_pos hmono hanti).of_isEquivalent huv

/-! ### 6. Witnesses and Sharpness Counterexamples -/

/-- Non-vacuity witness for `IsRegularlyVaryingSeq`. -/
theorem exists_isRegularlyVaryingSeq (ρ : ℝ) : ∃ u : ℕ → ℝ, IsRegularlyVaryingSeq u ρ :=
  ⟨fun n : ℕ ↦ (n : ℝ) ^ ρ, isRegularlyVaryingSeq_rpow ρ⟩

/-- The exponential sequence $n \mapsto \mathrm{e}^n$ is not regularly varying of any index
$\rho \in \mathbb{R}$. -/
theorem not_isRegularlyVaryingSeq_exp (ρ : ℝ) :
    ¬ IsRegularlyVaryingSeq (fun n : ℕ ↦ Real.exp n) ρ := fun h ↦ by
  have heq : (fun n : ℕ ↦ Real.exp (⌊(2 : ℝ) * (n : ℝ)⌋₊ : ℝ) / Real.exp n) =
      fun n : ℕ ↦ Real.exp n := by
    ext n
    have hfl : ⌊(2 : ℝ) * (n : ℝ)⌋₊ = 2 * n := by
      rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfl, ← Real.exp_sub]; congr 1; push_cast; ring
  exact not_tendsto_nhds_of_tendsto_atTop
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop) _ (heq ▸ h.tendsto_div_floor two_pos)

/-- Non-tautology witness for `IsRegularlyVaryingSeq`. -/
theorem exists_not_isRegularlyVaryingSeq (ρ : ℝ) : ∃ u : ℕ → ℝ, ¬ IsRegularlyVaryingSeq u ρ :=
  ⟨fun n : ℕ ↦ Real.exp n, not_isRegularlyVaryingSeq_exp ρ⟩

/-- Sharpness witness for Bojanic--Seneta Theorem 4 and Galambos--Seneta Condition (B): there
exists a strictly positive slowly varying sequence $u_n = 2 + (-1)^n / \sqrt{n + 1}$ with a
continuous regularly varying extension $R$ of index $0$ agreeing with $u$ on $\mathbb{N}$ such
that $n (u_{n+1} / u_n - 1) \not\to 0$ and $n \mapsto n^1 u_n$ is not eventually nondecreasing. -/
theorem exists_isRegularlyVaryingSeq_zero_not_tendsto_mul_succ_div_sub_one :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ IsRegularlyVaryingSeq u 0 ∧
      (∃ R : ℝ → ℝ, Continuous R ∧ IsRegularlyVarying R 0 ∧ ∀ n : ℕ, u n = R n) ∧
      (¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (u (n + 1) / u n - 1)) atTop (𝓝 0)) ∧
      (¬ ∃ N : ℕ, ∀ m n, N ≤ m → m ≤ n →
        (m : ℝ) ^ (1 : ℝ) * u m ≤ (n : ℝ) ^ (1 : ℝ) * u n) := by
  let u : ℕ → ℝ := fun n ↦ 2 + (-1 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)
  let R : ℝ → ℝ := fun x ↦ 2 + Real.cos (Real.pi * x) / Real.sqrt (max x 0 + 1)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    have hs : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hd : |(-1 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith)]
      exact (div_le_one (by linarith)).mpr hs
    dsimp only [u]; linarith [(abs_le.mp hd).1]
  have hR_cont : Continuous R :=
    continuous_const.add ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div
      ((continuous_id.max continuous_const |>.add continuous_const).sqrt)
      fun x ↦ (Real.sqrt_pos.mpr (by linarith [le_max_right x 0])).ne')
  have hR_lim : Tendsto R atTop (𝓝 2) := by
    have h_inv : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt (max x 0 + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_mono (fun x ↦ le_add_of_le_of_nonneg (le_max_left x 0) zero_le_one)
          tendsto_id))
    have h_zero : Tendsto (fun x : ℝ ↦ Real.cos (Real.pi * x) / Real.sqrt (max x 0 + 1))
        atTop (𝓝 0) := squeeze_zero_norm (fun x ↦ by
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by linarith [le_max_right x 0]))]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)) h_inv
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h_zero
  have hR_rv : IsRegularlyVarying R 0 :=
    isRegularlyVarying_zero_iff.mpr (IsSlowlyVarying.of_tendsto_nhds two_pos hR_lim)
  have hu_eq : ∀ n : ℕ, u n = R n := fun n ↦ by
    dsimp only [u, R]
    rw [max_eq_left (Nat.cast_nonneg n), mul_comm Real.pi (n : ℝ), Real.cos_nat_mul_pi]
  have h_sqrt_bound : ∀ k : ℕ, 6 ≤ k → 3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ) ≤ (2 * k : ℝ) := by
    intro k hk; have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) ^ 2 ≤ (2 * k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * k + 1 : ℕ) + 1 : ℝ)]
  have hu_even : ∀ k : ℕ, u (2 * k) = 2 + 1 / Real.sqrt (((2 * k : ℕ) : ℝ) + 1) := fun k ↦ by
    dsimp only [u]; rw [pow_mul, neg_one_sq, one_pow]
  have hu_odd : ∀ k : ℕ, u (2 * k + 1) = 2 - 1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ) := fun k ↦ by
    dsimp only [u]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; push_cast; ring
  refine ⟨u, hu_pos, isRegularlyVaryingSeq_of_isRegularlyVarying hR_cont.measurable hR_rv
      (Eventually.of_forall hu_eq), ⟨R, hR_cont, hR_rv, hu_eq⟩, ?_, ?_⟩
  · intro h_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)))
    let k : ℕ := max N 6; have h_lt := hN (2 * k) ((le_max_left N 6).trans (by omega))
    have hu2k_pos : 0 < u (2 * k) := hu_pos (2 * k)
    have hu2k_le : u (2 * k) ≤ 3 := by
      rw [hu_even]
      have hs1 : 1 ≤ Real.sqrt (((2 * k : ℕ) : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
      linarith [(div_le_one (by linarith)).mpr hs1]
    have hdiff : u (2 * k + 1) - u (2 * k) ≤ -(1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) := by
      rw [hu_odd, hu_even]; have h0 : 0 ≤ 1 / Real.sqrt (((2 * k : ℕ) : ℝ) + 1) := by positivity
      linarith
    have h_inv_le : (1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) / 3 ≤
        (1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) / u (2 * k) :=
      div_le_div_of_nonneg_left (by positivity) hu2k_pos hu2k_le
    have hratio : u (2 * k + 1) / u (2 * k) - 1 ≤
        -(1 / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ))) := by
      rw [div_sub_one hu2k_pos.ne']
      calc (u (2 * k + 1) - u (2 * k)) / u (2 * k)
          ≤ (-(1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ))) / u (2 * k) :=
            div_le_div_of_nonneg_right hdiff hu2k_pos.le
        _ = -((1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) / u (2 * k)) := neg_div _ _
        _ ≤ -(1 / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ))) := by
            rw [show (1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) / 3 =
              1 / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) by ring] at h_inv_le; linarith
    have h1 : 1 ≤ ((2 * k : ℕ) : ℝ) / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) :=
      (one_le_div (by positivity)).mpr (by simpa using h_sqrt_bound k (le_max_right N 6))
    have h2 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) (2 * k))
    rw [show ((2 * k : ℕ) : ℝ) * -(1 / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ))) =
      -(((2 * k : ℕ) : ℝ) / (3 * Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ))) by ring] at h2
    linarith
  · rintro ⟨N, hN⟩; let k : ℕ := max N 6
    have h_le := hN (2 * k) (2 * k + 1) ((le_max_left N 6).trans (by omega)) (by omega)
    rw [Real.rpow_one, Real.rpow_one, hu_even, hu_odd] at h_le
    have hs1 : 0 ≤ ((2 * k : ℕ) : ℝ) / Real.sqrt (((2 * k : ℕ) : ℝ) + 1) := by positivity
    have hs2 : 3 ≤ ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have := h_sqrt_bound k (le_max_right N 6); push_cast at this ⊢; linarith
    have h_eq : ((2 * k : ℕ) : ℝ) * (2 + 1 / Real.sqrt (((2 * k : ℕ) : ℝ) + 1)) -
        ((2 * k + 1 : ℕ) : ℝ) * (2 - 1 / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ)) =
        ((2 * k : ℕ) : ℝ) / Real.sqrt (((2 * k : ℕ) : ℝ) + 1) +
          ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) + 1 : ℝ) - 2 := by
      push_cast; ring
    linarith

end Asymptotics
