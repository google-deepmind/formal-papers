module

public import PaperLib.Dynamics.IntervalMap.PiecewiseSlope

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor

/-!
# Alternate Base Transformations and Component Invariant Measures

Alternate-base transformations $K_{\boldsymbol{\beta}}$ on $\mathrm{Fin}\, p \times \mathbb{R}$
with cyclic component maps $T_{\boldsymbol{\beta}, i}$, topological exactness and unique ACIPs
`periodicBetaMeasure` and `betaCompMeasure`, fibre-averaged invariant measures
`alternateBaseMeasure` and `pairAlternateBaseMeasure`, and their characterization.

## Main declarations

- `Dynamics.betaComp`, `Dynamics.alternateBaseMap`, `Dynamics.periodicBetaComp`,
  `Dynamics.isTopologicallyExactOn_periodicBetaComp`, `Dynamics.isTopologicallyExactOn_betaComp`,
  `Dynamics.periodicBetaMeasure`, `Dynamics.betaCompMeasure`, `Dynamics.alternateBaseMeasure`,
  `Dynamics.pairAlternateBaseMap`, `Dynamics.pairAlternateBaseMeasure`,
  `Dynamics.pairAlternateBaseMeasure_eq_iff`.

## References

* Karma Dajani, Niels Langeveld, *Coincidence of invariant measure for the alternate base
  transformations*, arXiv:2603.12877 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section AlternateBaseMapsAndMeasures

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Two-base composition $T_{\beta_1 \circ \beta_2}(x) = T_{\beta_1}(T_{\beta_2}(x))$. -/
noncomputable def betaComp (β₁ β₂ x : ℝ) : ℝ := betaMap β₁ (betaMap β₂ x)

lemma betaComp_def (β₁ β₂ : ℝ) : betaComp β₁ β₂ = fun x ↦ betaMap β₁ (betaMap β₂ x) := rfl

@[simp, grind =]
lemma betaComp_apply (β₁ β₂ x : ℝ) : betaComp β₁ β₂ x = betaMap β₁ (betaMap β₂ x) := rfl

lemma measurable_betaComp (β₁ β₂ : ℝ) : Measurable (betaComp β₁ β₂) :=
  (measurable_betaMap β₁).comp (measurable_betaMap β₂)

lemma betaComp_mem_Ico (β₁ β₂ x : ℝ) : betaComp β₁ β₂ x ∈ Ico (0 : ℝ) 1 :=
  betaMap_mem_Ico β₁ _

lemma mapsTo_betaComp_Ico (β₁ β₂ : ℝ) : MapsTo (betaComp β₁ β₂) (Ico (0 : ℝ) 1) (Ico 0 1) :=
  fun _ _ ↦ betaComp_mem_Ico β₁ β₂ _

/-- The $p$-periodic alternate-base transformation on $\mathrm{Fin}\, p \times \mathbb{R}$,
advancing the fibre coordinate $(i + 1) \bmod p$ and applying `betaMap (β i)` to the interval
coordinate. -/
noncomputable def alternateBaseMap {p : ℕ} [NeZero p] (β : Fin p → ℝ) (z : Fin p × ℝ) :
    Fin p × ℝ :=
  (⟨(z.1.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩, betaMap (β z.1) z.2)

lemma alternateBaseMap_def {p : ℕ} [NeZero p] (β : Fin p → ℝ) (z : Fin p × ℝ) :
    alternateBaseMap β z =
      (⟨(z.1.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩, betaMap (β z.1) z.2) := rfl

@[simp, grind =]
lemma alternateBaseMap_fst_val {p : ℕ} [NeZero p] (β : Fin p → ℝ) (z : Fin p × ℝ) :
    ((alternateBaseMap β z).1 : ℕ) = (z.1.val + 1) % p := rfl

@[simp, grind =]
lemma alternateBaseMap_snd {p : ℕ} [NeZero p] (β : Fin p → ℝ) (z : Fin p × ℝ) :
    (alternateBaseMap β z).2 = betaMap (β z.1) z.2 := rfl

lemma measurable_alternateBaseMap {p : ℕ} [NeZero p] (β : Fin p → ℝ) :
    Measurable (alternateBaseMap β) := by
  have h1 : Measurable fun z : Fin p × ℝ ↦
      (⟨(z.1.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) :=
    (measurable_of_finite (fun j : Fin p ↦
      (⟨(j.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p))).comp measurable_fst
  have h2 : Measurable fun z : Fin p × ℝ ↦ betaMap (β z.1) z.2 := by
    have hsplit : (fun z : Fin p × ℝ ↦ betaMap (β z.1) z.2) =
        fun z ↦ Int.fract (β z.1 * z.2) := funext fun z ↦ betaMap_apply _ _
    rw [hsplit]
    exact Measurable.comp measurable_fract
      (((measurable_of_finite β).comp measurable_fst).mul measurable_snd)
  exact h1.prodMk h2

/-- The $i$-th cyclic component map $T_{\boldsymbol{\beta}, i}$ of the $p$-periodic alternate-base
transformation, given by the second coordinate of `(alternateBaseMap β)^[p] (i, x)`. -/
noncomputable def periodicBetaComp {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) (x : ℝ) : ℝ :=
  ((alternateBaseMap β)^[p] (i, x)).2

lemma periodicBetaComp_def {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    periodicBetaComp β i x = ((alternateBaseMap β)^[p] (i, x)).2 := rfl

private lemma iterate_alternateBaseMap_eq {p : ℕ} [NeZero p] (β : Fin p → ℝ) (k : ℕ)
    (i : Fin p) (x : ℝ) :
    ((alternateBaseMap β)^[k] (i, x)).1 =
      ⟨(i.val + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
  induction k generalizing i x with
  | zero => exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  | succ m ih =>
    rw [Function.iterate_succ_apply, alternateBaseMap_def, ih]
    exact Fin.ext (by simp [Nat.add_mod, add_comm, add_left_comm])

private lemma iterate_alternateBaseMap_snd_succ {p : ℕ} [NeZero p] (β : Fin p → ℝ) (k : ℕ)
    (i : Fin p) (x : ℝ) :
    ((alternateBaseMap β)^[k + 1] (i, x)).2 =
      ((alternateBaseMap β)^[k]
        (⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩, betaMap (β i) x)).2 := by
  rw [Function.iterate_succ_apply, alternateBaseMap_def]

private lemma iterate_alternateBaseMap_snd_succ' {p : ℕ} [NeZero p] (β : Fin p → ℝ) (k : ℕ)
    (i : Fin p) (x : ℝ) :
    ((alternateBaseMap β)^[k + 1] (i, x)).2 =
      betaMap (β ⟨(i.val + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩)
        ((alternateBaseMap β)^[k] (i, x)).2 := by
  rw [Function.iterate_succ_apply', alternateBaseMap_def]
  simp only
  rw [iterate_alternateBaseMap_eq]

/-- Evaluating `(alternateBaseMap β)^[p]` at `(i, x)` returns to fibre `i` with interval
coordinate `periodicBetaComp β i x`. -/
theorem iterate_period_alternateBaseMap {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    (alternateBaseMap β)^[p] (i, x) = (i, periodicBetaComp β i x) := by
  ext1
  · rw [iterate_alternateBaseMap_eq]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  · rfl

@[simp]
lemma periodicBetaComp_one (β : ℝ) : periodicBetaComp ![β] 0 = betaMap β := by
  ext x
  simp [periodicBetaComp_def]

@[simp]
lemma periodicBetaComp_two_zero (β₀ β₁ : ℝ) : periodicBetaComp ![β₀, β₁] 0 = betaComp β₁ β₀ := by
  ext x
  simp [periodicBetaComp_def, alternateBaseMap_def, Function.iterate_succ_apply]

@[simp]
lemma periodicBetaComp_two_one (β₀ β₁ : ℝ) : periodicBetaComp ![β₀, β₁] 1 = betaComp β₀ β₁ := by
  ext x
  simp [periodicBetaComp_def, alternateBaseMap_def, Function.iterate_succ_apply]

/-- Cyclic intertwining identity:
$T_{\boldsymbol{\beta}, (i+1)\bmod p} \circ T_{\beta_i} = T_{\beta_i} \circ
T_{\boldsymbol{\beta}, i}$. -/
theorem periodicBetaComp_succ_comp_betaMap {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p)
    (x : ℝ) :
    periodicBetaComp β ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ (betaMap (β i) x) =
      betaMap (β i) (periodicBetaComp β i x) := by
  rw [periodicBetaComp_def, ← iterate_alternateBaseMap_snd_succ β p i x,
    iterate_alternateBaseMap_snd_succ' β p i x]
  have hi : (⟨(i.val + p) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = i :=
    Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  rw [hi, ← periodicBetaComp_def]

lemma measurable_periodicBetaComp {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) :
    Measurable (periodicBetaComp β i) := by
  have hcomp : periodicBetaComp β i =
      Prod.snd ∘ (alternateBaseMap β)^[p] ∘ (fun x : ℝ ↦ (i, x)) := rfl
  rw [hcomp]
  exact measurable_snd.comp (((measurable_alternateBaseMap β).iterate p).comp
    (measurable_const.prodMk measurable_id))

lemma periodicBetaComp_mem_Ico {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    periodicBetaComp β i x ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have h1 : periodicBetaComp β i x = ((alternateBaseMap β)^[k + 1] (i, x)).2 := by
    dsimp only [periodicBetaComp]; congr 2
  rw [h1, iterate_alternateBaseMap_snd_succ']
  exact betaMap_mem_Ico _ _

lemma mapsTo_periodicBetaComp_Ico {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) :
    MapsTo (periodicBetaComp β i) (Ico (0 : ℝ) 1) (Ico 0 1) :=
  fun _ _ ↦ periodicBetaComp_mem_Ico β i _

private lemma isPiecewiseSlopeWith_iterate_alternateBaseMap {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (k : ℕ) (hk : 1 ≤ k) (i : Fin p) :
    ∃ (M : ℕ) (b : Fin (M + 1) → ℝ),
      IsPiecewiseSlopeWith (fun x ↦ ((alternateBaseMap β)^[k] (i, x)).2)
        (∏ r : Fin k, β ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩) b := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨Nat.ceil (β i), betaBreakpoint (β i), ?_⟩
      have h1 : (fun x ↦ ((alternateBaseMap β)^[1] (i, x)).2) = betaMap (β i) := rfl
      have h2 : (∏ r : Fin 1, β ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩) = β i := by
        simp [Nat.mod_eq_of_lt i.isLt]
      rw [h1, h2]
      exact isPiecewiseSlopeWith_betaMap (hβ i)
    · obtain ⟨M₁, b₁, hs₁⟩ := ih hm_pos
      let γm : ℝ := β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩
      have hs₂ := isPiecewiseSlopeWith_betaMap (hβ ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩)
      have hcomp : (fun x ↦ ((alternateBaseMap β)^[m + 1] (i, x)).2) =
          betaMap γm ∘ (fun x ↦ ((alternateBaseMap β)^[m] (i, x)).2) :=
        funext fun x ↦ iterate_alternateBaseMap_snd_succ' β m i x
      obtain ⟨M, b, hs⟩ := hs₂.comp hs₁
      have hprod : γm * ∏ r : Fin m, β ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ =
          ∏ r : Fin (m + 1), β ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      refine ⟨M, b, ?_⟩
      rw [hcomp, ← hprod]
      exact hs

/-- Every cyclic component map `periodicBetaComp β i` is piecewise constant-slope expanding with
slope $\prod_{j} \beta_j > 1$. -/
theorem isPiecewiseSlopeWith_periodicBetaComp {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    ∃ (M : ℕ) (b : Fin (M + 1) → ℝ),
      IsPiecewiseSlopeWith (periodicBetaComp β i) (∏ j : Fin p, β j) b := by
  obtain ⟨M, b, hs⟩ := isPiecewiseSlopeWith_iterate_alternateBaseMap hβ p
    (Nat.succ_le_of_lt (NeZero.pos p)) i
  have hprod : (∏ r : Fin p, β ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩) =
      ∏ j : Fin p, β j := by
    let e : Fin p ≃ Fin p :=
      { toFun := fun r ↦ ⟨(i.val + r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        invFun := fun j ↦ ⟨(p - i.val % p + j.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        left_inv := fun r ↦ Fin.ext (by
          dsimp only
          have hp := NeZero.pos p
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p), ← Nat.add_mod,
            show p - i.val % p + (i.val + r.val) = (p - i.val % p + i.val) + r.val by omega,
            show p - i.val % p + i.val = p * (1 + i.val / p) by
              have hdiv := Nat.div_add_mod i.val p; have hml := Nat.mod_le i.val p
              rw [mul_add, mul_one]; omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
        right_inv := fun j ↦ Fin.ext (by
          dsimp only
          have hp := NeZero.pos p
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p), ← Nat.add_mod,
            show i.val + (p - i.val % p + j.val) = (p - i.val % p + i.val) + j.val by omega,
            show p - i.val % p + i.val = p * (1 + i.val / p) by
              have hdiv := Nat.div_add_mod i.val p; have hml := Nat.mod_le i.val p
              rw [mul_add, mul_one]; omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]) }
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  exact ⟨M, b, hprod ▸ hs⟩

private lemma image_betaMap_Ico_zero {δ c : ℝ} (hδ : 1 < δ) (_hc : c ∈ Ioc (0 : ℝ) 1) :
    betaMap δ '' Ico (0 : ℝ) c = Ico (0 : ℝ) (min 1 (δ * c)) := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  refine Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_) fun y hy ↦ ?_
  · rcases lt_or_ge (δ * x) 1 with hlt | hge
    · rw [betaMap_apply, Int.fract_eq_self.mpr ⟨mul_nonneg hδ0.le hx.1, hlt⟩]
      exact ⟨mul_nonneg hδ0.le hx.1, lt_min hlt (mul_lt_mul_of_pos_left hx.2 hδ0)⟩
    · exact ⟨(betaMap_mem_Ico δ x).1, lt_min (betaMap_mem_Ico δ x).2
        ((betaMap_mem_Ico δ x).2.trans_le (hge.trans (mul_le_mul_of_nonneg_left hx.2.le hδ0.le)))⟩
  · have hy_lt : y < 1 := hy.2.trans_le (min_le_left _ _)
    have hy_dc : y < δ * c := hy.2.trans_le (min_le_right _ _)
    refine ⟨y / δ, ⟨div_nonneg hy.1 hδ0.le, (div_lt_iff₀' hδ0).mpr hy_dc⟩, ?_⟩
    rw [betaMap_apply, mul_div_cancel₀ y hδ0.ne', Int.fract_eq_self.mpr ⟨hy.1, hy_lt⟩]

private lemma image_Ico_zero_iter_eventually_Ico_one {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ N : ℕ, (periodicBetaComp β i)^[N] '' Ico (0 : ℝ) c₀ = Ico (0 : ℝ) 1 := by
  classical
  let S : ℕ → ℝ → ℝ := fun m ↦ betaMap (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩)
  let seq : ℕ → ℝ :=
      Nat.rec c₀ fun m c ↦ min 1 (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩ * c)
  have hseq_mem : ∀ m, seq m ∈ Ioc (0 : ℝ) 1 := fun m ↦ by
    induction m with
    | zero => exact hc₀
    | succ m ih =>
      exact ⟨lt_min zero_lt_one (mul_pos (zero_lt_one.trans (hβ _)) ih.1), min_le_left _ _⟩
  have himg_step : ∀ m,
      (fun x ↦ ((alternateBaseMap β)^[m] (i, x)).2) '' Ico (0 : ℝ) c₀ = Ico (0 : ℝ) (seq m) := by
    intro m
    induction m with
    | zero => simp [seq]
    | succ m ih =>
      have hcomp : (fun x ↦ ((alternateBaseMap β)^[m + 1] (i, x)).2) =
          S m ∘ (fun x ↦ ((alternateBaseMap β)^[m] (i, x)).2) :=
        funext fun x ↦ iterate_alternateBaseMap_snd_succ' β m i x
      rw [hcomp, image_comp, ih, image_betaMap_Ico_zero (hβ _) (hseq_mem m)]
  let B : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty β
  have hB1 : 1 < B := by dsimp only [B]; rw [hj₀]; exact hβ j₀
  have hB_le : ∀ j : Fin p, B ≤ β j := fun j ↦ Finset.inf'_le β (Finset.mem_univ j)
  have hex_m : ∃ m : ℕ, seq m = 1 := by
    by_contra! hall
    have hmul : ∀ m : ℕ, seq m =
        (∏ r ∈ Finset.range m, β ⟨(i.val + r) % p, Nat.mod_lt _ (NeZero.pos p)⟩) * c₀ := by
      intro m
      induction m with
      | zero => simp [seq]
      | succ m ih =>
        have hlt1 : seq (m + 1) < 1 := lt_of_le_of_ne (hseq_mem (m + 1)).2 (hall (m + 1))
        have hrec : seq (m + 1) =
            min 1 (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩ * seq m) := rfl
        have hlt2 : β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩ * seq m < 1 := by
          rcases min_cases (1 : ℝ) (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩ * seq m)
              with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hrec, hmin] at hlt1; exact absurd hlt1 (lt_irrefl 1)
          · rw [hrec, hmin] at hlt1; exact hlt1
        rw [hrec, min_eq_right hlt2.le, ih, Finset.prod_range_succ, mul_assoc]
        ring
    have hge_pow : ∀ m : ℕ, B ^ m * c₀ ≤ seq m := fun m ↦ by
      rw [hmul m]
      refine mul_le_mul_of_nonneg_right ?_ hc₀.1.le
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hB_le _) (zero_lt_one.trans hB1).le
          (Finset.prod_nonneg fun _ _ ↦ (zero_lt_one.trans (hβ _)).le)
    obtain ⟨m, hm⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hB1) (2 / c₀)).exists
    have h1 : 2 ≤ B ^ m * c₀ := (div_le_iff₀ hc₀.1).mp hm
    linarith [hge_pow m, (hseq_mem m).2]
  obtain ⟨m, hm⟩ := hex_m
  have hcomp_iter : ∀ N : ℕ,
      (periodicBetaComp β i)^[N] = fun x ↦ ((alternateBaseMap β)^[N * p] (i, x)).2 := by
    intro N
    induction N with
    | zero => ext x; simp
    | succ N ih =>
      ext x
      rw [Function.iterate_succ_apply', ih, Nat.succ_mul]
      dsimp only
      have hfst : ((alternateBaseMap β)^[N * p] (i, x)).1 = i := by
        rw [iterate_alternateBaseMap_eq]
        ext; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      calc periodicBetaComp β i ((alternateBaseMap β)^[N * p] (i, x)).2
          = ((alternateBaseMap β)^[p] (i, ((alternateBaseMap β)^[N * p] (i, x)).2)).2 := rfl
        _ = ((alternateBaseMap β)^[p] ((alternateBaseMap β)^[N * p] (i, x))).2 := by
            congr 2; exact Prod.ext hfst.symm rfl
        _ = ((alternateBaseMap β)^[N * p + p] (i, x)).2 := by
            rw [add_comm (N * p) p, ← Function.iterate_add_apply]
  have hstep_full : ∀ r : ℕ,
      ((fun x ↦ ((alternateBaseMap β)^[r] (i, x)).2) '' Ico (0 : ℝ) c₀ = Ico (0 : ℝ) 1) →
      (fun x ↦ ((alternateBaseMap β)^[r + 1] (i, x)).2) '' Ico (0 : ℝ) c₀ = Ico (0 : ℝ) 1 := by
    intro r hr
    have hcomp : (fun x ↦ ((alternateBaseMap β)^[r + 1] (i, x)).2) =
        S r ∘ (fun x ↦ ((alternateBaseMap β)^[r] (i, x)).2) :=
      funext fun x ↦ iterate_alternateBaseMap_snd_succ' β r i x
    rw [hcomp, image_comp, hr]
    exact image_betaMap_Ico (hβ _).le
  have hall_ge : ∀ r ≥ m,
      (fun x ↦ ((alternateBaseMap β)^[r] (i, x)).2) '' Ico (0 : ℝ) c₀ = Ico (0 : ℝ) 1 := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction d with
    | zero => simpa [hm] using himg_step m
    | succ d ih => exact hstep_full (m + d) (ih (Nat.le_add_right m d))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, m ≤ N * p := ⟨m, Nat.le_mul_of_pos_right m (NeZero.pos p)⟩
  exact ⟨N, by rw [hcomp_iter N]; exact hall_ge (N * p) hN⟩

/-- Every cyclic component map `periodicBetaComp β i` is topologically exact on $[0, 1)$. -/
theorem isTopologicallyExactOn_periodicBetaComp {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    IsTopologicallyExactOn (periodicBetaComp β i) (Set.Ico 0 1) := by
  classical
  rw [isTopologicallyExactOn_iff_forall_isOpen]
  intro V hV ⟨x₀, hx₀V, hx₀I⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
  let δ : ℝ := min ε (1 - x₀)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hx₀I.2)
  have hIoo_sub : Ioo x₀ (x₀ + δ) ⊆ V ∩ Ico 0 1 := fun y hy ↦
    ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      exact (by linarith [hy.2] : y - x₀ < δ).trans_le (min_le_left _ _)),
      ⟨hx₀I.1.trans hy.1.le, hy.2.trans_le (by linarith [min_le_right ε (1 - x₀)])⟩⟩
  let S : ℕ → ℝ → ℝ := fun m ↦ betaMap (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩)
  let F : ℕ → ℝ → ℝ := fun m x ↦ ((alternateBaseMap β)^[m] (i, x)).2
  have hF_succ : ∀ m x, F (m + 1) x = S m (F m x) := fun m x ↦
    iterate_alternateBaseMap_snd_succ' β m i x
  let singleBranch : ℕ → Prop := fun m ↦
    ∃ k < Nat.ceil (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩),
      F m '' Ioo x₀ (x₀ + δ) ⊆ betaBranch (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩) k
  have hnot_all : ¬ ∀ m, singleBranch m := by
    intro hall
    have himg_len : ∀ m : ℕ, ∃ a d : ℝ,
        F m '' Ioo x₀ (x₀ + δ) = Ioo a d ∧
          d - a = (∏ r ∈ Finset.range m, β ⟨(i.val + r) % p, Nat.mod_lt _ (NeZero.pos p)⟩) * δ := by
      intro m
      induction m with
      | zero => exact ⟨x₀, x₀ + δ, by simp [F], by ring⟩
      | succ m ih =>
        obtain ⟨a, d, hF_eq, hlen⟩ := ih
        obtain ⟨k, _, hsub⟩ := hall m
        let γm : ℝ := β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        have hγm : 0 < γm := zero_lt_one.trans (hβ _)
        have himg_m : S m '' Ioo a d = Ioo (γm * a - k) (γm * d - k) := by
          ext z; refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
          · have hy_mem : y ∈ F m '' Ioo x₀ (x₀ + δ) := hF_eq ▸ hy
            have hy_br := hsub hy_mem
            rw [← hyz, show S m y = betaMap γm y from rfl, betaMap_eq_on_betaBranch γm k hy_br]
            exact ⟨by linarith [mul_lt_mul_of_pos_left hy.1 hγm],
              by linarith [mul_lt_mul_of_pos_left hy.2 hγm]⟩
          · have hzy : (z + k) / γm ∈ Ioo a d :=
              ⟨(lt_div_iff₀' hγm).mpr (by linarith [hz.1]),
                (div_lt_iff₀' hγm).mpr (by linarith [hz.2])⟩
            refine ⟨(z + k) / γm, hzy, ?_⟩
            have hy_mem : (z + k) / γm ∈ F m '' Ioo x₀ (x₀ + δ) := hF_eq ▸ hzy
            have hy_br := hsub hy_mem
            rw [show S m _ = betaMap γm _ from rfl, betaMap_eq_on_betaBranch γm k hy_br,
              mul_div_cancel₀ _ hγm.ne', add_sub_cancel_right]
        refine ⟨γm * a - k, γm * d - k, ?_, ?_⟩
        · have hcomp : F (m + 1) = S m ∘ F m := funext (hF_succ m)
          rw [hcomp, image_comp, hF_eq, himg_m]
        · rw [Finset.prod_range_succ, mul_assoc]
          dsimp only [γm]
          calc γm * d - (k : ℝ) - (γm * a - k) = γm * (d - a) := by ring
            _ = γm * ((∏ r ∈ Finset.range m,
                  β ⟨(i.val + r) % p, Nat.mod_lt _ (NeZero.pos p)⟩) * δ) := by rw [hlen]
            _ = (∏ x ∈ Finset.range m, β ⟨(i.val + x) % p, Nat.mod_lt _ (NeZero.pos p)⟩) *
                  (β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩ * δ) := by ring
    let B : ℝ := Finset.univ.inf' Finset.univ_nonempty β
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty β
    have hB1 : 1 < B := by dsimp only [B]; rw [hj₀]; exact hβ j₀
    have hB_le : ∀ j : Fin p, B ≤ β j := fun j ↦ Finset.inf'_le β (Finset.mem_univ j)
    obtain ⟨m, hm⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hB1) (2 / δ)).exists
    obtain ⟨a, d, hF_eq, hlen⟩ := himg_len (m + 1)
    have hF_sub : F (m + 1) '' Ioo x₀ (x₀ + δ) ⊆ Ico (0 : ℝ) 1 := by
      rintro _ ⟨y, _, rfl⟩
      rw [hF_succ]
      exact betaMap_mem_Ico _ _
    have had_nonempty : a < d := by
      have : (0 : ℝ) < d - a := by
        rw [hlen]
        exact mul_pos (Finset.prod_pos fun _ _ ↦ zero_lt_one.trans (hβ _)) hδ
      linarith
    have ha0 : 0 ≤ a := by
      by_contra ha_neg
      push Not at ha_neg
      rcases lt_or_ge 0 d with hd_pos | hd_nonpos
      · have hpt : (a + 0) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
        linarith [(hF_sub (hF_eq ▸ hpt)).1]
      · have hpt : (a + d) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
        linarith [(hF_sub (hF_eq ▸ hpt)).1]
    have hd1 : d ≤ 1 := by
      by_contra hd_gt
      push Not at hd_gt
      rcases lt_or_ge a 1 with ha_lt | ha_ge
      · have hpt : (1 + min d 2) / 2 ∈ Ioo a d :=
          ⟨by linarith [lt_min hd_gt one_lt_two], by linarith [min_le_left d 2]⟩
        linarith [(hF_sub (hF_eq ▸ hpt)).2, lt_min hd_gt one_lt_two]
      · have hpt : (a + d) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
        linarith [(hF_sub (hF_eq ▸ hpt)).2]
    have hlen_ge : B ^ (m + 1) * δ ≤ d - a := by
      rw [hlen]
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      have hpow_le : ∀ n : ℕ, B ^ n ≤ ∏ r ∈ Finset.range n,
          β ⟨(i.val + r) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul ihn (hB_le _) (zero_lt_one.trans hB1).le
            (Finset.prod_nonneg fun _ _ ↦ (zero_lt_one.trans (hβ _)).le)
      exact hpow_le (m + 1)
    have h2 : 2 ≤ B ^ (m + 1) * δ := by
      have h1 : 2 ≤ B ^ m * δ := (div_le_iff₀ hδ).mp hm
      calc (2 : ℝ) ≤ B ^ m * δ := h1
        _ ≤ B * (B ^ m * δ) := le_mul_of_one_le_left (by positivity) hB1.le
        _ = B ^ (m + 1) * δ := by rw [pow_succ']; ring
    linarith [hlen_ge, h2, hd1, ha0]
  push Not at hnot_all
  let m₀ : ℕ := Nat.find hnot_all
  have hm₀_not : ¬ singleBranch m₀ := Nat.find_spec hnot_all
  have hprev : ∀ r < m₀, singleBranch r := fun r hr ↦
    not_not.mp fun h ↦ Nat.find_min hnot_all hr h
  have himg_open : ∃ a d : ℝ, a < d ∧ F m₀ '' Ioo x₀ (x₀ + δ) = Ioo a d := by
    have hrec : ∀ m ≤ m₀, ∃ a d : ℝ, a < d ∧ F m '' Ioo x₀ (x₀ + δ) = Ioo a d := by
      intro m hm
      induction m with
      | zero => exact ⟨x₀, x₀ + δ, by linarith, by simp [F]⟩
      | succ m ih =>
        obtain ⟨a, d, had, hF_eq⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨k, _, hsub⟩ := hprev m hm
        let γm : ℝ := β ⟨(i.val + m) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        have hγm : 0 < γm := zero_lt_one.trans (hβ _)
        have himg_m : S m '' Ioo a d = Ioo (γm * a - k) (γm * d - k) := by
          ext z; refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
          · have hy_mem : y ∈ F m '' Ioo x₀ (x₀ + δ) := hF_eq ▸ hy
            have hy_br := hsub hy_mem
            rw [← hyz, show S m y = betaMap γm y from rfl, betaMap_eq_on_betaBranch γm k hy_br]
            exact ⟨by linarith [mul_lt_mul_of_pos_left hy.1 hγm],
              by linarith [mul_lt_mul_of_pos_left hy.2 hγm]⟩
          · have hzy : (z + k) / γm ∈ Ioo a d :=
              ⟨(lt_div_iff₀' hγm).mpr (by linarith [hz.1]),
                (div_lt_iff₀' hγm).mpr (by linarith [hz.2])⟩
            refine ⟨(z + k) / γm, hzy, ?_⟩
            have hy_mem : (z + k) / γm ∈ F m '' Ioo x₀ (x₀ + δ) := hF_eq ▸ hzy
            have hy_br := hsub hy_mem
            rw [show S m _ = betaMap γm _ from rfl, betaMap_eq_on_betaBranch γm k hy_br,
              mul_div_cancel₀ _ hγm.ne', add_sub_cancel_right]
        refine ⟨γm * a - k, γm * d - k, by linarith [mul_lt_mul_of_pos_left had hγm], ?_⟩
        have hcomp : F (m + 1) = S m ∘ F m := funext (hF_succ m)
        rw [hcomp, image_comp, hF_eq, himg_m]
    exact hrec m₀ le_rfl
  obtain ⟨a, d, had, hFm₀_eq⟩ := himg_open
  let δ₀ : ℝ := β ⟨(i.val + m₀) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  have hδ₀ : 1 < δ₀ := hβ _
  have hδ₀_pos : 0 < δ₀ := zero_lt_one.trans hδ₀
  have hIoo_sub_Ico : Ioo a d ⊆ Ico (0 : ℝ) 1 := by
    rw [← hFm₀_eq]
    rintro _ ⟨y, hy, rfl⟩
    rcases Nat.eq_zero_or_pos m₀ with hm₀0 | hm₀_pos
    · rw [hm₀0]; simp only [F, Function.iterate_zero, id_eq]; exact (hIoo_sub hy).2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
      rw [hk, hF_succ]
      exact betaMap_mem_Ico _ _
  have ha0 : 0 ≤ a := by
    by_contra ha_neg
    push Not at ha_neg
    rcases lt_or_ge 0 d with hd_pos | hd_nonpos
    · have hpt : (a + 0) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
      linarith [(hIoo_sub_Ico hpt).1]
    · have hpt : (a + d) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
      linarith [(hIoo_sub_Ico hpt).1]
  have hd1 : d ≤ 1 := by
    by_contra hd_gt
    push Not at hd_gt
    rcases lt_or_ge a 1 with ha_lt | ha_ge
    · have hpt : (1 + min d 2) / 2 ∈ Ioo a d :=
        ⟨by linarith [lt_min hd_gt one_lt_two], by linarith [min_le_left d 2]⟩
      linarith [(hIoo_sub_Ico hpt).2, lt_min hd_gt one_lt_two]
    · have hpt : (a + d) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
      linarith [(hIoo_sub_Ico hpt).2]
  have hex_cut : ∃ l : ℕ, 1 ≤ l ∧ l < Nat.ceil δ₀ ∧ (l : ℝ) / δ₀ ∈ Ioo a d := by
    by_contra hnone
    push Not at hnone
    let k : ℕ := ⌊δ₀ * ((a + d) / 2)⌋₊
    have hmid : (a + d) / 2 ∈ Ioo a d := ⟨by linarith, by linarith⟩
    have hmid_Ico : (a + d) / 2 ∈ Ico (0 : ℝ) 1 := hIoo_sub_Ico hmid
    have hk_lt : k < Nat.ceil δ₀ := Nat.lt_ceil.mpr
      ((Nat.floor_le (mul_nonneg hδ₀_pos.le hmid_Ico.1)).trans_lt
        (mul_lt_of_lt_one_right hδ₀_pos hmid_Ico.2))
    have hk_lo : (k : ℝ) / δ₀ ≤ a := by
      by_contra ha_lt
      push Not at ha_lt
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
        simp [hk0] at ha_lt; linarith [ha0]
      have hfl := Nat.floor_le (mul_nonneg hδ₀_pos.le hmid_Ico.1)
      have hk_le_mid : (k : ℝ) ≤ δ₀ * ((a + d) / 2) := hfl
      have hk_hi' : (k : ℝ) / δ₀ < d := lt_of_le_of_lt
        ((div_le_iff₀' hδ₀_pos).mpr hk_le_mid) hmid.2
      exact hnone k hk_pos hk_lt ⟨ha_lt, hk_hi'⟩
    have hk_hi : d ≤ min (((k : ℝ) + 1) / δ₀) 1 := by
      refine le_min ?_ hd1
      by_contra hk_lt_d
      push Not at hk_lt_d
      have hk1_pos : 1 ≤ k + 1 := Nat.succ_pos k
      have hk1_lt : k + 1 < Nat.ceil δ₀ := by
        by_contra hge
        have h1_le : 1 ≤ ((k : ℝ) + 1) / δ₀ :=
          (one_le_div hδ₀_pos).mpr (by exact_mod_cast Nat.ceil_le.mp (not_lt.mp hge))
        linarith [hd1]
      have hfl := Nat.lt_floor_add_one (δ₀ * ((a + d) / 2))
      have ha_lt_k1 : a < ((k + 1 : ℕ) : ℝ) / δ₀ := (lt_div_iff₀' hδ₀_pos).mpr (by
        have h1 : a < (a + d) / 2 := hmid.1
        have h2 : δ₀ * a < δ₀ * ((a + d) / 2) := mul_lt_mul_of_pos_left h1 hδ₀_pos
        dsimp only [k]; push_cast; linarith)
      exact hnone (k + 1) hk1_pos hk1_lt ⟨ha_lt_k1, by push_cast; exact hk_lt_d⟩
    exact hm₀_not ⟨k, hk_lt, fun z hz ↦ (betaBranch_of_pos hδ₀_pos k).symm ▸
      ⟨hk_lo.trans (hFm₀_eq ▸ hz).1.le, (hFm₀_eq ▸ hz).2.trans_le hk_hi⟩⟩
  obtain ⟨l, _, hl_lt, hl_mem⟩ := hex_cut
  let c₁ : ℝ := min d (((l : ℝ) + 1) / δ₀)
  have hc₁_gt : (l : ℝ) / δ₀ < c₁ :=
    lt_min hl_mem.2 (div_lt_div_of_pos_right (by linarith) hδ₀_pos)
  let c₀ : ℝ := δ₀ * c₁ - (l : ℝ)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have hmul : (l : ℝ) < δ₀ * c₁ := (div_lt_iff₀' hδ₀_pos).mp hc₁_gt
    linarith
  have hc₀_le : c₀ ≤ 1 := by
    dsimp only [c₀, c₁]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right d (((l : ℝ) + 1) / δ₀)) hδ₀_pos.le
    rw [mul_div_cancel₀ _ hδ₀_pos.ne'] at hmul
    linarith
  have hJ_sub : Ico ((l : ℝ) / δ₀) c₁ ⊆ Ioo a d := fun z hz ↦
    ⟨hl_mem.1.trans_le hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hJ_sub_br : Ico ((l : ℝ) / δ₀) c₁ ⊆ betaBranch δ₀ l := fun z hz ↦
    (betaBranch_of_pos hδ₀_pos l).symm ▸ ⟨hz.1, hz.2.trans_le (le_min (min_le_right _ _)
      ((min_le_left _ _).trans hd1))⟩
  have hS_img : Ico (0 : ℝ) c₀ ⊆ S m₀ '' Ico ((l : ℝ) / δ₀) c₁ := fun z hz ↦ by
    have hmul_lo : (l : ℝ) ≤ z + (l : ℝ) := by linarith [hz.1]
    have hmul_hi : z + (l : ℝ) < δ₀ * c₁ := by dsimp only [c₀] at hz; linarith [hz.2]
    have hlo' : (l : ℝ) / δ₀ ≤ (z + l) / δ₀ := div_le_div_of_nonneg_right hmul_lo hδ₀_pos.le
    have hhi' : (z + l) / δ₀ < c₁ := (div_lt_iff₀' hδ₀_pos).mpr hmul_hi
    refine ⟨(z + l) / δ₀, ⟨hlo', hhi'⟩, ?_⟩
    have hm : (z + l) / δ₀ ∈ betaBranch δ₀ l := hJ_sub_br ⟨hlo', hhi'⟩
    rw [show S m₀ _ = betaMap δ₀ _ from rfl, betaMap_eq_on_betaBranch δ₀ l hm,
      mul_div_cancel₀ _ hδ₀_pos.ne', add_sub_cancel_right]
  have hFm1 : Ico (0 : ℝ) c₀ ⊆ F (m₀ + 1) '' Ioo x₀ (x₀ + δ) := by
    have hcomp : F (m₀ + 1) = S m₀ ∘ F m₀ := funext (hF_succ m₀)
    rw [hcomp, image_comp, hFm₀_eq]
    exact hS_img.trans (image_mono hJ_sub)
  let i' : Fin p := ⟨(i.val + (m₀ + 1)) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  obtain ⟨N₁, hN₁⟩ := image_Ico_zero_iter_eventually_Ico_one hβ i' ⟨hc₀_pos, hc₀_le⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, m₀ + 1 ≤ q * p := ⟨m₀ + 1, Nat.le_mul_of_pos_right _ (NeZero.pos p)⟩
  let r : ℕ := q + N₁
  have hcomp_add : ∀ N₂ : ℕ, ∀ y : ℝ,
      F (N₂ * p + (m₀ + 1)) y = (periodicBetaComp β i')^[N₂] (F (m₀ + 1) y) := by
    intro N₂ y
    induction N₂ with
    | zero => simp [F]
    | succ N₂ ihN =>
      have hper : ∀ x : ℝ, F (N₂ * p + (m₀ + 1) + p) x =
          periodicBetaComp β i' (F (N₂ * p + (m₀ + 1)) x) := fun x ↦ by
        dsimp only [F]
        rw [add_comm (N₂ * p + (m₀ + 1)) p, Function.iterate_add_apply]
        have hfst : ((alternateBaseMap β)^[N₂ * p + (m₀ + 1)] (i, x)).1 = i' := by
          rw [iterate_alternateBaseMap_eq]
          ext
          dsimp only [i']
          rw [add_comm (N₂ * p), ← add_assoc, Nat.add_mul_mod_self_right]
        calc ((alternateBaseMap β)^[p] ((alternateBaseMap β)^[N₂ * p + (m₀ + 1)] (i, x))).2
            = ((alternateBaseMap β)^[p]
                (i', ((alternateBaseMap β)^[N₂ * p + (m₀ + 1)] (i, x)).2)).2 := by
                  congr 2; exact Prod.ext hfst rfl
          _ = periodicBetaComp β i' (((alternateBaseMap β)^[N₂ * p + (m₀ + 1)] (i, x)).2) := rfl
      rw [Nat.succ_mul, add_assoc (N₂ * p) p (m₀ + 1), add_comm p (m₀ + 1), ← add_assoc,
        hper, ihN, Function.iterate_succ_apply']
  have hfull_m : F (N₁ * p + (m₀ + 1)) '' Ioo x₀ (x₀ + δ) = Ico (0 : ℝ) 1 := by
    refine Subset.antisymm (fun _ ⟨y, _, hy⟩ ↦ hy ▸ by
      rw [show N₁ * p + (m₀ + 1) = (N₁ * p + m₀) + 1 by omega, hF_succ]
      exact betaMap_mem_Ico _ _) ?_
    rw [← hN₁]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hFm1 hz
    exact ⟨y, hy, hcomp_add N₁ y⟩
  obtain ⟨d_rem, hd_rem⟩ := Nat.exists_eq_add_of_le hq
  have hfull_r : F (r * p) '' Ioo x₀ (x₀ + δ) = Ico (0 : ℝ) 1 := by
    have hr_eq : r * p = d_rem + (N₁ * p + (m₀ + 1)) := by
      dsimp only [r]; rw [add_mul, hd_rem]; ring
    rw [hr_eq]
    clear hr_eq hd_rem
    induction d_rem with
    | zero => simpa using hfull_m
    | succ d ihd =>
      have hcomp : F (d + 1 + (N₁ * p + (m₀ + 1))) =
          S (d + (N₁ * p + (m₀ + 1))) ∘ F (d + (N₁ * p + (m₀ + 1))) := by
        ext y; rw [Function.comp_apply, show d + 1 + (N₁ * p + (m₀ + 1)) =
          (d + (N₁ * p + (m₀ + 1))) + 1 by omega, hF_succ]
      rw [hcomp, image_comp, ihd]
      exact image_betaMap_Ico (hβ _).le
  have hcomp_rp : (periodicBetaComp β i)^[r] = F (r * p) := by
    ext y
    induction r with
    | zero => simp [F]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Nat.succ_mul]
      dsimp only [F]
      have hfst : ((alternateBaseMap β)^[r * p] (i, y)).1 = i := by
        rw [iterate_alternateBaseMap_eq]
        ext; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      calc periodicBetaComp β i ((alternateBaseMap β)^[r * p] (i, y)).2
          = ((alternateBaseMap β)^[p] (i, ((alternateBaseMap β)^[r * p] (i, y)).2)).2 := rfl
        _ = ((alternateBaseMap β)^[p] ((alternateBaseMap β)^[r * p] (i, y))).2 := by
            congr 2; exact Prod.ext hfst.symm rfl
        _ = ((alternateBaseMap β)^[r * p + p] (i, y)).2 := by
            rw [add_comm (r * p) p, ← Function.iterate_add_apply]
  refine ⟨r, ?_⟩
  rw [hcomp_rp]
  exact hfull_r.symm.subset.trans (image_mono hIoo_sub)

/-- Every two-base composition `betaComp β₁ β₂` ($\beta_1, \beta_2 > 1$) is topologically exact on
$[0, 1)$. -/
theorem isTopologicallyExactOn_betaComp {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    IsTopologicallyExactOn (betaComp β₁ β₂) (Set.Ico 0 1) := by
  have hβ : ∀ j : Fin 2, 1 < ![β₂, β₁] j := fun j ↦ by fin_cases j <;> assumption
  simpa [periodicBetaComp_two_zero] using isTopologicallyExactOn_periodicBetaComp hβ 0

/-- The unique absolutely continuous invariant probability measure `periodicBetaMeasure β i` of the
$i$-th cyclic component map `periodicBetaComp β i` on $\mathbb{R}$ when all $\beta_j > 1$, and
`0` otherwise. -/
noncomputable def periodicBetaMeasure {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) :
    Measure ℝ :=
  if hβ : ∀ j, 1 < β j then
    (isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_periodicBetaComp hβ i)
      (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i) |>.choose
  else 0

lemma periodicBetaMeasure_def {p : ℕ} [NeZero p] (β : Fin p → ℝ) (i : Fin p) :
    periodicBetaMeasure β i =
      if hβ : ∀ j, 1 < β j then
        (isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
          (isTopologicallyExactOn_periodicBetaComp hβ i)
          (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i) |>.choose
      else 0 := rfl

lemma isProbabilityMeasure_periodicBetaMeasure {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    IsProbabilityMeasure (periodicBetaMeasure β i) := by
  rw [periodicBetaMeasure_def]
  split_ifs
  exact ((isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
    (isTopologicallyExactOn_periodicBetaComp hβ i)
    (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i)).choose_spec.1.1

lemma measurePreserving_periodicBetaComp {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    MeasurePreserving (periodicBetaComp β i) (periodicBetaMeasure β i)
      (periodicBetaMeasure β i) := by
  rw [periodicBetaMeasure_def]
  split_ifs
  exact ((isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
    (isTopologicallyExactOn_periodicBetaComp hβ i)
    (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i)).choose_spec.1.2.1

lemma absolutelyContinuous_periodicBetaMeasure {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    periodicBetaMeasure β i ≪ volume := by
  rw [periodicBetaMeasure_def]
  split_ifs
  exact ((isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
    (isTopologicallyExactOn_periodicBetaComp hβ i)
    (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i)).choose_spec.1.2.2

lemma periodicBetaMeasure_compl_Ico {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    periodicBetaMeasure β i (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
  compl_Ico_measure_eq_zero_of_measurePreserving (measurable_periodicBetaComp β i)
    (periodicBetaComp_mem_Ico β i) (measurePreserving_periodicBetaComp hβ i)

/-- Uniqueness characterization of `periodicBetaMeasure β i` as the sole ACIP of
`periodicBetaComp β i`. -/
theorem eq_periodicBetaMeasure_iff {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j)
    (i : Fin p) {μ : Measure ℝ} :
    μ = periodicBetaMeasure β i ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving (periodicBetaComp β i) μ μ ∧ μ ≪ volume := by
  refine ⟨?_, fun ⟨hprob, hmp, hac⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isProbabilityMeasure_periodicBetaMeasure hβ i,
      measurePreserving_periodicBetaComp hβ i, absolutelyContinuous_periodicBetaMeasure hβ i⟩
  · rw [periodicBetaMeasure_def]
    split_ifs
    exact ((isPiecewiseSlopeWith_periodicBetaComp hβ i).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_periodicBetaComp hβ i)
      (measurable_periodicBetaComp β i) (periodicBetaComp_mem_Ico β i)).choose_spec.2
      μ ⟨hprob, hmp, hac⟩

/-- The unique absolutely continuous invariant probability measure `betaCompMeasure β₁ β₂` of
`betaComp β₁ β₂` on $\mathbb{R}$ when $1 < \beta_1$ and $1 < \beta_2$, and `0` otherwise. -/
noncomputable def betaCompMeasure (β₁ β₂ : ℝ) : Measure ℝ :=
  if hβ : 1 < β₁ ∧ 1 < β₂ then
    ((isPiecewiseSlopeWith_betaMap hβ.1).comp
      (isPiecewiseSlopeWith_betaMap hβ.2)).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_betaComp hβ.1 hβ.2)
      (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂) |>.choose
  else 0

lemma betaCompMeasure_def (β₁ β₂ : ℝ) :
    betaCompMeasure β₁ β₂ =
      if hβ : 1 < β₁ ∧ 1 < β₂ then
        ((isPiecewiseSlopeWith_betaMap hβ.1).comp
          (isPiecewiseSlopeWith_betaMap hβ.2)).choose_spec.choose_spec.existsUnique_acip
          (isTopologicallyExactOn_betaComp hβ.1 hβ.2)
          (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂) |>.choose
      else 0 := rfl

lemma isProbabilityMeasure_betaCompMeasure {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    IsProbabilityMeasure (betaCompMeasure β₁ β₂) := by
  rw [betaCompMeasure_def]
  split_ifs with h
  · exact (((isPiecewiseSlopeWith_betaMap h₁).comp
      (isPiecewiseSlopeWith_betaMap h₂)).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_betaComp h₁ h₂)
      (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂)).choose_spec.1.1
  · exact absurd ⟨h₁, h₂⟩ h

lemma measurePreserving_betaComp_betaCompMeasure {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    MeasurePreserving (betaComp β₁ β₂) (betaCompMeasure β₁ β₂) (betaCompMeasure β₁ β₂) := by
  rw [betaCompMeasure_def]
  split_ifs with h
  · exact (((isPiecewiseSlopeWith_betaMap h₁).comp
      (isPiecewiseSlopeWith_betaMap h₂)).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_betaComp h₁ h₂)
      (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂)).choose_spec.1.2.1
  · exact absurd ⟨h₁, h₂⟩ h

lemma absolutelyContinuous_betaCompMeasure {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    betaCompMeasure β₁ β₂ ≪ volume := by
  rw [betaCompMeasure_def]
  split_ifs with h
  · exact (((isPiecewiseSlopeWith_betaMap h₁).comp
      (isPiecewiseSlopeWith_betaMap h₂)).choose_spec.choose_spec.existsUnique_acip
      (isTopologicallyExactOn_betaComp h₁ h₂)
      (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂)).choose_spec.1.2.2
  · exact absurd ⟨h₁, h₂⟩ h

lemma betaCompMeasure_compl_Ico {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    betaCompMeasure β₁ β₂ (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
  compl_Ico_measure_eq_zero_of_measurePreserving (measurable_betaComp β₁ β₂)
    (betaComp_mem_Ico β₁ β₂) (measurePreserving_betaComp_betaCompMeasure h₁ h₂)

/-- Uniqueness characterization of `betaCompMeasure β₁ β₂` as the sole ACIP of `betaComp β₁ β₂`. -/
theorem eq_betaCompMeasure_iff {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) {μ : Measure ℝ} :
    μ = betaCompMeasure β₁ β₂ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving (betaComp β₁ β₂) μ μ ∧ μ ≪ volume := by
  refine ⟨?_, fun ⟨hprob, hmp, hac⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isProbabilityMeasure_betaCompMeasure h₁ h₂,
      measurePreserving_betaComp_betaCompMeasure h₁ h₂,
      absolutelyContinuous_betaCompMeasure h₁ h₂⟩
  · rw [betaCompMeasure_def]
    split_ifs with h
    · exact (((isPiecewiseSlopeWith_betaMap h₁).comp
        (isPiecewiseSlopeWith_betaMap h₂)).choose_spec.choose_spec.existsUnique_acip
        (isTopologicallyExactOn_betaComp h₁ h₂)
        (measurable_betaComp β₁ β₂) (betaComp_mem_Ico β₁ β₂)).choose_spec.2 μ ⟨hprob, hmp, hac⟩
    · exact absurd ⟨h₁, h₂⟩ h

private lemma parryMeasure_ac_volume {β : ℝ} (_hβ : 1 < β) : parryMeasure β ≪ volume := by
  rw [parryMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

@[simp]
lemma periodicBetaMeasure_one {β : ℝ} (hβ : 1 < β) :
    periodicBetaMeasure ![β] 0 = parryMeasure β := by
  have hβ_vec : ∀ j : Fin 1, 1 < ![β] j := fun j ↦ by fin_cases j; exact hβ
  refine ((eq_periodicBetaMeasure_iff hβ_vec 0 (μ := parryMeasure β)).mpr ⟨?_, ?_, ?_⟩).symm
  · exact isProbabilityMeasure_parryMeasure hβ
  · simpa only [periodicBetaComp_one] using measurePreserving_betaMap_parryMeasure hβ
  · exact parryMeasure_ac_volume hβ

@[simp]
lemma periodicBetaMeasure_two_zero {β₀ β₁ : ℝ} (h₀ : 1 < β₀) (h₁ : 1 < β₁) :
    periodicBetaMeasure ![β₀, β₁] 0 = betaCompMeasure β₁ β₀ := by
  have hβ_vec : ∀ j : Fin 2, 1 < ![β₀, β₁] j := fun j ↦ by fin_cases j <;> assumption
  have _ := isProbabilityMeasure_betaCompMeasure h₁ h₀
  refine ((eq_periodicBetaMeasure_iff hβ_vec 0 (μ := betaCompMeasure β₁ β₀)).mpr
    ⟨inferInstance, ?_, absolutelyContinuous_betaCompMeasure h₁ h₀⟩).symm
  simpa only [periodicBetaComp_two_zero] using measurePreserving_betaComp_betaCompMeasure h₁ h₀

@[simp]
lemma periodicBetaMeasure_two_one {β₀ β₁ : ℝ} (h₀ : 1 < β₀) (h₁ : 1 < β₁) :
    periodicBetaMeasure ![β₀, β₁] 1 = betaCompMeasure β₀ β₁ := by
  have hβ_vec : ∀ j : Fin 2, 1 < ![β₀, β₁] j := fun j ↦ by fin_cases j <;> assumption
  have _ := isProbabilityMeasure_betaCompMeasure h₀ h₁
  refine ((eq_periodicBetaMeasure_iff hβ_vec 1 (μ := betaCompMeasure β₀ β₁)).mpr
    ⟨inferInstance, ?_, absolutelyContinuous_betaCompMeasure h₀ h₁⟩).symm
  simpa only [periodicBetaComp_two_one] using measurePreserving_betaComp_betaCompMeasure h₀ h₁

/-- Level pushforward relation: `(betaMap (β i))_* (periodicBetaMeasure β i) =
periodicBetaMeasure β ((i + 1) mod p)`. -/
theorem map_betaMap_periodicBetaMeasure {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) (i : Fin p) :
    (periodicBetaMeasure β i).map (betaMap (β i)) =
      periodicBetaMeasure β ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
  let i' : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  let ν : Measure ℝ := (periodicBetaMeasure β i).map (betaMap (β i))
  have _ := isProbabilityMeasure_periodicBetaMeasure hβ i
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_betaMap (β i)).aemeasurable).mpr
      (isProbabilityMeasure_periodicBetaMeasure hβ i)
  have hν_ac : ν ≪ volume := (isPiecewiseSlopeWith_betaMap (hβ i)).absolutelyContinuous_map
    (absolutelyContinuous_periodicBetaMeasure hβ i) (periodicBetaMeasure_compl_Ico hβ i)
  have hν_mp : MeasurePreserving (periodicBetaComp β i') ν ν := by
    refine ⟨measurable_periodicBetaComp β i', ?_⟩
    dsimp only [ν]
    rw [Measure.map_map (measurable_periodicBetaComp β i') (measurable_betaMap (β i)),
      show periodicBetaComp β i' ∘ betaMap (β i) = betaMap (β i) ∘ periodicBetaComp β i from
        funext (periodicBetaComp_succ_comp_betaMap β i),
      ← Measure.map_map (measurable_betaMap (β i)) (measurable_periodicBetaComp β i),
      (measurePreserving_periodicBetaComp hβ i).map_eq]
  exact (eq_periodicBetaMeasure_iff hβ i').mpr ⟨hν_prob, hν_mp, hν_ac⟩

/-- Two-base level pushforward: `(betaMap β₁)_* (betaCompMeasure β₂ β₁) = betaCompMeasure β₁ β₂`. -/
theorem map_betaMap_betaCompMeasure {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    (betaCompMeasure β₂ β₁).map (betaMap β₁) = betaCompMeasure β₁ β₂ := by
  have hβ : ∀ j : Fin 2, 1 < ![β₁, β₂] j := fun j ↦ by fin_cases j <;> assumption
  simpa [periodicBetaMeasure_two_zero h₁ h₂, periodicBetaMeasure_two_one h₁ h₂] using
    map_betaMap_periodicBetaMeasure hβ 0

/-- Fibre-averaged invariant probability measure $\mu_{\boldsymbol{\beta}} = \frac{1}{p}
\sum_{i=0}^{p-1} \delta_i \otimes \mu_{\boldsymbol{\beta}, i}$ on
`Fin p × ℝ` for the $p$-periodic alternate-base transformation. -/
noncomputable def alternateBaseMeasure {p : ℕ} [NeZero p] (β : Fin p → ℝ) :
    Measure (Fin p × ℝ) :=
  (p : ℝ≥0∞)⁻¹ • ∑ i : Fin p, (Measure.dirac i).prod (periodicBetaMeasure β i)

lemma alternateBaseMeasure_def {p : ℕ} [NeZero p] (β : Fin p → ℝ) :
    alternateBaseMeasure β =
      (p : ℝ≥0∞)⁻¹ • ∑ i : Fin p, (Measure.dirac i).prod (periodicBetaMeasure β i) := rfl

lemma isProbabilityMeasure_alternateBaseMeasure {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) :
    IsProbabilityMeasure (alternateBaseMeasure β) := by
  have _ : ∀ i : Fin p, IsProbabilityMeasure (periodicBetaMeasure β i) :=
    isProbabilityMeasure_periodicBetaMeasure hβ
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  refine ⟨?_⟩
  rw [alternateBaseMeasure_def, smul_apply, ← Measure.sum_coe_finset,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, ← univ_prod_univ]
  have hterm : ∀ i : Fin p, ((Measure.dirac i).prod (periodicBetaMeasure β i))
      (univ ×ˢ univ) = 1 := fun i ↦ by
    rw [Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), Pi.one_apply, measure_univ, mul_one]
  rw [Finset.univ_eq_attach, Finset.sum_attach Finset.univ (fun i ↦
    ((Measure.dirac i).prod (periodicBetaMeasure β i)) (univ ×ˢ univ))]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul, ENNReal.inv_mul_cancel hp0 hp_top]

/-- `alternateBaseMap β` preserves `alternateBaseMeasure β` whenever all $\beta_j > 1$. -/
theorem measurePreserving_alternateBaseMap {p : ℕ} [NeZero p] {β : Fin p → ℝ}
    (hβ : ∀ j, 1 < β j) :
    MeasurePreserving (alternateBaseMap β) (alternateBaseMeasure β) (alternateBaseMeasure β) := by
  have _ : ∀ i : Fin p, IsProbabilityMeasure (periodicBetaMeasure β i) :=
    isProbabilityMeasure_periodicBetaMeasure hβ
  have hmeas := measurable_alternateBaseMap β
  refine ⟨hmeas, ?_⟩
  rw [alternateBaseMeasure_def, Measure.map_smul,
    Measure.map_finset_sum' (hmeas.aemeasurable)]
  · congr 1
    have hterm : ∀ i : Fin p,
        ((Measure.dirac i).prod (periodicBetaMeasure β i)).map (alternateBaseMap β) =
          (Measure.dirac ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩).prod
            (periodicBetaMeasure β ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩) := by
      intro i
      ext s hs
      rw [Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas),
        Measure.prod_apply hs, lintegral_dirac, lintegral_dirac,
        ← map_betaMap_periodicBetaMeasure hβ i, Measure.map_apply (measurable_betaMap (β i))
        (measurable_prodMk_left hs)]
      rfl
    simp_rw [hterm]
    let e : Fin p ≃ Fin p :=
      { toFun := fun i ↦ ⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        invFun := fun j ↦ ⟨(j.val + p - 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        left_inv := fun i ↦ Fin.ext (by
          dsimp only
          have hp := NeZero.pos p
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with h | h
          · have hi1 : (i.val + 1) % p = 0 := by rw [← Nat.succ_eq_add_one, h, Nat.mod_self]
            rw [hi1, zero_add, show (p - 1) % p = p - 1 from Nat.mod_eq_of_lt (by omega)]
            omega
          · have hi1 : (i.val + 1) % p = i.val + 1 := Nat.mod_eq_of_lt h
            rw [hi1, show i.val + 1 + p - 1 = i.val + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.isLt])
        right_inv := fun j ↦ Fin.ext (by
          dsimp only
          have hp := NeZero.pos p
          rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
          · rw [hj0, zero_add, show (p - 1) % p = p - 1 from Nat.mod_eq_of_lt (by omega),
              show p - 1 + 1 = p by omega, Nat.mod_self]
          · have hj1 : (j.val + p - 1) % p = j.val - 1 := by
              rw [show j.val + p - 1 = (j.val - 1) + p by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hj1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]) }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · exact hmeas.aemeasurable

private lemma dirac_prod_absolutelyContinuous_count_prod_volume {p : ℕ} (i : Fin p)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    (Measure.dirac i).prod μ ≪ Measure.count.prod volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [Measure.prod_apply hs, lintegral_dirac]
  have hzero' : ∫⁻ j, volume (Prod.mk j ⁻¹' s) ∂Measure.count = 0 := by
    rwa [← Measure.prod_apply hs]
  rw [lintegral_count] at hzero'
  have hi0 : volume (Prod.mk i ⁻¹' s) = 0 :=
    (tsum_eq_zero_iff.mp hzero') i
  exact hμ hi0

/-- Uniqueness characterization of `alternateBaseMeasure β` as the sole
$K_{\boldsymbol{\beta}}$-invariant probability measure on `Fin p × ℝ` absolutely continuous with
respect to `Measure.count.prod volume`. -/
theorem eq_alternateBaseMeasure_iff {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j)
    {ν : Measure (Fin p × ℝ)} :
    ν = alternateBaseMeasure β ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving (alternateBaseMap β) ν ν ∧
        ν ≪ Measure.count.prod volume := by
  refine ⟨?_, fun ⟨hν_prob, hν_mp, hν_ac⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨isProbabilityMeasure_alternateBaseMeasure hβ,
      measurePreserving_alternateBaseMap hβ, ?_⟩
    rw [alternateBaseMeasure_def]
    refine (Measure.AbsolutelyContinuous.smul_left ?_ _)
    have _ : ∀ i : Fin p, IsProbabilityMeasure (periodicBetaMeasure β i) :=
      isProbabilityMeasure_periodicBetaMeasure hβ
    have hsum_ac : ∀ s : Finset (Fin p),
        (∑ i ∈ s, (Measure.dirac i).prod (periodicBetaMeasure β i)) ≪
          Measure.count.prod volume := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact Measure.AbsolutelyContinuous.add_left_iff.mpr
          ⟨dirac_prod_absolutelyContinuous_count_prod_volume i
            (absolutelyContinuous_periodicBetaMeasure hβ i), ih⟩
    exact hsum_ac Finset.univ
  · have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
    have hrot : ∀ i : Fin p,
        ν ({⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩} ×ˢ univ) = ν ({i} ×ˢ univ) := by
      intro i
      have hpre : alternateBaseMap β ⁻¹'
          ({⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩} ×ˢ univ) = ({i} ×ˢ univ) := by
        ext ⟨j, x⟩
        simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true,
          alternateBaseMap_def, Fin.ext_iff]
        have hp := NeZero.pos p
        constructor <;> intro h
        · have h1 : ∀ a : Fin p, (a.val + 1) % p + p - 1 = a.val + p ∨
              ((a.val + 1) % p = 0 ∧ a.val = p - 1) := fun a ↦ by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt a.isLt) with ha | ha
            · right; exact ⟨by rw [← Nat.succ_eq_add_one, ha, Nat.mod_self], by omega⟩
            · left; rw [Nat.mod_eq_of_lt ha]; omega
          rcases h1 j with hj | ⟨_, hj⟩ <;> rcases h1 i with hi | ⟨_, hi⟩ <;> omega
        · rw [h]
      have hmap_ev := congr_arg (fun μ : Measure (Fin p × ℝ) ↦
        μ ({⟨(i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩} ×ˢ univ)) hν_mp.map_eq
      rw [Measure.map_apply hν_mp.measurable
        ((measurableSet_singleton _).prod MeasurableSet.univ), hpre] at hmap_ev
      exact hmap_ev.symm
    have hrot_add : ∀ k : ℕ, ∀ i : Fin p,
        ν ({⟨(i.val + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩} ×ˢ univ) = ν ({i} ×ˢ univ) := by
      intro k
      induction k with
      | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
      | succ k ih =>
        intro i
        have hstep := hrot ⟨(i.val + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩
        have hidx : (⟨((i.val + k) % p + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) =
            ⟨(i.val + (k + 1)) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
          ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p), ← Nat.add_mod,
            add_assoc]
        rw [hidx] at hstep
        exact hstep.trans (ih i)
    have hfibre_eq : ∀ i j : Fin p, ν ({i} ×ˢ univ) = ν ({j} ×ˢ univ) := by
      intro i j
      have : ∃ k : ℕ, (i.val + k) % p = j.val := by
        refine ⟨(p - i.val % p + j.val) % p, ?_⟩
        have hp := NeZero.pos p
        have hml := Nat.mod_le i.val p
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p), ← Nat.add_mod,
          show i.val + (p - i.val % p + j.val) = (p - i.val % p + i.val) + j.val by omega,
          show p - i.val % p + i.val = p * (1 + i.val / p) by
            have hdiv := Nat.div_add_mod i.val p; rw [mul_add, mul_one]; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      obtain ⟨k, hk⟩ := this
      have hrot_k := hrot_add k i
      rw [show (⟨(i.val + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = j from Fin.ext hk]
        at hrot_k
      exact hrot_k.symm
    have hfibre_mass : ∀ i : Fin p, ν ({i} ×ˢ univ) = (p : ℝ≥0∞)⁻¹ := by
      intro i
      have huniv : (univ : Set (Fin p × ℝ)) =
          ⋃ j ∈ (Finset.univ : Finset (Fin p)), ({j} ×ˢ univ) := by
        ext ⟨j, x⟩; simp
      have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)))
          (fun j : Fin p ↦ ({j} ×ˢ univ : Set (Fin p × ℝ))) := fun j₁ _ j₂ _ hj ↦
        disjoint_left.mpr fun ⟨k, _⟩ h₁ h₂ ↦ hj (h₁.1.symm.trans h₂.1)
      have hsum : (1 : ℝ≥0∞) = ∑ j : Fin p, ν ({j} ×ˢ univ) := by
        calc (1 : ℝ≥0∞) = ν univ := hν_prob.measure_univ.symm
          _ = ν (⋃ j ∈ (Finset.univ : Finset (Fin p)), ({j} ×ˢ univ)) := by rw [huniv]
          _ = ∑ j : Fin p, ν ({j} ×ˢ univ) := measure_biUnion_finset hdisj
              (fun j _ ↦ (measurableSet_singleton j).prod MeasurableSet.univ)
      have hsum' : (1 : ℝ≥0∞) = (p : ℝ≥0∞) * ν ({i} ×ˢ univ) := by
        rw [hsum, Finset.sum_congr rfl fun j _ ↦ hfibre_eq j i, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ν ({i} ×ˢ univ) = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * ν ({i} ×ˢ univ)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hp_top, one_mul]
        _ = (p : ℝ≥0∞)⁻¹ := by rw [← hsum', mul_one]
    have hcomp_acip : ∀ i : Fin p,
        (p : ℝ≥0∞) • (Measure.map Prod.snd (ν.restrict ({i} ×ˢ univ))) =
          periodicBetaMeasure β i := by
      intro i
      let μi : Measure ℝ := (p : ℝ≥0∞) • (Measure.map Prod.snd (ν.restrict ({i} ×ˢ univ)))
      have hμi_prob : IsProbabilityMeasure μi := ⟨by
        rw [smul_apply, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, univ_inter, hfibre_mass i, smul_eq_mul,
          ENNReal.mul_inv_cancel hp0 hp_top]⟩
      have hμi_ac : μi ≪ volume := by
        refine Measure.AbsolutelyContinuous.smul_left ?_ _
        refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
        rw [Measure.map_apply measurable_snd hA,
          Measure.restrict_apply (hA.preimage measurable_snd)]
        refine hν_ac ?_
        have hinter : Prod.snd ⁻¹' A ∩ ({i} ×ˢ univ) = ({i} ×ˢ A) := by
          ext ⟨j, x⟩; simp [and_comm]
        rw [hinter, Measure.prod_prod, hvol, mul_zero]
      have hμi_mp : MeasurePreserving (periodicBetaComp β i) μi μi := by
        refine ⟨measurable_periodicBetaComp β i, ?_⟩
        ext A hA
        have hpre_prod : ((alternateBaseMap β)^[p]) ⁻¹' ({i} ×ˢ A) =
            {i} ×ˢ (periodicBetaComp β i ⁻¹' A) := by
          ext ⟨j, x⟩
          simp only [mem_preimage, mem_prod, mem_singleton_iff]
          constructor
          · rintro ⟨hj, hx⟩
            have hj1 : ((alternateBaseMap β)^[p] (j, x)).1 =
                ⟨(j.val + p) % p, Nat.mod_lt _ (NeZero.pos p)⟩ :=
              iterate_alternateBaseMap_eq β p j x
            rw [hj] at hj1
            have hji : j = i := Fin.ext (by
              have := congrArg Fin.val hj1
              simpa [Nat.mod_eq_of_lt j.isLt] using this.symm)
            subst hji
            exact ⟨rfl, hx⟩
          · rintro ⟨rfl, hx⟩
            rw [iterate_period_alternateBaseMap]
            exact ⟨rfl, hx⟩
        have hνp_mp := hν_mp.iterate p
        have hmap_eq : ν ({i} ×ˢ (periodicBetaComp β i ⁻¹' A)) = ν ({i} ×ˢ A) := by
          rw [← hpre_prod, ← Measure.map_apply (hν_mp.measurable.iterate p)
            ((measurableSet_singleton i).prod hA), hνp_mp.map_eq]
        have heval : ∀ B : Set ℝ, MeasurableSet B →
            μi B = (p : ℝ≥0∞) * ν ({i} ×ˢ B) := fun B hB ↦ by
          dsimp only [μi]
          rw [smul_apply, Measure.map_apply measurable_snd hB,
            Measure.restrict_apply (hB.preimage measurable_snd), smul_eq_mul]
          congr 2
          ext ⟨j, x⟩; simp [and_comm]
        rw [Measure.map_apply (measurable_periodicBetaComp β i) hA,
          heval _ (hA.preimage (measurable_periodicBetaComp β i)), heval _ hA, hmap_eq]
      exact (eq_periodicBetaMeasure_iff hβ i).mpr ⟨hμi_prob, hμi_mp, hμi_ac⟩
    ext s hs
    have hsplit : ν s = ∑ i : Fin p, ν (s ∩ ({i} ×ˢ univ)) := by
      have hunion : s = ⋃ i ∈ (Finset.univ : Finset (Fin p)), (s ∩ ({i} ×ˢ univ)) := by
        ext ⟨j, x⟩; simp
      have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)))
          (fun i : Fin p ↦ s ∩ ({i} ×ˢ univ)) := fun j₁ _ j₂ _ hj ↦
        disjoint_left.mpr fun ⟨k, _⟩ h₁ h₂ ↦ hj (h₁.2.1.symm.trans h₂.2.1)
      conv_lhs => rw [hunion]
      exact measure_biUnion_finset hdisj
        (fun i _ ↦ hs.inter ((measurableSet_singleton i).prod MeasurableSet.univ))
    have hrhs : alternateBaseMeasure β s =
        (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, periodicBetaMeasure β i (Prod.mk i ⁻¹' s) := by
      have _ : ∀ i : Fin p, IsProbabilityMeasure (periodicBetaMeasure β i) :=
        isProbabilityMeasure_periodicBetaMeasure hβ
      rw [alternateBaseMeasure_def, smul_apply, ← Measure.sum_coe_finset,
        Measure.sum_apply _ hs, tsum_fintype, smul_eq_mul]
      congr 1
      rw [Finset.univ_eq_attach, Finset.sum_attach Finset.univ
        (fun i ↦ ((Measure.dirac i).prod (periodicBetaMeasure β i)) s)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.prod_apply hs, lintegral_dirac]
    have hterm_eq : ∀ i : Fin p,
        ν (s ∩ ({i} ×ˢ univ)) = (p : ℝ≥0∞)⁻¹ * periodicBetaMeasure β i (Prod.mk i ⁻¹' s) := by
      intro i
      rw [← hcomp_acip i, smul_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hs),
        Measure.restrict_apply ((measurable_prodMk_left hs).preimage measurable_snd), smul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel hp0 hp_top, one_mul]
      congr 1
      ext ⟨j, x⟩
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
      exact ⟨fun ⟨hjs, rfl⟩ ↦ ⟨hjs, rfl⟩, fun ⟨hjs, rfl⟩ ↦ ⟨hjs, rfl⟩⟩
    rw [hsplit, hrhs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i

/-- The $2$-periodic alternate-base transformation on `Fin 2 × ℝ` associated with `(β₁, β₂)`. -/
noncomputable def pairAlternateBaseMap (β₁ β₂ : ℝ) : Fin 2 × ℝ → Fin 2 × ℝ :=
  alternateBaseMap ![β₁, β₂]

lemma pairAlternateBaseMap_def (β₁ β₂ : ℝ) :
    pairAlternateBaseMap β₁ β₂ = alternateBaseMap ![β₁, β₂] := rfl

/-- The fibre-averaged invariant probability measure on `Fin 2 × ℝ` associated with `(β₁, β₂)`. -/
noncomputable def pairAlternateBaseMeasure (β₁ β₂ : ℝ) : Measure (Fin 2 × ℝ) :=
  alternateBaseMeasure ![β₁, β₂]

lemma pairAlternateBaseMeasure_def (β₁ β₂ : ℝ) :
    pairAlternateBaseMeasure β₁ β₂ = alternateBaseMeasure ![β₁, β₂] := rfl

lemma isProbabilityMeasure_pairAlternateBaseMeasure {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    IsProbabilityMeasure (pairAlternateBaseMeasure β₁ β₂) :=
  isProbabilityMeasure_alternateBaseMeasure (fun j ↦ by fin_cases j <;> assumption)

lemma measurePreserving_pairAlternateBaseMap {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂) :
    MeasurePreserving (pairAlternateBaseMap β₁ β₂)
      (pairAlternateBaseMeasure β₁ β₂) (pairAlternateBaseMeasure β₁ β₂) :=
  measurePreserving_alternateBaseMap (fun j ↦ by fin_cases j <;> assumption)

/-- Uniqueness characterization of `pairAlternateBaseMeasure β₁ β₂` as the sole
`pairAlternateBaseMap β₁ β₂`-invariant ACIP wrt `Measure.count.prod volume`. -/
theorem eq_pairAlternateBaseMeasure_iff {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂)
    {ν : Measure (Fin 2 × ℝ)} :
    ν = pairAlternateBaseMeasure β₁ β₂ ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving (pairAlternateBaseMap β₁ β₂) ν ν ∧
        ν ≪ Measure.count.prod volume :=
  eq_alternateBaseMeasure_iff (fun j ↦ by fin_cases j <;> assumption)

/-- Explicit evaluation of `alternateBaseMeasure β` on a disjoint union of fibre slices
$\bigcup_{i : \mathrm{Fin}\, p} (\{i\} \times A_i)$. -/
theorem alternateBaseMeasure_biUnion_sing {p : ℕ} [NeZero p] (β : Fin p → ℝ)
    {A : Fin p → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    alternateBaseMeasure β (⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ A i) =
      (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, periodicBetaMeasure β i (A i) := by
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)))
      (fun i : Fin p ↦ ({i} : Set (Fin p)) ×ˢ A i) := fun i _ j _ hij ↦
    disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hij (h₁.1.symm.trans h₂.1)
  have huniv_eq : (⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ A i) =
      ⋃ i ∈ (Finset.univ : Finset (Fin p)), ({i} : Set (Fin p)) ×ˢ A i := by
    simp only [Finset.mem_univ, iUnion_true]
  rw [huniv_eq, measure_biUnion_finset hdisj (fun i _ ↦ (measurableSet_singleton i).prod (hA i)),
    alternateBaseMeasure_def]
  simp only [smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  have hsum_term : ∀ i : Fin p,
      ((∑ j : Fin p, (Measure.dirac j).prod (periodicBetaMeasure β j))
        (({i} : Set (Fin p)) ×ˢ A i)) = periodicBetaMeasure β i (A i) := fun i ↦ by
    have hsfinite : ∀ j : Fin p, SFinite (periodicBetaMeasure β j) := fun j ↦ by
      rw [periodicBetaMeasure_def]
      split_ifs with h
      · have _ : IsProbabilityMeasure
          ((isPiecewiseSlopeWith_periodicBetaComp h j).choose_spec.choose_spec.existsUnique_acip
            (isTopologicallyExactOn_periodicBetaComp h j)
            (measurable_periodicBetaComp β j) (periodicBetaComp_mem_Ico β j) |>.choose) :=
          ((isPiecewiseSlopeWith_periodicBetaComp h j).choose_spec.choose_spec.existsUnique_acip
            (isTopologicallyExactOn_periodicBetaComp h j)
            (measurable_periodicBetaComp β j) (periodicBetaComp_mem_Ico β j)).choose_spec.1.1
        infer_instance
      · infer_instance
    rw [← Measure.sum_coe_finset,
      Measure.sum_apply _ ((measurableSet_singleton i).prod (hA i)),
      tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_attach Finset.univ (fun j ↦
        ((Measure.dirac j).prod (periodicBetaMeasure β j)) ({i} ×ˢ A i)),
      Finset.sum_eq_single i (fun j _ hj ↦ by
        have _ := hsfinite j
        rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton i),
          indicator_of_notMem (mem_singleton_iff.not.mpr hj), zero_mul])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
    have _ := hsfinite i
    rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton i),
      indicator_of_mem (mem_singleton i), Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ hsum_term i

/-- Explicit fibre evaluation of `pairAlternateBaseMeasure β₁ β₂` on
`({0} ×ˢ A₀) ∪ ({1} ×ˢ A₁)`. -/
theorem pairAlternateBaseMeasure_union_sing {β₁ β₂ : ℝ} (h₁ : 1 < β₁) (h₂ : 1 < β₂)
    {A₀ A₁ : Set ℝ} (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) :
    pairAlternateBaseMeasure β₁ β₂ (({0} ×ˢ A₀) ∪ ({1} ×ˢ A₁)) =
      (1 / 2 : ℝ≥0∞) * betaCompMeasure β₂ β₁ A₀ +
        (1 / 2 : ℝ≥0∞) * betaCompMeasure β₁ β₂ A₁ := by
  let A : Fin 2 → Set ℝ := ![A₀, A₁]
  have hA : ∀ i : Fin 2, MeasurableSet (A i) := fun i ↦ by fin_cases i <;> assumption
  have hunion : ({(0 : Fin 2)} ×ˢ A₀) ∪ ({(1 : Fin 2)} ×ˢ A₁) =
      ⋃ i : Fin 2, ({i} : Set (Fin 2)) ×ˢ A i := by
    ext ⟨j, x⟩
    fin_cases j <;> simp [A]
  rw [pairAlternateBaseMeasure_def, hunion, alternateBaseMeasure_biUnion_sing _ hA,
    Fin.sum_univ_two, periodicBetaMeasure_two_zero h₁ h₂, periodicBetaMeasure_two_one h₁ h₂,
    Nat.cast_ofNat, one_div, mul_add]
  rfl

/-- Characterization of equality of two pair alternate-base measures as simultaneous equality of
both cyclic composition measures. -/
@[simp, grind =]
theorem pairAlternateBaseMeasure_eq_iff {β₁ β₂ β₃ β₄ : ℝ}
    (h₁ : 1 < β₁) (h₂ : 1 < β₂) (h₃ : 1 < β₃) (h₄ : 1 < β₄) :
    pairAlternateBaseMeasure β₁ β₂ = pairAlternateBaseMeasure β₃ β₄ ↔
      betaCompMeasure β₂ β₁ = betaCompMeasure β₄ β₃ ∧
        betaCompMeasure β₁ β₂ = betaCompMeasure β₃ β₄ := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · ext A hA
    have h_ev := congr_arg (fun μ : Measure (Fin 2 × ℝ) ↦ μ (({0} ×ˢ A) ∪ ({1} ×ˢ ∅))) heq
    rw [pairAlternateBaseMeasure_union_sing h₁ h₂ hA MeasurableSet.empty,
      pairAlternateBaseMeasure_union_sing h₃ h₄ hA MeasurableSet.empty] at h_ev
    simp only [measure_empty, mul_zero, add_zero] at h_ev
    have h20 : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
    have h2t : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
    exact (ENNReal.mul_right_inj h20 h2t).mp h_ev
  · ext A hA
    have h_ev := congr_arg (fun μ : Measure (Fin 2 × ℝ) ↦ μ (({0} ×ˢ ∅) ∪ ({1} ×ˢ A))) heq
    rw [pairAlternateBaseMeasure_union_sing h₁ h₂ MeasurableSet.empty hA,
      pairAlternateBaseMeasure_union_sing h₃ h₄ MeasurableSet.empty hA] at h_ev
    simp only [measure_empty, mul_zero, zero_add] at h_ev
    have h20 : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
    have h2t : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
    exact (ENNReal.mul_right_inj h20 h2t).mp h_ev
  · rw [pairAlternateBaseMeasure_def, pairAlternateBaseMeasure_def,
      alternateBaseMeasure_def, alternateBaseMeasure_def]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, periodicBetaMeasure_two_zero h₁ h₂,
      periodicBetaMeasure_two_one h₁ h₂, periodicBetaMeasure_two_zero h₃ h₄,
      periodicBetaMeasure_two_one h₃ h₄, h0, h1]

end AlternateBaseMapsAndMeasures

end Dynamics
