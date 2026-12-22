module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.WithTop

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Trade-Off Invariance Principle for Regularized Functionals

This module develops the Trade-Off Invariance Principle of Fornasier, Klemenc, and Scagliotti
(2026) for anchored regularized functionals
$$H_\alpha(u) = F(u) + \sum_{j \in \iota} \alpha_j G_j(u), \qquad \alpha \in (0, +\infty)^\iota,$$
where $U$ is an arbitrary nonempty type and $F, G_j : U \to \mathbb{R} \cup \{+\infty\}$ have
jointly nonempty effective domain.

## Main declarations

- Extended-real arithmetic & anchored functionals: `Multiobjective.posSMulWithTop`,
  `Multiobjective.withTopToEReal`, `Multiobjective.erealMulPosOrderIso`,
  `Multiobjective.tendsto_ereal_mul_pos_iff`, `Multiobjective.tendsto_withTopToEReal_coe_iff`,
  `Multiobjective.anchoredDomain`, `Multiobjective.anchoredObj`,
  `Multiobjective.anchoredValueFun`, `Multiobjective.anchoredMinimizers`,
  `Multiobjective.IsAnchoredMinSeq`, `Multiobjective.posOrthantSet`.
- One-parameter Trade-Off Invariance: `Multiobjective.countable_exceptional_one_param`.
- Multi-parameter Trade-Off Invariance: `Multiobjective.volume_exceptional_multi_param`.
- Sharpness witness: `Multiobjective.exists_nonunique_minimizer_tradeoff_at_one`.

## References

* Jona Klemenc, Alessandro Scagliotti, *Trade-off invariance for weighted scalarizations in
  multi-objective optimization*, arXiv:2606.24493 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped Topology ENNReal MeasureTheory
open Set Filter MeasureTheory

/-! ### Extended-real positive scaling and embedding -/

section ExtendedReal

/-- Scalar multiplication `c * x` on `WithTop ℝ` intended for `c > 0`, using the convention
`⊤ ↦ ⊤` for all `c : ℝ` (so that `anchoredObj` stays `⊤` outside `anchoredDomain`) and sending
`(r : WithTop ℝ)` to `((c * r : ℝ) : WithTop ℝ)`. -/
@[expose] def posSMulWithTop (c : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (r : ℝ) => ((c * r : ℝ) : WithTop ℝ)

/-- Definitional lemma for `posSMulWithTop`. -/
theorem posSMulWithTop_def (c : ℝ) (x : WithTop ℝ) :
    posSMulWithTop c x = match x with | ⊤ => ⊤ | (r : ℝ) => ((c * r : ℝ) : WithTop ℝ) := rfl

@[simp]
theorem posSMulWithTop_top (c : ℝ) : posSMulWithTop c ⊤ = ⊤ := rfl

@[simp]
theorem posSMulWithTop_coe (c r : ℝ) :
    posSMulWithTop c (r : WithTop ℝ) = ((c * r : ℝ) : WithTop ℝ) := rfl

@[simp]
theorem posSMulWithTop_one (x : WithTop ℝ) : posSMulWithTop 1 x = x := by
  cases x <;> simp

theorem posSMulWithTop_mul (a b : ℝ) (x : WithTop ℝ) :
    posSMulWithTop (a * b) x = posSMulWithTop a (posSMulWithTop b x) := by
  cases x with
  | top => rfl
  | coe r => simp [posSMulWithTop, mul_assoc]

theorem posSMulWithTop_add (c : ℝ) (x y : WithTop ℝ) :
    posSMulWithTop c (x + y) = posSMulWithTop c x + posSMulWithTop c y := by
  cases x with
  | top => cases y <;> rfl
  | coe a =>
    cases y with
    | top => rfl
    | coe b =>
      simp only [posSMulWithTop_coe, ← WithTop.coe_add, mul_add]

theorem posSMulWithTop_sum {κ : Type*} (s : Finset κ) (c : ℝ) (g : κ → WithTop ℝ) :
    posSMulWithTop c (∑ i ∈ s, g i) = ∑ i ∈ s, posSMulWithTop c (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posSMulWithTop]
  | insert a s ha ih => simp [Finset.sum_insert ha, posSMulWithTop_add, ih]

@[simp]
theorem posSMulWithTop_eq_top_iff {c : ℝ} {x : WithTop ℝ} :
    posSMulWithTop c x = ⊤ ↔ x = ⊤ := by
  cases x with
  | top => simp
  | coe r =>
    rw [posSMulWithTop_coe]
    exact iff_of_false WithTop.coe_ne_top WithTop.coe_ne_top

theorem posSMulWithTop_le_posSMulWithTop_iff {c : ℝ} (hc : 0 < c) {x y : WithTop ℝ} :
    posSMulWithTop c x ≤ posSMulWithTop c y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe a =>
      rw [posSMulWithTop_top, posSMulWithTop_coe]
      exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top _)) (not_le_of_gt (WithTop.coe_lt_top _))
  | coe a =>
    cases y with
    | top =>
      rw [posSMulWithTop_coe]
      exact iff_of_true le_top le_top
    | coe b =>
      rw [posSMulWithTop_coe, posSMulWithTop_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact mul_le_mul_iff_right₀ hc

/-- Order-preserving topological embedding of `WithTop ℝ` (`ℝ ∪ {+∞}`) into `EReal`
(`[-∞, +∞]`). -/
@[expose] noncomputable def withTopToEReal : WithTop ℝ → EReal
  | ⊤ => ⊤
  | (r : ℝ) => (r : EReal)

/-- Definitional lemma for `withTopToEReal`. -/
theorem withTopToEReal_def (x : WithTop ℝ) :
    withTopToEReal x = match x with | ⊤ => ⊤ | (r : ℝ) => (r : EReal) := rfl

@[simp]
theorem withTopToEReal_top : withTopToEReal ⊤ = ⊤ := rfl

@[simp]
theorem withTopToEReal_coe (r : ℝ) : withTopToEReal (r : WithTop ℝ) = (r : EReal) := rfl

@[simp]
theorem withTopToEReal_ne_bot (x : WithTop ℝ) : withTopToEReal x ≠ ⊥ := by
  cases x <;> simp

@[simp]
theorem withTopToEReal_eq_top_iff {x : WithTop ℝ} : withTopToEReal x = ⊤ ↔ x = ⊤ := by
  cases x <;> simp

@[simp]
theorem withTopToEReal_le_iff {x y : WithTop ℝ} :
    withTopToEReal x ≤ withTopToEReal y ↔ x ≤ y := by
  cases x <;> cases y <;> simp

@[simp]
theorem withTopToEReal_lt_iff {x y : WithTop ℝ} :
    withTopToEReal x < withTopToEReal y ↔ x < y := by
  cases x <;> cases y <;> simp

@[simp]
theorem withTopToEReal_inj {x y : WithTop ℝ} :
    withTopToEReal x = withTopToEReal y ↔ x = y := by
  cases x <;> cases y <;> simp

theorem withTopToEReal_add (x y : WithTop ℝ) :
    withTopToEReal (x + y) = withTopToEReal x + withTopToEReal y := by
  cases x with
  | top => cases y <;> rfl
  | coe a =>
    cases y with
    | top => rfl
    | coe b => simp only [withTopToEReal_coe, ← WithTop.coe_add, ← EReal.coe_add]

theorem withTopToEReal_sum {κ : Type*} (s : Finset κ) (g : κ → WithTop ℝ) :
    withTopToEReal (∑ i ∈ s, g i) = ∑ i ∈ s, withTopToEReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [withTopToEReal]
  | insert a s ha ih => simp [Finset.sum_insert ha, withTopToEReal_add, ih]

theorem withTopToEReal_posSMul {c : ℝ} (hc : 0 < c) (x : WithTop ℝ) :
    withTopToEReal (posSMulWithTop c x) = (c : EReal) * withTopToEReal x := by
  cases x with
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => simp [withTopToEReal, ← EReal.coe_mul]

/-- Multiplication by a strictly positive real `c > 0` as an order isomorphism of `EReal`. -/
@[expose] noncomputable def erealMulPosOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun z := (c : EReal) * z
  invFun z := ((c⁻¹ : ℝ) : EReal) * z
  left_inv z := by
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    induction z using EReal.rec with
    | bot =>
      dsimp only
      rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hci]
    | top =>
      dsimp only
      rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hci]
    | coe r =>
      dsimp only
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  right_inv z := by
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    induction z using EReal.rec with
    | bot =>
      dsimp only
      rw [EReal.coe_mul_bot_of_pos hci, EReal.coe_mul_bot_of_pos hc]
    | top =>
      dsimp only
      rw [EReal.coe_mul_top_of_pos hci, EReal.coe_mul_top_of_pos hc]
    | coe r =>
      dsimp only
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  map_rel_iff' {a b} := by
    change (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b
    induction a using EReal.rec <;> induction b using EReal.rec
    · simp [EReal.coe_mul_bot_of_pos hc]
    · simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
    · simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc]
    · simp [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
    · simp only [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_le_mul_iff_right₀ hc]
    · simp [← EReal.coe_mul, EReal.coe_mul_top_of_pos hc]
    · simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc]
    · simp [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
    · simp [EReal.coe_mul_top_of_pos hc]

@[simp]
theorem erealMulPosOrderIso_apply {c : ℝ} (hc : 0 < c) (z : EReal) :
    erealMulPosOrderIso hc z = (c : EReal) * z := rfl

theorem continuous_ereal_mul_pos {c : ℝ} (hc : 0 < c) :
    Continuous (fun z : EReal ↦ (c : EReal) * z) :=
  (erealMulPosOrderIso hc).continuous

theorem tendsto_ereal_mul_pos_iff {c : ℝ} (hc : 0 < c) {l : Filter ℕ}
    {f : ℕ → EReal} {z : EReal} :
    Tendsto (fun k ↦ (c : EReal) * f k) l (nhds ((c : EReal) * z)) ↔
      Tendsto f l (nhds z) := by
  constructor
  · intro h
    have hcomp := (((erealMulPosOrderIso hc).toHomeomorph.symm.continuous.tendsto
      ((c : EReal) * z)).comp h)
    have hfn : (fun k ↦ (erealMulPosOrderIso hc).toHomeomorph.symm ((c : EReal) * f k)) = f :=
      funext fun k ↦ (erealMulPosOrderIso hc).left_inv (f k)
    have hz : (erealMulPosOrderIso hc).toHomeomorph.symm ((c : EReal) * z) = z :=
      (erealMulPosOrderIso hc).left_inv z
    simpa only [Function.comp_def, hfn, hz] using hcomp
  · intro h
    exact ((erealMulPosOrderIso hc).toHomeomorph.continuous.tendsto z).comp h

/-- A sequence `withTopToEReal (x k)` converges to a finite real `(r : EReal)` if and only if
`x k` is eventually finite and its real part converges to `r`. -/
theorem tendsto_withTopToEReal_coe_iff {l : Filter ℕ} {x : ℕ → WithTop ℝ} {r : ℝ} :
    Tendsto (fun k ↦ withTopToEReal (x k)) l (nhds (r : EReal)) ↔
      (∀ᶠ k in l, x k ≠ ⊤) ∧ Tendsto (fun k ↦ (x k).untopD 0) l (nhds r) := by
  constructor
  · intro h
    have hlt : ∀ᶠ k in l, withTopToEReal (x k) < ((r + 1 : ℝ) : EReal) :=
      (tendsto_order.mp h).2 _ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hfin : ∀ᶠ k in l, x k ≠ ⊤ := by
      filter_upwards [hlt] with k hk htop
      simp [htop] at hk
    refine ⟨hfin, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hlo, hhi⟩ := tendsto_order.mp h
    have h1 := hlo ((r - ε : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h2 := hhi ((r + ε : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [hfin, h1, h2] with k hk hk1 hk2
    cases hx : x k with
    | top => exact absurd hx hk
    | coe v =>
      rw [hx, withTopToEReal_coe, EReal.coe_lt_coe_iff] at hk1 hk2
      simp only [WithTop.untopD_coe, Real.dist_eq, abs_lt]
      constructor <;> linarith
  · rintro ⟨hfin, ht⟩
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · induction a using EReal.rec with
      | bot => filter_upwards with k; exact bot_lt_iff_ne_bot.mpr (withTopToEReal_ne_bot _)
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe a₀ =>
        rw [EReal.coe_lt_coe_iff] at ha
        filter_upwards [hfin, (tendsto_order.mp ht).1 a₀ ha] with k hk hka
        cases hx : x k with
        | top => exact absurd hx hk
        | coe v =>
          rw [hx, WithTop.untopD_coe] at hka
          simpa [hx] using EReal.coe_lt_coe_iff.mpr hka
    · induction b using EReal.rec with
      | bot => simp at hb
      | top =>
        filter_upwards [hfin] with k hk
        exact lt_top_iff_ne_top.mpr (mt withTopToEReal_eq_top_iff.mp hk)
      | coe b₀ =>
        rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hb
        filter_upwards [hfin, (tendsto_order.mp ht).2 b₀ hb] with k hk hkb
        cases hx : x k with
        | top => exact absurd hx hk
        | coe v =>
          rw [hx, WithTop.untopD_coe] at hkb
          have hlt : (v : EReal) < (b₀ : EReal) := EReal.coe_lt_coe_iff.mpr hkb
          simpa [hx] using hlt

end ExtendedReal

/-! ### Anchored regularized functionals -/

section AnchoredRegularized

/-- Positive orthant `(0, +∞)^ι` in `ι → ℝ`. -/
@[expose] def posOrthantSet (ι : Type*) : Set (ι → ℝ) :=
  {α | ∀ j, 0 < α j}

theorem mem_posOrthantSet_iff {ι : Type*} {α : ι → ℝ} :
    α ∈ posOrthantSet ι ↔ ∀ j, 0 < α j := Iff.rfl

theorem measurableSet_posOrthantSet (ι : Type*) [Finite ι] :
    MeasurableSet (posOrthantSet ι) := by
  have heq : posOrthantSet ι = ⋂ j : ι, {α : ι → ℝ | 0 < α j} := by
    ext α; simp [posOrthantSet]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet

/-- Joint effective domain of the reference objective `F` and regularizers
`G : ι → U → WithTop ℝ`. -/
@[expose] def anchoredDomain {U : Type*} {ι : Type*} (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) : Set U :=
  {u | F u ≠ ⊤ ∧ ∀ j, G j u ≠ ⊤}

theorem mem_anchoredDomain_iff {U : Type*} {ι : Type*} {F : U → WithTop ℝ}
    {G : ι → U → WithTop ℝ} {u : U} :
    u ∈ anchoredDomain F G ↔ F u ≠ ⊤ ∧ ∀ j, G j u ≠ ⊤ := Iff.rfl

/-- Anchored regularized functional `H_α(u) = F(u) + ∑ j, α_j G_j(u)` for `α : ι → ℝ`,
evaluating to `⊤` outside `anchoredDomain F G` via `posSMulWithTop`. -/
@[expose] def anchoredObj {U : Type*} {ι : Type*} [Fintype ι] (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) (α : ι → ℝ) (u : U) : WithTop ℝ :=
  F u + ∑ j, posSMulWithTop (α j) (G j u)

theorem anchoredObj_def {U : Type*} {ι : Type*} [Fintype ι] (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) (α : ι → ℝ) (u : U) :
    anchoredObj F G α u = F u + ∑ j, posSMulWithTop (α j) (G j u) := rfl

/-- Value function `V(α) = ⨅ u, H_α(u)` in `EReal`. -/
@[expose] noncomputable def anchoredValueFun {U : Type*} {ι : Type*} [Fintype ι] (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) (α : ι → ℝ) : EReal :=
  ⨅ u, withTopToEReal (anchoredObj F G α u)

theorem anchoredValueFun_def {U : Type*} {ι : Type*} [Fintype ι] (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) (α : ι → ℝ) :
    anchoredValueFun F G α = ⨅ u, withTopToEReal (anchoredObj F G α u) := rfl

/-- Minimizer set `argmin_{u ∈ U} H_α(u)`. -/
@[expose] noncomputable def anchoredMinimizers {U : Type*} {ι : Type*} [Fintype ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (α : ι → ℝ) : Set U :=
  {u | withTopToEReal (anchoredObj F G α u) = anchoredValueFun F G α}

theorem mem_anchoredMinimizers_iff {U : Type*} {ι : Type*} [Fintype ι] {F : U → WithTop ℝ}
    {G : ι → U → WithTop ℝ} {α : ι → ℝ} {u : U} :
    u ∈ anchoredMinimizers F G α ↔
      withTopToEReal (anchoredObj F G α u) = anchoredValueFun F G α := Iff.rfl

/-- A sequence `(u_k)_{k ∈ ℕ}` is a minimizing sequence for `H_α` if `H_α(u_k) → V(α)`. -/
@[expose] def IsAnchoredMinSeq {U : Type*} {ι : Type*} [Fintype ι] (F : U → WithTop ℝ)
    (G : ι → U → WithTop ℝ) (α : ι → ℝ) (u : ℕ → U) : Prop :=
  Tendsto (fun k ↦ withTopToEReal (anchoredObj F G α (u k))) atTop
    (nhds (anchoredValueFun F G α))

theorem isAnchoredMinSeq_iff {U : Type*} {ι : Type*} [Fintype ι] {F : U → WithTop ℝ}
    {G : ι → U → WithTop ℝ} {α : ι → ℝ} {u : ℕ → U} :
    IsAnchoredMinSeq F G α u ↔
      Tendsto (fun k ↦ withTopToEReal (anchoredObj F G α (u k))) atTop
        (nhds (anchoredValueFun F G α)) := Iff.rfl

lemma sum_withTop_eq_top_iff {κ : Type*} (s : Finset κ) (g : κ → WithTop ℝ) :
    (∑ i ∈ s, g i) = ⊤ ↔ ∃ i ∈ s, g i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, WithTop.add_eq_top, ih, Finset.mem_insert, exists_eq_or_imp]

theorem anchoredObj_eq_top_of_notMem_anchoredDomain {U : Type*} {ι : Type*} [Fintype ι]
    {F : U → WithTop ℝ} {G : ι → U → WithTop ℝ} {α : ι → ℝ} {u : U}
    (hu : u ∉ anchoredDomain F G) :
    anchoredObj F G α u = ⊤ := by
  simp only [mem_anchoredDomain_iff, not_and_or, not_forall, Classical.not_not] at hu
  rcases hu with hF | ⟨j, hj⟩
  · simp [anchoredObj, hF]
  · simp only [anchoredObj, WithTop.add_eq_top, sum_withTop_eq_top_iff]
    right
    exact ⟨j, Finset.mem_univ j, by simp [hj]⟩

theorem anchoredObj_coe_of_mem_anchoredDomain {U : Type*} {ι : Type*} [Fintype ι]
    {F : U → WithTop ℝ} {G : ι → U → WithTop ℝ} {α : ι → ℝ} {u : U}
    (hu : u ∈ anchoredDomain F G) :
    anchoredObj F G α u =
      (((F u).untopD 0 + ∑ j, α j * (G j u).untopD 0 : ℝ) : WithTop ℝ) := by
  obtain ⟨hF, hG⟩ := hu
  have hFu : ∃ rF : ℝ, F u = (rF : WithTop ℝ) := by
    cases h : F u with
    | top => exact absurd h hF
    | coe rF => exact ⟨rF, rfl⟩
  have hGu : ∀ j, ∃ rG : ℝ, G j u = (rG : WithTop ℝ) := fun j ↦ by
    cases h : G j u with
    | top => exact absurd h (hG j)
    | coe rG => exact ⟨rG, rfl⟩
  obtain ⟨rF, hrF⟩ := hFu
  choose rG hrG using hGu
  simp [anchoredObj, hrF, hrG, WithTop.coe_add, WithTop.coe_sum]

theorem anchoredValueFun_lt_top_of_nonempty {U : Type*} {ι : Type*} [Fintype ι]
    {F : U → WithTop ℝ} {G : ι → U → WithTop ℝ} (hdom : (anchoredDomain F G).Nonempty)
    (α : ι → ℝ) :
    anchoredValueFun F G α < ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hdom
  calc
    anchoredValueFun F G α ≤ withTopToEReal (anchoredObj F G α u₀) := iInf_le _ u₀
    _ < ⊤ := by
      rw [anchoredObj_coe_of_mem_anchoredDomain hu₀, withTopToEReal_coe]
      exact EReal.coe_lt_top _

end AnchoredRegularized

/-! ### Concave one-dimensional slopes and countable jump points -/

section ConcaveSlope

/-- Supremum of right secant slopes of `g : ℝ → ℝ` at `x` over `(x, b)`; for a concave function
`g`, secant slopes are antitone, so this coincides with the right directional derivative at `x`. -/
noncomputable def rightSlopeOn (g : ℝ → ℝ) (b x : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ y ∈ Ioo x b, s = (g y - g x) / (y - x)}

/-- Infimum of left secant slopes of `g : ℝ → ℝ` at `x` over `(a, x)`; for a concave function
`g`, secant slopes are antitone, so this coincides with the left directional derivative at `x`. -/
noncomputable def leftSlopeOn (g : ℝ → ℝ) (a x : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ w ∈ Ioo a x, s = (g x - g w) / (x - w)}

theorem rightSlopeOn_le_leftSlopeOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ioo a b) g) {x : ℝ} (hx : x ∈ Ioo a b) :
    rightSlopeOn g b x ≤ leftSlopeOn g a x := by
  have hneR : {s : ℝ | ∃ y ∈ Ioo x b, s = (g y - g x) / (y - x)}.Nonempty := by
    obtain ⟨y, hy⟩ := exists_between hx.2
    exact ⟨_, y, hy, rfl⟩
  have hneL : {s : ℝ | ∃ w ∈ Ioo a x, s = (g x - g w) / (x - w)}.Nonempty := by
    obtain ⟨w, hw⟩ := exists_between hx.1
    exact ⟨_, w, hw, rfl⟩
  refine csSup_le hneR ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf hneL ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx.2⟩ ⟨hx.1.trans hy.1, hy.2⟩ hw.2 hy.1

theorem leftSlopeOn_le_rightSlopeOn_of_lt {a b : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ioo a b) g) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b)
    (h12 : x₁ < x₂) :
    leftSlopeOn g a x₂ ≤ rightSlopeOn g b x₁ := by
  obtain ⟨m, hm1, hm2⟩ := exists_between h12
  have hL : leftSlopeOn g a x₂ ≤ (g x₂ - g m) / (x₂ - m) := by
    refine csInf_le ?_ ⟨m, ⟨hx₁.1.trans hm1, hm2⟩, rfl⟩
    obtain ⟨y, hy⟩ := exists_between hx₂.2
    refine ⟨(g y - g x₂) / (y - x₂), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx₂.2⟩ ⟨hx₂.1.trans hy.1, hy.2⟩ hw.2 hy.1
  have hR : (g m - g x₁) / (m - x₁) ≤ rightSlopeOn g b x₁ := by
    refine le_csSup ?_ ⟨m, ⟨hm1, hm2.trans hx₂.2⟩, rfl⟩
    obtain ⟨w, hw⟩ := exists_between hx₁.1
    refine ⟨(g x₁ - g w) / (x₁ - w), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx₁.2⟩ ⟨hx₁.1.trans hy.1, hy.2⟩ hw.2 hy.1
  exact hL.trans ((hg.slope_anti_adjacent hx₁ hx₂ hm1 hm2).trans hR)

/-- A concave real function on an open interval `Ioo a b` has equal left and right slopes at all
points outside an at most countable subset. -/
theorem concaveOn_countable_slope_jump {a b : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ioo a b) g) :
    {x ∈ Ioo a b | rightSlopeOn g b x ≠ leftSlopeOn g a x}.Countable := by
  let D := {x ∈ Ioo a b | rightSlopeOn g b x ≠ leftSlopeOn g a x}
  have hlt : ∀ x ∈ D, rightSlopeOn g b x < leftSlopeOn g a x := fun x hx ↦
    lt_of_le_of_ne (rightSlopeOn_le_leftSlopeOn hg hx.1) hx.2
  choose q hq₁ hq₂ using fun x : D ↦ exists_rat_btwn (hlt x.val x.property)
  have hinj : Function.Injective q := by
    intro x₁ x₂ hqeq
    by_contra hne
    rcases lt_trichotomy x₁.val x₂.val with h12 | heq | h21
    · have h1 := hq₂ x₂
      have h2 := leftSlopeOn_le_rightSlopeOn_of_lt hg x₁.property.1 x₂.property.1 h12
      have h3 := hq₁ x₁
      rw [← hqeq] at h1
      linarith
    · exact hne (Subtype.ext heq)
    · have h1 := hq₂ x₁
      have h2 := leftSlopeOn_le_rightSlopeOn_of_lt hg x₂.property.1 x₁.property.1 h21
      have h3 := hq₁ x₂
      rw [hqeq] at h1
      linarith
  have : Countable D := hinj.countable
  exact Set.to_countable D

/-- At any interior point `x ∈ Ioo a b` where the value function `V(t) = inf_u (F(u) + t G(u))`
is finite and has matching left and right slopes `s`, every minimizing sequence `(u_k)` satisfies
`G(u_k) → s` in `EReal`. -/
theorem tendsto_regularizer_of_slope_eq {U : Type*} (F G₁ : U → WithTop ℝ)
    {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hfin : ∀ t ∈ Ioo a b, ⊥ < anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t) ∧
      anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t) < ⊤)
    (hslope : rightSlopeOn (fun t ↦ (anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t)).toReal)
        b x =
      leftSlopeOn (fun t ↦ (anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t)).toReal)
        a x)
    {u : ℕ → U}
    (hu : IsAnchoredMinSeq F (fun _ : Unit ↦ G₁) (fun _ ↦ x) u) :
    Tendsto (fun k ↦ withTopToEReal (G₁ (u k))) atTop
      (nhds ((rightSlopeOn (fun t ↦ (anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t)).toReal)
        b x : ℝ) : EReal)) := by
  let G : Unit → U → WithTop ℝ := fun _ ↦ G₁
  let V : ℝ → EReal := fun t ↦ anchoredValueFun F G (fun _ ↦ t)
  let g : ℝ → ℝ := fun t ↦ (V t).toReal
  let s : ℝ := rightSlopeOn g b x
  have hV_coe : ∀ t ∈ Ioo a b, V t = (g t : EReal) := fun t ht ↦
    (EReal.coe_toReal (hfin t ht).2.ne (hfin t ht).1.ne').symm
  have hmin_coe : Tendsto (fun k ↦ withTopToEReal (anchoredObj F G (fun _ ↦ x) (u k))) atTop
      (nhds (g x : EReal)) := by
    rw [← hV_coe x hx]
    exact hu
  obtain ⟨hobj_fin, hobj_tendsto⟩ := tendsto_withTopToEReal_coe_iff.mp hmin_coe
  have hG_fin : ∀ᶠ k in atTop, G₁ (u k) ≠ ⊤ := by
    filter_upwards [hobj_fin] with k hk htop
    apply hk
    simp [anchoredObj, G, htop]
  rw [tendsto_withTopToEReal_coe_iff]
  refine ⟨hG_fin, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hneR : {r : ℝ | ∃ y ∈ Ioo x b, r = (g y - g x) / (y - x)}.Nonempty := by
    obtain ⟨y, hy⟩ := exists_between hx.2
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hneR (sub_lt_self s (half_pos hε))
  have hneL : {r : ℝ | ∃ w ∈ Ioo a x, r = (g x - g w) / (x - w)}.Nonempty := by
    obtain ⟨w, hw⟩ := exists_between hx.1
    exact ⟨_, w, hw, rfl⟩
  have hs_eq : leftSlopeOn g a x = s := hslope.symm
  obtain ⟨_, ⟨w, hw, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt hneL
    (hs_eq ▸ lt_add_of_pos_right s (half_pos hε))
  have hy_pos : 0 < y - x := sub_pos.mpr hy.1
  have hw_pos : 0 < x - w := sub_pos.mpr hw.2
  have hδ_pos : 0 < min ((ε / 2) * (y - x)) ((ε / 2) * (x - w)) :=
    lt_min (mul_pos (half_pos hε) hy_pos) (mul_pos (half_pos hε) hw_pos)
  filter_upwards [hobj_fin, Metric.tendsto_nhds.mp hobj_tendsto _ hδ_pos] with k hk hdist
  have hdom_k : u k ∈ anchoredDomain F G := by
    by_contra hndom
    exact hk (anchoredObj_eq_top_of_notMem_anchoredDomain hndom)
  set fk : ℝ := (F (u k)).untopD 0
  set gk : ℝ := (G₁ (u k)).untopD 0
  have hobj_val : (anchoredObj F G (fun _ ↦ x) (u k)).untopD 0 = fk + x * gk := by
    rw [anchoredObj_coe_of_mem_anchoredDomain hdom_k]
    simp only [Fintype.univ_punit, Finset.sum_singleton, WithTop.untopD_coe]
    rfl
  rw [hobj_val, Real.dist_eq, abs_lt] at hdist
  have hupper_k : fk + x * gk - g x < min ((ε / 2) * (y - x)) ((ε / 2) * (x - w)) := hdist.2
  have hy_mem : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
  have hVy_le : g y ≤ fk + y * gk := by
    have h1 : V y ≤ withTopToEReal (anchoredObj F G (fun _ ↦ y) (u k)) := iInf_le _ (u k)
    rw [hV_coe y hy_mem, anchoredObj_coe_of_mem_anchoredDomain hdom_k, withTopToEReal_coe,
      EReal.coe_le_coe_iff] at h1
    simpa [fk, gk, G] using h1
  have hw_mem : w ∈ Ioo a b := ⟨hw.1, hw.2.trans hx.2⟩
  have hVw_le : g w ≤ fk + w * gk := by
    have h1 : V w ≤ withTopToEReal (anchoredObj F G (fun _ ↦ w) (u k)) := iInf_le _ (u k)
    rw [hV_coe w hw_mem, anchoredObj_coe_of_mem_anchoredDomain hdom_k, withTopToEReal_coe,
      EReal.coe_le_coe_iff] at h1
    simpa [fk, gk, G] using h1
  have h_err_y : fk + x * gk - g x < (ε / 2) * (y - x) :=
    lt_of_lt_of_le hupper_k (min_le_left _ _)
  have h_err_w : fk + x * gk - g x < (ε / 2) * (x - w) :=
    lt_of_lt_of_le hupper_k (min_le_right _ _)
  have h_low : s - ε < gk := by
    have h1 : g y - g x < (ε / 2) * (y - x) + (y - x) * gk := by linarith
    have h2 : (g y - g x) / (y - x) < ε / 2 + gk := by
      rw [div_lt_iff₀ hy_pos]
      linarith
    linarith
  have h_high : gk < s + ε := by
    have h1 : g x - g w > (x - w) * gk - (ε / 2) * (x - w) := by linarith
    have h2 : gk - ε / 2 < (g x - g w) / (x - w) := by
      rw [lt_div_iff₀ hw_pos]
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ConcaveSlope

/-! ### One-parameter Trade-Off Invariance Principle -/

section OneParamTradeoff

theorem concaveOn_anchoredValueFun_one_param {U : Type*} (F G₁ : U → WithTop ℝ)
    {s : Set ℝ} (hs : Convex ℝ s)
    (hfin : ∀ t ∈ s, ⊥ < anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t) ∧
      anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t) < ⊤) :
    ConcaveOn ℝ s (fun t ↦ (anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t)).toReal) := by
  let G : Unit → U → WithTop ℝ := fun _ ↦ G₁
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h_eq : ∀ t ∈ s,
      ((anchoredValueFun F G (fun _ ↦ t)).toReal : EReal) = anchoredValueFun F G (fun _ ↦ t) :=
    fun t ht ↦ EReal.coe_toReal (hfin t ht).2.ne (hfin t ht).1.ne'
  have hxy : a • x + b • y ∈ s := hs hx hy ha hb hab
  rw [← EReal.coe_le_coe_iff, h_eq _ hxy]
  refine le_iInf fun u ↦ ?_
  by_cases hu : u ∈ anchoredDomain F G
  · rw [anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe]
    simp only [Fintype.univ_punit, Finset.sum_singleton, smul_eq_mul, EReal.coe_add, EReal.coe_mul]
    set rF : ℝ := (F u).untopD 0
    set rG : ℝ := (G₁ u).untopD 0
    have hx_le : ((anchoredValueFun F G (fun _ ↦ x)).toReal : EReal) ≤ (rF + x * rG : ℝ) := by
      rw [h_eq x hx]
      calc
        anchoredValueFun F G (fun _ ↦ x) ≤ withTopToEReal (anchoredObj F G (fun _ ↦ x) u) :=
          iInf_le _ u
        _ = (rF + x * rG : ℝ) := by
          rw [anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe]
          simp [rF, rG, G]
    have hy_le : ((anchoredValueFun F G (fun _ ↦ y)).toReal : EReal) ≤ (rF + y * rG : ℝ) := by
      rw [h_eq y hy]
      calc
        anchoredValueFun F G (fun _ ↦ y) ≤ withTopToEReal (anchoredObj F G (fun _ ↦ y) u) :=
          iInf_le _ u
        _ = (rF + y * rG : ℝ) := by
          rw [anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe]
          simp [rF, rG, G]
    rw [EReal.coe_le_coe_iff] at hx_le hy_le
    norm_cast
    have hlin : a * (rF + x * rG) + b * (rF + y * rG) = rF + (a * x + b * y) * rG := by
      calc
        a * (rF + x * rG) + b * (rF + y * rG) = (a + b) * rF + (a * x + b * y) * rG := by ring
        _ = rF + (a * x + b * y) * rG := by rw [hab, one_mul]
    nlinarith
  · simp [anchoredObj_eq_top_of_notMem_anchoredDomain hu]

theorem convex_anchoredValueFun_gt_bot_one_param {U : Type*} (F G₁ : U → WithTop ℝ) :
    Convex ℝ {t ∈ Ioi (0 : ℝ) | ⊥ < anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ t)} := by
  let G : Unit → U → WithTop ℝ := fun _ ↦ G₁
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb hab, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy.2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simpa using hx.2
  by_cases hdom : (anchoredDomain F G).Nonempty
  · have hx_lt := anchoredValueFun_lt_top_of_nonempty hdom (fun _ ↦ x)
    have hy_lt := anchoredValueFun_lt_top_of_nonempty hdom (fun _ ↦ y)
    set vx : ℝ := (anchoredValueFun F G (fun _ ↦ x)).toReal
    set vy : ℝ := (anchoredValueFun F G (fun _ ↦ y)).toReal
    have hvx : anchoredValueFun F G (fun _ ↦ x) = (vx : EReal) :=
      (EReal.coe_toReal hx_lt.ne hx.2.ne').symm
    have hvy : anchoredValueFun F G (fun _ ↦ y) = (vy : EReal) :=
      (EReal.coe_toReal hy_lt.ne hy.2.ne').symm
    refine lt_of_lt_of_le (EReal.bot_lt_coe (a * vx + b * vy)) ?_
    refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ anchoredDomain F G
    · rw [anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe, EReal.coe_le_coe_iff]
      simp only [Fintype.univ_punit, Finset.sum_singleton, smul_eq_mul]
      set rF : ℝ := (F u).untopD 0
      set rG : ℝ := (G₁ u).untopD 0
      have h1 : vx ≤ rF + x * rG := by
        have := iInf_le (fun v ↦ withTopToEReal (anchoredObj F G (fun _ ↦ x) v)) u
        change anchoredValueFun F G (fun _ ↦ x) ≤ _ at this
        rw [hvx, anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe,
          EReal.coe_le_coe_iff] at this
        simpa [rF, rG, G] using this
      have h2 : vy ≤ rF + y * rG := by
        have := iInf_le (fun v ↦ withTopToEReal (anchoredObj F G (fun _ ↦ y) v)) u
        change anchoredValueFun F G (fun _ ↦ y) ≤ _ at this
        rw [hvy, anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe,
          EReal.coe_le_coe_iff] at this
        simpa [rF, rG, G] using this
      have hlin : a * (rF + x * rG) + b * (rF + y * rG) = rF + (a * x + b * y) * rG := by
        calc
          a * (rF + x * rG) + b * (rF + y * rG) = (a + b) * rF + (a * x + b * y) * rG := by ring
          _ = rF + (a * x + b * y) * rG := by rw [hab, one_mul]
      nlinarith
    · rw [anchoredObj_eq_top_of_notMem_anchoredDomain hu, withTopToEReal_top]
      exact le_top
  · rw [not_nonempty_iff_eq_empty] at hdom
    have htop : anchoredValueFun F G (fun _ ↦ a • x + b • y) = ⊤ := by
      refine eq_top_iff.mpr (le_iInf fun u ↦ ?_)
      have hu : u ∉ anchoredDomain F G := by simp [hdom]
      rw [anchoredObj_eq_top_of_notMem_anchoredDomain hu, withTopToEReal_top]
    change ⊥ < anchoredValueFun F G (fun _ ↦ a • x + b • y)
    rw [htop]
    exact bot_lt_top

lemma convex_real_diff_interior_countable {I : Set ℝ} (hI : Convex ℝ I) :
    (I \ interior I).Countable := by
  have hsub : I \ interior I ⊆ {x ∈ I | ∀ y ∈ I, y ≤ x} ∪ {x ∈ I | ∀ y ∈ I, x ≤ y} := by
    intro x ⟨hxI, hx_not_int⟩
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
    obtain ⟨y₁, hy₁I, hxy₁⟩ := hnot.1 hxI
    obtain ⟨y₂, hy₂I, hy₂x⟩ := hnot.2 hxI
    apply hx_not_int
    refine mem_interior.mpr ⟨Ioo y₂ y₁, ?_, isOpen_Ioo, ⟨hy₂x, hxy₁⟩⟩
    intro z hz
    exact hI.ordConnected.out hy₂I hy₁I ⟨hz.1.le, hz.2.le⟩
  have hR : {x ∈ I | ∀ y ∈ I, y ≤ x}.Subsingleton := fun x hx y hy ↦
    le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hL : {x ∈ I | ∀ y ∈ I, x ≤ y}.Subsingleton := fun x hx y hy ↦
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  exact (hR.countable.union hL.countable).mono hsub

/-- **One-parameter Trade-Off Invariance Principle** (Fornasier–Klemenc–Scagliotti 2026,
Theorem 1.2 and Corollary 3.1): given arbitrary `U` and `F, G₁ : U → WithTop ℝ` with jointly
nonempty effective domain, outside an at most countable subset `E ⊆ (0, +∞)`, for every
`α ∈ (0, +∞) \ E` with `V(α) > -∞`, there exists a finite real value `g_α : ℝ` such that
`G₁(u_k) → g_α` in `EReal` for every minimizing sequence `(u_k)` of `F + α G₁`, and consequently
`G₁(u₁) = G₁(u₂)` for all minimizers `u₁, u₂` of `F + α G₁`. -/
theorem countable_exceptional_one_param {U : Type*} (F G₁ : U → WithTop ℝ)
    (hdom : (anchoredDomain F (fun _ : Unit ↦ G₁)).Nonempty) :
    ∃ E : Set ℝ, E ⊆ Ioi (0 : ℝ) ∧ E.Countable ∧
      ∀ α ∈ Ioi (0 : ℝ) \ E,
        ⊥ < anchoredValueFun F (fun _ : Unit ↦ G₁) (fun _ ↦ α) →
        ∃ g : ℝ,
          (∀ u : ℕ → U, IsAnchoredMinSeq F (fun _ : Unit ↦ G₁) (fun _ ↦ α) u →
            Tendsto (fun k ↦ withTopToEReal (G₁ (u k))) atTop (nhds (g : EReal))) ∧
          (∀ u₁ ∈ anchoredMinimizers F (fun _ : Unit ↦ G₁) (fun _ ↦ α),
            ∀ u₂ ∈ anchoredMinimizers F (fun _ : Unit ↦ G₁) (fun _ ↦ α),
              G₁ u₁ = G₁ u₂) := by
  let G : Unit → U → WithTop ℝ := fun _ ↦ G₁
  let I : Set ℝ := {t ∈ Ioi (0 : ℝ) | ⊥ < anchoredValueFun F G (fun _ ↦ t)}
  have hI_conv : Convex ℝ I := convex_anchoredValueFun_gt_bot_one_param F G₁
  have hI_frontier : (I \ interior I).Countable := convex_real_diff_interior_countable hI_conv
  let QPairs := {pq : ℚ × ℚ // Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ interior I}
  have hfin_on : ∀ (pq : QPairs) (t : ℝ), t ∈ Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ) →
      ⊥ < anchoredValueFun F G (fun _ ↦ t) ∧ anchoredValueFun F G (fun _ ↦ t) < ⊤ := by
    intro pq t ht
    have htI : t ∈ I := interior_subset (pq.property ht)
    exact ⟨htI.2, anchoredValueFun_lt_top_of_nonempty hdom (fun _ ↦ t)⟩
  let D : QPairs → Set ℝ := fun pq ↦
    {x ∈ Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ) |
      rightSlopeOn (fun t ↦ (anchoredValueFun F G (fun _ ↦ t)).toReal) (pq.val.2 : ℝ) x ≠
      leftSlopeOn (fun t ↦ (anchoredValueFun F G (fun _ ↦ t)).toReal) (pq.val.1 : ℝ) x}
  have hD_count : ∀ pq : QPairs, (D pq).Countable := fun pq ↦
    concaveOn_countable_slope_jump
      (concaveOn_anchoredValueFun_one_param F G₁
        (convex_Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ)) (hfin_on pq))
  let E : Set ℝ := (I \ interior I) ∪ ⋃ pq : QPairs, D pq
  refine ⟨E, ?_, hI_frontier.union (countable_iUnion hD_count), ?_⟩
  · rintro x (hx | hx)
    · exact hx.1.1
    · obtain ⟨pq, hpq⟩ := mem_iUnion.mp hx
      exact (interior_subset (pq.property hpq.1)).1
  · intro α ⟨hα_pos, hα_notE⟩ hV_gt
    have hα_I : α ∈ I := ⟨hα_pos, hV_gt⟩
    have hα_int : α ∈ interior I := by
      by_contra hnot
      exact hα_notE (Or.inl ⟨hα_I, hnot⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior α hα_int
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self α hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right α hε)
    have hsub_int : Ioo (p : ℝ) (q : ℝ) ⊆ interior I := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    let pq : QPairs := ⟨(p, q), hsub_int⟩
    have hα_pq : α ∈ Ioo (p : ℝ) (q : ℝ) := ⟨hp2, hq1⟩
    have hslope_eq :
        rightSlopeOn (fun t ↦ (anchoredValueFun F G (fun _ ↦ t)).toReal) (q : ℝ) α =
        leftSlopeOn (fun t ↦ (anchoredValueFun F G (fun _ ↦ t)).toReal) (p : ℝ) α := by
      by_contra hne
      exact hα_notE (Or.inr (mem_iUnion.mpr ⟨pq, ⟨hα_pq, hne⟩⟩))
    set g := rightSlopeOn (fun t ↦ (anchoredValueFun F G (fun _ ↦ t)).toReal) (q : ℝ) α
    refine ⟨g, ?_, ?_⟩
    · intro u hu
      exact tendsto_regularizer_of_slope_eq F G₁ hα_pq (hfin_on pq) hslope_eq hu
    · intro u₁ hu₁ u₂ hu₂
      have hconst₁ : IsAnchoredMinSeq F G (fun _ ↦ α) (fun _ ↦ u₁) := by
        unfold IsAnchoredMinSeq
        rw [show anchoredValueFun F G (fun _ ↦ α) =
          withTopToEReal (anchoredObj F G (fun _ ↦ α) u₁) from hu₁.symm]
        exact tendsto_const_nhds
      have hconst₂ : IsAnchoredMinSeq F G (fun _ ↦ α) (fun _ ↦ u₂) := by
        unfold IsAnchoredMinSeq
        rw [show anchoredValueFun F G (fun _ ↦ α) =
          withTopToEReal (anchoredObj F G (fun _ ↦ α) u₂) from hu₂.symm]
        exact tendsto_const_nhds
      have ht₁ := tendsto_regularizer_of_slope_eq F G₁ hα_pq (hfin_on pq) hslope_eq hconst₁
      have ht₂ := tendsto_regularizer_of_slope_eq F G₁ hα_pq (hfin_on pq) hslope_eq hconst₂
      have heq₁ : withTopToEReal (G₁ u₁) = (g : EReal) :=
        tendsto_nhds_unique tendsto_const_nhds ht₁
      have heq₂ : withTopToEReal (G₁ u₂) = (g : EReal) :=
        tendsto_nhds_unique tendsto_const_nhds ht₂
      exact withTopToEReal_inj.mp (heq₁.trans heq₂.symm)

end OneParamTradeoff

/-! ### Multi-parameter Trade-Off Invariance Principle -/

section MultiParamTradeoff

theorem upperSemicontinuous_anchoredValueFun {U : Type*} {ι : Type*} [Fintype ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) :
    UpperSemicontinuous (anchoredValueFun F G) := by
  have heq : anchoredValueFun F G = fun α : ι → ℝ ↦
      ⨅ u : anchoredDomain F G,
        (((F u.val).untopD 0 + ∑ j, α j * (G j u.val).untopD 0 : ℝ) : EReal) := by
    ext α
    apply le_antisymm
    · refine le_iInf fun u ↦ ?_
      calc
        anchoredValueFun F G α ≤ withTopToEReal (anchoredObj F G α u.val) := iInf_le _ u.val
        _ = (((F u.val).untopD 0 + ∑ j, α j * (G j u.val).untopD 0 : ℝ) : EReal) := by
          rw [anchoredObj_coe_of_mem_anchoredDomain u.property, withTopToEReal_coe]
    · refine le_iInf fun u ↦ ?_
      by_cases hu : u ∈ anchoredDomain F G
      · calc
          ⨅ v : anchoredDomain F G,
              (((F v.val).untopD 0 + ∑ j, α j * (G j v.val).untopD 0 : ℝ) : EReal)
            ≤ (((F u).untopD 0 + ∑ j, α j * (G j u).untopD 0 : ℝ) : EReal) :=
              iInf_le _ (⟨u, hu⟩ : anchoredDomain F G)
          _ = withTopToEReal (anchoredObj F G α u) := by
              rw [anchoredObj_coe_of_mem_anchoredDomain hu, withTopToEReal_coe]
      · rw [anchoredObj_eq_top_of_notMem_anchoredDomain hu, withTopToEReal_top]
        exact le_top
  rw [heq]
  refine upperSemicontinuous_iInf fun u ↦ Continuous.upperSemicontinuous ?_
  refine EReal.continuous_coe_iff.mpr ?_
  fun_prop

theorem measurable_anchoredValueFun {U : Type*} {ι : Type*} [Fintype ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) :
    Measurable (anchoredValueFun F G) :=
  (upperSemicontinuous_anchoredValueFun F G).measurable

/-- Right difference quotient `(V(α + (n+1)⁻¹ e_j) - V(α)) / (n+1)⁻¹` along coordinate `j`. -/
noncomputable def seqDiffQuotRight {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) (n : ℕ) (α : ι → ℝ) : ℝ :=
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  ((anchoredValueFun F G (Function.update α j (α j + h))).toReal -
    (anchoredValueFun F G α).toReal) / h

/-- Left difference quotient `(V(α) - V(α - (n+1)⁻¹ e_j)) / (n+1)⁻¹` along coordinate `j`. -/
noncomputable def seqDiffQuotLeft {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) (n : ℕ) (α : ι → ℝ) : ℝ :=
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  ((anchoredValueFun F G α).toReal -
    (anchoredValueFun F G (Function.update α j (α j - h))).toReal) / h

/-- Sequential lower right directional slope `liminf_{n → ∞} seqDiffQuotRight F G j n α`. -/
noncomputable def liminfRightSlope {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) (α : ι → ℝ) : EReal :=
  ⨆ m : ℕ, ⨅ n ≥ m, (seqDiffQuotRight F G j n α : EReal)

/-- Sequential upper left directional slope `limsup_{n → ∞} seqDiffQuotLeft F G j n α`. -/
noncomputable def limsupLeftSlope {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) (α : ι → ℝ) : EReal :=
  ⨅ m : ℕ, ⨆ n ≥ m, (seqDiffQuotLeft F G j n α : EReal)

lemma measurable_update_add {ι : Type*} [DecidableEq ι] (j : ι) (c : ℝ) :
    Measurable (fun α : ι → ℝ ↦ Function.update α j (α j + c)) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i = j
  · subst hi; simp only [Function.update_self]; exact (measurable_pi_apply i).add measurable_const
  · simp only [Function.update_of_ne hi]; exact measurable_pi_apply i

theorem measurable_liminfRightSlope {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) :
    Measurable (liminfRightSlope F G j) := by
  have hV := measurable_anchoredValueFun F G
  have hq : ∀ n : ℕ, Measurable (fun α : ι → ℝ ↦ (seqDiffQuotRight F G j n α : EReal)) := fun n ↦ by
    refine measurable_coe_real_ereal.comp ?_
    unfold seqDiffQuotRight
    dsimp only
    exact (((hV.comp (measurable_update_add j (((n : ℝ) + 1)⁻¹))).ereal_toReal.sub
      hV.ereal_toReal).div_const _)
  refine Measurable.iSup fun m ↦ Measurable.iInf fun n ↦ Measurable.iInf fun _ ↦ hq n

theorem measurable_limsupLeftSlope {U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ) (j : ι) :
    Measurable (limsupLeftSlope F G j) := by
  have hV := measurable_anchoredValueFun F G
  have hq : ∀ n : ℕ, Measurable (fun α : ι → ℝ ↦ (seqDiffQuotLeft F G j n α : EReal)) := fun n ↦ by
    refine measurable_coe_real_ereal.comp ?_
    unfold seqDiffQuotLeft
    dsimp only
    have hupd : Measurable (fun α : ι → ℝ ↦ Function.update α j (α j - ((n : ℝ) + 1)⁻¹)) := by
      simpa [sub_eq_add_neg] using measurable_update_add j (-(((n : ℝ) + 1)⁻¹))
    exact ((hV.ereal_toReal.sub (hV.comp hupd).ereal_toReal).div_const _)
  refine Measurable.iInf fun m ↦ Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ hq n

lemma tendsto_seqDiffQuot_of_concave {a b x : ℝ} (hx : x ∈ Ioo a b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ioo a b) g) :
    Tendsto (fun n : ℕ ↦ (g (x + ((n : ℝ) + 1)⁻¹) - g x) / ((n : ℝ) + 1)⁻¹)
      atTop (nhds (rightSlopeOn g b x)) ∧
    Tendsto (fun n : ℕ ↦ (g x - g (x - ((n : ℝ) + 1)⁻¹)) / ((n : ℝ) + 1)⁻¹)
      atTop (nhds (leftSlopeOn g a x)) := by
  have hh_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hneR : {s : ℝ | ∃ y ∈ Ioo x b, s = (g y - g x) / (y - x)}.Nonempty := by
      obtain ⟨y, hy⟩ := exists_between hx.2
      exact ⟨_, y, hy, rfl⟩
    have hbddR : BddAbove {s : ℝ | ∃ y ∈ Ioo x b, s = (g y - g x) / (y - x)} := by
      obtain ⟨w, hw⟩ := exists_between hx.1
      refine ⟨(g x - g w) / (x - w), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx.2⟩ ⟨hx.1.trans hy.1, hy.2⟩ hw.2 hy.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hneR (sub_lt_self _ hε)
    change rightSlopeOn g b x - ε < (g y - g x) / (y - x) at hy_gt
    have hδ : 0 < y - x := sub_pos.mpr hy.1
    filter_upwards [(tendsto_order.mp hh_lim).2 (y - x) hδ] with n hn
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    set z := x + ((n : ℝ) + 1)⁻¹
    have hz_gt : x < z := by linarith
    have hz_lt_y : z < y := by linarith
    have hz_mem : z ∈ Ioo x b := ⟨hz_gt, hz_lt_y.trans hy.2⟩
    have hle_sup : (g z - g x) / (z - x) ≤ rightSlopeOn g b x :=
      le_csSup hbddR ⟨z, hz_mem, rfl⟩
    have hge_y : (g y - g x) / (y - x) ≤ (g z - g x) / (z - x) := by
      have h1 := hg.slope_anti_adjacent hx ⟨hx.1.trans hy.1, hy.2⟩ hz_gt hz_lt_y
      have hyz_pos : 0 < y - z := sub_pos.mpr hz_lt_y
      have hzx_pos : 0 < z - x := sub_pos.mpr hz_gt
      have hyx_pos : 0 < y - x := sub_pos.mpr hy.1
      rw [div_le_div_iff₀ hyz_pos hzx_pos] at h1
      rw [div_le_div_iff₀ hyx_pos hzx_pos]
      have hsplit : y - x = (y - z) + (z - x) := by ring
      nlinarith
    have hzeq : z - x = ((n : ℝ) + 1)⁻¹ := by simp [z]
    rw [hzeq] at hle_sup hge_y
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hneL : {s : ℝ | ∃ w ∈ Ioo a x, s = (g x - g w) / (x - w)}.Nonempty := by
      obtain ⟨w, hw⟩ := exists_between hx.1
      exact ⟨_, w, hw, rfl⟩
    have hbddL : BddBelow {s : ℝ | ∃ w ∈ Ioo a x, s = (g x - g w) / (x - w)} := by
      obtain ⟨y, hy⟩ := exists_between hx.2
      refine ⟨(g y - g x) / (y - x), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx.2⟩ ⟨hx.1.trans hy.1, hy.2⟩ hw.2 hy.1
    obtain ⟨_, ⟨w, hw, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt hneL (lt_add_of_pos_right _ hε)
    change (g x - g w) / (x - w) < leftSlopeOn g a x + ε at hw_lt
    have hδ : 0 < x - w := sub_pos.mpr hw.2
    filter_upwards [(tendsto_order.mp hh_lim).2 (x - w) hδ] with n hn
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    set z := x - ((n : ℝ) + 1)⁻¹
    have hz_lt : z < x := by linarith
    have hw_lt_z : w < z := by linarith
    have hz_mem : z ∈ Ioo a x := ⟨hw.1.trans hw_lt_z, hz_lt⟩
    have hge_inf : leftSlopeOn g a x ≤ (g x - g z) / (x - z) :=
      csInf_le hbddL ⟨z, hz_mem, rfl⟩
    have hle_w : (g x - g z) / (x - z) ≤ (g x - g w) / (x - w) := by
      have h1 := hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hx.2⟩ hx hw_lt_z hz_lt
      have hxz_pos : 0 < x - z := sub_pos.mpr hz_lt
      have hzw_pos : 0 < z - w := sub_pos.mpr hw_lt_z
      have hxw_pos : 0 < x - w := sub_pos.mpr hw.2
      rw [div_le_div_iff₀ hxz_pos hzw_pos] at h1
      rw [div_le_div_iff₀ hxz_pos hxw_pos]
      have hsplit : x - w = (x - z) + (z - w) := by ring
      nlinarith
    have hzeq : x - z = ((n : ℝ) + 1)⁻¹ := by simp [z]
    rw [hzeq] at hge_inf hle_w
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

lemma liminf_coe_eq_of_tendsto {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto f atTop (nhds s)) :
    (⨆ m : ℕ, ⨅ n ≥ m, (f n : EReal)) = (s : EReal) := by
  rw [Metric.tendsto_nhds] at hf
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => simp at hb
    | top => exact le_top
    | coe b₀ =>
      rw [EReal.coe_lt_coe_iff] at hb
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (b₀ - s) (sub_pos.mpr hb))
      let k := max m N
      calc
        (⨅ n ≥ m, (f n : EReal)) ≤ (f k : EReal) := iInf₂_le k (le_max_left m N)
        _ ≤ (b₀ : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hk := hN k (le_max_right m N)
          rw [Real.dist_eq, abs_lt] at hk
          linarith
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top => simp at ha
    | coe a₀ =>
      rw [EReal.coe_lt_coe_iff] at ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (s - a₀) (sub_pos.mpr ha))
      calc
        (a₀ : EReal) ≤ ⨅ n ≥ N, (f n : EReal) := by
          refine le_iInf₂ fun n hn ↦ ?_
          rw [EReal.coe_le_coe_iff]
          have h1 := hN n hn
          rw [Real.dist_eq, abs_lt] at h1
          linarith
        _ ≤ ⨆ m : ℕ, ⨅ n ≥ m, (f n : EReal) :=
          le_iSup (fun m ↦ ⨅ n ≥ m, (f n : EReal)) N

lemma limsup_coe_eq_of_tendsto {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto f atTop (nhds s)) :
    (⨅ m : ℕ, ⨆ n ≥ m, (f n : EReal)) = (s : EReal) := by
  rw [Metric.tendsto_nhds] at hf
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => simp at hb
    | top => exact le_top
    | coe b₀ =>
      rw [EReal.coe_lt_coe_iff] at hb
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (b₀ - s) (sub_pos.mpr hb))
      calc
        (⨅ m : ℕ, ⨆ n ≥ m, (f n : EReal)) ≤ ⨆ n ≥ N, (f n : EReal) := iInf_le _ N
        _ ≤ (b₀ : EReal) := by
          refine iSup₂_le fun n hn ↦ ?_
          rw [EReal.coe_le_coe_iff]
          have h1 := hN n hn
          rw [Real.dist_eq, abs_lt] at h1
          linarith
  · refine le_iInf fun m ↦ ?_
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top => simp at ha
    | coe a₀ =>
      rw [EReal.coe_lt_coe_iff] at ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (s - a₀) (sub_pos.mpr ha))
      let k := max m N
      calc
        (a₀ : EReal) ≤ (f k : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hk := hN k (le_max_right m N)
          rw [Real.dist_eq, abs_lt] at hk
          linarith
        _ ≤ ⨆ n ≥ m, (f n : EReal) :=
          le_iSup_of_le k (le_iSup_of_le (le_max_left m N) le_rfl)

/-- **Multi-parameter Trade-Off Invariance Principle** (Fornasier–Klemenc–Scagliotti 2026,
Theorem 4.1 and Corollary 4.1): given arbitrary `U`, a finite index type `ι`, and
`F, G_j : U → WithTop ℝ` with jointly nonempty effective domain, there exists a Lebesgue-negligible
subset `E ⊆ (0, +∞)^ι` (`volume E = 0`) such that for every `α ∈ (0, +∞)^ι \ E` with
`V(α) > -∞`, there exists a finite real vector `g_α : ι → ℝ` such that `G_j(u_k) → g_{α, j}`
in `EReal` for every minimizing sequence `(u_k)` of `H_α` and every `j : ι`, and consequently
`G_j(u₁) = G_j(u₂)` for all minimizers `u₁, u₂` of `H_α` and all `j : ι`. -/
theorem volume_exceptional_multi_param {U : Type*} {ι : Type*} [Fintype ι]
    (F : U → WithTop ℝ) (G : ι → U → WithTop ℝ)
    (hdom : (anchoredDomain F G).Nonempty) :
    ∃ E : Set (ι → ℝ), E ⊆ posOrthantSet ι ∧ volume E = 0 ∧
      ∀ α ∈ posOrthantSet ι \ E,
        ⊥ < anchoredValueFun F G α →
        ∃ g : ι → ℝ,
          (∀ u : ℕ → U, IsAnchoredMinSeq F G α u →
            ∀ j : ι, Tendsto (fun k ↦ withTopToEReal (G j (u k))) atTop (nhds (g j : EReal))) ∧
          (∀ j : ι, ∀ u₁ ∈ anchoredMinimizers F G α, ∀ u₂ ∈ anchoredMinimizers F G α,
            G j u₁ = G j u₂) := by
  classical
  let BoundaryJ : ι → Set (ι → ℝ) := fun j ↦
    posOrthantSet ι ∩ ({α | ⊥ < anchoredValueFun F G α} ∩
      ⋂ m : ℕ, ({α | 0 < α j - ((m : ℝ) + 1)⁻¹} ∩
        ({α | ⊥ < anchoredValueFun F G (Function.update α j (α j - ((m : ℝ) + 1)⁻¹))} ∩
         {α | ⊥ < anchoredValueFun F G (Function.update α j (α j + ((m : ℝ) + 1)⁻¹))}))ᶜ)
  let JumpJ : ι → Set (ι → ℝ) := fun j ↦
    posOrthantSet ι ∩ ({α | ⊥ < anchoredValueFun F G α} ∩
      {α | liminfRightSlope F G j α ≠ limsupLeftSlope F G j α})
  let Ej : ι → Set (ι → ℝ) := fun j ↦ BoundaryJ j ∪ JumpJ j
  have hEj_meas : ∀ j : ι, MeasurableSet (Ej j) := by
    intro j
    have hV := measurable_anchoredValueFun F G
    have hB : MeasurableSet (BoundaryJ j) := by
      refine (measurableSet_posOrthantSet ι).inter ?_
      refine MeasurableSet.inter (measurableSet_lt measurable_const hV) ?_
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.compl ?_
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_lt measurable_const ((measurable_pi_apply j).sub measurable_const)
      · have hupd := measurable_update_add j (-(((m : ℝ) + 1)⁻¹))
        simpa [sub_eq_add_neg] using measurableSet_lt measurable_const (hV.comp hupd)
      · exact measurableSet_lt measurable_const
          (hV.comp (measurable_update_add j (((m : ℝ) + 1)⁻¹)))
    have hJ : MeasurableSet (JumpJ j) := by
      refine (measurableSet_posOrthantSet ι).inter ?_
      refine MeasurableSet.inter (measurableSet_lt measurable_const hV) ?_
      exact (measurableSet_eq_fun (measurable_liminfRightSlope F G j)
        (measurable_limsupLeftSlope F G j)).compl
    exact hB.union hJ
  have hEj_null : ∀ j : ι, volume (Ej j) = 0 := by
    intro j
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ j)
    have hemp : MeasurePreserving e volume volume :=
      volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ j)
    rw [← hemp.symm.measure_preimage (hEj_meas j).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply (hemp.symm.measurable (hEj_meas j))]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (hemp.symm.measurable (hEj_meas j))) |>.mpr ?_
    refine Eventually.of_forall fun α_one ↦ ?_
    simp only [Pi.zero_apply]
    have : Unique {i : ι // ¬(i ≠ j)} :=
      ⟨⟨⟨j, not_not.mpr rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (not_not.mp hi)⟩
    let eu : ({i : ι // ¬(i ≠ j)} → ℝ) ≃ᵐ ℝ :=
      MeasurableEquiv.piUnique (fun _ : {i : ι // ¬(i ≠ j)} ↦ ℝ)
    have heu_mp : MeasurePreserving eu volume volume :=
      volume_preserving_piUnique (fun _ : {i : ι // ¬(i ≠ j)} ↦ ℝ)
    let slice : Set ℝ := {t : ℝ | e.symm (α_one, eu.symm t) ∈ Ej j}
    have hslice_meas : MeasurableSet slice := by
      have hmap : Measurable (fun t : ℝ ↦ e.symm (α_one, eu.symm t)) :=
        e.symm.measurable.comp (measurable_const.prodMk eu.symm.measurable)
      exact hmap (hEj_meas j)
    have hpre_eq : Prod.mk α_one ⁻¹' (e.symm ⁻¹' Ej j) = eu ⁻¹' slice := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, slice]
      rw [eu.symm_apply_apply]
    rw [hpre_eq, heu_mp.measure_preimage hslice_meas.nullMeasurableSet]
    refine Set.Countable.measure_zero ?_ volume
    let F_rest : U → WithTop ℝ := fun u ↦
      F u + ∑ i : {i : ι // i ≠ j}, posSMulWithTop (α_one i) (G i.val u)
    by_cases hrest_pos : ∀ i : {i : ι // i ≠ j}, 0 < α_one i
    · have hdom1 : (anchoredDomain F_rest (fun _ : Unit ↦ G j)).Nonempty := by
        obtain ⟨u₀, hu₀⟩ := hdom
        refine ⟨u₀, ?_, fun _ ↦ hu₀.2 j⟩
        simp only [F_rest, ne_eq, WithTop.add_eq_top, sum_withTop_eq_top_iff, not_or, not_exists,
          not_and, posSMulWithTop_eq_top_iff]
        exact ⟨hu₀.1, fun i _ ↦ hu₀.2 i.val⟩
      have hobj_slice : ∀ (t : ℝ) (u : U),
          anchoredObj F G (e.symm (α_one, eu.symm t)) u =
            anchoredObj F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) u := by
        intro t u
        let αt := e.symm (α_one, eu.symm t)
        have hαt_j : αt j = t := by
          simp [αt, e, eu, MeasurableEquiv.piUnique]
        have hαt_ne : ∀ i : {i : ι // i ≠ j}, αt i.val = α_one i := fun i ↦ by
          simp [αt, e, i.property]
        simp only [anchoredObj, F_rest, Fintype.univ_punit, Finset.sum_singleton, add_assoc]
        congr 1
        have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ i ≠ j)
          (fun i ↦ posSMulWithTop (αt i) (G i u))).symm
        rw [hsplit]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [hαt_ne i]
        · convert Finset.sum_eq_single (⟨j, not_not.mpr rfl⟩ : {i : ι // ¬(i ≠ j)})
            (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
          rw [hαt_j]
      have hval_slice : ∀ t : ℝ,
          anchoredValueFun F G (e.symm (α_one, eu.symm t)) =
            anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) := fun t ↦ by
        unfold anchoredValueFun; simp_rw [hobj_slice]
      let I : Set ℝ := {t ∈ Ioi (0 : ℝ) |
        ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)}
      have hI_conv : Convex ℝ I := convex_anchoredValueFun_gt_bot_one_param F_rest (G j)
      have hI_front : (I \ interior I).Countable := convex_real_diff_interior_countable hI_conv
      let QPairs := {pq : ℚ × ℚ // Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ interior I}
      have hfin_on : ∀ (pq : QPairs) (t : ℝ), t ∈ Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ) →
          ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) ∧
          anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) < ⊤ := fun pq t ht ↦
        ⟨(interior_subset (pq.property ht)).2,
          anchoredValueFun_lt_top_of_nonempty hdom1 (fun _ ↦ t)⟩
      let D : QPairs → Set ℝ := fun pq ↦
        {t ∈ Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ) |
          rightSlopeOn (fun s ↦
            (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) (pq.val.2 : ℝ) t ≠
          leftSlopeOn (fun s ↦
            (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) (pq.val.1 : ℝ) t}
      have hD_count : ∀ pq : QPairs, (D pq).Countable := fun pq ↦
        concaveOn_countable_slope_jump
          (concaveOn_anchoredValueFun_one_param F_rest (G j)
            (convex_Ioo (pq.val.1 : ℝ) (pq.val.2 : ℝ)) (hfin_on pq))
      refine ((hI_front.union (countable_iUnion hD_count)).mono ?_)
      intro t ht
      have hj_eval : e.symm (α_one, eu.symm t) j = t := by
        simp [e, eu, MeasurableEquiv.piUnique]
      have hupd_eq : ∀ s : ℝ,
          Function.update (e.symm (α_one, eu.symm t)) j s = e.symm (α_one, eu.symm s) := by
        intro s; ext i
        by_cases hi : i = j
        · subst hi; simp [e, eu, MeasurableEquiv.piUnique]
        · simp [hi, e]
      rcases ht with ⟨hpos_all, hV_gt, hbdry⟩ | ⟨hpos_all, hV_gt, hjump⟩
      · have ht_pos : 0 < t := hj_eval ▸ hpos_all j
        have htI : t ∈ I := ⟨ht_pos, by simpa [hval_slice] using hV_gt⟩
        refine Or.inl ⟨htI, fun ht_int ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht_int
        have hh_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        obtain ⟨m, hm⟩ := ((tendsto_order.mp hh_lim).2 ε hε).exists
        have hm_pos : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have h_minus : t - ((m : ℝ) + 1)⁻¹ ∈ I := interior_subset <| hball <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        have h_plus : t + ((m : ℝ) + 1)⁻¹ ∈ I := interior_subset <| hball <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        have hm_mem := mem_iInter.mp hbdry m
        apply hm_mem
        simp only [mem_inter_iff, mem_ofPred_eq]
        rw [hj_eval, hupd_eq, hupd_eq, hval_slice, hval_slice]
        exact ⟨h_minus.1, h_minus.2, h_plus.2⟩
      · have ht_pos : 0 < t := hj_eval ▸ hpos_all j
        have htI : t ∈ I := ⟨ht_pos, by simpa [hval_slice] using hV_gt⟩
        by_cases ht_int : t ∈ interior I
        · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht_int
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self t hε)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
          have hsub_int : Ioo (p : ℝ) (q : ℝ) ⊆ interior I := fun s hs ↦ by
            apply hball
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2]
          let pq : QPairs := ⟨(p, q), hsub_int⟩
          refine Or.inr (mem_iUnion.mpr ⟨pq, ⟨⟨hp2, hq1⟩, ?_⟩⟩)
          intro hslope_eq
          apply hjump
          have hconc := concaveOn_anchoredValueFun_one_param F_rest (G j)
            (convex_Ioo (p : ℝ) (q : ℝ)) (hfin_on pq)
          have htends := tendsto_seqDiffQuot_of_concave
            (a := (p : ℝ)) (b := (q : ℝ)) ⟨hp2, hq1⟩ hconc
          have hlimR : liminfRightSlope F G j (e.symm (α_one, eu.symm t)) =
              (rightSlopeOn (fun s ↦
                (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal)
                (q : ℝ) t : EReal) := by
            unfold liminfRightSlope seqDiffQuotRight
            have heq_fn : ∀ n : ℕ,
                ((anchoredValueFun F G (Function.update (e.symm (α_one, eu.symm t)) j
                  ((e.symm (α_one, eu.symm t)) j + ((n : ℝ) + 1)⁻¹))).toReal -
                  (anchoredValueFun F G (e.symm (α_one, eu.symm t))).toReal) /
                  ((n : ℝ) + 1)⁻¹ =
                ((anchoredValueFun F_rest (fun _ : Unit ↦ G j)
                  (fun _ ↦ t + ((n : ℝ) + 1)⁻¹)).toReal -
                  (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)).toReal) /
                  ((n : ℝ) + 1)⁻¹ := fun n ↦ by
              rw [hj_eval, hupd_eq, hval_slice, hval_slice]
            simp_rw [heq_fn]
            exact liminf_coe_eq_of_tendsto htends.1
          have hlimL : limsupLeftSlope F G j (e.symm (α_one, eu.symm t)) =
              (leftSlopeOn (fun s ↦
                (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal)
                (p : ℝ) t : EReal) := by
            unfold limsupLeftSlope seqDiffQuotLeft
            have heq_fn : ∀ n : ℕ,
                ((anchoredValueFun F G (e.symm (α_one, eu.symm t))).toReal -
                  (anchoredValueFun F G (Function.update (e.symm (α_one, eu.symm t)) j
                    ((e.symm (α_one, eu.symm t)) j - ((n : ℝ) + 1)⁻¹))).toReal) /
                  ((n : ℝ) + 1)⁻¹ =
                ((anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)).toReal -
                  (anchoredValueFun F_rest (fun _ : Unit ↦ G j)
                    (fun _ ↦ t - ((n : ℝ) + 1)⁻¹)).toReal) /
                  ((n : ℝ) + 1)⁻¹ := fun n ↦ by
              rw [hj_eval, hupd_eq, hval_slice, hval_slice]
            simp_rw [heq_fn]
            exact limsup_coe_eq_of_tendsto htends.2
          rw [hlimR, hlimL, hslope_eq]
        · exact Or.inl ⟨htI, ht_int⟩
    · have hemp_slice : slice = ∅ := by
        ext t
        simp only [mem_empty_iff_false, iff_false]
        intro ht
        have hpos_all : e.symm (α_one, eu.symm t) ∈ posOrthantSet ι := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        apply hrest_pos
        intro i
        have hi := hpos_all i.val
        have heval : e.symm (α_one, eu.symm t) i.val = α_one i := by
          simp [e, i.property, MeasurableEquiv.piEquivPiSubtypeProd]
        rwa [heval] at hi
      rw [hemp_slice]
      exact countable_empty
  let E : Set (ι → ℝ) := ⋃ j : ι, Ej j
  refine ⟨E, iUnion_subset fun j _ h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
    measure_iUnion_null hEj_null, ?_⟩
  intro α ⟨hα_pos, hα_notE⟩ hV_gt
  have hex_j : ∀ j : ι, ∃ gj : ℝ,
      ∀ u : ℕ → U, IsAnchoredMinSeq F G α u →
        Tendsto (fun k ↦ withTopToEReal (G j (u k))) atTop (nhds (gj : EReal)) := by
    intro j
    have hnotEj : α ∉ Ej j := fun hmem ↦ hα_notE (mem_iUnion.mpr ⟨j, hmem⟩)
    have hnot_bdry : α ∉ BoundaryJ j := fun h ↦ hnotEj (Or.inl h)
    have hnot_jump : α ∉ JumpJ j := fun h ↦ hnotEj (Or.inr h)
    have hslope_eq : liminfRightSlope F G j α = limsupLeftSlope F G j α := by
      by_contra hne; exact hnot_jump ⟨hα_pos, hV_gt, hne⟩
    obtain ⟨m, hm_minus_pos, hm_minus_V, hm_plus_V⟩ :
        ∃ m : ℕ, 0 < α j - ((m : ℝ) + 1)⁻¹ ∧
          ⊥ < anchoredValueFun F G (Function.update α j (α j - ((m : ℝ) + 1)⁻¹)) ∧
          ⊥ < anchoredValueFun F G (Function.update α j (α j + ((m : ℝ) + 1)⁻¹)) := by
      by_contra hall
      push Not at hall
      exact hnot_bdry ⟨hα_pos, hV_gt, mem_iInter.mpr fun m h ↦ (hall m h.1 h.2.1).not_gt h.2.2⟩
    let F_rest : U → WithTop ℝ := fun u ↦
      F u + ∑ i : {i : ι // i ≠ j}, posSMulWithTop (α i.val) (G i.val u)
    have hobj_upd : ∀ (s : ℝ) (u : U),
        anchoredObj F G (Function.update α j s) u =
          anchoredObj F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s) u := fun s u ↦ by
      simp only [anchoredObj, F_rest, Fintype.univ_punit, Finset.sum_singleton, add_assoc]
      congr 1
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ i = j)
        (fun i ↦ posSMulWithTop (Function.update α j s i) (G i u))).symm
      rw [hsplit, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Function.update_of_ne i.property]
      · convert Finset.sum_eq_single (⟨j, rfl⟩ : {i : ι // i = j})
          (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext hi)))
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
        rw [Function.update_self]
    have hval_upd : ∀ s : ℝ,
        anchoredValueFun F G (Function.update α j s) =
          anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s) := fun s ↦ by
      unfold anchoredValueFun; simp_rw [hobj_upd]
    have hval_self : anchoredValueFun F G α =
        anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ α j) := by
      simpa using hval_upd (α j)
    have hdom1 : (anchoredDomain F_rest (fun _ : Unit ↦ G j)).Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hdom
      refine ⟨u₀, ?_, fun _ ↦ hu₀.2 j⟩
      simp only [F_rest, ne_eq, WithTop.add_eq_top, sum_withTop_eq_top_iff, not_or, not_exists,
        not_and, posSMulWithTop_eq_top_iff]
      exact ⟨hu₀.1, fun i _ ↦ hu₀.2 i.val⟩
    set h : ℝ := ((m : ℝ) + 1)⁻¹
    have hh_pos : 0 < h := inv_pos.mpr (by positivity)
    let a : ℝ := α j - h
    let b : ℝ := α j + h
    have hαj_mem : α j ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hI_conv : Convex ℝ {t ∈ Ioi (0 : ℝ) |
        ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)} :=
      convex_anchoredValueFun_gt_bot_one_param F_rest (G j)
    have ha_I : a ∈ {t ∈ Ioi (0 : ℝ) |
        ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)} :=
      ⟨hm_minus_pos, by simpa [hval_upd] using hm_minus_V⟩
    have hb_I : b ∈ {t ∈ Ioi (0 : ℝ) |
        ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t)} := by
      change 0 < α j + h ∧ ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ b)
      exact ⟨by linarith [hα_pos j], by simpa [hval_upd] using hm_plus_V⟩
    have hfin_ab : ∀ t ∈ Ioo a b,
        ⊥ < anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) ∧
        anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ t) < ⊤ := fun t ht ↦
      ⟨(hI_conv.ordConnected.out ha_I hb_I ⟨ht.1.le, ht.2.le⟩).2,
        anchoredValueFun_lt_top_of_nonempty hdom1 (fun _ ↦ t)⟩
    have hconc := concaveOn_anchoredValueFun_one_param F_rest (G j) (convex_Ioo a b) hfin_ab
    have htends := tendsto_seqDiffQuot_of_concave hαj_mem hconc
    have hlimR : liminfRightSlope F G j α =
        (rightSlopeOn (fun s ↦
          (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) b (α j) : EReal) := by
      unfold liminfRightSlope seqDiffQuotRight
      simp_rw [hval_upd, hval_self]
      exact liminf_coe_eq_of_tendsto htends.1
    have hlimL : limsupLeftSlope F G j α =
        (leftSlopeOn (fun s ↦
          (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) a (α j) : EReal) := by
      unfold limsupLeftSlope seqDiffQuotLeft
      simp_rw [hval_upd, hval_self]
      exact limsup_coe_eq_of_tendsto htends.2
    have hslope_ab :
        rightSlopeOn (fun s ↦
          (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) b (α j) =
        leftSlopeOn (fun s ↦
          (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) a (α j) := by
      apply EReal.coe_eq_coe_iff.mp
      rw [← hlimR, ← hlimL, hslope_eq]
    refine ⟨rightSlopeOn (fun s ↦
        (anchoredValueFun F_rest (fun _ : Unit ↦ G j) (fun _ ↦ s)).toReal) b (α j), ?_⟩
    intro u hu
    have hu' : IsAnchoredMinSeq F_rest (fun _ : Unit ↦ G j) (fun _ ↦ α j) u := by
      dsimp only [IsAnchoredMinSeq] at hu ⊢
      simp_rw [← hobj_upd, Function.update_eq_self]
      rw [← hval_self]
      exact hu
    exact tendsto_regularizer_of_slope_eq F_rest (G j) hαj_mem hfin_ab hslope_ab hu'
  choose g hg_lim using hex_j
  refine ⟨g, fun u hu j ↦ hg_lim j u hu, fun j u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  have hconst₁ : IsAnchoredMinSeq F G α (fun _ ↦ u₁) := by
    dsimp only [IsAnchoredMinSeq]; rw [mem_anchoredMinimizers_iff.mp hu₁]; exact tendsto_const_nhds
  have hconst₂ : IsAnchoredMinSeq F G α (fun _ ↦ u₂) := by
    dsimp only [IsAnchoredMinSeq]; rw [mem_anchoredMinimizers_iff.mp hu₂]; exact tendsto_const_nhds
  have heq₁ : withTopToEReal (G j u₁) = (g j : EReal) :=
    tendsto_nhds_unique tendsto_const_nhds (hg_lim j _ hconst₁)
  have heq₂ : withTopToEReal (G j u₂) = (g j : EReal) :=
    tendsto_nhds_unique tendsto_const_nhds (hg_lim j _ hconst₂)
  exact withTopToEReal_inj.mp (heq₁.trans heq₂.symm)

end MultiParamTradeoff

/-! ### Sharpness witness -/

section SharpnessWitness

/-- Sharpness of the exceptional set in `countable_exceptional_one_param`: for `F(u) = u` on
`[0, 1]` (`+∞` elsewhere) and `G₁(u) = 1 - u`, at `α = 1`, both `u₁ = 0` and `u₂ = 1` are
global minimizers of `F + α G₁` with `G₁(0) = 1 ≠ 0 = G₁(1)`. -/
theorem exists_nonunique_minimizer_tradeoff_at_one :
    ∃ (F G₁ : ℝ → WithTop ℝ),
      (anchoredDomain F (fun _ : Unit ↦ G₁)).Nonempty ∧
      (0 : ℝ) ∈ anchoredMinimizers F (fun _ : Unit ↦ G₁) (fun _ ↦ 1) ∧
      (1 : ℝ) ∈ anchoredMinimizers F (fun _ : Unit ↦ G₁) (fun _ ↦ 1) ∧
      G₁ 0 ≠ G₁ 1 := by
  let F : ℝ → WithTop ℝ := fun u ↦ if (0 : ℝ) ≤ u ∧ u ≤ (1 : ℝ) then ((u : ℝ) : WithTop ℝ) else ⊤
  let G₁ : ℝ → WithTop ℝ := fun u ↦ ((1 - u : ℝ) : WithTop ℝ)
  refine ⟨F, G₁, ⟨0, by simp [F], fun _ ↦ by simp [G₁]⟩, ?_, ?_, ?_⟩
  · rw [mem_anchoredMinimizers_iff]
    unfold anchoredValueFun
    apply le_antisymm
    · refine le_iInf fun u ↦ ?_
      dsimp only [anchoredObj, F, G₁]
      split_ifs with h0 hu
      · simp only [Fintype.univ_punit, Finset.sum_singleton, posSMulWithTop_coe, one_mul,
          ← WithTop.coe_add, add_sub_cancel, withTopToEReal_coe]
        exact (le_rfl : ((1 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal))
      · simp
      · exfalso; exact h0 ⟨le_rfl, zero_le_one⟩
      · exfalso; exact h0 ⟨le_rfl, zero_le_one⟩
    · exact iInf_le (fun u : ℝ ↦
        withTopToEReal (anchoredObj F (fun _ : Unit ↦ G₁) (fun _ ↦ 1) u)) (0 : ℝ)
  · rw [mem_anchoredMinimizers_iff]
    unfold anchoredValueFun
    apply le_antisymm
    · refine le_iInf fun u ↦ ?_
      dsimp only [anchoredObj, F, G₁]
      split_ifs with h1 hu
      · simp only [Fintype.univ_punit, Finset.sum_singleton, posSMulWithTop_coe, one_mul,
          ← WithTop.coe_add, add_sub_cancel, withTopToEReal_coe]
        exact (le_rfl : ((1 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal))
      · simp
      · exfalso; exact h1 ⟨zero_le_one, le_rfl⟩
      · exfalso; exact h1 ⟨zero_le_one, le_rfl⟩
    · exact iInf_le (fun u : ℝ ↦
        withTopToEReal (anchoredObj F (fun _ : Unit ↦ G₁) (fun _ ↦ 1) u)) (1 : ℝ)
  · intro h
    simp only [G₁, WithTop.coe_inj] at h
    linarith

end SharpnessWitness

end Multiobjective
