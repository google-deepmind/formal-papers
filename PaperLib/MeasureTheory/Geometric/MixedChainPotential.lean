module

public import PaperLib.MeasureTheory.Geometric.BoundedBilipCurve
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mixed-Edge Rising-Sun Chain Potentials and Asymmetric Metric Extension

This module develops the mixed-edge Rising-Sun chain potential and its asymmetric metric extension
used to flatten `1`-Lipschitz maps on arbitrary metric spaces `(X, d)`:

1. **Mixed-edge Rising-Sun chains (`mixedStepWeight`, `mixedChainGain`,
   `exists_mixedChain_gain_le`)**:
   defining the scale-`ρ` mixed step weight
   `w(a, b) = if dist a b ≤ ρ then ⟪φ b - φ a, v⟫_ℝ - β * dist a b` and otherwise
   `-max 0 ⟪φ a - φ b, v⟫_ℝ - β * dist a b`, every positive step forces `dist ≤ ρ`.
   Avoiding `[1, 1/β]`-bi-Lipschitz curve fragments of positive domain Lebesgue measure pushing
   `φ` at speed `≥ β` along `v` therefore yields a uniform bound
   `mixedChainGain φ v β ρ₀ x ≤ Δ` for some `ρ₀ > 0`, as well as the `ρ₀`-chain
   corollary `exists_chain_gain_le`.
2. **Mixed chain potential and asymmetric global extension (`mixedChainPotential`,
   `extMixedPotential`)**:
   on `F ⊆ X`, `u(x) := sSup {mixedChainGain φ v β ρ y | y_k = x}` satisfies
   `0 ≤ u x ≤ Δ`, `|⟪φ y - φ x, v⟫_ℝ - (u y - u x)| ≤ β * dist x y` when
   `dist x y ≤ ρ₀`, and the global bound
   `u y - u x ≤ max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y`.
   Its McShane-type extension `extMixedPotential φ F u v β : X → ℝ` agrees with `u` on `F`,
   vanishes outside the `(Δ / β)`-neighborhood of `F`, and preserves the one-sided bound
   globally on `X`.

## Main declarations

- `MeasureTheory.mixedStepWeight`, `MeasureTheory.mixedChainGain`,
  `MeasureTheory.IsRhoChain`, `MeasureTheory.chainLength`, `MeasureTheory.chainGain`.
- `MeasureTheory.exists_mixedChain_gain_le`, `MeasureTheory.exists_chain_gain_le`.
- `MeasureTheory.mixedChainPotential`, `MeasureTheory.abs_inner_sub_mixedChainPotential_le`,
  `MeasureTheory.mixedChainPotential_sub_le_max_inner_add`.
- `MeasureTheory.extMixedPotential`, `MeasureTheory.extMixedPotential_eq_of_mem`,
  `MeasureTheory.extMixedPotential_eq_zero_of_forall_dist_ge`,
  `MeasureTheory.extMixedPotential_sub_le`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Mixed-Edge Rising-Sun Chains and Uniform Gain Bounds -/

section MixedRisingSun

/-- Mixed-edge directional step weight at scale `ρ` with slope penalty `β`: uses
`⟪φ b - φ a, v⟫_ℝ - β * dist a b` on `ρ`-steps and
`-max 0 ⟪φ a - φ b, v⟫_ℝ - β * dist a b` on long jumps `dist a b > ρ`. -/
noncomputable def mixedStepWeight {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) (a b : X) : ℝ :=
  if dist a b ≤ ρ then ⟪φ b - φ a, v⟫_ℝ - β * dist a b
  else -max 0 ⟪φ a - φ b, v⟫_ℝ - β * dist a b

/-- Definitional unfolding of `mixedStepWeight`. -/
theorem mixedStepWeight_def {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) (a b : X) :
    mixedStepWeight φ v β ρ a b =
      if dist a b ≤ ρ then ⟪φ b - φ a, v⟫_ℝ - β * dist a b
      else -max 0 ⟪φ a - φ b, v⟫_ℝ - β * dist a b := rfl

/-- On short steps `dist a b ≤ ρ`, `mixedStepWeight` simplifies to
`⟪φ b - φ a, v⟫_ℝ - β * dist a b`. -/
@[simp]
theorem mixedStepWeight_of_dist_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) {a b : X} (hab : dist a b ≤ ρ) :
    mixedStepWeight φ v β ρ a b = ⟪φ b - φ a, v⟫_ℝ - β * dist a b := by
  simp [mixedStepWeight, hab]

/-- Diagonal value of `mixedStepWeight` when `0 ≤ ρ`. -/
theorem mixedStepWeight_self {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : X) :
    mixedStepWeight φ v β ρ a a = 0 := by
  simp [mixedStepWeight, hρ]

/-- Global upper bound on `mixedStepWeight` for all `a, b : X`. -/
theorem mixedStepWeight_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) (a b : X) :
    mixedStepWeight φ v β ρ a b ≤ ⟪φ b - φ a, v⟫_ℝ - β * dist a b := by
  rw [mixedStepWeight]
  split_ifs with h
  · exact le_rfl
  · have hneg : ⟪φ a - φ b, v⟫_ℝ = -⟪φ b - φ a, v⟫_ℝ := by
      rw [show φ a - φ b = -(φ b - φ a) by abel, inner_neg_left]
    rw [hneg]
    linarith [le_max_right (0 : ℝ) (-⟪φ b - φ a, v⟫_ℝ)]

/-- Global lower bound on `mixedStepWeight` for all `a, b : X`. -/
theorem le_mixedStepWeight {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) (a b : X) :
    -max 0 ⟪φ a - φ b, v⟫_ℝ - β * dist a b ≤ mixedStepWeight φ v β ρ a b := by
  rw [mixedStepWeight]
  split_ifs with h
  · have hneg : ⟪φ a - φ b, v⟫_ℝ = -⟪φ b - φ a, v⟫_ℝ := by
      rw [show φ a - φ b = -(φ b - φ a) by abel, inner_neg_left]
    rw [hneg]
    linarith [le_max_right (0 : ℝ) (-⟪φ b - φ a, v⟫_ℝ)]
  · exact le_rfl

/-- Any strictly positive `mixedStepWeight` (with `0 ≤ β`) forces `dist a b ≤ ρ`. -/
theorem dist_le_of_mixedStepWeight_pos {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : X → V} {v : V} {β ρ : ℝ} (hβ : 0 ≤ β) {a b : X}
    (hpos : 0 < mixedStepWeight φ v β ρ a b) : dist a b ≤ ρ := by
  by_contra hnot
  simp only [mixedStepWeight, ite_eq_right hnot] at hpos
  have h1 : 0 ≤ max 0 ⟪φ a - φ b, v⟫_ℝ := le_max_left _ _
  have h2 : 0 ≤ β * dist a b := mul_nonneg hβ dist_nonneg
  linarith

/-- Mixed-edge net gain along a finite chain `x : Fin (k + 1) → X`. -/
noncomputable def mixedChainGain {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) {k : ℕ} (x : Fin (k + 1) → X) : ℝ :=
  ∑ i : Fin k, mixedStepWeight φ v β ρ (x i.castSucc) (x i.succ)

/-- A finite sequence `x : Fin (k + 1) → X` is a `ρ`-chain if consecutive steps have
distance at most `ρ`. -/
def IsRhoChain {X : Type*} [PseudoMetricSpace X] (ρ : ℝ) {k : ℕ}
    (x : Fin (k + 1) → X) : Prop :=
  ∀ i : Fin k, dist (x i.castSucc) (x i.succ) ≤ ρ

/-- Total step length of a finite chain `x : Fin (k + 1) → X`. -/
def chainLength {X : Type*} [PseudoMetricSpace X] {k : ℕ} (x : Fin (k + 1) → X) : ℝ :=
  ∑ i : Fin k, dist (x i.castSucc) (x i.succ)

/-- Directional net gain `⟪φ (x_k) - φ (x_0), v⟫_ℝ - β * ∑ dist(x_i, x_{i+1})`
of a chain. -/
noncomputable def chainGain {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β : ℝ) {k : ℕ} (x : Fin (k + 1) → X) : ℝ :=
  ⟪φ (x (Fin.last k)) - φ (x 0), v⟫_ℝ - β * chainLength x

/-- Definitional unfolding of `mixedChainGain`. -/
theorem mixedChainGain_def {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) {k : ℕ} (x : Fin (k + 1) → X) :
    mixedChainGain φ v β ρ x =
      ∑ i : Fin k, mixedStepWeight φ v β ρ (x i.castSucc) (x i.succ) := rfl

/-- Definitional unfolding of `IsRhoChain`. -/
theorem IsRhoChain_def {X : Type*} [PseudoMetricSpace X] (ρ : ℝ) {k : ℕ}
    (x : Fin (k + 1) → X) :
    IsRhoChain ρ x ↔ ∀ i : Fin k, dist (x i.castSucc) (x i.succ) ≤ ρ := Iff.rfl

/-- Definitional unfolding of `chainLength`. -/
theorem chainLength_def {X : Type*} [PseudoMetricSpace X] {k : ℕ} (x : Fin (k + 1) → X) :
    chainLength x = ∑ i : Fin k, dist (x i.castSucc) (x i.succ) := rfl

/-- Definitional unfolding of `chainGain`. -/
theorem chainGain_def {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β : ℝ) {k : ℕ} (x : Fin (k + 1) → X) :
    chainGain φ v β x = ⟪φ (x (Fin.last k)) - φ (x 0), v⟫_ℝ - β * chainLength x := rfl

@[simp]
lemma mixedChainGain_zero {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) (x : Fin 1 → X) :
    mixedChainGain φ v β ρ x = 0 := by simp [mixedChainGain]

@[simp]
lemma chainLength_zero {X : Type*} [PseudoMetricSpace X] (x : Fin 1 → X) :
    chainLength x = 0 := by simp [chainLength]

@[simp]
lemma chainGain_zero {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β : ℝ) (x : Fin 1 → X) :
    chainGain φ v β x = 0 := by simp [chainGain]

lemma chainLength_nonneg {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (x : Fin (k + 1) → X) : 0 ≤ chainLength x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

private lemma sum_fin_succ_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ p : Fin m, (f p.succ - f p.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,
      show ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) from rfl,
      ih (fun p ↦ f p.castSucc), Fin.succ_last]
    have h0 : f ((0 : Fin (m + 1)).castSucc) = f 0 := by rw [Fin.castSucc_zero]
    rw [h0]; ring

private lemma dist_le_chainLength {X : Type*} [PseudoMetricSpace X] :
    ∀ {k : ℕ} (x : Fin (k + 1) → X), dist (x 0) (x (Fin.last k)) ≤ chainLength x
  | 0, x => by simp [chainLength]
  | k + 1, x => by
    rw [chainLength, Fin.sum_univ_castSucc, ← Fin.succ_last k]
    have hle := dist_le_chainLength (fun i : Fin (k + 1) ↦ x i.castSucc)
    change dist (x 0) (x (Fin.last k).castSucc) ≤
      ∑ i : Fin k, dist (x i.castSucc.castSucc) (x i.castSucc.succ) at hle
    exact (dist_triangle (x 0) (x (Fin.last k).castSucc) (x (Fin.last k).succ)).trans
      (add_le_add hle le_rfl)

/-- For any `ρ`-chain, `mixedChainGain` coincides with `chainGain`. -/
theorem mixedChainGain_eq_chainGain_of_isRhoChain {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) {k : ℕ} {x : Fin (k + 1) → X} (hx : IsRhoChain ρ x) :
    mixedChainGain φ v β ρ x = chainGain φ v β x := by
  rw [mixedChainGain]
  have hcongr : ∑ i : Fin k, mixedStepWeight φ v β ρ (x i.castSucc) (x i.succ) =
      ∑ i : Fin k, (⟪φ (x i.succ), v⟫_ℝ - ⟪φ (x i.castSucc), v⟫_ℝ -
        β * dist (x i.castSucc) (x i.succ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mixedStepWeight_of_dist_le φ v β ρ (hx i), inner_sub_left]
  rw [hcongr, Finset.sum_sub_distrib, sum_fin_succ_sub (fun i ↦ ⟪φ (x i), v⟫_ℝ),
    ← Finset.mul_sum, ← inner_sub_left]
  rfl

/-- For any finite chain, `mixedChainGain` is bounded above by `chainGain`. -/
theorem mixedChainGain_le_chainGain {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (v : V) (β ρ : ℝ) {k : ℕ} (x : Fin (k + 1) → X) :
    mixedChainGain φ v β ρ x ≤ chainGain φ v β x := by
  calc mixedChainGain φ v β ρ x
      ≤ ∑ i : Fin k, (⟪φ (x i.succ) - φ (x i.castSucc), v⟫_ℝ -
          β * dist (x i.castSucc) (x i.succ)) :=
        Finset.sum_le_sum fun i _ ↦ mixedStepWeight_le φ v β ρ (x i.castSucc) (x i.succ)
    _ = ∑ i : Fin k, (⟪φ (x i.succ), v⟫_ℝ - ⟪φ (x i.castSucc), v⟫_ℝ) -
          β * ∑ i : Fin k, dist (x i.castSucc) (x i.succ) := by
        simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = chainGain φ v β x := by
        rw [sum_fin_succ_sub (fun i ↦ ⟪φ (x i), v⟫_ℝ), ← inner_sub_left]; rfl

private lemma risingSun_extract_mixed {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Set X} (hF : IsCompact F) {φ : F → V} (hφ : LipschitzWith 1 φ)
    {v : V} (hv : ‖v‖ = 1)
    {β ρ : ℝ} (hβ0 : 0 < β) (hρ0 : 0 ≤ ρ) {k : ℕ} (x : Fin (k + 1) → F) :
    let Lmax := Metric.diam (Set.range φ) + 1
    ∃ (γ : BoundedBiLipCurve F (1 / β) Lmax) (m : ℕ) (τ : Fin (m + 1) → ℝ),
      Monotone τ ∧ τ 0 = 0 ∧ (∀ p : Fin (m + 1), τ p ∈ γ.dom) ∧
      (∀ s t, s ≤ t → ∀ hs : s ∈ γ.dom, ∀ ht : t ∈ γ.dom,
        (t - s) ≤ ⟪φ (γ.toFun ⟨t, ht⟩) - φ (γ.toFun ⟨s, hs⟩), v⟫_ℝ) ∧
      mixedChainGain φ v β ρ x ≤
        ∑ p : Fin m, min ρ ((1 / β) * (τ p.succ - τ p.castSucc)) := by
  classical
  intro Lmax
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let w : Fin k → ℝ := fun l ↦ mixedStepWeight φ v β ρ (x l.castSucc) (x l.succ)
  let S : Fin (k + 1) → ℝ := fun i ↦
    ∑ l : Fin k, if (l : ℕ) < (i : ℕ) then w l else 0
  let s : Fin (k + 1) → ℝ := fun i ↦
    ∑ l : Fin k, if (l : ℕ) < (i : ℕ) then dist (x l.castSucc) (x l.succ) else 0
  let t : Fin (k + 1) → ℝ := fun i ↦ β * s i
  have hS0 : S 0 = 0 := by simp [S]
  have hS_last : S (Fin.last k) = mixedChainGain φ v β ρ x := by
    simp [S, mixedChainGain, w, Fin.is_lt]
  have hs0 : s 0 = 0 := by simp [s]
  have hs_succ : ∀ i : Fin k, s i.succ = s i.castSucc + dist (x i.castSucc) (x i.succ) :=
    fun i ↦ by
      have hsingle : dist (x i.castSucc) (x i.succ) =
          ∑ l : Fin k, if l = i then dist (x l.castSucc) (x l.succ) else 0 := by simp
      dsimp only [s]; rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      rcases lt_trichotomy l.val i.val with hlt | heq | hgt
      · simp [hlt.le, hlt, show l ≠ i from fun h ↦ absurd (congrArg Fin.val h) hlt.ne]
      · obtain rfl : l = i := Fin.ext heq; simp
      · simp [not_le_of_gt hgt, not_lt_of_gt hgt,
          show l ≠ i from fun h ↦ absurd (congrArg Fin.val h) hgt.ne']
  have hS_succ : ∀ i : Fin k, S i.succ = S i.castSucc + w i := fun i ↦ by
    have hsingle : w i = ∑ l : Fin k, if l = i then w l else 0 := by simp
    dsimp only [S]; rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
    rcases lt_trichotomy l.val i.val with hlt | heq | hgt
    · simp [hlt.le, hlt, show l ≠ i from fun h ↦ absurd (congrArg Fin.val h) hlt.ne]
    · obtain rfl : l = i := Fin.ext heq; simp
    · simp [not_le_of_gt hgt, not_lt_of_gt hgt,
        show l ≠ i from fun h ↦ absurd (congrArg Fin.val h) hgt.ne']
  have hs_mono : Monotone s := fun a b hab ↦ Finset.sum_le_sum fun l _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact dist_nonneg
    · exact le_rfl
  have hs_dist_le : ∀ a b : Fin (k + 1), a ≤ b → dist (x a) (x b) ≤ s b - s a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing a with
    | zero => obtain rfl : a = b := Fin.ext (by omega); simp
    | succ d ih =>
      let a' : Fin (k + 1) := ⟨a.val + 1, by omega⟩
      let i : Fin k := ⟨a.val, by omega⟩
      have h2 : s a' = s a + dist (x a) (x a') := by
        simpa [show i.castSucc = a from Fin.ext rfl, show i.succ = a' from Fin.ext rfl] using
          hs_succ i
      linarith [dist_triangle (x a) (x a') (x b),
        ih a' (Fin.le_def.mpr (by dsimp [a']; omega)) (by dsimp [a']; omega)]
  have hS_sub_le : ∀ a b : Fin (k + 1), a ≤ b →
      S b - S a ≤ ⟪φ (x b) - φ (x a), v⟫_ℝ - (t b - t a) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing a with
    | zero => obtain rfl : a = b := Fin.ext (by omega); simp
    | succ d ih =>
      let a' : Fin (k + 1) := ⟨a.val + 1, by omega⟩
      let i : Fin k := ⟨a.val, by omega⟩
      have hi1 : i.castSucc = a := Fin.ext rfl
      have hi2 : i.succ = a' := Fin.ext rfl
      have hSa' : S a' = S a + w i := by simpa [hi1, hi2] using hS_succ i
      have hsa' : s a' = s a + dist (x a) (x a') := by simpa [hi1, hi2] using hs_succ i
      have hstep : w i ≤ ⟪φ (x a') - φ (x a), v⟫_ℝ - (t a' - t a) := by
        dsimp only [t, w]
        rw [hsa', ← mul_sub, add_sub_cancel_left, ← hi1, ← hi2]
        exact mixedStepWeight_le φ v β ρ (x i.castSucc) (x i.succ)
      have htail := ih a' (Fin.le_def.mpr (by dsimp [a']; omega)) (by dsimp [a']; omega)
      have hinner : ⟪φ (x b) - φ (x a), v⟫_ℝ =
          ⟪φ (x b) - φ (x a'), v⟫_ℝ + ⟪φ (x a') - φ (x a), v⟫_ℝ := by
        rw [← inner_add_left]; congr 1; abel
      linarith
  have hφ_lip : ∀ a b : F, ‖φ a - φ b‖ ≤ dist a b := fun a b ↦ by
    simpa [dist_eq_norm] using hφ.dist_le_mul a b
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_max_image Finset.univ S Finset.univ_nonempty
  let R : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ i ≤ iMax ∧ ∀ j ≤ i, S j ≤ S i
  have h0R : (0 : Fin (k + 1)) ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.zero_le _, fun j hj ↦ by rw [Fin.le_zero_iff.mp hj]⟩
  have hmaxR : iMax ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun j _ ↦ hiMax j (Finset.mem_univ _)⟩
  let N := R.card; have hN_pos : 0 < N := Finset.card_pos.mpr ⟨0, h0R⟩
  have hN_nz : NeZero N := ⟨hN_pos.ne'⟩; let m := N - 1
  let r : Fin N ↪o Fin (k + 1) := R.orderEmbOfFin rfl
  have hr_mem : ∀ p : Fin N, r p ∈ R := fun p ↦ R.orderEmbOfFin_mem rfl p
  have hr_range : Set.range r = (R : Set (Fin (k + 1))) := R.range_orderEmbOfFin rfl
  have hr0 : r 0 = 0 := by
    obtain ⟨p, hp⟩ : 0 ∈ Set.range r := hr_range.symm ▸ h0R
    exact Fin.le_zero_iff.mp (hp ▸ r.monotone (Fin.zero_le p))
  have hrmax : r ⟨m, by omega⟩ = iMax := by
    obtain ⟨p, hp⟩ : iMax ∈ Set.range r := hr_range.symm ▸ hmaxR
    exact le_antisymm (Finset.mem_filter.mp (hr_mem ⟨m, by omega⟩)).2.1
      ((le_of_eq hp.symm).trans (r.monotone (Nat.le_sub_one_of_lt p.isLt)))
  have ht_mono : Monotone (fun p ↦ t (r p)) := fun p q hpq ↦
    mul_le_mul_of_nonneg_left (hs_mono (r.monotone hpq)) hβ0.le
  have ht_ge_dist (p q : Fin N) (hpq : p ≤ q) :
      t (r q) - t (r p) ≤ ⟪φ (x (r q)) - φ (x (r p)), v⟫_ℝ := by
    have hgap := (Finset.mem_filter.mp (hr_mem q)).2.2 (r p) (r.monotone hpq)
    have hsub := hS_sub_le (r p) (r q) (r.monotone hpq)
    linarith
  have ht_bilip (p q : Fin N) : |t (r q) - t (r p)| ≤ dist (x (r q)) (x (r p)) ∧
      dist (x (r q)) (x (r p)) ≤ (1 / β) * |t (r q) - t (r p)| := by
    wlog hpq : p ≤ q generalizing p q
    · obtain ⟨h1, h2⟩ := this q p ((le_total p q).resolve_left hpq)
      rw [abs_sub_comm, dist_comm]; exact ⟨h1, h2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (ht_mono hpq))]
    refine ⟨(ht_ge_dist p q hpq).trans ((real_inner_le_norm _ _).trans
      (by rw [hv, mul_one]; exact hφ_lip _ _)), ?_⟩
    calc dist (x (r q)) (x (r p)) = dist (x (r p)) (x (r q)) := dist_comm _ _
      _ ≤ s (r q) - s (r p) := hs_dist_le (r p) (r q) (r.monotone hpq)
      _ = (1 / β) * (t (r q) - t (r p)) := by dsimp [t]; field_simp [hβ0.ne']
  have hF_bdd : Bornology.IsBounded (Set.range φ) := (isCompact_range hφ.continuous).isBounded
  have ht0 : t (r 0) = 0 := by dsimp only [t]; rw [hr0, hs0, mul_zero]
  have ht_Lmax : ∀ p : Fin N, t (r p) ∈ Icc 0 Lmax := fun p ↦
    ⟨ht0 ▸ ht_mono (Fin.zero_le p), by
      calc t (r p) = t (r p) - t (r 0) := by rw [ht0, sub_zero]
        _ ≤ ⟪φ (x (r p)) - φ (x (r 0)), v⟫_ℝ := ht_ge_dist 0 p (Fin.zero_le p)
        _ ≤ ‖φ (x (r p)) - φ (x (r 0))‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ Metric.diam (Set.range φ) * 1 := by
            rw [hv, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right
              (Metric.dist_le_diam_of_mem hF_bdd ⟨_, rfl⟩ ⟨_, rfl⟩) zero_le_one
        _ ≤ Lmax := by dsimp [Lmax]; linarith⟩
  let dom : Set ℝ := Set.range fun p : Fin N ↦ t (r p)
  have hex : ∀ u : dom, ∃ p : Fin N, t (r p) = u.val := fun u ↦ u.property
  let toFun : dom → F := fun u ↦ x (r (hex u).choose)
  have htoFun_eq : ∀ p : Fin N, toFun ⟨t (r p), p, rfl⟩ = x (r p) := fun p ↦ by
    have hd := (ht_bilip p (hex ⟨t (r p), p, rfl⟩).choose).2
    rw [(hex ⟨t (r p), p, rfl⟩).choose_spec, sub_self, abs_zero, mul_zero] at hd
    dsimp only [toFun]; exact dist_le_zero.mp hd
  let γ : BoundedBiLipCurve F (1 / β) Lmax :=
    { dom := dom, dom_nonempty := ⟨t (r 0), 0, rfl⟩,
      dom_isCompact := (Set.finite_range _).isCompact,
      dom_subset := by rintro _ ⟨p, rfl⟩; exact ht_Lmax p, toFun := toFun,
      dist_ge := fun a b ↦ by
        rw [show a.val = t (r (hex a).choose) from (hex a).choose_spec.symm,
          show b.val = t (r (hex b).choose) from (hex b).choose_spec.symm]
        exact (ht_bilip _ _).1,
      dist_le := fun a b ↦ by
        rw [show a.val = t (r (hex a).choose) from (hex a).choose_spec.symm,
          show b.val = t (r (hex b).choose) from (hex b).choose_spec.symm]
        exact (ht_bilip _ _).2 }
  let τ : Fin (m + 1) → ℝ := fun p ↦ t (r ⟨p.val, by omega⟩)
  refine ⟨γ, m, τ, fun p q hpq ↦ ht_mono (Fin.le_def.mpr hpq), ht0,
    fun p ↦ ⟨⟨p.val, by omega⟩, rfl⟩, ?_, ?_⟩
  · rintro _ _ hu ⟨p, rfl⟩ ⟨q, rfl⟩
    change t (r q) - t (r p) ≤
      ⟪φ (toFun ⟨t (r q), q, rfl⟩) - φ (toFun ⟨t (r p), p, rfl⟩), v⟫_ℝ
    rw [htoFun_eq q, htoFun_eq p]
    rcases le_total p q with hpq | hqp
    · exact ht_ge_dist p q hpq
    · have heq : t (r p) = t (r q) := le_antisymm hu (ht_mono hqp)
      have hd := (ht_bilip p q).2; rw [heq, sub_self, abs_zero, mul_zero] at hd
      rw [dist_le_zero.mp hd, heq, sub_self, sub_self, inner_zero_left]
  · have hgain_le : mixedChainGain φ v β ρ x ≤ S iMax :=
      hS_last ▸ hiMax (Fin.last k) (Finset.mem_univ _)
    have htele :
        ∑ p : Fin m, (S (r ⟨p.val + 1, by omega⟩) - S (r ⟨p.val, by omega⟩)) = S iMax := by
      have h0 : S (r 0) = 0 := by rw [hr0, hS0]
      have hsub := sum_fin_succ_sub (fun p : Fin (m + 1) ↦ S (r ⟨p.val, by omega⟩))
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, hrmax] at hsub
      rwa [show (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin N) = 0 from rfl, h0, sub_zero] at hsub
    refine hgain_le.trans (htele ▸ Finset.sum_le_sum fun p _ ↦ ?_)
    let pa : Fin N := ⟨p.val, by omega⟩; let pb : Fin N := ⟨p.val + 1, by omega⟩
    have hpab : r pa < r pb := r.strictMono (Fin.lt_def.mpr (by dsimp [pa, pb]; omega))
    have h_pred : ∀ (j : ℕ) (hjb : j < (r pb).val),
        S ⟨j, by omega⟩ ≤ S (r pa) := fun j ↦ by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hjb
        by_cases hja : j ≤ (r pa).val
        · exact (Finset.mem_filter.mp (hr_mem pa)).2.2 ⟨j, by omega⟩ hja
        · have hj_notR : (⟨j, by omega⟩ : Fin (k + 1)) ∉ R := fun hjR ↦ by
            rw [← Finset.mem_coe, ← hr_range] at hjR; obtain ⟨q, hq⟩ := hjR
            have hqa : pa.val < q.val := Fin.lt_def.mp (r.strictMono.lt_iff_lt.mp
              (by rw [hq]; exact Fin.lt_def.mpr (lt_of_not_ge hja)))
            have hqb : q.val < pb.val := Fin.lt_def.mp (r.strictMono.lt_iff_lt.mp
              (by rw [hq]; exact Fin.lt_def.mpr hjb))
            dsimp [pa, pb] at hqa hqb; omega
          have hnot_rec :
              ¬ ∀ j' ≤ (⟨j, by omega⟩ : Fin (k + 1)), S j' ≤ S ⟨j, by omega⟩ :=
            fun h ↦ hj_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Fin.le_def.mpr hjb.le).trans (Finset.mem_filter.mp (hr_mem pb)).2.1, h⟩)
          push Not at hnot_rec; obtain ⟨j', hj'1, hj'2⟩ := hnot_rec
          have hj'lt : j'.val < j :=
            lt_of_le_of_ne hj'1 fun h ↦ hj'2.ne (congrArg S (Fin.ext h.symm))
          exact (hj'2.trans_le (ih j'.val hj'lt (hj'lt.trans hjb))).le
    let pred : Fin (k + 1) := ⟨(r pb).val - 1, by omega⟩
    have hpred_le : S pred ≤ S (r pa) := h_pred ((r pb).val - 1) (by omega)
    have hstep_t : S (r pb) - S (r pa) ≤ (1 / β) * (τ p.succ - τ p.castSucc) := by
      have hdt : 0 ≤ τ p.succ - τ p.castSucc :=
        sub_nonneg.mpr (ht_mono (by dsimp [pa, pb]; exact Fin.le_def.mpr (Nat.le_succ _)))
      have h1 : S (r pb) - S (r pa) ≤
          ⟪φ (x (r pb)) - φ (x (r pa)), v⟫_ℝ - (τ p.succ - τ p.castSucc) :=
        hS_sub_le (r pa) (r pb) hpab.le
      have h2 : ⟪φ (x (r pb)) - φ (x (r pa)), v⟫_ℝ ≤ dist (x (r pb)) (x (r pa)) :=
        (real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hφ_lip _ _)
      have h3 : dist (x (r pb)) (x (r pa)) ≤ (1 / β) * (τ p.succ - τ p.castSucc) := by
        have h3' := (ht_bilip pa pb).2
        simp only [τ, Fin.val_succ, Fin.val_castSucc] at hdt ⊢; rwa [abs_of_nonneg hdt] at h3'
      linarith
    have hstep_rho : S (r pb) - S (r pa) ≤ ρ := by
      rcases le_or_gt (S (r pb) - S (r pa)) 0 with hle0 | hpos0
      · exact hle0.trans hρ0
      · let idx : Fin k := ⟨(r pb).val - 1, by omega⟩
        have hidx1 : idx.castSucc = pred := Fin.ext rfl
        have hidx2 : idx.succ = r pb := Fin.ext (by dsimp [idx]; omega)
        have hS_step : S (r pb) - S (r pa) ≤ w idx := by
          have hseq : S (r pb) = S pred + w idx := by simpa [hidx1, hidx2] using hS_succ idx
          linarith
        have hw_pos : 0 < mixedStepWeight φ v β ρ (x idx.castSucc) (x idx.succ) :=
          hpos0.trans_le hS_step
        have hdist_le : dist (x idx.castSucc) (x idx.succ) ≤ ρ :=
          dist_le_of_mixedStepWeight_pos hβ0.le hw_pos
        have hw_le_dist : w idx ≤ dist (x idx.castSucc) (x idx.succ) := by
          have hw1 : w idx ≤ ⟪φ (x idx.succ) - φ (x idx.castSucc), v⟫_ℝ -
              β * dist (x idx.castSucc) (x idx.succ) :=
            mixedStepWeight_le φ v β ρ (x idx.castSucc) (x idx.succ)
          have hw2 : ⟪φ (x idx.succ) - φ (x idx.castSucc), v⟫_ℝ ≤
              dist (x idx.castSucc) (x idx.succ) :=
            (real_inner_le_norm _ _).trans (by
              rw [hv, mul_one, dist_comm]; exact hφ_lip _ _)
          have hw3 : 0 ≤ β * dist (x idx.castSucc) (x idx.succ) :=
            mul_nonneg hβ0.le dist_nonneg
          linarith
        exact hS_step.trans (hw_le_dist.trans hdist_le)
    exact le_min hstep_rho hstep_t

/-- **Uniform Mixed-Edge Rising-Sun chain-gain bound**: if compact `F ⊆ X` avoids
`[1, 1/β]`-bi-Lipschitz curve fragments of positive domain Lebesgue measure pushing `φ` at
speed `≥ β` along `v`, then for every `Δ > 0`, there exists `ρ₀ > 0` such that every finite
chain in `F` has mixed-edge gain `mixedChainGain φ v β ρ₀ x ≤ Δ`. -/
theorem exists_mixedChain_gain_le {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Set X} (hF : IsCompact F) {φ : F → V} (hφ : LipschitzWith 1 φ)
    {v : V} (hv : ‖v‖ = 1)
    {β Δ : ℝ} (hβ0 : 0 < β) (hΔ : 0 < Δ)
    (havoid : ∀ γ : BoundedBiLipCurve F (1 / β) (Metric.diam (Set.range φ) + 1),
      (∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
        β * ((t : ℝ) - (s : ℝ)) ≤ ⟪φ (γ.toFun t) - φ (γ.toFun s), v⟫_ℝ) →
      volume γ.dom = 0) :
    ∃ ρ₀ > 0,
      ∀ (k : ℕ) (x : Fin (k + 1) → F), mixedChainGain φ v β ρ₀ x ≤ Δ := by
  by_cases hβ1 : 1 ≤ β
  · refine ⟨1, one_pos, fun k x ↦ ?_⟩
    have h1 : ⟪φ (x (Fin.last k)) - φ (x 0), v⟫_ℝ ≤ chainLength x :=
      (real_inner_le_norm _ _).trans (by
        rw [hv, mul_one, ← dist_eq_norm, dist_comm]
        have hlip := hφ.dist_le_mul (x 0) (x (Fin.last k))
        rw [NNReal.coe_one, one_mul] at hlip
        exact hlip.trans (dist_le_chainLength x))
    have hcg : chainGain φ v β x ≤ 0 := by
      have hlen : chainLength x ≤ β * chainLength x :=
        le_mul_of_one_le_left (chainLength_nonneg x) hβ1
      have hcg_def : chainGain φ v β x =
          ⟪φ (x (Fin.last k)) - φ (x 0), v⟫_ℝ - β * chainLength x := rfl
      linarith
    exact (mixedChainGain_le_chainGain φ v β 1 x).trans (hcg.trans hΔ.le)
  · by_contra! hneg
    choose kn xn hxn_gain using fun n : ℕ ↦ hneg (1 / (n + 1 : ℝ)) (by positivity)
    have hex_γ :
        ∀ n : ℕ, ∃ (γ : BoundedBiLipCurve F (1 / β) (Metric.diam (Set.range φ) + 1))
          (m : ℕ) (τ : Fin (m + 1) → ℝ),
          Monotone τ ∧ τ 0 = 0 ∧ (∀ p : Fin (m + 1), τ p ∈ γ.dom) ∧
          (∀ s t, s ≤ t → ∀ hs : s ∈ γ.dom, ∀ ht : t ∈ γ.dom,
            (t - s) ≤ ⟪φ (γ.toFun ⟨t, ht⟩) - φ (γ.toFun ⟨s, hs⟩), v⟫_ℝ) ∧
          Δ < ∑ p : Fin m, min (1 / (n + 1 : ℝ)) ((1 / β) * (τ p.succ - τ p.castSucc)) :=
      fun n ↦ by
        obtain ⟨γ, m, τ, h1, h2, h3, h4, h5⟩ := risingSun_extract_mixed hF hφ hv hβ0
          (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ)) (xn n)
        exact ⟨γ, m, τ, h1, h2, h3, h4, (hxn_gain n).trans_le h5⟩
    choose γn mn τn hτ_mono hτ0 hτ_mem hspeed hsum_gt using hex_γ
    have : CompactSpace F := isCompact_iff_compactSpace.mp hF
    obtain ⟨γ, -, ψ, hψ_mono, hψ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (γn n))
    have hγ_cone : ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
        β * ((t : ℝ) - (s : ℝ)) ≤ ⟪φ (γ.toFun t) - φ (γ.toFun s), v⟫_ℝ := by
      have hlim := (BoundedBiLipCurve.isClosed_directionalSpeed (K := F) (M := 1 / β)
        (Lmax := Metric.diam (Set.range φ) + 1) hφ.continuous v 1).mem_of_tendsto hψ_tend
        (Eventually.of_forall fun n s t hst ↦ by
          simpa using hspeed (ψ n) s t hst s.property t.property)
      intro s t hst; have := hlim s t hst
      have hst0 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
      nlinarith [lt_of_not_ge hβ1]
    let Lmax := Metric.diam (Set.range φ) + 1
    have hLmax_pos : 0 < Lmax := by linarith [Metric.diam_nonneg (s := Set.range φ)]
    obtain ⟨U, hdomU, hU_open, hU_lt⟩ := γ.dom_isCompact.exists_isOpen_lt_of_lt
      (ENNReal.ofReal (β * Δ / 4))
      (by rw [havoid γ hγ_cone]; exact ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨ε, hε_pos, hthick⟩ := γ.dom_isCompact.exists_thickening_subset_open hU_open hdomU
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hψ_tend (ε / 2) (half_pos hε_pos)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * Lmax / (ε * Δ))
    let n := max N₁ N₂; have hn_dist := hN₁ n (le_max_left _ _)
    have hn_le : N₂ ≤ ψ n := (le_max_right N₁ N₂).trans (hψ_mono.id_le n)
    let m := mn (ψ n); let τ := τn (ψ n)
    let Sshort := Finset.univ.filter fun p : Fin m ↦ τ p.succ - τ p.castSucc < ε / 2
    let Slong := Finset.univ.filter fun p : Fin m ↦ ε / 2 ≤ τ p.succ - τ p.castSucc
    have hsplit :
        ∑ p : Fin m, min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc)) =
          (∑ p ∈ Sshort,
              min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc))) +
            (∑ p ∈ Slong,
              min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin m ↦ τ p.succ - τ p.castSucc < ε / 2)]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext p; simp [Slong, not_lt]
    have hshort_le : ∑ p ∈ Sshort,
        min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc)) < Δ / 4 := by
      have hsub_U : ∀ p ∈ Sshort, Ioo (τ p.castSucc) (τ p.succ) ⊆ U := fun p hp z hz ↦ by
        have hp_lt : τ p.succ - τ p.castSucc < ε / 2 := (Finset.mem_filter.mp hp).2
        obtain ⟨s, hs_t, _⟩ := BoundedBiLipCurve.exists_graph_coord_lt hn_dist
          ⟨τ p.castSucc, hτ_mem (ψ n) p.castSucc⟩
        refine hthick (Metric.mem_thickening_iff.mpr ⟨(s : ℝ), s.property, ?_⟩)
        rw [Real.dist_eq]
        have hzs : |z - τ p.castSucc| < ε / 2 :=
          abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        linarith [abs_sub_le z (τ p.castSucc) (s : ℝ), hs_t]
      have hdisj : (Sshort : Set (Fin m)).PairwiseDisjoint
          (fun p ↦ Ioo (τ p.castSucc) (τ p.succ)) := by
        intro p _ q _ hpq
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · rw [Function.onFun, Set.disjoint_left]; intro z hzp hzq
          have hle := hτ_mono (ψ n)
            (Fin.le_def.mpr (show (p.succ : Fin (m + 1)).val ≤ q.castSucc.val from hlt))
          linarith [hzp.2, hzq.1]
        · exact (hpq rfl).elim
        · rw [Function.onFun, Set.disjoint_left]; intro z hzp hzq
          have hle := hτ_mono (ψ n)
            (Fin.le_def.mpr (show (q.succ : Fin (m + 1)).val ≤ p.castSucc.val from hgt))
          linarith [hzp.1, hzq.2]
      have hvol_sum : ∑ p ∈ Sshort, volume (Ioo (τ p.castSucc) (τ p.succ)) ≤ volume U := by
        rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
        exact measure_mono (iUnion₂_subset hsub_U)
      have hlen_sum : ∑ p ∈ Sshort, (τ p.succ - τ p.castSucc) < β * Δ / 4 :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp <| by
          rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            sub_nonneg.mpr (hτ_mono (ψ n) (Fin.le_def.mpr (Nat.le_succ _)))]
          simp_rw [← Real.volume_Ioo]; exact hvol_sum.trans_lt hU_lt
      calc ∑ p ∈ Sshort, min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc))
          ≤ (1 / β) * ∑ p ∈ Sshort, (τ p.succ - τ p.castSucc) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ min_le_right _ _
        _ < (1 / β) * (β * Δ / 4) := mul_lt_mul_of_pos_left hlen_sum (by positivity)
        _ = Δ / 4 := by field_simp [hβ0.ne']
    have hlong_le : ∑ p ∈ Slong,
        min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc)) < Δ / 2 := by
      have htot_len : ∑ p ∈ Slong, (τ p.succ - τ p.castSucc) ≤ Lmax := by
        have h1 : ∑ p ∈ Slong, (τ p.succ - τ p.castSucc) ≤
            ∑ p : Fin m, (τ p.succ - τ p.castSucc) :=
          Finset.sum_le_univ_sum_of_nonneg fun p ↦
            sub_nonneg.mpr (hτ_mono (ψ n) (Fin.le_def.mpr (Nat.le_succ _)))
        have hdom_last := (γn (ψ n)).dom_subset (hτ_mem (ψ n) (Fin.last m))
        linarith [hτ0 (ψ n), hdom_last.2, sum_fin_succ_sub τ]
      have hcard2 : (Slong.card : ℝ) ≤ 2 * Lmax / ε := by
        rw [le_div_iff₀ hε_pos]
        have hcard :
            (Slong.card : ℝ) * (ε / 2) ≤ ∑ p ∈ Slong, (τ p.succ - τ p.castSucc) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
        linarith
      have hN2_lt : 4 * Lmax / (ε * Δ) < (ψ n : ℝ) + 1 := by
        have : (N₂ : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.mpr hn_le; linarith
      calc ∑ p ∈ Slong, min (1 / ((ψ n : ℝ) + 1)) ((1 / β) * (τ p.succ - τ p.castSucc))
          ≤ (Slong.card : ℝ) * (1 / ((ψ n : ℝ) + 1)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ ≤ (2 * Lmax / ε) * (1 / ((ψ n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard2 (by positivity)
        _ < (2 * Lmax / ε) * (ε * Δ / (4 * Lmax)) := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
            simpa [inv_div] using hN2_lt
        _ = Δ / 2 := by field_simp [hLmax_pos.ne', hε_pos.ne']; norm_num
    linarith [hsum_gt (ψ n)]

/-- Uniform Rising-Sun `ρ₀`-chain-gain bound deduced as a corollary of
`exists_mixedChain_gain_le`. -/
theorem exists_chain_gain_le {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Set X} (hF : IsCompact F) {φ : F → V} (hφ : LipschitzWith 1 φ)
    {v : V} (hv : ‖v‖ = 1)
    {β Δ : ℝ} (hβ0 : 0 < β) (hΔ : 0 < Δ)
    (havoid : ∀ γ : BoundedBiLipCurve F (1 / β) (Metric.diam (Set.range φ) + 1),
      (∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
        β * ((t : ℝ) - (s : ℝ)) ≤ ⟪φ (γ.toFun t) - φ (γ.toFun s), v⟫_ℝ) →
      volume γ.dom = 0) :
    ∃ ρ₀ > 0, ∀ (k : ℕ) (x : Fin (k + 1) → F), IsRhoChain ρ₀ x →
      chainGain φ v β x ≤ Δ := by
  obtain ⟨ρ₀, hρ₀, hbound⟩ := exists_mixedChain_gain_le hF hφ hv hβ0 hΔ havoid
  refine ⟨ρ₀, hρ₀, fun k x hx ↦ ?_⟩
  rw [← mixedChainGain_eq_chainGain_of_isRhoChain φ v β ρ₀ hx]
  exact hbound k x

end MixedRisingSun

/-! ### Part 2: Mixed Chain Potential and Asymmetric Global Extension -/

section MixedPotential

/-- Set of mixed-edge gains over all finite chains in `F` ending at `x`. -/
def mixedChainPotentialSet {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) (x : F) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (y : Fin (k + 1) → F),
    y (Fin.last k) = x ∧ r = mixedChainGain (fun z : F ↦ φ z) v β ρ y}

/-- Mixed-edge chain potential `u(x) = sSup {mixedChainGain φ v β ρ y | y_k = x}`. -/
noncomputable def mixedChainPotential {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) (x : F) : ℝ :=
  sSup (mixedChainPotentialSet φ F v β ρ x)

/-- Definitional unfolding of `mixedChainPotential`. -/
theorem mixedChainPotential_def {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) (x : F) :
    mixedChainPotential φ F v β ρ x = sSup (mixedChainPotentialSet φ F v β ρ x) := rfl

lemma zero_mem_mixedChainPotentialSet {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) (x : F) :
    (0 : ℝ) ∈ mixedChainPotentialSet φ F v β ρ x :=
  ⟨0, fun _ ↦ x, rfl, by simp⟩

lemma bddAbove_mixedChainPotentialSet_of_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : X → V} {F : Set X} {v : V} {β ρ Δ : ℝ}
    (hbound : ∀ (k : ℕ) (y : Fin (k + 1) → F),
      mixedChainGain (fun z : F ↦ φ z) v β ρ y ≤ Δ)
    (x : F) : BddAbove (mixedChainPotentialSet φ F v β ρ x) :=
  ⟨Δ, by rintro _ ⟨k, y, _, rfl⟩; exact hbound k y⟩

theorem mixedChainPotential_nonneg {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : X → V} {F : Set X} {v : V} {β ρ Δ : ℝ}
    (hbound : ∀ (k : ℕ) (y : Fin (k + 1) → F),
      mixedChainGain (fun z : F ↦ φ z) v β ρ y ≤ Δ)
    (x : F) : 0 ≤ mixedChainPotential φ F v β ρ x :=
  le_csSup (bddAbove_mixedChainPotentialSet_of_le hbound x)
    (zero_mem_mixedChainPotentialSet φ F v β ρ x)

theorem mixedChainPotential_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ : X → V} {F : Set X} {v : V} {β ρ Δ : ℝ}
    (hbound : ∀ (k : ℕ) (y : Fin (k + 1) → F),
      mixedChainGain (fun z : F ↦ φ z) v β ρ y ≤ Δ)
    (x : F) : mixedChainPotential φ F v β ρ x ≤ Δ :=
  csSup_le ⟨0, zero_mem_mixedChainPotentialSet φ F v β ρ x⟩
    (by rintro _ ⟨k, y, _, rfl⟩; exact hbound k y)

theorem mixedChainPotential_oneStep_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) {x y : F}
    (hbdd : BddAbove (mixedChainPotentialSet φ F v β ρ y)) :
    mixedChainPotential φ F v β ρ x + mixedStepWeight φ v β ρ x.val y.val ≤
      mixedChainPotential φ F v β ρ y := by
  rw [show mixedChainPotential φ F v β ρ x + mixedStepWeight φ v β ρ x.val y.val ≤
      mixedChainPotential φ F v β ρ y ↔
    mixedChainPotential φ F v β ρ x ≤
      mixedChainPotential φ F v β ρ y - mixedStepWeight φ v β ρ x.val y.val
    by constructor <;> intro h <;> linarith]
  refine csSup_le ⟨0, zero_mem_mixedChainPotentialSet φ F v β ρ x⟩ ?_
  rintro _ ⟨k, z, hz_last, rfl⟩
  let z' : Fin (k + 2) → F := fun i ↦
    if hi : i.val ≤ k then z ⟨i.val, Nat.lt_succ_of_le hi⟩ else y
  have hz'_last : z' (Fin.last (k + 1)) = y := by
    have hnot : ¬ (Fin.last (k + 1)).val ≤ k := by simp
    simp only [z', dite_eq_right hnot]
  have hgain : mixedChainGain (fun w : F ↦ φ w) v β ρ z' =
      mixedChainGain (fun w : F ↦ φ w) v β ρ z + mixedStepWeight φ v β ρ x.val y.val := by
    rw [mixedChainGain, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin k, mixedStepWeight (fun w : F ↦ φ w) v β ρ
        (z' i.castSucc.castSucc) (z' i.castSucc.succ) =
        mixedChainGain (fun w : F ↦ φ w) v β ρ z := Finset.sum_congr rfl fun i _ ↦ by
      have hi1 : i.castSucc.castSucc.val ≤ k := i.isLt.le
      have hi2 : i.castSucc.succ.val ≤ k := i.isLt
      simp only [z', dite_eq_left hi1, dite_eq_left hi2]; rfl
    have hlast : mixedStepWeight (fun w : F ↦ φ w) v β ρ
        (z' (Fin.last k).castSucc) (z' (Fin.last k).succ) =
        mixedStepWeight φ v β ρ x.val y.val := by
      have hi1 : (Fin.last k : Fin (k + 1)).castSucc.val ≤ k := by simp
      have hi2 : ¬ (Fin.last k : Fin (k + 1)).succ.val ≤ k := by simp
      simp only [z', dite_eq_left hi1, dite_eq_right hi2]
      have hzk : z ⟨(Fin.last k : Fin (k + 1)).castSucc.val, Nat.lt_succ_of_le hi1⟩ = x := by
        rw [← hz_last]; congr 1
      rw [hzk]
      simp [mixedStepWeight, Subtype.dist_eq]
    rw [hsum, hlast]
  have hle : mixedChainGain (fun w : F ↦ φ w) v β ρ z' ≤
      mixedChainPotential φ F v β ρ y :=
    le_csSup hbdd ⟨k + 1, z', hz'_last, rfl⟩
  linarith

/-- Local flattening bound for `mixedChainPotential` at scale `dist x y ≤ ρ₀`. -/
theorem abs_inner_sub_mixedChainPotential_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) {x y : F}
    (hx_bdd : BddAbove (mixedChainPotentialSet φ F v β ρ x))
    (hy_bdd : BddAbove (mixedChainPotentialSet φ F v β ρ y)) (hxy : dist x y ≤ ρ) :
    |⟪φ y.val - φ x.val, v⟫_ℝ -
        (mixedChainPotential φ F v β ρ y - mixedChainPotential φ F v β ρ x)| ≤
      β * dist x y := by
  have h1 := mixedChainPotential_oneStep_le φ F v β ρ (x := x) (y := y) hy_bdd
  have h2 := mixedChainPotential_oneStep_le φ F v β ρ (x := y) (y := x) hx_bdd
  rw [mixedStepWeight_of_dist_le φ v β ρ hxy] at h1
  rw [mixedStepWeight_of_dist_le φ v β ρ (by rw [dist_comm]; exact hxy)] at h2
  rw [dist_comm y.val x.val, show φ x.val - φ y.val =
      -(φ y.val - φ x.val) by abel, inner_neg_left] at h2
  have hdist : dist x.val y.val = dist x y := rfl
  rw [hdist] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global one-sided bound on `F` (without any `ρ` restriction):
`u y - u x ≤ max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y`. -/
theorem mixedChainPotential_sub_le_max_inner_add {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (v : V) (β ρ : ℝ) {x y : F}
    (hx_bdd : BddAbove (mixedChainPotentialSet φ F v β ρ x)) :
    mixedChainPotential φ F v β ρ y - mixedChainPotential φ F v β ρ x ≤
      max 0 ⟪φ y.val - φ x.val, v⟫_ℝ + β * dist x y := by
  have hstep := mixedChainPotential_oneStep_le φ F v β ρ (x := y) (y := x) hx_bdd
  have hlow := le_mixedStepWeight φ v β ρ y.val x.val
  rw [dist_comm y.val x.val] at hlow
  have hlow' : -max 0 ⟪φ y.val - φ x.val, v⟫_ℝ - β * dist x y ≤
      mixedStepWeight φ v β ρ y.val x.val := hlow
  linarith

/-- Asymmetric global metric extension of a potential `u : F → ℝ` from `F ⊆ X` to `X`:
`U(x) = max 0 (sSup {u y - max 0 ⟪φ y - φ x, v⟫_ℝ - β * dist x y | y ∈ F})` (or `0` when
`F = ∅`). -/
noncomputable def extMixedPotential {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (u : F → ℝ) (v : V) (β : ℝ) (x : X) : ℝ :=
  by classical
     exact if F.Nonempty then
       max 0 (sSup
         ((fun y : F ↦ u y - max 0 ⟪φ y.val - φ x, v⟫_ℝ - β * dist x y.val) '' Set.univ))
     else 0

/-- Definitional unfolding of `extMixedPotential`. -/
theorem extMixedPotential_def {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (u : F → ℝ) (v : V) (β : ℝ) (x : X) :
    extMixedPotential φ F u v β x =
      by classical
         exact if F.Nonempty then
           max 0 (sSup
             ((fun y : F ↦ u y - max 0 ⟪φ y.val - φ x, v⟫_ℝ - β * dist x y.val) '' Set.univ))
         else 0 := rfl

@[simp]
theorem extMixedPotential_empty {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (u : (∅ : Set X) → ℝ) (v : V) (β : ℝ) (x : X) :
    extMixedPotential φ ∅ u v β x = 0 := by
  classical simp [extMixedPotential]

private lemma bddAbove_extMixedPotential_set {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) {u : F → ℝ} {Δ : ℝ} (hu_le : ∀ y : F, u y ≤ Δ)
    (v : V) {β : ℝ} (hβ : 0 ≤ β) (x : X) :
    BddAbove
      ((fun y : F ↦ u y - max 0 ⟪φ y.val - φ x, v⟫_ℝ - β * dist x y.val) '' Set.univ) := by
  refine ⟨Δ, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  have h1 : 0 ≤ max 0 ⟪φ y.val - φ x, v⟫_ℝ := le_max_left _ _
  have h2 : 0 ≤ β * dist x y.val := mul_nonneg hβ dist_nonneg
  linarith [hu_le y]

theorem extMixedPotential_nonneg {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) (u : F → ℝ) (v : V) (β : ℝ) (x : X) :
    0 ≤ extMixedPotential φ F u v β x := by
  classical
  dsimp only [extMixedPotential]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem extMixedPotential_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) {u : F → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hu_le : ∀ y : F, u y ≤ Δ)
    (v : V) {β : ℝ} (hβ : 0 ≤ β) (x : X) :
    extMixedPotential φ F u v β x ≤ Δ := by
  classical
  dsimp only [extMixedPotential]
  split_ifs with hF
  · refine max_le hΔ (csSup_le ?_ ?_)
    · obtain ⟨y₀, hy₀⟩ := hF
      exact ⟨_, ⟨⟨y₀, hy₀⟩, Set.mem_univ _, rfl⟩⟩
    · rintro _ ⟨y, _, rfl⟩
      have h1 : 0 ≤ max 0 ⟪φ y.val - φ x, v⟫_ℝ := le_max_left _ _
      have h2 : 0 ≤ β * dist x y.val := mul_nonneg hβ dist_nonneg
      linarith [hu_le y]
  · exact hΔ

theorem extMixedPotential_eq_of_mem {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) {u : F → ℝ} {Δ : ℝ} (hu_nn : ∀ y : F, 0 ≤ u y)
    (hu_le : ∀ y : F, u y ≤ Δ) (v : V) {β : ℝ} (hβ : 0 ≤ β)
    (hu_lip : ∀ y z : F, u y - u z ≤ max 0 ⟪φ y.val - φ z.val, v⟫_ℝ + β * dist z y)
    {x : X} (hx : x ∈ F) :
    extMixedPotential φ F u v β x = u ⟨x, hx⟩ := by
  classical
  have hF : F.Nonempty := ⟨x, hx⟩
  dsimp only [extMixedPotential]
  split_ifs
  have hle :
      sSup ((fun y : F ↦
          u y - max 0 ⟪φ y.val - φ x, v⟫_ℝ - β * dist x y.val) '' Set.univ) ≤
        u ⟨x, hx⟩ := by
    refine csSup_le ⟨_, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    have h1 := hu_lip y ⟨x, hx⟩
    change u y - u ⟨x, hx⟩ ≤ max 0 ⟪φ y.val - φ x, v⟫_ℝ + β * dist x y.val at h1
    linarith
  have hge : u ⟨x, hx⟩ ≤
      sSup ((fun y : F ↦
        u y - max 0 ⟪φ y.val - φ x, v⟫_ℝ - β * dist x y.val) '' Set.univ) := by
    refine le_trans ?_ (le_csSup (bddAbove_extMixedPotential_set φ F hu_le v hβ x)
      ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)
    simp
  exact le_antisymm (max_le (hu_nn ⟨x, hx⟩) hle) (le_max_of_le_right hge)

theorem extMixedPotential_eq_zero_of_forall_dist_ge {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) {u : F → ℝ} {Δ : ℝ} (hu_le : ∀ y : F, u y ≤ Δ)
    (v : V) {β : ℝ} (x : X) (hfar : ∀ y ∈ F, Δ ≤ β * dist x y) :
    extMixedPotential φ F u v β x = 0 := by
  classical
  dsimp only [extMixedPotential]
  split_ifs with hF
  · refine max_eq_left (csSup_le ?_ ?_)
    · obtain ⟨y₀, hy₀⟩ := hF
      exact ⟨_, ⟨⟨y₀, hy₀⟩, Set.mem_univ _, rfl⟩⟩
    · rintro _ ⟨y, _, rfl⟩
      have h1 : 0 ≤ max 0 ⟪φ y.val - φ x, v⟫_ℝ := le_max_left _ _
      linarith [hu_le y, hfar y.val y.property]
  · rfl

theorem extMixedPotential_sub_le {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : X → V) (F : Set X) {u : F → ℝ} {Δ : ℝ} (hu_le : ∀ y : F, u y ≤ Δ)
    (v : V) {β : ℝ} (hβ : 0 ≤ β) (x y : X) :
    extMixedPotential φ F u v β y - extMixedPotential φ F u v β x ≤
      max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y := by
  classical
  dsimp only [extMixedPotential]
  split_ifs with hF
  · obtain ⟨w₀, hw₀⟩ := hF
    let S (z : X) : ℝ :=
      sSup ((fun w : F ↦ u w - max 0 ⟪φ w.val - φ z, v⟫_ℝ - β * dist z w.val) '' Set.univ)
    change max 0 (S y) - max 0 (S x) ≤ max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y
    have hnonneg : 0 ≤ max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y :=
      add_nonneg (le_max_left _ _) (mul_nonneg hβ dist_nonneg)
    have hSy_le : S y ≤ S x + max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y := by
      refine csSup_le ⟨_, ⟨⟨w₀, hw₀⟩, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨w, _, rfl⟩
      have hSw : u w - max 0 ⟪φ w.val - φ x, v⟫_ℝ - β * dist x w.val ≤ S x :=
        le_csSup (bddAbove_extMixedPotential_set φ F hu_le v hβ x) ⟨w, Set.mem_univ _, rfl⟩
      have htri : β * dist x w.val ≤ β * dist x y + β * dist y w.val := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle x y w.val) hβ
      have hinner : max 0 ⟪φ w.val - φ x, v⟫_ℝ ≤
          max 0 ⟪φ w.val - φ y, v⟫_ℝ + max 0 ⟪φ y - φ x, v⟫_ℝ := by
        refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
        rw [show φ w.val - φ x = (φ w.val - φ y) + (φ y - φ x) by abel, inner_add_left]
        exact add_le_add (le_max_right _ _) (le_max_right _ _)
      linarith
    have hSx_le : S x ≤ max 0 (S x) := le_max_right _ _
    have h0_le : (0 : ℝ) ≤ max 0 (S x) + max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y := by
      linarith [le_max_left (0 : ℝ) (S x)]
    have hmax_le : S y ≤ max 0 (S x) + max 0 ⟪φ y - φ x, v⟫_ℝ + β * dist x y := by
      linarith
    linarith [max_le h0_le hmax_le]
  · simp [add_nonneg (le_max_left _ _) (mul_nonneg hβ dist_nonneg)]

end MixedPotential

end MeasureTheory
