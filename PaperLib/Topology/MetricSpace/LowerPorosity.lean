/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Lower Metric Porosity, $\phi$-Lower Porosity, and Baire Category Consequences

This module formalizes lower metric porosity, $\sigma$-lower porosity, gauge-modulated
$\phi$-lower porosity, and $\sigma$-$\phi$-lower porosity on pseudometric and metric spaces
following Zajíček and Dymond. It establishes basic heredity and countable-union stability,
Dymond's concave-gauge hole equivalence, comparison from lower porosity to $\phi$-lower porosity
under concave gauges, nowhere-denseness, meagreness, residuality, and dense $G_\delta$ extraction
in Baire spaces, together with positive and negative examples on `ℝ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Metric.IsLowerPorousAt`, `Metric.IsLowerPorous`, `Metric.IsSigmaLowerPorous`,
  `Metric.IsCoSigmaLowerPorous`: lower porosity at a point, global lower porosity on `A`,
  $\sigma$-lower porosity, and co-$\sigma$-lower porosity.
- `Metric.lowerPorosityHole`, `Metric.phiPorosityRatio`: maximal hole supremum in `EReal` and
  gauge porosity ratio $\varphi(\gamma(x, r, A)) / r$.
- `Metric.IsPhiLowerPorousAt`, `Metric.IsPhiLowerPorous`, `Metric.IsSigmaPhiLowerPorous`,
  `Metric.IsCoSigmaPhiLowerPorous`: pointwise and global $\phi$-lower porosity and their
  $\sigma$- and co-$\sigma$-variants.

## Main results

- `Metric.IsLowerPorousAt.anti`, `Metric.IsLowerPorous.subset`, `Metric.isLowerPorous_empty`,
  `Metric.IsSigmaLowerPorous.subset`, `Metric.isSigmaLowerPorous_empty`,
  `Metric.IsLowerPorous.isSigmaLowerPorous`, `Metric.isSigmaLowerPorous_iUnion`,
  `Metric.IsSigmaPhiLowerPorous.subset`, `Metric.isSigmaPhiLowerPorous_empty`,
  `Metric.IsPhiLowerPorous.isSigmaPhiLowerPorous`, `Metric.isSigmaPhiLowerPorous_iUnion`:
  subset heredity and countable-union stability.
- `Metric.lowerPorosityHole_nonpos`, `Metric.lowerPorosityHole_le_of_mem`,
  `Metric.le_lowerPorosityHole`, `Metric.phiPorosityRatio_eq_of_lowerPorosityHole_eq`,
  `Metric.phiPorosityRatio_eq_zero_of_lowerPorosityHole_eq_bot`: basic hole and ratio calculus.
- `Metric.isPhiLowerPorousAt_iff_of_concave`: Dymond's equivalence characterizing
  `Metric.IsPhiLowerPorousAt φ A x` via explicit exterior holes of radius
  $\varphi^{-1}(\alpha \varepsilon)$ when $\varphi$ is positive, strictly increasing, and concave on
  $(0, \eta)$ with $\lim_{t \to 0^+} \varphi(t) = 0$.
- `Metric.IsLowerPorous.isPhiLowerPorous`, `Metric.IsLowerPorous.isNowhereDense`,
  `Metric.IsSigmaLowerPorous.isMeagre`, `Metric.IsCoSigmaLowerPorous.residual`,
  `Metric.isGδ_dense_of_isMeagre_compl`, `Metric.IsCoSigmaLowerPorous.exists_isGδ_dense`,
  `Metric.IsPhiLowerPorous.isNowhereDense`, `Metric.IsSigmaPhiLowerPorous.isMeagre`,
  `Metric.IsCoSigmaPhiLowerPorous.residual`, `Metric.IsCoSigmaPhiLowerPorous.exists_isGδ_dense`:
  comparison and Baire category consequences.
- `Metric.isLowerPorous_singleton_real`, `Metric.not_isLowerPorous_Icc_zero_one`,
  `Metric.isPhiLowerPorous_singleton_real`, `Metric.not_isPhiLowerPorous_Icc_zero_one`: concrete
  positive and negative examples on `ℝ`.

## References

- J. Lindenstrauss, D. Preiss, and J. Tišer, *Fréchet Differentiability of Lipschitz Functions and
  Porous Sets in Banach Spaces (AM-179)*, Princeton University Press, 2012,
  `doi:10.23943/princeton/9780691153551.001.0001`.
- L. Zajíček, *On $\sigma$-porous sets in abstract spaces*, Abstract and Applied Analysis (2005),
  `doi:10.1155/aaa.2005.509`.
- L. Zajíček, *Sets of $\sigma$-porosity and sets of $\sigma$-porosity $(q)$*, Časopis pro
  pěstování matematiky (1976), `doi:10.21136/cpm.1976.117931`.
* Daylen K. Thimm, *Most Iterations of Projections Converge*, arXiv:2311.04663 (2023) (source
  licensed under CC BY 4.0).

## Tags

lower porosity, sigma-porosity, phi-porosity, Baire category, meagre set, metric space
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Lower Porosity and $\sigma$-Lower Porosity -/

section LowerPorosity

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `A` of a pseudometric space is *lower porous* at `x` if there exist `ε₀ > 0` and
`α > 0` such that for every scale `ε ∈ (0, ε₀)`, some point `y ∈ Aᶜ` satisfies `dist x y < ε` and
`Disjoint (Metric.ball y (α * ε)) A`. -/
@[expose] def IsLowerPorousAt (A : Set X) (x : X) : Prop :=
  ∃ ε₀ > 0, ∃ α > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
    ∃ y ∈ Aᶜ, dist x y < ε ∧ Disjoint (Metric.ball y (α * ε)) A

/-- Defining formula for `Metric.IsLowerPorousAt`. -/
theorem isLowerPorousAt_def (A : Set X) (x : X) :
    IsLowerPorousAt A x =
      (∃ ε₀ > 0, ∃ α > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
        ∃ y ∈ Aᶜ, dist x y < ε ∧ Disjoint (Metric.ball y (α * ε)) A) :=
  rfl

/-- Unpacking equivalence for `Metric.IsLowerPorousAt`. -/
@[simp, grind =]
theorem isLowerPorousAt_iff {A : Set X} {x : X} :
    IsLowerPorousAt A x ↔
      ∃ ε₀ > 0, ∃ α > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
        ∃ y ∈ Aᶜ, dist x y < ε ∧ Disjoint (Metric.ball y (α * ε)) A :=
  Iff.rfl

/-- Enlarging `B` preserves `Metric.IsLowerPorousAt` downward to any subset `A ⊆ B`. -/
theorem IsLowerPorousAt.anti {A B : Set X} {x : X} (hB : IsLowerPorousAt B x) (hAB : A ⊆ B) :
    IsLowerPorousAt A x := by
  rcases hB with ⟨ε₀, hε₀, α, hα, h⟩
  refine ⟨ε₀, hε₀, α, hα, fun ε hε ↦ ?_⟩
  rcases h ε hε with ⟨y, hyB, hxy, hdisj⟩
  exact ⟨y, fun hyA ↦ hyB (hAB hyA), hxy, hdisj.mono_right hAB⟩

/-- A subset `A` of a pseudometric space is *lower porous* if it is lower porous at every point
`x ∈ A`. -/
@[expose] def IsLowerPorous (A : Set X) : Prop :=
  ∀ x ∈ A, IsLowerPorousAt A x

/-- Defining formula for `Metric.IsLowerPorous`. -/
theorem isLowerPorous_def (A : Set X) :
    IsLowerPorous A = (∀ x ∈ A, IsLowerPorousAt A x) :=
  rfl

/-- Unpacking equivalence for `Metric.IsLowerPorous`. -/
@[simp, grind =]
theorem isLowerPorous_iff {A : Set X} :
    IsLowerPorous A ↔ ∀ x ∈ A, IsLowerPorousAt A x :=
  Iff.rfl

/-- Any subset of a lower porous set is lower porous. -/
theorem IsLowerPorous.subset {A B : Set X} (hB : IsLowerPorous B) (hAB : A ⊆ B) :
    IsLowerPorous A :=
  fun x hx ↦ (hB x (hAB hx)).anti hAB

/-- The empty subset of any pseudometric space is lower porous. -/
theorem isLowerPorous_empty : IsLowerPorous (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- A subset `A` of a pseudometric space is *$\sigma$-lower porous* if it is contained in a
countable union of lower porous sets. -/
@[expose] def IsSigmaLowerPorous (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n, IsLowerPorous (S n)) ∧ A ⊆ ⋃ n, S n

/-- Defining formula for `Metric.IsSigmaLowerPorous`. -/
theorem isSigmaLowerPorous_def (A : Set X) :
    IsSigmaLowerPorous A = (∃ S : ℕ → Set X, (∀ n, IsLowerPorous (S n)) ∧ A ⊆ ⋃ n, S n) :=
  rfl

/-- Unpacking equivalence for `Metric.IsSigmaLowerPorous`. -/
@[simp, grind =]
theorem isSigmaLowerPorous_iff {A : Set X} :
    IsSigmaLowerPorous A ↔ ∃ S : ℕ → Set X, (∀ n, IsLowerPorous (S n)) ∧ A ⊆ ⋃ n, S n :=
  Iff.rfl

/-- Any subset of a $\sigma$-lower porous set is $\sigma$-lower porous. -/
theorem IsSigmaLowerPorous.subset {A B : Set X} (hB : IsSigmaLowerPorous B) (hAB : A ⊆ B) :
    IsSigmaLowerPorous A := by
  rcases hB with ⟨S, hS, hsub⟩
  exact ⟨S, hS, hAB.trans hsub⟩

/-- The empty subset is $\sigma$-lower porous. -/
theorem isSigmaLowerPorous_empty : IsSigmaLowerPorous (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ isLowerPorous_empty, empty_subset _⟩

/-- Every lower porous set is $\sigma$-lower porous. -/
theorem IsLowerPorous.isSigmaLowerPorous {A : Set X} (hA : IsLowerPorous A) :
    IsSigmaLowerPorous A :=
  ⟨fun _ ↦ A, fun _ ↦ hA, subset_iUnion (fun _ : ℕ ↦ A) 0⟩

/-- A countable union of $\sigma$-lower porous sets is $\sigma$-lower porous. -/
theorem isSigmaLowerPorous_iUnion {S : ℕ → Set X} (hS : ∀ n, IsSigmaLowerPorous (S n)) :
    IsSigmaLowerPorous (⋃ n, S n) := by
  choose T hT hsub using hS
  refine ⟨fun k ↦ T (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hT _ _, ?_⟩
  refine iUnion_subset fun n ↦ (hsub n).trans (iUnion_subset fun m ↦ ?_)
  exact subset_iUnion_of_subset (Nat.pair n m) (by simp [Nat.unpair_pair])

/-- A subset `A` of a pseudometric space is *co-$\sigma$-lower porous* if its complement `Aᶜ` is
$\sigma$-lower porous. -/
@[expose] def IsCoSigmaLowerPorous (A : Set X) : Prop :=
  IsSigmaLowerPorous Aᶜ

/-- Defining formula for `Metric.IsCoSigmaLowerPorous`. -/
theorem isCoSigmaLowerPorous_def (A : Set X) :
    IsCoSigmaLowerPorous A = IsSigmaLowerPorous Aᶜ :=
  rfl

/-- Unpacking equivalence for `Metric.IsCoSigmaLowerPorous`. -/
@[simp, grind =]
theorem isCoSigmaLowerPorous_iff {A : Set X} :
    IsCoSigmaLowerPorous A ↔ IsSigmaLowerPorous Aᶜ :=
  Iff.rfl

end LowerPorosity

/-! ### $\phi$-Lower Porosity and $\sigma$-$\phi$-Lower Porosity -/

section PhiLowerPorosity

variable {X : Type*} [PseudoMetricSpace X]

/-- The *lower porosity hole supremum* of `A` at `x` and scale `r` is the supremum in `EReal` of
all positive radii `s > 0` for which some open ball `Metric.ball y s` is contained in
`Metric.ball x r \ A`. -/
@[expose] def lowerPorosityHole (A : Set X) (x : X) (r : ℝ) : EReal :=
  sSup ((fun s : ℝ ↦ (s : EReal)) ''
    {s : ℝ | 0 < s ∧ ∃ y : X, Metric.ball y s ⊆ Metric.ball x r \ A})

/-- Defining formula for `Metric.lowerPorosityHole`. -/
theorem lowerPorosityHole_def (A : Set X) (x : X) (r : ℝ) :
    lowerPorosityHole A x r =
      sSup ((fun s : ℝ ↦ (s : EReal)) ''
        {s : ℝ | 0 < s ∧ ∃ y : X, Metric.ball y s ⊆ Metric.ball x r \ A}) :=
  rfl

/-- For nonpositive radius `r ≤ 0`, `Metric.lowerPorosityHole A x r` equals `⊥`. -/
theorem lowerPorosityHole_nonpos {A : Set X} (x : X) {r : ℝ} (hr : r ≤ 0) :
    lowerPorosityHole A x r = ⊥ := by
  rw [lowerPorosityHole_def]
  have hempty :
      {s : ℝ | 0 < s ∧ ∃ y : X, ball y s ⊆ ball x r \ A} = ∅ := by
    ext s
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hs y hsub
    have hy : y ∈ ball y s := mem_ball_self hs
    have hyx : dist y x < r := mem_ball.1 (hsub hy).1
    linarith [dist_nonneg (x := y) (y := x)]
  rw [hempty, image_empty, sSup_empty]

/-- When `x ∈ A`, every hole inside `ball x r \ A` has radius at most `r`, so
`lowerPorosityHole A x r ≤ (r : EReal)`. -/
theorem lowerPorosityHole_le_of_mem {A : Set X} {x : X} (hx : x ∈ A) (r : ℝ) :
    lowerPorosityHole A x r ≤ (r : EReal) := by
  rw [lowerPorosityHole_def]
  refine sSup_le ?_
  rintro _ ⟨s, ⟨hs, y, hsub⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have hyx : dist y x < r := mem_ball.1 (hsub (mem_ball_self hs)).1
  have hx_not : x ∉ ball y s := fun hxb ↦ (hsub hxb).2 hx
  have hs_le : s ≤ dist x y := not_lt.1 (mt mem_ball.2 hx_not)
  rw [dist_comm] at hs_le
  linarith

/-- Any open ball `ball y s ⊆ ball x r \ A` of radius `s > 0` witnesses `(s : EReal) ≤
lowerPorosityHole A x r`. -/
theorem le_lowerPorosityHole {A : Set X} {x : X} {r s : ℝ} (hs : 0 < s)
    (hball : ∃ y : X, ball y s ⊆ ball x r \ A) :
    (s : EReal) ≤ lowerPorosityHole A x r := by
  rw [lowerPorosityHole_def]
  exact le_sSup ⟨s, ⟨hs, hball⟩, rfl⟩

private lemma exists_lowerPorosityHole_eq_of_pos_le {A : Set X} {x : X} (hx : x ∈ A)
    {r s : ℝ} (hs : 0 < s) (hball : ∃ y : X, ball y s ⊆ ball x r \ A) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ lowerPorosityHole A x r = (s₀ : EReal) ∧ s ≤ s₀ ∧ s₀ ≤ r := by
  have hlo : (s : EReal) ≤ lowerPorosityHole A x r := le_lowerPorosityHole hs hball
  have hhi : lowerPorosityHole A x r ≤ (r : EReal) := lowerPorosityHole_le_of_mem hx r
  have hne_bot : lowerPorosityHole A x r ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlo
    exact not_le_of_gt (EReal.bot_lt_coe s) hlo
  have hne_top : lowerPorosityHole A x r ≠ ⊤ := by
    intro htop
    rw [htop] at hhi
    exact not_le_of_gt (EReal.coe_lt_top r) hhi
  have hcoe : ((lowerPorosityHole A x r).toReal : EReal) = lowerPorosityHole A x r :=
    EReal.coe_toReal hne_top hne_bot
  refine ⟨(lowerPorosityHole A x r).toReal, ?_, hcoe.symm, ?_, ?_⟩
  · exact hs.trans_le (EReal.coe_le_coe_iff.1 (hcoe ▸ hlo))
  · exact EReal.coe_le_coe_iff.1 (hcoe ▸ hlo)
  · exact EReal.coe_le_coe_iff.1 (hcoe ▸ hhi)

/-- The *$\phi$-porosity ratio* of `A` at `x` and scale `r` is `φ s / r` whenever
`lowerPorosityHole A x r = (s : EReal)` for some `s > 0`, and `0` otherwise. -/
@[expose] def phiPorosityRatio (φ : ℝ → ℝ) (A : Set X) (x : X) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 < s ∧ lowerPorosityHole A x r = (s : EReal) then
    φ (Classical.choose h) / r else 0

/-- Defining formula for `Metric.phiPorosityRatio`. -/
theorem phiPorosityRatio_def (φ : ℝ → ℝ) (A : Set X) (x : X) (r : ℝ) :
    phiPorosityRatio φ A x r = by
      classical
      exact if h : ∃ s : ℝ, 0 < s ∧ lowerPorosityHole A x r = (s : EReal) then
        φ (Classical.choose h) / r else 0 :=
  rfl

/-- Evaluation of `Metric.phiPorosityRatio` when `lowerPorosityHole A x r = (s : EReal)` with
`s > 0`. -/
theorem phiPorosityRatio_eq_of_lowerPorosityHole_eq {φ : ℝ → ℝ} {A : Set X} {x : X} {r s : ℝ}
    (hs : 0 < s) (heq : lowerPorosityHole A x r = (s : EReal)) :
    phiPorosityRatio φ A x r = φ s / r := by
  classical
  have h : ∃ s' : ℝ, 0 < s' ∧ lowerPorosityHole A x r = (s' : EReal) := ⟨s, hs, heq⟩
  rw [phiPorosityRatio_def, dite_eq_left h]
  have hchoose : Classical.choose h = s :=
    EReal.coe_eq_coe_iff.1 ((Classical.choose_spec h).2.symm.trans heq)
  rw [hchoose]

/-- Evaluation of `Metric.phiPorosityRatio` when `lowerPorosityHole A x r = ⊥`. -/
theorem phiPorosityRatio_eq_zero_of_lowerPorosityHole_eq_bot {φ : ℝ → ℝ} {A : Set X} {x : X}
    {r : ℝ} (heq : lowerPorosityHole A x r = ⊥) :
    phiPorosityRatio φ A x r = 0 := by
  classical
  have hno : ¬ ∃ s : ℝ, 0 < s ∧ lowerPorosityHole A x r = (s : EReal) := by
    rintro ⟨s, _, hs⟩
    rw [heq] at hs
    exact EReal.bot_ne_coe s hs
  rw [phiPorosityRatio_def, dite_eq_right hno]

private lemma exists_lowerPorosityHole_eq_of_phiPorosityRatio_pos {φ : ℝ → ℝ} {A : Set X}
    {x : X} {r : ℝ} (hratio : 0 < phiPorosityRatio φ A x r) :
    ∃ s : ℝ, 0 < s ∧ lowerPorosityHole A x r = (s : EReal) := by
  classical
  by_contra hno
  have h0 : phiPorosityRatio φ A x r = 0 := by
    rw [phiPorosityRatio_def, dite_eq_right hno]
  linarith

private lemma coe_le_phiPorosityRatio_of_ball {A : Set X} {x y : X} (hx : x ∈ A)
    {η r s c : ℝ} (hr_pos : 0 < r) (hr_lt_η : r < η) (hs_pos : 0 < s) (hs_le_half : s ≤ r / 2)
    (hxy : dist x y ≤ r / 2) {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ioo 0 η))
    (hdisj : Disjoint (Metric.ball y s) A) (hc_le : c * r ≤ φ s) :
    (c : EReal) ≤ (phiPorosityRatio φ A x r : EReal) := by
  have hball : ∃ u : X, ball u s ⊆ ball x r \ A := by
    refine ⟨y, fun z hz ↦ ⟨?_, fun hzA ↦ Set.disjoint_left.mp hdisj hz hzA⟩⟩
    rw [mem_ball] at hz ⊢
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < r / 2 + r / 2 := add_lt_add_of_lt_of_le (hz.trans_le hs_le_half)
        (by rw [dist_comm]; exact hxy)
      _ = r := add_halves r
  rcases exists_lowerPorosityHole_eq_of_pos_le hx hs_pos hball with
    ⟨s_r, hs_r_pos, hs_r_eq, hs_le_sr, hsr_le_r⟩
  have hs_mem : s ∈ Ioo 0 η := ⟨hs_pos, (hs_le_sr.trans hsr_le_r).trans_lt hr_lt_η⟩
  have hsr_mem : s_r ∈ Ioo 0 η := ⟨hs_r_pos, hsr_le_r.trans_lt hr_lt_η⟩
  have hφs_le : φ s ≤ φ s_r := hφ_mono hs_mem hsr_mem hs_le_sr
  rw [phiPorosityRatio_eq_of_lowerPorosityHole_eq hs_r_pos hs_r_eq, EReal.coe_le_coe_iff]
  exact (le_div_iff₀ hr_pos).2 (hc_le.trans hφs_le)

/-- A subset `A` of a pseudometric space is *$\phi$-lower porous* at `x` if the lower limit as
`r → 0⁺` of `(phiPorosityRatio φ A x r : EReal)` is strictly positive. -/
@[expose] def IsPhiLowerPorousAt (φ : ℝ → ℝ) (A : Set X) (x : X) : Prop :=
  0 < Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0)

/-- Defining formula for `Metric.IsPhiLowerPorousAt`. -/
theorem isPhiLowerPorousAt_def (φ : ℝ → ℝ) (A : Set X) (x : X) :
    IsPhiLowerPorousAt φ A x =
      (0 < Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0)) :=
  rfl

/-- Unpacking equivalence for `Metric.IsPhiLowerPorousAt`. -/
@[simp, grind =]
theorem isPhiLowerPorousAt_iff {φ : ℝ → ℝ} {A : Set X} {x : X} :
    IsPhiLowerPorousAt φ A x ↔
      0 < Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0) :=
  Iff.rfl

/-- A subset `A` of a pseudometric space is *$\phi$-lower porous* if it is $\phi$-lower porous at
every point `x ∈ A`. -/
@[expose] def IsPhiLowerPorous (φ : ℝ → ℝ) (A : Set X) : Prop :=
  ∀ x ∈ A, IsPhiLowerPorousAt φ A x

/-- Defining formula for `Metric.IsPhiLowerPorous`. -/
theorem isPhiLowerPorous_def (φ : ℝ → ℝ) (A : Set X) :
    IsPhiLowerPorous φ A = (∀ x ∈ A, IsPhiLowerPorousAt φ A x) :=
  rfl

/-- Unpacking equivalence for `Metric.IsPhiLowerPorous`. -/
@[simp, grind =]
theorem isPhiLowerPorous_iff {φ : ℝ → ℝ} {A : Set X} :
    IsPhiLowerPorous φ A ↔ ∀ x ∈ A, IsPhiLowerPorousAt φ A x :=
  Iff.rfl

/-- The empty subset of any pseudometric space is $\phi$-lower porous for every gauge `φ`. -/
theorem isPhiLowerPorous_empty (φ : ℝ → ℝ) : IsPhiLowerPorous φ (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- A subset `A` of a pseudometric space is *$\sigma$-$\phi$-lower porous* if it is contained in a
countable union of $\phi$-lower porous sets. -/
@[expose] def IsSigmaPhiLowerPorous (φ : ℝ → ℝ) (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n, IsPhiLowerPorous φ (S n)) ∧ A ⊆ ⋃ n, S n

/-- Defining formula for `Metric.IsSigmaPhiLowerPorous`. -/
theorem isSigmaPhiLowerPorous_def (φ : ℝ → ℝ) (A : Set X) :
    IsSigmaPhiLowerPorous φ A =
      (∃ S : ℕ → Set X, (∀ n, IsPhiLowerPorous φ (S n)) ∧ A ⊆ ⋃ n, S n) :=
  rfl

/-- Unpacking equivalence for `Metric.IsSigmaPhiLowerPorous`. -/
@[simp, grind =]
theorem isSigmaPhiLowerPorous_iff {φ : ℝ → ℝ} {A : Set X} :
    IsSigmaPhiLowerPorous φ A ↔
      ∃ S : ℕ → Set X, (∀ n, IsPhiLowerPorous φ (S n)) ∧ A ⊆ ⋃ n, S n :=
  Iff.rfl

/-- Any subset of a $\sigma$-$\phi$-lower porous set is $\sigma$-$\phi$-lower porous. -/
theorem IsSigmaPhiLowerPorous.subset {φ : ℝ → ℝ} {A B : Set X}
    (hB : IsSigmaPhiLowerPorous φ B) (hAB : A ⊆ B) :
    IsSigmaPhiLowerPorous φ A := by
  rcases hB with ⟨S, hS, hsub⟩
  exact ⟨S, hS, hAB.trans hsub⟩

/-- The empty subset is $\sigma$-$\phi$-lower porous for every gauge `φ`. -/
theorem isSigmaPhiLowerPorous_empty (φ : ℝ → ℝ) : IsSigmaPhiLowerPorous φ (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ isPhiLowerPorous_empty φ, empty_subset _⟩

/-- Every $\phi$-lower porous set is $\sigma$-$\phi$-lower porous. -/
theorem IsPhiLowerPorous.isSigmaPhiLowerPorous {φ : ℝ → ℝ} {A : Set X}
    (hA : IsPhiLowerPorous φ A) :
    IsSigmaPhiLowerPorous φ A :=
  ⟨fun _ ↦ A, fun _ ↦ hA, subset_iUnion (fun _ : ℕ ↦ A) 0⟩

/-- A countable union of $\sigma$-$\phi$-lower porous sets is $\sigma$-$\phi$-lower porous. -/
theorem isSigmaPhiLowerPorous_iUnion {φ : ℝ → ℝ} {S : ℕ → Set X}
    (hS : ∀ n, IsSigmaPhiLowerPorous φ (S n)) :
    IsSigmaPhiLowerPorous φ (⋃ n, S n) := by
  choose T hT hsub using hS
  refine ⟨fun k ↦ T (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hT _ _, ?_⟩
  refine iUnion_subset fun n ↦ (hsub n).trans (iUnion_subset fun m ↦ ?_)
  exact subset_iUnion_of_subset (Nat.pair n m) (by simp [Nat.unpair_pair])

/-- A subset `A` of a pseudometric space is *co-$\sigma$-$\phi$-lower porous* if its complement
`Aᶜ` is $\sigma$-$\phi$-lower porous. -/
@[expose] def IsCoSigmaPhiLowerPorous (φ : ℝ → ℝ) (A : Set X) : Prop :=
  IsSigmaPhiLowerPorous φ Aᶜ

/-- Defining formula for `Metric.IsCoSigmaPhiLowerPorous`. -/
theorem isCoSigmaPhiLowerPorous_def (φ : ℝ → ℝ) (A : Set X) :
    IsCoSigmaPhiLowerPorous φ A = IsSigmaPhiLowerPorous φ Aᶜ :=
  rfl

/-- Unpacking equivalence for `Metric.IsCoSigmaPhiLowerPorous`. -/
@[simp, grind =]
theorem isCoSigmaPhiLowerPorous_iff {φ : ℝ → ℝ} {A : Set X} :
    IsCoSigmaPhiLowerPorous φ A ↔ IsSigmaPhiLowerPorous φ Aᶜ :=
  Iff.rfl

end PhiLowerPorosity

/-! ### Concave Gauge Sublinearity and Dymond's Equivalence -/

section ConcaveEquivalence

private lemma concaveOn_Ioo_linear_lower_bound {η : ℝ} {φ : ℝ → ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.Ioo 0 η) φ)
    (hφ_zero : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0))
    {t₁ t : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 η) (ht0 : 0 < t) (htt₁ : t ≤ t₁) :
    (t / t₁) * φ t₁ ≤ φ t := by
  rcases eq_or_lt_of_le htt₁ with heq | hlt
  · rw [heq, div_self ht₁.1.ne', one_mul]
  · have ht₁_pos : 0 < t₁ := ht₁.1
    have h_ev :
        ∀ᶠ u in 𝓝[>] 0, ((t₁ - t) / (t₁ - u)) * φ u + ((t - u) / (t₁ - u)) * φ t₁ ≤ φ t := by
      filter_upwards [Ioo_mem_nhdsGT ht0] with u hu
      have hu_mem : u ∈ Ioo 0 η := ⟨hu.1, hu.2.trans (hlt.trans ht₁.2)⟩
      have hden : 0 < t₁ - u := by linarith [hu.2]
      have ha : 0 ≤ (t₁ - t) / (t₁ - u) := div_nonneg (by linarith) hden.le
      have hb : 0 ≤ (t - u) / (t₁ - u) := div_nonneg (by linarith [hu.2]) hden.le
      have hab : (t₁ - t) / (t₁ - u) + (t - u) / (t₁ - u) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
      have hcomb : ((t₁ - t) / (t₁ - u)) * u + ((t - u) / (t₁ - u)) * t₁ = t := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : (t₁ - t) * u + (t - u) * t₁ = t * (t₁ - u) := by ring
        rw [hnum, mul_div_cancel_right₀ t hden.ne']
      simpa [smul_eq_mul, hcomb] using hφ_conc.2 hu_mem ht₁ ha hb hab
    have h_lim1 : Tendsto (fun u : ℝ ↦ ((t₁ - t) / (t₁ - u)) * φ u) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun u : ℝ ↦ (t₁ - t) / (t₁ - u)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using ht₁_pos.ne')
      have h2 := (h1.tendsto.mono_left nhdsWithin_le_nhds).mul hφ_zero
      simpa using h2
    have h_lim2 :
        Tendsto (fun u : ℝ ↦ ((t - u) / (t₁ - u)) * φ t₁) (𝓝[>] 0) (𝓝 ((t / t₁) * φ t₁)) := by
      have h1 : ContinuousAt (fun u : ℝ ↦ ((t - u) / (t₁ - u)) * φ t₁) 0 :=
        ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by simpa using ht₁_pos.ne')).mul
            continuousAt_const
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    have h_lim :
        Tendsto (fun u : ℝ ↦ ((t₁ - t) / (t₁ - u)) * φ u + ((t - u) / (t₁ - u)) * φ t₁)
          (𝓝[>] 0) (𝓝 ((t / t₁) * φ t₁)) := by
      simpa using h_lim1.add h_lim2
    exact le_of_tendsto h_lim h_ev

private lemma strictMonoOn_inv_of_strictMonoOn {η Mφ : ℝ} {φ φInv : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ioo 0 η))
    (hInv_maps : Set.MapsTo φInv (Set.Ioo 0 Mφ) (Set.Ioo 0 η))
    (hInv_right : ∀ s ∈ Set.Ioo 0 Mφ, φ (φInv s) = s) :
    StrictMonoOn φInv (Set.Ioo 0 Mφ) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra! hle
  have hφ_le : φ (φInv s₂) ≤ φ (φInv s₁) :=
    hφ_mono.monotoneOn (hInv_maps hs₂) (hInv_maps hs₁) hle
  rw [hInv_right s₂ hs₂, hInv_right s₁ hs₁] at hφ_le
  linarith

private lemma isPhiLowerPorousAt_of_concave_mp {X : Type*} [MetricSpace X] {A : Set X} {x : X}
    (hx : x ∈ A) {η Mφ : ℝ} (hη : 0 < η) (hMφ : 0 < Mφ) {φ φInv : ℝ → ℝ}
    (hφ_maps : Set.MapsTo φ (Set.Ioo 0 η) (Set.Ioo 0 Mφ))
    (hInv_mono : StrictMonoOn φInv (Set.Ioo 0 Mφ))
    (hInv_left : ∀ t ∈ Set.Ioo 0 η, φInv (φ t) = t)
    (hpor : IsPhiLowerPorousAt φ A x) :
    ∃ ε₀ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
      ∃ y ∈ Aᶜ, 0 < dist x y ∧ dist x y ≤ ε ∧ Disjoint (Metric.ball y (φInv (α * ε))) A := by
  -- Step 1: Extract a strictly positive lower bound `b` and a small-scale threshold `ε₀`.
  rw [isPhiLowerPorousAt_iff] at hpor
  rcases exists_between hpor with ⟨b, hb0, hblim⟩
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hblim
  have hb_ne_bot : b ≠ ⊥ := ne_bot_of_gt hb0
  have hb_real_pos : 0 < b.toReal := EReal.toReal_pos hb0 hb_ne_top
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, b < (phiPorosityRatio φ A x r : EReal) :=
    eventually_lt_of_lt_liminf hblim
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev
  rcases hev with ⟨r₀, hr₀, hr₀_sub⟩
  let ε₀ : ℝ := min r₀ (min η (Mφ / b.toReal))
  have hε₀ : 0 < ε₀ := lt_min hr₀ (lt_min hη (div_pos hMφ hb_real_pos))
  let α : ℝ := min (b.toReal / 2) (1 / 2)
  have hα : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hb_real_pos) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨ε₀, hε₀, α, hα, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  -- Step 2: Convert `b < φ(s_ε) / ε` into `φInv ((b / 2) * ε) < s_ε` and select a witness ball.
  have hratio_gt : b < (phiPorosityRatio φ A x ε : EReal) :=
    hr₀_sub ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩
  have hratio_pos : 0 < phiPorosityRatio φ A x ε :=
    EReal.coe_lt_coe_iff.1 (hb0.trans hratio_gt)
  rcases exists_lowerPorosityHole_eq_of_phiPorosityRatio_pos hratio_pos with
    ⟨s_ε, hs_ε_pos, hs_ε_eq⟩
  have hs_ε_le_ε : s_ε ≤ ε := by
    have hle := lowerPorosityHole_le_of_mem hx ε
    rw [hs_ε_eq, EReal.coe_le_coe_iff] at hle
    exact hle
  have hs_ε_mem : s_ε ∈ Ioo 0 η :=
    ⟨hs_ε_pos, hs_ε_le_ε.trans_lt (hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  rw [phiPorosityRatio_eq_of_lowerPorosityHole_eq hs_ε_pos hs_ε_eq] at hratio_gt
  have hb_lt_div : b.toReal < φ s_ε / ε := by
    rw [← EReal.coe_toReal hb_ne_top hb_ne_bot, EReal.coe_lt_coe_iff] at hratio_gt
    exact hratio_gt
  have hb_mul_lt : b.toReal * ε < φ s_ε := (lt_div_iff₀ hε_pos).1 hb_lt_div
  have hhalf_lt : (b.toReal / 2) * ε < φ s_ε := by nlinarith
  have hhalf_mem : (b.toReal / 2) * ε ∈ Ioo 0 Mφ := by
    refine ⟨by positivity, ?_⟩
    have hε_bound : ε < Mφ / b.toReal :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul_Mφ : b.toReal * ε < Mφ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hb_real_pos).1 hε_bound
    nlinarith
  have hinv_lt : φInv ((b.toReal / 2) * ε) < s_ε := by
    have hlt' := hInv_mono hhalf_mem (hφ_maps hs_ε_mem) hhalf_lt
    rwa [hInv_left s_ε hs_ε_mem] at hlt'
  have hhole_gt :
      ((φInv ((b.toReal / 2) * ε) : ℝ) : EReal) < lowerPorosityHole A x ε := by
    rw [hs_ε_eq, EReal.coe_lt_coe_iff]
    exact hinv_lt
  rw [lowerPorosityHole_def, lt_sSup_iff] at hhole_gt
  rcases hhole_gt with ⟨_, ⟨s, ⟨hs_pos, y, hball⟩, rfl⟩, hinv_lt_s⟩
  rw [EReal.coe_lt_coe_iff] at hinv_lt_s
  -- Step 3: Verify distance bounds and ball disjointness for radius `φInv (α * ε)`.
  have hy_in : y ∈ ball x ε \ A := hball (mem_ball_self hs_pos)
  have hy_compl : y ∈ Aᶜ := hy_in.2
  have hxy_pos : 0 < dist x y := dist_pos.2 fun hxy ↦ hy_compl (hxy ▸ hx)
  have hxy_le : dist x y ≤ ε := by
    rw [dist_comm]
    exact (mem_ball.1 hy_in.1).le
  have hα_mul_mem : α * ε ∈ Ioo 0 Mφ :=
    ⟨mul_pos hα.1 hε_pos,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hε_pos.le).trans_lt hhalf_mem.2⟩
  have hinv_le : φInv (α * ε) ≤ φInv ((b.toReal / 2) * ε) :=
    hInv_mono.monotoneOn hα_mul_mem hhalf_mem
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hε_pos.le)
  refine ⟨y, hy_compl, hxy_pos, hxy_le, ?_⟩
  rw [Set.disjoint_left]
  intro z hz hyA
  exact (hball (ball_subset_ball (hinv_le.trans hinv_lt_s.le) hz)).2 hyA

private lemma isPhiLowerPorousAt_of_concave_mpr {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} (hx : x ∈ A) {η Mφ : ℝ} (hη : 0 < η) (hMφ : 0 < Mφ) {φ φInv : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Ioo 0 η, 0 < φ t)
    (hφ_mono : StrictMonoOn φ (Set.Ioo 0 η))
    (hφ_conc : ConcaveOn ℝ (Set.Ioo 0 η) φ)
    (hφ_zero : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hInv_maps : Set.MapsTo φInv (Set.Ioo 0 Mφ) (Set.Ioo 0 η))
    (hInv_right : ∀ s ∈ Set.Ioo 0 Mφ, φ (φInv s) = s)
    (hholes : ∃ ε₀ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
      ∃ y ∈ Aᶜ, 0 < dist x y ∧ dist x y ≤ ε ∧ Disjoint (Metric.ball y (φInv (α * ε))) A) :
    IsPhiLowerPorousAt φ A x := by
  rcases hholes with ⟨ε₀, hε₀, α, hα, h⟩
  let t₁ : ℝ := η / 2
  have ht₁ : t₁ ∈ Ioo 0 η := ⟨half_pos hη, half_lt_self hη⟩
  let c : ℝ := min (α / 2) (φ t₁ / η)
  have hc_pos : 0 < c := lt_min (half_pos hα.1) (div_pos (hφ_pos t₁ ht₁) hη)
  rw [isPhiLowerPorousAt_iff]
  suffices hle : (c : EReal) ≤
      Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0) from
    (EReal.coe_pos.2 hc_pos).trans_le hle
  refine le_liminf_of_le (by isBoundedDefault) ?_
  let r₁ : ℝ := min (2 * ε₀) (min η (2 * Mφ / α))
  have hr₁ : 0 < r₁ :=
    lt_min (mul_pos two_pos hε₀) (lt_min hη (div_pos (mul_pos two_pos hMφ) hα.1))
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hr_pos, hr_lt⟩
  have hhalf_mem : r / 2 ∈ Ioo 0 ε₀ :=
    ⟨half_pos hr_pos, by linarith [hr_lt.trans_le (min_le_left _ _)]⟩
  rcases h (r / 2) hhalf_mem with ⟨y, _, _, hxy_le, hdisj⟩
  have hαr_mem : α * (r / 2) ∈ Ioo 0 Mφ := by
    refine ⟨mul_pos hα.1 (half_pos hr_pos), ?_⟩
    have hr_Mφ : r < 2 * Mφ / α :=
      hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : r * α < 2 * Mφ := (lt_div_iff₀ hα.1).1 hr_Mφ
    nlinarith
  let s : ℝ := min (φInv (α * (r / 2))) (r / 2)
  have hs_pos : 0 < s := lt_min (hInv_maps hαr_mem).1 (half_pos hr_pos)
  have hdisj_s : Disjoint (ball y s) A := hdisj.mono_left (ball_subset_ball (min_le_left _ _))
  have hc_mul_le : c * r ≤ φ s := by
    have hs_def : s = min (φInv (α * (r / 2))) (r / 2) := rfl
    rcases min_cases (φInv (α * (r / 2))) (r / 2) with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩
    · rw [hs_def, hs_eq, hInv_right _ hαr_mem]
      calc
        c * r ≤ (α / 2) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le
        _ = α * (r / 2) := by ring
    · rw [hs_def, hs_eq]
      have hhalf_le_t₁ : r / 2 ≤ t₁ := by
        dsimp [t₁]
        linarith [hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
      have hconc := concaveOn_Ioo_linear_lower_bound hφ_conc hφ_zero ht₁ (half_pos hr_pos)
        hhalf_le_t₁
      have hquot_eq : (r / 2) / t₁ * φ t₁ = (φ t₁ / η) * r := by
        dsimp [t₁]
        field_simp [hη.ne']
      calc
        c * r ≤ (φ t₁ / η) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
        _ = (r / 2) / t₁ * φ t₁ := hquot_eq.symm
        _ ≤ φ (r / 2) := hconc
  exact coe_le_phiPorosityRatio_of_ball hx hr_pos
    (hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hs_pos (min_le_right _ _)
    hxy_le hφ_mono.monotoneOn hdisj_s hc_mul_le

/-- Dymond's equivalence: for a positive, strictly increasing, concave gauge `φ : (0, η) → (0, Mφ)`
with `φ(t) → 0` as `t → 0⁺` and inverse `φInv : (0, Mφ) → (0, η)`, a set `A` in a metric space
`X` is `φ`-lower porous at `x ∈ A` if and only if there exist `ε₀ > 0` and `α ∈ (0, 1)` such that
every scale `ε ∈ (0, ε₀)` admits an exterior point `y ∈ Aᶜ` with `0 < dist x y ≤ ε` and
`Disjoint (Metric.ball y (φInv (α * ε))) A`. -/
theorem isPhiLowerPorousAt_iff_of_concave {X : Type*} [MetricSpace X] {A : Set X} {x : X}
    (hx : x ∈ A) {η Mφ : ℝ} (hη : 0 < η) (hMφ : 0 < Mφ) {φ φInv : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Ioo 0 η, 0 < φ t)
    (hφ_mono : StrictMonoOn φ (Set.Ioo 0 η))
    (hφ_conc : ConcaveOn ℝ (Set.Ioo 0 η) φ)
    (hφ_zero : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hφ_maps : Set.MapsTo φ (Set.Ioo 0 η) (Set.Ioo 0 Mφ))
    (hInv_maps : Set.MapsTo φInv (Set.Ioo 0 Mφ) (Set.Ioo 0 η))
    (hInv_right : ∀ s ∈ Set.Ioo 0 Mφ, φ (φInv s) = s)
    (hInv_left : ∀ t ∈ Set.Ioo 0 η, φInv (φ t) = t) :
    IsPhiLowerPorousAt φ A x ↔
      ∃ ε₀ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
        ∃ y ∈ Aᶜ, 0 < dist x y ∧ dist x y ≤ ε ∧ Disjoint (Metric.ball y (φInv (α * ε))) A :=
  ⟨isPhiLowerPorousAt_of_concave_mp hx hη hMφ hφ_maps
      (strictMonoOn_inv_of_strictMonoOn hφ_mono hInv_maps hInv_right) hInv_left,
    isPhiLowerPorousAt_of_concave_mpr hx hη hMφ hφ_pos hφ_mono hφ_conc hφ_zero
      hInv_maps hInv_right⟩

end ConcaveEquivalence

/-! ### Comparison and Baire Category Theorems -/

section ComparisonAndCategory

/-- Every lower porous subset `A` of a pseudometric space is `φ`-lower porous for any positive,
monotone, concave gauge `φ` on `(0, η)` satisfying `φ(t) → 0` as `t → 0⁺`. -/
theorem IsLowerPorous.isPhiLowerPorous {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsLowerPorous A) {η : ℝ} (hη : 0 < η) {φ : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Ioo 0 η, 0 < φ t)
    (hφ_mono : MonotoneOn φ (Set.Ioo 0 η))
    (hφ_conc : ConcaveOn ℝ (Set.Ioo 0 η) φ)
    (hφ_zero : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    IsPhiLowerPorous φ A := by
  intro x hx
  rcases hA x hx with ⟨ε₀, hε₀, α, hα, h⟩
  let t₁ : ℝ := η / 2
  have ht₁ : t₁ ∈ Ioo 0 η := ⟨half_pos hη, half_lt_self hη⟩
  let β : ℝ := min α 1 / 2
  have hβ_pos : 0 < β := half_pos (lt_min hα zero_lt_one)
  let c : ℝ := (φ t₁ / t₁) * β
  have hc_pos : 0 < c := mul_pos (div_pos (hφ_pos t₁ ht₁) ht₁.1) hβ_pos
  rw [isPhiLowerPorousAt_iff]
  suffices hle : (c : EReal) ≤
      Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0) from
    (EReal.coe_pos.2 hc_pos).trans_le hle
  refine le_liminf_of_le (by isBoundedDefault) ?_
  let r₁ : ℝ := min (2 * ε₀) (min η (t₁ / β))
  have hr₁ : 0 < r₁ := lt_min (mul_pos two_pos hε₀) (lt_min hη (div_pos ht₁.1 hβ_pos))
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hr_pos, hr_lt⟩
  have hhalf_mem : r / 2 ∈ Ioo 0 ε₀ :=
    ⟨half_pos hr_pos, by linarith [hr_lt.trans_le (min_le_left _ _)]⟩
  rcases h (r / 2) hhalf_mem with ⟨y, _, hxy_lt, hdisj⟩
  let s : ℝ := β * r
  have hs_pos : 0 < s := mul_pos hβ_pos hr_pos
  have hs_le_α : s ≤ α * (r / 2) := by
    have hβ_le : β ≤ α / 2 := by
      dsimp [β]
      linarith [min_le_left α 1]
    calc
      s = β * r := rfl
      _ ≤ (α / 2) * r := mul_le_mul_of_nonneg_right hβ_le hr_pos.le
      _ = α * (r / 2) := by ring
  have hs_le_half : s ≤ r / 2 := by
    have hβ_le : β ≤ 1 / 2 := by
      dsimp [β]
      linarith [min_le_right α 1]
    calc
      s = β * r := rfl
      _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right hβ_le hr_pos.le
      _ = r / 2 := by ring
  have hs_le_t₁ : s ≤ t₁ := by
    have hr_bound : r < t₁ / β := hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ((mul_lt_mul_of_pos_left hr_bound hβ_pos).trans_eq
      (mul_div_cancel₀ t₁ hβ_pos.ne')).le
  have hconc := concaveOn_Ioo_linear_lower_bound hφ_conc hφ_zero ht₁ hs_pos hs_le_t₁
  have hc_mul_le : c * r ≤ φ s := by
    calc
      c * r = (s / t₁) * φ t₁ := by
        dsimp [c, s]
        ring
      _ ≤ φ s := hconc
  exact coe_le_phiPorosityRatio_of_ball hx hr_pos
    (hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hs_pos hs_le_half
    hxy_lt.le hφ_mono (hdisj.mono_left (ball_subset_ball hs_le_α)) hc_mul_le

private lemma isNowhereDense_of_forall_mem_exists_disjoint_ball {X : Type*}
    [PseudoMetricSpace X] {A : Set X}
    (h : ∀ x ∈ A, ∀ δ > 0, ∃ y : X, dist x y < δ / 2 ∧
      ∃ s > 0, Disjoint (Metric.ball y s) A) :
    IsNowhereDense A := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀) with ⟨δ, hδ, hball⟩
  have hx₀_cl : x₀ ∈ closure A := hball (mem_ball_self hδ)
  rcases Metric.mem_closure_iff.1 hx₀_cl (δ / 2) (half_pos hδ) with ⟨x, hxA, hx₀x⟩
  rcases h x hxA δ hδ with ⟨y, hxy, s, hs_pos, hdisj⟩
  have hyx₀ : dist y x₀ < δ := by
    calc
      dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ < δ / 2 + δ / 2 := add_lt_add (by rw [dist_comm]; exact hxy)
        (by rw [dist_comm]; exact hx₀x)
      _ = δ := add_halves δ
  have hy_cl : y ∈ closure A := hball (mem_ball.2 hyx₀)
  rcases Metric.mem_closure_iff.1 hy_cl s hs_pos with ⟨z, hzA, hyz⟩
  have hz_ball : z ∈ ball y s := by
    rw [mem_ball, dist_comm]
    exact hyz
  exact Set.disjoint_left.mp hdisj hz_ball hzA

/-- Every lower porous subset of a pseudometric space is nowhere dense. -/
theorem IsLowerPorous.isNowhereDense {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsLowerPorous A) :
    IsNowhereDense A := by
  refine isNowhereDense_of_forall_mem_exists_disjoint_ball fun x hxA δ hδ ↦ ?_
  rcases hA x hxA with ⟨ε₀, hε₀, α, hα, h⟩
  let ε : ℝ := min (ε₀ / 2) (δ / 2)
  have hε : ε ∈ Ioo 0 ε₀ :=
    ⟨lt_min (half_pos hε₀) (half_pos hδ), (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  rcases h ε hε with ⟨y, _, hxy, hdisj⟩
  exact ⟨y, hxy.trans_le (min_le_right _ _), α * ε, mul_pos hα hε.1, hdisj⟩

/-- Every $\sigma$-lower porous subset of a pseudometric space is meagre. -/
theorem IsSigmaLowerPorous.isMeagre {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsSigmaLowerPorous A) :
    IsMeagre A := by
  rcases hA with ⟨S, hS, hsub⟩
  exact (isMeagre_iUnion fun n ↦ (hS n).isNowhereDense.isMeagre).mono hsub

/-- Every co-$\sigma$-lower porous subset of a pseudometric space belongs to the residual filter
`residual X`. -/
theorem IsCoSigmaLowerPorous.residual {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsCoSigmaLowerPorous A) :
    A ∈ residual X := by
  have hm : IsMeagre Aᶜ := hA.isMeagre
  rwa [IsMeagre, compl_compl] at hm

/-- In a Baire space, the complement of any meagre set contains a dense $G_\delta$ subset. -/
theorem isGδ_dense_of_isMeagre_compl {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {A : Set X} (hA : IsMeagre Aᶜ) :
    ∃ G ⊆ A, IsGδ G ∧ Dense G := by
  have hres : A ∈ residual X := by
    rwa [IsMeagre, compl_compl] at hA
  exact mem_residual.1 hres

/-- In a Baire pseudometric space, every co-$\sigma$-lower porous set contains a dense $G_\delta$
subset. -/
theorem IsCoSigmaLowerPorous.exists_isGδ_dense {X : Type*} [PseudoMetricSpace X] [BaireSpace X]
    {A : Set X} (hA : IsCoSigmaLowerPorous A) :
    ∃ G ⊆ A, IsGδ G ∧ Dense G :=
  isGδ_dense_of_isMeagre_compl hA.isMeagre

/-- Every $\phi$-lower porous subset `A` of a pseudometric space is nowhere dense whenever
`φ t ≤ 0` for all `t ∉ Set.Ioo 0 η`. -/
theorem IsPhiLowerPorous.isNowhereDense {X : Type*} [PseudoMetricSpace X] {A : Set X} {η : ℝ}
    {φ : ℝ → ℝ} (hφ_nonpos : ∀ t ∉ Set.Ioo 0 η, φ t ≤ 0) (hA : IsPhiLowerPorous φ A) :
    IsNowhereDense A := by
  refine isNowhereDense_of_forall_mem_exists_disjoint_ball fun x hxA δ hδ ↦ ?_
  have hpor : IsPhiLowerPorousAt φ A x := hA x hxA
  rw [isPhiLowerPorousAt_iff] at hpor
  have hex_r : ∃ r ∈ Ioo 0 (δ / 2), (0 : EReal) < (phiPorosityRatio φ A x r : EReal) := by
    by_contra! hall
    have hlim_le :
        Filter.liminf (fun r : ℝ ↦ (phiPorosityRatio φ A x r : EReal)) (𝓝[>] 0) ≤ 0 := by
      refine Filter.liminf_le_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
      exact hall r hr
    exact not_lt_of_ge hlim_le hpor
  rcases hex_r with ⟨r, ⟨hr_pos, hr_lt⟩, hratio_pos⟩
  have hratio_real_pos : 0 < phiPorosityRatio φ A x r := EReal.coe_pos.1 hratio_pos
  rcases exists_lowerPorosityHole_eq_of_phiPorosityRatio_pos hratio_real_pos with
    ⟨s_r, hs_r_pos, hs_r_eq⟩
  rw [phiPorosityRatio_eq_of_lowerPorosityHole_eq hs_r_pos hs_r_eq] at hratio_real_pos
  have hφ_sr_pos : 0 < φ s_r := (div_pos_iff_of_pos_right hr_pos).1 hratio_real_pos
  have hsr_mem : s_r ∈ Ioo 0 η := by
    by_contra hnot
    linarith [hφ_nonpos s_r hnot]
  have hhole_gt : ((s_r / 2 : ℝ) : EReal) < lowerPorosityHole A x r := by
    rw [hs_r_eq, EReal.coe_lt_coe_iff]
    exact half_lt_self hsr_mem.1
  rw [lowerPorosityHole_def, lt_sSup_iff] at hhole_gt
  rcases hhole_gt with ⟨_, ⟨s, ⟨hs_pos, y, hsub⟩, rfl⟩, _⟩
  have hy_in : y ∈ ball x r \ A := hsub (mem_ball_self hs_pos)
  refine ⟨y, (mem_ball'.1 hy_in.1).trans hr_lt, s, hs_pos, Set.disjoint_left.2 ?_⟩
  exact fun z hz hzA ↦ (hsub hz).2 hzA

/-- Every $\sigma$-$\phi$-lower porous subset of a pseudometric space is meagre whenever
`φ t ≤ 0` for all `t ∉ Set.Ioo 0 η`. -/
theorem IsSigmaPhiLowerPorous.isMeagre {X : Type*} [PseudoMetricSpace X] {A : Set X} {η : ℝ}
    {φ : ℝ → ℝ} (hφ_nonpos : ∀ t ∉ Set.Ioo 0 η, φ t ≤ 0) (hA : IsSigmaPhiLowerPorous φ A) :
    IsMeagre A := by
  rcases hA with ⟨S, hS, hsub⟩
  exact (isMeagre_iUnion fun n ↦ (hS n).isNowhereDense hφ_nonpos |>.isMeagre).mono hsub

/-- Every co-$\sigma$-$\phi$-lower porous subset of a pseudometric space belongs to `residual X`
whenever `φ t ≤ 0` for all `t ∉ Set.Ioo 0 η`. -/
theorem IsCoSigmaPhiLowerPorous.residual {X : Type*} [PseudoMetricSpace X] {A : Set X} {η : ℝ}
    {φ : ℝ → ℝ} (hφ_nonpos : ∀ t ∉ Set.Ioo 0 η, φ t ≤ 0) (hA : IsCoSigmaPhiLowerPorous φ A) :
    A ∈ residual X := by
  have hm : IsMeagre Aᶜ := hA.isMeagre hφ_nonpos
  rwa [IsMeagre, compl_compl] at hm

/-- In a Baire pseudometric space, every co-$\sigma$-$\phi$-lower porous set contains a dense
$G_\delta$ subset whenever `φ t ≤ 0` for all `t ∉ Set.Ioo 0 η`. -/
theorem IsCoSigmaPhiLowerPorous.exists_isGδ_dense {X : Type*} [PseudoMetricSpace X] [BaireSpace X]
    {A : Set X} {η : ℝ} {φ : ℝ → ℝ} (hφ_nonpos : ∀ t ∉ Set.Ioo 0 η, φ t ≤ 0)
    (hA : IsCoSigmaPhiLowerPorous φ A) :
    ∃ G ⊆ A, IsGδ G ∧ Dense G :=
  isGδ_dense_of_isMeagre_compl (hA.isMeagre hφ_nonpos)

end ComparisonAndCategory

/-! ### Concrete Positive and Negative Examples on `ℝ` -/

section RealExamples

private lemma not_isNowhereDense_Icc_zero_one :
    ¬ IsNowhereDense (Set.Icc (0 : ℝ) 1) := by
  intro hnd
  rw [IsNowhereDense, isClosed_Icc.closure_eq] at hnd
  have hmem : (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  rw [hnd] at hmem
  exact notMem_empty _ hmem

/-- The singleton `{0}` in `ℝ` is lower porous. -/
theorem isLowerPorous_singleton_real :
    IsLowerPorous ({0} : Set ℝ) := by
  intro x hx
  rw [mem_singleton_iff] at hx
  subst hx
  refine ⟨1, zero_lt_one, 1 / 4, by norm_num, fun ε ⟨hε0, _⟩ ↦ ?_⟩
  refine ⟨ε / 2, ?_, ?_, ?_⟩
  · simp [hε0.ne']
  · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε0)]
    exact half_lt_self hε0
  · rw [Set.disjoint_left]
    intro z hz hz0
    rw [mem_singleton_iff] at hz0
    subst hz0
    rw [mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε0)] at hz
    linarith

/-- The closed unit interval `[0, 1] ⊆ ℝ` is not lower porous. -/
theorem not_isLowerPorous_Icc_zero_one :
    ¬ IsLowerPorous (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isNowhereDense_Icc_zero_one h.isNowhereDense

/-- With the linear gauge `φ(t) = t` on `(0, 1)`, the singleton `{0}` in `ℝ` is `φ`-lower
porous. -/
theorem isPhiLowerPorous_singleton_real :
    IsPhiLowerPorous (fun t : ℝ ↦ t) ({0} : Set ℝ) := by
  refine isLowerPorous_singleton_real.isPhiLowerPorous (η := 1) zero_lt_one ?_ ?_ ?_ ?_
  · intro t ht
    exact ht.1
  · intro t₁ _ t₂ _ hle
    exact hle
  · exact concaveOn_id (convex_Ioo 0 1)
  · exact continuousWithinAt_id

/-- With the truncated linear gauge `φ(t) = if t ∈ (0, 1) then t else 0`, the closed unit
interval `[0, 1] ⊆ ℝ` is not `φ`-lower porous. -/
theorem not_isPhiLowerPorous_Icc_zero_one :
    ¬ IsPhiLowerPorous (fun t : ℝ ↦ by classical exact if t ∈ Set.Ioo (0 : ℝ) 1 then t else 0)
      (Set.Icc (0 : ℝ) 1) := by
  intro h
  refine not_isNowhereDense_Icc_zero_one (h.isNowhereDense (η := 1) ?_)
  intro t ht
  classical
  simp [ht]

end RealExamples

end Metric
